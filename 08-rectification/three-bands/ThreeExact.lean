import ThreeSup

/-! A separate calculation of the exact denominator for the explicit family.
It is not needed to take either supremum. -/
namespace Diode.Three
noncomputable section
open Bands Material
local instance : Fintype Material := ⟨{A,B,C}, by intro m; cases m <;> simp⟩
local instance : Nonempty Material := ⟨A⟩

variable {t z S : ℝ}

private theorem max_entry (d : Table Material) (i j : ℕ) (m : Material) (u : ℝ)
    (e : d.k m i = u * d.k m j)
    (h : ∀ k, d.k k i ≤ u * d.k k j) : d.A i j = u := by
  apply le_antisymm
  · exact (div_le_iff₀ (d.kp _ _)).mpr (h _)
  exact ((div_eq_iff (d.kp m j).ne').mpr e).ge.trans (d.bound i j m)

private theorem entries (ht : 1 < t) (hz : 0 < z) (hz' : z ≤ 1) :
    let d := table ht hz
    d.A 0 2 = t ∧ d.A 2 0 = t ∧ d.A 0 1 = t/z ∧ d.A 2 1 = t/z := by
  let d := table ht hz
  refine ⟨max_entry d 0 2 A _ (by change t = t*1;ring) ?_,
    max_entry d 2 0 B _ (by change t = t*1;ring) ?_,
    max_entry d 0 1 A _ (div_mul_cancel₀ t hz.ne').symm ?_,
    max_entry d 2 1 B _ (div_mul_cancel₀ t hz.ne').symm ?_⟩
  all_goals
    intro k
    cases k <;> norm_num [d,table,left,mid,flip] <;> try rw [div_mul_cancel₀ t hz.ne']
    all_goals first | exact le_rfl | exact ht.le | nlinarith | rw [le_div_iff₀ hz]; nlinarith

set_option maxHeartbeats 800000 in
theorem exact_sp (ht : 1 < t) (hz : 0 < z) (hz' : z ≤ 1)
    (s : (table ht hz).Optimal S) : S = (2*t+z)/(2+z) := by
  let d := table ht hz
  obtain ⟨R,v,w⟩ := d.path
  have sr : d.Optimal R := ⟨w.pos,w.series,
    fun _ _ h hf hr => ratio_le hf hr (w.ceiling h) (w.ceiling h.flip)⟩
  rw [optimum_unique s sr]
  have hR := w.pos
  obtain ⟨U,su,_,tu⟩ := optimal_between ht hz
  have rt : R ≤ t := (optimum_unique sr su).trans_le tu
  have h0 : d.T 0 = 0 := d.zero
  have h1 : d.T 1 = 1 := Nat.cast_one
  have h2 : d.T 2 = 2 := Nat.cast_ofNat
  have h3 : d.T 3 = 3 := length ht hz
  have len : d.L = 3 := h3
  have l := w.localX (i:=0) (x:=0) (X:=1) (by change 0 < 3;decide) h0.le (by norm_num) h1.ge
  have r := w.localX (i:=2) (x:=2) (X:=d.L) (by change 2 < 3;decide) h2.le
    (by rw [len];norm_num) le_rfl
  rw [w.start,len,sub_zero] at l
  rw [w.finish,len,show (3:ℝ)-2=1 by norm_num] at r
  obtain ⟨e1,e2,e3,e4⟩ := entries ht hz hz'
  have l0 := d.lowerCell 0 (i:=2) (by change 2 < 3;decide)
    h2.le (show 2 ≤ d.T (2+1) by rw [h3];norm_num)
    (show d.T 2 ≤ 3 by rw [h2];norm_num) h3.ge
  have r0 := d.lowerCell 2 (i:=0) (by change 0 < 3;decide)
    h0.le (show 0 ≤ d.T (0+1) by rw [h1];norm_num)
    (show d.T 0 ≤ 1 by rw [h0];norm_num) h1.ge
  change d.A 0 2 = t at e1
  change d.A 2 0 = t at e2
  change d.A 0 1 = t/z at e3
  change d.A 2 1 = t/z at e4
  rw [e1] at l0
  rw [e2] at r0
  have tp : 0 < t := by linarith
  have bnd : R*(1/t) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_iff₀ tp];simpa using rt
  have u : v 1 ≤ 2 := by
    apply (d.B 0).le_iff_le.mp
    apply le_of_mul_le_mul_left _ hR
    linarith only [l,bnd,congrArg (fun a => R*a) l0]
  have a : 1 ≤ v 2 := by
    apply (d.B 2).le_iff_le.mp
    apply le_of_mul_le_mul_left _ hR
    linarith only [r,bnd,congrArg (fun a => R*a) r0]
  have m := w.localX (i:=1) (x:=1) (X:=2) (by change 1 < 3;decide) h1.le (by norm_num) h2.ge
  have o := w.anti (x:=1) (X:=2) (by norm_num) (by norm_num) (by rw [len];norm_num)
  have ll := d.lowerCell 0 (i:=1) (by change 1 < 3;decide)
    (h1.le.trans (a.trans o)) (u.trans h2.ge) (show d.T 1 ≤ 2 by rw [h1];norm_num) h2.ge
  have rr := d.lowerCell 2 (i:=1) (by change 1 < 3;decide)
    h1.le (show 1 ≤ d.T (1+1) by rw [h2];norm_num) (h1.le.trans a) ((o.trans u).trans h2.ge)
  have mm := d.lowerCell 1 (i:=1) (by change 1 < 3;decide)
    (h1.le.trans a) ((o.trans u).trans h2.ge) (h1.le.trans (a.trans o)) (u.trans h2.ge)
  rw [e3,one_div_div] at ll
  rw [e4,one_div_div] at rr
  rw [d.diagonal] at mm
  have lid : t = R*(1+z*(2-v 1)) := by
    have k : 1 = R*(1/t*(3-2)+z/t*(2-v 1)) := by
      linarith only [l,congrArg (fun x => R*x) ll,congrArg (fun x => R*x) l0]
    field_simp at k
    linarith only [k]
  have rid : t = R*(1+z*(v 2-1)) := by
    have k : 1 = R*(1/t*(1-0)+z/t*(v 2-1)) := by
      linarith only [r,congrArg (fun x => R*x) rr,congrArg (fun x => R*x) r0]
    field_simp at k
    linarith only [k]
  have midEq : 1 = R*(v 1-v 2) := by rw [mm] at m;linarith only [m]
  rw [eq_div_iff (by positivity : 2+z ≠ 0)]
  linarith only [lid,rid,congrArg (fun x => z*x) midEq]

end
end Diode.Three
