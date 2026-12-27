import Partition

/-!
The comparison path is obtained by shooting in the inverse current ratio.
Every update is an order isomorphism followed by a translation. The tails
outside the physical interval serve only to establish the intermediate value.
-/
namespace Diode.Bands.Table
noncomputable section
open Set

variable {ι : Type} [Fintype ι] [Nonempty ι] (d : Table ι)
variable {x X r R : ℝ} {i j : ℕ}

def width (x : ℝ) (i : ℕ) := min x (d.T (i+1)) - min x (d.T i)
def shoot (r x : ℝ) : ℕ → ℝ
  | 0 => d.L
  | i+1 => (d.B i).symm (d.B i (shoot r x i) - r*d.width x i)

theorem step (r x : ℝ) (i : ℕ) :
    d.B i (d.shoot r x (i+1)) = d.B i (d.shoot r x i)-r*d.width x i := by
  rw [shoot,OrderIso.apply_symm_apply]

theorem frozen (h : x ≤ d.T i) (r : ℝ) :
    d.shoot r x (i+1) = d.shoot r x i := by
  apply (d.B i).injective
  have t := h.trans (d.ordered (Nat.lt_succ_self i)).le
  rw [d.step,width,min_eq_left t,min_eq_left h]
  ring

theorem past (o : i ≤ j) (h : x ≤ d.T i) (r : ℝ) :
    d.shoot r x j = d.shoot r x i := by
  induction j with
  | zero => have z : i = 0 := by omega
            rw [z]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le o with u|u
    · have v : i ≤ j := by omega
      rw [d.frozen (h.trans (d.ordered.monotone v)),ih v]
    · rw [u]

theorem fixedStart (i : ℕ) (h : d.T i ≤ x) (h' : d.T i ≤ X) (r : ℝ) :
    d.shoot r x i = d.shoot r X i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := (d.ordered (Nat.lt_succ_self i)).le
    apply (d.B i).injective
    rw [d.step,d.step,ih (a.trans h) (a.trans h')]
    simp only [width,min_eq_right h,min_eq_right h',min_eq_right (a.trans h),min_eq_right (a.trans h')]

theorem translation (hi : i < d.N) (hx : d.T i ≤ x) (hx' : x ≤ d.T (i+1))
    (hX : d.T i ≤ X) (hX' : X ≤ d.T (i+1)) (r : ℝ) :
    d.B i (d.shoot r x d.N) - d.B i (d.shoot r X d.N) = r*(X-x) := by
  rw [d.past hi hx',d.past hi hX',d.step,d.step,d.fixedStart i hx hX]
  simp only [width,min_eq_left hx',min_eq_left hX',min_eq_right hx,min_eq_right hX]
  ring

theorem continuousX (r : ℝ) (i : ℕ) : Continuous (fun x => d.shoot r x i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    have w : Continuous (fun x => d.width x i) :=
      (continuous_id.min continuous_const).sub (continuous_id.min continuous_const)
    exact (d.B i).symm.continuous.comp (((d.B i).continuous.comp ih).sub (continuous_const.mul w))

theorem continuousR (x : ℝ) (i : ℕ) : Continuous (fun r => d.shoot r x i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    exact (d.B i).symm.continuous.comp
      (((d.B i).continuous.comp ih).sub (continuous_id.mul continuous_const))

theorem zeroSlope (x : ℝ) (i : ℕ) : d.shoot 0 x i = d.L := by
  induction i with
  | zero => rfl
  | succ i ih => simp [shoot,ih]

theorem descending (hr : 0 < r) (x : ℝ) (i : ℕ) :
    d.shoot r x (i+1) ≤ d.shoot r x i := by
  apply (d.B i).strictMono.le_iff_le.mp
  rw [d.step]
  have w : 0 ≤ d.width x i := sub_nonneg.mpr
    (min_le_min le_rfl (d.ordered (Nat.lt_succ_self i)).le)
  exact sub_le_self _ (mul_nonneg hr.le w)

theorem root : ∃ r : ℝ, 0 < r ∧ d.shoot r d.L d.N = 0 := by
  have w : 0 < d.width d.L 0 := by
    have h : d.T 1 ≤ d.L := d.ordered.monotone d.pos
    rw [width,min_eq_right h,min_eq_right ((d.ordered (Nat.zero_lt_one)).le.trans h)]
    exact sub_pos.mpr (d.ordered Nat.zero_lt_one)
  let u := (d.B 0 d.L-d.B 0 0)/d.width d.L 0
  have hu : 0 < u := div_pos (sub_pos.mpr ((d.B 0).strictMono d.Lpos)) w
  have g : d.shoot u d.L 1 = 0 := by
    apply (d.B 0).injective
    rw [d.step,shoot]
    unfold u
    rw [div_mul_cancel₀ _ w.ne']
    ring
  have z : ∀ k : ℕ, 0 < k → d.shoot u d.L k ≤ 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with b|b
      · subst k;exact g.le
      exact (d.descending hu _ _).trans (ih b)
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' hu.le (d.continuousR d.L d.N).continuousOn
    (show (0:ℝ) ∈ Icc (d.shoot u d.L d.N) (d.shoot 0 d.L d.N) from
      ⟨z d.N d.pos,by rw [d.zeroSlope];exact d.Lpos.le⟩)
  refine ⟨r,hr.1.lt_of_ne ?_,e⟩
  intro a
  change d.shoot r d.L d.N = 0 at e
  rw [← a,d.zeroSlope] at e
  exact d.Lpos.ne' e

structure Walk (R : ℝ) (v : ℝ → ℝ) : Prop where
  pos : 0 < R
  cont : Continuous v
  start : v 0 = d.L
  finish : v d.L = 0
  dec : ∀ ⦃x X⦄, 0 ≤ x → x < X → X ≤ d.L → v X < v x
  localX : ∀ ⦃i x X⦄, i < d.N → d.T i ≤ x → x ≤ X → X ≤ d.T (i+1) →
    X-x = R*(d.B i (v x)-d.B i (v X))

theorem path : ∃ (R : ℝ) (v : ℝ → ℝ), d.Walk R v := by
  obtain ⟨r,hr,e⟩ := d.root
  refine ⟨1/r,fun x => d.shoot r x d.N,one_div_pos.mpr hr,d.continuousX r d.N,
    d.past (Nat.zero_le d.N) d.zero.ge r,e,?_,?_⟩
  · intro x X hx o hX
    apply traverse (P := fun a b => d.shoot r b d.N < d.shoot r a d.N)
      d.ordered (fun _ _ _ _ _ g h => h.trans g) _ (d.zero.trans_le hx) o hX
    intro i hi a b ha h hb
    apply (d.B i).strictMono.lt_iff_lt.mp
    apply sub_pos.mp
    rw [d.translation hi ha (h.le.trans hb) (ha.trans h.le) hb r]
    exact mul_pos hr (sub_pos.mpr h)
  · intro i x X hi hx o hX
    rw [d.translation hi hx (o.trans hX) (hx.trans o) hX r,← mul_assoc,
      one_div_mul_cancel hr.ne',one_mul]

variable {d} {v : ℝ → ℝ}

theorem Walk.inRange (w : d.Walk R v) (hx : 0 ≤ x) (h : x ≤ d.L) : 0 ≤ v x ∧ v x ≤ d.L := by
  constructor
  · rcases h.eq_or_lt with e|e
    · rw [e,w.finish]
    · exact w.finish.ge.trans (w.dec hx e le_rfl).le
  · rcases hx.eq_or_lt with e|e
    · rw [← e,w.start]
    · exact (w.dec le_rfl e h).le.trans w.start.le

theorem Walk.anti (w : d.Walk R v) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) :
    v X ≤ v x := by
  rcases o.eq_or_lt with u|u
  · rw [u]
  · exact (w.dec hx u hX).le

theorem Walk.cross (w : d.Walk R v) : ∃ x, 0 ≤ x ∧ x ≤ d.L ∧ v x = x := by
  have g : Continuous (fun x => v x-x) := w.cont.sub continuous_id
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' d.Lpos.le g.continuousOn
    (show (0:ℝ) ∈ Icc (v d.L-d.L) (v 0-0) from
      ⟨by rw [w.finish];linarith [d.Lpos], by rw [w.start];linarith [d.Lpos]⟩)
  exact ⟨x,hx.1,hx.2,sub_eq_zero.mp e⟩

end
end Diode.Bands.Table

