import RodField

/-! Exact worst-case rod count with two materials, even at arbitrarily
small positive contrast. The lower bound includes parallel compositions. -/
namespace Diode.Bands
noncomputable section
namespace Pattern
variable (s : Pattern)

theorem marks : Marks s.table.K s.reverse s.R (2*s.n) s.node s.tag := by
  refine ⟨s.inc,s.alt,?_⟩
  intro k hk m a b l o r
  rcases lt_trichotomy k s.n with t|t|t
  · obtain ⟨e,u⟩ := s.before t m l o r
    exact ⟨e,u.mpr,fun _ => u.mp⟩
  · subst k
    rw [s.centre] at l
    rcases le_or_gt b s.A with e|e
    · have eq := s.middle m l o.le e
      exact ⟨eq.ge,fun _ => eq,fun f _ => by
        rw [node,if_neg (Nat.not_succ_le_self _)] at f
        push_cast at f;linarith only [f,e,mul_pos s.cp s.pp]⟩
    rcases le_or_gt s.A a with g|g
    · obtain ⟨q,u⟩ := s.after le_rfl hk m (by simpa using g) o r
      exact ⟨q,u.mpr,fun _ => u.mp⟩
    have eq := s.middle m l g.le le_rfl
    obtain ⟨q,u⟩ := s.after le_rfl hk m (by simp) e r
    exact ⟨q.trans_eq eq.symm,fun f => eq.trans (u.mpr f),fun _ f => u.mp (eq.symm.trans f)⟩
  · rw [node,if_neg (not_le.mpr t)] at l
    obtain ⟨e,u⟩ := s.after t.le hk m l o r
    exact ⟨e,u.mpr,fun _ => u.mp⟩

theorem chain :
    Sized s.table.K false (2*s.n) 0 s.table.L s.table.L 0 s.R 1 := by
  have t := s.marks.path (p:=2*s.n) (Nat.mul_pos (by decide) s.hn) le_rfl
  rw [s.zero] at t
  have w := t.realise s.table.strict (fun _ _ _ o _ => s.desc o)
  rwa [s.first,s.finish,← s.length] at w

theorem optimal : s.table.Optimal s.R := by
  refine ⟨s.pos,s.chain.chain,?_⟩
  have b {f r : ℝ} (d : SP s.table.K 0 s.table.L s.table.L 0 f r) : f ≤ s.R*r := by
    have v := s.table.Lpos
    rw [s.length] at v d
    exact d.localCompare s.table.strict s.pos s.reverse
      (fun m _ _ t => s.marks.wall m (s.zero.le.trans t))
      le_rfl le_rfl v.le s.first.le s.finish.ge
  exact fun f r h hf hr => ratio_le hf hr (b h) (b h.flip)

theorem necessary {p : ℕ} {f r : ℝ}
    (d : Sized s.table.K true p 0 s.table.L s.table.L 0 f r)
    (hf : 0 < f) (hr : 0 < r) (eq : ratio f r = s.R) : 2*s.n ≤ p := by
  rw [s.length] at d
  exact s.marks.necessary s.table.strict s.pos s.zero s.first s.finish d hf hr eq

theorem bounds (m : Bool) (j : ℕ) : 1/s.amp ≤ s.table.k m j ∧ s.table.k m j ≤ s.amp := by
  have a := (div_le_iff₀ s.ap).mpr (by simpa using s.contrast.le : (1:ℝ) ≤ 1*s.amp)
  change 1/s.amp ≤ (if j=0 then 1 else if m=bit j then 1/s.amp else s.amp) ∧
    (if j=0 then 1 else if m=bit j then 1/s.amp else s.amp) ≤ s.amp
  split_ifs <;> constructor <;> linarith only [a,s.contrast]

end Pattern

/-- m=n+1 common bands, n>0. A pure series construction always suffices
with 2n rods. For any chosen optimum R>1 and any c>1 some two-law library
in [1/(R*c), R*c] requires all 2n rods, even with parallel connections. -/
theorem sharp_rods (n : ℕ) (hn : 0 < n) :
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (d : Table ι), d.N=n+1 →
      ∃ (S : ℝ) (p : ℕ), d.Optimal S ∧ p ≤ 2*n ∧ Sized d.K false p 0 d.L d.L 0 S 1) ∧
    (∀ R c : ℝ, 1 < R → 1 < c → ∃ d : Table Bool, d.N=n+1 ∧
      (∀ m j, 1/(R*c) ≤ d.k m j ∧ d.k m j ≤ R*c) ∧ d.Optimal R ∧
      Sized d.K false (2*n) 0 d.L d.L 0 R 1 ∧
      ∀ (p : ℕ) (f r : ℝ), Sized d.K true p 0 d.L d.L 0 f r →
        0 < f → 0 < r → ratio f r=R → 2*n ≤ p) := by
  constructor
  · intro ι _ _ d hd
    obtain ⟨S,p,h,u,t⟩ := d.compact
    exact ⟨S,p,h,by omega,t⟩
  · intro R c h t
    let s : Pattern := ⟨R,c,n,h,t,hn⟩
    exact ⟨s.table,rfl,s.bounds,s.optimal,s.chain,fun _ _ _ => s.necessary⟩

theorem weak_contrast (n : ℕ) (hn : 0 < n) (D : ℝ) (hd : 1 < D) :
    ∃ (d : Table Bool) (R : ℝ), d.N=n+1 ∧ 1 < R ∧
      (∀ a b i j, d.k a i < D*d.k b j) ∧ d.Optimal R ∧
      Sized d.K false (2*n) 0 d.L d.L 0 R 1 ∧
      ∀ (p : ℕ) (f r : ℝ), Sized d.K true p 0 d.L d.L 0 f r →
        0 < f → 0 < r → ratio f r=R → 2*n ≤ p := by
  have hp := zero_lt_one.trans hd
  have upper : D ≤ D^4 := by
    have p := one_lt_pow₀ hd (by decide : (3:ℕ) ≠ 0)
    rw [show D^4=D*D^3 by ring]
    simpa using mul_le_mul_of_nonneg_left p.le hp.le
  obtain ⟨R,hR,e⟩ := intermediate_value_Icc hd.le (continuous_id.pow 4).continuousOn
    (show (D+1)/2 ∈ Set.Icc ((1:ℝ)^4) (D^4) from ⟨by norm_num;linarith,by linarith⟩)
  change R^4=(D+1)/2 at e
  have gt : 1 < R := hR.1.lt_of_ne (by intro k;rw [← k] at e;norm_num at e;linarith)
  obtain ⟨d,u,b,k,z,v⟩ := (sharp_rods n hn).2 R R gt gt
  refine ⟨d,R,u,gt,?_,k,z,v⟩
  intro a b' i j
  apply lt_of_le_of_lt (b a i).2
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (b b' j).1 hp.le)
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity : 0 < R*R)]
  linarith only [e,hd]

end
end Diode.Bands

