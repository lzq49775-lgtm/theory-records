import Tally

/-! At each parallel composition at least one branch has as high a
forward-to-reverse ratio. At each series composition both do. -/
namespace Diode.Bands
noncomputable section
namespace Pattern
variable (s : Pattern) {T f r x X y Y : ℝ} {p : ℕ} {par : Bool}

private theorem inside {z a b F Q : ℝ} (l : SP s.table.K a z x y F Q)
    (r : SP s.table.K z b X Y F Q) (h : a < b) : a < z ∧ z < b := by
  rcases l.sign s.table.strict with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    rcases r.sign s.table.strict with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    constructor <;> linarith

theorem branch (t : 1 ≤ T) (large : s.M < (1+T)*s.A)
    (h : Sized s.table.K par p x X y Y f r)
    (a : 0 ≤ x) (o : x < X) (b : X ≤ s.table.L)
    (c : 0 ≤ Y) (u : Y < y) (d : y ≤ s.table.L)
    (fr : T*r ≤ f) (high : s.totalAt T X Y ≤ s.M) :
    s.totalAt T x y ≤ s.totalAt T X Y ∧
    s.miss*((s.score X Y:ℝ)-s.score x y-p) ≤ s.totalAt T X Y-s.totalAt T x y := by
  induction h with
  | rod m w hw x X y Y =>
    have flow : T*(s.table.K m y-s.table.K m Y) ≤ s.table.K m X-s.table.K m x := by
      rw [mul_left_comm T w _] at fr
      exact le_of_mul_le_mul_left fr hw
    have good := (s.controls m a o.le b).1
    have bottom := (s.controls m c u.le d).2
    have q := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr bottom)
    have pos : s.totalAt T x y ≤ s.totalAt T X Y := by
      unfold totalAt
      linarith only [good,bottom,q,flow]
    have f := s.tally m a o.le b d c u.le (s.notHigh t large (pos.trans high))
      (s.notHigh t large high)
    refine ⟨pos,?_⟩
    rw [Nat.cast_one]
    unfold totalAt
    linarith only [flow,q,f]
  | @join i j x z X y w Y f r left right l g =>
    obtain ⟨xz,zX⟩ := s.inside left.sp right.sp o
    obtain ⟨Yw,wy⟩ := s.inside right.flip.sp left.flip.sp u
    have two := g (a.trans xz.le) zX b c Yw (wy.le.trans d) fr high
    have one := l a xz (zX.le.trans b) (c.trans Yw.le) wy d fr (two.1.trans high)
    refine ⟨one.1.trans two.1,?_⟩
    rw [Nat.cast_add]
    linarith only [one.2,two.2]
  | @parallel i j x X y Y f r g z _ _ _ left right =>
    rw [Nat.cast_add]
    rcases le_or_gt (T*r) f with ok|bad
    · have q := left a o b c u d ok high
      refine ⟨q.1,?_⟩
      linarith only [q.2,mul_nonneg s.missPos.le (Nat.cast_nonneg (α:=ℝ) j)]
    have q := right a o b c u d (by linarith only [bad,fr]) high
    refine ⟨q.1,?_⟩
    linarith only [q.2,mul_nonneg s.missPos.le (Nat.cast_nonneg (α:=ℝ) i)]

theorem branchLoss (t : 1 ≤ T) (large : s.M < (1+T)*s.A)
    (h : Sized s.table.K par p 0 s.table.L s.table.L 0 f r) (fr : T*r ≤ f) :
    s.miss*((2:ℝ)*s.n-p) ≤ s.M-T*(s.lower s.table.L-s.lower 0) := by
  have z : s.totalAt T s.table.L 0 = s.M := by simp [totalAt,M]
  have step := (s.branch t large h le_rfl s.table.Lpos le_rfl le_rfl
    s.table.Lpos le_rfl fr z.le).2
  rw [z,s.scoreZero,s.scoreEnd] at step
  simpa only [totalAt,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,sub_zero,sub_self,zero_add] using step

end Pattern
end
end Diode.Bands

