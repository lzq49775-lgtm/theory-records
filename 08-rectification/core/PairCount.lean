import Alternation

/-! Separate counts of the two labels on a selected branch. -/
namespace Diode.Bands.Short
noncomputable section
variable {n p : ℕ} (h : 0 < n) {x X y Y T f r : ℝ}

def value (T : ℝ) (m : Bool) (x y : ℝ) :=
  (halfFamily n h).table.K m x+(halfFamily n h).table.K m y+(T-1)*(halfFamily n h).lower y

theorem diff (T x y : ℝ) : value h T true x y-value h T false x y=skew h x+skew h y := by
  unfold value skew;ring

private theorem between {z a b F Q : ℝ} (l : SP (halfFamily n h).table.K a z x y F Q)
    (r : SP (halfFamily n h).table.K z b X Y F Q) (e : a < b) : a < z ∧ z < b := by
  rcases l.sign (halfFamily n h).table.strict with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    rcases r.sign (halfFamily n h).table.strict with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    constructor <;> linarith

theorem count (t : 1 ≤ T) (large : (halfFamily n h).M < (1+T)*(halfFamily n h).A)
    (net : Sized (halfFamily n h).table.K true p x X y Y f r)
    (a : 0 ≤ x) (o : x < X) (b : X ≤ (halfFamily n h).table.L)
    (c : 0 ≤ Y) (u : Y < y) (d : y ≤ (halfFamily n h).table.L)
    (fr : T*r ≤ f) (high : (halfFamily n h).totalAt T X Y ≤ (halfFamily n h).M) :
    ∃ i j : ℕ, i+j ≤ p ∧
      value h T true x y ≤ value h T true X Y+72/5*i ∧
      value h T false x y ≤ value h T false X Y+72/5*j := by
  let s := halfFamily n h
  induction net with
  | rod m w hw x X y Y =>
    have flow : T*(s.table.K m y-s.table.K m Y) ≤ s.table.K m X-s.table.K m x := by
      rw [mul_left_comm T w _] at fr
      exact le_of_mul_le_mul_left fr hw
    have good := (s.controls m a o.le b).1
    have bottom := (s.controls m c u.le d).2
    have q := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr bottom)
    have pos : s.totalAt T x y ≤ s.totalAt T X Y := by
      unfold Pattern.totalAt
      linarith only [good,bottom,q,flow]
    have l := skew_sum h a (o.le.trans b) (c.trans u.le) d (s.notHigh t large (pos.trans high))
    have r := skew_sum h (a.trans o.le) b c (u.le.trans d) (s.notHigh t large high)
    have v : value h T m x y ≤ value h T m X Y := by
      unfold value
      linarith only [flow,q]
    have l0 := diff h T x y
    have r0 := diff h T X Y
    cases m
    · refine ⟨1,0,le_rfl,?_,?_⟩ <;> norm_num <;> linarith only [v,l.2,r.1,l0,r0]
    refine ⟨0,1,le_rfl,?_,?_⟩ <;> norm_num <;> linarith only [v,l.1,r.2,l0,r0]
  | @join i j x z X y w Y f r left right l g =>
    obtain ⟨xz,zX⟩ := between h left.sp right.sp o
    obtain ⟨Yw,wy⟩ := between h right.flip.sp left.flip.sp u
    have mid := (s.branch t large right (a.trans xz.le) zX b c Yw (wy.le.trans d) fr high).1.trans high
    obtain ⟨p,q,pq,L,U⟩ := g (a.trans xz.le) zX b c Yw (wy.le.trans d) fr high
    obtain ⟨v,w,vw,J,K⟩ := l a xz (zX.le.trans b) (c.trans Yw.le) wy d fr mid
    refine ⟨v+p,w+q,by omega,?_,?_⟩
    · rw [Nat.cast_add];linarith only [L,J]
    rw [Nat.cast_add];linarith only [U,K]
  | @parallel i j x X y Y f r g z _ _ _ left right =>
    rcases le_or_gt (T*r) f with ok|bad
    · obtain ⟨u,v,w,q,j⟩ := left a o b c u d ok high
      exact ⟨u,v,by omega,q,j⟩
    obtain ⟨u,v,w,q,j⟩ := right a o b c u d (by linarith only [bad,fr]) high
    exact ⟨u,v,by omega,q,j⟩

end
end Diode.Bands.Short

