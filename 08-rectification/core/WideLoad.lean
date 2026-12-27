import WideField

/-! Each rod of the opposite label contributes at most D units of
excess to a unit-load identity, independently of how it is connected. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Response Wide
variable (t : Alternating) {V : Type} {a b : V} {u v H : V → ℝ}
variable {es : List (Rod Bool V)} {f r : ℝ}

private theorem mid_gap (x y X Y : ℝ)
    (p : 0 ≤ t.diff x ∧ t.diff x ≤ t.D) (q : 0 ≤ t.diff y ∧ t.diff y ≤ t.D)
    (P : 0 ≤ t.diff X ∧ t.diff X ≤ t.D) (Q : 0 ≤ t.diff Y ∧ t.diff Y ≤ t.D) (m : Bool) :
    let z := t.d.K m X-t.d.K m x+(t.d.K m Y-t.d.K m y)-
       (t.mid X+t.mid Y-(t.mid x+t.mid y));
    -t.D ≤ z ∧ z ≤ t.D := by
  dsimp only [mid]
  unfold diff at *
  cases m <;> constructor <;> linarith only [p.1,p.2,q.1,q.2,P.1,P.2,Q.1,Q.2]

theorem at_active (s : t.d.State a b u v es f r) (w : UnitLoad es a b H)
    (size : es.length ≤ 2*t.n) (e : Rod Bool V) (he : e ∈ es) (ne : drop e H ≠ 0) :
    Spread t.d u v 1 t.D e.a ∧ Spread t.d u v 1 t.D e.b := by
  let z := fun i => t.mid (u i)+t.mid (v i)
  have ends : z a=t.B+t.n*t.D/2 ∧ z b=t.B+t.n*t.D/2 := by
    unfold z mid
    rw [s.data.1,s.data.2.1,s.data.2.2.1,s.data.2.2.2,t.k0,t.k0,t.sum_total]
    constructor <;> ring
  have err (i : Rod Bool V) (_ : i ∈ es) :
      -t.D ≤ joint t.d u v i-drop i z ∧ joint t.d u v i-drop i z ≤ t.D := by
    obtain ⟨l,m,p,q⟩ := s.within i.a
    obtain ⟨L,M,P,Q⟩ := s.within i.b
    exact t.mid_gap _ _ _ _ (t.bound l m) (t.bound p q) (t.bound L M) (t.bound P Q) i.m
  have u0 := accessible s w z _ t.D t.dp.le ends.1.le ends.2.le err e he ne
  have cnt : (es.length:ℝ) ≤ 2*t.n := by exact_mod_cast size
  have cntD := mul_le_mul_of_nonneg_right cnt t.dp.le
  have both (i : V) (le : z i ≤ max (z e.a) (z e.b)) :
      Spread t.d u v 1 t.D i := by
    have sm : z i < 2*t.A := by
      unfold B at u0
      linarith only [le,u0,cntD,t.wide]
    obtain ⟨l,m,p,q⟩ := s.within i
    have g := t.upper_active l m p q sm
    unfold diff at g
    unfold Spread mix
    constructor <;> linarith only [g.1,g.2]
  exact ⟨both _ (le_max_left _ _),both _ (le_max_right _ _)⟩

theorem reverse_floor (s : t.d.State a b u v es f r) (w : UnitLoad es a b H) (hr : 0 < r) :
    t.B ≤ r*(H b-H a) := by
  have low := rayleigh s hr w t.floorK t.mono t.below
  rwa [t.low_total,t.zero,sub_zero] at low

theorem estimates (s : t.d.State a b u v es f r) (w : UnitLoad es a b H)
    (size : es.length ≤ 2*t.n) (m : Bool) :
    (f-r)*(H b-H a) ≤ t.D*(other m es:ℝ) ∧
    t.B+t.D*(highs m t.n:ℝ) ≤ r*(H b-H a)+t.D*(other m es:ℝ) := by
  have g := label_bound s w m 1 t.D t.dp.le (t.at_active s w size)
  have cool (i : V) : Spread t.d u v 0 t.D i := by
    have z := t.bound (s.within i).2.2.1 (s.within i).2.2.2
    simpa only [Spread,mix,zero_mul,add_zero,diff] using z
  have l := label_bound s w m 0 t.D t.dp.le (fun i _ _ => ⟨cool i.a,cool i.b⟩)
  rw [t.mass,t.k0] at l
  constructor
  · linarith only [g]
  linarith only [l]

end
end Diode.Bands.Alternating

