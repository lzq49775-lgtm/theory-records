import Layers

/-!
Counting strips from the unique diagonal crossing. Sweeping towards lower
temperatures uses at most 2j+1 strips for a crossing in band j (zero-based).
Sweeping towards higher temperatures uses at most 2(N-j-1)+1 instead.
-/
namespace Diode.Bands.Table
noncomputable section
variable {ι : Type} {d : Table ι} {R x X z : ℝ} {v : ℝ → ℝ} {i p q : ℕ}

def Cost (d : Table ι) (R : ℝ) (v : ℝ → ℝ) (p : ℕ) (x X : ℝ) :=
  ∀ k : ℕ, d.Paid R k x (v x) → d.Paid R (k+p) X (v X)

theorem Cost.thenAdd (a : d.Cost R v p x z) (b : d.Cost R v q z X) :
    d.Cost R v (p+q) x X := by
  intro k h
  rw [← Nat.add_assoc]
  exact b _ (a _ h)

theorem Cost.more (a : d.Cost R v p x X) (hr : 0 < R) (e : p ≤ q) :
    d.Cost R v q x X := fun k h => (a k h).more hr (Nat.add_le_add_left e k)

theorem place (d : Table ι) (hz : 0 ≤ z) (hz' : z ≤ d.L) :
    ∃ i < d.N, d.T i ≤ z ∧ z ≤ d.T (i+1) := by
  have u : ∀ k : ℕ, 0 < k → z ≤ d.T k → ∃ i < k, d.T i ≤ z ∧ z ≤ d.T (i+1) := by
    intro k e h
    induction k with
    | zero => omega
    | succ k ih =>
      rcases le_or_gt (d.T k) z with t|t
      · exact ⟨k,Nat.lt_succ_self _,t,h⟩
      have hk : 0 < k := by
        by_contra! g
        have f : k = 0 := by omega
        rw [f,d.zero] at t
        linarith
      obtain ⟨j,hj,a,b⟩ := ih hk t.le
      exact ⟨j,by omega,a,b⟩
  exact u d.N d.pos hz'

variable [Fintype ι] [Nonempty ι]

theorem Walk.preimage (w : d.Walk R v) (hi : i ≤ d.N) :
    ∃ a, 0 ≤ a ∧ a ≤ d.L ∧ v a = d.T i := by
  have u : 0 ≤ d.T i := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le _))
  have b : d.T i ≤ d.L := d.ordered.monotone hi
  obtain ⟨a,h,e⟩ := intermediate_value_Icc' d.Lpos.le w.cont.continuousOn
    (show d.T i ∈ Set.Icc (v d.L) (v 0) from ⟨w.finish.trans_le u,b.trans w.start.ge⟩)
  exact ⟨a,h.1,h.2,e⟩

theorem Walk.reflect (w : d.Walk R v) (ha : 0 ≤ X) (hb : x ≤ d.L)
    (o : v X ≤ v x) : x ≤ X := by
  by_contra! h
  exact not_lt.mpr o (w.dec ha h hb)

theorem Walk.pay (w : d.Walk R v) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) (j : ℕ)
    (e : d.U j X-d.U j x = R*(d.B j (v x)-d.B j (v X))) : d.Cost R v 1 x X := by
  intro k a
  rcases o.eq_or_lt with u|u
  · subst X;exact a.more w.pos (Nat.le_succ k)
  · exact a.advance w.pos (w.inRange (hx.trans o) hX).1 (w.dec hx u hX)
      (w.inRange hx (o.trans hX)).2 j e

theorem Walk.forwardMatch (w : d.Walk R v) (hi : i < d.N)
    (hx : d.T i ≤ x) (o : x ≤ X) (hX : X ≤ d.T (i+1)) :
    d.U i X-d.U i x = R*(d.B i (v x)-d.B i (v X)) := by
  rw [d.upperCell i hi hx (o.trans hX) (hx.trans o) hX,d.diagonal,one_mul]
  exact w.localX hi hx o hX

theorem Walk.reverseMatch (w : d.Walk R v) (hi : i < d.N)
    (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L)
    (hy : d.T i ≤ v X) (hY : v x ≤ d.T (i+1)) :
    d.U i X-d.U i x = R*(d.B i (v x)-d.B i (v X)) := by
  have u := w.anti hx o hX
  rw [d.lowerCell i hi hy (u.trans hY) (hy.trans u) hY,d.diagonal,div_one,one_mul]
  rcases o.eq_or_lt with h|h
  · rw [h];simp
  · exact w.localY hi hx h hX hy hY

theorem Walk.payX (w : d.Walk R v) (hi : i < d.N) :
    d.Cost R v 1 (d.T i) (d.T (i+1)) := by
  have o := (d.ordered (Nat.lt_succ_self i)).le
  exact w.pay (d.zero.ge.trans (d.ordered.monotone (Nat.zero_le i))) o
    (d.ordered.monotone hi) i (w.forwardMatch hi le_rfl o le_rfl)

theorem Walk.payY (w : d.Walk R v) (hi : i < d.N)
    (hx : 0 ≤ x) (hx' : x ≤ d.L) (hx₀ : 0 ≤ X) (hX : X ≤ d.L) (hy : v X = d.T i) (hY : v x = d.T (i+1)) :
    d.Cost R v 1 x X := by
  have o := w.reflect hx₀ hx' (hy.le.trans ((d.ordered (Nat.lt_succ_self i)).le.trans hY.ge))
  exact w.pay hx o hX i (w.reverseMatch hi hx o hX hy.ge hY.le)

theorem Walk.down (w : d.Walk R v) (hi : i ≤ d.N) (hX : 0 ≤ X) (hX' : X ≤ d.L)
    (hy : v X = d.T i) (a : d.Cost R v p (d.T i) X) : d.Cost R v (p+2*i) 0 d.L := by
  induction i generalizing X p with
  | zero =>
    have e := w.reflect hX le_rfl (hy.le.trans (d.zero.le.trans w.finish.ge))
    have h : X = d.L := le_antisymm hX' e
    simpa only [h,d.zero,Nat.mul_zero,Nat.add_zero] using a
  | succ i ih =>
    obtain ⟨z,hz,hz',v₀⟩ := w.preimage (show i ≤ d.N by omega)
    have left := w.payX hi
    have right := w.payY hi hX hX' hz hz' v₀ hy
    have b := ih (by omega) hz hz' v₀ ((left.thenAdd a).thenAdd right)
    exact b.more w.pos (by omega)

theorem Walk.up (w : d.Walk R v) (hi : i ≤ d.N) (hx : 0 ≤ x) (hx' : x ≤ d.L)
    (hy : v x = d.T i) (a : d.Cost R v p x (d.T i)) :
    d.Cost R v (p+2*(d.N-i)) 0 d.L := by
  have use : ∀ k : ℕ, ∀ j : ℕ, j+k=d.N → ∀ z m, 0 ≤ z → z ≤ d.L → v z = d.T j →
      d.Cost R v m z (d.T j) → d.Cost R v (m+2*k) 0 d.L := by
    intro k
    induction k with
    | zero =>
      intro j e z m hz hz' u c
      have hj : j=d.N := by omega
      subst j
      have g := w.reflect (x:=z) (X:=0) le_rfl hz' (w.start.le.trans u.ge)
      have t : z = 0 := le_antisymm g hz
      simpa only [t,Nat.mul_zero,Nat.add_zero,L] using c
    | succ k ih =>
      intro j e z m hz hz' u c
      have h : j < d.N := by omega
      obtain ⟨b,hb,hb',vb⟩ := w.preimage h
      have left := w.payY h hb hb' hz hz' u vb
      have right := w.payX h
      have v₀ := ih (j+1) (by omega) b (1+m+1) hb hb' vb ((left.thenAdd c).thenAdd right)
      exact v₀.more w.pos (by omega)
  exact use (d.N-i) i (by omega) x p hx hx' hy a

def factor (N : ℕ) := 2*((N-1)/2)+1

theorem Walk.count (w : d.Walk R v) : d.Cost R v (factor d.N) 0 d.L := by
  obtain ⟨z,hz,hz',vz⟩ := w.cross
  obtain ⟨j,hj,lower,upper⟩ := d.place hz hz'
  rcases le_or_gt (2*j+1) (factor d.N) with h|h
  · obtain ⟨b,hb,hb',vb⟩ := w.preimage hj.le
    have o := w.reflect hb hz' (vb.le.trans (lower.trans vz.ge))
    have l : 0 ≤ d.T j := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le _))
    have e := w.forwardMatch hj (x:=d.T j) le_rfl lower upper
    have g := w.reverseMatch hj hz o hb' vb.ge (vz.trans_le upper)
    have mid := w.pay l (lower.trans o) hb' j (by linarith only [e,g])
    exact (w.down hj.le hb hb' vb mid).more w.pos (by omega)
  · obtain ⟨a,ha,ha',va⟩ := w.preimage hj
    have o := w.reflect hz ha' ((vz.trans_le upper).trans va.ge)
    have u : d.T (j+1) ≤ d.L := d.ordered.monotone hj
    have e := w.reverseMatch hj ha o hz' (lower.trans vz.ge) va.le
    have g := w.forwardMatch hj lower upper le_rfl
    have mid := w.pay ha (o.trans upper) u j (by linarith only [e,g])
    apply (w.up hj ha ha' va mid).more w.pos
    have hn := d.pos
    unfold factor at *
    omega

theorem Walk.paid (w : d.Walk R v) : d.Paid R (factor d.N) d.L 0 := by
  have a : d.Paid R 0 0 (v 0) := by rw [w.start];exact beginAt _ _
  simpa only [Nat.zero_add,w.finish] using w.count 0 a

end
end Diode.Bands.Table

