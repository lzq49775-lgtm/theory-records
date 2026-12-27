import ShortChain

/-! Strictly alternating labels along a saturated path force distinct rods. -/
namespace Diode.Bands
noncomputable section
open Table

variable {K : Bool → ℝ → ℝ} {v : ℝ → ℝ} {R : ℝ} {n p i j : ℕ}
variable {x y X Y : ℝ}

structure Marks (K : Bool → ℝ → ℝ) (v : ℝ → ℝ) (R : ℝ) (n : ℕ)
    (z : ℕ → ℝ) (label : ℕ → Bool) : Prop where
  inc : StrictMono z
  alt : ∀ i, label i ≠ label (i+1)
  step : ∀ i < n, ∀ m a b, z i ≤ a → a < b → b ≤ z (i+1) →
    field K v R m b ≤ field K v R m a ∧
    (m = label i → field K v R m a = field K v R m b) ∧
    (b = z (i+1) → field K v R m a = field K v R m b → m = label i)

namespace Marks
variable {z : ℕ → ℝ} {label : ℕ → Bool}

theorem wall (h : Marks K v R n z label) (m : Bool)
    (hx : z 0 ≤ x) (o : x ≤ X) (hX : X ≤ z n) :
    field K v R m X ≤ field K v R m x := by
  rcases o.eq_or_lt with q|q
  · rw [q]
  exact traverse (P := fun a b => field K v R m b ≤ field K v R m a)
    h.inc (fun _ _ _ _ _ l r => r.trans l)
    (fun i hi a b l e r => (h.step i hi m a b l e r).1) hx q hX

theorem path (h : Marks K v R n z label) (hp : 0 < p) (le : p ≤ n) :
    Trace K v R p (z 0) (z p) := by
  induction p with
  | zero => omega
  | succ p ih =>
    have o := h.inc (Nat.lt_succ_self p)
    have a := (h.step p le (label p) _ _ le_rfl o le_rfl).2.1 rfl
    have s := Trace.seg (label p) o a
    rcases Nat.eq_zero_or_pos p with e|e
    · subst p;exact s
    exact .join (ih e (by omega)) s

private theorem place (inc : StrictMono z) (a : z 0 ≤ x) (b : x ≤ z n) :
    ∃ i, i ≤ n ∧ z i ≤ x ∧ x < z (i+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,a,b.trans_lt (inc (by decide : 0 < 1))⟩
  | succ n ih =>
    rcases le_or_gt (z (n+1)) x with t|t
    · exact ⟨n+1,le_rfl,t,b.trans_lt (inc (Nat.lt_succ_self _))⟩
    rcases le_total (z n) x with u|u
    · exact ⟨n,by omega,u,t⟩
    obtain ⟨i,c,d,e⟩ := ih u
    exact ⟨i,by omega,d,e⟩

private theorem seen (h : Marks K v R n z label)
    (hx : z 0 ≤ x) (hX : X ≤ z n) {m : Bool}
    (eq : field K v R m x = field K v R m X)
    (a : x < z (i+1)) (b : z (i+1) ≤ X) : m = label i := by
  have u : i < n := h.inc.le_iff_le.mp (b.trans hX)
  have e := h.inc (Nat.lt_succ_self i)
  have r : max x (z i) < z (i+1) := max_lt a e
  have left := h.wall m hx (le_max_left x (z i)) (r.le.trans (b.trans hX))
  have right := h.wall m (hx.trans a.le) b hX
  have t := h.step i u m _ _ (le_max_right x (z i)) r le_rfl
  exact t.2.2 rfl (le_antisymm (left.trans (eq.le.trans right)) t.1)

theorem count (h : Marks K v R n z label) (w : Trace K v R p x X)
    (hx : z 0 ≤ x) (hX : X ≤ z n) (a : x < z (i+1)) (b : z j ≤ X) : j ≤ i+p := by
  induction w generalizing i j with
  | @seg m x X o e =>
    by_contra t
    have g : z (i+1+1) ≤ X := (h.inc.monotone (by omega : i+1+1 ≤ j)).trans b
    have s := h.inc (Nat.lt_succ_self (i+1))
    have u := h.seen hx hX e a (s.le.trans g)
    have v := h.seen hx hX e (a.trans s) g
    exact h.alt i (u.symm.trans v)
  | @join x y X p q left right l r =>
    have u := hx.trans left.order.le
    have t := right.order.le.trans hX
    obtain ⟨k,_,c,d⟩ := place h.inc u t
    have one := l hx t a c
    have two := r u hX d b
    omega

theorem necessary (h : Marks K v R n z label) (hk : ∀ m, StrictMono (K m))
    (hr : 0 < R) (zero : z 0 = 0) (first : v 0 = z n) (last : v (z n)=0)
    {f r : ℝ} (d : Sized K true p 0 (z n) (z n) 0 f r)
    (hf : 0 < f) (hq : 0 < r) (e : ratio f r=R) : n ≤ p := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · omega
  have o := zero.ge.trans_lt (h.inc hn)
  have bound {F Q : ℝ} (net : Sized K true p 0 (z n) (z n) 0 F Q)
      (eq : F=R*Q) : n ≤ p := by
    obtain ⟨_,_,q,u,s⟩ := net.tight hk hr
      (fun m _ _ a => h.wall m (zero.le.trans a))
      le_rfl o le_rfl first.le last.ge eq
    have g := h.count (i:=0) s zero.le le_rfl (zero.ge.trans_lt (h.inc Nat.zero_lt_one)) le_rfl
    omega
  unfold ratio at e
  rcases le_total f r with k|k
  · rw [max_eq_right k,min_eq_left k,div_eq_iff hf.ne'] at e
    exact bound d.flip e
  rw [max_eq_left k,min_eq_right k,div_eq_iff hq.ne'] at e
  exact bound d e

end Marks
end
end Diode.Bands

