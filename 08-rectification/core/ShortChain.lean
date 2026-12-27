import RodCount

/-! A central same-band portion can be attached to either neighbouring rod. -/
namespace Diode.Bands
noncomputable section

variable {ι : Type} {K : ι → ℝ → ℝ} {v : ℝ → ℝ} {R x X z : ℝ}
variable {n p t : ℕ}

/-- A portion free for every label can be joined without using a new rod. -/
def Budget (K : ι → ℝ → ℝ) (v : ℝ → ℝ) (R : ℝ) (n : ℕ) (x X : ℝ) :=
  (∀ m, field K v R m x = field K v R m X) ∨ ∃ q, q ≤ n ∧ Trace K v R q x X

theorem Budget.mono (h : Budget K v R n x X) (le : n ≤ t) :
    Budget K v R t x X := by
  rcases h with e|⟨q,u,w⟩
  · exact Or.inl e
  · exact Or.inr ⟨q,u.trans le,w⟩

theorem Budget.join (h : Budget K v R n x z) (j : Budget K v R p z X)
    (l : x < z) (r : z < X) (le : n+p ≤ t) : Budget K v R t x X := by
  rcases h with a|⟨q,u,w⟩ <;> rcases j with b|⟨k,s,v'⟩
  · exact Or.inl (fun m => (a m).trans (b m))
  · exact Or.inr ⟨k,by omega,v'.extendLeft l a⟩
  · exact Or.inr ⟨q,by omega,w.extendRight r b⟩
  · exact Or.inr ⟨q+k,by omega,w.join v'⟩

/-- The rectangle spans k-i forward lines and j-l reverse lines.
If it meets the diagonal in index space we can save one rod. -/
def cost (i j k l : ℕ) := k-i+(j-l)+(if i ≤ j ∧ l ≤ k then 0 else 1)

namespace Table
variable {d : Table ι} {i j k l : ℕ}

theorem locate (d : Table ι) (o : l ≤ j)
    (h : d.T l ≤ z) (e : z ≤ d.T (j+1)) :
    ∃ r, l ≤ r ∧ r ≤ j ∧ d.T r ≤ z ∧ z ≤ d.T (r+1) := by
  induction j with
  | zero => have a : l=0 := by omega
            exact ⟨0,o,le_rfl,by rwa [← a],e⟩
  | succ j ih =>
    rcases le_or_gt (d.T (j+1)) z with a|a
    · exact ⟨j+1,o,le_rfl,a,e⟩
    have b : l ≤ j := by
      by_contra t
      exact (not_le.mpr a) ((d.ordered.monotone (by omega : j+1 ≤ l)).trans h)
    obtain ⟨r,c,p,g,v⟩ := ih b a.le
    exact ⟨r,c,by omega,g,v⟩

variable [Fintype ι] [Nonempty ι]

theorem Walk.oneCell (w : d.Walk R v) (hi : i < d.N) (hj : j < d.N)
    (hx : d.T i ≤ x) (o : x < X) (hX : X ≤ d.T (i+1))
    (hy : d.T j ≤ v X) (hY : v x ≤ d.T (j+1)) :
    Budget d.K v R (cost i j i j) x X := by
  have a : 0 ≤ x := d.zero.ge.trans ((d.ordered.monotone (Nat.zero_le i)).trans hx)
  have b : X ≤ d.L := hX.trans (d.ordered.monotone hi)
  have s := w.dec a o b
  have e := w.rectangle hi hj hx o hX hy hY
  have tight (m : ι) (matchRate : d.k m i/d.k m j=d.A i j) :
      field d.K v R m x=field d.K v R m X := by
    have r := e
    rw [← matchRate,div_mul_eq_mul_div,div_eq_iff (d.kp _ _).ne'] at r
    have p := d.cell m hi hx (o.le.trans hX) (hx.trans o.le) hX
    have q := d.cell m hj hy (s.le.trans hY) (hy.trans s.le) hY
    unfold field
    linarith only [r,p,congrArg (fun z => R*z) q]
  by_cases k : i=j
  · subst j
    exact Or.inl (fun m => tight m (by rw [d.diagonal,div_self (d.kp _ _).ne']))
  exact Or.inr ⟨1,by unfold cost;split <;> omega,.seg (d.pick i j) o (tight _ rfl)⟩

private theorem costX (a : i < k) (b : l ≤ t) (c : t ≤ j) :
    cost i j i t + cost (i+1) t k l ≤ cost i j k l := by
  unfold cost;split_ifs <;> omega

private theorem costY (a : l < j) :
    cost i j i (l+1) + cost i l i l ≤ cost i j i l := by
  unfold cost;split_ifs <;> omega

theorem Walk.budget (w : d.Walk R v) (n : ℕ)
    (u : i ≤ k) (t' : l ≤ j) (hk : k < d.N) (hj : j < d.N)
    (hx : d.T i ≤ x) (o : x < X) (hX : X ≤ d.T (k+1))
    (hy : d.T l ≤ v X) (hY : v x ≤ d.T (j+1))
    (depth : k-i+(j-l) ≤ n) : Budget d.K v R (cost i j k l) x X := by
  induction n generalizing i j k l x X with
  | zero =>
    have a : k=i := by omega
    have b : l=j := by omega
    subst k;subst l
    exact w.oneCell hk hj hx o hX hy hY
  | succ n ih =>
    have a : 0 ≤ x := d.zero.ge.trans ((d.ordered.monotone (Nat.zero_le i)).trans hx)
    have b : X ≤ d.L := hX.trans (d.ordered.monotone hk)
    rcases u.eq_or_lt with e|e
    · subst k
      rcases t'.eq_or_lt with t|t
      · subst l;exact w.oneCell hk hj hx o hX hy hY
      rcases le_or_gt (d.T (l+1)) (v X) with r|r
      · apply (ih u t hk hj hx o hX r hY (by omega)).mono
        unfold cost;split_ifs <;> omega
      rcases le_or_gt (v x) (d.T (l+1)) with s|s
      · apply (w.oneCell hk (t.trans hj) hx o hX hy s).mono
        unfold cost;split_ifs <;> omega
      obtain ⟨z,hz,q⟩ := intermediate_value_Icc' o.le w.cont.continuousOn
        (show d.T (l+1) ∈ Set.Icc (v X) (v x) from ⟨r.le,s.le⟩)
      have left : x < z := hz.1.lt_of_ne (by intro h; rw [← h] at q;linarith)
      have right : z < X := hz.2.lt_of_ne (by intro h; rw [h] at q;linarith)
      exact (ih u t hk hj hx left (right.le.trans hX) q.ge hY (by omega)).join
        (w.oneCell hk (t.trans hj) (hx.trans left.le) right hX hy q.le) left right (costY t)
    rcases le_or_gt (d.T (i+1)) x with g|g
    · apply (ih e t' hk hj g o hX hy hY (by omega)).mono
      unfold cost;split_ifs <;> omega
    rcases le_or_gt X (d.T (i+1)) with q|q
    · apply (ih le_rfl t' (e.trans hk) hj hx o q hy hY (by omega)).mono
      unfold cost;split_ifs <;> omega
    obtain ⟨r,rl,rj,rlow,rhigh⟩ := d.locate t'
      (hy.trans (w.anti (a.trans g.le) q.le b)) ((w.anti a g.le (q.le.trans b)).trans hY)
    exact (ih le_rfl rj (e.trans hk) hj hx g le_rfl rlow hY (by omega)).join
      (ih e rl hk (rj.trans_lt hj) le_rfl q hX hy rhigh (by omega)) g q (costX e rl rj)

theorem Walk.short (w : d.Walk R v) : ∃ p, p ≤ max 1 (2*(d.N-1)) ∧
    Sized d.K false p 0 d.L d.L 0 R 1 := by
  have u := d.pos
  have e : d.N-1+1=d.N := by omega
  have h : d.L ≤ d.T (d.N-1+1) := by rw [e];exact le_rfl
  have q := w.budget (2*d.N) (Nat.zero_le (d.N-1)) (Nat.zero_le (d.N-1))
    (by omega) (by omega) d.zero.le d.Lpos h (d.zero.le.trans w.finish.ge)
    (w.start.le.trans h) (by omega)
  have build (p : ℕ) (t : Trace d.K v R p 0 d.L) : Sized d.K false p 0 d.L d.L 0 R 1 := by
    simpa only [w.start,w.finish] using t.realise d.strict (fun _ _ a b c => w.dec a b c)
  rcases q with f|⟨p,g,t⟩
  · let m := Classical.choice (inferInstance : Nonempty ι)
    exact ⟨1,le_max_left _ _,build 1 (.seg m d.Lpos (f m))⟩
  exact ⟨p,by unfold cost at g;split at g <;> omega,build p t⟩

theorem compact (d : Table ι) : ∃ (R : ℝ) (p : ℕ), d.Optimal R ∧
    p ≤ max 1 (2*(d.N-1)) ∧ Sized d.K false p 0 d.L d.L 0 R 1 := by
  obtain ⟨R,v,w⟩ := d.path
  obtain ⟨p,k,t⟩ := w.short
  exact ⟨R,p,⟨w.pos,t.chain,fun _ _ h hf hr => ratio_le hf hr (w.ceiling h)
    (w.ceiling h.flip)⟩,k,t⟩

end Table
end
end Diode.Bands

