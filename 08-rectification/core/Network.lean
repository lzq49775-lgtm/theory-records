import Series

/-! A network certificate uses a single positive conductance multiplier
for the two experiments on every bond.  Weak Kirchhoff balance for all
test functions is equivalent to nodal balance, including terminal flow. -/

namespace Diode
noncomputable section

structure Bond (V : Type) where
  a : V
  b : V
  m : Material
  f : ℝ
  r : ℝ

variable {V : Type}

def Bond.valid (K : Material → ℝ → ℝ) (u v : V → ℝ) (e : Bond V) : Prop :=
  ∃ w : ℝ, 0 < w ∧
    e.f = w * (K e.m (u e.b) - K e.m (u e.a)) ∧
    e.r = w * (K e.m (v e.a) - K e.m (v e.b))

theorem Bond.of_cross {K : Material → ℝ → ℝ} {u v : V → ℝ} {e : Bond V}
    (hf : 0 < e.f) (hu : K e.m (u e.a) < K e.m (u e.b))
    (h : e.r * (K e.m (u e.b) - K e.m (u e.a)) =
      e.f * (K e.m (v e.a) - K e.m (v e.b))) : Bond.valid K u v e := by
  have hp := sub_pos.mpr hu
  refine ⟨_, div_pos hf hp, (div_mul_cancel₀ _ hp.ne').symm, ?_⟩
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hp.ne').mpr h

def action (J : Bond V → ℝ) (φ : V → ℝ) : List (Bond V) → ℝ
  | [] => 0
  | e :: es => J e * (φ e.b - φ e.a) + action J φ es

structure Device (K : Material → ℝ → ℝ) (L : ℝ) (lo hi : V) (u v : V → ℝ)
    (es : List (Bond V)) (f r : ℝ) : Prop where
  data : u lo = 0 ∧ u hi = L ∧ v lo = L ∧ v hi = 0
  range : ∀ z, 0 ≤ u z ∧ u z ≤ L ∧ 0 ≤ v z ∧ v z ≤ L
  physical : ∀ e ∈ es, Bond.valid K u v e
  forward : ∀ φ, action Bond.f φ es = f * (φ hi - φ lo)
  reverse : ∀ φ, action Bond.r φ es = r * (φ hi - φ lo)

variable {K : Material → ℝ → ℝ} {L : ℝ} {lo hi : V} {u v : V → ℝ}
  {es : List (Bond V)} {f r : ℝ}

/-- Secant form of a two-field certificate, directly usable on finite graphs.
It does not require the two edge currents to have any prescribed signs. -/
theorem Device.secant (net : Device K L lo hi u v es f r)
    (F G : ℝ → ℝ → ℝ)
    (cert : ∀ (m : Material) (x y x' y' : ℝ),
      (0 ≤ x ∧ x ≤ L ∧ 0 ≤ y ∧ y ≤ L) →
      (0 ≤ x' ∧ x' ≤ L ∧ 0 ≤ y' ∧ y' ≤ L) →
      (K m x' - K m x) * (F x' y' - F x y) +
      (K m y' - K m y) * (G x' y' - G x y) ≤ 0) :
    f * (F L 0 - F 0 L) ≤ r * (G L 0 - G 0 L) := by
  let P := fun z => F (u z) (v z)
  let Q := fun z => G (u z) (v z)
  have sum : ∀ l : List (Bond V), (∀ e ∈ l, Bond.valid K u v e) →
      action Bond.f P l ≤ action Bond.r Q l := by
    intro l
    induction l with
    | nil => simp [action]
    | cons e tail ih =>
      intro ok
      obtain ⟨w, hw, hf, hr⟩ := ok e (List.mem_cons_self ..)
      have c := cert e.m _ _ _ _ (net.range e.a) (net.range e.b)
      rw [action, action, hf, hr]
      refine add_le_add ?_ (ih (fun e he => ok e (List.mem_cons_of_mem _ he)))
      unfold P Q
      linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le c]
  have h := sum es net.physical
  rw [net.forward, net.reverse] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := net.data
  simpa only [P, Q, h₁, h₂, h₃, h₄] using h

end
end Diode

