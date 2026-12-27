import Family

/-! No two materials from the family can give the gain, even on graphs
with unrestricted topology. This proof uses a two-field version of the
integral-envelope comparison, specialized to finite graphs. -/

namespace Diode
noncomputable section
open Material

section General
variable {V : Type} {K : Material → ℝ → ℝ} {L : ℝ} {lo hi : V}
  {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}

/-- The bound also works when only the laws on the edges actually used
satisfy a common comparison. -/
theorem Device.local_secant (net : Device K L lo hi u v es f r)
    (F G : ℝ → ℝ → ℝ)
    (cert : ∀ e ∈ es, ∀ x y X Y : ℝ,
      (K e.m X - K e.m x) * (F X Y - F x y) +
      (K e.m Y - K e.m y) * (G X Y - G x y) ≤ 0) :
    f * (F L 0 - F 0 L) ≤ r * (G L 0 - G 0 L) := by
  let P := fun z => F (u z) (v z)
  let Q := fun z => G (u z) (v z)
  have sum : ∀ l : List (Bond V), (∀ e ∈ l, e ∈ es) →
      action Bond.f P l ≤ action Bond.r Q l := by
    intro l
    induction l with
    | nil => simp [action]
    | cons e tail ih =>
      intro ok
      have he := ok e (List.mem_cons_self ..)
      obtain ⟨w, hw, hf, hr⟩ := net.physical e he
      have c := cert e he (u e.a) (v e.a) (u e.b) (v e.b)
      rw [action,action,hf,hr]
      refine add_le_add ?_ (ih (fun e he' => ok e (List.mem_cons_of_mem _ he')))
      unfold P Q
      linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le c]
  have h := sum es (by intros; assumption)
  rw [net.forward, net.reverse] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := net.data
  simpa only [P, Q, h₁, h₂, h₃, h₄] using h

def Sandwich (U P B : ℝ → ℝ) (c : ℝ) :=
  ∀ x X, x ≤ X → B X - B x ≤ c*(P X-P x) ∧ c*(P X-P x) ≤ U X-U x

private theorem sqpart {U P B : ℝ → ℝ} {c : ℝ} (h : Sandwich U P B c)
    (hb : Monotone B) (x X : ℝ) :
    0 ≤ (c*(P X-P x))*((U X-U x) - c*(P X-P x)) ∧
    0 ≤ (B X-B x)*(c*(P X-P x) - (B X-B x)) := by
  have dir {y Y : ℝ} (hy : y ≤ Y) :
      0 ≤ (c*(P Y-P y))*((U Y-U y) - c*(P Y-P y)) ∧
      0 ≤ (B Y-B y)*(c*(P Y-P y) - (B Y-B y)) := by
    have t := sub_nonneg.mpr (hb hy)
    have r := h y Y hy
    exact ⟨mul_nonneg (t.trans r.1) (sub_nonneg.mpr r.2), mul_nonneg t (sub_nonneg.mpr r.1)⟩
  rcases le_total x X with hx|hx
  · exact dir hx
  · exact ⟨(dir hx).1.trans_eq (by ring), (dir hx).2.trans_eq (by ring)⟩

theorem Device.envelope (net : Device K L lo hi u v es f r)
    (U B : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (hb : Monotone B)
    (hd : 0 < B L - B 0) (hm : U L - U 0 = h * (B L - B 0))
    (pair : ∀ e ∈ es, ∃ c, 0 < c ∧ Sandwich U (K e.m) B c) : f ≤ h*r := by
  let F := fun x y => -U x - 2*h*B y
  let G := fun (_ : ℝ) y => -(h^2)*B y
  have b : f * (F L 0 - F 0 L) ≤ r * (G L 0 - G 0 L) := by
    apply net.local_secant
    intro e he x y X Y
    obtain ⟨c,hc,H⟩ := pair e he
    have hx := (sqpart H hb x X).1
    have hy := (sqpart H hb y Y).2
    have hz := sq_nonneg (c*(K e.m X - K e.m x) + h*(B Y-B y))
    apply nonpos_of_mul_nonpos_right _ hc
    unfold F G
    linarith only [hx, mul_nonneg (sq_nonneg h) hy, hz]
  have p : F L 0 - F 0 L = h*(B L-B 0) := by unfold F; linarith only [hm]
  have q : G L 0 - G 0 L = h*(h*(B L-B 0)) := by unfold G; ring
  rw [p,q, ← mul_assoc r h, mul_comm r h] at b
  exact le_of_mul_le_mul_right b (mul_pos hh hd)

end General
namespace Family

variable {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)}
  {f r h : ℝ}

private theorem orderK (hh : 1 < h) (x X : ℝ) (hx : x ≤ X) :
    K h A X - K h A x ≤ K h B X - K h B x ∧
    K h B X - K h B x ≤ K h C X - K h C x ∧
    K h C X - K h C x ≤ h^3 * (K h A X - K h A x) := by
  have ad : a h ≤ d h := le_add_of_nonneg_right (by positivity)
  have hq := (family_match hh).hq
  have h₁ := mul_le_mul_of_nonneg_left (ramp_mono ad hx) hq
  have h₂ := mul_le_mul_of_nonneg_left (hp_mono (d h) hx) hq
  have h₃ : hp (a h) X - hp (a h) x ≤ X - x := by
    rcases le_total X (a h) with t|t
    · rw [hp_low t,hp_low (hx.trans t)]
      linarith
    · rw [hp_high t]
      have : x - a h ≤ hp (a h) x := le_max_left _ _
      linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ hq
  simp only [K,law,ramp] at h₁ ⊢
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₄]⟩

private theorem mass (hh : 1 < h) :
    K h B (L h) - K h B 0 = h * (K h A (L h) - K h A 0) ∧
    K h C (L h) - K h C 0 = h * (K h B (L h) - K h B 0) := by
  have m := family_match hh
  have ad := m.hat.trans m.htd
  have dl := m.hds.trans m.hsL
  simp only [K,law,ramp,hp_low m.ha,hp_low (m.ha.trans ad),
    hp_high dl,hp_high (ad.trans dl)]
  unfold L d a
  constructor <;> ring

/-- Arbitrary graph topology. Only one of the three material labels
must be absent. Linear contacts can be modeled as A links if A is allowed. -/
theorem two_materials (hh : 1 < h)
    (net : Device (K h) (L h) lo hi u v es f r)
    (absent : ∃ m, ∀ e ∈ es, e.m ≠ m) : f ≤ h*r := by
  have hp : 0 < h := lt_trans zero_lt_one hh
  have mat := family_match hh
  have hL : 0 < L h := by unfold L d a; positivity
  have mono := law_strict (mat.hat.trans mat.htd) mat.hq
  obtain ⟨i,hi'⟩ := absent
  cases i with
  | A =>
    apply net.envelope (K h C) (K h B) hp (mono B).monotone
      (sub_pos.mpr (mono B hL)) (mass hh).2
    intro e he
    refine ⟨1,zero_lt_one,?_⟩
    intro x X hx
    have bc := (orderK hh x X hx).2.1
    have bad := hi' e he
    cases z : e.m with
    | A => exact False.elim (bad z)
    | B => simpa only [one_mul] using And.intro (le_refl _) bc
    | C => simpa only [one_mul] using And.intro bc (le_refl _)
  | B =>
    apply net.envelope (fun x => h^3 * K h A x) (K h C) hp (mono C).monotone
      (sub_pos.mpr (mono C hL))
    · rw [← mul_sub, (mass hh).2, (mass hh).1]
      ring
    · intro e he
      have bad := hi' e he
      cases z : e.m with
      | A =>
        refine ⟨h^3, by positivity, ?_⟩
        intro x X hx
        exact ⟨(orderK hh x X hx).2.2, by dsimp; rw [mul_sub]⟩
      | B => exact False.elim (bad z)
      | C =>
        refine ⟨1,zero_lt_one,?_⟩
        intro x X hx
        simp only [one_mul, ← mul_sub, le_refl, true_and]
        exact (orderK hh x X hx).2.2
  | C =>
    apply net.envelope (K h B) (K h A) hp (mono A).monotone
      (sub_pos.mpr (mono A hL)) (mass hh).1
    intro e he
    refine ⟨1,zero_lt_one,?_⟩
    intro x X hx
    have ab := (orderK hh x X hx).1
    have bad := hi' e he
    cases z : e.m with
    | A => simpa only [one_mul] using And.intro (le_refl _) ab
    | B => simpa only [one_mul] using And.intro ab (le_refl _)
    | C => exact False.elim (bad z)

end Family
end
end Diode

