import PulseThermal.FreeCompare

/-! Weighted mean-value steps for the operator f ↦ f' + q f.
Applying four steps to a signed perturbation quantifies the alternation
obstruction. Each endpoint time can be removed separately. -/
noncomputable section
open Set
namespace PulseThermal.Free

def Drift (q : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (g x - q*f x) x

variable {q p z x y a b c u v A B C : ℝ} {f g h k m : ℝ → ℝ}

theorem Drift.weight (hf : Drift q f g) :
    slopeStep (fun t => f t * Real.exp (q*t)) g (-q) := by
  intro t
  convert (hf t).mul (expRate q t) using 1
  ring_nf

theorem Drift.up (hf : Drift q f g) (hxy : x < y) (hx : f x ≤ 0) (hy : 0 ≤ f y) :
    ∃ t ∈ Ioo x y, 0 ≤ g t :=
  hf.weight.up hxy ((mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans
    (mul_nonneg hy (Real.exp_pos _).le))

theorem Drift.down (hf : Drift q f g) (hxy : x < y) (hx : 0 ≤ f x) (hy : f y ≤ 0) :
    ∃ t ∈ Ioo x y, g t ≤ 0 :=
  hf.weight.down hxy ((mul_nonpos_of_nonpos_of_nonneg hy (Real.exp_pos _).le).trans
    (mul_nonneg hx (Real.exp_pos _).le))

theorem Drift.adjust (hf : Drift q f g) (hh : Drift q h k) (δ : ℝ) :
    Drift q (fun t => f t-δ*h t) (fun t => g t-δ*k t) := by
  intro t
  convert (hf t).sub ((hh t).const_mul δ) using 1
  ring

theorem descend {l t r s : ℝ} (d₀ : Drift 0 f g) (d₁ : Drift p g h)
    (d₂ : Drift p h k) (d₃ : Drift q k m)
    (hl : 0 < l) (ht : l < t) (hr : t < r) (hs : r < s)
    (h0 : f 0 ≤ 0) (h1 : 0 ≤ f l) (h2 : f t ≤ 0)
    (h3 : 0 ≤ f r) (h4 : f s ≤ 0) :
    ∃ z ∈ Ioo 0 s, m z ≤ 0 := by
  obtain ⟨a₀,ha₀,ga₀⟩ := d₀.up hl h0 h1
  obtain ⟨a₁,ha₁,ga₁⟩ := d₀.down ht h1 h2
  obtain ⟨a₂,ha₂,ga₂⟩ := d₀.up hr h2 h3
  obtain ⟨a₃,ha₃,ga₃⟩ := d₀.down hs h3 h4
  obtain ⟨b₀,hb₀,gb₀⟩ := d₁.down (ha₀.2.trans ha₁.1) ga₀ ga₁
  obtain ⟨b₁,hb₁,gb₁⟩ := d₁.up (ha₁.2.trans ha₂.1) ga₁ ga₂
  obtain ⟨b₂,hb₂,gb₂⟩ := d₁.down (ha₂.2.trans ha₃.1) ga₂ ga₃
  obtain ⟨c₀,hc₀,gc₀⟩ := d₂.up (hb₀.2.trans hb₁.1) gb₀ gb₁
  obtain ⟨c₁,hc₁,gc₁⟩ := d₂.down (hb₁.2.trans hb₂.1) gb₁ gb₂
  obtain ⟨w,hw,gw⟩ := d₃.down (hc₀.2.trans hc₁.1) gc₀ gc₁
  exact ⟨w,⟨((ha₀.1.trans hb₀.1).trans hc₀.1).trans hw.1,
    ((hw.2.trans hc₁.2).trans hb₂.2).trans ha₃.2⟩,gw⟩

def shift1 (u v b c B C p z : ℝ) :=
  -b*u*Real.exp (-u*z)-c*v*Real.exp (-v*z)+(C-p*(B+C*z))*Real.exp (-p*z)
def shift2 (u v b c C p z : ℝ) :=
  -b*u*(p-u)*Real.exp (-u*z)-c*v*(p-v)*Real.exp (-v*z)-p*C*Real.exp (-p*z)
def shift3 (u v b c p z : ℝ) :=
  -b*u*(p-u)^2*Real.exp (-u*z)-c*v*(p-v)^2*Real.exp (-v*z)
def shift4 (u v b c p q z : ℝ) :=
  -b*u*(p-u)^2*(q-u)*Real.exp (-u*z)-c*v*(p-v)^2*(q-v)*Real.exp (-v*z)

theorem shift_one : Drift 0 (difference u v a b c A B C p) (shift1 u v b c B C p) := by
  intro t
  have l := (((expRate (-u) t).const_mul b).const_add a).add ((expRate (-v) t).const_mul c)
  have r := ((((hasDerivAt_id' t).const_mul C).const_add B).mul (expRate (-p) t)).const_sub A
  convert l.sub r using 1
  unfold shift1
  ring

theorem shift_two : Drift p (shift1 u v b c B C p) (shift2 u v b c C p) := by
  intro t
  have l := ((expRate (-u) t).const_mul (-b*u)).sub ((expRate (-v) t).const_mul (c*v))
  have r := (((((hasDerivAt_id' t).const_mul C).const_add B).const_mul p).const_sub C).mul
    (expRate (-p) t)
  convert l.add r using 1
  unfold shift1 shift2
  ring

theorem shift_three : Drift p (shift2 u v b c C p) (shift3 u v b c p) := by
  intro t
  have l := ((expRate (-u) t).const_mul (-b*u*(p-u))).sub
    ((expRate (-v) t).const_mul (c*v*(p-v)))
  convert l.sub ((expRate (-p) t).const_mul (p*C)) using 1
  unfold shift2 shift3
  ring

theorem shift_four : Drift q (shift3 u v b c p) (shift4 u v b c p q) := by
  intro t
  have l := ((expRate (-u) t).const_mul (-b*u*(p-u)^2)).sub
    ((expRate (-v) t).const_mul (c*v*(p-v)^2))
  convert l using 1
  unfold shift3 shift4
  ring

end PulseThermal.Free
