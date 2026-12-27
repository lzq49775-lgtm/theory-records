import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A normalized heat-exchanger train, unit prices, zero shifted feed temperature.
The list runs backwards: t :: l applies t to the outlet of the prefix l.
Stage data can include parameters shared between the two laws.
A and L are the temperature fractions r, D is the derivative of F(w) = w r(w).
-/
noncomputable section
namespace Adjust

variable {σ : Type*} (H : σ → ℝ) (A L D : σ → ℝ → ℝ)

def out (h r T : ℝ) := T + r * (h - T)

def temp : List σ → ℝ → ℝ
  | [], _ => 0
  | t :: l, w => out (H t) (A t w) (temp l w)

def V (l : List σ) (w : ℝ) := w * temp H A l w

def F (t : σ) (w : ℝ) := w * A t w

def marginal : List σ → ℝ → ℝ
  | [], _ => 0
  | t :: l, w =>
    (1 - A t w) * marginal l w + A t w * temp H A l w + D t w * (H t - temp H A l w)

/-- Checks needed for the comparison. Any hot-outlet bounds are additional. -/
def Heating : List σ → ℝ → Prop
  | [], _ => True
  | t :: l, w =>
    Heating l w ∧ temp H A l w < H t ∧ 0 < A t w ∧ A t w < 1

def Falling (t : σ) := ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → A t v ≤ A t u

def RateDerivative (t : σ) (s : ℝ) :=
  ∃ d, HasDerivAt (A t) d s ∧ D t s = A t s + s * d

def blend (a s : ℝ) := 1 + a * (s - 1)

variable {H A L D} {a s w : ℝ} {l : List σ}

theorem blend_pos (ha : 0 < a) (hb : a < 1) (hs : 0 < s) : 0 < blend a s := by
  unfold blend
  linarith only [hb, mul_pos ha hs]

theorem V_step (H : σ → ℝ) (A : σ → ℝ → ℝ) (t : σ) (l : List σ) (w : ℝ) :
    V H A (t :: l) w = (1 - A t w) * V H A l w + F A t w * H t := by
  simp only [V, temp, out, F]
  ring

theorem F_deriv {t : σ} (hd : RateDerivative A D t s) :
    HasDerivAt (F A t) (D t s) s := by
  obtain ⟨d, h, e⟩ := hd
  rw [e]
  convert (hasDerivAt_id' s).mul h using 1
  ring

/-- No approximation to the branch derivative is used. -/
theorem V_deriv (H : σ → ℝ) (hd : ∀ t ∈ l, RateDerivative A D t s) :
    HasDerivAt (V H A l) (marginal H A D l s) s := by
  induction l with
  | nil =>
    unfold V
    simpa [temp, marginal] using hasDerivAt_const s (0 : ℝ)
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp hd
    have hf := F_deriv ht
    obtain ⟨d, hr, e⟩ := ht
    rw [show V H A (t :: l) = fun u =>
        (1 - A t u) * V H A l u + F A t u * H t from funext (V_step H A t l)]
    convert (((hr.const_sub 1).mul (ih hl)).add (hf.mul_const (H t))) using 1
    simp only [marginal, V, e]
    ring

theorem nominal_match (H : σ → ℝ) (hm : ∀ t ∈ l, L t 1 = A t 1) :
    temp H L l 1 = temp H A l 1 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp hm
    rw [temp, temp, ht, ih hl]

theorem temp_falling (hs : 0 < s) (hsw : s ≤ w)
    (h : Heating H A l s) (m : ∀ t ∈ l, Falling A t) :
    temp H A l w ≤ temp H A l s := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp m
    obtain ⟨hp, hu, _, hr⟩ := h
    have hT := ih hp hl
    have h₁ := mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hT)
    have h₂ := mul_nonneg (sub_nonneg.mpr (ht hs hsw)) (sub_nonneg.mpr (hT.trans hu.le))
    simp only [temp, out]
    linarith only [h₁, h₂]

theorem marginal_bounds (h : Heating H A l s) (d : ∀ t ∈ l, 0 ≤ D t s ∧ D t s ≤ A t s) :
    0 ≤ marginal H A D l s ∧ marginal H A D l s ≤ temp H A l s := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons t l ih =>
    obtain ⟨⟨hd, hda⟩, hl⟩ := List.forall_mem_cons.mp d
    obtain ⟨hp, hu, hr, hb⟩ := h
    obtain ⟨hg, hT⟩ := ih hp hl
    have h₁ := sub_nonneg.mpr hb.le
    have h₂ := sub_nonneg.mpr hu.le
    simp only [marginal, temp, out]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg h₁ hg) (mul_nonneg hr.le (hg.trans hT)))
        (mul_nonneg hd h₂)
    · linarith only [mul_le_mul_of_nonneg_left hT h₁, mul_le_mul_of_nonneg_right hda h₂]

end Adjust
end

noncomputable section
namespace Adjust

variable {σ : Type*} {H : σ → ℝ} {A L : σ → ℝ → ℝ} {l : List σ} {s a : ℝ}

/-- A one-stage inequality, with no inlet temperature in it. -/
def Chord (A L : σ → ℝ → ℝ) (a s : ℝ) (t : σ) :=
  (1-a) * F A t 1 + a * F A t s ≤ F L t (blend a s)

/-- The identity is multiplied by z to avoid division at this step. -/
theorem chord_identity (a s h p q r T U W : ℝ) :
    let z := blend a s
    z * (z * out h r W - ((1-a) * out h p T + a * s * out h q U)) =
    z * (1-r) * (z * W - ((1-a) * T + a * s * U)) +
      (z*r - ((1-a) * p + a*s*q)) * ((1-a) * (h-T) + a*s * (h-U)) +
      a * (1-a) * s * ((p-q) * (T-U)) := by
  dsimp [blend, out]
  ring

theorem parallel_order (hs : 0 < s) (h₁ : Heating H A l 1) (hs' : Heating H A l s)
    (m : ∀ t ∈ l, Falling A t) {t : σ} (ht : Falling A t) :
    0 ≤ (A t 1 - A t s) * (temp H A l 1 - temp H A l s) := by
  rcases le_total 1 s with h | h
  · exact mul_nonneg (sub_nonneg.mpr (ht one_pos h))
      (sub_nonneg.mpr (temp_falling one_pos h h₁ m))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ht hs h))
      (sub_nonpos.mpr (temp_falling hs h hs' m))

/-- Lift local chords to an arbitrary finite cascade. The L law only needs a
bound r ≤ 1 at the damped rate. Its heating there is checked separately. -/
theorem train_chord (ha : 0 < a) (hb : a < 1) (hs : 0 < s)
    (h₁ : Heating H A l 1) (hs' : Heating H A l s) (m : ∀ t ∈ l, Falling A t)
    (hc : ∀ t ∈ l, Chord A L a s t) (hr : ∀ t ∈ l, L t (blend a s) ≤ 1) :
    (1-a) * V H A l 1 + a * V H A l s ≤ V H L l (blend a s) := by
  induction l with
  | nil => simp [V, temp]
  | cons t l ih =>
    obtain ⟨ht, hm⟩ := List.forall_mem_cons.mp m
    obtain ⟨hd, hd'⟩ := List.forall_mem_cons.mp hc
    obtain ⟨he, he'⟩ := List.forall_mem_cons.mp hr
    obtain ⟨h₀, hu, _⟩ := h₁
    obtain ⟨hp, hv, _⟩ := hs'
    have hz := blend_pos ha hb hs
    have hprev := ih h₀ hp hm hd' he'
    have hco := parallel_order hs h₀ hp hm ht
    simp only [Chord, F, one_mul, ← mul_assoc] at hd
    simp only [V, one_mul, ← mul_assoc] at hprev
    simp only [V, temp, one_mul, ← mul_assoc]
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hz
    rw [chord_identity]
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr he)) (sub_nonneg.mpr hprev))
        (mul_nonneg (sub_nonneg.mpr hd)
          (add_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hu.le))
            (mul_nonneg (mul_nonneg ha.le hs.le) (sub_nonneg.mpr hv.le)))))
      (mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb.le)) hs.le) hco)

end Adjust
end

noncomputable section
namespace Adjust

variable {σ : Type*} {H : σ → ℝ} {A L D : σ → ℝ → ℝ} {l : List σ} {s w : ℝ}

/-- Only the two evaluation points enter the upper estimate. -/
structure Support (A L D : σ → ℝ → ℝ) (s w : ℝ) (t : σ) : Prop where
  bounds : 0 ≤ D t s ∧ D t s ≤ A t s
  large : L t w ≤ A t w
  slope : F A t w ≤ F A t s + (w-s) * D t s

/-- Clipping makes the propagated coefficient nonnegative even if A at w
would not have a positive terminal difference. -/
theorem clip {t : σ} (hs : 0 < s) (hw : 0 < w) (hr : A t s ≤ 1) (hm : Falling A t) :
    0 ≤ (w-s) * (A t s - min 1 (A t w)) := by
  rcases le_total s w with h | h
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (le_trans (min_le_right _ _) (hm hs h)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (le_min hr (hm hw h)))

theorem support_identity (s w h p q r d T U g : ℝ) :
    s * out h p T + (w-s) * ((1-p)*g + p*T + d*(h-T)) - w * out h r U =
    (1-q) * (s*T + (w-s)*g - w*U) + (s*p + (w-s)*d - w*q) * (h-T) +
      (w-s) * (p-q) * (T-g) + w * (q-r) * (h-U) := by
  unfold out
  ring

/-- A need only be physical at s. There is no A heating hypothesis at w. -/
theorem train_support (hs : 0 < s) (hw : 0 < w)
    (hA : Heating H A l s) (hL : Heating H L l w)
    (m : ∀ t ∈ l, Falling A t) (c : ∀ t ∈ l, Support A L D s w t) :
    V H L l w ≤ V H A l s + (w-s) * marginal H A D l s := by
  induction l with
  | nil => simp [V, temp, marginal]
  | cons t l ih =>
    obtain ⟨ht, hm⟩ := List.forall_mem_cons.mp m
    obtain ⟨hd, hc⟩ := List.forall_mem_cons.mp c
    obtain ⟨ha, hu, _, hp⟩ := hA
    obtain ⟨hl, hv, _, hr⟩ := hL
    have hg := (marginal_bounds ha (fun i hi => (hc i hi).bounds)).2
    have hprev := ih ha hl hm hc
    have hclip := clip hs hw hp.le ht
    have hdom := le_min hr.le hd.large
    have htan := le_trans (mul_le_mul_of_nonneg_left (min_le_right 1 (A t w)) hw.le) hd.slope
    simp only [V, temp, marginal]
    apply sub_nonneg.mp
    rw [support_identity s w (H t) (A t s) (min 1 (A t w))]
    exact add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr hprev))
          (mul_nonneg (sub_nonneg.mpr htan) (sub_nonneg.mpr hu.le)))
        (mul_nonneg hclip (sub_nonneg.mpr hg)))
      (mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr hdom)) (sub_nonneg.mpr hv.le))

end Adjust
end

/-!
Nonincreasing, nonnegative prices. The physical prefix relation is IsSuffix
because lists are stored backwards. The difference of adjacent prices
weights the corresponding prefix. This also includes constant unit prices.
-/
noncomputable section
namespace Adjust

variable {σ : Type*} (H : σ → ℝ) (A : σ → ℝ → ℝ) (p : σ → ℝ)

/-- Price on each unit of heat exchanged at that stage. -/
def value : List σ → ℝ → ℝ
  | [], _ => 0
  | t :: l, w => value l w + p t * F A t w * (H t - temp H A l w)

/-- b is the price just beyond the final stage, set to 0 on a full branch. -/
def Descending : List σ → ℝ → Prop
  | [], _ => True
  | t :: l, b => b ≤ p t ∧ Descending l (p t)

def drops (f : List σ → ℝ) : List σ → ℝ → ℝ
  | [], _ => 0
  | t :: l, b => (p t - b) * f (t :: l) + drops f l (p t)

def grad (H : σ → ℝ) (A D : σ → ℝ → ℝ) (p : σ → ℝ) (l : List σ) (s : ℝ) :=
  drops p (fun u => marginal H A D u s) l 0

variable {H A p} {L D : σ → ℝ → ℝ} {l u : List σ} {w s a b : ℝ}

theorem physical_prefix (h : Heating H A l w) (hu : u <:+ l) : Heating H A u w := by
  obtain ⟨v, rfl⟩ := hu
  induction v with
  | nil => exact h
  | cons t v ih => exact ih h.1

theorem fraction_le_one (h : Heating H A l w) : ∀ t ∈ l, A t w ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    exact List.forall_mem_cons.mpr ⟨h.2.2.2.le, ih h.1⟩

theorem value_unit (H : σ → ℝ) (A : σ → ℝ → ℝ) (l : List σ) (w : ℝ) :
    value H A (fun _ => 1) l w = V H A l w := by
  induction l with
  | nil => simp [value, V, temp]
  | cons t l ih =>
    rw [value, ih]
    simp only [V, temp, out, F]
    ring

theorem descending_unit (l : List σ) : Descending (fun _ => 1) l 0 := by
  suffices ∀ b : ℝ, b ≤ 1 → Descending (fun _ => 1) l b from this 0 zero_le_one
  induction l with
  | nil => exact fun _ _ => trivial
  | cons t l ih => exact fun _ h => ⟨h, ih 1 le_rfl⟩

theorem value_drops (H : σ → ℝ) (A : σ → ℝ → ℝ) (p : σ → ℝ) (l : List σ) (w b : ℝ) :
    drops p (fun u => V H A u w) l b = value H A p l w - b * V H A l w := by
  induction l generalizing b with
  | nil => simp [drops, value, V, temp]
  | cons t l ih =>
    rw [drops, ih, value]
    simp only [V, temp, out, F]
    ring

theorem value_eq (H : σ → ℝ) (A : σ → ℝ → ℝ) (p : σ → ℝ) (l : List σ) (w : ℝ) :
    value H A p l w = drops p (fun u => V H A u w) l 0 := by
  rw [value_drops, zero_mul, sub_zero]

theorem value_deriv (H p : σ → ℝ) (d : ∀ t ∈ l, RateDerivative A D t s) :
    HasDerivAt (value H A p l) (grad H A D p l s) s := by
  rw [show value H A p l = fun w => drops p (fun u => V H A u w) l 0 from
    funext (value_eq H A p l)]
  suffices ∀ b, HasDerivAt (fun w => drops p (fun u => V H A u w) l b)
      (drops p (fun u => marginal H A D u s) l b) s from this 0
  induction l with
  | nil => exact fun _ => hasDerivAt_const _ _
  | cons t l ih =>
    intro b
    exact ((V_deriv H d).const_mul (p t - b)).add (ih (List.forall_mem_cons.mp d).2 (p t))

/-- Positive linear combinations preserve a comparison between three profiles. -/
theorem drops_compare (hp : Descending p l b) (f g k : List σ → ℝ) (c d e : ℝ)
    (h : ∀ u, u <:+ l → 0 ≤ c*f u + d*g u + e*k u) :
    0 ≤ c * drops p f l b + d * drops p g l b + e * drops p k l b := by
  induction l generalizing b with
  | nil => simp [drops]
  | cons t l ih =>
    have h₁ := mul_nonneg (sub_nonneg.mpr hp.1) (h _ (List.suffix_refl _))
    have h₂ := ih hp.2 (fun u hu => h u (hu.trans (List.suffix_cons t l)))
    simp only [drops]
    linarith only [h₁, h₂]

theorem value_nominal (H p : σ → ℝ) (hm : ∀ t ∈ l, L t 1 = A t 1) :
    value H L p l 1 = value H A p l 1 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp hm
    rw [value, value, ih hl, nominal_match H hl, F, F, ht]

theorem value_chord (ha : 0 < a) (hb : a < 1) (hs : 0 < s)
    (hp : Descending p l 0) (h₁ : Heating H A l 1) (hs' : Heating H A l s)
    (m : ∀ t ∈ l, Falling A t) (hc : ∀ t ∈ l, Chord A L a s t)
    (hr : ∀ t ∈ l, L t (blend a s) ≤ 1) :
    (1-a) * value H A p l 1 + a * value H A p l s ≤ value H L p l (blend a s) := by
  simp only [value_eq]
  have h := drops_compare hp (fun u => V H A u 1) (fun u => V H A u s)
      (fun u => V H L u (blend a s)) (-(1-a)) (-a) 1 (by
    intro u hu
    have h' := train_chord ha hb hs (physical_prefix h₁ hu) (physical_prefix hs' hu)
      (fun t ht => m t (hu.subset ht)) (fun t ht => hc t (hu.subset ht))
      (fun t ht => hr t (hu.subset ht))
    linarith only [h'])
  linarith only [h]

theorem value_support (hs : 0 < s) (hw : 0 < w) (hp : Descending p l 0)
    (hA : Heating H A l s) (hL : Heating H L l w)
    (m : ∀ t ∈ l, Falling A t) (c : ∀ t ∈ l, Support A L D s w t) :
    value H L p l w ≤ value H A p l s + (w-s) * grad H A D p l s := by
  simp only [value_eq, grad]
  have h := drops_compare hp (fun u => V H A u s) (fun u => marginal H A D u s)
      (fun u => V H L u w) 1 (w-s) (-1) (by
    intro u hu
    have h' := train_support hs hw (physical_prefix hA hu) (physical_prefix hL hu)
      (fun t ht => m t (hu.subset ht)) (fun t ht => c t (hu.subset ht))
    linarith only [h'])
  linarith only [h]

end Adjust
end

noncomputable section
namespace Adjust
open Finset

variable {σ ι : Type*} [Fintype ι] (H : σ → ℝ) (A L D : σ → ℝ → ℝ)
  (p : σ → ℝ) (b : ι → List σ) (x s : ι → ℝ) (a : ℝ)

/-- Rates s are relative to the nominal capacities x. -/
def power := ∑ i, x i * value H A p (b i) (s i)

structure Feasible : Prop where
  flow : ∑ i, x i * s i = ∑ i, x i
  pos : ∀ i, 0 < s i
  heat : ∀ i, Heating H A (b i) (s i)

/-- Data needed for the lower bound. -/
structure Proposal : Prop where
  positive : ∀ i, 0 < x i
  prices : ∀ i, Descending p (b i) 0
  match₁ : ∀ i, ∀ t ∈ b i, L t 1 = A t 1
  initial : ∀ i, Heating H A (b i) 1
  target : Feasible H A b x s
  falling : ∀ i, ∀ t ∈ b i, Falling A t
  lower : 0 < a
  upper : a < 1
  chord : ∀ i, ∀ t ∈ b i, Chord A L a (s i) t
  heated : ∀ i, Heating H L (b i) (blend a (s i))

def move (a : ℝ) (s : ι → ℝ) := fun i => blend a (s i)

def attainable := {r : ℝ | ∃ w, Feasible H L b x w ∧ r = power H L p b x w}

variable {H A L D p b x s a} {w : ι → ℝ} {g : ℝ}

theorem flow_preserved (h : ∑ i, x i * s i = ∑ i, x i) (a : ℝ) :
    ∑ i, x i * move a s i = ∑ i, x i := by
  calc
    _ = ∑ i, (x i + a * (x i * s i - x i)) := by
      apply sum_congr rfl
      intro i _
      unfold move blend
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h, sub_self, mul_zero, add_zero]

theorem move_feasible (h : Proposal H A L p b x s a) :
    Feasible H L b x (move a s) :=
  ⟨flow_preserved h.target.flow a,
    fun i => blend_pos h.lower h.upper (h.target.pos i), h.heated⟩

theorem common_power (h : Proposal H A L p b x s a) :
    power H L p b x (fun _ => 1) = power H A p b x (fun _ => 1) := by
  apply sum_congr rfl
  intro i _
  rw [value_nominal H p (h.match₁ i)]

theorem network_chord (h : Proposal H A L p b x s a) :
    a * (power H A p b x s - power H L p b x (fun _ => 1)) ≤
      power H L p b x (move a s) - power H L p b x (fun _ => 1) := by
  rw [common_power h]
  unfold power
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := value_chord h.lower h.upper (h.target.pos i) (h.prices i) (h.initial i)
    (h.target.heat i) (h.falling i) (h.chord i) (fraction_le_one (h.heated i))
  unfold move
  linarith only [mul_le_mul_of_nonneg_left h₁ (h.positive i).le]

/-- Independent of the lower bound and the damping factor. -/
theorem network_upper (hx : ∀ i, 0 < x i) (hp : ∀ i, Descending p (b i) 0)
    (hs : Feasible H A b x s) (hw : Feasible H L b x w)
    (hm : ∀ i, ∀ t ∈ b i, Falling A t)
    (hc : ∀ i, ∀ t ∈ b i, Support A L D (s i) (w i) t)
    (hg : ∀ i, grad H A D p (b i) (s i) = g) :
    power H L p b x w ≤ power H A p b x s := by
  calc
    _ ≤ ∑ i, (x i * value H A p (b i) (s i) + (x i * w i - x i * s i) * g) := by
      apply sum_le_sum
      intro i _
      have h := value_support (hs.pos i) (hw.pos i) (hp i) (hs.heat i) (hw.heat i) (hm i) (hc i)
      rw [hg i] at h
      linarith only [mul_le_mul_of_nonneg_left h (hx i).le]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hw.flow, hs.flow, sub_self,
        zero_mul, add_zero]
      rfl

/-- No attainment assumption for L. -/
theorem network_guarantee (h : Proposal H A L p b x s a)
    (hc : ∀ v, Feasible H L b x v → ∀ i, ∀ t ∈ b i, Support A L D (s i) (v i) t)
    (hg : ∀ i, grad H A D p (b i) (s i) = g) :
    Feasible H L b x (move a s) ∧
    sSup (attainable H L p b x) ≤ power H A p b x s ∧
    a * (sSup (attainable H L p b x) - power H L p b x (fun _ => 1)) ≤
      power H L p b x (move a s) - power H L p b x (fun _ => 1) := by
  have hm := move_feasible h
  have hu : sSup (attainable H L p b x) ≤ power H A p b x s := by
    refine csSup_le (s := attainable H L p b x) ⟨_, move a s, hm, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact network_upper h.positive h.prices h.target hv h.falling (hc v hv) hg
  exact ⟨hm, hu, le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) h.lower.le)
    (network_chord h)⟩

end Adjust
end
