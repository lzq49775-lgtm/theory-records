import Swing.DriftModel

/-! An even number of equal half-cycles cancels every affine trend.
This lifts the complete constant-offset frontier without any loss. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {d l a b : ℝ}

theorem even_ok (hn : 0 < n) (he : Even n) : Admissible n (P n) := by
  refine ⟨p_degree n,?_,?_,Cycle.weight_nonneg,gain_gt hn⟩
  · have ha := ripple hn n
    have h : angle n n = Real.pi := by
      rw [angle,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)]
    rw [node,h,Real.cos_pi,show ((-1:ℝ)-1)/2 = -1 by norm_num,he.neg_one_pow] at ha
    rw [← coeff_zero_eq_eval_zero,p_zero]
    exact ha
  · intro x hx
    have hh := H_bound n (u:=-x) ⟨neg_nonneg.mpr hx.2,neg_le.mpr hx.1⟩
    rw [neg_neg] at hh
    exact hh

def budget (n : ℕ) (d l a b : ℝ) (F : Est n) :=
  ∀ (A : Net), 0 < amplitude A → l ≤ amplitude A →
    ∀ t, sees n d A t → |F (fun k => t k) - amplitude A| ≤ a * amplitude A + b

theorem lift (hn : 0 < n) (he : Even n)
    (h : Thermo.guard n d l a b (Thermo.affine n d a b)) :
    budget n d l a b (Thermo.affine n d a b) := by
  rintro A ha hl t ⟨c,m,hc⟩
  let v := fun k : ℕ => t k - m*(k:ℝ)
  have hv : Thermo.sees n d A v := by
    refine ⟨c,?_⟩
    intro k hk
    unfold v
    rw [show t k - m*(k:ℝ) - (c+temperature A k) = t k-(c+m*(k:ℝ)+temperature A k) by ring]
    exact hc k hk
  have eq : Thermo.total (n:=n) (fun k => v k) = Thermo.total (n:=n) (fun k => t k) :=
    remove (even_ok hn he) t m
  have hr := h A ha hl v hv
  rw [Thermo.affine,eq] at hr
  exact hr

theorem even_frontier (hn : 0 < n) (he : Even n) (hd : 0 ≤ d) (hl : 0 ≤ l) (ha : a ≤ 1) :
    (∃ F, budget n d l a b F) ↔ 1 ≤ a*gain n ∧ Thermo.limitLine n d a l ≤ b*(gain n-1) := by
  constructor
  · rintro ⟨F,hF⟩
    apply (Thermo.frontier hn hd hl ha).mp
    refine ⟨F,?_⟩
    rintro A hA hL t ⟨c,hc⟩
    exact hF A hA hL t ⟨c,0,by simpa only [zero_mul,add_zero] using hc⟩
  · rintro ⟨hc,hb⟩
    exact ⟨_,lift hn he (Thermo.achievability hn ha hc hb)⟩

theorem even_optimal (hn : 0 < n) (he : Even n) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (ht : 0 < l+d) : solves n d l (Thermo.radius n d l)
      (Thermo.affine n d (Thermo.radius n d l) 0) := by
  have h := Thermo.optimal hn hd hl ht
  refine ⟨?_,fun r E hE => h.2 r E (forget hE)⟩
  intro A ha hl t hT
  simpa only [add_zero] using lift hn he h.1 A ha hl t hT

theorem even_ideal (hn : 0 < n) (he : Even n) :
    solves n 0 0 (1/gain n) (Thermo.affine n 0 (1/gain n) 0) := by
  have h := Thermo.ideal hn
  refine ⟨?_,fun r E hE => h.2 r E (forget hE)⟩
  intro A ha hl t hT
  simpa only [add_zero] using lift hn he h.1 A ha hl t hT

end PulseThermal.Swing.Cycle.Drift
