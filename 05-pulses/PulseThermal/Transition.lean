import PulseThermal.Curvature

/-! The middle band is a genuine change of shape of the relative
curvature, not just a sufficient-condition gap. -/

noncomputable section
open Set
namespace PulseThermal
open Shape

theorem RightJet.tail_pos {c : ℝ} (hc : 0 ≤ c) {f g : ℝ → ℝ} (h : RightJet f g)
    (he : f 1 = 0) (hg : ∀ x ∈ Ioo c 1, g x < 0) : ∀ x ∈ Ioo c 1, 0 < f x := by
  intro x hx
  have hx0 := hc.trans_lt hx.1
  obtain ⟨y, hy, eq⟩ := mvt hx.2 (h.cont.mono fun _ hz => ⟨hx0.trans_le hz.1, hz.2⟩)
    (fun _ hz => h.diff _ ⟨hx0.trans hz.1, hz.2⟩)
  linarith only [eq, he, mul_neg_of_neg_of_pos (hg _ ⟨hx.1.trans hy.1, hy.2⟩) (sub_pos.mpr hx.2)]

theorem RightJet.tail_neg {c : ℝ} (hc : 0 ≤ c) {f g : ℝ → ℝ} (h : RightJet f g)
    (he : f 1 = 0) (hg : ∀ x ∈ Ioo c 1, 0 < g x) : ∀ x ∈ Ioo c 1, f x < 0 := by
  intro x hx
  have hx0 := hc.trans_lt hx.1
  obtain ⟨y, hy, eq⟩ := mvt hx.2 (h.cont.mono fun _ hz => ⟨hx0.trans_le hz.1, hz.2⟩)
    (fun _ hz => h.diff _ ⟨hx0.trans hz.1, hz.2⟩)
  linarith only [eq, he, mul_pos (hg _ ⟨hx.1.trans hy.1, hy.2⟩) (sub_pos.mpr hx.2)]

theorem transition {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h0 : p < d) (h1 : 3*d < 1+4*p) :
    ∃ t ∈ OpenUnit, Q1 p d t = 0 ∧
      (∀ x ∈ Ioo 0 t, 0 < Q1 p d x) ∧ (∀ x ∈ Ioo t 1, Q1 p d x < 0) := by
  have hs : 0 < (3 - d) * (1 + p) := mul_pos (by linarith [hd.2]) (by linarith [hp.1])
  let c := (d+1)*(2-p)/((3-d)*(1+p))
  have hc : c ∈ OpenUnit := by
    refine ⟨div_pos (mul_pos (by linarith [hd.1]) (by linarith [hp.2])) hs, (div_lt_one hs).mpr ?_⟩
    linarith
  have h4 : ∀ x ∈ Ioo c 1, H4 p d x < 0 := by
    intro x hx
    refine mul_neg_of_pos_of_neg (mul_pos (A_pos hd) (Real.rpow_pos_of_pos (hc.1.trans hx.1) _)) ?_
    unfold line
    linarith only [(div_lt_iff₀ hs).mp hx.1]
  have h3 := (rightJet_of_deriv (dH3 p d)).tail_pos hc.1.le (H3_one p d) h4
  have h2 := (rightJet_of_deriv (dH2 p d)).tail_neg hc.1.le (H2_one p d) h3
  have h1' := (rightJet_of_deriv (dH1 p d)).tail_pos hc.1.le (H1_one p d) h2
  have ht := (rightJet_of_deriv (dH p d)).tail_neg hc.1.le (H_one p d) h1'
  obtain ⟨b, hcb, hb⟩ := exists_between hc.2
  have h00 : 0 < H p d 0 := by
    rw [H_zero p hd]
    exact mul_pos (sub_pos.mpr h0) (mul_pos hd.1 (sub_pos.mpr hd.2))
  obtain ⟨t, htm, he⟩ := intermediate_value_Ioo' (hc.1.trans hcb).le (H_cont p hd).continuousOn
    (show (0:ℝ) ∈ Ioo (H p d b) (H p d 0) from ⟨ht _ ⟨hcb,hb⟩,h00⟩)
  have ht' : t ∈ OpenUnit := ⟨htm.1, htm.2.trans hb⟩
  refine ⟨t, ht', by simp [Q1, he], ?_, ?_⟩
  · intro x hx
    exact lt_of_not_ge fun h => Q1_down hp hd ⟨hx.1, hx.2.trans ht'.2⟩ ht' hx.2 h
      (by simp [Q1, he])
  · intro x hx
    exact lt_of_not_ge fun h => Q1_down hp hd ht' ⟨ht'.1.trans hx.1, hx.2⟩ hx.1
      (by simp [Q1, he]) h

end PulseThermal
