import ExtremeContacts
import ExtremeLimit
import ExtremeUpper

/-! Two finite units realize the contact rates to arbitrary precision. -/
noncomputable section
namespace Outlet.Extreme
open Finset Set

theorem common_total {ι : Type*} [Fintype ι] (P : ι → UnitHX) (w : ι → ℝ)
    (r : ℝ) (hw : ∑ i, w i = 1) (hc : ∀ i, (P i).cold (w i) = r) :
    total P w = r := by
  simp only [total, UnitHX.Q, hc, ← Finset.sum_mul, hw, one_mul]

theorem two_approach (r y : ℝ) (hr : 0 < r) (hr1 : r < 1) (hy : y < bound r) :
    ∃ (P : Bool → UnitHX) (w x : Bool → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (P i).cold (w i) = r) ∧ feasible w x ∧
      (∀ i, 0 < x i) ∧ y < total P x / total P w - 1 := by
  obtain ⟨ha,hb,hu,hs,hg⟩ := contact_geometry r hr hr1
  let δ := (bound r - y)*r / 4
  have he : 0 < δ := div_pos (mul_pos (sub_pos.mpr hy) hr) (by norm_num)
  obtain ⟨D,hd,hD⟩ := donor_approach r (1-receiver r) δ hr hr1 (sub_pos.mpr hb) he
  obtain ⟨R,hc,hR⟩ := receiver_approach r (receiver r) (contact r) δ hr hr1 ha hu he
  let P := fun i : Bool => if i then R else D
  let w := fun i : Bool => if i then receiver r else 1-receiver r
  let x := fun i : Bool => if i then receiver r * contact r else (1-receiver r)*r
  have hw : ∀ i, 0 < w i := by
    intro i
    cases i
    · exact sub_pos.mpr hb
    · exact ha
  have hx : ∀ i, 0 < x i := by
    intro i
    cases i
    · exact mul_pos (sub_pos.mpr hb) hr
    · exact mul_pos ha (lt_trans one_pos hu)
  have hsum : ∑ i, w i = 1 := by
    rw [Fintype.sum_bool]
    change receiver r + (1-receiver r) = 1
    ring
  have hcw : ∀ i, (P i).cold (w i) = r := by
    intro i
    cases i
    · exact hd
    · exact hc
  have hf : feasible w x := by
    refine ⟨?_,fun i => (hx i).le⟩
    rw [hsum, Fintype.sum_bool]
    exact hs
  refine ⟨P,w,x,hw,hsum,hcw,hf,hx,?_⟩
  rw [common_total P w r hsum hcw, lt_sub_iff_add_lt, lt_div_iff₀ hr, total, Fintype.sum_bool]
  change (y+1)*r < R.Q (receiver r*contact r) + D.Q ((1-receiver r)*r)
  dsimp [δ] at hR hD he
  linarith only [hR,hD,hg,he]

def comparisonSet (r : ℝ) : Set ℝ :=
  {q | ∃ (P : Bool → UnitHX) (w x : Bool → ℝ),
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, (P i).cold (w i) = r) ∧
    feasible w x ∧ (∀ i, 0 < x i) ∧ q = total P x / total P w - 1}

theorem comparison_lub (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    IsLUB (comparisonSet r) (bound r) ∧ bound r ∉ comparisonSet r := by
  have up : ∀ q ∈ comparisonSet r, q < bound r := by
    rintro _ ⟨P,w,x,hw,_,hc,hf,_,rfl⟩
    exact strict_upper P w x r hr hr1 hw hc hf
  refine ⟨⟨fun q hq => (up q hq).le, ?_⟩, fun h => lt_irrefl _ (up _ h)⟩
  intro y hy
  by_contra! h
  obtain ⟨P,w,x,hw,hs,hc,hf,hx,hm⟩ := two_approach r y hr hr1 h
  exact not_le_of_gt hm (hy (show total P x / total P w - 1 ∈ comparisonSet r from
    ⟨P,w,x,hw,hs,hc,hf,hx,rfl⟩))

end Outlet.Extreme
