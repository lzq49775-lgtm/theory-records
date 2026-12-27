import OutletAllocation

/-! A balanced-capacity unit versus a unit with negative z. -/
noncomputable section
namespace Outlet
open Real Adjust UnitHX

def balanced : UnitHX := ⟨1,1,one_pos,one_pos⟩
def uneven : UnitHX :=
  ⟨2/3,2*log 2,by norm_num,mul_pos (by norm_num) (log_pos (by norm_num))⟩

theorem example_data :
    balanced.z 1 = 0 ∧ uneven.z 1 = -log 2 ∧
    balanced.cold 1 = 1/2 ∧ uneven.cold 1 = 1/2 ∧
    balanced.hot 1 = 1/2 ∧ uneven.hot 1 = 1/4 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have ha : balanced.z 1 = 0 := by norm_num [z,a,b,balanced]
  have hb : uneven.z 1 = -log 2 := by norm_num [z,a,b,uneven]; ring
  have hc : balanced.cold 1 = 1/2 := by
    rw [cold,odds,ha]
    norm_num [E,a,balanced]
  have he : E (-log 2) = 1/(2*log 2) := by
    rw [E, if_neg (neg_ne_zero.mpr h.ne'), exp_neg, exp_log (by norm_num)]
    field_simp
    ring
  have ho : uneven.odds 1 = 1 := by
    rw [odds,hb,he]
    simp only [a,uneven,inv_one,mul_one]
    field_simp
  have hd : uneven.cold 1 = 1/2 := by norm_num [cold,ho]
  refine ⟨ha,hb,hc,hd,?_,?_⟩
  · rw [hot,Q,hc]
    norm_num [balanced]
  · rw [hot,Q,hd]
    norm_num [uneven]

theorem example_slope :
    ∃ s : ℝ, 0 < s ∧ HasDerivAt (fun t => balanced.Q (1+t) + uneven.Q (1-t)) s 0 := by
  obtain ⟨_,_,ha,hb,hc,hd⟩ := example_data
  have h := (g_lt_iff_hot one_pos one_pos (hb.trans ha.symm)).mpr (by rw [hc,hd]; norm_num)
  refine ⟨_,sub_pos.mpr h,?_⟩
  have h₁ : HasDerivAt balanced.Q (balanced.g 1) (1+0) := by
    rw [add_zero]; exact balanced.Q_diff one_pos
  have h₂ : HasDerivAt uneven.Q (uneven.g 1) (1-0) := by
    rw [sub_zero]; exact uneven.Q_diff one_pos
  have hi := hasDerivAt_id' (0:ℝ)
  convert (h₁.comp 0 (hi.const_add 1)).add (h₂.comp 0 (hi.const_sub 1)) using 1
  ring

def pair (i : Bool) : UnitHX := if i then balanced else uneven

theorem example_not_best :
    (∀ i, (pair i).cold 1 = 1/2) ∧ ¬ Best pair (fun _ => 1) := by
  obtain ⟨_,_,ha,hb,hc,hd⟩ := example_data
  have h : ∀ i, (pair i).cold 1 = 1/2 := by
    intro i
    cases i
    · exact hb
    · exact ha
  refine ⟨h,?_⟩
  intro he
  have ht : balanced.hot 1 = uneven.hot 1 :=
    (best_iff_hot (fun _ => one_pos) (P := pair) (fun i j => (h i).trans (h j).symm)).mp he
      true false
  rw [hc,hd] at ht
  norm_num at ht

end Outlet
