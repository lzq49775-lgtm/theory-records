import ThreeBounds
import GainNetwork

/-! Connect the scalar result to the actual HeatSplit.run state at both flows.
The lower bound in the physical equipment class is a separate limiting argument. -/
noncomputable section
namespace Three
open Gain HeatSplit Bridge Finset

variable {q y a m x z c : ℝ} {l : List Stage}

/-- The same separator controls increasing and decreasing a given branch.
Here x and z denote the smaller and larger *dimensional* flow rates. -/
theorem duty_bounds (h : Exact q y a m) (hx : 0 < x) (hxz : x < z)
    (hl : Heating l x) (hh : Heating l z) (hk : l.length ≤ 3) :
    heat l z-(1+a)*heat l x ≤ m*(z-x)*score l x ∧
    heat l x-(1+a)*heat l z ≤ m*(x-z)*score l z := by
  have hz := hx.trans hxz
  have hr := div_pos hx hz
  have hb := (div_lt_one hz).mpr hxz
  have ha := mix_bounds h hr hb (decompose hxz hz hl hh) hk
  let v := obs (x/z) (run l x) (run l z)
  have hv : temp (x/z) v = (run l z).t := obs_temp hb _ _
  change Bounds (x/z) a m v at ha
  unfold Bounds at ha
  rw [hv] at ha
  have h1 : (z-x)*(v.z-v.E-m*v.p) ≤ a*x*v.z := by
    rw [show 1-x/z = (z-x)/z by field_simp,
      div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hz] at ha
    exact ha.1
  have h2 : (z-x)*(m*v.c-v.z+v.E) ≤ a*(run l z).t*z := by
    have hh' := ha.2
    rw [show 1-x/z = (z-x)/z by field_simp,div_mul_eq_mul_div,div_le_iff₀ hz] at hh'
    exact hh'
  have h3 : (z-x)*v.E = z*(v.z-(run l z).t) := by
    dsimp [v,obs]
    rw [show 1-x/z = (z-x)/z by field_simp]
    have hd := sub_pos.mpr hxz
    field_simp; ring
  have hl' : heat l x = x*v.z := (unit_state hl).2.1
  have hh' : heat l z = z*(run l z).t := (unit_state hh).2.1
  rw [hl',hh']
  change _ ≤ m*(z-x)*v.p ∧ _ ≤ m*(x-z)*v.c
  exact ⟨by linarith only [h1,h3],by linarith only [h2,h3]⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {L : ι → List Stage} {X Y : ι → ℝ}

omit [Nonempty ι] in
theorem physical_total (e : Exact q y a m) (h : Nominal L X 3 c) (g : Compare L X Y) :
    total L Y ≤ (1+a)*total L X := by
  have h1 : ∀ i, heat (L i) (Y i)-(1+a)*heat (L i) (X i) ≤ m*(Y i-X i)*c := by
    intro i
    have hk : (L i).length ≤ 3 := by exact_mod_cast h.length i
    rw [← h.equal i]
    rcases lt_trichotomy (X i) (Y i) with hi | hi | hi
    · exact (duty_bounds e (h.pos i) hi (h.hot i) (g.hot i) hk).1
    · rw [← hi]
      linarith only [mul_pos e.a_pos (heat_pos (h.pos i) (h.hot i) (h.nonempty i))]
    · exact (duty_bounds e (g.pos i) hi (g.hot i) (h.hot i) hk).2
  have h2 := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum,sum_sub_distrib,g.same,sub_self,
    mul_zero,zero_mul] at h2
  exact sub_nonpos.mp h2

theorem physical_gain (e : Exact q y a m) (h : Nominal L X 3 c) (g : Compare L X Y) :
    (total L Y-total L X)/total L X ≤ a := by
  rw [div_le_iff₀ (total_pos h)]
  linarith only [physical_total e h g]

theorem physical_supremum (e : Exact q y a m) (h : Nominal L X 3 c)
    {D : Set (ι → ℝ)} (hd : D.Nonempty) (hg : ∀ Y ∈ D, Compare L X Y) :
    (sSup (total L '' D)-total L X)/total L X ≤ a := by
  rw [div_le_iff₀ (total_pos h),sub_le_iff_le_add]
  apply csSup_le (hd.image _)
  rintro _ ⟨Y,hY,rfl⟩
  linarith only [physical_total e h (hg Y hY)]

theorem numerical_ceiling (h : Nominal L X 3 c) (g : Compare L X Y) :
    (total L Y-total L X)/total L X < 0.037522961565497538778715660506 := by
  obtain ⟨_,_,_,_,he,hb⟩ := existence
  exact lt_of_le_of_lt (physical_gain he h g) hb.a_box.2

end Three
