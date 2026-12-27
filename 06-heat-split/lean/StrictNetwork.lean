import SharpNetwork
import StrictBranch

/-! A uniform strict improvement for each fixed nominal network implies
nonattainment, even when best duty is interpreted as a supremum. -/
noncomputable section
namespace Sharp
open Gain HeatSplit Three Finset

variable {ι : Type} [Fintype ι] [Nonempty ι] {q y a m c : ℝ}
variable {L : ι → List Stage} {X Y : ι → ℝ}

theorem slack_total (h : Exact q y a m) (n : Nominal L X 3 c)
    (g : Compare L X Y) {δ : ℝ} (hd : ∀ i, δ ≤ credit (L i) (X i)) :
    total L Y ≤ (1+a)*total L X-a*δ := by
  classical
  have hi : ∃ i, X i ≤ Y i := by
    by_contra! hn
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hn i)
    exact hh.ne g.same
  obtain ⟨i,hi⟩ := hi
  have hb : ∀ j, heat (L j) (Y j)-(1+a)*heat (L j) (X j)+
      (if j = i then a*δ else 0) ≤ m*(Y j-X j)*c := by
    intro j
    have hk : (L j).length ≤ 3 := by exact_mod_cast n.length j
    rw [← n.equal j]
    by_cases he : j = i
    · rw [if_pos he]
      subst j
      exact (add_le_add_left (mul_le_mul_of_nonneg_left (hd i) h.a_pos.le) _).trans
        (nondecreasing_slack h (n.pos i) hi (n.hot i) (g.hot i) (n.nonempty i) hk)
    rw [if_neg he,add_zero]
    rcases le_or_gt (X j) (Y j) with hu|hu
    · have hs := nondecreasing_slack h (n.pos j) hu (n.hot j) (g.hot j) (n.nonempty j) hk
      have hp := (credit_bounds (n.pos j) (n.hot j) (n.nonempty j)).1
      linarith only [hs,mul_pos h.a_pos hp]
    · exact (duty_bounds h (g.pos j) hu (g.hot j) (n.hot j) hk).2
  have ht := sum_le_sum (s:=univ) (fun j _ => hb j)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum,
    sum_sub_distrib,g.same,sub_self,mul_zero,zero_mul] at ht
  simp only [sum_ite_eq',mem_univ,if_true] at ht
  unfold total
  linarith only [ht]

/-- Uniform in every feasible target split Y of the fixed equipment. -/
theorem fixed_gap (h : Exact q y a m) (n : Nominal L X 3 c) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ credit (L i) (X i)) ∧
      ∀ Y, Compare L X Y → total L Y ≤ (1+a)*total L X-a*δ := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun i => credit (L i) (X i)) univ_nonempty
  have hp := (credit_bounds (n.pos i) (n.hot i) (n.nonempty i)).1
  have hb := fun j => hi j (mem_univ j)
  exact ⟨_,hp,hb,fun _ g => slack_total h n g hb⟩

theorem strict_best (h : Exact q y a m) (s : Initial ι) : best s < a := by
  have hn := nominal s
  obtain ⟨δ,hp,_,hg⟩ := fixed_gap h hn
  have hb : sSup (total (model s.b) '' domain s.b s.X) ≤
      (1+a)*total (model s.b) s.X-a*δ := by
    apply csSup_le ((show (domain s.b s.X).Nonempty from ⟨_,inhabited_domain s⟩).image _)
    rintro _ ⟨Y,hY,rfl⟩
    exact hg Y (admissible hY)
  unfold best
  rw [div_lt_iff₀ (total_pos hn)]
  linarith only [hb,mul_pos h.a_pos hp]

theorem unattained (h : Exact q y a m) :
    (∀ g ∈ gains, g < a) ∧ (∀ g ∈ bestGains, g < a) := by
  have hb : ∀ g ∈ bestGains, g < a := by
    rintro _ ⟨I,fi,ne,s,rfl⟩
    exact strict_best h s
  refine ⟨?_,hb⟩
  intro g hg
  obtain ⟨G,hG,hle⟩ := dominates hg
  exact hle.trans_lt (hb G hG)

/-- Every nonnegative gain strictly below a is realized exactly on two
three-stage trains. The target can be a partial transfer. -/
theorem realize_gain (h : Exact q y a m) {β : ℝ} (h0 : 0 ≤ β) (hb : β < a) :
    ∃ (s : Initial Bool) (Z : Bool → ℝ), (∀ i, (s.b i).length = 3) ∧ s.c = 1 ∧
      (∀ i w, min (s.X i) (Z i) ≤ w → feasible (s.b i) w) ∧
      Z ∈ domain s.b s.X ∧ value s Z = β := by
  obtain ⟨g,⟨s,Y,hl,hc,_,_,hf,hY,hy⟩,hg⟩ := approximate h hb
  let U := fun (t : ℝ) (i : Bool) => s.X i+t*(Y i-s.X i)
  have hu0 : U 0 = s.X := by ext i; simp [U]
  have hu1 : U 1 = Y := by ext i; dsimp [U]; ring
  have hmin : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, min (s.X i) (Y i) ≤ U t i := by
    intro t ht i
    dsimp [U]
    rcases le_total (s.X i) (Y i) with he | he
    · rw [min_eq_left he]
      exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr he))
    · rw [min_eq_right he]
      linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr he)]
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, U t ∈ domain s.b s.X := by
    intro t ht
    refine ⟨?_,fun i => hf i _ (hmin t ht i)⟩
    dsimp only [U]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hY.1,sub_self,mul_zero,add_zero]
  have hcont : ContinuousOn (fun t => value s (U t)) (Set.Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hh : ∀ i, ContinuousAt (fun w => heat (model s.b i) (U w i)) t := by
      intro i
      obtain ⟨hp,hT⟩ := physical_heating ((hd t ht).2 i)
      have hh' : ContinuousAt (heat (model s.b i)) (U t i) :=
        (branch_deriv _ hp (d_pos hp hT)).2.continuousAt
      exact hh'.comp (f:=fun w => U w i) (by unfold U; fun_prop)
    have htotal : ContinuousAt (fun w => total (model s.b) (U w)) t := by
      simp only [total,Fintype.sum_bool]
      exact (hh true).add (hh false)
    exact (htotal.sub continuousAt_const).div_const _
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont
    (show β ∈ Set.Icc (value s (U 0)) (value s (U 1)) by
      rw [hu0,hu1,hy]
      exact ⟨by simpa [value] using h0,hg.le⟩)
  refine ⟨s,U t,hl,hc,?_,hd t ht,he⟩
  intro i w hw
  exact hf i w ((le_min (min_le_left _ _) (hmin t ht i)).trans hw)

theorem nonnegative_range (h : Exact q y a m) :
    gains ∩ Set.Ici 0 = Set.Ico 0 a := by
  ext g
  constructor
  · rintro ⟨hg,hp⟩
    exact ⟨hp,(unattained h).1 g hg⟩
  · rintro ⟨hp,hb⟩
    obtain ⟨s,Z,_,_,_,hZ,hg⟩ := realize_gain h hp hb
    exact ⟨⟨Bool,inferInstance,inferInstance,s,Z,hZ,hg⟩,hp⟩

/-- End-to-end statement. The same enclosed algebraic value is a
nonattained supremum for the four classes of strict AMTD equipment. -/
theorem certified :
    ∃ q y a m : ℝ, Exact q y a m ∧ Enclosed q y a m ∧
      IsLUB (fixedGains q y) a ∧ sSup twoGains = a ∧
      sSup gains = a ∧ sSup bestGains = a ∧ gains ∩ Set.Ici 0 = Set.Ico 0 a ∧
      (∀ β < a, ∃ g ∈ twoGains, β < g) ∧
      (∀ g ∈ gains, g < a) ∧ (∀ g ∈ bestGains, g < a) := by
  obtain ⟨q,y,a,m,h,hb⟩ := Three.existence
  obtain ⟨ht,ha,hg⟩ := sharp_values h
  exact ⟨q,y,a,m,h,hb,fixed_rates h,ht,ha,hg,nonnegative_range h,
    fun _ hβ => approximate h hβ,unattained h⟩

end Sharp
