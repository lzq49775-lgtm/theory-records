import Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Cubic coherence bound from a single geometric input.
    The directed sums, true entropy and mode are those of Five.Bridge. -/
noncomputable section
namespace Five.Bridge.Coherence
open Finset Real
set_option maxHeartbeats 1500000

variable {ι : Type*}

/-- The weighted perimeter used for the cubic area estimate. -/
def step (z : ι → Pt) (i j : ι) := (len (z i) (z j)) ^ (4/3 : ℝ)

private lemma step_nn (z : ι → Pt) (i j : ι) : 0 ≤ step z i j :=
  Real.rpow_nonneg (len_nn _ _) _

private lemma step_cube (z : ι → Pt) (i j : ι) :
    step z i j ^ 3 = norm2 (z j - z i) ^ 2 := by
  unfold step
  rw [← Real.rpow_mul_natCast (len_nn _ _),
      show (4/3 : ℝ) * ((3:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, ← len_sq, ← pow_mul]

/-- The only polygon assumption. Distinct *state labels* are required,
    while coincident points and self-intersections are permitted. -/
def CycleBound (z : ι → Pt) : Prop :=
  ∀ i s, (s ++ [i]).Nodup →
    2*π * |signed z i (s ++ [i])|^3 ≤
      mass z (s ++ [i]) * walk (step z) i (s ++ [i]) ^ 3

private lemma cost_walk (z : ι → Pt) (K : ℝ) (i : ι) (l : List ι) :
    walk (fun a b => wedge (z a) (z b) - K * step z a b) i l =
      signed z i l - K * walk (step z) i l ∧ 0 ≤ walk (step z) i l := by
  induction l generalizing i with
  | nil => simp [signed,walk]
  | cons j l ih =>
    obtain ⟨he,hp⟩ := ih j
    constructor
    · rw [walk,he]
      simp only [signed,walk]
      ring
    · exact add_nonneg (step_nn _ _ _) hp

/-- A common mass bound for every state-simple cycle. -/
def CycleCap (z : ι → Pt) (M : ℝ) : Prop :=
  ∀ i s, (s ++ [i]).Nodup →
    2*π * |signed z i (s ++ [i])|^3 ≤ M * walk (step z) i (s ++ [i]) ^ 3

private lemma mass_le [Fintype ι] (z : ι → Pt) {l : List ι} (hl : l.Nodup) :
    mass z l ≤ allMass z := by
  classical
  rw [mass,← List.sum_toFinset _ hl]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm2_nn _)

theorem CycleBound.cap [Fintype ι] {z : ι → Pt} (hg : CycleBound z) :
    CycleCap z (allMass z) := by
  intro i s hs
  have hp := (cost_walk z 0 i (s ++ [i])).2
  exact (hg i s hs).trans (mul_le_mul_of_nonneg_right (mass_le z hs) (pow_nonneg hp 3))

/-- Apply the finite longest-path potential, then remove the cube root. -/
theorem cube_potential [Fintype ι] {z : ι → Pt} {M : ℝ}
    (hg : CycleCap z M) (hm : 0 ≤ M) :
    ∃ u : ι → ℝ, ∀ i j, 2*π * |adjust z u i j|^3 ≤
      M * norm2 (z j - z i)^2 := by
  classical
  have hπ : 0 < 2*π := by positivity
  let K := (M/(2*π)) ^ (1/3 : ℝ)
  have hk : 0 ≤ K := Real.rpow_nonneg (div_nonneg hm hπ.le) _
  have hk3 : (2*π) * K^3 = M := by
    unfold K
    rw [← Real.rpow_mul_natCast (div_nonneg hm hπ.le),
      show (1/3 : ℝ) * ((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp
  have hcost (i : ι) (s : List ι) (hs : (s ++ [i]).Nodup) :
      walk (fun a b => wedge (z a) (z b) - K * step z a b) i (s ++ [i]) ≤ 0 := by
    obtain ⟨he,hp⟩ := cost_walk z K i (s ++ [i])
    rw [he, sub_nonpos]
    refine (le_abs_self _).trans ?_
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg hk hp) (by decide : 3 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ hπ
    rw [mul_pow K, ← mul_assoc, hk3]
    exact hg i s hs
  obtain ⟨u,hu⟩ := potential _ hcost
  refine ⟨u, fun i j => ?_⟩
  have a := hu i j
  have b := hu j i
  rw [show step z j i = step z i j by unfold step; rw [len_symm],
      show wedge (z j) (z i) = -wedge (z i) (z j) by unfold wedge; ring] at b
  have hv : |adjust z u i j| ≤ K * step z i j := by
    unfold adjust
    exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv 3) hπ.le
  rw [mul_pow K,← mul_assoc,hk3,step_cube] at h
  exact h

/-- Homogeneous Young inequality, including the zero-traffic case. -/
private lemma edge_young {v q e X Y : ℝ} (hv : 0 ≤ v) (hq : 0 ≤ q)
    (he : 0 ≤ e) (h : v^3 ≤ q^2*e) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    3*X^2*Y*v ≤ 2*X^3*q + Y^3*e := by
  rcases hq.eq_or_lt with hq0 | hq'
  · have hv0 : v = 0 := by
      apply le_antisymm _ hv
      apply (pow_le_pow_iff_left₀ hv le_rfl (by decide : 3 ≠ 0)).mp
      simpa [← hq0] using h
    simp only [hv0,← hq0,mul_zero,zero_add]
    exact mul_nonneg (pow_nonneg hy _) he
  · apply le_of_mul_le_mul_left _ (pow_pos hq' 2)
    have hs := mul_nonneg (sq_nonneg (Y*v-X*q))
      (show 0 ≤ Y*v + 2*X*q by positivity)
    linarith only [hs,mul_le_mul_of_nonneg_left h (pow_nonneg hy 3)]

/-- The (3/2,3) Hölder step, polynomial form. Works also for signed v. -/
theorem sum_cube [Fintype ι] (v q e : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (he : ∀ i, 0 ≤ e i) (h : ∀ i, |v i|^3 ≤ (q i)^2 * e i) :
    |∑ i, v i|^3 ≤ (∑ i, q i)^2 * ∑ i, e i := by
  let X := ∑ i, |v i|
  let Y := ∑ i, q i
  have hx : 0 ≤ X := sum_nonneg fun _ _ => abs_nonneg _
  have hy : 0 ≤ Y := sum_nonneg fun i _ => hq i
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs v univ) 3).trans ?_
  change X^3 ≤ Y^2 * ∑ i, e i
  rcases hy.eq_or_lt with hz | hy'
  · have hq0 := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => hq i)).mp hz.symm
    have hv0 (i : ι) : |v i| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) le_rfl (by decide : 3 ≠ 0)).mp
      simpa [hq0 i (mem_univ i)] using h i
    simp [X,hv0,← hz]
  · have hsum := sum_le_sum fun i (_ : i ∈ univ) =>
      edge_young (abs_nonneg _) (hq i) (he i) (h i) hx hy'.le
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
    change 3*X^2*Y*X ≤ 2*X^3*Y + Y^3*(∑ i, e i) at hsum
    apply le_of_mul_le_mul_left _ hy'
    linarith only [hsum]

/-- Real inverse hyperbolic tangent on (0,1), in logarithmic coordinates. -/
def H (x : ℝ) := Real.log ((1+x)/(1-x))/2

def Cap (C : ℝ) : Prop := ∀ x : ℝ, 0 < x → x < 1 → x^2 ≤ π*C*H x

private lemma oriented_flux {a b C : ℝ} (hc : Cap C) (hb : 0 < b) (h : b < a) :
    |a-b|^3 ≤ (a+b)^2*(π*C)*ent a b := by
  have ha := hb.trans h
  have ht := add_pos ha hb
  have hx := div_pos (sub_pos.mpr h) ht
  have h1 : (a-b)/(a+b) < 1 := (div_lt_one ht).mpr (by linarith only [hb])
  have he : (1+(a-b)/(a+b))/(1-(a-b)/(a+b)) = a/b := by
    have hz := sub_pos.mpr h1
    rw [div_eq_div_iff hz.ne' hb.ne']
    field_simp
    ring
  have hp := hc _ hx h1
  rw [H,he,div_pow,div_le_iff₀ (pow_pos ht 2)] at hp
  rw [abs_of_pos (sub_pos.mpr h)]
  unfold ent
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h.le)]

/-- True ordered entropy, including the zero pair. -/
theorem flux {a b C : ℝ} (hc : Cap C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a ↔ 0 < b) :
    |a-b|^3 ≤ (a+b)^2*(π*C)*ent a b := by
  rcases lt_trichotomy a b with h | h | h
  · have hb' := ha.trans_lt h
    have ha' := hs.mpr hb'
    rw [abs_sub_comm, add_comm a b, show ent a b = ent b a by
          unfold ent
          rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
          ring]
    exact oriented_flux hc ha' h
  · simp [h,ent]
  · exact oriented_flux hc (hs.mp (hb.trans_lt h)) h

private lemma ent_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a ↔ 0 < b) :
    0 ≤ ent a b := by
  by_cases h : a = b
  · simp [h,ent]
  · exact le_trans (div_nonneg (sq_nonneg _) (add_nonneg ha hb)) (eps_lt_ent ha hb hs h).le

private lemma edge_cube {a b C v d m : ℝ} (hc : Cap C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a ↔ 0 < b) (hv : 2*π * |v|^3 ≤ m * d^2) :
    |(a-b)*v|^3 ≤ ((a+b)*d)^2 * ((C*m/2)*ent a b) := by
  have hj := flux hc ha hb hs
  have h := mul_le_mul hj hv (by positivity) ((by positivity : 0 ≤ |a-b|^3).trans hj)
  apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
  rw [abs_mul,mul_pow]
  linarith only [h]

variable [Fintype ι]

/-- All ordered pairs are used. A balanced flow requires no explicit
    current decomposition. The entropy is the full logarithmic rate. -/
theorem cubic_current {f : ι → ι → ℝ} {z : ι → Pt} {C M : ℝ}
    (hg : CycleCap z M) (hm : 0 ≤ M) (hc : Cap C) (hC : 0 ≤ C)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, 0 < f i j ↔ 0 < f j i)
    (hb : balanced f) :
    |W f z|^3 ≤ C * M * D f z ^ 2 * sigma f := by
  obtain ⟨u,hu⟩ := cube_potential hg hm
  let v := fun i j => (f i j - f j i) * adjust z u i j
  let q := fun i j => (f i j + f j i) * norm2 (z j-z i)
  let e := fun i j => (C * M / 2) * ent (f i j) (f j i)
  have hq (i j : ι) : 0 ≤ q i j :=
    mul_nonneg (add_nonneg (hf i j) (hf j i)) (norm2_nn _)
  have he (i j : ι) : 0 ≤ e i j :=
    mul_nonneg (by positivity) (ent_nn (hf i j) (hf j i) (hs i j))
  have h0 (i j : ι) : |v i j|^3 ≤ q i j ^ 2 * e i j :=
    edge_cube hc (hf i j) (hf j i) (hs i j) (hu i j)
  have h := sum_cube (fun i => ∑ j, v i j) (fun i => ∑ j, q i j) (fun i => ∑ j, e i j)
    (fun i => sum_nonneg fun j _ => hq i j) (fun i => sum_nonneg fun j _ => he i j)
    (fun i => sum_cube (v i) (q i) (e i) (hq i) (he i) (h0 i))
  have hE : (∑ i, ∑ j, e i j) = (C * M / 2) * sigma f := by
    simp only [sigma,mul_sum,e]
  rw [hE,show (∑ i, ∑ j, v i j) = 2 * W f z from current_sum hb z u,
      show (∑ i, ∑ j, q i j) = 4 * D f z from traffic_sum f z,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

theorem mode_with {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p C M : ℝ}
    (hg : CycleCap (xy z) M) (hM : 0 ≤ M) (hc : Cap C) (hC : 0 ≤ C)
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) :
    |ω|^3 * V μ z ≤ C * M * r^2 * sigma (flow μ k) := by
  have hμ (i : ι) := hp.trans_le (hl i)
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  have hfs (i j : ι) : 0 < flow μ k i j ↔ 0 < flow μ k j i := by
    simp only [flow,mul_pos_iff_of_pos_left (hμ i),mul_pos_iff_of_pos_left (hμ j),hs i j]
  have hv := V_pos hμ hz
  obtain ⟨hw,hd⟩ := spectral hb hm
  have hu := cubic_current hg hM hc hC hf hfs hb
  rw [hw,hd,abs_mul,abs_of_pos hv] at hu
  apply le_of_mul_le_mul_right _ (pow_pos hv 2)
  linarith only [hu]

/-- Cubic coherence bound. No normalization, irreducibility, or sign
    assumption on ω or r is required. -/
theorem cubic_mode {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p C : ℝ}
    (hg : CycleBound (xy z)) (hc : Cap C) (hC : 0 ≤ C)
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) :
    p * |ω|^3 ≤ C * r^2 * sigma (flow μ k) := by
  have hμ (i : ι) := hp.trans_le (hl i)
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  have hfs (i j : ι) : 0 < flow μ k i j ↔ 0 < flow μ k j i := by
    simp only [flow,mul_pos_iff_of_pos_left (hμ i),mul_pos_iff_of_pos_left (hμ j),hs i j]
  have hv := V_pos hμ hz
  have hu := mode_with hg.cap (sum_nonneg fun _ _ => norm2_nn _) hc hC hk hs hp hl hb hz hm
  have hσ : 0 ≤ sigma (flow μ k) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => ent_nn (hf i j) (hf j i) (hfs i j)
  have hvp : p * allMass (xy z) ≤ V μ z := by
    rw [allMass,mul_sum,V]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hl i) (norm2_nn _))
  have hcomp := mul_le_mul_of_nonneg_right hvp
    (show 0 ≤ C * r^2 * sigma (flow μ k) by positivity)
  apply le_of_mul_le_mul_right _ hv
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,hcomp]

/-! Sharp scalar cap. No estimate for π or for the optimizing root is
    needed. The interval and the logarithm signs are proved below. -/

private lemma deriv_H {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt H (1/((1-x)*(1+x))) x := by
  have hL := sub_pos.mpr h1
  have hR : 0 < 1+x := by positivity
  have hD := ((hasDerivAt_id' x).const_add 1).div
    ((hasDerivAt_id' x).const_sub 1) hL.ne'
  unfold H
  convert (hD.log (div_pos hR hL).ne').div_const 2 using 1
  field_simp
  ring

/-- E(s)=0 is the stationary equation for the scalar ratio. -/
def E (s : ℝ) := 2*(1-s^2)*H s - s

/-- Bracket the root using only log 2 ∈ [1/2,1]. -/
theorem exists_root : ∃ s : ℝ, 3/5 ≤ s ∧ s < 1 ∧ E s = 0 := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have ha : 0 ≤ E (3/5) := by
    rw [E,H,show (1+(3:ℝ)/5)/(1-3/5) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [hl]
  have hb : E (31/33) ≤ 0 := by
    rw [E,H,show (1+(31:ℝ)/33)/(1-31/33) = 2^5 by norm_num,Real.log_pow]
    norm_num
    linarith only [hu]
  have hct : ContinuousOn H (Set.Icc (3/5) (31/33)) := by
    intro x hx
    exact (deriv_H (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hce : ContinuousOn E (Set.Icc (3/5) (31/33)) := by
    unfold E
    exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2)) |>.mul hct).sub
      continuousOn_id
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ)/5 ≤ 31/33) hce
    (show 0 ∈ Set.Icc (E (31/33)) (E (3/5)) from ⟨hb,ha⟩)
  exact ⟨s,hs.1,by linarith [hs.2],he⟩

private def gap (s x : ℝ) := 2*s*(1-s^2)*H x - x^2
private def B (s x : ℝ) := 1-s^2-s*x-x^2

private lemma B_anti {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    B s y ≤ B s x := by
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hxy hs,pow_le_pow_left₀ hx hxy 2]

private lemma gap_compare {s a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hd : ∀ x, a ≤ x → x ≤ b → 0 ≤ t*(s-x)*B s x) :
    t * gap s a ≤ t * gap s b := by
  have deriv_on (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun y => t * gap s y)
        (2*(t*(s-x)*B s x)/((1-x)*(1+x))) x := by
    have h0 := ha.trans hx.1
    have h1 := hx.2.trans_lt hb
    have hp := sub_pos.mpr h1
    have hq : 0 < 1+x := by positivity
    unfold gap B
    convert (((deriv_H h0 h1).const_mul (2*s*(1-s^2))).sub (hasDerivAt_pow 2 x)).const_mul t using 1
    norm_num
    field_simp
    ring
  have hmono : MonotoneOn (fun y => t * gap s y) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (deriv_on x hx).continuousAt.continuousWithinAt)
      (fun x hx => (deriv_on x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := interior_subset hx
    rw [(deriv_on x h).deriv]
    exact div_nonneg (mul_nonneg (by norm_num) (hd x h.1 h.2))
      (mul_nonneg (sub_nonneg.mpr (h.2.trans hb.le)) (add_nonneg zero_le_one (ha.trans h.1)))
  exact hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- Sufficient tangency test. Nonnegative residuals also cover
    rational approximations from the correct side. -/
theorem tangent {s : ℝ} (hs : 3/5 ≤ s) (h1 : s < 1) (he : 0 ≤ E s) :
    Cap (2*s*(1-s^2)/π) := by
  have hs0 : 0 ≤ s := by linarith
  have gs : 0 ≤ gap s s := by
    unfold gap
    unfold E at he
    linarith only [mul_nonneg hs0 he]
  have g0 : gap s 0 = 0 := by simp [gap,H]
  have bs : B s s ≤ 0 := by unfold B; nlinarith [sq_nonneg (s-3/5)]
  intro x hx hx1
  rw [mul_div_cancel₀ _ Real.pi_pos.ne']
  apply sub_nonneg.mp
  change 0 ≤ gap s x
  rcases le_total x s with hxs | hsx
  · rcases le_total 0 (B s x) with hbx | hbx
    · have h := gap_compare (s:=s) (t:=1) le_rfl hx.le hx1 (fun y hy hyx =>
        mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr (hyx.trans hxs)))
          (hbx.trans (B_anti hs0 hy hyx)))
      linarith only [h,g0]
    · have h := gap_compare (s:=s) (t:=-1) hx.le hxs h1 (fun y hxy hys =>
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hys))
          ((B_anti hs0 hx.le hxy).trans hbx))
      linarith only [h,gs]
  · have h := gap_compare (s:=s) (t:=1) hs0 hsx hx1 (fun y hsy _ =>
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr hsy))
        ((B_anti hs0 hs0 hsy).trans bs))
    linarith only [h,gs]

/-- Scalar profile and its exact optimal value. -/
def profile (x : ℝ) := x^2/(π*H x)
def Cstar := sSup (profile '' Set.Ioo 0 1)

private lemma H_pos {x : ℝ} (hx : 0 < x) (h1 : x < 1) : 0 < H x := by
  apply div_pos _ (by norm_num)
  apply Real.log_pos
  exact (one_lt_div (sub_pos.mpr h1)).mpr (by linarith)

theorem cap_iff (C : ℝ) : Cap C ↔ ∀ x ∈ Set.Ioo (0:ℝ) 1, profile x ≤ C := by
  constructor
  · intro h x hx
    rw [profile,div_le_iff₀ (mul_pos pi_pos (H_pos hx.1 hx.2))]
    linarith only [h x hx.1 hx.2]
  · intro h x hx hx1
    have hv := h x ⟨hx,hx1⟩
    rw [profile,div_le_iff₀ (mul_pos pi_pos (H_pos hx hx1))] at hv
    linarith only [hv]

theorem root_value {s : ℝ} (hs : 3/5 ≤ s) (h1 : s < 1) (he : E s = 0) :
    profile s = 2*s*(1-s^2)/π := by
  have h0 : 0 < s := by linarith
  unfold profile
  rw [div_eq_div_iff (mul_pos pi_pos (H_pos h0 h1)).ne' pi_pos.ne']
  unfold E at he
  linarith only [congrArg (fun y => π*s*y) he]

/-- The supremum is attained by every root in the certified interval. -/
theorem sharp_scalar {s : ℝ} (hs : 3/5 ≤ s) (h1 : s < 1) (he : E s = 0) :
    IsGreatest (profile '' Set.Ioo 0 1) (profile s) ∧ Cstar = 2*s*(1-s^2)/π := by
  have hc : Cap (profile s) := by rw [root_value hs h1 he]; exact tangent hs h1 he.ge
  have hg : IsGreatest (profile '' Set.Ioo 0 1) (profile s) := by
    refine ⟨⟨s,⟨by linarith,h1⟩,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (cap_iff _).mp hc x hx
  exact ⟨hg,hg.csSup_eq.trans (root_value hs h1 he)⟩

theorem sharp_cap : 0 < Cstar ∧ Cap Cstar ∧ ∀ c, Cap c → Cstar ≤ c := by
  obtain ⟨s,hs,h1,he⟩ := exists_root
  have h0 : 0 < s := by linarith
  have hg := (sharp_scalar hs h1 he).1
  rw [show Cstar = profile s from hg.csSup_eq]
  refine ⟨div_pos (pow_pos h0 2) (mul_pos pi_pos (H_pos h0 h1)),?_,?_⟩
  · rw [root_value hs h1 he]
    exact tangent hs h1 he.ge
  · intro c hc
    exact (cap_iff _).mp hc s ⟨h0,h1⟩

/-- Final theorem for the true entropy with no scalar or optimization
    hypothesis. The geometric input remains explicit. -/
theorem high_coherence {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p : ℝ}
    (hg : CycleBound (xy z))
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) :
    p * |ω|^3 ≤ Cstar * r^2 * sigma (flow μ k) :=
  cubic_mode hg sharp_cap.2.1 sharp_cap.1.le hk hs hp hl hb hz hm

/-! A geometric reduction that retains the chord second-moment deficit.
    Only a chord version of weighted isoperimetry plus segmentwise Jensen
    is used as an input in this part. -/

section Chords
omit [Fintype ι]

def sqStep (z : ι → Pt) (i j : ι) := norm2 (z j - z i)

/-- The mean square along a line segment. -/
def moment (z : ι → Pt) (i j : ι) :=
  (norm2 (z i) + norm2 (z j))/2 - sqStep z i j/6

def weighted (z : ι → Pt) (i j : ι) :=
  len (z i) (z j) * (moment z i j) ^ (1/4 : ℝ)

/-- Input: the Csató inequality after applying Jensen separately on
    each straight segment. There is no claim to formalize the integral. -/
def ChordBound (z : ι → Pt) : Prop :=
  ∀ i s, (s ++ [i]).Nodup →
    2*π * |signed z i (s ++ [i])|^3 ≤ walk (weighted z) i (s ++ [i]) ^ 4

private lemma moment_nn (z : ι → Pt) (i j : ι) : 0 ≤ moment z i j := by
  have h : 6 * moment z i j = norm2 (z i) + norm2 (z j) + norm2 (z i + z j) := by
    simp only [moment,sqStep,norm2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    ring
  linarith only [h,norm2_nn (z i),norm2_nn (z j),norm2_nn (z i + z j)]

private lemma weighted_four (z : ι → Pt) (i j : ι) :
    weighted z i j ^ 4 = step z i j ^ 3 * moment z i j := by
  rw [weighted,mul_pow,← Real.rpow_mul_natCast (moment_nn z i j),
      show (1/4 : ℝ) * ((4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,step_cube,← len_sq,← pow_mul]

private lemma young_four {v q e : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (h : v^4 = q^3 * e) (X Y : ℝ) :
    4*X^3*Y*v ≤ 3*X^4*q + Y^4*e := by
  rcases hq.eq_or_lt with hz | hp
  · have hv : v = 0 := by
      rw [← hz] at h
      simpa using h
    rw [← hz,hv,mul_zero,mul_zero,zero_add]
    exact mul_nonneg (by positivity) he
  · apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    have hs := mul_nonneg (sq_nonneg (Y*v-X*q))
      (show 0 ≤ (Y*v+X*q)^2 + 2*(X*q)^2 by positivity)
    linarith only [hs,congrArg (fun a => Y^4 * a) h]

private lemma walk_four_aux (z : ι → Pt) (i : ι) (l : List ι) (X Y : ℝ) :
    4*X^3*Y*walk (weighted z) i l ≤
      3*X^4*walk (step z) i l + Y^4*walk (moment z) i l ∧
    (walk (step z) i l = 0 → walk (weighted z) i l = 0) := by
  induction l generalizing i with
  | nil => simp [walk]
  | cons j l ih =>
    obtain ⟨ha,hb⟩ := ih j
    simp only [walk]
    have hq := step_nn z i j
    have he := moment_nn z i j
    have hw := weighted_four z i j
    constructor
    · linarith only [ha,young_four hq he hw X Y]
    · intro hz
      have hq' := (cost_walk z 0 j l).2
      have hq0 : step z i j = 0 := by linarith only [hq,hq',hz]
      rw [hq0] at hw
      have hv : weighted z i j = 0 := by simpa using hw
      rw [hv,hb (by linarith only [hq0,hz]),zero_add]

/-- Finite (4/3,4) Hölder on a list of edges, including zero steps. -/
theorem walk_four (z : ι → Pt) (i : ι) (l : List ι) :
    walk (weighted z) i l ^ 4 ≤ walk (step z) i l ^ 3 * walk (moment z) i l := by
  obtain ⟨ha,hb⟩ := walk_four_aux z i l (walk (weighted z) i l) (walk (step z) i l)
  rcases ((cost_walk z 0 i l).2).eq_or_lt with hz|hp
  · simp [hb hz.symm,← hz]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [ha]

private lemma moments (z : ι → Pt) (i : ι) (l : List ι) :
    walk (moment z) i l = mass z l + (norm2 (z i) - norm2 (z (finish i l)))/2 -
      walk (sqStep z) i l/6 := by
  induction l generalizing i with
  | nil => simp [walk,mass,finish]
  | cons j l ih =>
    rw [walk,ih]
    simp only [moment,walk,finish,mass,List.map_cons,List.sum_cons]
    ring

private lemma energy_nn (z : ι → Pt) (i : ι) (l : List ι) : 0 ≤ walk (sqStep z) i l := by
  induction l generalizing i with
  | nil => exact le_rfl
  | cons j l ih => exact add_nonneg (norm2_nn _) (ih j)

/-- Stronger than CycleBound by the full sum of chord energies divided by six. -/
theorem ChordBound.deficit {z : ι → Pt} (hg : ChordBound z) (i : ι) (s : List ι)
    (hs : (s ++ [i]).Nodup) :
    2*π * |signed z i (s ++ [i])|^3 ≤
      (mass z (s ++ [i]) - walk (sqStep z) i (s ++ [i])/6) *
        walk (step z) i (s ++ [i]) ^ 3 := by
  have hc (j : ι) (l : List ι) : finish j (l ++ [i]) = i := by
    induction l generalizing j with
    | nil => rfl
    | cons k l ih => exact ih k
  have h := (hg i s hs).trans (walk_four z i (s ++ [i]))
  rw [moments,hc,sub_self,zero_div,add_zero,mul_comm (walk (step z) i (s ++ [i]) ^ 3)] at h
  exact h

theorem ChordBound.cycle {z : ι → Pt} (hg : ChordBound z) : CycleBound z := by
  intro i s hs
  exact (hg.deficit i s hs).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (div_nonneg (energy_nn _ _ _) (by norm_num)))
    (pow_nonneg (cost_walk z 0 i (s ++ [i])).2 _))

private lemma energy_gap {z : ι → Pt} {δ : ℝ} (hδ : ∀ i j, z i ≠ z j → δ ≤ sqStep z i j)
    (i : ι) (l : List ι) :
    walk (step z) i l = 0 ∨ δ ≤ walk (sqStep z) i l := by
  induction l generalizing i with
  | nil => exact Or.inl rfl
  | cons j l ih =>
    rcases ih j with hz|hp
    · by_cases h : z i = z j
      · left
        rw [walk,hz,add_zero,step,h,len_self,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
      · exact Or.inr ((hδ i j h).trans (le_add_of_nonneg_right (energy_nn z j l)))
    · exact Or.inr (hp.trans (le_add_of_nonneg_left (norm2_nn _)))

end Chords

/-- Finitely many distinct readings allow one uniform improvement. -/
theorem ChordBound.strict_cap [Nonempty ι] {z : ι → Pt}
    (hg : ChordBound z) (hq : 0 < allMass z) :
    ∃ M, 0 ≤ M ∧ M < allMass z ∧ CycleCap z M := by
  classical
  let d := fun e : ι × ι => if z e.1 = z e.2 then 1 else sqStep z e.1 e.2
  have hd (e : ι × ι) : 0 < d e := by
    unfold d
    split
    · exact one_pos
    · rename_i h
      rw [sqStep,← len_sq]
      exact pow_pos (len_pos h) 2
  obtain ⟨e,_,he⟩ := exists_min_image univ d univ_nonempty
  have hδ (i j : ι) (h : z i ≠ z j) : d e ≤ sqStep z i j := by
    simpa only [d,if_neg h] using he (i,j) (mem_univ _)
  let M := max 0 (allMass z - d e/6)
  have hm : M < allMass z := max_lt hq (by linarith only [hd e])
  refine ⟨M,le_max_left _ _,hm,?_⟩
  intro i s hs
  refine (hg.deficit i s hs).trans ?_
  rcases energy_gap hδ i (s ++ [i]) with hz|hp
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right
      ((sub_le_sub (mass_le z hs) (div_le_div_of_nonneg_right hp (by norm_num))).trans
        (le_max_right _ _)) (pow_nonneg (cost_walk z 0 i (s ++ [i])).2 _)

/-- Strict cubic inequality for every non-real mode. The only geometric
    hypothesis is weighted isoperimetry on chords after segmentwise Jensen. -/
theorem strict_high_coherence {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p : ℝ}
    (hg : ChordBound (xy z))
    (hk : ∀ i j, 0 ≤ k i j) (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0) :
    p * |ω|^3 < Cstar * r^2 * sigma (flow μ k) := by
  haveI : Nonempty ι := by
    by_contra h
    exact hz (funext fun i => (h ⟨i⟩).elim)
  have hq : 0 < allMass (xy z) := by
    simpa only [V,one_mul,allMass] using V_pos (μ:=fun _ => 1) (fun _ => one_pos) hz
  obtain ⟨M,hM,hMQ,hg'⟩ := hg.strict_cap hq
  have hu := mode_with hg' hM sharp_cap.2.1 sharp_cap.1.le hk hs hp hl hb hz hm
  have hv := V_pos (fun i => hp.trans_le (hl i)) hz
  have hmv : p * M < V μ z := by
    refine (mul_lt_mul_of_pos_left hMQ hp).trans_le ?_
    rw [allMass,mul_sum,V]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hl i) (norm2_nn _))
  have hpos := (mul_pos hp (pow_pos (abs_pos.mpr hω) 3)).trans_le
    (high_coherence hg.cycle hk hs hp hl hb hz hm)
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_lt_mul_of_pos_right hmv hpos]

/-- The scalar equation has exactly one solution in the open unit interval. -/
theorem unique_root : ∃! s : ℝ, s ∈ Set.Ioo (0:ℝ) 1 ∧ E s = 0 := by
  obtain ⟨s,hs,h1,he⟩ := exists_root
  refine ⟨s,⟨⟨by linarith,h1⟩,he⟩,?_⟩
  rintro x ⟨⟨hx,hx1⟩,hxE⟩
  have hl : x < H x := by
    have ha : 0 < 1+x := by positivity
    have hb := sub_pos.mpr hx1
    have h := eps_lt_ent ha.le hb.le (iff_of_true ha hb) (by linarith)
    rw [eps,ent,show 1+x+(1-x) = 2 by ring,show 1+x-(1-x) = 2*x by ring] at h
    unfold H
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith only [h]
  have hx3 : 3/5 ≤ x := by
    by_contra! h
    have hsq : x^2 ≤ (3/5 : ℝ)^2 := pow_le_pow_left₀ hx.le h.le _
    have hpos : 1 < 2*(1-x^2) := by linarith
    have hlt := mul_lt_mul_of_pos_left hpos hx
    unfold E at hxE
    linarith only [hxE,hlt,mul_lt_mul_of_pos_left hl (zero_lt_one.trans hpos)]
  have hc := (sharp_scalar hs h1 he).2.symm.trans (sharp_scalar hx3 hx1 hxE).2
  have ht := (div_left_inj' Real.pi_pos.ne').mp hc
  have hfactor : (s-x)*(1-s^2-s*x-x^2) = 0 := by linarith only [ht]
  have hneg : 1-s^2-s*x-x^2 < 0 := by nlinarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hneg.ne)).symm

#check ChordBound
#check strict_high_coherence
#check sharp_scalar
#check unique_root
#print axioms ChordBound.deficit
#print axioms ChordBound.strict_cap
#print axioms cube_potential
#print axioms cubic_current
#print axioms sharp_cap
#print axioms high_coherence
#print axioms unique_root
#print axioms strict_high_coherence
end Five.Bridge.Coherence
