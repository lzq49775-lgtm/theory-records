import FiveTangent

noncomputable section
namespace Five
open Real
set_option maxHeartbeats 1200000

abbrev Pt := ℝ × ℝ
def norm2 (u : Pt) := u.1^2 + u.2^2
def wedge (u v : Pt) := u.1*v.2 - u.2*v.1

private theorem cot_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b < 1) :
    cotW a - cotW (a+b) = sin (π*b)/(sin (π*a)*sin (π*(a+b))) := by
  have sa := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha)
    (mul_lt_of_lt_one_right pi_pos (show a < 1 by linarith))
  have sc := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (add_pos ha hb))
    (mul_lt_of_lt_one_right pi_pos h)
  unfold cotW
  rw [div_sub_div _ _ sa.ne' sc.ne']
  congr 1
  have he := sin_sub (π*(a+b)) (π*a)
  rw [show π*(a+b)-π*a=π*b by ring] at he
  linarith only [he]

private theorem cot_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b < 1) :
    0 < cotW a - cotW (a+b) ∧
    (cotW a - cotW (a+b))*(cotW b - cotW (a+b)) = 1 + cotW (a+b)^2 := by
  have sa := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha)
    (mul_lt_of_lt_one_right pi_pos (show a < 1 by linarith))
  have sb := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hb)
    (mul_lt_of_lt_one_right pi_pos (show b < 1 by linarith))
  have sc := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (add_pos ha hb))
    (mul_lt_of_lt_one_right pi_pos h)
  have h' := cot_diff hb ha (show b+a<1 by linarith)
  rw [add_comm b a] at h'
  rw [cot_diff ha hb h, h']
  refine ⟨by positivity, ?_⟩
  unfold cotW
  calc
    _ = 1/(sin (π*(a+b)))^2 := by field_simp; ring
    _ = _ := by
      rw [div_pow, add_div' _ _ _ (pow_ne_zero 2 sc.ne')]
      rw [one_mul, sin_sq_add_cos_sq]

/-- Merge two adjacent edge vectors. Angles are measured in units of π. -/
theorem merge_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b < 1) (u v : Pt) :
    2*|wedge u v| + cotW (a+b)*norm2 (u+v) ≤ cotW a*norm2 u + cotW b*norm2 v := by
  obtain ⟨hp,he⟩ := cot_pair ha hb h
  let P := cotW a - cotW (a+b)
  let t := cotW (a+b)
  have hh := congrArg (fun r : ℝ => r * norm2 v) he
  dsimp [norm2] at hh
  apply le_of_mul_le_mul_left _ hp
  rcases le_total 0 (wedge u v) with hs|hs
  · rw [abs_of_nonneg hs]
    have hj := add_nonneg (sq_nonneg (P*u.1-t*v.1-v.2)) (sq_nonneg (P*u.2-t*v.2+v.1))
    dsimp [P,t] at hj
    simp only [wedge,norm2,Prod.fst_add,Prod.snd_add]
    linarith only [hj,hh]
  · rw [abs_of_nonpos hs]
    have hj := add_nonneg (sq_nonneg (P*u.1-t*v.1+v.2)) (sq_nonneg (P*u.2-t*v.2-v.1))
    dsimp [P,t] at hj
    simp only [wedge,norm2,Prod.fst_add,Prod.snd_add]
    linarith only [hj,hh]

abbrev Edge := Pt × ℝ
def total : List Edge → ℝ
  | [] => 0
  | e::l => e.2 + total l
def displacement : List Edge → Pt
  | [] => 0
  | e::l => e.1 + displacement l
def area : List Edge → ℝ
  | [] => 0
  | e::l => wedge e.1 (displacement l) + area l
def score : List Edge → ℝ
  | [] => 0
  | e::l => cotW e.2 * norm2 e.1 + score l

private theorem total_nonneg (l : List Edge) (h : ∀ e ∈ l, 0 < e.2) : 0 ≤ total l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [total]
    exact add_nonneg (h e (by simp)).le (ih fun x hx => h x (by simp [hx]))

theorem closed_chain (l : List Edge) (h : ∀ e ∈ l, 0 < e.2)
    (h1 : total l = 1) (hz : displacement l = 0) : 2*|area l| ≤ score l := by
  match l with
  | [] => simp [total] at h1
  | [u] =>
    simp [displacement] at hz
    simp [area,displacement,score,hz,norm2,wedge]
  | [u,v] =>
    simp [total] at h1
    simp [displacement] at hz
    have hv : v.1 = -u.1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    have hb : v.2 = 1-u.2 := by linarith
    have hc : cotW v.2 = -cotW u.2 := by
      unfold cotW
      rw [hb, mul_sub, mul_one, sin_pi_sub, cos_pi_sub, neg_div]
    simp [area, displacement, score, hv, hc, norm2, wedge, mul_comm]
  | u::v::r::l =>
    let z : Edge := (u.1+v.1,u.2+v.2)
    have hu := h u (by simp)
    have hv := h v (by simp)
    have hr := h r (by simp)
    have hl : ∀ e ∈ l, 0 < e.2 := fun e he => h e (by simp [he])
    have huv : u.2+v.2 < 1 := by
      simp only [total] at h1
      linarith [total_nonneg l hl]
    have ih := closed_chain (z::r::l)
      (by simp only [List.forall_mem_cons]; exact ⟨add_pos hu hv,hr,hl⟩)
      (by simp only [total,z,add_assoc]; simpa only [total] using h1)
      (by simp only [displacement,z,add_assoc]; simpa only [displacement] using hz)
    have he : area (u::v::r::l) = wedge u.1 v.1 + area (z::r::l) := by
      simp only [area,displacement,z,wedge,Prod.fst_add,Prod.snd_add]
      ring
    rw [he]
    have hm := merge_step hu hv huv u.1 v.1
    have ha := abs_add_le (wedge u.1 v.1) (area (z::r::l))
    simp only [score,z] at ih ⊢
    dsimp [z] at ha
    linarith only [ha, ih, hm]
termination_by l.length
decreasing_by simp

#print axioms closed_chain
end Five
