import ThreePorts

/-! Local realizations for one tree. The two positive currents and their
common distance scale are specified before z is chosen. -/
namespace Diode.Three
noncomputable section
open Material Filter Topology

def P (b f r : ℝ) : Pt := (1-b*f,2+b*r)
def M (a : ℝ) : Pt := (1+a,2)
def J : Pt := (1,1)

structure Branch (b f r : ℝ) : Prop where
  scale : 0 < b
  posF : 0 < f
  posR : 0 < r
  topF : b*f ≤ 1
  topR : b*r ≤ 1

variable {t a b f r i j : ℝ}

theorem Branch.inside (h : Branch b f r) : Inside (P b f r) := by
  obtain ⟨_,_,_,_,_⟩ := h
  simp only [Inside,P]
  exact ⟨by linarith,by nlinarith,by nlinarith,by linarith⟩

theorem M_in (ha : 0 < a) (ha' : a < 1/4) : Inside (M a) := by
  simp only [Inside,M]
  exact ⟨by linarith,by linarith,by norm_num,by norm_num⟩

theorem P_lo (h : Branch b f r) : (P b f r).1 ≤ 1 :=
  sub_le_self _ (mul_pos h.scale h.posF).le
theorem P_hi (h : Branch b f r) : 2 ≤ (P b f r).2 :=
  le_add_of_nonneg_right (mul_pos h.scale h.posR).le

theorem Branch.descend (ht : 1 < t) (h : Branch b f r) (hi : 0 < i) (hj : 0 < j)
    (hil : i < t*j) (hjl : j < t*i) :
    ∃ c, Branch c (i*f) (j*r) ∧ ∀ᶠ z in 𝓝[>] (0:ℝ),
      Port t z (P b f r) (P c (i*f) (j*r)) (i*f) (j*r) := by
  have hb := h.scale
  have hf := h.posF
  have hr := h.posR
  have choose : ∀ᶠ c in 𝓝[>] (0:ℝ),
      c*i < b ∧ c*j < b ∧
      (b-c*i)*j < i*t*(b-c*j) ∧ i*(b-c*j) < t*(b-c*i)*j := by
    refine Filter.Eventually.and (near (by fun_prop) (by fun_prop) (by simpa using hb)) ?_
    refine Filter.Eventually.and (near (by fun_prop) (by fun_prop) (by simpa using hb)) ?_
    refine Filter.Eventually.and (near (by fun_prop) (by fun_prop) ?_)
      (near (by fun_prop) (by fun_prop) ?_)
    · linarith only [mul_lt_mul_of_pos_right hjl hb]
    · linarith only [mul_lt_mul_of_pos_right hil hb]
  obtain ⟨c,hc,ci,cj,cl,cu⟩ := (eventual_pos.and choose).exists
  have fi : c*(i*f) < b*f := by rw [← mul_assoc];exact mul_lt_mul_of_pos_right ci hf
  have rj : c*(j*r) < b*r := by rw [← mul_assoc];exact mul_lt_mul_of_pos_right cj hr
  have h' : Branch c (i*f) (j*r) :=
    ⟨hc,mul_pos hi hf,mul_pos hj hr,fi.le.trans h.topF,rj.le.trans h.topR⟩
  refine ⟨c,h',Port.mix ht h.inside h'.inside (by simp only [P];linarith only [rj]) h'.posR B A ?_ ?_⟩
  all_goals
    simp only [dx,dy,low (P_lo h),low (P_lo h'),high (P_hi h),high (P_hi h'),left,mid,flip]
    simp only [P]
  · linarith only [mul_lt_mul_of_pos_right cl (mul_pos hf hr)]
  · linarith only [mul_lt_mul_of_pos_right cu (mul_pos hf hr)]

theorem Branch.toMiddle (ht : 1 < t) (h : Branch b f r) (ha : 0 < a) (ha' : a < 1/4) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z (P b f r) (M a) f r := by
  have c : 1 ≤ (M a).1 := by simp [M,ha.le]
  have d : (M a).1 ≤ 2 := by simp only [M];linarith
  have k : 2 ≤ (M a).2 := le_rfl
  have q := mul_lt_mul_of_pos_right ht (mul_pos h.scale (mul_pos h.posF h.posR))
  apply Port.mix ht h.inside (M_in ha ha') (lt_add_of_pos_right _ (mul_pos h.scale h.posR)) h.posR B A
  all_goals
    simp only [dx,dy,low (P_lo h),high (P_hi h),center c d,high k,left,mid,flip]
    simp only [P,M]
    linarith only [q]

theorem Branch.toHot (ht : 1 < t) (h : Branch b f r) (hrf : r ≤ f) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z (P b f r) H f r := by
  have jin : Inside J := by norm_num [Inside,J]
  have j1 : J.1 ≤ 1 := le_rfl
  have j2 : J.2 ≤ 1 := le_rfl
  have q := mul_lt_mul_of_pos_right ht (mul_pos h.scale (mul_pos h.posF h.posR))
  have e : ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z (P b f r) J f r := by
    apply Port.mix ht h.inside jin (lt_of_lt_of_le (by norm_num [J] : J.2 < 2) (P_hi h)) h.posR B A
    all_goals
      simp only [dx,dy,low (P_lo h),high (P_hi h),low j1,low j2,left,mid,flip]
      simp only [P,J]
      linarith only [q]
  have k : ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z J H f r := by
    apply Port.mix ht jin (by norm_num [Inside,H]) (by norm_num [H,J]) h.posR A C
    all_goals
      simp only [dx,dy,low j1,low j2,high (by norm_num [H] : 2 ≤ H.1),
        low (by norm_num [H] : H.2 ≤ 1),left,mid,flip]
      simp only [J,H]
      linarith only [h.posR,hrf,mul_lt_mul_of_pos_left ht h.posF]
  filter_upwards [e,k] with z p s using p.serial s

theorem inject (ht : 1 < t) (ha : 0 < a) (ha' : a < 1/4) (hr : 0 < r) (hrf : r ≤ f) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z O (M a) f r := by
  have c : 1 ≤ (M a).1 := by simp [M,ha.le]
  have d : (M a).1 ≤ 2 := by simp only [M];linarith
  apply Port.mix ht (by norm_num [Inside,O]) (M_in ha ha') (by norm_num [M,O]) hr B C
  all_goals
    simp only [dx,dy,low (by norm_num [O] : O.1 ≤ 1),high (by norm_num [O] : 2 ≤ O.2),
      center c d,high (show 2 ≤ (M a).2 from le_rfl),left,mid,flip]
    simp only [M,O]
    linarith only [mul_lt_mul_of_pos_left ht (hr.trans_le hrf),hrf,mul_pos ha hr]

theorem trunk (t z : ℝ) (ha : 0 < a) (ha' : a < 1/4) (hr : 0 < r) :
    Port t z (M a) (mirror (M a)) ((1-2*a)*r) r := by
  apply Port.one (M_in ha ha') (M_in ha ha').mirror_in C hr
  all_goals
    simp only [dx,dy,M,mirror]
    rw [center (by linarith) (by linarith),center (by linarith) (by linarith)]
    simp only [mid]
    ring

end
end Diode.Three
