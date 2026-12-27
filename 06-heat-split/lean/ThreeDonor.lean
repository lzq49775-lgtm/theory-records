import ThreeBox

noncomputable section
set_option maxHeartbeats 1500000
namespace Three

/-- The high-flow half score times (1+x). This expression uses the
high-flow temperature rises obtained from a unit rise at low flow. -/
def highScore (x u v w : ℝ) :=
  (1+x-2*x*(1-u/2))*half u v w +
  2*x*(1-u/2)*v*(v/2+w*(1-v/2)) +
  2*x*(1-u/2)*(1-v)*w*(w/2)

def residual (x a m u v w : ℝ) :=
  (2*x*(1-prodE u v w)+a*(1+x-2*x*prodE u v w))*(1+x) -
  2*x*m*highScore x u v w

def gapD (x a m u v w : ℝ) :=
  residual x a m ((1-x)*u) ((1-x)*v) ((1-x)*w)

variable {q y a m x u v w : ℝ}

theorem full_identity (x a m : ℝ) :
    gapD x a m 1 1 1 = (1-x)*(1+x)*Dpoly x a m := by
  unfold gapD residual prodE highScore half Dpoly; ring

theorem missing_identity (x a m : ℝ) :
    3*(1+x+x^2)*gapD x a m 1 0 1 = (x+3)*gapD x a m 1 1 1 +
      x*(1-x)*(1+x)*(2*a*x^3+4*a*x^2+4*a*x+2*a+2*x^3+4*x^2+x) := by
  unfold gapD residual prodE highScore half; ring

theorem donor_vertices (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : End u) (hv : End v) (hw : End w) : 0 ≤ gapD x a m u v w := by
  have hp := sub_pos.mpr hb
  have ha := h.a_pos
  have hm := sub_pos.mpr h.m_ub
  have hall : 0 ≤ gapD x a m 1 1 1 := by
    rw [full_identity]
    exact mul_nonneg (by positivity) (donor_min h hx).1
  have hmiss : 0 ≤ gapD x a m 1 0 1 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 3*(1+x+x^2) by positivity)
    rw [missing_identity]; positivity
  have h0 := mul_nonneg ha.le (show 0 ≤ (1-x)*(1+x) by positivity)
  have h1 : 0 ≤ (1-x)*(1+x)*x^2 := by positivity
  have h2 : 0 ≤ x*(1-x)*(1+x)*(1-x)*(1-m) := by positivity
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · unfold gapD residual prodE highScore half; linarith only [h0]
  · unfold gapD residual prodE highScore half
    linarith only [h1,h2,mul_nonneg h0 (show 0 ≤ 1+2*x by positivity)]
  · unfold gapD residual prodE highScore half
    linarith only [h1,h2,mul_nonneg h0 (show 0 ≤ 1+2*x by positivity)]
  · unfold gapD residual prodE highScore half
    linarith only [mul_nonneg h1 hx.le,mul_nonneg h2 (show 0 ≤ 1+2*x by positivity),
      mul_nonneg h0 (show 0 ≤ 1+2*x+2*x^2 by positivity)]
  · unfold gapD residual prodE highScore half
    linarith only [h1,h2,mul_nonneg h0 (show 0 ≤ 1+x by positivity)]
  · exact hmiss
  · unfold gapD residual prodE highScore half
    linarith only [mul_nonneg h1 (show 0 ≤ 1+2*x by positivity),
      mul_nonneg h2 (show 0 ≤ 1+x by positivity),mul_nonneg h0 (sq_nonneg (1+x))]
  · exact hall

theorem donor_touch (h : Exact q y a m) : gapD q a m 1 1 1 = 0 := by
  rw [full_identity,(donor_min h h.q_pos).2.mpr rfl,mul_zero]

/-- Residual at an interior point minus the chord along the first axis. -/
theorem arc1 (x a m u v w : ℝ) :
    gapD x a m u v w - ((1-u)*gapD x a m 0 v w+u*gapD x a m 1 v w) =
    m*x^2*(1-x)^2*u*(1-u)*(1-(1-x)*v+(1-x)^2*v*w) := by
  unfold gapD residual prodE highScore half; ring

theorem arc2 (x a m u v w : ℝ) :
    gapD x a m u v w - ((1-v)*gapD x a m u 0 w+v*gapD x a m u 1 w) =
    m*x^2*(1-x)^2*v*(1-v)*(2-(1-x)*u)*(1-(1-x)*w) := by
  unfold gapD residual prodE highScore half; ring

theorem arc3 (x a m u v w : ℝ) :
    gapD x a m u v w - ((1-w)*gapD x a m u v 0+w*gapD x a m u v 1) =
    m*x^2*(1-x)^2*w*(1-w)*(2-(1-x)*u)*(1-(1-x)*v) := by
  unfold gapD residual prodE highScore half; ring

theorem donor_cube (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : InBox u) (hv : InBox v) (hw : InBox w) : 0 ≤ gapD x a m u v w := by
  have hm : 0 ≤ m := by linarith only [h.m_lb]
  have h0 : InBox x := ⟨hx.le,hb.le⟩
  apply box_nonneg (gapD x a m) (fun _ _ _ => donor_vertices h hx hb) _ _ _ hu hv hw
  · intro i j k hi hj hk
    rw [← sub_nonneg,arc1]
    have h1 := sub_nonneg.mpr (scaled h0 hj).2
    have h2 := sub_nonneg.mpr hi.2
    have := hi.1; have := hj.1; have := hk.1
    positivity
  · intro i j k hi hj hk
    rw [← sub_nonneg,arc2]
    have h1 : 0 ≤ 2-(1-x)*i := by linarith only [(scaled h0 hi).2]
    have h2 := sub_nonneg.mpr (scaled h0 hk).2
    have h3 := sub_nonneg.mpr hj.2
    have := hj.1
    positivity
  · intro i j k hi hj hk
    rw [← sub_nonneg,arc3]
    have h1 : 0 ≤ 2-(1-x)*i := by linarith only [(scaled h0 hi).2]
    have h2 := sub_nonneg.mpr (scaled h0 hj).2
    have h3 := sub_nonneg.mpr hk.2
    have := hk.1
    positivity

theorem donor_scaled (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1-x) (hv : 0 ≤ v) (hv' : v ≤ 1-x)
    (hw : 0 ≤ w) (hw' : w ≤ 1-x) : 0 ≤ residual x a m u v w := by
  have hp := sub_pos.mpr hb
  have he := donor_cube h hx hb
    (show InBox (u/(1-x)) from ⟨div_nonneg hu hp.le,(div_le_one hp).mpr hu'⟩)
    (show InBox (v/(1-x)) from ⟨div_nonneg hv hp.le,(div_le_one hp).mpr hv'⟩)
    (show InBox (w/(1-x)) from ⟨div_nonneg hw hp.le,(div_le_one hp).mpr hw'⟩)
  simpa only [gapD,mul_div_cancel₀ _ hp.ne'] using he

end Three
