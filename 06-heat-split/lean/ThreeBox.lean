import ThreeContact

noncomputable section
namespace Three

def InBox (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def End (x : ℝ) := x = 0 ∨ x = 1

theorem End.inside {x : ℝ} (h : End x) : InBox x := by
  rcases h with rfl | rfl <;> simp [InBox]

theorem line_nonneg {x a b f : ℝ} (hx : InBox x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : (1-x)*a+x*b ≤ f) : 0 ≤ f :=
  (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha) (mul_nonneg hx.1 hb)).trans hf

theorem box_nonneg (f : ℝ → ℝ → ℝ → ℝ)
    (corner : ∀ u v w, End u → End v → End w → 0 ≤ f u v w)
    (h1 : ∀ u v w, InBox u → InBox v → InBox w →
      (1-u)*f 0 v w+u*f 1 v w ≤ f u v w)
    (h2 : ∀ u v w, InBox u → InBox v → InBox w →
      (1-v)*f u 0 w+v*f u 1 w ≤ f u v w)
    (h3 : ∀ u v w, InBox u → InBox v → InBox w →
      (1-w)*f u v 0+w*f u v 1 ≤ f u v w)
    {u v w : ℝ} (hu : InBox u) (hv : InBox v) (hw : InBox w) : 0 ≤ f u v w := by
  have V : ∀ i j, End i → End j → 0 ≤ f i j w := fun i j hi hj =>
    line_nonneg hw (corner i j 0 hi hj (.inl rfl)) (corner i j 1 hi hj (.inr rfl))
      (h3 i j w hi.inside hj.inside hw)
  have U : ∀ i, End i → 0 ≤ f i v w := fun i hi =>
    line_nonneg hv (V i 0 hi (.inl rfl)) (V i 1 hi (.inr rfl))
      (h2 i v w hi.inside hv hw)
  exact line_nonneg hu (U 0 (.inl rfl)) (U 1 (.inr rfl)) (h1 u v w hu hv hw)

def prodE (u v w : ℝ) := (1-u/2)*(1-v)*(1-w)
def half (u v w : ℝ) := u/2+v*(1-u/2)+w*(1-v*(1-u/2))

def gapR (x a m u v w : ℝ) :=
  2*x*(m*half u v w-1+prodE ((1-x)*u) ((1-x)*v) ((1-x)*w))+(1-x)*a

variable {q y a m x u v w : ℝ}

/-- All eight receiver vertices. At 011 the residual is the sharp
one-variable inequality with a double zero at y. -/
theorem receiver_vertices (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : End u) (hv : End v) (hw : End w) : 0 ≤ gapR x a m u v w := by
  have h0 := (receiver_min h hx).1
  have h1 := mul_nonneg (sub_nonneg.mpr hb.le) h.a_pos.le
  have h2 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb.le)
  have h3 := mul_nonneg hx.le (show 0 ≤ 3*m-2 by linarith only [h.m_lb])
  have h4 : 0 ≤ x^3*(1+x) := by positivity
  have h5 := mul_nonneg hx.le (show 0 ≤ m by linarith only [h.m_lb])
  unfold Rpoly at h0
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  all_goals unfold gapR half prodE; linarith only [h0,h1,h2,h3,h4,h5]

theorem receiver_chord (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : InBox u) (hv : InBox v) (hw : InBox w) : 0 ≤ gapR x a m u v w := by
  apply box_nonneg (gapR x a m) (fun _ _ _ => receiver_vertices h hx hb) _ _ _ hu hv hw
  all_goals intros; apply le_of_eq; unfold gapR half prodE; ring

theorem prod_mono {u' v' w' : ℝ} (hu : InBox u) (hv : InBox v) (hw : InBox w)
    (hu' : u' ≤ u) (hv' : v' ≤ v) (hw' : w' ≤ w) :
    prodE u v w ≤ prodE u' v' w' := by
  have hu0 : 0 ≤ 1-u/2 := by linarith [hu.2]
  have hu0' : 0 ≤ 1-u'/2 := by linarith
  have hv0' : 0 ≤ 1-v' := by linarith [hv.2]
  have hv0 := sub_nonneg.mpr hv.2
  have hw0 := sub_nonneg.mpr hw.2
  unfold prodE
  gcongr

theorem scaled {x u : ℝ} (hx : InBox x) (hu : InBox u) : InBox ((1-x)*u) :=
  ⟨mul_nonneg (sub_nonneg.mpr hx.2) hu.1,
    mul_le_one₀ (sub_le_self _ hx.1) hu.1 hu.2⟩

/-- Receiver bound for three nominal fractions and arbitrary high-flow
fractions no larger than their endpoint chords. -/
theorem receiver_cube (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hu : InBox u) (hv : InBox v) (hw : InBox w)
    {s t r : ℝ} (hs : s ≤ (1-x)*u) (ht : t ≤ (1-x)*v) (hr : r ≤ (1-x)*w) :
    2*x*(1-prodE s t r-m*half u v w) ≤ (1-x)*a := by
  have h0 := receiver_chord h hx hb hu hv hw
  have he : InBox x := ⟨hx.le,hb.le⟩
  have h1 := prod_mono (scaled he hu) (scaled he hv) (scaled he hw) hs ht hr
  unfold gapR at h0
  linarith only [h0,mul_le_mul_of_nonneg_left h1 hx.le]

theorem receiver_touch (h : Exact q y a m) : gapR y a m 0 1 1 = 0 := by
  have h0 := (receiver_min h h.y_pos).2.mpr rfl
  unfold Rpoly at h0
  unfold gapR prodE half
  linarith only [h0]

end Three
