import PulseThermal.TimingRange

/-! Independently checkable lower bounds and localization of the unique
optimal fraction. Only three interior sites are required. -/
noncomputable section
open Set
namespace PulseThermal.Timing

variable {d p q c E l t r : ℝ}

/-- For q < p the ratio of the two power deficits increases with the site. -/
theorem tilt (hq : q ∈ OpenUnit) (hp : p ∈ OpenUnit) (hqp : q < p) :
    StrictMonoOn (fun x : ℝ => (x^p-x)/(x^q-x)) OpenUnit := by
  let a := (p-q)/(1-q)
  have ha : a ∈ OpenUnit :=
    ⟨div_pos (sub_pos.mpr hqp) (sub_pos.mpr hq.2),
     (div_lt_one (sub_pos.mpr hq.2)).mpr (sub_lt_sub_right hp.2 _)⟩
  have hw (x : ℝ) (hx : x ∈ OpenUnit) : x^(1-q) ∈ OpenUnit :=
    ⟨Real.rpow_pos_of_pos hx.1 _,Real.rpow_lt_one hx.1.le hx.2 (sub_pos.mpr hq.2)⟩
  have he (x : ℝ) (hx : x ∈ OpenUnit) :
      (x^p-x)/(x^q-x) = 1-kernel a (x^(1-q)) := by
    have h1 : x^q*x^(1-q) = x := by
      rw [← Real.rpow_add hx.1,add_sub_cancel,Real.rpow_one]
    have h2 : x^q*(x^(1-q))^a = x^p := by
      rw [← Real.rpow_mul hx.1.le, show (1-q)*a = p-q from
          mul_div_cancel₀ _ (sub_pos.mpr hq.2).ne',← Real.rpow_add hx.1,add_sub_cancel]
    have hk : kernel a (x^(1-q)) * (1-x^(1-q)) = 1-(x^(1-q))^a := by
      rw [kernel_formula a (hw x hx).2.ne,div_mul_cancel₀ _ (sub_pos.mpr (hw x hx).2).ne']
    rw [div_eq_iff (denom hq.2 hx).ne']
    linear_combination -h2 + kernel a (x^(1-q)) * h1 + x^q * hk
  intro x hx y hy hxy
  dsimp only
  rw [he x hx,he y hy]
  exact sub_lt_sub_left (kernel_anti ha (Ioo_subset_Icc_self (hw x hx))
    (Ioo_subset_Icc_self (hw y hy))
    (Real.rpow_lt_rpow hx.1.le hxy (sub_pos.mpr hq.2))) _

theorem tilt_weak (hq : q ∈ OpenUnit) (hp : p ∈ OpenUnit) (hqp : q ≤ p)
    (hl : l ∈ OpenUnit) (ht : t ∈ OpenUnit) (hlt : l < t) :
    (l^p-l)*(t^q-t) ≤ (t^p-t)*(l^q-l) := by
  rcases hqp.eq_or_lt with rfl|hlt'
  · exact (mul_comm _ _).le
  exact ((div_lt_div_iff₀ (denom hq.2 hl) (denom hq.2 ht)).mp
    (tilt hq hp hlt' hl ht hlt)).le

/-- Lower certificate valid for all optimal exponents q ≤ p. -/
theorem left_test (hd : d ∈ OpenUnit) (h : Balanced d q c E) (hp : p ∈ OpenUnit)
    (hl : l ∈ OpenUnit) (ht : t ∈ OpenUnit) (hlt : l < t) (hqp : q ≤ p) :
    gap d p (ratio p d t) l ≤ 2*E := by
  have hq : q ∈ OpenUnit := ⟨h.time.1,h.time.2.trans hd.2⟩
  have h1 := tilt_weak hq hp hqp hl ht hlt
  have h2 := (h.band t (Ioo_subset_Icc_self ht)).1
  have h3 := (h.band l (Ioo_subset_Icc_self hl)).2
  have he : ratio p d t * (t^p-t) = 1+(d-1)*t-kernel d t :=
    div_mul_cancel₀ _ (denom hp.2 ht).ne'
  have h4 : ratio p d t * (l^p-l) ≤ c * (l^q-l) := by
    apply le_of_mul_le_mul_right _ (denom hp.2 ht)
    unfold gap at h2
    linarith only [mul_le_mul_of_nonneg_left h1 h.coeff.1.le,
      mul_nonneg h2 (denom hp.2 hl).le,congrArg (fun z => z*(l^p-l)) he]
  unfold gap at h3 ⊢
  linarith only [h4,h3]

/-- Lower certificate valid for all optimal exponents q ≥ p. -/
theorem right_test (hd : d ∈ OpenUnit) (h : Balanced d q c E) (hp : p ∈ OpenUnit)
    (ht : t ∈ OpenUnit) (hr : r ∈ OpenUnit) (htr : t < r) (hpq : p ≤ q) :
    gap d p (ratio p d t) r ≤ 2*E := by
  have hq : q ∈ OpenUnit := ⟨h.time.1,h.time.2.trans hd.2⟩
  have h1 := tilt_weak hp hq hpq ht hr htr
  have h2 := (h.band t (Ioo_subset_Icc_self ht)).1
  have h3 := (h.band r (Ioo_subset_Icc_self hr)).2
  have he : ratio p d t * (t^p-t) = 1+(d-1)*t-kernel d t :=
    div_mul_cancel₀ _ (denom hp.2 ht).ne'
  have h4 : ratio p d t * (r^p-r) ≤ c * (r^q-r) := by
    apply le_of_mul_le_mul_right _ (denom hp.2 ht)
    unfold gap at h2
    linarith only [mul_le_mul_of_nonneg_left h1 h.coeff.1.le,
      mul_nonneg h2 (denom hp.2 hr).le,congrArg (fun z => z*(r^p-r)) he]
  unfold gap at h3 ⊢
  linarith only [h4,h3]

theorem three_site_bound (hd : d ∈ OpenUnit) (h : Balanced d q c E) (hp : p ∈ OpenUnit)
    (hl : l ∈ OpenUnit) (ht : t ∈ OpenUnit) (hr : r ∈ OpenUnit) (hlt : l < t) (htr : t < r) :
    min (gap d p (ratio p d t) l) (gap d p (ratio p d t) r) / 2 ≤ E := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm E]
  rcases le_total q p with he|he
  · exact (min_le_left _ _).trans (left_test hd h hp hl ht hlt he)
  · exact (min_le_right _ _).trans (right_test hd h hp ht hr htr he)

/-- A numerical upper bound and two strict tests enclose the exact optimizer. -/
theorem localize {a b U : ℝ} (hd : d ∈ OpenUnit) (h : Balanced d q c E)
    (ha : a ∈ OpenUnit) (hb : b ∈ OpenUnit)
    (hl : l ∈ OpenUnit) (ht : t ∈ OpenUnit) (hr : r ∈ OpenUnit)
    (hlt : l < t) (htr : t < r) (hU : E ≤ U)
    (h1 : 2*U < gap d a (ratio a d t) l)
    (h2 : 2*U < gap d b (ratio b d t) r) : q ∈ Ioo a b := by
  have hu := mul_le_mul_of_nonneg_left hU (show (0:ℝ) ≤ 2 by norm_num)
  exact ⟨lt_of_not_ge fun hle => not_lt_of_ge
      ((left_test hd h ha hl ht hlt hle).trans hu) h1,
    lt_of_not_ge fun hle => not_lt_of_ge ((right_test hd h hb ht hr htr hle).trans hu) h2⟩

end PulseThermal.Timing
