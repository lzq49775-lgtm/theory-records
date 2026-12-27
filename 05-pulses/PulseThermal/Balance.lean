import PulseThermal.TimingGraph

/-! Existence of an equal-height, two-peak gap for every duty. The
truncated interval is only used to establish existence. All final
inequalities range over the complete compact decay interval. -/

noncomputable section
open Set
namespace PulseThermal.Timing

variable {d p k t x a b : ℝ}

structure Balanced (d p c E : ℝ) : Prop where
  time : p ∈ Ioo 0 d
  coeff : c ∈ OpenUnit
  positive : 0 < E
  band : ∀ x ∈ UnitSeg, gap d p c x ∈ Icc 0 (2*E)
  contacts : ∃ l t r, 0 < l ∧ l < t ∧ t < r ∧ r < 1 ∧
      gap d p c l = 2*E ∧ gap d p c t = 0 ∧ gap d p c r = 2*E

theorem extend_pivot (hd : d ∈ OpenUnit) (hp : p ∈ OpenUnit) (ha : 0 < a) (hb : b < 1)
    (ht : t ∈ Ioo a b) (h : ∀ y ∈ Icc a b, ratio p d y ≤ ratio p d t) :
    ∀ y ∈ UnitSeg, 0 ≤ gap d p (ratio p d t) y := by
  intro y hy
  rcases hy.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simp [gap,kernel_zero hd.1,Real.zero_rpow hp.1.ne']
  rcases hy.2.eq_or_lt with h1 | h1
  · rw [h1]
    simp [gap]
  rw [gap_nonneg hp.2 ⟨h0,h1⟩]
  rcases lt_or_ge y a with hya | hya
  · by_contra! H
    have hh := ratio_no_valley hp hd h0 hya ht.1 (ht.2.trans hb)
    rw [min_eq_right H.le] at hh
    exact not_lt_of_ge (h a ⟨le_rfl,(ht.1.trans ht.2).le⟩) hh
  rcases lt_or_ge b y with hyb | hyb
  · by_contra! H
    have hh := ratio_no_valley hp hd (ha.trans ht.1) ht.2 hyb h1
    rw [min_eq_left H.le] at hh
    exact not_lt_of_ge (h b ⟨(ht.1.trans ht.2).le,le_rfl⟩) hh
  exact h y ⟨hya,hyb⟩

theorem pivot_left (hd : d ∈ OpenUnit) (ha : 0 < a) (hb : b < 1)
    (h : Winner d a b d t x) : t = a := by
  have hab := h.pivot.1.trans h.pivot.2
  have ht : t ∈ OpenUnit := ⟨ha.trans_le h.pivot.1,h.pivot.2.trans_lt hb⟩
  exact le_antisymm (le_of_not_gt fun hat =>
    not_lt_of_ge (h.first a ⟨le_rfl,hab⟩) (ratio_d_anti hd ⟨ha,hab.trans_lt hb⟩ ht hat)) h.pivot.1

theorem pivot_right (hd : d ∈ OpenUnit) (hk : k ∈ Ioo 0 d) (ha : 0 < a) (hb : b < 1)
    {u : ℝ} (hu : u ∈ Ioo a b) (h₀ : ratio k d u < ratio k d b)
    (h : Winner d a b k t x) : u ≤ t := by
  by_contra! htu
  have h1 := h.first b ⟨(hu.1.trans hu.2).le,le_rfl⟩
  exact not_lt_of_ge (le_min (h₀.le.trans h1) h₀.le)
    (ratio_no_valley (p := k) ⟨hk.1,hk.2.trans hd.2⟩ hd (ha.trans_le h.pivot.1) htu hu.2 hb)

theorem balanced_exists (hd : d ∈ OpenUnit) : ∃ p c E, Balanced d p c E := by
  obtain ⟨ε,he,scale⟩ := positive_scale hd
  obtain ⟨u,hu,hu1⟩ := exists_between (max_lt (show (3:ℝ)/4 < 1 by norm_num)
    (show 1-ε < 1 by linarith only [he]))
  have hu0 := (max_lt_iff.mp hu).1
  have huε := (max_lt_iff.mp hu).2
  obtain ⟨b,hub,hb⟩ := exists_between hu1
  have hu' : u ∈ OpenUnit := ⟨by linarith only [hu0],hu1⟩
  obtain ⟨k,hk,hkb⟩ := early_fraction hd hu' ⟨hu'.1.trans hub,hb⟩ hub
  obtain ⟨a,ha,hak⟩ := small_site hk.1 he
  have hau : a < u := by linarith only [ha.2,hu0]
  have hp (p : ℝ) (hp : p ∈ Icc k d) : p ∈ OpenUnit :=
    ⟨hk.1.trans_le hp.1,hp.2.trans_lt hd.2⟩
  have inside {p t x : ℝ} (hp' : p ∈ Icc k d) (h : Winner d a b p t x) :
      a < x ∧ x < u ∧ 0 < gap d p (ratio p d t) x := by
    have ht : t ∈ OpenUnit := ⟨ha.1.trans_le h.pivot.1,h.pivot.2.trans_lt hb⟩
    have hc := ratio_range hd hp'.2 ht
    have hlow : ε ≤ gap d p (ratio p d t) x := by
      refine scale p ⟨(hp p hp').1.le,hp'.2⟩ _ (Ioo_subset_Icc_self hc) x ?_ h.second
      intro y hy
      have hy' : y ∈ Icc a b := ⟨ha.2.le.trans hy.1,hy.2.trans (hu0.trans hub).le⟩
      exact (gap_nonneg (hp p hp').2
        ⟨ha.1.trans_le hy'.1,hy'.2.trans_lt hb⟩).mpr (h.first y hy')
    have hupper := gap_small (hp p hp') hd hc.2.le h.peak
    have hx := hlow.trans hupper
    have hx1 := Real.rpow_le_one h.peak.1 h.peak.2 (hp p hp').1.le
    refine ⟨?_,by linarith only [hx,hx1,huε],he.trans_le hlow⟩
    by_contra! hxa
    have hca := Real.rpow_le_rpow h.peak.1 hxa (hp p hp').1.le
    have hck := Real.rpow_le_rpow_of_exponent_ge ha.1 (hau.trans hu1).le hp'.1
    linarith only [hx,hca,hck,hak,h.peak.1]
  have h0 : ∀ t x, Winner d a b k t x → x ≤ t := by
    intro t x h
    have hx := (inside ⟨le_rfl,hk.2.le⟩ h).2.1
    exact hx.le.trans (pivot_right hd hk ha.1 hb ⟨hau,hub⟩ hkb h)
  have h1 : ∀ t x, Winner d a b d t x → t ≤ x := by
    intro t x h
    rw [pivot_left hd ha.1 hb h]
    exact (inside ⟨hk.2.le,le_rfl⟩ h).1.le
  obtain ⟨p,hp',t,l,r,hl,hr,hlt,htr⟩ :=
    on_both_sides hd hk ha.1 (hau.trans hub).le hb h0 h1
  have il := inside hp' hl
  have ir := inside hp' hr
  have ht : t ∈ Ioo a b := ⟨il.1.trans_le hlt,htr.trans_lt (ir.2.1.trans hub)⟩
  have hp0 := hp p hp'
  have hpd : p < d := by
    refine lt_of_le_of_ne hp'.2 ?_
    rintro rfl
    exact ht.1.ne' (pivot_left hd ha.1 hb hl)
  let c := ratio p d t
  have hc : c ∈ OpenUnit := ratio_range hd hp'.2 ⟨ha.1.trans ht.1,ht.2.trans hb⟩
  have hz : gap d p c t = 0 := by
    rw [gap_eq hp0.2 ⟨ha.1.trans ht.1,ht.2.trans hb⟩]
    simp [c]
  let E := gap d p c l / 2
  have hE : 2*E = gap d p c l := by unfold E; ring
  refine ⟨p,c,E,⟨hp0.1,hpd⟩,hc,half_pos il.2.2,?_,?_⟩
  · intro y hy
    rw [hE]
    exact ⟨extend_pivot hd hp0 ha.1 hb ht hl.first y hy,hl.second y hy⟩
  · have hl' : l < t := lt_of_le_of_ne hlt fun heq =>
      (show 0 < gap d p c l from il.2.2).ne (by rw [heq,hz])
    have hr' : t < r := lt_of_le_of_ne htr fun heq =>
      (show 0 < gap d p c r from ir.2.2).ne (by rw [← heq,hz])
    exact ⟨l,t,r,ha.1.trans il.1,hl',hr',ir.2.1.trans hu1,hE.symm,hz,
      (le_antisymm (hl.second r hr.peak) (hr.second l hl.peak)).trans hE.symm⟩

end PulseThermal.Timing
