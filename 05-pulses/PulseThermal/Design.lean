import PulseThermal.Sampling

/-! Five alternating test values give an information lower bound against
every choice of the first sampling fraction and every estimator. -/

noncomputable section
open Set
namespace PulseThermal.Sampling

/-- Interpolating a power in the calibration coordinates. At one or both
outer sites the interpolant must lie below the power. -/
theorem power_interpolation_strict {p q a b c d e : ℝ} (hp : p ∈ OpenUnit) (hq : q ∈ OpenUnit)
    (h : p ≠ q)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e ≤ 1) :
    ∃ A B C, plane q A B C b = b^p ∧ plane q A B C c = c^p ∧ plane q A B C d = d^p ∧
      (plane q A B C a < a^p ∨ plane q A B C e < e^p) := by
  obtain ⟨A,B,C,hb,hc,hd⟩ := three_plane hq (fun x => x^p) (ha.trans hab.le)
    hbc hcd (hde.le.trans he)
  refine ⟨A,B,C,hb,hc,hd,?_⟩
  let f (x : ℝ) := plane q A B C x - x^p
  let g (x : ℝ) := B + C*slopeP q x - slopeP p x
  let V (x : ℝ) := C*(q*(q-1)) + p*(1-p)*x^(p-q)
  let k (x : ℝ) := x^(q-2)*V x
  have j : Jet f g k := by
    constructor
    · exact (((continuous_const.add (continuous_const.mul continuous_id')).add
        (continuous_const.mul (Real.continuous_rpow_const hq.1.le))).sub
        (Real.continuous_rpow_const hp.1.le)).continuousOn
    · intro x hx
      convert ((((hasDerivAt_id' x).const_mul B).const_add A).add
        ((power_deriv q hx).const_mul C) |>.sub (power_deriv p hx)) using 1
      unfold g
      ring
    · intro x hx
      convert ((((slopeP_deriv q hx).const_mul C).const_add B).sub (slopeP_deriv p hx)) using 1
      have ht : x^(p-2) = x^(q-2)*x^(p-q) := by
        rw [← Real.rpow_add hx.1]
        congr 1
        ring
      unfold k V
      rw [ht]
      ring
  have ht : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hh : ∀ ⦃x y z⦄, 0 < x → x < y → y < z → z < 1 → 0 ≤ k x → k y ≤ 0 → 0 ≤ k z → False := by
    intro x y z hx hxy hyz _ hx0 hy0 hz0
    have hy := hx.trans hxy
    have h1 : 0 ≤ V x := nonneg_of_mul_nonneg_right hx0 (Real.rpow_pos_of_pos hx _)
    have h2 : V y ≤ 0 := nonpos_of_mul_nonpos_right hy0 (Real.rpow_pos_of_pos hy _)
    have h3 : 0 ≤ V z := nonneg_of_mul_nonneg_right hz0 (Real.rpow_pos_of_pos (hy.trans hyz) _)
    rcases lt_or_gt_of_ne h with hne | hne
    · exact not_lt_of_ge (h2.trans h3) (add_lt_add_left
        (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hy hyz (sub_neg.mpr hne)) ht) _)
    · exact not_lt_of_ge (h2.trans h1) (add_lt_add_left
        (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hne)) ht) _)
  by_contra! h0
  refine j.no_alternation hh ha hab hbc hcd hde he ?_ ?_ ?_ ?_
  all_goals unfold f; simp only [hb,hc,hd]; linarith only [h0.1,h0.2]

theorem power_interpolation {p q a b c d e : ℝ} (hp : p ∈ OpenUnit) (hq : q ∈ OpenUnit)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e ≤ 1) :
    ∃ A B C, plane q A B C b = b^p ∧ plane q A B C c = c^p ∧ plane q A B C d = d^p ∧
      (plane q A B C a ≤ a^p ∨ plane q A B C e ≤ e^p) := by
  by_cases h : p = q
  · subst q
    exact ⟨0,0,1,by simp [plane]⟩
  obtain ⟨A,B,C,x,y,z,hs⟩ := power_interpolation_strict hp hq h ha hab hbc hcd hde he
  exact ⟨A,B,C,x,y,z,hs.imp le_of_lt le_of_lt⟩

def height (q a b x : ℝ) := blend ((x-a)/(b-a)) (a^q) (b^q)

theorem height_inside {q a x b : ℝ} (hq : q ∈ OpenUnit) (ha : 0 ≤ a)
    (hax : a < x) (hxb : x < b) (hb : b ≤ 1) : height q a b x < x^q := by
  have h := sec_power hq ha hax hxb hb
  unfold sec at h
  rw [div_lt_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at h
  have hd := sub_pos.mpr (hax.trans hxb)
  have hid : (b-a)*(x^q-height q a b x) = (x^q-a^q)*(b-x) - (b^q-x^q)*(x-a) := by
    unfold height blend
    field_simp
    ring
  apply sub_pos.mp
  exact pos_of_mul_pos_right (hid.symm ▸ (sub_pos.mpr h)) hd.le

theorem intersect {q a b c d : ℝ} (hq : q ∈ OpenUnit) (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 1) :
    ∃ r ∈ OpenUnit, ∃ s ∈ OpenUnit,
      blend r a c = blend s b d ∧ blend r (a^q) (c^q) = blend s (b^q) (d^q) := by
  let f (x : ℝ) := height q a c x - height q b d x
  have h : Continuous f := by unfold f height blend; fun_prop
  have l : f b < 0 := by
    have he : height q b d b = b^q := by simp [height, blend]
    unfold f
    rw [he]
    exact sub_neg.mpr (height_inside hq ha hab hbc (hcd.le.trans hd))
  have u : 0 < f c := by
    have he : height q a c c = c^q := by
      simp [height,blend,div_self (sub_pos.mpr (hab.trans hbc)).ne']
    unfold f
    rw [he]
    exact sub_pos.mpr (height_inside hq (ha.trans hab.le) hbc hcd hd)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Ioo hbc.le h.continuousOn
    (show (0:ℝ) ∈ Ioo (f b) (f c) from ⟨l,u⟩)
  have hc := sub_pos.mpr (hab.trans hbc)
  have he := sub_pos.mpr (hbc.trans hcd)
  refine ⟨(x-a)/(c-a), ⟨div_pos (sub_pos.mpr (hab.trans hx.1)) hc,
    (div_lt_one hc).mpr (sub_lt_sub_right hx.2 a)⟩,
    (x-b)/(d-b), ⟨div_pos (sub_pos.mpr hx.1) he,
    (div_lt_one he).mpr (sub_lt_sub_right (hx.2.trans hcd) b)⟩, ?_, sub_eq_zero.mp eq⟩
  have heq (l r : ℝ) (hl : 0 < r-l) : blend ((x-l)/(r-l)) l r = x := by
    unfold blend
    field_simp
    ring
  rw [heq _ _ hc,heq _ _ he]

def LowerRisk (q d E : ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, ∃ μ : Law, μ.Physical ∧ μ.n = 2 ∧
    E ≤ |μ.peak d - f μ.mean (μ.moment q)|

theorem inside_pair {x y w : ℝ} (hx : x ∈ OpenUnit) (hy : y ∈ OpenUnit)
    (hw : w ∈ OpenUnit) :
    (Law.pair (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hw)).Physical := by
  change ∀ i : Fin 2, (if i = 0 then x else y) ∈ OpenUnit
  intro i
  split <;> assumption

theorem four_sites {q d E a b c e σ A B C : ℝ} (hq : q ∈ OpenUnit)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hce : c < e) (he : e < 1)
    (hs : σ = 1 ∨ σ = -1)
    (ha' : σ * residual q d 1 A B C a ≤ -E) (hb' : E ≤ σ * residual q d 1 A B C b)
    (hc' : σ * residual q d 1 A B C c ≤ -E) (he' : E ≤ σ * residual q d 1 A B C e) :
    LowerRisk q d E := by
  obtain ⟨r,hr,s,ht,h1,h2⟩ := intersect hq ha.le hab hbc hce he.le
  have ha0 : a ∈ OpenUnit := ⟨ha, hab.trans (hbc.trans (hce.trans he))⟩
  have hb0 : b ∈ OpenUnit := ⟨ha.trans hab, hbc.trans (hce.trans he)⟩
  have hc0 : c ∈ OpenUnit := ⟨hb0.1.trans hbc, hce.trans he⟩
  have he0 : e ∈ OpenUnit := ⟨hc0.1.trans hce, he⟩
  let μ := Law.pair (Ioo_subset_Icc_self ha0) (Ioo_subset_Icc_self hc0) (Ioo_subset_Icc_self hr)
  let ν := Law.pair (Ioo_subset_Icc_self hb0) (Ioo_subset_Icc_self he0) (Ioo_subset_Icc_self ht)
  have hm : μ.mean = ν.mean := by
    rw [Law.mean,Law.mean,Law.pair_avg,Law.pair_avg]
    exact h1
  have hn : μ.moment q = ν.moment q := by
    rw [Law.moment,Law.moment,Law.pair_avg,Law.pair_avg]
    exact h2
  let g := fun x => σ * residual q d 1 A B C x
  have hi : μ.avg g ≤ -E := by
    rw [Law.pair_avg]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hr.2.le))
      (mul_le_mul_of_nonneg_left hc' hr.1.le)) (blend_self r (-E)).le
  have lo : E ≤ ν.avg g := by
    rw [Law.pair_avg]
    exact (blend_self s E).ge.trans (add_le_add (mul_le_mul_of_nonneg_left hb'
      (sub_nonneg.mpr ht.2.le)) (mul_le_mul_of_nonneg_left he' ht.1.le))
  have eq (ρ : Law) : ρ.avg g = σ * (ρ.peak d - (A + B*ρ.mean + C*ρ.moment q)) := by
    unfold g residual
    rw [Law.avg_scale, Law.avg_sub, Law.avg_scale, one_mul, Law.avg_plane, Law.peak]
  rw [eq,hm,hn] at hi
  rw [eq] at lo
  intro f
  by_cases hμ : E ≤ |μ.peak d - f μ.mean (μ.moment q)|
  · exact ⟨μ,inside_pair ha0 hc0 hr,rfl,hμ⟩
  refine ⟨ν,inside_pair hb0 he0 ht,rfl,le_of_not_gt fun hν => ?_⟩
  rw [hm, hn, not_le, abs_lt] at hμ
  have hν' := abs_lt.mp hν
  rcases hs with rfl | rfl <;> linarith only [hi,lo,hμ.1,hμ.2,hν'.1,hν'.2]

/-- This lower bound applies to arbitrary estimators, even if the two
moments are combined nonlinearly. Both competing laws have just two modes. -/
theorem five_sites {p d E a b c e u A B C : ℝ} (hp : p ∈ OpenUnit)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hce : c < e) (heu : e < u)
    (hu : u < 1) (hC : C ≤ 0)
    (ha' : residual p d 1 A B C a ≤ -E) (hb' : E ≤ residual p d 1 A B C b)
    (hc' : residual p d 1 A B C c ≤ -E) (he' : E ≤ residual p d 1 A B C e)
    (hu' : residual p d 1 A B C u ≤ -E) :
    ∀ q ∈ OpenUnit, LowerRisk q d E := by
  intro q hq
  obtain ⟨D,F,G,eb,ec,ee,ep⟩ := power_interpolation hp hq ha.le hab hbc hce heu hu.le
  let r := residual q d 1 (A+C*D) (B+C*F) (C*G)
  have heq (x : ℝ) : r x = residual p d 1 A B C x + C * (x^p-plane q D F G x) := by
    unfold r residual plane
    ring
  have hb0 : E ≤ r b := by rw [heq, eb, sub_self, mul_zero, add_zero]; exact hb'
  have hc0 : r c ≤ -E := by rw [heq, ec, sub_self, mul_zero, add_zero]; exact hc'
  have he0 : E ≤ r e := by rw [heq, ee, sub_self, mul_zero, add_zero]; exact he'
  rcases ep with h | h
  · have hl : r a ≤ -E := by
      rw [heq]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hC (sub_nonneg.mpr h))).trans ha'
    exact four_sites hq ha hab hbc hce (heu.trans hu) (Or.inl rfl)
      (by rw [one_mul]; exact hl) (by rw [one_mul]; exact hb0)
      (by rw [one_mul]; exact hc0) (by rw [one_mul]; exact he0)
      (A := A+C*D) (B := B+C*F) (C := C*G)
  · have hr : r u ≤ -E := by
      rw [heq]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hC (sub_nonneg.mpr h))).trans hu'
    refine four_sites (σ := -1) (A := A+C*D) (B := B+C*F) (C := C*G)
      hq (ha.trans hab) hbc hce heu hu (Or.inr rfl) ?_ ?_ ?_ ?_
    · rw [neg_one_mul]; exact neg_le_neg hb0
    · rw [neg_one_mul]; exact le_neg.mpr hc0
    · rw [neg_one_mul]; exact neg_le_neg he0
    · rw [neg_one_mul]; exact le_neg.mpr hr

def lowerE : ℝ := 0.002713419

set_option maxHeartbeats 1500000 in
theorem unavoidable : ∀ q ∈ OpenUnit, LowerRisk q (1/2) lowerE := by
  let a : ℝ := 0.01
  let b : ℝ := 0.63922
  let c : ℝ := 0.84225
  let e : ℝ := 0.95988
  let u : ℝ := 0.9999999999
  refine five_sites (a := a^14) (b := b^14) (c := c^14) (e := e^14) (u := u^14)
    (A := 1.0027151726) (B := 0.1975930378) (C := -0.6975947905)
    in_unit (by norm_num [a]) (by norm_num [a,b]) (by norm_num [b,c])
    (by norm_num [c,e]) (by norm_num [e,u]) (by norm_num [u]) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · rw [eval (z := a) (by constructor <;> norm_num [a])]
    norm_num [lowerE,a]
  · rw [eval (z := b) (by constructor <;> norm_num [b])]
    norm_num [lowerE,b]
  · rw [eval (z := c) (by constructor <;> norm_num [c])]
    norm_num [lowerE,c]
  · rw [eval (z := e) (by constructor <;> norm_num [e])]
    norm_num [lowerE,e]
  · rw [eval (z := u) (by constructor <;> norm_num [u])]
    norm_num [lowerE,u]

/-- Ratio relative to any uniform risk bound for the competing design. -/
theorem near_optimal {q R : ℝ} (hq : q ∈ OpenUnit) (f : ℝ → ℝ → ℝ)
    (hr : ∀ μ : Law, μ.Physical → |μ.peak (1/2) - f μ.mean (μ.moment q)| ≤ R) :
    ∀ μ : Law, |μ.peak (1/2) - (A + B*μ.mean + C*μ.moment p)| ≤ 1.00024*R := by
  obtain ⟨ν,hν,_,he⟩ := unavoidable q hq f
  have h := he.trans (hr ν hν)
  intro μ
  refine (uniform μ).trans ?_
  unfold lowerE at h
  unfold E
  linarith only [h]

end PulseThermal.Sampling
