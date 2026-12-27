import PulseThermal.TimingRange

/-! Independent bounded errors in the early reading (u) and terminal reading
(v), normalized by the separately known steady resistance. Both errors are
translated to the two moments, without changing their magnitudes. -/
noncomputable section
open Set
namespace PulseThermal.Robust

def attainable (d q u v : ℝ) : Set ℝ :=
  {B | ∃ f : ℝ → ℝ → ℝ, ∀ μ : Law, μ.Physical → ∀ m n : ℝ,
    |m - μ.mean| ≤ v → |n - μ.moment q| ≤ u → |μ.peak d - f m n| ≤ B}

def risk (d q u v : ℝ) := sInf (attainable d q u v)

variable {d p q c E u v B k x y w : ℝ}

theorem available (hd : d ∈ OpenUnit) (q u v : ℝ) : (attainable d q u v).Nonempty := by
  refine ⟨1,fun _ _ => 0,?_⟩
  intro μ _ m n _ _
  have hl : μ.avg (fun _ => d) ≤ μ.peak d := by
    apply μ.avg_mono
    intro x hx
    simpa only [kernel_one] using (kernel_anti hd).antitoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2
  have hu : μ.peak d ≤ μ.avg (fun _ => 1) := by
    apply μ.avg_mono
    intro x hx
    simpa only [kernel_zero hd.1] using (kernel_anti hd).antitoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1
  rw [Law.avg_const] at hl hu
  rw [sub_zero,abs_of_pos (hd.1.trans_le hl)]
  exact hu

theorem affine_safe (hd : d ∈ OpenUnit) (h : Timing.Balanced d p c E)
    (μ : Law) {m n : ℝ} (hm : |m - μ.mean| ≤ v) (hn : |n - μ.moment p| ≤ u) :
    |μ.peak d - Timing.rule d c E m n| ≤ E + c*u + (d-1+c)*v := by
  have he := Timing.balanced_uniform h μ
  have hc := (Timing.coefficient_sign hd h).le
  have hb := h.coeff.1.le
  unfold Timing.rule at he ⊢
  rcases abs_le.mp hm with ⟨hm1,hm2⟩
  rcases abs_le.mp hn with ⟨hn1,hn2⟩
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hm2 hc,
      mul_le_mul_of_nonneg_left hn1 hb]
  · linarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_left hm1 hc,
      mul_le_mul_of_nonneg_left hn2 hb]

theorem affine_upper (hd : d ∈ OpenUnit) (h : Timing.Balanced d p c E) (u v : ℝ) :
    E + c*u + (d-1+c)*v ∈ attainable d p u v :=
  ⟨Timing.rule d c E,fun μ _ _ _ hm hn => affine_safe hd h μ hm hn⟩

theorem compact_pass (hd : d ∈ OpenUnit) (hq : q ∈ OpenUnit) {f : ℝ → ℝ → ℝ}
    (hB : ∀ μ : Law, μ.Physical → ∀ m n : ℝ, |m-μ.mean| ≤ v →
      |n-μ.moment q| ≤ u → |μ.peak d - f m n| ≤ B)
    {μ : Law} (hf : Feasible q μ.mean (μ.moment q))
    {m n : ℝ} (hm : |m-μ.mean| ≤ v) (hn : |n-μ.moment q| ≤ u) :
    |μ.peak d - f m n| ≤ B := by
  by_contra! h
  obtain ⟨η,hη,hηf,hv⟩ := physical_approx hq hf μ ⟨rfl,rfl⟩
    (continuous_kernel hd.1) (sub_pos.mpr h)
  have he := hB η hη m n (by rw [hηf.1]; exact hm) (by rw [hηf.2]; exact hn)
  change |η.peak d - μ.peak d| < _ at hv
  rw [abs_sub_comm] at hv
  linarith only [he,hv,abs_sub_le (μ.peak d) (η.peak d) (f m n)]

/-- x is the signed difference of the early moments. -/
def Trial (d q v k x : ℝ) : Prop :=
  ∃ μ ν : Law, Feasible q μ.mean (μ.moment q) ∧ Feasible q ν.mean (ν.moment q) ∧
    |μ.mean-ν.mean| ≤ 2*v ∧ μ.moment q - ν.moment q = x ∧ 2*k ≤ μ.peak d - ν.peak d

theorem Trial.lower (hd : d ∈ OpenUnit) (hq : q ∈ OpenUnit)
    (h : Trial d q v k x) (hx : |x| ≤ 2*u) : k ≤ risk d q u v := by
  obtain ⟨μ,ν,hμ,hν,hm,hn,hk⟩ := h
  rw [← hn] at hx
  apply le_csInf (available hd q u v)
  rintro B ⟨f,hB⟩
  have mid {a b z : ℝ} (hz : |a-b| ≤ 2*z) :
      |(a+b)/2-a| ≤ z ∧ |(a+b)/2-b| ≤ z := by
    rcases abs_le.mp hz with ⟨h1,h2⟩
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1,h2]
  have ha := compact_pass hd hq hB hμ (mid hm).1 (mid hx).1
  have hb := compact_pass hd hq hB hν (mid hm).2 (mid hx).2
  linarith only [hk,(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem blend_order (hw : w ∈ UnitSeg) {l r a b : ℝ} (ha : l ≤ a) (hb : r ≤ b) :
    blend w l r ≤ blend w a b :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left hb hw.1)

theorem blend_strict (hw : w ∈ UnitSeg) {l r a b : ℝ} (ha : l < a) (hb : r < b) :
    blend w l r < blend w a b := by
  rcases hw.1.eq_or_lt with h|h
  · rw [← h]
    simpa [blend] using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hw.2))
    (mul_lt_mul_of_pos_left hb h)

theorem mix_feasible (hq : q ∈ OpenUnit) (hw : w ∈ UnitSeg)
    {μ ν : Law} (hμ : Feasible q μ.mean (μ.moment q)) (hν : Feasible q ν.mean (ν.moment q)) :
    Feasible q (μ.mix ν hw).mean ((μ.mix ν hw).moment q) := by
  rw [Law.mean,Law.moment,Law.mix_avg,Law.mix_avg]
  change Feasible q (blend w μ.mean ν.mean) (blend w (μ.moment q) (ν.moment q))
  refine ⟨⟨(blend_self w 0).symm.trans_lt (blend_strict hw hμ.hm.1 hν.hm.1),
    (blend_strict hw hμ.hm.2 hν.hm.2).trans_eq (blend_self w 1)⟩,
    blend_strict hw hμ.lower hν.lower,(blend_order hw hμ.upper hν.upper).trans ?_⟩
  exact (power_concave hq).2 (Ioo_subset_Icc_self hμ.hm) (Ioo_subset_Icc_self hν.hm)
    (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel 1 w)

theorem Trial.mix (hq : q ∈ OpenUnit) (hw : w ∈ UnitSeg)
    (ha : Trial d q v k x) (hb : Trial d q v k y) : Trial d q v k (blend w x y) := by
  obtain ⟨μ,ν,hμ,hν,hm,hn,hk⟩ := ha
  obtain ⟨η,ρ,hη,hρ,hm',hn',hk'⟩ := hb
  refine ⟨μ.mix η hw,ν.mix ρ hw,mix_feasible hq hw hμ hη,mix_feasible hq hw hν hρ,?_⟩
  have eq (f : ℝ → ℝ) :
      (μ.mix η hw).avg f - (ν.mix ρ hw).avg f = blend w (μ.avg f-ν.avg f) (η.avg f-ρ.avg f) := by
    rw [Law.mix_avg,Law.mix_avg]
    unfold blend
    ring
  refine ⟨?_,?_,?_⟩
  · rw [Law.mean,Law.mean,eq,abs_le]
    exact ⟨(blend_self w _).symm.trans_le (blend_order hw (abs_le.mp hm).1 (abs_le.mp hm').1),
      (blend_order hw (abs_le.mp hm).2 (abs_le.mp hm').2).trans_eq (blend_self w _)⟩
  · rw [Law.moment,Law.moment,eq,← hn,← hn']
    rfl
  · rw [Law.peak,Law.peak,eq]
    exact (blend_self w _).symm.trans_le (blend_order hw hk hk')

theorem sandwich (hd : d ∈ OpenUnit) (hq : q ∈ OpenUnit) (hu : 0 ≤ u)
    (ha : Trial d q v k x) (hb : Trial d q v k y) (hx : -2*u ≤ x) (hy : y ≤ 2*u) :
    k ≤ risk d q u v := by
  by_cases h : x ≤ 2*u
  · exact ha.lower hd hq (abs_le.mpr ⟨by linarith only [hx],h⟩)
  by_cases h' : -(2*u) ≤ y
  · exact hb.lower hd hq (abs_le.mpr ⟨h',hy⟩)
  have hm : Continuous (fun w : ℝ => blend w x y) := by unfold blend; fun_prop
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' zero_le_one hm.continuousOn
    (show (0:ℝ) ∈ Icc (blend 1 x y) (blend 0 x y) by
      simp only [blend,sub_self,zero_mul,one_mul,zero_add,sub_zero,add_zero]
      constructor <;> linarith only [h,h',hu])
  change blend w x y = 0 at he
  exact (ha.mix hq hw hb).lower hd hq (by rw [he,abs_zero]; linarith only [hu])

end PulseThermal.Robust
