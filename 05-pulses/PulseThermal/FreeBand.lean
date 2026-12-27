import PulseThermal.FreeShape

/-! Five contacts and four distinct stationary points determine the entire
uniform error, including the unbounded end of the logarithmic coordinate. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Free

variable {f g : ℝ → ℝ} {A B C p E l t r s a b x : ℝ}

theorem segment_upper (hf : Continuous f)
    (h : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y < z → f y = f z → False)
    (ha : f a ≤ E) (hb : f b ≤ E) (hx : x ∈ Icc a b) : f x ≤ E := by
  by_contra! hn
  have hab := hx.1.trans hx.2
  have hxa : a < x := lt_of_le_of_ne hx.1 (by intro he; subst x; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (by intro he; subst x; linarith)
  rcases le_total (f a) (f b) with h1|h1
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1 hf.continuousOn ⟨h1,hb.trans hn.le⟩
    exact h _ ⟨hy.1,hy.2.trans hx.2⟩ _ ⟨hab,le_rfl⟩ (hy.2.trans_lt hxb) he
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.2 hf.continuousOn ⟨h1,ha.trans hn.le⟩
    exact h _ ⟨le_rfl,hab⟩ _ ⟨hx.1.trans hy.1,hy.2⟩ (hxa.trans_le hy.1) he.symm

theorem segment (d : slopeStep f g p) (h : ∀ y ∈ Ioo a b, g y ≠ 0)
    (ha : |f a| ≤ E) (hb : |f b| ≤ E) (hx : x ∈ Icc a b) : |f x| ≤ E := by
  have he : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y < z → f y = f z → False := by
    intro y hy z hz hyz hval
    obtain ⟨u,hu,hu0⟩ := d.flat hyz hval
    exact h u ⟨hy.1.trans_lt hu.1,hu.2.trans_le hz.2⟩ hu0
  rw [abs_le]
  constructor
  · have hh : -f x ≤ E := segment_upper (f := fun t => -f t) d.cont.neg
      (fun y hy z hz hyz hv => he y hy z hz hyz (neg_injective hv))
      (neg_le.mp (abs_le.mp ha).1) (neg_le.mp (abs_le.mp hb).1) hx
    linarith
  · exact segment_upper d.cont he (abs_le.mp ha).2 (abs_le.mp hb).2 hx

theorem band (d : slopeStep f g p) (h : noFive g)
    (_hl : 0 < l) (hlt : l < t) (htr : t < r) (hrs : r < s)
    (dl : g l = 0) (dt : g t = 0) (dr : g r = 0) (ds : g s = 0)
    (h0 : |f 0| ≤ E) (h1 : |f l| ≤ E) (h2 : |f t| ≤ E)
    (h3 : |f r| ≤ E) (h4 : |f s| ≤ E) (tail : ∀ᶠ y in atTop, |f y| ≤ E)
    (hx : 0 ≤ x) : |f x| ≤ E := by
  rcases le_total x l with hxl | hlx
  · exact segment d (fun _ hy hy0 => h hy.2 hlt htr hrs hy0 dl dt dr ds) h0 h1 ⟨hx,hxl⟩
  rcases le_total x t with hxt | htx
  · exact segment d (fun _ hy hy0 => h hy.1 hy.2 htr hrs dl hy0 dt dr ds) h1 h2 ⟨hlx,hxt⟩
  rcases le_total x r with hxr | hrx
  · exact segment d (fun _ hy hy0 => h hlt hy.1 hy.2 hrs dl dt hy0 dr ds) h2 h3 ⟨htx,hxr⟩
  rcases le_total x s with hxs | hsx
  · exact segment d (fun _ hy hy0 => h hlt htr hy.1 hy.2 dl dt dr hy0 ds) h3 h4 ⟨hrx,hxs⟩
  obtain ⟨y,hy,hxy⟩ := (tail.and (eventually_ge_atTop x)).exists
  exact segment d (fun _ hz hz0 => h hlt htr hrs hz.1 dl dt dr ds hz0) h4 hy ⟨hsx,hxy⟩

theorem exp_tail (hp : 0 < p) :
    Tendsto (fun x => Real.exp (-p*x)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp))

theorem data_tail : Tendsto dataKernel atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x/2)) atTop (𝓝 0) := by
    convert exp_tail (show (0:ℝ) < 1/2 by norm_num) using 1
    ext x
    congr 1
    ring
  simpa only [dataKernel,add_zero,div_one] using
    ((tendsto_const_nhds (x := (1:ℝ))).div (he.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0))

theorem limiting_tail (hp : 0 < p) :
    Tendsto (residual A B C p) atTop (𝓝 (1-A)) := by
  have hh : Tendsto (fun x => x*Real.exp (-p*x)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hp)
    convert h.div_const p using 1
    · ext x
      simp only [Function.comp_apply,id_eq,pow_one,neg_mul]
      field_simp
      ring
    · simp
  have hd := data_tail.sub ((tendsto_const_nhds (x := A)).sub
      (((exp_tail hp).const_mul B).add (hh.const_mul C)))
  simp only [mul_zero,add_zero,sub_zero] at hd
  refine hd.congr (fun x => ?_)
  unfold residual limitPlane
  ring

/-- Exact alternation in the limit when both time instants approach p. -/
structure Ripple (A B C p E l t r s : ℝ) : Prop where
  hp : 0 < p
  hC : 0 < C
  hE : E ≤ 0.0013
  hl : 0 < l
  lt : l < t
  tr : t < r
  rs : r < s
  tail : |1-A| < E
  at0 : residual A B C p 0 = -E
  at1 : residual A B C p l = E
  at2 : residual A B C p t = -E
  at3 : residual A B C p r = E
  at4 : residual A B C p s = -E
  sl : scaled B C p l = 0
  st : scaled B C p t = 0
  sr : scaled B C p r = 0
  ss : scaled B C p s = 0

theorem Ripple.contacts (h : Ripple A B C p E l t r s) : Contacts A B C p E l t r s :=
  ⟨h.hp,h.hC,h.hE,h.hl,h.lt,h.tr,h.rs,h.at0.le,h.at1.ge,h.at2.le,h.at3.ge,h.at4.le⟩

theorem Ripple.uniform (h : Ripple A B C p E l t r s) (hx : 0 ≤ x) :
    |residual A B C p x| ≤ E := by
  have pos := (abs_nonneg _).trans h.tail.le
  apply band (scaled_step A B C p) (scaled_four B C p) h.hl h.lt h.tr h.rs h.sl h.st h.sr h.ss
      _ _ _ _ _ _ hx
  · rw [h.at0,abs_neg,abs_of_nonneg pos]
  · rw [h.at1,abs_of_nonneg pos]
  · rw [h.at2,abs_neg,abs_of_nonneg pos]
  · rw [h.at3,abs_of_nonneg pos]
  · rw [h.at4,abs_neg,abs_of_nonneg pos]
  · exact ((limiting_tail h.hp).abs.eventually_lt_const h.tail).mono (fun _ hh => hh.le)

end PulseThermal.Free
