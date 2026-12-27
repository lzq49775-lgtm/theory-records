import AMTDBridge
import SharpPrices

/-!
Finite hardware realization at w = v = 1. The same hardware remains fixed
on a neighborhood. Good records the positive driving gap and cold-end
inequality. Physical also records a positive hot-end approach.
-/
noncomputable section
namespace AMTD
open HeatSplit Set Filter
open scoped Topology

def Physical (l : List Stage) (D : Set ℝ) : Prop :=
  (∀ w ∈ D, Good l w) ∧ ∀ s ∈ l, ∃ v k : ℝ,
    0 < v ∧ 0 < k ∧ s.d = 2/k + 1/v ∧ ∀ w ∈ D, w * frac s w < v

def UnitHot (l : List Stage) (w : ℝ) : Prop :=
  Good l w ∧ ∀ s ∈ l, w * frac s w < 1

def FiniteUnit (l : List Stage) : Prop :=
  ∀ s ∈ l, ∃ k : ℝ, 0 < k ∧ s.d = 2/k + 1/1

variable {l : List Stage} {w : ℝ} {D : Set ℝ}

theorem unit_physical (hk : FiniteUnit l) (hg : ∀ w ∈ D, UnitHot l w) :
    Physical l D := by
  refine ⟨fun w hw => (hg w hw).1,?_⟩
  intro s hs
  obtain ⟨k,hk',he⟩ := hk s hs
  exact ⟨1,k,zero_lt_one,hk',he,fun w hw => (hg w hw).2 s hs⟩

/-- Recover the original HeatSplit.approaches predicate with v = 1. -/
theorem unit_approaches (hg : UnitHot l w) : approaches l w := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    obtain ⟨⟨hl,_,hH,hb⟩,hd⟩ := hg
    obtain ⟨hs,ht⟩ := List.forall_mem_cons.mp hd
    have he : T (s::l) w = T l w + frac s w * (s.H - T l w) := rfl
    rw [approaches]
    refine ⟨ih ⟨hl,ht⟩,hH,?_,?_⟩
    · change T (s::l) w < s.H
      rw [he]
      linarith only [mul_lt_mul_of_pos_right hb (sub_pos.mpr hH)]
    · change T l w < s.H - w*(T (s::l) w - T l w)
      rw [he]
      linarith only [mul_lt_mul_of_pos_right hs (sub_pos.mpr hH)]

/-- All finite, independently selectable (r,a) are realized. The chosen
conductance r/(1-r) and hot inlet shift a/eta(r) are fixed before taking
derivatives with respect to w. -/
theorem realize {t : List Input} (ht : ∀ i ∈ t, i.Valid) :
    ∃ l : List Stage, FiniteUnit l ∧ UnitHot l 1 ∧ inputs l 1 = t := by
  induction t with
  | nil => exact ⟨[],by simp [FiniteUnit],⟨zero_lt_one,by simp⟩,rfl⟩
  | cons i t ih =>
    obtain ⟨⟨hr,hb,ha⟩,ht'⟩ := List.forall_mem_cons.mp ht
    obtain ⟨l,hk,⟨hl,hc⟩,hi⟩ := ih ht'
    let k := i.r / (1-i.r)
    have hd := sub_pos.mpr hb
    have hk' : 0 < k := div_pos hr hd
    have he := eta_pos hr hb
    let s : Stage := ⟨T l 1 + i.a / eta i.r,2/k+1/1,i.p⟩
    have hf : frac s 1 = i.r := by
      have hz : 0 < 1 + (2/k + 1/1)*1 := by positivity
      apply (div_eq_iff hz.ne').mpr
      dsimp [k]
      field_simp
      ring
    refine ⟨s::l,?_,⟨?_,?_⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨⟨k,hk',rfl⟩,hk⟩
    · exact ⟨hl,show 0 < 2/k + 1/1 by positivity,
        lt_add_of_pos_right _ (div_pos ha he),hf.trans_lt hb⟩
    · exact List.forall_mem_cons.mpr ⟨by rw [one_mul,hf]; exact hb,hc⟩
    · rw [inputs,hf,hi]
      simp only [s,add_sub_cancel_left,mul_div_cancel₀ _ he.ne']

theorem frac_cont {s : Stage} (hw : 0 < w) (hd : 0 < s.d) :
    ContinuousAt (frac s) w :=
  (Curvature.amtd_curvature hd hw).1.1.self_of_nhds.continuousAt

theorem unit_near (hg : UnitHot l w) : ∀ᶠ x in 𝓝 w, UnitHot l x := by
  induction l with
  | nil =>
    filter_upwards [lt_mem_nhds (hw_hd hg.1).1] with x hx
    exact ⟨hx,by simp⟩
  | cons s l ih =>
    obtain ⟨⟨hl,hd,hH,hb⟩,hc⟩ := hg
    obtain ⟨hs,hc'⟩ := List.forall_mem_cons.mp hc
    have ht := (T_signs hl).1.1.self_of_nhds.continuousAt
    have hf := frac_cont (hw_hd hl).1 hd
    have hhot : ∀ᶠ x in 𝓝 w, x * frac s x < 1 :=
      (continuousAt_id.mul hf).eventually (gt_mem_nhds hs)
    filter_upwards [ih ⟨hl,hc'⟩,ht.eventually (gt_mem_nhds hH),
      hf.eventually (gt_mem_nhds hb),hhot] with x hx hy hz hu
    exact ⟨⟨hx.1,hd,hy,hz⟩,List.forall_mem_cons.mpr ⟨hu,hx.2⟩⟩

theorem jets_cont (hg : Good l w) :
    ContinuousAt (fun x => (jets (inputs l x)).X) w ∧
    ContinuousAt (fun x => (jets (inputs l x)).Y) w ∧
    ContinuousAt (fun x => (jets (inputs l x)).Z) w := by
  induction l with
  | nil => exact ⟨continuousAt_const,continuousAt_const,continuousAt_const⟩
  | cons s l ih =>
    obtain ⟨hl,hd,_⟩ := hg
    have ht := (T_signs hl).1.1.self_of_nhds.continuousAt
    have hf := frac_cont (hw_hd hl).1 hd
    obtain ⟨hx,hy,hz⟩ := ih hl
    simp only [inputs,jets,advance,eta]
    repeat' apply And.intro
    all_goals fun_prop

theorem positive_iff (hg : Good l w) :
    0 < deriv (deriv (V l)) w ↔ (jets (inputs l w)).Z < 0 := by
  rw [(jet_identity hg).2.2.2,neg_mul,neg_lt_zero]
  exact (mul_pos_iff_of_pos_left (hw_hd hg).1).symm

/-- A strictly convex feasible interval exists whenever the second derivative
is positive at the nominal point. -/
theorem convex_near (hu : UnitHot l 1) (hp : 0 < deriv (deriv (V l)) 1) :
    ∃ a b : ℝ, (1:ℝ) ∈ Ioo a b ∧
      (∀ w ∈ Ioo a b, UnitHot l w) ∧ StrictConvexOn ℝ (Ioo a b) (V l) := by
  have hn := (jets_cont hu.1).2.2.eventually (gt_mem_nhds ((positive_iff hu.1).mp hp))
  obtain ⟨a,b,h1,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((unit_near hu).and hn)
  have hg : ∀ x ∈ Ioo a b, UnitHot l x := fun _ hx => (hs hx).1
  refine ⟨a,b,h1,hg,strictConvexOn_of_deriv2_pos' (convex_Ioo a b) ?_ ?_⟩
  · exact fun x hx => (marginal (hg x hx).1).continuousAt.continuousWithinAt
  · exact fun x hx => (positive_iff (hg x hx).1).mpr (hs hx).2

theorem finite_violation {ps : List ℝ} (h : ¬ Allowed ps) :
    ∃ l : List Stage, l.map Stage.price = ps ∧ FiniteUnit l ∧ UnitHot l 1 ∧
      0 < deriv (deriv (V l)) 1 := by
  obtain ⟨t,hm,hv,hz⟩ := interior_bad h
  obtain ⟨l,hk,hg,he⟩ := realize hv
  refine ⟨l,?_,hk,hg,(positive_iff hg.1).mpr ?_⟩
  · rw [← input_prices l 1,he,hm]
  · rwa [he]

theorem convex_excludes_concave {f : ℝ → ℝ} {a b : ℝ}
    (h1 : (1:ℝ) ∈ Ioo a b) (hc : StrictConvexOn ℝ (Ioo a b) f) :
    ¬ ConcaveOn ℝ (Ioo a b) f := by
  intro hh
  obtain ⟨x,hx,hx'⟩ := exists_between h1.2
  have hx'' : x ∈ Ioo a b := ⟨h1.1.trans hx,hx'⟩
  have ht := hc.2 h1 hx'' hx.ne (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  exact (not_le.mpr ht) (hh.2 h1 hx'' (by norm_num) (by norm_num) (by norm_num))

/-- Exact universal characterization for the original weighted duty.
A violation even rules out non-strict concavity on some feasible interval. -/
theorem universal_iff {ps : List ℝ} (hne : ps ≠ []) (hp : Positive ps) :
    Allowed ps ↔ ∀ t : List Stage, t.map Stage.price = ps →
      ∀ S : Set ℝ, Convex ℝ S → Physical t S → StrictConcaveOn ℝ S (V t) := by
  constructor
  · intro ho t ht S hS hg
    have hnt : t ≠ [] := by intro he; apply hne; rw [← ht,he]; rfl
    rw [← ht] at hp ho
    exact strict_concavity hS hg.1 hnt hp ho
  · intro hall
    by_contra hn
    obtain ⟨t,ht,hk,hu,hh⟩ := finite_violation hn
    obtain ⟨a,b,h1,hg,hc⟩ := convex_near hu hh
    exact convex_excludes_concave h1 hc
      (hall t ht (Ioo a b) (convex_Ioo a b) (unit_physical hk hg)).concaveOn

end AMTD
