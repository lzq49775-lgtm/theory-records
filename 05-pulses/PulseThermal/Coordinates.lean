import PulseThermal.UpperSearch

/-! Exact ranges and realizations of the two scalar optimization problems. -/

noncomputable section
open Set
namespace PulseThermal

theorem Law.on_active {μ : Law} {f g : ℝ → ℝ}
    (h : ∀ x, Active μ x → f x ≤ g x) : μ.avg f ≤ μ.avg g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (μ.positive i).eq_or_lt with hw|hw
  · simp [← hw]
  exact mul_le_mul_of_nonneg_left (h _ ⟨i,hw,rfl⟩) hw.le

theorem Law.on_two {μ : Law} {a b : ℝ}
    (h : ∀ x, Active μ x → x = a ∨ x = b) :
    ∃ w ∈ UnitSeg, ∀ f : ℝ → ℝ, μ.avg f = blend w (f a) (f b) := by
  let I (x : ℝ) : ℝ := if x = a then 0 else 1
  have hl := μ.avg_mono (f := fun _ => 0) (g := I) (by
    intro x _
    unfold I
    split <;> norm_num)
  have hu := μ.avg_mono (f := I) (g := fun _ => 1) (by
    intro x _
    unfold I
    split <;> norm_num)
  rw [Law.avg_const] at hl hu
  refine ⟨μ.avg I,⟨hl,hu⟩,fun f => ?_⟩
  let g (x : ℝ) := f a + (f b-f a)*I x
  have he (x : ℝ) (hx : Active μ x) : f x = g x := by
    rcases h x hx with rfl | rfl
    · simp [g,I]
    · by_cases eq : x = a
      · simp [g,I,eq]
      simp [g,I,eq]
  have hh : μ.avg f = μ.avg g := le_antisymm
    (Law.on_active (fun x hx => (he x hx).le)) (Law.on_active (fun x hx => (he x hx).ge))
  rw [hh]
  unfold g
  rw [Law.avg_add,Law.avg_const,Law.avg_scale]
  unfold blend
  ring

theorem chord_of_two {μ : Law} {p m n : ℝ} (hf : Fits μ p m n) (hn : n < m^p)
    (ht : TwoNodes μ) :
    ∃ a : Chord p m n, ∀ d, a.value d = μ.peak d := by
  obtain ⟨a,ha,b,hb,h⟩ := ht
  have hs : ∃ u ∈ UnitSeg, ∃ v ∈ UnitSeg, u ≤ v ∧ ∀ x, Active μ x → x = u ∨ x = v := by
    rcases le_total a b with e|e
    · exact ⟨a,ha,b,hb,e,h⟩
    · exact ⟨b,hb,a,ha,e,fun x hx => (h x hx).symm⟩
  obtain ⟨l,hl,u,hu,hlu,hs⟩ := hs
  obtain ⟨w,hw,he⟩ := Law.on_two hs
  have h1 : blend w l u = m := (he id).symm.trans hf.1
  have h2 : blend w (l^p) (u^p) = n := (he (fun x => x^p)).symm.trans hf.2
  have hne : blend w (l^p) (u^p) < (blend w l u)^p := by rw [h1,h2]; exact hn
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (fun e => by simp [← e,blend] at hne)
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 (fun e => by simp [e,blend] at hne)
  have hl' := lt_of_le_of_ne hlu (fun e => by simp only [e,blend_self,lt_self_iff_false] at hne)
  have hm : l < m ∧ m < u := by
    unfold blend at h1
    constructor
    · linarith only [h1,mul_pos hw0 (sub_pos.mpr hl')]
    · linarith only [h1,mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hl')]
  exact ⟨⟨l,u,w,hl.1,hm.1,hm.2,hu.2,⟨hw0,hw1⟩,h1,h2⟩,fun d => (he (kernel d)).symm⟩

namespace Chord
variable {p m n : ℝ}

theorem realize (a : Chord p m n) :
    ∃ μ : Law, Fits μ p m n ∧ ∀ d, μ.peak d = a.value d := by
  have hac := a.hlm.trans a.hmu
  have hl : a.l ∈ UnitSeg := ⟨a.hl,hac.le.trans a.hu⟩
  have hu : a.u ∈ UnitSeg := ⟨a.hl.trans hac.le,a.hu⟩
  refine ⟨Law.pair hl hu (Ioo_subset_Icc_self a.hw),⟨?_,?_⟩,?_⟩
  · rw [Law.mean,Law.pair_avg]; exact a.first
  · rw [Law.moment,Law.pair_avg]; exact a.second
  · intro d
    rw [Law.peak,Law.pair_avg]
    rfl

theorem unique_right (hp : p ∈ OpenUnit) {a b : Chord p m n} (he : a.l = b.l) :
    a.u = b.u := by
  have hh (a b : Chord p m n) (he : a.l = b.l) (hab : a.u < b.u) : False := by
    have hl := a.hlm.trans a.hmu
    have h := sec_power hp a.hl hl hab b.hu
    unfold sec at h
    rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hl)] at h
    have h1 := a.first
    have h2 := a.second
    have h3 := b.first
    have h4 := b.second
    rw [← he] at h3 h4
    unfold blend at h1 h2 h3 h4
    have hv := mul_pos (mul_pos a.hw.1 b.hw.1) (sub_pos.mpr h)
    have ht : a.w*b.w*((a.u^p-a.l^p)*(b.u-a.u)-(b.u^p-a.u^p)*(a.u-a.l)) = 0 := by
      linear_combination b.w*(b.u-a.l)*h2 - b.w*(b.u-a.l)*h4 -
        b.w*(b.u^p-a.l^p)*h1 + b.w*(b.u^p-a.l^p)*h3
    exact hv.ne' ht
  exact le_antisymm (le_of_not_gt (hh b a he.symm)) (le_of_not_gt (hh a b he))

theorem unique_value (hp : p ∈ OpenUnit) {a b : Chord p m n} (he : a.l = b.l)
    (d : ℝ) : a.value d = b.value d := by
  have hu := unique_right hp he
  have hw : a.w = b.w := by
    have h := a.first
    have g := b.first
    rw [← he,← hu] at g
    unfold blend at h g
    apply mul_right_cancel₀ (sub_pos.mpr (a.hlm.trans a.hmu)).ne'
    linarith
  rw [value,value,he,hu,hw]

end Chord
namespace Chord
variable {p m n v : ℝ}

theorem slow_strict (hp : p ∈ OpenUnit) (h : Feasible p m n) (hn : n < m^p)
    (hv : v ∈ OpenUnit) (hk : kernel p v = (1-n)/(1-m)) : v < m := by
  by_contra! h0
  have hh := (kernel_anti hp).antitoneOn (Ioo_subset_Icc_self h.hm) (Ioo_subset_Icc_self hv) h0
  rw [hk, kernel_formula p h.hm.2.ne] at hh
  exact (div_lt_div_of_pos_right (sub_lt_sub_left hn 1) (sub_pos.mpr h.hm.2)).not_le hh

def hgt (p m l u : ℝ) := blend ((m-l)/(u-l)) (l^p) (u^p)

theorem hgt_end {l : ℝ} (hl : l < 1) :
    hgt p m l 1 = 1-(1-m)*kernel p l := by
  have ht := sub_pos.mpr hl
  rw [hgt,Real.one_rpow,kernel_formula p hl.ne]
  unfold blend
  field_simp
  ring

theorem make {l r : ℝ} (hl : 0 ≤ l) (hlm : l < m) (hm : m < r)
    (hr : r ≤ 1) (ht : hgt p m l r = n) :
    ∃ a : Chord p m n, a.l = l ∧ a.u = r := by
  have h := sub_pos.mpr (hlm.trans hm)
  have hw : (m-l)/(r-l) ∈ OpenUnit := ⟨div_pos (sub_pos.mpr hlm) h,
    (div_lt_one h).mpr (sub_lt_sub_right hm l)⟩
  have he : blend ((m-l)/(r-l)) l r = m := by
    unfold blend
    field_simp
    ring
  exact ⟨⟨l,r,_,hl,hlm,hm,hr,hw,he,ht⟩,rfl,rfl⟩

theorem domain (hp : p ∈ OpenUnit) (h : Feasible p m n) (hn : n < m^p)
    (hv : v ∈ OpenUnit) (hk : kernel p v = (1-n)/(1-m)) (l : ℝ) :
    (∃ a : Chord p m n, a.l = l) ↔ l ∈ Icc 0 v := by
  have hvm := slow_strict hp h hn hv hk
  have hm := sub_pos.mpr h.hm.2
  have hev : hgt p m v 1 = n := by
    rw [hgt_end hv.2,hk,mul_div_cancel₀ _ hm.ne',sub_sub_cancel]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hl,hu⟩ := make hv.1.le hvm h.hm.2 le_rfl hev
    exact ⟨a.hl,le_of_not_gt (fun e => a.hu.not_lt (hu ▸ ordered hp (hl.trans_lt e) : 1 < a.u))⟩
  intro hl
  have hlm := hl.2.trans_lt hvm
  have hf : ContinuousOn (hgt p m l) (Icc m 1) := by
    have hs : ContinuousOn (fun x : ℝ => (m-l)/(x-l)) (Icc m 1) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun _ hx => (sub_pos.mpr (hlm.trans_le hx.1)).ne')
    exact ((continuousOn_const.sub hs).mul continuousOn_const).add
      (hs.mul (Real.continuous_rpow_const hp.1.le).continuousOn)
  have hu : n < hgt p m l m := by
    simpa [hgt,blend,div_self (sub_pos.mpr hlm).ne'] using hn
  have hb : hgt p m l 1 ≤ n := by
    have hle := (kernel_anti hp).antitoneOn (show l ∈ UnitSeg from ⟨hl.1,hl.2.trans hv.2.le⟩)
      (Ioo_subset_Icc_self hv) hl.2
    rw [hgt_end (hlm.trans h.hm.2)]
    have hle' := mul_le_mul_of_nonneg_left hle hm.le
    rw [hk,mul_div_cancel₀ _ hm.ne'] at hle'
    linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' h.hm.2.le hf ⟨hb,hu.le⟩
  have hmr : m < r := lt_of_le_of_ne hr.1 (fun e => by rw [← e] at he; exact hu.ne he.symm)
  obtain ⟨a,ha,_⟩ := make hl.1 hlm hmr hr.2 he
  exact ⟨a,ha⟩

end Chord

end PulseThermal
