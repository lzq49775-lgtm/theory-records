import PulseThermal.TimingFloor

/-! Closed projections of a compact set of joint maximizers. The position
of the largest gap can jump. Its two possible sides form a closed cover. -/

noncomputable section
open Set
namespace PulseThermal.Timing

structure Winner (d a b p t x : ℝ) : Prop where
  pivot : t ∈ Icc a b
  peak : x ∈ UnitSeg
  first : ∀ y ∈ Icc a b, ratio p d y ≤ ratio p d t
  second : ∀ y ∈ UnitSeg, gap d p (ratio p d t) y ≤ gap d p (ratio p d t) x

def choices (d k a b : ℝ) (s : ℝ → ℝ → Prop) :=
  {p | p ∈ Icc k d ∧ ∃ t x, Winner d a b p t x ∧ s t x}

abbrev Box (d k a b : ℝ) := ↥(Icc k d) × ↥(Icc a b) × ↥UnitSeg

variable {d k a b p t x : ℝ}

theorem winner_exists (hd : d ∈ OpenUnit) (hp : p ∈ OpenUnit)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) : ∃ t x, Winner d a b p t x := by
  have h : Continuous (fun y : ↥(Icc a b) => ratio p d y) :=
    ratio_cont hd continuous_const continuous_subtype_val (fun _ => hp.2)
      (fun y => ⟨ha.trans_le y.property.1, y.property.2.trans_lt hb⟩)
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMaxOn ⟨⟨a,le_rfl,hab⟩,mem_univ _⟩ h.continuousOn
  have hg : Continuous (gap d p (ratio p d r)) :=
    gap_cont hd continuous_const continuous_const continuous_id' (fun _ => Or.inr hp.1)
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg.continuousOn
  exact ⟨r,z,r.property,hz,fun y hy => hr (mem_univ (⟨y,hy⟩ : ↥(Icc a b))),fun _ hy => hm hy⟩

theorem choices_closed (hd : d ∈ OpenUnit) (hk : 0 < k) (ha : 0 < a) (hb : b < 1)
    {s : ℝ → ℝ → Prop} (hs : IsClosed {z : Box d k a b | s z.2.1 z.2.2}) :
    IsClosed (choices d k a b s) := by
  let P := fun z : Box d k a b => (z.1 : ℝ)
  let T := fun z : Box d k a b => (z.2.1 : ℝ)
  let X := fun z : Box d k a b => (z.2.2 : ℝ)
  let C := fun z : Box d k a b => ratio (P z) d (T z)
  let V := fun z : Box d k a b => gap d (P z) (C z) (X z)
  have hp (z : Box d k a b) : P z ∈ OpenUnit :=
    ⟨hk.trans_le z.1.property.1,z.1.property.2.trans_lt hd.2⟩
  have cp : Continuous P := continuous_subtype_val.comp continuous_fst
  have ct : Continuous T := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cx : Continuous X := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have cc : Continuous C := ratio_cont hd cp ct (fun z => (hp z).2)
    (fun z => ⟨ha.trans_le z.2.1.property.1,z.2.1.property.2.trans_lt hb⟩)
  have cv : Continuous V := gap_cont hd cp cc cx (fun z => Or.inr (hp z).1)
  let F := ⋂ y ∈ Icc a b, {z : Box d k a b | ratio (P z) d y ≤ C z}
  let G := ⋂ y ∈ UnitSeg, {z : Box d k a b | gap d (P z) (C z) y ≤ V z}
  have cf : IsClosed F := isClosed_biInter fun y hy => isClosed_le
    (ratio_cont hd cp continuous_const (fun z => (hp z).2)
      (fun _ => ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩)) cc
  have cg : IsClosed G := isClosed_biInter fun _ _ => isClosed_le
    (gap_cont hd cp cc continuous_const (fun z => Or.inr (hp z).1)) cv
  have he : choices d k a b s = P '' (F ∩ G ∩ {z : Box d k a b | s z.2.1 z.2.2}) := by
    ext y
    constructor
    · rintro ⟨hy,t,x,h,hside⟩
      let z : Box d k a b := (⟨y,hy⟩,⟨t,h.pivot⟩,⟨x,h.peak⟩)
      refine ⟨z,⟨⟨?_,?_⟩,hside⟩,rfl⟩
      · exact mem_iInter₂.mpr h.first
      · exact mem_iInter₂.mpr h.second
    · rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
      unfold F at h1
      unfold G at h2
      rw [mem_iInter₂] at h1 h2
      exact ⟨z.1.property,T z,X z,⟨z.2.1.property,z.2.2.property,h1,h2⟩,h3⟩
  rw [he]
  exact (((cf.inter cg).inter hs).isCompact.image cp).isClosed

theorem on_both_sides (hd : d ∈ OpenUnit) (hk : k ∈ Ioo 0 d)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (h0 : ∀ t x, Winner d a b k t x → x ≤ t)
    (h1 : ∀ t x, Winner d a b d t x → t ≤ x) :
    ∃ p ∈ Icc k d, ∃ t l r, Winner d a b p t l ∧ Winner d a b p t r ∧ l ≤ t ∧ t ≤ r := by
  let L := choices d k a b (fun t x => x ≤ t)
  let R := choices d k a b (fun t x => t ≤ x)
  have ct : Continuous (fun z : Box d k a b => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cx : Continuous (fun z : Box d k a b => (z.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have cl : IsClosed L := choices_closed hd hk.1 ha hb (isClosed_le cx ct)
  have cr : IsClosed R := choices_closed hd hk.1 ha hb (isClosed_le ct cx)
  have hp (q : ℝ) (hq : q ∈ Icc k d) : q ∈ OpenUnit :=
    ⟨hk.1.trans_le hq.1,hq.2.trans_lt hd.2⟩
  have he (q : ℝ) (hq : q ∈ Icc k d) := winner_exists hd (hp q hq) ha hab hb
  have hc : Icc k d ⊆ L ∪ R := by
    intro q hq
    obtain ⟨t,x,h⟩ := he q hq
    rcases le_total x t with h'|h'
    · exact Or.inl ⟨hq,t,x,h,h'⟩
    · exact Or.inr ⟨hq,t,x,h,h'⟩
  have hL : (Icc k d ∩ L).Nonempty := by
    have hq : k ∈ Icc k d := ⟨le_rfl,hk.2.le⟩
    obtain ⟨t,x,h⟩ := he k hq
    exact ⟨k,hq,hq,t,x,h,h0 _ _ h⟩
  have hR : (Icc k d ∩ R).Nonempty := by
    have hq : d ∈ Icc k d := ⟨hk.2.le,le_rfl⟩
    obtain ⟨t,x,h⟩ := he d hq
    exact ⟨d,hq,hq,t,x,h,h1 _ _ h⟩
  obtain ⟨q,hq,⟨_,t,l,hL,hl⟩,_,t',r,hR,hr⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc L R cl cr hc hL hR
  have ht := ratio_unique (hp q hq) hd ha hb hL.pivot hR.pivot hL.first hR.first
  subst t'
  exact ⟨q,hq,t,l,r,hL,hR,hl,hr⟩

end PulseThermal.Timing
