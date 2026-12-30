import SixGraph

/-! A smallest induced set that forbids one prescribed color equality. -/
open Finset
namespace Six
variable {E : Type} {R : E → E → Prop} {S A B : Finset E} {x u v w : E}

def Forced (R : E → E → Prop) (A : Finset E) (u v : E) : Prop :=
  u ∈ A ∧ v ∈ A ∧ ¬ ∃ c, Proper R A c ∧ c u = c v

theorem critical (h : Forced R S u v) :
    ∃ A ⊆ S, Forced R A u v ∧ ∀ t ⊂ A, ¬ Forced R t u v := by
  classical
  let a := S.powerset.filter fun t => Forced R t u v
  have hs : S ∈ a := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), h⟩
  obtain ⟨a₀,h₀,hmin⟩ := exists_min_image a card ⟨S,hs⟩
  obtain ⟨ha,hf⟩ := mem_filter.mp h₀
  have ha' := mem_powerset.mp ha
  refine ⟨a₀,ha',hf,?_⟩
  intro t ht he
  have hlt := card_lt_card ht
  exact Nat.not_le_of_lt hlt
    (hmin t (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans ha'),he⟩))

/-- In a minimal obstruction to a prescribed equality, every other vertex
has a full neighborhood inside the obstruction and cannot see both ends. -/
theorem saturated (hs : Symmetric R) (hn : Irreflexive R)
    (hd : (nb R S x).card ≤ 6) (ha : A ⊆ S) (hf : Forced R A u v)
    (hmin : ∀ t ⊂ A, ¬ Forced R t u v) (huv : u ≠ v)
    (hx : x ∈ A) (hx₁ : x ≠ u) (hx₂ : x ≠ v) :
    nb R A x = nb R S x ∧ ¬ (R x u ∧ R x v) := by
  classical
  obtain ⟨hu,hv,hbad⟩ := hf
  have hel : ∃ c, Proper R (A.erase x) c ∧ c u = c v := by
    by_contra hh
    exact hmin _ (erase_ssubset hx) ⟨mem_erase.mpr ⟨Ne.symm hx₁,hu⟩,
      mem_erase.mpr ⟨Ne.symm hx₂,hv⟩,hh⟩
  obtain ⟨c,hc,ce⟩ := hel
  have hl : 6 ≤ ((nb R A x).image c).card := by
    by_contra! h
    obtain ⟨g,hg,he⟩ := extend hs hn hc h
    exact hbad ⟨g,hg,by rw [he _ (Ne.symm hx₁), he _ (Ne.symm hx₂),ce]⟩
  have hi : ((nb R A x).image c).card ≤ (nb R A x).card := card_image_le
  have ht := nb_mono ha R x
  have hu' := (card_le_card ht).trans hd
  have he := eq_of_subset_of_card_le ht (hd.trans (hl.trans hi))
  have inj := card_image_iff.mp (show ((nb R A x).image c).card = (nb R A x).card by omega)
  refine ⟨he,?_⟩
  rintro ⟨hr₁,hr₂⟩
  exact huv (inj (mem_nb.mpr ⟨hu,hr₁⟩) (mem_nb.mpr ⟨hv,hr₂⟩) ce)

theorem combine (hs : Symmetric R) (hn : Irreflexive R)
    (hd : ∀ x ∈ S, (nb R S x).card ≤ 6)
    (ih : ∀ t ⊂ S, ∃ c, Proper R t c)
    (huv : u ≠ v) (hno : ¬ R u v)
    (hw : w ∈ S) (hwu : R w u) (hwv : R w v)
    (ha : A ⊆ S) (hf : Forced R A u v)
    (hmin : ∀ t ⊂ A, ¬ Forced R t u v) :
    ∃ c, Proper R S c := by
  classical
  have hu := hf.1
  have hv := hf.2.1
  have sat (x) (hx : x ∈ A) (hu' : x ≠ u) (hv' : x ≠ v) :=
    saturated hs hn (hd x (ha hx)) ha hf hmin huv hx hu' hv'
  have hw₁ : w ≠ u := by rintro rfl; exact hn w hwu
  have hw₂ : w ≠ v := by rintro rfl; exact hn w hwv
  have hwa : w ∉ A := fun h => (sat w h hw₁ hw₂).2 ⟨hwu,hwv⟩
  have hproper : A ⊂ S := ⟨ha, fun h => hwa (h hw)⟩
  let B := S.filter fun x => x ∉ A ∨ x = u ∨ x = v
  have hb : B ⊆ S := filter_subset _ _
  have hinter (x) (hx : x ∈ A) (hy : x ∈ B) : x = u ∨ x = v :=
    (mem_filter.mp hy).2.resolve_left (not_not.mpr hx)
  have hsmall : B ⊂ S := by
    refine ⟨hb, ?_⟩
    intro h
    apply hf.2.2
    refine ⟨fun _ => 0,?_,rfl⟩
    intro x hx y hy hr
    rcases hinter x hx (h (ha hx)) with rfl|rfl <;>
      rcases hinter y hy (h (ha hy)) with rfl|rfl
    · exact False.elim (hn _ hr)
    · exact False.elim (hno hr)
    · exact False.elim (hno (hs hr))
    · exact False.elim (hn _ hr)
  have subtotal (x) (hx : x ∈ A) (h₁ : ¬R x u) (h₂ : ¬R x v) :
      (nb R A x).card + (nb R B x).card ≤ 6 := by
    have dis : Disjoint (nb R A x) (nb R B x) := by
      refine disjoint_left.mpr ?_
      intro y hy hz
      obtain ⟨hy',hr⟩ := mem_nb.mp hy
      rcases hinter y hy' (mem_nb.mp hz).1 with rfl|rfl
      · exact h₁ hr
      · exact h₂ hr
    rw [← card_union_of_disjoint dis]
    exact (card_le_card (union_subset (nb_mono ha R x) (nb_mono hb R x))).trans (hd x (ha hx))
  have hca := ih A hproper
  obtain ⟨f,hf',hne⟩ := force_pair hs hn huv hno hca (ih B hsmall) hf.2.2
    (subtotal u hu (hn u) hno) (subtotal v hv (fun h => hno (hs h)) (hn v))
  obtain ⟨c,hc⟩ := hca
  have ce : c u ≠ c v := fun h => hf.2.2 ⟨c,hc,h⟩
  obtain ⟨g,hg,hgu,hgv⟩ := align ce hne hf'
  apply paste hc hg
  · intro x hx hx'
    rcases hinter x hx hx' with rfl|rfl
    · exact hgu.symm
    · exact hgv.symm
  · have touch (x y : E) (hx : x ∈ S) (hy : y ∈ S) (hr : R x y) (h : x ∉ B) :
        x ∈ A ∧ y ∈ A := by
      have hxA : x ∈ A := by
        by_contra h'
        exact h (mem_filter.mpr ⟨hx, Or.inl h'⟩)
      have hxu : x ≠ u := fun e => h (mem_filter.mpr ⟨hx,Or.inr (Or.inl e)⟩)
      have hxv : x ≠ v := fun e => h (mem_filter.mpr ⟨hx,Or.inr (Or.inr e)⟩)
      have hy' : y ∈ nb R A x := by
        rw [(sat x hxA hxu hxv).1]
        exact mem_nb.mpr ⟨hy,hr⟩
      exact ⟨hxA, (mem_nb.mp hy').1⟩
    intro x hx y hy hr
    by_cases h : x ∈ B
    · by_cases k : y ∈ B
      · exact Or.inr ⟨h,k⟩
      · exact Or.inl (touch y x hy hx (hs hr) k).symm
    · exact Or.inl (touch x y hx hy hr h)

/-- Brooks' conclusion at maximum degree six, with the clique obstruction explicit. -/
theorem six (hs : Symmetric R) (hn : Irreflexive R)
    (hd : ∀ x ∈ S, (nb R S x).card ≤ 6)
    (noc : ∀ C ⊆ S, C.card = 7 → (∀ i ∈ C, ∀ j ∈ C, i ≠ j → R i j) → False) :
    ∃ c, Proper R S c := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have smaller (t : Finset E) (ht : t ⊂ S) : ∃ c, Proper R t c :=
      ih t ht (fun x hx => (card_le_card (nb_mono ht.1 R x)).trans (hd x (ht.1 hx)))
        (fun C hc => noc C (hc.trans ht.1))
    rcases S.eq_empty_or_nonempty with he|⟨w,hw⟩
    · subst S
      exact ⟨fun _ => 0,by simp [Proper]⟩
    by_cases h : (nb R S w).card < 6
    · obtain ⟨c,hc⟩ := smaller _ (erase_ssubset hw)
      obtain ⟨c',hc',_⟩ := extend hs hn hc (card_image_le.trans_lt h)
      exact ⟨c',hc'⟩
    have hcard : (nb R S w).card = 6 := le_antisymm (hd w hw) (le_of_not_gt h)
    have pair : ∃ u ∈ nb R S w, ∃ v ∈ nb R S w, u ≠ v ∧ ¬R u v := by
      by_contra! hp
      apply noc (insert w (nb R S w))
      · exact insert_subset hw (fun _ he => (mem_nb.mp he).1)
      · rw [card_insert_of_not_mem (show w ∉ nb R S w from fun h => hn w (mem_nb.mp h).2),hcard]
      · intro i hi j hj hne
        rcases mem_insert.mp hi with rfl|hi
        · exact (mem_nb.mp ((mem_insert.mp hj).resolve_left (Ne.symm hne))).2
        rcases mem_insert.mp hj with rfl|hj
        · exact hs (mem_nb.mp hi).2
        exact hp i hi j hj hne
    obtain ⟨u,hu,v,hv,huv,hno⟩ := pair
    apply Classical.byContradiction
    intro bad
    have hf : Forced R S u v :=
      ⟨(mem_nb.mp hu).1,(mem_nb.mp hv).1,fun ⟨c,hc,_⟩ => bad ⟨c,hc⟩⟩
    obtain ⟨A,ha,hf',hmin⟩ := critical hf
    exact bad (combine hs hn hd smaller huv hno hw (mem_nb.mp hu).2 (mem_nb.mp hv).2 ha hf' hmin)

end Six
