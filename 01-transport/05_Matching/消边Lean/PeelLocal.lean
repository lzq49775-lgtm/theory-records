import PeelColor

/-! A decreasing-time chain records a possible dependency. All counts are
structural. Sharing a variable across at most d outputs costs one extra factor d. -/
open Finset
namespace Peel
variable {E V I : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {s t : Finset E} {d k m : ℕ} {time : E → ℕ} {e f : E}

inductive Uses (G : Model E V) (s : Finset E) (time : E → ℕ) : E → E → Prop
  | own {e : E} (he : e ∈ s) : Uses G s time e e
  | via {e f g : E} (he : e ∈ s) (hf : f ∈ hood G s e) (ht : time f < time e)
      (tail : Uses G s time f g) : Uses G s time e g

theorem Degree.ball_count (h : Degree G s d) (e : E) (k : ℕ) :
    (ball G s e k).card ≤ (3*d)^k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    rw [ball,pow_succ]
    exact (card_biUnion_le_card_mul _ _ (3*d) (fun f _ => h.hood_count f)).trans
      (Nat.mul_le_mul_right _ ih)

theorem ball_mon (G : Model E V) (he : e ∈ s) (h : k ≤ m) :
    ball G s e k ⊆ ball G s e m := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (ball_grows G he _)

theorem ball_shift (hf : f ∈ hood G s e) (k : ℕ) :
    ball G s f k ⊆ ball G s e (k+1) := by
  induction k with
  | zero => exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨e,mem_singleton_self _,hf⟩)
  | succ k ih =>
    intro g hg
    obtain ⟨x,hx,hgx⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨x,ih hx,hgx⟩

theorem Uses.bidirectional (h : Uses G s time e f) (hbound : time e ≤ m) :
    e ∈ s ∧ f ∈ s ∧ f ∈ ball G s e m ∧ e ∈ ball G s f m := by
  induction h generalizing m with
  | own he => exact ⟨he,he,center_mem G he m,center_mem G he m⟩
  | @via e x f he hx ht _ ih =>
    obtain ⟨_,hf,hfx,hxf⟩ := ih (le_refl _)
    have hmm : time x + 1 ≤ m := by omega
    obtain ⟨v,hve,hvx⟩ := (mem_hood.mp hx).2
    have hrev : e ∈ hood G s x := mem_hood.mpr ⟨he,v,hvx,hve⟩
    exact ⟨he,hf,ball_mon G he hmm (ball_shift hx _ hfx),
      ball_mon G hf hmm (mem_biUnion.mpr ⟨x,hxf,hrev⟩)⟩

def Depends (G : Model E V) (s : Finset E) (time : E → ℕ) (key : E → I) (e : E) (i : I) :=
  ∃ f, Uses G s time e f ∧ key f = i

def Bounded (G : Model E V) (s : Finset E) (time : E → ℕ) (key : E → I) (d m : ℕ) :=
  (∀ e ∈ s, ∃ a : Finset I, a.card ≤ (3*d)^m ∧ ∀ i, Depends G s time key e i → i ∈ a) ∧
  (∀ i, ∃ a : Finset E, a.card ≤ d*(3*d)^m ∧ ∀ e, Depends G s time key e i → e ∈ a)

theorem locality [DecidableEq I] (hs : Degree G s d) (ht : ∀ e ∈ s, time e ≤ m)
    (key : E → I) (hk : ∀ i, (s.filter fun e => key e = i).card ≤ d) :
    Bounded G s time key d m := by
  constructor
  · intro e he
    refine ⟨(ball G s e m).image key,card_image_le.trans (hs.ball_count e m),?_⟩
    rintro i ⟨f,h,hfi⟩
    exact mem_image.mpr ⟨f,(h.bidirectional (ht e he)).2.2.1,hfi⟩
  intro i
  let a := s.filter fun e => key e = i
  refine ⟨a.biUnion (fun e => ball G s e m),?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ ((3*d)^m) (fun e _ => hs.ball_count e m)).trans
      (Nat.mul_le_mul_right _ (hk i))
  rintro e ⟨f,h,hfi⟩
  have he := (h.bidirectional (le_refl _)).1
  obtain ⟨_,hf,_,hback⟩ := h.bidirectional (ht e he)
  exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,hfi⟩,hback⟩

/-- In particular there are at most 21 d² noncore substeps. -/
theorem times_and_bounds [DecidableEq I] (ho : OrderOK G k s t) (hs : Degree G s d)
    (hd : 2 ≤ d) (hk : k ≤ 7*d) (key : E → I)
    (hfib : ∀ i, (s.filter fun e => key e = i).card ≤ d) :
    ∃ time, Schedule G s t (3*d*k) time ∧ Bounded G s time key d (21*d^2) := by
  obtain ⟨T,hT⟩ := ho.schedule hs (by omega)
  have hm : 3*d*k ≤ 21*d^2 := by
    calc
      3*d*k ≤ 3*d*(7*d) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  exact ⟨T,hT,locality hs (fun e he => (hT.bounded e he).trans hm) key hfib⟩

end Peel
