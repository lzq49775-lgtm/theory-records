import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Rank at most three. Edge labels are arbitrary, so parallel edges are allowed. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]

structure Model (E V : Type) where
  pts : E → Finset V
  rank : ∀ e, (pts e).card ≤ 3
  inhabited : ∀ e, (pts e).Nonempty
  z : E → ℚ
  pos : ∀ e, 0 ≤ z e

variable (G : Model E V)

def verts (s : Finset E) : Finset V := s.biUnion G.pts
def star (s : Finset E) (v : V) := s.filter fun e => v ∈ G.pts e
def hood (s : Finset E) (e : E) := (G.pts e).biUnion (star G s)
def Feas (s : Finset E) := ∀ v, ∑ e ∈ star G s v, G.z e ≤ 1
def Low (s : Finset E) := (verts G s).filter fun v => (star G s v).card ≤ 2
def Nominated (s : Finset E) (e : E) : Prop :=
  ∃ v ∈ G.pts e, (star G s v).card ≤ 2 ∧ ∀ f ∈ star G s v, G.z f ≤ G.z e

/-- All ties may be marked. -/
noncomputable def step (s : Finset E) : Finset E := by
  classical
  exact s.filter fun e => ¬ Nominated G s e

variable {G} {s t : Finset E} {e f : E} {v : V}

omit [DecidableEq E] [DecidableEq V] in
theorem sum_mon (h : t ⊆ s) : ∑ e ∈ t, G.z e ≤ ∑ e ∈ s, G.z e :=
  sum_le_sum_of_subset_of_nonneg h fun e _ _ => G.pos e

omit [DecidableEq E] in
theorem mem_star : e ∈ star G s v ↔ e ∈ s ∧ v ∈ G.pts e := mem_filter

omit [DecidableEq E] in
theorem star_mon (G : Model E V) (h : t ⊆ s) (v : V) : star G t v ⊆ star G s v :=
  fun _ he => mem_star.mpr ⟨h (mem_star.mp he).1, (mem_star.mp he).2⟩

theorem mem_hood : f ∈ hood G s e ↔ f ∈ s ∧ ∃ v ∈ G.pts e, v ∈ G.pts f := by
  constructor
  · intro h
    obtain ⟨v,hv,hf⟩ := mem_biUnion.mp h
    exact ⟨(mem_star.mp hf).1,v,hv,(mem_star.mp hf).2⟩
  · rintro ⟨hf,v,hv,hvf⟩
    exact mem_biUnion.mpr ⟨v,hv,mem_star.mpr ⟨hf,hvf⟩⟩

theorem hood_mon (G : Model E V) (h : t ⊆ s) (e : E) : hood G t e ⊆ hood G s e :=
  fun _ hf => mem_hood.mpr ⟨h (mem_hood.mp hf).1,(mem_hood.mp hf).2⟩

theorem mem_self (G : Model E V) (he : e ∈ s) : e ∈ hood G s e := by
  obtain ⟨v,hv⟩ := G.inhabited e
  exact mem_hood.mpr ⟨he,v,hv,hv⟩

omit [DecidableEq E] in
theorem Feas.sub (hs : Feas G s) (h : t ⊆ s) : Feas G t :=
  fun v => (sum_mon (star_mon G h v)).trans (hs v)

omit [DecidableEq E] in
theorem Feas.one (hs : Feas G s) (he : e ∈ s) : G.z e ≤ 1 := by
  obtain ⟨v,hv⟩ := G.inhabited e
  have h := sum_mon (G := G) (singleton_subset_iff.mpr (mem_star.mpr ⟨he,hv⟩))
  simpa using h.trans (hs v)

omit [DecidableEq V] in
theorem union_mass {I : Type} (G : Model E V) (a : Finset I) (b : I → Finset E) :
    ∑ e ∈ a.biUnion b, G.z e ≤ ∑ i ∈ a, ∑ e ∈ b i, G.z e := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hu := sum_union_inter (s₁ := b i) (s₂ := a.biUnion b) (f := G.z)
    have hp : 0 ≤ ∑ e ∈ b i ∩ a.biUnion b, G.z e := sum_nonneg fun e _ => G.pos e
    linarith

/-- The closed neighborhood includes the marked edge once, even for parallel edges. -/
theorem closed_mass (hs : Feas G s) (he : e ∈ s) (hn : Nominated G s e) :
    ∑ f ∈ hood G s e, G.z f ≤ 2 := by
  obtain ⟨v,hv,hc,hmax⟩ := hn
  let b (u : V) := (star G s u).erase e
  have hsub : (hood G s e).erase e ⊆ (G.pts e).biUnion b := by
    intro f hf
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    obtain ⟨u,hu,hm⟩ := mem_biUnion.mp hf
    exact mem_biUnion.mpr ⟨u,hu,mem_erase.mpr ⟨hne,hm⟩⟩
  have hb (u : V) (hu : u ∈ G.pts e) :
      ∑ f ∈ b u, G.z f + G.z e = ∑ f ∈ star G s u, G.z f :=
    sum_erase_add _ _ (mem_star.mpr ⟨he,hu⟩)
  have hsum := (sum_mon (G := G) hsub).trans (union_mass G _ b)
  have hmain := sum_le_card_nsmul _ _ _ hmax
  rw [nsmul_eq_mul] at hmain
  have hv2 : ∑ f ∈ star G s v, G.z f ≤ 2 * G.z e :=
    hmain.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (G.pos e))
  have hoth : ∑ u ∈ (G.pts e).erase v, ∑ f ∈ b u, G.z f ≤ 2 * (1 - G.z e) := by
    have hr : ((G.pts e).erase v).card ≤ 2 := by
      rw [card_erase_of_mem hv]
      have := G.rank e
      omega
    have ha := sum_le_card_nsmul ((G.pts e).erase v)
      (fun u => ∑ f ∈ b u, G.z f) (1 - G.z e)
      (fun u hu => by linarith [hb u (mem_erase.mp hu).2,hs u])
    rw [nsmul_eq_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sub_nonneg.mpr (hs.one he)))
  have hparts := sum_erase_add (G.pts e) (fun u => ∑ f ∈ b u, G.z f) hv
  have hself := sum_erase_add (hood G s e) G.z (mem_self G he)
  linarith [hb v hv]

omit [DecidableEq E] in
theorem mem_step : e ∈ step G s ↔ e ∈ s ∧ ¬ Nominated G s e := by
  classical
  exact mem_filter

omit [DecidableEq E] in
theorem step_sub (G : Model E V) (s : Finset E) : step G s ⊆ s :=
  fun _ h => (mem_step.mp h).1

omit [DecidableEq E] in
theorem low_loss (hc : (star G s v).card ≤ 2) (hp : (star G s v).Nonempty) :
    ∃ e ∈ star G s v, e ∉ step G s := by
  obtain ⟨e,he,hm⟩ := exists_max_image _ G.z hp
  exact ⟨e,he,fun ha => (mem_step.mp ha).2 ⟨v,(mem_star.mp he).2,hc,hm⟩⟩

theorem batch_size (G : Model E V) (s : Finset E) :
    (Low G s).card ≤ 3 * (s \ step G s).card := by
  have hsub : Low G s ⊆ verts G (s \ step G s) := by
    intro v hv
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hv
    obtain ⟨e,he,hn⟩ := low_loss hc ⟨f,mem_star.mpr ⟨hf,hvf⟩⟩
    exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨(mem_star.mp he).1,hn⟩,(mem_star.mp he).2⟩
  rw [mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun e _ => G.rank e)

end Peel
