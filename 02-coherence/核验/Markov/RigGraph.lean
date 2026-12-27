import RigSteps
import Refinement

/-! Every strictly positive net edge is on a simple directed cycle.
In a connected equality case, the norm of the reading is constant, hence
a five-step cycle exhausts the state space. -/
noncomputable section
namespace Five.Bridge.Rigid
open Finset Real
set_option maxHeartbeats 1100000

variable {ι : Type*} {f : ι → ι → ℝ} {z : ι → Pt}

private def reaches (R : ι → ι → Prop) (a b : ι) :=
  ∃ l : List ι, List.Chain R a l ∧ finish a l = b ∧ (a::l).Nodup

private lemma subpath {R : ι → ι → Prop} {a b : ι} {l : List ι}
    (hc : List.Chain R a l) (hn : (a::l).Nodup) (hm : b ∈ a::l) :
    reaches R b (finish a l) := by
  induction l generalizing a with
  | nil =>
    have he : b = a := by simpa using hm
    subst b
    exact ⟨[],hc,rfl,hn⟩
  | cons j l ih =>
    rcases List.mem_cons.mp hm with he|hm
    · subst b
      exact ⟨_,hc,rfl,hn⟩
    · exact ih (List.chain_cons.mp hc).2 (List.nodup_cons.mp hn).2 hm

private lemma can_prepend {R : ι → ι → Prop} {a b c : ι}
    (hab : R a b) (hr : reaches R b c) : reaches R a c := by
  obtain ⟨l,hc,rfl,hn⟩ := hr
  by_cases hm : a ∈ b::l
  · exact subpath hc hn hm
  · exact ⟨b::l,.cons hab hc,rfl,List.nodup_cons.mpr ⟨hm,hn⟩⟩

variable [Fintype ι]

/-- An indicator potential for those that can return to the given state
cannot strictly increase on any edge carrying positive net flow. -/
theorem return_cycle (hb : balanced f) {i j : ι} (hij : pos f i j) :
    ∃ l : List ι, List.Chain (pos f) i (j::l) ∧ finish i (j::l) = i ∧ (j::l).Nodup := by
  classical
  let u : ι → ℝ := fun a => if reaches (pos f) a i then 0 else 1
  have hm (a b : ι) (h : pos f a b) : u a ≤ u b := by
    by_cases hr : reaches (pos f) b i
    · simp only [u,if_pos hr,if_pos (can_prepend h hr),le_refl]
    · simp only [u,if_neg hr]
      split <;> norm_num
  let g := fun a b => (f a b-f b a)*(u b-u a)
  have hg (a b : ι) : 0 ≤ g a b := by
    rcases le_total (f a b) (f b a) with h|h
    · rcases h.eq_or_lt with he|he
      · simp [g,he]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm b a he))
    · rcases h.eq_or_lt with he|he
      · simp [g,he]
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm a b he))
  have hs : (∑ a, ∑ b, g a b) = 0 := by
    simpa [g,adjust,wedge,W] using current_sum hb (fun _ => (0:Pt)) u
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg (fun b _ => hg a b))).mp hs i (mem_univ i)
  have he := (sum_eq_zero_iff_of_nonneg (fun b _ => hg i b)).mp hrow j (mem_univ j)
  have hu : u j = u i := sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (sub_pos.mpr (show f j i < f i j from hij)).ne')
  have hself : reaches (pos f) i i := ⟨[],.nil,rfl,by simp⟩
  have hr : reaches (pos f) j i := by
    by_contra h
    simp [u,hself,h] at hu
  obtain ⟨l,hc,hd,hn⟩ := hr
  exact ⟨l,.cons hij hc,hd,hn⟩

lemma edge_norm (h : Tight f z) {i j : ι} (hij : 0 < f i j) :
    norm2 (z i) = norm2 (z j) := by
  have hp (a b : ι) (hab : pos f a b) : norm2 (z a) = norm2 (z b) := by
    obtain ⟨l,hc,hd,hn⟩ := return_cycle h.bal hab
    exact (positive_cycle h a b l hc hd hn).2.2.2
  rcases lt_trichotomy (f j i) (f i j) with he|he|he
  · exact hp i j he
  · obtain ⟨_,_,_,_,hu⟩ := tight_steps h
    rw [hu i j hij he.symm]
  · exact (hp j i he).symm

def connected (f : ι → ι → ℝ) :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < f a b) i j

theorem flow_card (h : Tight f z) (hc : connected f) :
    Fintype.card ι = 5 ∧ ∃ q : ℝ, 0 < q ∧ ∀ i, norm2 (z i) = q := by
  classical
  obtain ⟨a,b,hab⟩ := current_exists h.bal h.nz
  obtain ⟨i,j,hij⟩ : ∃ i j, pos f i j := by
    rcases lt_or_gt_of_ne hab with h'|h'
    · exact ⟨b,a,h'⟩
    · exact ⟨a,b,h'⟩
  have hu (v : ι) : norm2 (z v) = norm2 (z i) := by
    have hr := hc v i
    clear hij
    induction hr with
    | refl => rfl
    | tail _ he ih => exact ih.trans (edge_norm h he)
  have hq : 0 < norm2 (z i) := by
    by_contra! h'
    have hz : norm2 (z i) = 0 := le_antisymm h' (norm2_nn _)
    have he : allMass z = 0 := sum_eq_zero (fun v _ => (hu v).trans hz)
    have hh := h.kpos
    rw [he,mul_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨l,hch,hd,hn⟩ := return_cycle h.bal hij
  obtain ⟨hl,hm,_⟩ := positive_cycle h i j l hch hd hn
  refine ⟨?_,_,hq,hu⟩
  rw [mass,← List.sum_toFinset _ hn,allMass] at hm
  have hconst (s : Finset ι) : (∑ v ∈ s, norm2 (z v)) = (s.card : ℝ) * norm2 (z i) := by
    calc
      _ = ∑ _v ∈ s, norm2 (z i) := sum_congr rfl (fun v _ => hu v)
      _ = _ := by simp
  rw [hconst,hconst,List.card_toFinset,List.dedup_eq_self.mpr hn,hl,card_univ] at hm
  have hc' := mul_right_cancel₀ hq.ne' hm
  exact_mod_cast hc'.symm

variable {μ : ι → ℝ} {k : ι → ι → ℝ} {v : ι → ℂ} {r ω p : ℝ}

theorem mode_tight (hk : ∀ i j, 0 ≤ k i j)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i) (hb : balanced (flow μ k))
    (hv : v ≠ 0) (hm : mode k v r ω) (hω : ω ≠ 0)
    (he : p*ω^2 = k0*r*sigmaPS (flow μ k)) :
    Tight (flow μ k) (xy v) := by
  have hμ (i : ι) := hp.trans_le (hl i)
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  obtain ⟨hw,hd⟩ := spectral hb hm
  refine ⟨hf,hb,by rw [hw]; exact mul_ne_zero hω (V_pos hμ hv).ne',?_⟩
  have hmass : p * allMass (xy v) = V μ v := by
    rw [allMass,mul_sum,V]
    refine sum_congr rfl (fun i _ => ?_)
    rcases (hl i).eq_or_lt with h|h
    · rw [h]
    · have hz := equality_support hk hp hl hb hv hm hω he i h
      simp [xy,hz,norm2]
  rw [hw,hd]
  calc
    _ = V μ v * (p * allMass (xy v)) * ω^2 := by rw [hmass]; ring
    _ = V μ v * allMass (xy v) * (p*ω^2) := by ring
    _ = _ := by rw [he]; ring

/-- Necessity for a connected chain, with one or both jump directions
allowed. No input about the number of states or uniformity of weights. -/
theorem mode_card (hk : ∀ i j, 0 ≤ k i j) (hc : connected k)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i) (hb : balanced (flow μ k))
    (hv : v ≠ 0) (hm : mode k v r ω) (hω : ω ≠ 0)
    (he : p*ω^2 = k0*r*sigmaPS (flow μ k)) :
    Fintype.card ι = 5 ∧ (∀ i, μ i = p) ∧ ∃ q : ℝ, 0 < q ∧ ∀ i, norm2 (xy v i) = q := by
  have h := mode_tight hk hp hl hb hv hm hω he
  have hf : connected (flow μ k) := by
    intro i j
    exact (hc i j).mono fun a b hab => mul_pos (hp.trans_le (hl a)) hab
  obtain ⟨hn,q,hq,hu⟩ := flow_card h hf
  refine ⟨hn,?_,q,hq,hu⟩
  intro i
  rcases (hl i).eq_or_lt with h'|h'
  · exact h'.symm
  · have hz := equality_support hk hp hl hb hv hm hω he i h'
    have hm' := hu i
    simp [xy,hz,norm2] at hm'
    exact absurd hm' hq.ne

end Five.Bridge.Rigid
