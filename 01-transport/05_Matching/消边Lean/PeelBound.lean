import PeelNet
import PeelRank

/-! A variant with a linear number of batches. We discard edges incident to
high vertices after the first phase and charge their weight by vertex capacity. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {s t : Finset E} {n r d : ℕ}

omit [DecidableEq E] in
theorem high_count (h : s.card ≤ (verts G s).card + r) :
    (high G s).card ≤ 2 * (Low G s).card + 3*r := by
  have h4 : 4 * (high G s).card ≤ ∑ v ∈ high G s, (star G s v).card := by
    calc
      4 * (high G s).card = ∑ _ ∈ high G s, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ hv => (mem_filter.mp hv).2
  have := high_cost G h
  omega

theorem spoiled_mass (hs : Feas G s) (h : s.card ≤ (verts G s).card + r) :
    ∑ e ∈ spoil G s, G.z e ≤ 2 * ((Low G s).card : ℚ) + 3*r := by
  calc
    ∑ e ∈ spoil G s, G.z e ≤ ∑ v ∈ high G s, ∑ e ∈ star G s v, G.z e := union_mass _ _ _
    _ ≤ ∑ _ ∈ high G s, (1 : ℚ) := sum_le_sum fun v _ => hs v
    _ = ((high G s).card : ℚ) := by simp
    _ ≤ _ := by exact_mod_cast high_count h

omit [DecidableEq E] in
theorem mass_card (hs : Feas G s) (h : t ⊆ s) : ∑ e ∈ t, G.z e ≤ (t.card : ℚ) := by
  calc
    ∑ e ∈ t, G.z e ≤ ∑ _ ∈ t, (1 : ℚ) := sum_le_sum fun _ he => hs.one (h he)
    _ = _ := by simp

omit [DecidableEq V] in
theorem union_le (G : Model E V) (a b : Finset E) :
    ∑ e ∈ a ∪ b, G.z e ≤ ∑ e ∈ a, G.z e + ∑ e ∈ b, G.z e := by
  have h := sum_union_inter (s₁ := a) (s₂ := b) (f := G.z)
  have hp : 0 ≤ ∑ e ∈ a ∩ b, G.z e := sum_nonneg fun e _ => G.pos e
  linarith

theorem costs {c : Finset E} (hs : Feas G s) (hd : 2 ≤ d) (hc : c ⊆ s)
    (h0 : s.card ≤ 3*n+r) (h1 : t.card ≤ (verts G t).card + r) (ht : t ⊆ s)
    (hl : d * (Low G t).card ≤ 3*n+r) (h2 : (d+1)*c.card ≤ 3*n+r) :
    (d : ℚ) * ∑ e ∈ s \ (trim G s d \ (spoil G t ∪ c)), G.z e ≤ 12*n + 5*d*r := by
  have hsub : s \ (trim G s d \ (spoil G t ∪ c)) ⊆ (s \ trim G s d) ∪ (spoil G t ∪ c) := by
    intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    by_cases hem : e ∈ trim G s d
    · exact mem_union_right _ (by by_contra hn; exact hne (mem_sdiff.mpr ⟨hem,hn⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hem⟩)
  have hml := (sum_mon (G := G) hsub).trans (union_le G _ _)
  have htr := trim_loss G s d
  have hhi := spoiled_mass (hs.sub ht) h1
  have hcn := mass_card hs hc
  have hmix := union_le G (spoil G t) c
  have h0' : (s.card : ℚ) ≤ 3*n+r := by exact_mod_cast h0
  have hl' : (d : ℚ) * (Low G t).card ≤ 3*n+r := by exact_mod_cast hl
  have h2' : (d : ℚ) * c.card ≤ 3*n+r := by
    exact_mod_cast (le_trans (Nat.mul_le_mul_right c.card (Nat.le_succ d)) h2)
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hdn : (0 : ℚ) ≤ d := by positivity
  linarith [mul_le_mul_of_nonneg_left hml hdn, mul_le_mul_of_nonneg_left hmix hdn,
    mul_le_mul_of_nonneg_left hhi hdn, mul_le_mul_of_nonneg_left hcn hdn,
    mul_le_mul_of_nonneg_right hd' (show (0 : ℚ) ≤ r by positivity)]

def Layered (G : Model E V) (s : Finset E) (n r d : ℕ) : Prop :=
  ∃ a ⊆ s, ∃ core, ∃ k ≤ 7*d,
    OrderOK G k a core ∧ SmallCore G core d ∧
    (∀ v, (star G a v).card ≤ d) ∧
    (d : ℚ) * ∑ e ∈ s \ a, G.z e ≤ 12*n + 5*d*r

/-- The whole bounded-batch decomposition, assuming the sparse support estimates. -/
theorem layered (hs : Feas G s) (hsp : Sparse G s n r) (hd : 2 ≤ d) :
    Layered G s n r d := by
  have htr := trim_sub G s d
  have hN := (card_le_card htr).trans hsp.1
  obtain ⟨k,hk,t,ho,hl⟩ := stop (hs.sub htr) (show 0 < d by omega) hN
  have hts := Subset.trans ho.sub htr
  have hcs := Subset.trans (clean_sub G t) hts
  obtain ⟨c,hc,hnum,hcore⟩ := residual_core (clean_degree G t) d
  have hcnt := hnum.trans ((card_le_card hcs).trans hsp.1)
  have hcost := costs hs hd (Subset.trans hc hcs) hsp.1 (hsp.2 t hts) hts hl hcnt
  let b := spoil G t ∪ c
  have hb : t \ b = clean G t \ c := by
    ext e
    simp [b, clean, and_assoc]
  have hfront := ho.discard b
  rw [hb] at hfront
  have htail := run_ok (hs.sub (Subset.trans (show clean G t \ c ⊆ clean G t from sdiff_subset)
    hcs)) (4*d)
  refine ⟨trim G s d \ b,Subset.trans sdiff_subset htr,_,k+4*d,by omega,
    hfront.append htail,hcore,?_,hcost⟩
  intro v
  exact (card_le_card (star_mon G sdiff_subset v)).trans (trim_degree G hs d v)

/-- A full-rank certificate at tight vertices suffices. -/
theorem from_rank {w : Fin r → E → ℚ} {t : Finset V} (hs : Feas G s)
    (h : Full G w s t) (ht : ∀ v ∈ t, ∑ e ∈ star G s v, G.z e = 1)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) :
    Layered G s rows.card r d :=
  layered hs (support_sparse h ht (row_cover hs rows hr)) hd

end Peel
