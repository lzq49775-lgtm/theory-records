import PeelCore

/-! Incidence counts and the two types of truncation. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable (G : Model E V)

def trim (s : Finset E) (d : ℕ) := s.filter fun e => 1 ≤ (d : ℚ) * G.z e
def high (s : Finset E) := (verts G s).filter fun v => 4 ≤ (star G s v).card
def spoil (s : Finset E) := (high G s).biUnion (star G s)
def clean (s : Finset E) := s \ spoil G s

omit [DecidableEq E] in
theorem incidence {M : Type} [AddCommMonoid M] (s : Finset E) (t : Finset V) (f : E → M) :
    ∑ v ∈ t, ∑ e ∈ star G s v, f e =
    ∑ e ∈ s, (t.filter fun v => v ∈ G.pts e).card • f e := by
  simp only [star, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const]

omit [DecidableEq E] in
theorem incidence_count (s : Finset E) :
    ∑ v ∈ verts G s, (star G s v).card ≤ 3 * s.card := by
  have h := incidence G s (verts G s) (fun _ => (1 : ℕ))
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [h,mul_comm]
  simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul s
    (fun e => ((verts G s).filter fun v => v ∈ G.pts e).card) 3
    (fun e _ => (card_le_card (show ((verts G s).filter fun v => v ∈ G.pts e) ⊆ G.pts e
      from fun _ hv => (mem_filter.mp hv).2)).trans (G.rank e))

omit [DecidableEq E] in
theorem tight_count (s : Finset E) (t : Finset V)
    (ht : ∀ v ∈ t, ∑ e ∈ star G s v, G.z e = 1) :
    (t.card : ℚ) ≤ 3 * ∑ e ∈ s, G.z e := by
  calc
    (t.card : ℚ) = ∑ _ ∈ t, (1 : ℚ) := by simp
    _ = ∑ v ∈ t, ∑ e ∈ star G s v, G.z e := sum_congr rfl fun v hv => (ht v hv).symm
    _ ≤ _ := by
      rw [incidence, mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [nsmul_eq_mul]
      have h := (card_le_card (show (t.filter fun v => v ∈ G.pts e) ⊆ G.pts e
        from fun _ hv => (mem_filter.mp hv).2)).trans (G.rank e)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (G.pos e)

omit [DecidableEq E] [DecidableEq V] in
theorem trim_sub (s : Finset E) (d : ℕ) : trim G s d ⊆ s := filter_subset _ _

omit [DecidableEq V] in
theorem trim_loss (s : Finset E) (d : ℕ) :
    (d : ℚ) * ∑ e ∈ s \ trim G s d, G.z e ≤ s.card := by
  rw [mul_sum]
  have h : ∑ e ∈ s \ trim G s d, (d : ℚ) * G.z e ≤ ∑ _ ∈ s \ trim G s d, (1 : ℚ) := by
    refine sum_le_sum fun e he => le_of_not_ge ?_
    intro h
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (by exact_mod_cast (card_le_card (sdiff_subset (s := s) (t := trim G s d))))

omit [DecidableEq E] in
theorem trim_degree {s : Finset E} (hs : Feas G s) (d : ℕ) (v : V) :
    (star G (trim G s d) v).card ≤ d := by
  let u := star G (trim G s d) v
  have h : (u.card : ℚ) ≤ (d : ℚ) := by
    calc
      (u.card : ℚ) = ∑ _ ∈ u, (1 : ℚ) := by simp
      _ ≤ ∑ e ∈ u, (d : ℚ) * G.z e := by
        refine sum_le_sum fun e he => ?_
        exact (mem_filter.mp (mem_star.mp he).1).2
      _ ≤ _ := by
        rw [← mul_sum]
        simpa using mul_le_mul_of_nonneg_left (hs.sub (trim_sub G s d) v)
          (show (0 : ℚ) ≤ d by positivity)
  exact_mod_cast h

/- A degree-four or higher vertex costs its full degree, even before deduplication. -/
omit [DecidableEq E] in
theorem high_cost {s : Finset E} {r : ℕ} (hs : s.card ≤ (verts G s).card + r) :
    ∑ v ∈ high G s, (star G s v).card ≤ 8 * (Low G s).card + 12 * r := by
  let a (v : V) := (star G s v).card
  have hpoint (v : V) (hv : v ∈ verts G s) :
      (if 4 ≤ a v then a v else 0) + 12 ≤ 4 * a v + (if a v ≤ 2 then 8 else 0) := by
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    have hp : 0 < a v := card_pos.mpr ⟨e,mem_star.mpr ⟨he,hv⟩⟩
    split_ifs <;> omega
  have h := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id] at h
  change (∑ v ∈ high G s, (star G s v).card) + _ ≤ 4 * (∑ v ∈ verts G s, (star G s v).card)
    + (Low G s).card * 8 at h
  have := incidence_count G s
  omega

theorem spoil_cost {s : Finset E} {r : ℕ} (hs : s.card ≤ (verts G s).card + r) :
    (spoil G s).card ≤ 8 * (Low G s).card + 12 * r :=
  card_biUnion_le.trans (high_cost G hs)

theorem clean_sub (s : Finset E) : clean G s ⊆ s := sdiff_subset

theorem clean_degree (s : Finset E) (v : V) : (star G (clean G s) v).card ≤ 3 := by
  by_contra! h
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star G (clean G s) v).card by omega)
  obtain ⟨he,hv⟩ := mem_star.mp he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have hdeg : 4 ≤ (star G s v).card :=
    le_trans h (card_le_card (star_mon G (clean_sub G s) v))
  apply hn
  exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,hv⟩,hdeg⟩,mem_star.mpr ⟨he,hv⟩⟩

end Peel
