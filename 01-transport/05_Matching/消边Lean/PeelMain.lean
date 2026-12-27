import PeelBound
import PeelSlack

/-! From any feasible rational fractional matching and r prescribed statistics,
construct the data needed before rounding the small connected components. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V] {r d n : ℕ}
variable {G : Model E V} {s : Finset E}

/-- Compression does not presuppose any rank or sparsity bound. -/
theorem compress (hs : Feas G s) (w : Fin r → E → ℚ)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) :
    ∃ H : Model E V, H.pts = G.pts ∧ ∃ b ⊆ s,
      Feas H b ∧ Sparse H b rows.card r ∧
      ∀ j, ∑ e ∈ b, H.z e * w j e = ∑ e ∈ s, G.z e * w j e := by
  let t := verts G s
  obtain ⟨u,hu,y,hy,he,hli⟩ := basis_compress (aug G w t) _ _ (start_pos hs t)
  have hub := (subset_disjSum.mp hu).1
  let H := rebuild G y hy
  have hcol (v : ↥t) : ∑ e ∈ star H u.toLeft v.val, H.z e +
      (if v.val ∈ u.toRight then y (Sum.inr v.val) else 0) = 1 := by
    have ha := (he (Sum.inl v)).trans (start_vertex G w s t v)
    rw [aug_vertex] at ha
    rw [rebuilt_sum G hy]
    exact ha
  have hfeas : Feas H u.toLeft := by
    intro v
    by_cases hv : v ∈ t
    · have hsl : 0 ≤ if v ∈ u.toRight then y (Sum.inr v) else 0 := by
        split
        · exact hy _ (mem_toRight.mp (by assumption))
        exact le_rfl
      have h := hcol ⟨v,hv⟩
      change (∑ e ∈ star H u.toLeft v, H.z e) +
        (if v ∈ u.toRight then y (Sum.inr v) else 0) = 1 at h
      linarith
    have hem : star H u.toLeft v = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e hm
      obtain ⟨he,hve⟩ := mem_star.mp hm
      exact hv (mem_biUnion.mpr ⟨e,hub he,hve⟩)
    simp [hem]
  have htight (v : V) (hv : v ∈ t \ u.toRight) : ∑ e ∈ star H u.toLeft v, H.z e = 1 := by
    obtain ⟨hv,hne⟩ := mem_sdiff.mp hv
    simpa [hne] using hcol ⟨v,hv⟩
  have hm := row_cover hfeas rows (fun e he => hr e (hub he))
  have htc := tight_count H _ _ htight
  have hct : (t \ u.toRight).card ≤ 3 * rows.card := by
    have hq : ((t \ u.toRight).card : ℚ) ≤ 3 * rows.card := by linarith
    exact_mod_cast hq
  obtain ⟨hfull,hcount⟩ := aug_rank w hli
  refine ⟨H,rfl,u.toLeft,hub,hfeas,⟨hcount.trans (Nat.add_le_add_right hct r),?_⟩,?_⟩
  · intro b hb
    exact (hfull.restrict hb).localize.count
  intro j
  have hw := he (Sum.inr j)
  rw [aug_stat,aug_stat,toLeft_disjSum] at hw
  exact (rebuilt_stat w G hy j).trans hw

/-- No sign requirement on the r moments in this structural statement. -/
theorem decompose (hs : Feas G s) (w : Fin r → E → ℚ)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) :
    ∃ H : Model E V, H.pts = G.pts ∧ ∃ b ⊆ s, Feas H b ∧ Sparse H b rows.card r ∧
      (∀ j, ∑ e ∈ b, H.z e * w j e = ∑ e ∈ s, G.z e * w j e) ∧ Layered H b rows.card r d := by
  obtain ⟨H,hH,b,hb,hfeas,hsp,hstat⟩ := compress hs w rows hr
  exact ⟨H,hH,b,hb,hfeas,hsp,hstat,layered hfeas hsp hd⟩

omit [DecidableEq V] in
theorem moment_loss {H : Model E V} {a b : Finset E} (hab : a ⊆ b)
    (hl : (d : ℚ) * ∑ e ∈ b \ a, H.z e ≤ 12*n + 5*d*r)
    {w : E → ℚ} {M : ℚ} (hM : 0 ≤ M) (hw : ∀ e ∈ b, 0 ≤ w e ∧ w e ≤ M) :
    0 ≤ (∑ e ∈ b, H.z e * w e) - ∑ e ∈ a, H.z e * w e ∧
    (d : ℚ) * ((∑ e ∈ b, H.z e * w e) - ∑ e ∈ a, H.z e * w e) ≤ (12*n + 5*d*r)*M := by
  have hp := sum_sdiff (f := fun e => H.z e * w e) hab
  rw [← hp,add_sub_cancel_right]
  constructor
  · exact sum_nonneg fun e he => mul_nonneg (H.pos e) (hw e (mem_sdiff.mp he).1).1
  have hsum : ∑ e ∈ b \ a, H.z e * w e ≤ ∑ e ∈ b \ a, H.z e * M :=
    sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hw e (mem_sdiff.mp he).1).2 (H.pos e)
  rw [← sum_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl hM)

/-- Explicit final statement. The loss is measured against the input, not the
compressed vector. There is one common retained set for every statistic. -/
theorem structural (hs : Feas G s) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) :
    ∃ H : Model E V, H.pts = G.pts ∧ ∃ a ⊆ s, Feas H a ∧
      (∀ v, (star H a v).card ≤ d) ∧
      (∃ core, ∃ k ≤ 7*d, OrderOK H k a core ∧ SmallCore H core d) ∧
      ∀ j, let loss := (∑ e ∈ s, G.z e * w j e) - ∑ e ∈ a, H.z e * w j e
           0 ≤ loss ∧ (d : ℚ) * loss ≤ (12*rows.card + 5*d*r) * M j := by
  obtain ⟨H,hH,b,hb,hfeas,_,hstat,a,ha,core,k,hk,ho,hc,hdeg,hl⟩ :=
    decompose hs w rows hr hd
  refine ⟨H,hH,a,Subset.trans ha hb,hfeas.sub ha,hdeg,⟨core,k,hk,ho,hc⟩,?_⟩
  intro j
  dsimp only
  rw [← hstat j]
  exact moment_loss ha hl (hw j).1 (fun e he => (hw j).2 e (hb he))

end Peel
