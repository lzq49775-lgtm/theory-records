import FixRegular
import PeelColor

/-! The rational half-marginal lemma under the cubic six-coloring premise. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {G H : Peel.Model E V} {s a : Finset E} {d : ℕ} {e : E}

omit [DecidableEq V] in
theorem restore_zero (hz : G.z e = 0) (h : Peel.HasHalf G (s.erase e)) :
    Peel.HasHalf G s := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,hL.pos,hL.total,fun i hi => Subset.trans (hL.sub i hi) (erase_subset _ _),
    hL.match_ok,?_⟩
  intro f hf
  by_cases hfe : f = e
  · subst f
    rw [hz,zero_div]
    refine sum_eq_zero fun i hi => if_neg ?_
    intro hh
    exact (mem_erase.mp (hL.sub i hi hh)).1 rfl
  exact hL.half f (mem_erase.mpr ⟨hfe,hf⟩)

omit [DecidableEq E] in
theorem transfer_cubic (hp : H.pts = G.pts) (hc : Cubic H s) : Cubic G s := by
  unfold Cubic Peel.verts Peel.star at *
  rwa [hp] at hc

omit [DecidableEq E] [DecidableEq V] in
theorem transfer_six (hp : H.pts = G.pts) (hc : Six G s) : Six H s := by
  unfold Six Peel.Matching at *
  rwa [hp]

omit [DecidableEq E] in
theorem Colorable.sub (h : Colorable G s d) (ha : a ⊆ s) (hp : H.pts = G.pts) :
    Colorable H a d := by
  intro u hu huc hcu
  exact transfer_six hp (h u (Subset.trans hu ha) huc (transfer_cubic hp hcu))

theorem core_half (hdeg : Peel.Degree G s 3) (hs : Peel.Feas G s)
    (hcard : s.card ≤ d) (hcolor : Colorable G s d) : Peel.HasHalf G s := by
  induction s using Finset.strongInductionOn generalizing G with
  | _ s ih =>
    have smaller (e : E) (he : e ∈ s) (H : Peel.Model E V) (hp : H.pts = G.pts)
        (hf : Peel.Feas H s) : Peel.HasHalf H (s.erase e) := by
      have hd : Peel.Degree H s 3 := by
        unfold Peel.Degree Peel.star at *
        rwa [hp]
      exact ih _ (erase_ssubset he) (hd.sub (erase_subset _ _)) (hf.sub (erase_subset _ _))
        ((card_le_card (erase_subset _ _)).trans hcard) (hcolor.sub (erase_subset _ _) hp)
    by_cases hc : Cubic G s
    · have hsix := hcolor s Subset.rfl hcard hc
      by_cases hmin : ∀ e ∈ s, 1/3 ≤ G.z e
      · exact hsix.flat (flat_of_min hc hs hmin)
      push_neg at hmin
      obtain ⟨f,hf,hf'⟩ := hmin
      obtain ⟨e,he,hle⟩ := exists_min_image s G.z ⟨f,hf⟩
      let μ := G.z e
      have hμ : μ < 1/3 := (hle f hf).trans_lt hf'
      have hμ0 : 0 ≤ μ := G.pos e
      have hres := residual_feas hc hs hμ hle
      have hz : (residual G μ).z e = 0 := by rw [residual_val hμ le_rfl,sub_self,zero_div]
      have hrest := restore_zero hz (smaller e he (residual G μ) rfl hres)
      refine mix_half hsix.uniform_half hrest rfl rfl (p := 3*μ) (by positivity) (by linarith) ?_
      intro g hg
      rw [residual_val hμ (hle g hg),mul_div_cancel₀ _ (by linarith : (1:ℚ)-3*μ ≠ 0)]
      change 3*μ*(1/3) + (G.z g-μ) = G.z g
      ring
    unfold Cubic at hc
    push_neg at hc
    obtain ⟨v,hv,hn⟩ := hc
    obtain ⟨f,hf,hvf⟩ := mem_biUnion.mp hv
    have h2 : (Peel.star G s v).card ≤ 2 := by have := hdeg v; omega
    obtain ⟨e,he,hmax⟩ := exists_max_image (Peel.star G s v) G.z ⟨f,Peel.mem_star.mpr ⟨hf,hvf⟩⟩
    obtain ⟨he,hve⟩ := Peel.mem_star.mp he
    have hm := Peel.closed_mass hs he ⟨v,hve,h2,hmax⟩
    obtain ⟨L,hL⟩ := smaller e he G rfl hs
    obtain ⟨_,_,_,hnew⟩ := hL.extend (erase_subset _ _) he (not_mem_erase _ _) hm
    rw [insert_erase he] at hnew
    exact ⟨_,hnew⟩

end Fixing
