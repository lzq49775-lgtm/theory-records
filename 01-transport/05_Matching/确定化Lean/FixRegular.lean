import PeelJoin

/-! Reduction of degree-three cores to unweighted six-coloring. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {G H K : Peel.Model E V} {s : Finset E} {d : ℕ}

def Cubic (G : Peel.Model E V) (s : Finset E) :=
  ∀ v ∈ Peel.verts G s, (Peel.star G s v).card = 3

def Six (G : Peel.Model E V) (s : Finset E) :=
  ∃ c : E → Fin 6, ∀ i, Peel.Matching G (s.filter fun e => c e = i)

def Colorable (G : Peel.Model E V) (s : Finset E) (d : ℕ) :=
  ∀ u ⊆ s, u.card ≤ d → Cubic G u → Six G u

def mix (L J : Peel.Law E) (p : ℚ) : Peel.Law E where
  Ω := L.Ω ⊕ J.Ω
  support := L.support.disjSum J.support
  wt := Sum.elim (fun i => p * L.wt i) (fun i => (1-p)*J.wt i)
  pick := Sum.elim L.pick J.pick

omit [DecidableEq V] in
theorem mix_mass (L J : Peel.Law E) (p : ℚ) (e : E) :
    (mix L J p).mass e = p * L.mass e + (1-p) * J.mass e := by
  simp [Peel.Law.mass,mix,sum_disj_sum,mul_sum,mul_ite]

omit [DecidableEq V] in
theorem mix_half (hG : Peel.HasHalf G s) (hH : Peel.HasHalf H s)
    (hpG : G.pts = K.pts) (hpH : H.pts = K.pts)
    {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ∀ e ∈ s, p * G.z e + (1-p) * H.z e = K.z e) : Peel.HasHalf K s := by
  obtain ⟨L,hL⟩ := hG
  obtain ⟨J,hJ⟩ := hH
  refine ⟨mix L J p,?_,?_,?_,?_,?_⟩
  · rintro (i|j) hi
    · exact mul_nonneg hp (hL.pos _ (inl_mem_disjSum.mp hi))
    exact mul_nonneg (sub_nonneg.mpr hp1) (hJ.pos _ (inr_mem_disjSum.mp hi))
  · simp only [mix,sum_disj_sum,Sum.elim_inl,Sum.elim_inr,← mul_sum,hL.total,hJ.total]
    ring
  · rintro (i|j) hi
    · exact hL.sub _ (inl_mem_disjSum.mp hi)
    exact hJ.sub _ (inr_mem_disjSum.mp hi)
  · rintro (i|j) hi
    · have ht := hL.match_ok _ (inl_mem_disjSum.mp hi)
      unfold Peel.Matching at ht
      rw [hpG] at ht
      exact ht
    have ht := hJ.match_ok _ (inr_mem_disjSum.mp hi)
    unfold Peel.Matching at ht
    rw [hpH] at ht
    exact ht
  · intro e he
    rw [mix_mass,hL.half e he,hJ.half e he,← h e he]
    ring

def uniform (G : Peel.Model E V) : Peel.Model E V where
  pts := G.pts
  rank := G.rank
  inhabited := G.inhabited
  z _ := 1/3
  pos _ := by norm_num

def shades (s : Finset E) (c : E → Fin 6) : Peel.Law E where
  Ω := Fin 6
  support := univ
  wt _ := 1/6
  pick i := s.filter fun e => c e = i

omit [DecidableEq V] in
theorem Six.flat (hc : Six G s) (hz : ∀ e ∈ s, G.z e = 1/3) : Peel.HasHalf G s := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨shades s c,fun _ _ => by change (0 : ℚ) ≤ 1 / 6; norm_num,?_,fun _ _ => filter_subset _ _,
    fun i _ => hc i,?_⟩
  · change (∑ _ : Fin 6, (1/6 : ℚ)) = 1
    norm_num
  intro e he
  rw [hz e he]
  change (∑ i : Fin 6, if e ∈ (s.filter fun f => c f = i) then (1/6 : ℚ) else 0) = _
  norm_num [he]

omit [DecidableEq V] in
theorem Six.uniform_half (hc : Six G s) : Peel.HasHalf (uniform G) s := by
  have hc' : Six (uniform G) s := hc
  exact hc'.flat fun _ _ => rfl

def residual (G : Peel.Model E V) (μ : ℚ) : Peel.Model E V where
  pts := G.pts
  rank := G.rank
  inhabited := G.inhabited
  z e := max 0 ((G.z e - μ) / (1 - 3*μ))
  pos _ := le_max_left _ _

omit [DecidableEq E] [DecidableEq V] in
theorem residual_val {μ : ℚ} {e : E} (hμ : μ < 1/3) (he : μ ≤ G.z e) :
    (residual G μ).z e = (G.z e - μ) / (1 - 3*μ) :=
  max_eq_right (div_nonneg (sub_nonneg.mpr he) (by linarith))

omit [DecidableEq E] in
theorem residual_feas (hc : Cubic G s) (hs : Peel.Feas G s)
    {μ : ℚ} (hμ : μ < 1/3) (hmin : ∀ e ∈ s, μ ≤ G.z e) : Peel.Feas (residual G μ) s := by
  intro v
  change ∑ e ∈ Peel.star G s v, (residual G μ).z e ≤ 1
  by_cases hv : v ∈ Peel.verts G s
  · have he : (∑ e ∈ Peel.star G s v, (residual G μ).z e) =
        ((∑ e ∈ Peel.star G s v, G.z e) - 3*μ) / (1-3*μ) := by
      calc
        _ = ∑ e ∈ Peel.star G s v, (G.z e - μ)*(1 - 3*μ)⁻¹ := by
          refine sum_congr rfl fun e he => ?_
          rw [residual_val hμ (hmin e (Peel.mem_star.mp he).1),div_eq_mul_inv]
        _ = _ := by
          rw [← sum_mul,sum_sub_distrib,sum_const,hc v hv,nsmul_eq_mul,div_eq_mul_inv]
          norm_num
    rw [he,div_le_iff₀ (show 0 < 1-3*μ by linarith)]
    linarith [hs v]
  have hem : Peel.star G s v = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun e he => ?_
    exact hv (mem_biUnion.mpr ⟨e,Peel.mem_star.mp he⟩)
  simp [hem]

omit [DecidableEq E] in
theorem flat_of_min (hc : Cubic G s) (hs : Peel.Feas G s) (hmin : ∀ f ∈ s, 1/3 ≤ G.z f) :
    ∀ e ∈ s, G.z e = 1/3 := by
  intro e he
  apply le_antisymm _ (hmin e he)
  by_contra! h
  obtain ⟨v,hv⟩ := G.inhabited e
  have hd := hc v (mem_biUnion.mpr ⟨e,he,hv⟩)
  have hh : ∑ _ ∈ Peel.star G s v, (1/3 : ℚ) < ∑ f ∈ Peel.star G s v, G.z f :=
    sum_lt_sum (fun f hf => hmin f (Peel.mem_star.mp hf).1) ⟨e,Peel.mem_star.mpr ⟨he,hv⟩,h⟩
  have hp := hh.trans_le (hs v)
  norm_num [hd] at hp

end Fixing
