import RigGeometry
import RigFlow
open private Five.midpoint_squares from FivePolygon
noncomputable section
namespace Five.Bridge.Rigid
open Finset Real
set_option maxHeartbeats 1800000

private lemma first_step (a : Edge) (l : List Edge) (z : Pt)
    (hd : displacement (a::l) = 0)
    (hb : B (a::l) = 1/5)
    (hm : area (a::l) ^ 2 = B (a::l) * (Q z (a::l) - B (a::l)/4)) :
    norm2 z = norm2 (z+a.1) ∧
    (z.1+z.1+a.1.1)/5 = (2*area (a::l))*a.1.2 ∧
    (z.2+z.2+a.1.2)/5 = -(2*area (a::l))*a.1.1 := by
  let t := B (a::l)
  let r := area (a::l)
  let X := t*(z.1+a.1.1/2)-r*a.1.2
  let Y := t*(z.2+a.1.2/2)+r*a.1.1
  have ht : t = 1/5 := hb
  have h : t^2*(Q z (a::l) - B (a::l)/4 +
      (norm2 z - norm2 (z-displacement (a::l)))/2) -
      2*t*r*(area (a::l) - wedge (displacement (a::l)) z) + r^2 * B (a::l) = 0 := by
    rw [hd,sub_zero,show wedge 0 z = 0 by simp [wedge]]
    dsimp [t,r]
    linarith only [congrArg (fun v : ℝ => B (a::l) * v) hm]
  have hsum : X^2 + Y^2 ≤ 0 := by
    have hu := Five.midpoint_squares l z t r
    have hd' : displacement l = -a.1 := eq_neg_of_add_eq_zero_right hd
    rw [Q, B, area, displacement,hd'] at h
    rw [hd'] at hu
    dsimp only [X,Y]
    simp only [wedge,norm2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_neg,Prod.snd_neg] at hu h ⊢
    linarith only [hu,h]
  have hx : X = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg Y]) (sq_nonneg _))
  have hy : Y = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg X]) (sq_nonneg _))
  dsimp only [X,Y] at hx hy
  rw [ht] at hx hy
  refine ⟨?_,?_,?_⟩
  · simp only [norm2,Prod.fst_add,Prod.snd_add]
    linarith only [congrArg (fun v : ℝ => v*a.1.1) hx,congrArg (fun v : ℝ => v*a.1.2) hy]
  · dsimp [r] at hx
    linarith only [hx]
  · dsimp [r] at hy
    linarith only [hy]

variable {ι : Type*} {z : ι → Pt}

def edges (z : ι → Pt) (t : ℝ) : ι → List ι → List Edge
  | _, [] => []
  | i, j::l => (stretch t (z j-z i),t*len (z i) (z j)) :: edges z t j l

private lemma steps (t : ℝ) (ht : 0 < t) (i : ι) (l : List ι)
    (hc : List.Chain (fun i j => 0 < len (z i) (z j)) i l) :
    let e := edges z t i l
    e.length = l.length ∧
    (∀ a ∈ e, 0 < a.2 ∧ norm2 a.1 = a.2^2) ∧
    displacement e = stretch t (z (finish i l) - z i) ∧
    total e = t * per z i l ∧
    area e = t^2 * (signed z i l - wedge (z i) (z (finish i l))) ∧
    Q (stretch t (z (finish i l))) e =
      t^2 * (mass z l + norm2 (z i) - norm2 (z (finish i l))) := by
  induction l generalizing i with
  | nil =>
    simp [edges,displacement,total,area,Q,finish,per,signed,mass,walk,stretch,wedge,mul_comm]
  | cons j l ih =>
    obtain ⟨hp,hc⟩ := List.chain_cons.mp hc
    obtain ⟨hn,hw,hd,hl,ha,hq⟩ := ih j hc
    have hm : mass z (j::l) = norm2 (z j) + mass z l := by simp [mass]
    have hp' : per z i (j::l) = len (z i) (z j) + per z j l := rfl
    have ha' : signed z i (j::l) = wedge (z i) (z j) + signed z j l := rfl
    let a : Edge := (stretch t (z j-z i), t * len (z i) (z j))
    have hd' : displacement (a :: edges z t j l) = stretch t (z (finish j l)-z i) := by
      rw [displacement,hd]
      ext <;> simp [a,stretch] <;> ring
    simp only [finish,hm,hp',ha',edges]
    refine ⟨by simp [hn],?_,hd',?_,?_,?_⟩
    · rw [List.forall_mem_cons]
      refine ⟨⟨mul_pos ht hp,?_⟩,hw⟩
      dsimp only
      rw [mul_pow,len_sq]
      simp only [stretch,norm2]
      ring
    · rw [total,hl]
      dsimp
      ring
    · rw [area,hd,ha]
      simp only [stretch,wedge,Prod.fst_sub,Prod.snd_sub]
      ring
    · dsimp only [a] at hd'
      rw [Q,hd',hq]
      simp only [stretch,norm2,Prod.fst_sub,Prod.snd_sub]
      ring

variable [Fintype ι] {f : ι → ι → ℝ}

omit [Fintype ι] in
private lemma path_formula (u : ι → ℝ) (s : ℝ)
    (hs : ∀ i j, pos f i j → 0 < len (z i) (z j) ∧ adjust z u i j = s * len (z i) (z j))
    (i : ι) (l : List ι) (hc : List.Chain (pos f) i l) :
    signed z i l + (u (finish i l)-u i) = s * per z i l ∧ 0 ≤ per z i l := by
  induction l generalizing i with
  | nil => simp [signed,per,walk,finish]
  | cons j l ih =>
    obtain ⟨hij,hc⟩ := List.chain_cons.mp hc
    obtain ⟨ha,hb⟩ := ih j hc
    obtain ⟨hp,hv⟩ := hs i j hij
    unfold adjust at hv
    simp only [signed,per,finish,walk] at ha hb ⊢
    constructor
    · linarith only [ha,hv]
    · exact add_nonneg hp.le hb

/-- The local turn equations retain the orientation shared by the entire flow. -/
theorem cycle_info (u : ι → ℝ) (s : ℝ) (hs : s^2 = k0 * allMass z)
    (hstep : ∀ i j, pos f i j → 0 < len (z i) (z j) ∧ adjust z u i j = s * len (z i) (z j))
    (i j : ι) (l : List ι) (hc : List.Chain (pos f) i (j::l)) (hd : finish i (j::l) = i)
    (hn : (j::l).Nodup) :
    (j::l).length = 5 ∧ mass z (j::l) = allMass z ∧
    0 < len (z i) (z j) ∧ norm2 (z i) = norm2 (z j) ∧
    ∃ A : ℝ, |A| = q0 ∧ 0 < s*A ∧
      ((z i).1+(z j).1)/5 = A*((z j).2-(z i).2) ∧
      ((z i).2+(z j).2)/5 = -A*((z j).1-(z i).1) := by
  classical
  have hh := List.chain_cons.mp hc
  have hp := (hstep i j hh.1).1
  have hl : 0 < per z i (j::l) :=
    add_pos_of_pos_of_nonneg hp (path_formula u s hstep j l hh.2).2
  have ha := (path_formula u s hstep i (j::l) hc).1
  rw [hd,sub_self,add_zero] at ha
  have hms : mass z (j::l) = allMass z := by
    apply le_antisymm
    · rw [mass,← List.sum_toFinset _ hn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm2_nn _)
    · have hg := closed_walk z i _ hd
      rw [ha,mul_pow,hs] at hg
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hg (pow_pos hl 2)) kpos
  let t := (per z i (j::l))⁻¹
  have ht : 0 < t := inv_pos.mpr hl
  obtain ⟨hlen,hw,hδ,htot,har,hq⟩ := steps (z := z) t ht i (j::l)
    (hc.imp fun a b hab => (hstep a b hab).1)
  rw [hd,sub_self,show stretch t 0 = 0 by simp [stretch]] at hδ
  rw [hd,show wedge (z i) (z i) = 0 by simp [wedge,mul_comm],sub_zero,ha] at har
  rw [hd,add_sub_cancel_right,hms] at hq
  have he : k0 * Q (stretch t (z i)) (edges z t i (j::l)) ≤ area (edges z t i (j::l)) ^ 2 := by
    rw [hq,har,mul_pow,mul_pow,hs]
    dsimp [t]
    apply le_of_eq
    field_simp
    ring
  obtain ⟨hn5,hb,habs,hm⟩ := normalized_eq _ _ hδ (htot.trans (inv_mul_cancel₀ hl.ne')) hw he
  have hv := first_step (stretch t (z j-z i), t * len (z i) (z j))
    (edges z t j l) (stretch t (z i)) hδ hb hm
  obtain ⟨hne,hx,hy⟩ := hv
  refine ⟨hlen.symm.trans hn5,hms,hp,?_,2*area (edges z t i (j::l)),?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    simp only [norm2,stretch,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hne ⊢
    linarith only [hne]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact habs
  · have hs' : s ≠ 0 := by
      intro h0
      rw [har,h0] at habs
      simp at habs
      linarith [constants.hq.1]
    rw [har]
    linarith only [mul_pos (mul_pos (sq_pos_of_ne_zero hs') (pow_pos ht 2)) hl]
  · apply mul_left_cancel₀ ht.ne'
    simp only [edges,stretch,Prod.fst_sub,Prod.snd_sub] at hx ⊢
    linarith only [hx]
  · apply mul_left_cancel₀ ht.ne'
    simp only [edges,stretch,Prod.fst_sub,Prod.snd_sub] at hy ⊢
    linarith only [hy]

/-- A simple cycle follows strictly positive net currents. Its destinations
are pairwise distinct and the final destination is the starting state. -/
theorem positive_cycle (h : Tight f z) (i j : ι) (l : List ι)
    (hc : List.Chain (pos f) i (j::l)) (hd : finish i (j::l) = i)
    (hn : (j::l).Nodup) :
    (j::l).length = 5 ∧ mass z (j::l) = allMass z ∧
    0 < len (z i) (z j) ∧ norm2 (z i) = norm2 (z j) := by
  obtain ⟨u,s,hs,hstep,_⟩ := tight_steps h
  obtain ⟨a,b,c,d,_⟩ := cycle_info u s hs hstep i j l hc hd hn
  exact ⟨a,b,c,d⟩

end Five.Bridge.Rigid
