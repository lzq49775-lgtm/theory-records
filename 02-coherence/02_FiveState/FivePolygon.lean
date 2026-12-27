import FiveGeometry
import Mathlib.Algebra.BigOperators.Fin

/-! A normalized polygon is represented by a list of edge vectors and their positive
lengths. The terminal vertex is z. Each preceding vertex is z minus a tail displacement. -/
noncomputable section
namespace Five
open Finset Real
set_option maxHeartbeats 1800000

def B : List Edge → ℝ
  | [] => 0
  | e::l => norm2 e.1 + B l

def Q (z : Pt) : List Edge → ℝ
  | [] => 0
  | e::l => norm2 (z - displacement (e::l)) + Q z l

private theorem midpoint_squares (l : List Edge) (z : Pt) (t a : ℝ) :
    0 ≤ t^2*(Q z l - B l/4 + (norm2 z - norm2 (z-displacement l))/2) -
      2*t*a*(area l - wedge (displacement l) z) + a^2 * B l := by
  induction l with
  | nil => simp [B,Q,displacement,area,wedge]
  | cons e l ih =>
    let m₁ := z.1 - (displacement l).1 - e.1.1/2
    let m₂ := z.2 - (displacement l).2 - e.1.2/2
    have hs := add_nonneg (sq_nonneg (t*m₁ - a*e.1.2)) (sq_nonneg (t*m₂ + a*e.1.1))
    rw [Q, B, area, displacement]
    dsimp [m₁,m₂] at hs
    simp only [wedge,norm2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at ih ⊢
    linarith only [ih, hs]

theorem midpoint (l : List Edge) (z : Pt) (hz : displacement l = 0) (hb : 0 < B l) :
    |area l|^2 ≤ B l*(Q z l - B l/4) := by
  have h := midpoint_squares l z (B l) (area l)
  rw [hz,sub_zero,show wedge 0 z = 0 by simp [wedge]] at h
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

private theorem sums (l : List Edge) (hw : ∀ e ∈ l, norm2 e.1 = e.2^2) :
    (l.map (fun e => e.2)).sum = total l ∧
    (l.map (fun e => e.2^2)).sum = B l ∧
    (l.map (fun e => e.2^2 * cotW e.2)).sum = score l := by
  induction l with
  | nil => simp [total,B,score]
  | cons e l ih =>
    obtain ⟨h1,h2,h3⟩ := ih fun x hx => hw x (by simp [hx])
    simp [total,B,score,h1,h2,h3,hw e (by simp)]
    ring

private theorem sum_get (l : List Edge) (f : Edge → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

private theorem B_nonneg (l : List Edge) : 0 ≤ B l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [B]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ih

private def dot (u v : Pt) := u.1*v.1 + u.2*v.2

private theorem projections (e : Edge) (he : 0 < e.2 ∧ norm2 e.1 = e.2^2)
    (l : List Edge) (hw : ∀ v ∈ l, 0 < v.2 ∧ norm2 v.1 = v.2^2) :
    0 ≤ dot e.1 (displacement l) + e.2*total l ∧
    (e ∈ l → 2*e.2^2 ≤ dot e.1 (displacement l) + e.2*total l) := by
  induction l with
  | nil => simp [dot,displacement,total]
  | cons v l ih =>
    obtain ⟨hv,hs⟩ := hw v (by simp)
    obtain ⟨hp,hq⟩ := ih fun x hx => hw x (by simp [hx])
    have hsq : (dot e.1 v.1)^2 + (wedge e.1 v.1)^2 = (e.2*v.2)^2 := by
      rw [mul_pow, ← he.2, ← hs]
      unfold dot wedge norm2
      ring
    have hadd : 0 ≤ dot e.1 v.1 + e.2*v.2 := by
      nlinarith only [hsq,sq_nonneg (wedge e.1 v.1),mul_pos he.1 hv]
    have hd : dot e.1 (v.1 + displacement l) =
        dot e.1 v.1 + dot e.1 (displacement l) := by
      simp only [dot,Prod.fst_add,Prod.snd_add]
      ring
    rw [displacement,total,hd]
    refine ⟨by linarith only [hp,hadd],?_⟩
    intro h
    rcases List.mem_cons.mp h with h|h
    · subst v
      have hd' : dot e.1 e.1 = e.2^2 := by
        rw [← he.2]
        unfold dot norm2
        ring
      linarith only [hp,hd']
    · linarith only [hq h,hadd]

/-- The sharp geometric upper bound, for perimeter one. No simplicity or convexity
assumption occurs. Closure also supplies the maximum allowed edge length. -/
theorem polygon (l : List Edge) (z : Pt) (hz : displacement l = 0) (h1 : total l = 1)
    (hw : ∀ e ∈ l, 0 < e.2 ∧ norm2 e.1 = e.2^2) :
    |area l|^2 ≤ ((3 + √5)/40) * Q z l := by
  have cap (e : Edge) (h : e ∈ l) : e.2 ≤ 1/2 := by
    have hs := (projections e (hw e h) l hw).2 h
    rw [hz,h1,show dot e.1 0 = 0 by simp [dot]] at hs
    apply le_of_mul_le_mul_left _ (hw e h).1
    linarith only [hs]
  have ha := closed_chain l (fun e he => (hw e he).1) h1 hz
  have hb : 0 < B l := by
    cases l with
    | nil => simp [total] at h1
    | cons e l =>
      rw [B,(hw e (by simp)).2]
      exact add_pos_of_pos_of_nonneg (pow_pos (hw e (by simp)).1 2) (B_nonneg l)
  let w : Fin l.length → ℝ := fun i => (l.get i).2
  have hm (i : Fin l.length) := hw (l.get i) (List.get_mem l i)
  obtain ⟨ht,hs,hc⟩ := sums l fun e he => (hw e he).2
  have ht' := (sum_get l (fun e => e.2)).trans (ht.trans h1)
  have hs' := (sum_get l (fun e => e.2^2)).trans hs
  have hc' := (sum_get l (fun e => e.2^2 * cotW e.2)).trans hc
  have hk := length_bound univ w
    (fun i _ => ⟨(hm i).1.le,cap (l.get i) (List.get_mem l i)⟩) ht' hs'
    (show 0 ≤ 2*|area l| by positivity) (ha.trans_eq hc'.symm)
  have hk0 : 0 < k0 := by unfold k0; positivity
  have hu := unscale (L := 1) (A := |area l|) (Q := Q z l)
    hk0 (by norm_num) hb (by ring) (by simpa using midpoint l z hz hb) hk
  simpa only [one_pow,mul_one,k0] using hu

#print axioms polygon
end Five
