import Swing.Pairs

/-! Add a fast physical branch to one side of an indistinguishable pair,
then rescale both networks. A common observation saturates one side of
the relative and additive uncertainty boxes. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle

variable {n : ℕ} {h e d c : ℝ}

def enlarge (h e d : ℝ) := (1-e)*(1+h)-d

theorem enlarge_pos (hh : h ∈ Ioo (0:ℝ) (1/2)) (he : e < 1) (hs : e+d ≤ 1) :
    0 < enlarge h e d := by
  unfold enlarge
  linarith only [mul_pos (sub_pos.mpr he) hh.1,hs]

theorem overlap_bound {r s a b : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 < a)
    (hb : 0 < b) (he : 0 ≤ e) (hd : 0 ≤ d) (h1 : (1-e)*r ≤ (1+e)*s + d*(a+b))
    (h2 : (1-e)*s ≤ (1+e)*r + d*(a+b)) :
    ∃ v, |v-r| ≤ e*r+d*a ∧ |v-s| ≤ e*s+d*b := by
  let p := r-(e*r+d*a)
  let q := s-(e*s+d*b)
  have hp : p ≤ r+(e*r+d*a) := by unfold p; linarith [mul_nonneg he hr,mul_nonneg hd ha.le]
  have hq : q ≤ s+(e*s+d*b) := by unfold q; linarith [mul_nonneg he hs,mul_nonneg hd hb.le]
  have h3 : max p q ≤ r+(e*r+d*a) := max_le hp (by unfold q; linarith only [h2])
  have h4 : max p q ≤ s+(e*s+d*b) := max_le (by unfold p; linarith only [h1]) hq
  have h5 := le_max_left p q
  have h6 := le_max_right p q
  refine ⟨max p q,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  all_goals unfold p q at *; linarith only [h3,h4,h5,h6]

set_option maxHeartbeats 800000 in
theorem distort {A B : Net} (hc : 1 < c) (ha : amplitude A = (c+1)/2)
    (hb : amplitude B = (c-1)/2) (hr : ∀ k < n, reading A k = reading B k)
    (hh : h ∈ Ioo (0:ℝ) (1/2)) (he : e ∈ Ico (0:ℝ) 1) (hd : 0 ≤ d) (ht : e+d ≤ 1) :
    ∃ U V : Net, ∃ x : Fin n → ℝ, fits n e d x U ∧ fits n e d x V ∧
      amplitude U - amplitude V = enlarge h e d * (1+e*c) + d*(c+e) ∧
      amplitude U + amplitude V = (1-e)*(1+h)*(c+e) := by
  have hu : h ∈ OpenUnit := ⟨hh.1,by linarith [hh.2]⟩
  let z := enlarge h e d
  have hz : 0 < z := enlarge_pos hh he.2 ht
  have hp : 0 < 1-e := sub_pos.mpr he.2
  have hq : 0 < 1+e := by linarith [he.1]
  have hc' : 0 < c+e := by linarith [he.1]
  have hw := mul_nonneg hd hc'.le
  obtain ⟨F,hf,hread⟩ := atom hu hw
  let U := scale ((1+e)*z) A ++ F
  let V := scale ((1-e)*z) B
  have hU : amplitude U = (1+e)*z*((c+1)/2)+d*(c+e) := by
    rw [show U = scale ((1+e)*z) A ++ F from rfl,amplitude_add,
      amplitude_scale A (mul_pos hq hz).le,ha,hf]
  have hV : amplitude V = (1-e)*z*((c-1)/2) := by
    rw [show V = scale ((1-e)*z) B from rfl,amplitude_scale B (mul_pos hp hz).le,hb]
  have hU0 : 0 < amplitude U := by
    rw [hU]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hq hz) (by linarith only [hc])) hw
  have hV0 : 0 < amplitude V := by
    rw [hV]
    exact mul_pos (mul_pos hp hz) (by linarith only [hc])
  have hsum : amplitude U + amplitude V = (1-e)*(1+h)*(c+e) := by
    rw [hU,hV]
    unfold z enlarge
    ring
  have vals (k : Fin n) :
      ∃ v, |v-reading U k| ≤ e*reading U k+d*amplitude U ∧
           |v-reading V k| ≤ e*reading V k+d*amplitude V := by
    have hzU : reading U k = (1+e)*z*reading B k + d*(c+e)*shape k h := by
      rw [show U = scale ((1+e)*z) A ++ F from rfl,reading_add,
        reading_scale A (mul_pos hq hz).le,hread,hr k k.isLt]
    have hzV : reading V k = (1-e)*z*reading B k := by
      rw [show V=scale ((1-e)*z) B from rfl,reading_scale B (mul_pos hp hz).le]
    apply overlap_bound (reading_nonneg U _) (reading_nonneg V _) hU0 hV0 he.1 hd
    · rw [hzU,hzV,hsum]
      linarith only [mul_le_mul_of_nonneg_left (shape_bound hu k) (mul_nonneg hp.le hw)]
    · rw [hzU,hzV]
      have ht' := mul_nonneg hd (add_nonneg hU0.le hV0.le)
      have ht'' := mul_nonneg hq.le (mul_nonneg hw (shape_pos hu k).le)
      have ht''' := mul_nonneg he.1 (mul_nonneg hz.le (reading_nonneg B k))
      linarith only [ht',ht'',ht''']
  choose x hx hy using vals
  refine ⟨U,V,x,⟨hU0,hx⟩,⟨hV0,hy⟩,?_,hsum⟩
  rw [hU,hV]
  unfold z
  ring

end PulseThermal.Swing.Cycle
