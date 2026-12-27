import Markov
import FiveSharp

/-! Explicit five-state witnesses. All rates, flows, eigenmodes and
entropy rates below are the ones used in Five.Bridge.markov. -/
noncomputable section
namespace Five.Bridge.Ring
open Finset Real Filter Topology
set_option maxHeartbeats 1600000

def μ (_ : Fin 5) : ℝ := 1/5
def rates (h : ℝ) (i j : Fin 5) : ℝ :=
  (if j = i+1 then 1+h else 0) + (if j = i-1 then 1 else 0)

def ξ := Complex.exp ((phi : ℂ) * Complex.I)
def wave (i : Fin 5) : ℂ := ξ ^ i.val

private lemma fifth : ξ ^ 5 = 1 := by
  unfold ξ
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  unfold phi
  push_cast
  ring

lemma forward (i : Fin 5) : wave (i+1) = wave i * ξ := by
  have hi : (i+1).val = (i.val+1)%5 := rfl
  rw [wave,hi,wave,← pow_succ]
  by_cases hs : i.val = 4
  · rw [hs]
    change ξ ^ 0 = ξ ^ 5
    rw [pow_zero,fifth]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma backward (i : Fin 5) :
    wave (i-1) = wave i * Complex.exp ((-(phi : ℂ)) * Complex.I) := by
  have h := forward (i-1)
  rw [sub_add_cancel] at h
  rw [h,mul_assoc,ξ,← Complex.exp_add]
  simp

lemma wave_ne : wave ≠ 0 := by
  intro h
  have hu := congrFun h (0 : Fin 5)
  simp [wave] at hu

lemma is_mode (h : ℝ) : mode (rates h) wave (decay h) (freq h) := by
  intro i
  have hg : generator (rates h) wave i =
      (1+(h : ℂ)) * (wave (i+1) - wave i) + (wave (i-1) - wave i) := by
    unfold generator rates
    simp only [Complex.ofReal_add,apply_ite (Complex.ofReal),Complex.ofReal_one,
      Complex.ofReal_zero,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib]
    simp
  rw [hg,forward,backward]
  unfold ξ decay freq
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  push_cast
  ring

private lemma apart (i : Fin 5) : i+1 ≠ i-1 := by
  rw [sub_eq_add_neg]
  exact fun h => (by decide : (1 : Fin 5) ≠ -1) (add_left_cancel h)

private lemma reverse (h : ℝ) (i j : Fin 5) :
    rates h j i = (if j = i-1 then 1+h else 0) + (if j = i+1 then 1 else 0) := by
  have a : i = j+1 ↔ j = i-1 := by rw [eq_sub_iff_add_eq,eq_comm]
  have b : i = j-1 ↔ j = i+1 := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [rates,a,b]

lemma nonneg {h : ℝ} (hh : 0 < h) (i j : Fin 5) : 0 ≤ rates h i j := by
  unfold rates
  split_ifs <;> linarith

lemma bidirectional {h : ℝ} (hh : 0 < h) (i j : Fin 5) :
    0 < rates h i j ↔ 0 < rates h j i := by
  rw [reverse,rates]
  split_ifs <;> constructor <;> intro <;> linarith

lemma irreducible {h : ℝ} (hh : 0 < h) (i j : Fin 5) :
    Relation.ReflTransGen (fun a b => 0 < rates h a b) i j := by
  let step := fun a : Fin 5 => a+1
  have reach (n : ℕ) : Relation.ReflTransGen (fun a b => 0 < rates h a b) i (step^[n] i) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ?_
      simp only [step,rates,if_true,if_neg (apart _)]
      linarith
  have cycle : ∀ a b : Fin 5, ∃ n : Fin 5, step^[n.val] a = b := by
    dsimp [step]
    decide
  obtain ⟨n,hn⟩ := cycle i j
  rw [← hn]
  exact reach n.val

lemma normalized : ∑ i, μ i = 1 := by norm_num [μ]

private lemma sum_pair (h : ℝ) (i : Fin 5) (E : ℝ → ℝ → ℝ) (he : E 0 0 = 0) :
    (∑ j, E (flow μ (rates h) i j) (flow μ (rates h) j i)) =
      E ((1+h)/5) (1/5) + E (1/5) ((1+h)/5) := by
  calc
    _ = ∑ j : Fin 5, ((if j = i+1 then E ((1+h)/5) (1/5) else 0) +
                       (if j = i-1 then E (1/5) ((1+h)/5) else 0)) := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [flow,flow,reverse h i j,rates]
      by_cases hj : j = i+1
      · simp only [hj,if_true,if_neg (apart i),μ,mul_one,zero_add,add_zero,show (1:ℝ)/5*(1+h) = (1+h)/5 by ring]
      by_cases hj' : j = i-1
      · simp only [hj',if_true,if_neg (Ne.symm (apart i)),μ,mul_one,zero_add,add_zero,show (1:ℝ)/5*(1+h) = (1+h)/5 by ring]
      simp [hj,hj',he]
    _ = _ := by simp [sum_add_distrib]

lemma stationary (h : ℝ) : balanced (flow μ (rates h)) := by
  intro i
  have ha := sum_pair h i (fun a _ => a) rfl
  have hb := sum_pair h i (fun _ b => b) rfl
  dsimp only at ha hb
  rw [ha,hb,add_comm]

lemma ps_eq {h : ℝ} (hh : 0 < h) : sigmaPS (flow μ (rates h)) = pseudo h := by
  unfold sigmaPS
  simp only [sum_pair h _ eps (by simp [eps]),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ha : 0 < 2+h := by linarith
  have hb : 0 < ((1+h)/5 + 1/5) := by linarith
  unfold eps pseudo
  rw [add_comm (1/5 : ℝ) ((1+h)/5)]
  field_simp
  ring

lemma true_eq {h : ℝ} (hh : 0 < h) : sigma (flow μ (rates h)) = entropy h := by
  unfold sigma
  simp only [sum_pair h _ ent (by simp [ent]),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold ent entropy
  have hm : (1/5 : ℝ) / ((1+h)/5) = (1+h)⁻¹ := by field_simp
  have hp : ((1+h)/5) / (1/5) = 1+h := by ring
  rw [hm,hp,Real.log_inv]
  push_cast
  ring

lemma freq_pos {h : ℝ} (hh : 0 < h) : 0 < freq h := by
  apply mul_pos hh
  unfold phi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem attained {h : ℝ} (hh : 0 < h) :
    0 < decay h ∧ (1/5)*freq h^2 = k0 * decay h * sigmaPS (flow μ (rates h)) ∧
      k0 * decay h * sigmaPS (flow μ (rates h)) < k0 * decay h * sigma (flow μ (rates h)) := by
  have hu := markov (nonneg hh) (bidirectional hh) (show (0 : ℝ) < 1/5 by norm_num)
    (show ∀ i, 1/5 ≤ μ i from fun i => le_rfl) (stationary h)
    wave_ne (is_mode h) (freq_pos hh).ne'
  refine ⟨hu.1,?_,hu.2.2⟩
  rw [ps_eq hh,ring_pseudo hh]

theorem sharp_limit :
    Tendsto (fun h : ℝ => ((1/5)*freq h^2)/(decay h * sigma (flow μ (rates h))))
      (𝓝[>] (0 : ℝ)) (𝓝 k0) := by
  apply ring_limit.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [true_eq (show 0 < h from hh)]

/-- Every smaller proposed universal constant is violated on a member of
the above family. The witness has both directions strictly positive. -/
theorem lower_obstruction {c : ℝ} (hc : c < k0) :
    ∃ h : ℝ, 0 < h ∧ c * decay h * sigma (flow μ (rates h)) < (1/5)*freq h^2 := by
  have hlim := sharp_limit.eventually (lt_mem_nhds hc)
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hu⟩ := (hp.and hlim).exists
  have hs : 0 < sigma (flow μ (rates h)) := by
    rw [true_eq hh,entropy]
    exact mul_pos hh (Real.log_pos (by linarith))
  refine ⟨h,hh,?_⟩
  rw [mul_assoc]
  exact (lt_div_iff₀ (mul_pos (attained hh).1 hs)).mp hu

end Five.Bridge.Ring
