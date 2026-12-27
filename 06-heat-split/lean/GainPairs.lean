import GainPhysical
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Gain
open HeatSplit Bridge

def anyBound (n : ℝ) := (Real.sqrt (4+18*sigma*n)-2)/9
def innerBound (n : ℝ) := (32*(kappa*n+1)/27) ^ ((3:ℝ)⁻¹)

variable {n c : ℝ}

theorem any_spec (hn : 2 ≤ n) :
    0 < anyBound n ∧ 9*(anyBound n)^2+4*anyBound n = 2*sigma*n := by
  have hp := sigma_pos
  have hn0 : 0 < n := by linarith
  have he := Real.sq_sqrt (show 0 ≤ 4+18*sigma*n by positivity)
  unfold anyBound
  exact ⟨by nlinarith [Real.sqrt_nonneg (4+18*sigma*n),mul_pos hp hn0],by linarith⟩

theorem inner_spec (hn : 2 ≤ n) :
    0 < innerBound n ∧ 27*(innerBound n)^3 = 32*(kappa*n+1) := by
  have hp := kappa_pos
  have hn0 : 0 < n := by linarith
  have he := Real.rpow_inv_natCast_pow (show 0 ≤ 32*(kappa*n+1)/27 by positivity)
    (show (3:ℕ) ≠ 0 by decide)
  norm_num at he
  unfold innerBound
  exact ⟨by positivity, by linarith only [he]⟩

/-- The two inequalities (5), (7) and the nominal marginal suffice for (8). -/
theorem pair_any (hn : 2 ≤ n) {d r D R : ℝ} (hd : 2 ≤ n*d)
    (hD : 9 ≤ 2*n*D) (hr : r^2 ≤ 4*sigma*R) :
    r-d ≤ anyBound n*(D+R) := by
  obtain ⟨hp,he⟩ := any_spec hn
  have hs := sigma_pos
  let M := anyBound n
  have h1 : M*r ≤ M^2*R+sigma := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [sq_nonneg (M*r-2*sigma),mul_le_mul_of_nonneg_left hr (sq_nonneg M)]
  have h2 : sigma ≤ M*d+M^2*D := by
    apply le_of_mul_le_mul_left _ (show 0 < n by linarith)
    change 9*M^2+4*M = 2*sigma*n at he
    linarith only [he,mul_le_mul_of_nonneg_left hd hp.le,
      mul_le_mul_of_nonneg_left hD (sq_nonneg M)]
  apply le_of_mul_le_mul_left _ hp
  change M*(r-d) ≤ M*(M*(D+R))
  linarith only [h1,h2]

/-- Only a one-sided endpoint marginal comparison is required for the stronger form of (15). -/
theorem pair_inner (hn : 2 ≤ n) {d r D R m M : ℝ} (hd : 0 ≤ d)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (h1 : r^3 ≤ 8*m*R) (h2 : m ≤ M)
    (h3 : M ≤ (kappa*n+1)*D^2) : r-d ≤ innerBound n*(D+R) := by
  obtain ⟨hp,he⟩ := inner_spec hn
  have h4 : 27*D^2*R ≤ 4*(D+R)^3 := by
    linarith only [mul_nonneg (sq_nonneg (D-2*R)) (show 0 ≤ 4*D+R by positivity)]
  have h5 : r^3 ≤ (innerBound n*(D+R))^3 := by
    linarith only [h1,mul_le_mul_of_nonneg_right (h2.trans h3) hR,
      congrArg (· * (D^2*R)) he,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ (innerBound n)^3 by positivity)]
  apply le_trans (sub_le_self r hd)
  by_contra! hbad
  exact (not_lt.mpr h5) (pow_lt_pow_left₀ hbad (by positivity) (by decide))

/-- Pair constraints written for real low and high flows rather than
abstract estimates. The receiver goes a→b and the donor goes y→x. -/
theorem physical_pairs {a b x y : ℝ} {l h : List Stage}
    (hn : 2 ≤ n) (hc : 0 < c)
    (ha : 0 < a) (hab : a < b) (hla : Heating l a) (hlb : Heating l b)
    (hl : 0 < l.length) (hln : (l.length:ℝ) ≤ n) (hls : score l a = c)
    (hx : 0 < x) (hxy : x < y) (hhx : Heating h x) (hhy : Heating h y)
    (hh : 0 < h.length) (hhn : (h.length:ℝ) ≤ n) (hhs : score h y = c) :
    (sec c l a b-sec c h x y ≤ anyBound n*(costHi c h x y+costLo c l a b)) ∧
    (marginal l b ≤ marginal h x →
      sec c l a b-sec c h x y ≤ innerBound n*(costHi c h x y+costLo c l a b)) ∧
    (n = 2 → sec c l a b-sec c h x y ≤ 0) := by
  obtain ⟨hD,hJ⟩ := donor_physical hc hx hxy hhx hhy hhn hhs
  obtain ⟨hR,hI⟩ := receiver_physical hc ha hab hla hlb hl hls
  obtain ⟨hp,_,hm⟩ := score_comparison hhy hh hn hhn
  rw [hhs] at hm
  have h0 := (sec_between hc hx hxy hhx hhy).1
  have h1 : 2 ≤ n*sec c h x y := by
    have hr : 2 ≤ n*(marginal h y/c) := by
      rw [← mul_div_assoc,le_div_iff₀ hc]; exact hm
    exact hr.trans (mul_le_mul_of_nonneg_left h0 (by linarith))
  refine ⟨pair_any hn h1 hD hR, ?_, ?_⟩
  · intro h
    exact pair_inner hn ((div_pos hp hc).le.trans h0)
      (div_pos (heat_pos (hx.trans hxy) hhy hh) (mul_pos (sub_pos.mpr hxy) hc)).le
      (div_pos (heat_pos ha hla hl) (mul_pos (sub_pos.mpr hab) hc)).le hI
      (div_le_div_of_nonneg_right h hc.le) hJ
  · intro he
    have h2 := (score_comparison hla hl hn hln).2.1
    rw [hls] at h2
    have h3 := (sec_between hc ha hab hla hlb).2.trans ((div_le_one hc).mpr h2)
    rw [he] at h1
    linarith only [h1,h3]

end Gain
