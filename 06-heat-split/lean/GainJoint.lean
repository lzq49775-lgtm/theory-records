import GainDonor

noncomputable section
namespace Gain
variable {t : ℝ} {k : ℕ} {v : S}

def slope (t : ℝ) := max 2 (2*kappa/(t*(1-t)))

theorem slope_lb (t : ℝ) : 2 ≤ slope t := le_max_left _ _

theorem polynomial (hb : t < 1) : 12*t*(1-t)^2 ≤ 1+3*t := by
  by_cases h : t ≤ 1/4
  · linarith only [sq_nonneg (1-9*t/2),
      mul_nonneg (sq_nonneg t) (show 0 ≤ 15/4-12*t by linarith)]
  · linarith only [h,
      mul_nonneg (sq_nonneg (t-1/4)) (show 0 ≤ 18-12*t by linarith)]

theorem slope_bound (ht : 0 < t) (hb : t < 1) :
    (1-t)^2*cap t*(slope t)^2 ≤ 4*(slope t-1)*kappa := by
  have hk := kappa_lb
  have hkp := kappa_pos
  have ho := sub_pos.mpr hb
  unfold slope cap
  rcases le_total (2*kappa/(t*(1-t))) 2 with h | h
  · rw [max_eq_left h]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith only [polynomial hb,mul_le_mul_of_nonneg_left hk.le
      (show 0 ≤ 1+3*t by positivity)]
  · rw [max_eq_right h]
    have hs : 0 ≤ 8*kappa-1-2*t+3*t^2 := by linarith only [hk,sq_nonneg (1-3*t)]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ 4*kappa*t^3*(1-t)^2 by positivity) hs]

theorem linear_trade {m T C N B A : ℝ} (hT : 0 < T)
    (hm : m ≤ B*T) (h1 : C ≤ N*T) (h2 : C*(m-T) ≤ A*T^2) :
    (B-1)*C+N*m ≤ (N*B+A)*T := by
  apply le_of_mul_le_mul_right _ hT
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hm)]

/-- Linear form of the joint envelope. No division by a weight is needed. -/
theorem envelope (ht : 0 < t) (hb : t < 1) (h : Mix t k v) :
    0 ≤ v.z-v.F ∧ v.z-v.F ≤ slope t*temp t v ∧
    (slope t-1)*v.c+k*cap t*(v.z-v.F) ≤ (k*cap t*slope t+(1-t))*temp t v := by
  induction h with
  | empty => simp [temp,nil]
  | @add w u d _ hd hu ih =>
    obtain ⟨hz,_,hE,hf,hfe,_⟩ := atom_geometry ht hb hu
    obtain ⟨_,_,hc,hc1,_⟩ := atom_cap ht hb hu
    have hT := atom_temp ht hb hu
    have h0 : 0 ≤ u.z-u.F := by linarith only [hz,hE,hfe]
    have hs : u.z-u.F ≤ slope t*temp t u := by
      rw [hz]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos ht (sub_pos.mpr hb)),mul_comm]
      exact atom_marginal ht hb hu
    have he : u.z-u.F-temp t u ≤ (1-t)*u.E := by
      unfold temp; linarith only [hf]
    have he' : 1-u.E ≤ temp t u := by
      unfold temp; linarith only [hz,mul_nonneg ht.le (atom_geometry ht hb hu).2.1.le]
    have h2 : u.c*(u.z-u.F-temp t u) ≤ (1-t)*(temp t u)^2 := by
      have hi := (atom_trade ht hb hu).trans (mul_le_mul_of_nonneg_left he' hT.le)
      linarith only [mul_le_mul_of_nonneg_left he hc,
        mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hb.le)]
    have hw := linear_trade hT hs hc1 h2
    obtain ⟨a1,a2,a3⟩ := ih
    unfold temp at hs hw a2 a3
    dsimp [plus,temp]
    exact ⟨by linarith only [a1,mul_nonneg hd.le h0],
      by linarith only [a2,mul_le_mul_of_nonneg_left hs hd.le],
      by linarith only [a3,mul_le_mul_of_nonneg_left hw hd.le]⟩

theorem envelope_product {m T C N B A : ℝ} (hT : 0 ≤ T) (hn : 0 ≤ N)
    (ha : 0 ≤ A) (hm : 0 ≤ m) (h1 : m ≤ B*T)
    (h2 : (B-1)*C+N*m ≤ (N*B+A)*T) :
    4*(B-1)*m*C ≤ (N*B^2+4*A*B)*T^2 := by
  linarith only [mul_le_mul_of_nonneg_right h2 hm, mul_le_mul_of_nonneg_right h1 (mul_nonneg ha hT),
    mul_nonneg hn (sq_nonneg (2*m-B*T))]

/-- Retaining the factor (1-t) improves the additive term in (10). -/
theorem slope_remainder (ht : 0 < t) (hb : t < 1) :
    (1-t)^3*slope t ≤ slope t-1 := by
  have h0 := slope_lb t
  have h1 : 2*kappa ≤ slope t*(t*(1-t)) :=
    (div_le_iff₀ (mul_pos ht (sub_pos.mpr hb))).mp (le_max_right _ _)
  linarith only [h1,kappa_lb,mul_nonneg (pow_nonneg ht.le 3) (show 0 ≤ slope t by linarith)]

/-- Strengthened (10) for the whole branch, with the original leading constant. -/
theorem donor_joint (ht : 0 < t) (hb : t < 1) (h : Mix t k v)
    {n : ℝ} (hn : (k:ℝ) ≤ n) (hT : 0 ≤ temp t v) :
    (1-t)^2*(v.z-v.F)*v.c ≤ (kappa*n+1)*(temp t v)^2 := by
  obtain ⟨hm,h1,h2⟩ := envelope ht hb h
  have hs := slope_lb t
  have hk := kappa_pos
  have hp : 0 < 4*(slope t-1) := by linarith
  have h3 := envelope_product hT (mul_nonneg (Nat.cast_nonneg k) (cap_pos ht).le) (sub_nonneg.mpr hb.le) hm h1 h2
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_right (slope_bound ht hb)
      (show 0 ≤ (k:ℝ)*(temp t v)^2 by positivity),
    mul_le_mul_of_nonneg_left hn
      (show 0 ≤ 4*(slope t-1)*kappa*(temp t v)^2 by positivity),
    mul_le_mul_of_nonneg_right (slope_remainder ht hb) (sq_nonneg (temp t v))]

end Gain
