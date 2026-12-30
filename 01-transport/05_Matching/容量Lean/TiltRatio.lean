import TiltBase

/-! Final algebra only. Both cost estimates are explicit hypotheses. -/
namespace Tilt

def ratio (p a x : ℚ) := (3-2*p + (1-p)*a + x)/(2-p)

theorem combine {O F R D Z CA CX p ρ a x : ℚ} (ho : 0 < O) (hob : F+R=O)
    (hz : 0 ≤ Z) (hp : p ≤ 1) (hc : (1+ρ)*p ≤ 1)
    (hA : CA ≤ O+R+D-Z+a*O) (hX : CX ≤ O+(1-p)*(F-D)+ρ*p*Z+x*O) :
    min CA CX / O ≤ ratio p a x := by
  have hm : 0 ≤ 1-p := by linarith
  have h1 := mul_le_mul_of_nonneg_left ((min_le_left CA CX).trans hA) hm
  have h2 := (min_le_right CA CX).trans hX
  have h3 := mul_le_mul_of_nonneg_right hc hz
  have h4 := congrArg (fun q => (1-p)*q) hob
  change (1-p)*(F+R) = (1-p)*O at h4
  unfold ratio
  rw [div_le_div_iff₀ ho (by linarith : 0 < 2-p)]
  linarith only [h1,h2,h3,h4]

def retain (H : ℚ) := (1-1/H)/2
def gap (H : ℚ) := 1+1/H
def shiftLoss (H : ℚ) := gap H / (H^2 * (gap H-1))
def errA (H : ℚ) := 2*(gap H-1)+2*shiftLoss H
def errX (H : ℚ) := (gap H-1)+(1+retain H)*(1+gap H)*shiftLoss H+(gap H+1)/H
def bound (H : ℚ) := 4/3 + (50*H^3+45*H^2+6*H-3)/(3*H^3*(3*H+1))

theorem parameters {H : ℚ} (hH : 2 ≤ H) :
    retain H ≤ 1 ∧ (1+gap H)*retain H < 1 := by
  have hp : 0 < H := by linarith
  unfold gap retain
  constructor
  · linarith [one_div_pos.mpr hp]
  · field_simp
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem formula {H : ℚ} (hH : 2 ≤ H) :
    ratio (retain H) (errA H) (errX H) = bound H := by
  have hp : 0 < H := by linarith
  have hq : 0 < 2-retain H := by linarith [(parameters hH).1]
  unfold ratio
  rw [div_eq_iff hq.ne']
  unfold errA errX shiftLoss
  unfold retain gap bound
  simp only [add_sub_cancel_left]
  field_simp
  ring

theorem explicit_error {H : ℚ} (hH : 2 ≤ H) : bound H < 4/3+12/H := by
  have hp : 0 < H := by linarith
  unfold bound
  apply add_lt_add_left
  rw [div_lt_div_iff₀ (by positivity) hp]
  have h2 := mul_le_mul_of_nonneg_right hH hp.le
  have h3 := mul_le_mul_of_nonneg_right hH (sq_nonneg H)
  have h4 := mul_le_mul_of_nonneg_right hH (pow_nonneg hp.le 3)
  linarith

theorem approximation {O F R D Z CA CX H ε : ℚ}
    (ho : 0 < O) (hob : F+R=O) (hz : 0 ≤ Z)
    (hH : 2 ≤ H) (he : 12 ≤ ε*H)
    (hA : CA ≤ O+R+D-Z+errA H*O)
    (hX : CX ≤ O+(1-retain H)*(F-D)+gap H*retain H*Z+errX H*O) :
    min CA CX / O < 4/3+ε := by
  have hs := parameters hH
  have hh := combine ho hob hz hs.1 hs.2.le hA hX
  rw [formula hH] at hh
  have ht := (div_le_iff₀ (by linarith : 0 < H)).mpr he
  linarith [explicit_error hH]

theorem numeric :
    ratio (retain 16384) (errA 16384) (errX 16384) =
      288309545015476223 / 216177180160294912 ∧ bound 16384 < 1334/1000 := by
  rw [formula (by norm_num : (2 : ℚ) ≤ 16384)]
  norm_num [bound]

end Tilt
