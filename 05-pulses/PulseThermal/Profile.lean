import PulseThermal.TimingRange

/-! Signed moment differences as functions of the competing sample time.
With three interior sites the scaled derivative cannot have a valley. -/
noncomputable section
open Set
namespace PulseThermal.Robust

structure Sites where
  l : ℝ
  t : ℝ
  r : ℝ
  hl : 0 < l
  lt : l < t
  tr : t < r
  hr : r < 1

variable {a b e x y z p q : ℝ}

theorem exp_deriv {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (fun v : ℝ => u^v) (u^x * Real.log u) x := by
  simp only [Real.rpow_def_of_pos hu]
  simpa using ((hasDerivAt_id' x).const_mul (Real.log u)).exp

namespace Sites
variable (s : Sites)

theorem left : s.l ∈ OpenUnit := ⟨s.hl,s.lt.trans (s.tr.trans s.hr)⟩
theorem mid : s.t ∈ OpenUnit := ⟨s.hl.trans s.lt,s.tr.trans s.hr⟩
theorem right : s.r ∈ OpenUnit := ⟨s.mid.1.trans s.tr,s.hr⟩

/-- Weight a is on the right node. Weight b is on the pivot and the
remaining mass of the second law is at the endpoint e. -/
def F (e a b q : ℝ) := blend a (s.l^q) (s.r^q) - blend b e (s.t^q)
def G (a b q : ℝ) := blend a (s.l^q*Real.log s.l) (s.r^q*Real.log s.r)
    - b*(s.t^q*Real.log s.t)

theorem diff (e a b q : ℝ) : HasDerivAt (s.F e a b) (s.G a b q) q := by
  have l := (exp_deriv s.hl q).const_mul (1-a)
  have r := (exp_deriv s.right.1 q).const_mul a
  have t := ((exp_deriv s.mid.1 q).const_mul b).const_add ((1-b)*e)
  exact (l.add r).sub t

theorem cont (e a b : ℝ) : Continuous (s.F e a b) :=
  continuous_iff_continuousAt.mpr (fun q => (s.diff e a b q).continuousAt)

def H (A B q : ℝ) := A * (s.l/s.t)^q + B * (s.r/s.t)^q
def J (A B q : ℝ) := A * ((s.l/s.t)^q*Real.log (s.l/s.t)) +
  B * ((s.r/s.t)^q*Real.log (s.r/s.t))

theorem H_diff (A B q : ℝ) : HasDerivAt (s.H A B) (s.J A B q) q := by
  exact ((exp_deriv (div_pos s.hl s.mid.1) q).const_mul A).add
    ((exp_deriv (div_pos s.right.1 s.mid.1) q).const_mul B)

theorem H_cont (A B : ℝ) : Continuous (s.H A B) :=
  continuous_iff_continuousAt.mpr (fun q => (s.H_diff A B q).continuousAt)

theorem J_mono {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : StrictMono (s.J A B) := by
  let X := s.l/s.t
  let Y := s.r/s.t
  have hx : 0 < X := div_pos s.hl s.mid.1
  have hy : 0 < Y := div_pos s.right.1 s.mid.1
  have hl : Real.log X ≠ 0 := (Real.log_neg hx ((div_lt_one s.mid.1).mpr s.lt)).ne
  have hr : Real.log Y ≠ 0 := (Real.log_pos ((one_lt_div s.mid.1).mpr s.tr)).ne'
  apply strictMono_of_deriv_pos
  intro q
  have dx := ((exp_deriv hx q).mul_const (Real.log X)).const_mul A
  have dy := ((exp_deriv hy q).mul_const (Real.log Y)).const_mul B
  rw [show deriv (s.J A B) q = _ from (dx.add dy).deriv]
  rw [mul_assoc (X^q),mul_assoc (Y^q)]
  exact add_pos (mul_pos ha (mul_pos (Real.rpow_pos_of_pos hx _) (mul_self_pos.mpr hl)))
    (mul_pos hb (mul_pos (Real.rpow_pos_of_pos hy _) (mul_self_pos.mpr hr)))

theorem H_middle {A B D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hxy : x < y) (hyz : y < z) (hx : s.H A B x ≤ D) (hz : s.H A B z ≤ D) :
    s.H A B y < D := by
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := witness_ge hxy (s.H_cont A B).continuousOn
    (fun v _ => s.H_diff A B v) (hx.trans h)
  obtain ⟨v,hv,hv'⟩ := witness_le hyz (s.H_cont A B).continuousOn
    (fun w _ => s.H_diff A B w) (hz.trans h)
  exact not_lt_of_ge (hv'.trans hu') (s.J_mono ha hb (hu.2.trans hv.1))

theorem scaled_G (a b q : ℝ) : s.G a b q / s.t^q =
    -b*Real.log s.t - s.H ((1-a)*(-Real.log s.l)) (a*(-Real.log s.r)) q := by
  have ht := (Real.rpow_pos_of_pos s.mid.1 q).ne'
  rw [G,H,blend,Real.div_rpow s.hl.le s.mid.1.le,Real.div_rpow s.right.1.le s.mid.1.le]
  field_simp
  ring

theorem G_middle (ha : a ∈ OpenUnit) (hxy : x < y) (hyz : y < z)
    (hx : 0 ≤ s.G a b x) (hz : 0 ≤ s.G a b z) : 0 < s.G a b y := by
  have hA := mul_pos (sub_pos.mpr ha.2) (neg_pos.mpr (Real.log_neg s.hl s.left.2))
  have hB := mul_pos ha.1 (neg_pos.mpr (Real.log_neg s.right.1 s.hr))
  have hi := div_nonneg hx (Real.rpow_pos_of_pos s.mid.1 x).le
  have hj := div_nonneg hz (Real.rpow_pos_of_pos s.mid.1 z).le
  rw [s.scaled_G] at hi hj
  rw [← div_pos_iff_of_pos_right (Real.rpow_pos_of_pos s.mid.1 y),s.scaled_G]
  exact sub_pos.mpr (s.H_middle hA hB hxy hyz (sub_nonneg.mp hi) (sub_nonneg.mp hj))

theorem scaled_F (a b q : ℝ) : s.F 0 a b q / s.t^q = s.H (1-a) a q - b := by
  have ht := (Real.rpow_pos_of_pos s.mid.1 q).ne'
  rw [F,H,blend,blend,Real.div_rpow s.hl.le s.mid.1.le,Real.div_rpow s.right.1.le s.mid.1.le]
  field_simp
  ring

theorem scaled_F_deriv (a b q : ℝ) : s.G a b q / s.t^q =
    s.J (1-a) a q + s.F 0 a b q / s.t^q * Real.log s.t := by
  rw [s.scaled_G,s.scaled_F,H,H,J,Real.log_div s.hl.ne' s.mid.1.ne',
      Real.log_div s.right.1.ne' s.mid.1.ne']
  ring

end Sites
end PulseThermal.Robust
