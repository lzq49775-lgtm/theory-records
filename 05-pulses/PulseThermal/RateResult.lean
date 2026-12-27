import PulseThermal.RateAttain
import PulseThermal.RateSymmetric
import PulseThermal.RateLower

/-! The two distinct free-time readings have no minimizer at zero noise
for half duty. Positive noise restores attainment. The excess over the
noiseless infimum has order e^(2/3), and optimal separation has order
e^(1/3). The parameter w is the positive cube root of e. -/

noncomputable section
open Set
namespace PulseThermal.Free

theorem cube_rate {w : ℝ} (hw : w ∈ Ioc (0:ℝ) 0.1) :
    0 < kappa ∧ freeRadius+kappa*w^2 ≤ optimum (1/2) (w^3) ∧
    optimum (1/2) (w^3) ≤ freeRadius+0.6*w^2 := by
  have hit := positive_attainment Half.unit (pow_pos hw.1 3)
  obtain ⟨A,B,C,p,l,t,r,s,m,_⟩ := located
  have hh := m.two_times hw
  exact ⟨kappa_box.1,inevitable hw hit.1,
    hit.2 ⟨p-w/2,p+w/2,Half.unit.1.trans hh.1,hh.2.1,hh.2.2.2⟩⟩

theorem cube_design :
    ∃ p : ℝ, p ∈ Icc (0.57060730709726513851019597:ℝ) 0.57060730709726513851019598 ∧
    (∀ w ∈ Ioc (0:ℝ) 0.1, 1/2 < p-w/2 ∧ p-w/2 < p+w/2 ∧ p+w/2 < 1 ∧
      noisy (1/2) (p-w/2) (p+w/2) (w^3) (freeRadius+0.6*w^2)) ∧
    (∀ w ∈ Ioc (0:ℝ) 0.01, ∀ u v : ℝ, 0 < u → u < v →
      noisy (1/2) u v (w^3) (optimum (1/2) (w^3)) →
      w/60 ≤ v-u ∧ kappa*(v-u)^2 ≤ 0.6*w^2 ∧
      margin*(p-u)^2 ≤ 0.6*w^2 ∧ margin*(p-v)^2 ≤ 0.6*w^2) := by
  obtain ⟨A,B,C,p,l,t,r,s,m,hp⟩ := located
  refine ⟨p,hp,fun _ hw => m.two_times hw,?_⟩
  intro w hw u v hu hv hn
  have hx : w ∈ Ioc (0:ℝ) 0.1 := ⟨hw.1,hw.2.trans (by norm_num)⟩
  have h := m.near hw hu hv hn (cube_rate hx).2.2
  refine ⟨h.1,?_,h.2⟩
  unfold kappa
  linarith only [h.2.1,h.2.2,mul_nonneg margin_pos.le (sq_nonneg (2*p-u-v))]

theorem half_noisy_penalty {u v e r : ℝ}
    (hu : 0 < u) (hv : u < v) (he : 0 ≤ e) (hr : r ≤ 0.0013)
    (h : noisy (1/2) u v e r) :
    freeRadius + kappa*(v-u)^2 + 0.01*e/(v-u) ≤ r := by
  obtain ⟨_,_,_,_,_,_,_,_,m,_⟩ := located
  exact (m.penalty hu hv he hr h).1

end PulseThermal.Free
