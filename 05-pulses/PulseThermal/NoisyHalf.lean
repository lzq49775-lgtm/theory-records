import PulseThermal.NoiseTable
import PulseThermal.Stability

/-! Half-duty performance in the presence of bounded readout errors.
Both tolerances are absolute step-response errors divided by R. -/
noncomputable section
open Set
namespace PulseThermal.Robust
open Grid Table

set_option maxHeartbeats 1600000 in
theorem half_box :
    Row.bounded (1/2) 0.428577221530 0.5027136641 0.6976018171
      0.1976018171 0.002713665 0.01 0.00000000095 := by
  have h := noise17
  unfold Row.noisy at h
  rw [show v row17.d = 1/2 by norm_num [v,Dyadic.val,S,row17],
    show v (p12 display17.first) = 0.428577221530 by norm_num [v,Dyadic.val,S,p12,display17],
    show v (c10 display17.dc) = 0.5027136641 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (c10 display17.early) = 0.6976018171 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (c10 display17.last) = 0.1976018171 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (u9 display17.bound) = 0.002713665 by norm_num [v,Dyadic.val,S,u9,display17],
    show v 3000000000000000000000000000000000000000000000000000000000000000000000000000000 = 0.01 by norm_num [v,Dyadic.val,S],
    show v 285000000000000000000000000000000000000000000000000000000000000000000000 = 0.00000000095 by norm_num [v,Dyadic.val,S]] at h
  exact h

theorem one_percent :
    (∀ μ : Law, ∀ m n : ℝ, |m-μ.mean| ≤ 0.01 → |n-μ.moment 0.428577221530| ≤ 0.01 →
      |μ.peak (1/2) - (0.5027136641+0.6976018171*(1-n)-0.1976018171*(1-m))| ≤
      0.011665701342) ∧ ∀ q ∈ OpenUnit, 0.011665700392 ≤ risk (1/2) q 0.01 0.01 := by
  have h : (0.01:ℝ) ∈ Icc 0 (0.01:ℝ) := ⟨by norm_num,le_rfl⟩
  have r := half_box.2 _ h _ h
  constructor
  · exact fun μ m n hm hn => (r.1 μ m n hm hn).trans_eq (by norm_num)
  · intro q hq
    linarith only [r.2 q hq]

end PulseThermal.Robust
