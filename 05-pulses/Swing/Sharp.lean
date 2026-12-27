import Swing.Contamination
import Swing.Filter

/-! Exact recovery error for the half-cycle increments. The uncertainty
of each increment is bounded by e times that true increment, plus d
times the true periodic swing. No independent DC measurement is used. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle

variable {n : ℕ} {e d r h : ℝ} {E : (Fin n → ℝ) → ℝ}

def condition (n : ℕ) (e d r h : ℝ) :=
  enlarge h e d * (1+e*H n (outside h)) + d*(H n (outside h)+e) -
    r*((1-e)*(1+h)*(H n (outside h)+e))

theorem test (hn : 0 < n) (hh : h ∈ Ioo (0:ℝ) (1/2))
    (he : e ∈ Ico (0:ℝ) 1) (hd : 0 ≤ d) (ht : e+d ≤ 1)
    (hs : safe n e d r E) : condition n e d r h ≤ 0 := by
  obtain ⟨A,B,ha,hb,hr⟩ := pair hn hh
  obtain ⟨U,V,x,hu,hv,hsub,hadd⟩ := distort (H_large hn (outside_one hh)) ha hb hr hh he hd ht
  rw [condition,← hsub,← hadd]
  linarith only [(abs_le.mp (hs _ _ hu)).1,(abs_le.mp (hs _ _ hv)).2]

theorem lower (hn : 0 < n) (he : e ∈ Ico (0:ℝ) 1) (hd : 0 ≤ d) (ht : e+d ≤ 1)
    (hs : safe n e d r E) : optimum n e d ≤ r := by
  have hc : ContinuousAt outside 0 := by
    unfold outside
    fun_prop (disch:=norm_num)
  have hg : ContinuousAt (fun h => H n (outside h)) 0 := (H_cont n).continuousAt.comp hc
  have hx : ContinuousAt (condition n e d r) 0 := by
    change ContinuousAt (fun h => condition n e d r h) 0
    unfold condition enlarge
    fun_prop
  have hi : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo (0:ℝ) (1/2) :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds)
  have h0 : condition n e d r 0 ≤ 0 :=
    le_of_tendsto (hx.continuousWithinAt (s:=Ioi (0:ℝ))) (hi.mono fun _ hh => test hn hh he hd ht hs)
  have hm := sub_pos.mpr he.2
  have hp : 0 < gain n + e := by linarith only [he.1,gain_gt hn]
  rw [condition,show outside 0 = 1 by norm_num [outside],enlarge,← gain] at h0
  rw [optimum,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hm
  linarith only [h0]

theorem sharp (hn : 0 < n) (he : e ∈ Ico (0:ℝ) 1) (hd : 0 ≤ d) (ht : e+d ≤ 1) :
    safe n e d (optimum n e d) (estimate e) ∧
    ∀ r E, safe n e d r E → optimum n e d ≤ r :=
  ⟨upper hn ⟨he.1,he.2.le⟩ d,fun _ _ hs => lower hn he hd ht hs⟩

theorem gain_four : gain 4 = 577 := by
  norm_num [gain,H_step,H_zero,H_one]

theorem four_rule (x : Fin 4 → ℝ) (e : ℝ) :
    estimate e x = (32*x 0 + 160*x 1 + 256*x 2 + 128*x 3)/(577+e) := by
  rw [estimate,gain_four]
  congr 1
  norm_num [raw,Fin.sum_univ_succ,weight,P,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
    Polynomial.coeff_one,Polynomial.coeff_X,show (2:Fin 3).succ = (3:Fin 4) by decide,
    show ((3:Fin 4):ℕ) = 3 by decide]
  ring

theorem four_exact :
    safe 4 0 0 (1/577) (estimate 0) ∧
    ∀ r E, safe 4 0 0 r E → 1/577 ≤ r := by
  have h := sharp (n:=4) (d:=0) (by decide)
    (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) le_rfl (by norm_num)
  simpa only [optimum,gain_four,zero_mul,add_zero] using h

theorem two_cycles (L : Net) (t : ℕ → ℝ) (base : ℝ)
    (h : ∀ k ≤ 4, |t k - (base+temperature L k)| ≤ d) :
    |(-32*t 0 + 192*t 1 - 416*t 2 + 384*t 3 - 128*t 4)/577 - amplitude L| ≤
      (amplitude L + 1152*d)/577 := by
  have r := thermometer_bound (by decide : 0 < 4) L t base h
  rw [four_rule,gain_four] at r
  norm_num [show ((3:Fin 4):ℕ) = 3 by decide] at r
  convert r using 1
  · congr 2
    ring
  · ring

end PulseThermal.Swing.Cycle
