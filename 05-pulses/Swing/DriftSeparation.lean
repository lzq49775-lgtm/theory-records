import Swing.DriftData

/-! When the limiting fit has a nonzero instantaneous component, the
bound is sharp and not attained by finite positive time constants. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle.Drift.Data

def nominal (t x y z m : ℝ) := fit z m (fun k => x*pulse 0 k + y*pulse t k)
def consistent (v : ℕ → ℝ) (d : ℝ) :=
  ∃ A : Net, 0 < amplitude A ∧ sees 7 d A v

variable {t x y z m r d : ℝ} {v : ℕ → ℝ}

theorem nominal_zero (t x y z m : ℝ) : score t (nominal t x y z m) = 0 := by
  have he : score t (fun k => y*pulse t k) = y*score t (pulse t) := by unfold score; ring
  rw [nominal,score_fit,score_sum,he,score_pulse,score_pulse]
  ring

theorem impossible (ht : t ∈ OpenUnit) (hx : 0 < x) {z' m' b : ℝ}
    (he : ∀ k ≤ 3, fit z' m' (fun j => b*pulse t j) k = nominal t x y z m k) : False := by
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have h3 := he 3 (by decide)
  norm_num [nominal,fit,pulse] at h0 h1 h2 h3
  have hh : b = y := by
    apply mul_left_cancel₀ (mul_pos ht.1 (sub_pos.mpr ht.2)).ne'
    linarith only [h0,h1,h2,h3]
  rw [hh] at h1 h2
  linarith only [h0,h1,h2,hx]

theorem strict (ht : t ∈ OpenUnit) (hx : 0 < x)
    (h0 : v 0 - nominal t x y z m 0 = r) (h1 : nominal t x y z m 1 - v 1 = r)
    (h2 : nominal t x y z m 2 - v 2 = r) (h3 : v 3 - nominal t x y z m 3 = r)
    (h5 : nominal t x y z m 5 - v 5 = r) (h7 : v 7 - nominal t x y z m 7 = r)
    (hv : consistent v d) : r < d := by
  by_contra! hd
  obtain ⟨A,_,c,a,h⟩ := hv
  let f := fit c a (temperature A)
  have hs (k : ℕ) (hk : k ≤ 7) : -d ≤ v k-f k ∧ v k-f k ≤ d := abs_le.mp (h k hk)
  have hsep := separates ht.1 A
  have hh : score t f ≤ score t (nominal t x y z m) := by
    rw [nominal_zero,show f = fit c a (temperature A) from rfl,score_fit]
    exact hsep.1
  obtain ⟨hz,hf0,hf1,hf2,hf3⟩ := saturate ht.1 hh
    (by linarith only [h0,hd,(hs 0 (by decide)).2])
    (by linarith only [h1,hd,(hs 1 (by decide)).1])
    (by linarith only [h2,hd,(hs 2 (by decide)).1])
    (by linarith only [h3,hd,(hs 3 (by decide)).2])
    (by linarith only [h5,hd,(hs 5 (by decide)).1])
    (by linarith only [h7,hd,(hs 7 (by decide)).2])
  rw [nominal_zero,show f = fit c a (temperature A) from rfl,score_fit] at hz
  apply impossible (z':=c) (m':=a) (b:=temperature A 1) (y:=y) (z:=z) (m:=m) ht hx
  intro k hk
  rw [← show temperature A = (fun j => temperature A 1*pulse t j) from funext (hsep.2 hz)]
  have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · exact hf0
  · exact hf1
  · exact hf2
  · exact hf3

theorem branch (ht : t ∈ OpenUnit) (hx : 0 < x) :
    ∃ A : Net, 0 < amplitude A ∧ ∀ k, temperature A k = x*pulse t k := by
  let a := t^(((10:ℕ):ℝ)⁻¹)
  have ha : a ∈ OpenUnit :=
    ⟨Real.rpow_pos_of_pos ht.1 _,Real.rpow_lt_one ht.1.le ht.2 (by norm_num)⟩
  have he : a^10=t := Real.rpow_inv_natCast_pow ht.1.le (by decide)
  have hp := sub_pos.mpr ht.2
  refine ⟨single a (x/(1-t)) ha (div_pos hx hp).le,?_,?_⟩
  · rw [amplitude,response_single]
    exact mul_pos (div_pos hx hp) (wave_pos ha)
  intro k
  rw [temperature,response_single,signal_formula,he,← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem pulse_cont (k : ℕ) : Continuous (fun u => pulse u k) := by
  induction k with
  | zero => simp only [pulse]; fun_prop
  | succ k ih => simp only [pulse]; fun_prop

theorem approximate (ht : t ∈ OpenUnit) (hx : 0 < x) (hy : 0 < y)
    (hv : ∀ k ≤ 7, |v k - nominal t x y z m k| ≤ r) (hd : r < d) :
    consistent v d := by
  let g := fun (k : Fin 8) (u : ℝ) =>
    |v k - fit z m (fun j => x*pulse u j + y*pulse t j) k|
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k, g k u < d := by
    rw [Filter.eventually_all]
    intro k
    have hc : Continuous (g k) := by
      have := pulse_cont k.val
      unfold g fit
      fun_prop
    have hh : g k 0 < d := (hv _ (Nat.le_of_lt_succ k.isLt)).trans_lt hd
    exact (hc.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ))).eventually (eventually_lt_nhds hh)
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ OpenUnit :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,hu,hg⟩ := (hu.and he).exists
  obtain ⟨A,hA,ha⟩ := branch hu hx
  obtain ⟨B,hB,hb⟩ := branch ht hy
  refine ⟨A++B,by rw [amplitude_add]; exact add_pos hA hB,z,m,?_⟩
  intro k hk
  have hr : temperature (A++B) k = x*pulse u k + y*pulse t k := by
    rw [← ha,← hb]
    exact response_append _ _ _
  rw [hr]
  exact (hg ⟨k,Nat.lt_succ_of_le hk⟩).le

end PulseThermal.Swing.Cycle.Drift.Data
