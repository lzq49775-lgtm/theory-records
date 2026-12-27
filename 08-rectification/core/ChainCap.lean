import Branch

/-! An explicit rod-dependent upper bound for every series-parallel design. -/
namespace Diode.Bands
noncomputable section
variable {f r : ℝ} {p k : ℕ}

def chainCap (n k : ℕ) := (5:ℝ)/2-3*k/(4*n)

theorem chain_floor (n : ℕ) (h : 0 < n) (hk : k ≤ n) : (7:ℝ)/4 ≤ chainCap n k := by
  have a : (0:ℝ) < n := by exact_mod_cast h
  have b : (k:ℝ) ≤ n := by exact_mod_cast hk
  unfold chainCap
  have u : 3*(k:ℝ)/(4*n) ≤ 3/4 := (div_le_iff₀ (by positivity)).mpr (by linarith only [b])
  linarith only [u]

private theorem chain_ceiling (n : ℕ) (h : 0 < n) (hk : k ≤ n) (small : p+k ≤ 2*n)
    (net : Sized (halfFamily n h).table.K true p 0 (halfFamily n h).table.L
        (halfFamily n h).table.L 0 f r) (hr : 0 < r) : f ≤ chainCap n k*r := by
  by_contra! bad
  let T := f/r
  let s := halfFamily n h
  have a : (0:ℝ) < n := by exact_mod_cast h
  have b : (p:ℝ)+k ≤ 2*n := by exact_mod_cast small
  have gt : chainCap n k < T := (lt_div_iff₀ hr).mpr bad
  have t := (chain_floor n h hk).trans_lt gt
  have M : s.M=24*(n:ℝ) := by
    rw [s.Mform]
    simp only [s,halfFamily,Pattern.amp,Pattern.A,Pattern.X,Pattern.p]
    ring
  have A : s.A=9*(n:ℝ) := by simp only [s,halfFamily,Pattern.A];ring
  have B : s.lower s.table.L-s.lower 0=48/5*(n:ℝ) := by
    have g : s.M=(5/2)*(s.lower s.table.L-s.lower 0) := s.meet
    linarith only [M,g]
  have W : s.miss=36/5 := by
    norm_num [s,halfFamily,Pattern.miss,Pattern.half,Pattern.p,Pattern.amp]
  have high : s.M < (1+T)*s.A := by
    rw [M,A];linarith only [mul_lt_mul_of_pos_right t a,a]
  have res := s.branchLoss (by linarith only [t] : 1 ≤ T) high net (div_mul_cancel₀ f hr.ne').le
  rw [W,M,B,show s.n=n from rfl] at res
  have g : 5/2-T < 3*(k:ℝ)/(4*n) := by unfold chainCap at gt;linarith only [gt]
  have q := (lt_div_iff₀ (by positivity : (0:ℝ)<4*n)).mp g
  linarith only [b,q,res]

theorem sp_curve (n : ℕ) (h : 0 < n) (hk : k ≤ n) (small : p+k ≤ 2*n)
    (net : Sized (halfFamily n h).table.K true p 0 (halfFamily n h).table.L
        (halfFamily n h).table.L 0 f r) (hf : 0 < f) (hr : 0 < r) :
    ratio f r ≤ chainCap n k :=
  ratio_le hf hr (chain_ceiling n h hk small net hr) (chain_ceiling n h hk small net.flip hf)

theorem sp_half_cap (n : ℕ) (h : 0 < n) (small : p ≤ n)
    (net : Sized (halfFamily n h).table.K true p 0 (halfFamily n h).table.L
        (halfFamily n h).table.L 0 f r) (hf : 0 < f) (hr : 0 < r) :
    ratio f r ≤ 7/4 := by
  apply (sp_curve n h le_rfl (by omega) net hf hr).trans_eq
  have a : (0:ℝ) < n := by exact_mod_cast h
  unfold chainCap
  field_simp
  ring

end
end Diode.Bands

