import PairCount

/-! Even budgets and the following odd budgets have identical optimal
rectification within the series-parallel class. -/
namespace Diode.Bands
noncomputable section
variable {p q : ℕ} {f r : ℝ}

private theorem oddForward (n : ℕ) (h : 0 < n) (hq : 2*q ≤ n) (small : p+2*q ≤ 2*n+1)
    (net : Sized (halfFamily n h).table.K true p 0 (halfFamily n h).table.L
        (halfFamily n h).table.L 0 f r) (hr : 0 < r) :
    f ≤ chainCap n (2*q)*r := by
  by_contra! bad
  let T := f/r
  let s := halfFamily n h
  have a : (0:ℝ) < n := by exact_mod_cast h
  have gt : chainCap n (2*q) < T := (lt_div_iff₀ hr).mpr bad
  have t := (chain_floor n h hq).trans_lt gt
  have M : s.M=24*(n:ℝ) := by
    rw [s.Mform]
    simp only [s,halfFamily,Pattern.amp,Pattern.A,Pattern.X,Pattern.p]
    ring
  have A : s.A=9*(n:ℝ) := Short.first_width h
  have B : s.lower s.table.L-s.lower 0=48/5*(n:ℝ) := by
    have g : s.M=(5/2)*(s.lower s.table.L-s.lower 0) := s.meet
    linarith only [M,g]
  have high : s.M < (1+T)*s.A := by
    rw [M,A];linarith only [mul_lt_mul_of_pos_right t a,a]
  have z : s.totalAt T s.table.L 0=s.M := by simp [Pattern.totalAt,Pattern.M]
  obtain ⟨i,j,le,u,v⟩ := Short.count h (by linarith only [t] : 1 ≤ T) high net
    le_rfl s.table.Lpos le_rfl le_rfl s.table.Lpos le_rfl (div_mul_cancel₀ f hr.ne').le z.le
  have g : 5/2-T < 3*((2*q:ℕ):ℝ)/(4*n) := by unfold chainCap at gt;linarith only [gt]
  have w := (lt_div_iff₀ (by positivity : (0:ℝ)<4*n)).mp g
  push_cast at w
  have cnt {b : Bool} {d : ℕ} (v : Short.value h T b 0 s.table.L ≤
      Short.value h T b s.table.L 0+72/5*d) : n < d+q := by
    have W : T*(s.lower s.table.L-s.lower 0)=T*(48/5*n) := congrArg (fun z => T*z) B
    unfold Short.value at v
    have r : (n:ℝ) < d+(q:ℝ) := by linarith only [W,w,v,B]
    exact_mod_cast r
  have ij := cnt u
  have ji := cnt v
  omega

/-- For 2q at most n, the very same 2n-2q series chain is optimal for
both a 2n-2q and a 2n-2q+1 rod budget. -/
theorem plateau (n : ℕ) (h : 0 < n) (q : ℕ) (hq : 2*q ≤ n) :
    let d := (halfFamily n h).table
    Sized d.K false (2*n-2*q) 0 d.L d.L 0 (chainCap n (2*q)) 1 ∧
    ∀ (p : ℕ) (f r : ℝ), p+2*q ≤ 2*n+1 → Sized d.K true p 0 d.L d.L 0 f r →
      0 < f → 0 < r → ratio f r ≤ chainCap n (2*q) := by
  refine ⟨Short.attain h hq ⟨q,rfl⟩,fun p f r a net hf hr => ?_⟩
  exact ratio_le hf hr (oddForward n h hq a net hr) (oddForward n h hq a net.flip hf)

end
end Diode.Bands

