import PulseThermal.FreeCompare

/-! At half duty the logistic kernel gives a quadratic after three
differentiations with positive rescalings. Both the two-rate residual and
the coincident-rate limit have at most four distinct stationary sites. -/

noncomputable section
open Set
namespace PulseThermal.Free

def velocity (z : ℝ) := dataKernel z * (1-dataKernel z)/2
def weighted (u z : ℝ) := velocity z * Real.exp (u*z)
def factor (u z : ℝ) := u+1/2-dataKernel z
def poly (u v k : ℝ) := (u+1/2-k)*(v+1/2-k)-k*(1-k)/2
def second (u v k z : ℝ) := weighted v z * factor u z + k
def third (u v z : ℝ) := weighted v z * poly u v (dataKernel z)

variable {u v z a b c k : ℝ} {R : ℝ → ℝ}

theorem velocity_pos (x : ℝ) : 0 < velocity x := by
  have hp := Real.exp_pos (-x/2)
  have h0 : 0 < dataKernel x := by unfold dataKernel; positivity
  have h1 : dataKernel x < 1 := by
    rw [dataKernel,div_lt_one (by positivity)]
    linarith only [hp]
  exact div_pos (mul_pos h0 (sub_pos.mpr h1)) (by norm_num)

theorem weighted_pos (u x : ℝ) : 0 < weighted u x := mul_pos (velocity_pos _) (Real.exp_pos _)

theorem data_diff (x : ℝ) : HasDerivAt dataKernel (velocity x) x := by
  have hp := Real.exp_pos (-x/2)
  have e := (((hasDerivAt_id' x).neg.div_const 2).exp).const_add 1
  have he : (1:ℝ)+Real.exp (-x/2) ≠ 0 := by positivity
  convert (hasDerivAt_const x (1:ℝ)).div e he using 1
  unfold velocity dataKernel
  field_simp
  ring

theorem data_strict : StrictMono dataKernel := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(data_diff x).deriv]
  exact velocity_pos x

theorem weighted_diff (u x : ℝ) :
    HasDerivAt (weighted u) (weighted u x * factor u x) x := by
  have e := data_diff x
  convert ((e.mul (e.const_sub 1)).div_const 2).mul (expRate u x) using 1
  unfold weighted factor velocity
  ring

theorem nextStep (hR : slopeStep R (fun _ => k) (v-u)) :
    slopeStep (fun z => weighted u z + R z) (second u v k) (v-u) := by
  intro x
  have e : weighted v x * Real.exp (-(v-u)*x) = weighted u x := by
    unfold weighted
    rw [mul_assoc,← Real.exp_add,show v*x+ -(v-u)*x = u*x by ring]
  convert (weighted_diff u x).add (hR x) using 1
  unfold second
  rw [← e]
  ring

theorem lastStep : slopeStep (second u v k) (third u v) 0 := by
  intro x
  have e := (data_diff x).const_sub (u+1/2)
  convert ((weighted_diff v x).mul e).add_const k using 1
  simp only [third,neg_zero,zero_mul,Real.exp_zero]
  unfold poly factor velocity
  ring

theorem quadratic (u v : ℝ) (hab : a < b) (hbc : b < c)
    (ha : poly u v a = 0) (hb : poly u v b = 0) (hc : poly u v c = 0) : False := by
  have sub (x y : ℝ) (hxy : x < y) (hx : poly u v x = 0) (hy : poly u v y = 0) :
      3*(x+y)-2*(u+v)-3 = 0 := by
    apply (mul_eq_zero.mp (show (y-x)*(3*(x+y)-2*(u+v)-3) = 0 from ?_)).resolve_left
      (sub_pos.mpr hxy).ne'
    unfold poly at hx hy
    linarith only [hx,hy]
  linarith only [sub a b hab ha hb,sub b c hbc hb hc,hab,hbc]

theorem third_no_three {u v : ℝ} (hab : a < b) (hbc : b < c)
    (ha : third u v a = 0) (hb : third u v b = 0) (hc : third u v c = 0) : False := by
  have root (x : ℝ) (hx : third u v x = 0) : poly u v (dataKernel x) = 0 :=
    (mul_eq_zero.mp hx).resolve_left (weighted_pos v x).ne'
  exact quadratic u v (data_strict hab) (data_strict hbc) (root _ ha) (root _ hb) (root _ hc)

def noFive (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x₀ x₁ x₂ x₃ x₄ : ℝ⦄, x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₄ →
    f x₀ = 0 → f x₁ = 0 → f x₂ = 0 → f x₃ = 0 → f x₄ = 0 → False

theorem four_turns (hR : slopeStep R (fun _ => k) (v-u)) :
    noFive (fun z => weighted u z + R z) := by
  intro x₀ x₁ x₂ x₃ x₄ h01 h12 h23 h34 h0 h1 h2 h3 h4
  have h := nextStep hR
  obtain ⟨a,ha,ha0⟩ := h.flat h01 (h0.trans h1.symm)
  obtain ⟨b,hb,hb0⟩ := h.flat h12 (h1.trans h2.symm)
  obtain ⟨c,hc,hc0⟩ := h.flat h23 (h2.trans h3.symm)
  obtain ⟨d,hd,hd0⟩ := h.flat h34 (h3.trans h4.symm)
  obtain ⟨l,hl,hl0⟩ := lastStep.flat (ha.2.trans hb.1) (ha0.trans hb0.symm)
  obtain ⟨m,hm,hm0⟩ := lastStep.flat (hb.2.trans hc.1) (hb0.trans hc0.symm)
  obtain ⟨r,hr,hr0⟩ := lastStep.flat (hc.2.trans hd.1) (hc0.trans hd0.symm)
  exact third_no_three (hl.2.trans hm.1) (hm.2.trans hr.1) hl0 hm0 hr0

def scaled (B C p z : ℝ) := weighted p z + (C-p*(B+C*z))

theorem scaled_step (A B C p : ℝ) : slopeStep (residual A B C p) (scaled B C p) p := by
  intro x
  have e : Real.exp (p*x)*Real.exp (-p*x) = 1 := by
    rw [← Real.exp_add,show p*x+ -p*x = 0 by ring,Real.exp_zero]
  have l := ((((hasDerivAt_id' x).const_mul C).const_add B).mul (expRate (-p) x)).const_sub A
  convert (data_diff x).sub l using 1
  unfold scaled weighted
  linear_combination velocity x * e

theorem scaled_four (B C p : ℝ) : noFive (scaled B C p) := by
  apply four_turns (k := -(p*C)) (v := p) (R := fun z => C-p*(B+C*z))
  intro x
  convert ((((hasDerivAt_id' x).const_mul C).const_add B).const_mul p).const_sub C using 1
  simp

end PulseThermal.Free
