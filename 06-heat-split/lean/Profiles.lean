import ThreeContact

/-!
Dimensionless formulas with a common flow transfer equal to one.
The formulas extend to e = 0. Actual equipment is built only for e > 0.
-/
noncomputable section
namespace Sharp
open Three

def loRate (x : ℝ) := (1-x)/(2*x)
def hiRate (x : ℝ) := (1+x)/(2*x)
def highFactor (x r : ℝ) := (1-x)/(1+x-x*r)
def highFrac (x r : ℝ) := r*highFactor x r

/-- Last two fractions are equal. The arguments U,V,T are the three
successive cold outlet temperatures on a unit inlet scale. -/
def published (r b U V T : ℝ) :=
  let f := r*U/2
  let g := b*((U+V)/2-f)
  f+g+b*((V+T)/2-g)

def second (e : ℝ) := 1+(1-e)*e
def outlet (e : ℝ) := second e+(1-e)*e
def upperTwo (x r e : ℝ) :=
  highFactor x r + highFrac x (1-e)*(1+e-highFactor x r)
def upperThree (x r e : ℝ) :=
  upperTwo x r e + highFrac x (1-e)*(second e+e-upperTwo x r e)

def scoreLow (r e : ℝ) := published r (1-e) 1 (second e) (outlet e)
def scoreHigh (x r e : ℝ) :=
  published (highFrac x r) (highFrac x (1-e)) (highFactor x r)
    (upperTwo x r e) (upperThree x r e)

def heatLow (x e : ℝ) := loRate x * outlet e
def heatHigh (x r e : ℝ) := hiRate x * upperThree x r e

/-- Scores at the two nominal points, before normalizing each inlet scale. -/
def donorScore (q e : ℝ) := scoreHigh q (1-e) e
def recvScore (e : ℝ) := scoreLow e e

def donorBase (q e : ℝ) := heatHigh q (1-e) e / donorScore q e
def donorChange (q e : ℝ) := (heatHigh q (1-e) e-heatLow q e) / donorScore q e
def recvBase (y e : ℝ) := heatLow y e / recvScore e
def recvChange (y e : ℝ) := (heatHigh y e e-heatLow y e) / recvScore e

def profile (q y e : ℝ) :=
  (recvChange y e-donorChange q e)/(donorBase q e+recvBase y e)

variable {x q y a m : ℝ}

theorem rate_facts (hx : 0 < x) (hb : x < 1) :
    0 < loRate x ∧ loRate x < hiRate x ∧ hiRate x-loRate x = 1 := by
  have h0 : 0 < loRate x := div_pos (sub_pos.mpr hb) (by positivity)
  have h1 : hiRate x-loRate x = 1 := by unfold hiRate loRate; field_simp; ring
  exact ⟨h0,by linarith,h1⟩

theorem strong_outlets (x : ℝ) :
    highFrac x 1 = 1-x ∧ highFactor x 1 = 1-x ∧
    upperTwo x 1 0 = 1-x^2 ∧ upperThree x 1 0 = 1-x^3 := by
  simp [highFrac,highFactor,upperTwo,upperThree,second]
  all_goals ring_nf
  all_goals simp

theorem weak_outlet (hx : 0 < x) :
    upperThree x 0 0 = 1-2*x^3/(1+x) := by
  simp [upperThree,upperTwo,highFrac,highFactor,second]
  field_simp; ring

theorem donor_zero (x : ℝ) : donorScore x 0 = 3*(1-x)*(1-x^3)/2 := by
  obtain ⟨hr,hu,hv,ht⟩ := strong_outlets x
  unfold donorScore scoreHigh
  rw [sub_zero,hr,hu,hv,ht]
  unfold published
  dsimp
  ring

theorem recv_zero : recvScore 0 = 1 := by
  norm_num [recvScore,scoreLow,published,second,outlet]

theorem donor_pos (hx : 0 < x) (hb : x < 1) : 0 < donorScore x 0 := by
  rw [donor_zero]
  have hp := sub_pos.mpr hb
  have hh := sub_pos.mpr (pow_lt_one₀ hx.le hb (show (3:ℕ) ≠ 0 by decide))
  positivity

theorem donor_projections (hx : 0 < x) (hb : x < 1) :
    donorBase x 0 = nominalD x ∧ donorChange x 0 = donor x := by
  have hp := sub_pos.mpr hb
  have hh := sub_pos.mpr (pow_lt_one₀ hx.le hb (show (3:ℕ) ≠ 0 by decide))
  unfold donorBase donorChange heatHigh heatLow
  rw [sub_zero,(strong_outlets x).2.2.2,donor_zero]
  have ht : outlet 0 = 1 := by norm_num [outlet,second]
  rw [ht]
  unfold hiRate loRate nominalD donor
  constructor <;> field_simp <;> ring

theorem recv_projections (hx : 0 < x) :
    recvBase x 0 = nominalR x ∧ recvChange x 0 = recv x := by
  unfold recvBase recvChange heatHigh heatLow
  have ht : outlet 0 = 1 := by norm_num [outlet,second]
  rw [weak_outlet hx,recv_zero,ht]
  unfold hiRate loRate nominalR recv
  constructor <;> field_simp
  ring

theorem value_zero (h : Exact q y a m) : profile q y 0 = a := by
  obtain ⟨hd,hg⟩ := donor_projections h.q_pos h.q_lt
  obtain ⟨hr,hh⟩ := recv_projections h.y_pos
  unfold profile
  rw [hd,hg,hr,hh]
  exact (ratio_contact h h.q_pos h.q_lt h.y_pos h.y_lt).2.mpr ⟨rfl,rfl⟩

end Sharp
