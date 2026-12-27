import ThreeRoot

noncomputable section
namespace Three

def Dpoly (x a m : ℝ) :=
  a*(1+x)*(1+x+x^2) + x*(x^2+2*x+2) - 3*m*x*(1-x^3)
def Rpoly (x a m : ℝ) := 2*x*(m-1+x^2)+(1-x)*a

def kernel (x q : ℝ) := 3*x^2*q^2+4*x^2*q+2*x^2+2*x*q^3+
  8*x*q^2+4*x*q+x+q^4+4*q^3+6*q^2+2*q+2

def donor (x : ℝ) := (x^2+2*x+2)/(3*(1-x^3))
def nominalD (x : ℝ) := (1/x+2/(1-x))/3
def recv (x : ℝ) := 1-x^2
def nominalR (x : ℝ) := (1-x)/(2*x)
def ratio (x z : ℝ) := (recv z-donor x)/(nominalD x+nominalR z)

variable {q y a m x z : ℝ}

theorem squareD (h : Exact q y a m) (x : ℝ) :
    Dpoly x a m * W q = (x-q)^2*kernel x q := by
  rw [h.donorA,h.donorM]
  have hw := h.W_pos
  unfold Dpoly A M
  field_simp
  unfold W P N kernel
  ring

theorem squareR (h : Exact q y a m) (z : ℝ) :
    Rpoly z a m = 2*(z-y)^2*(z+2*y) := by
  rw [h.recvA,h.recvM]; unfold Rpoly B; ring

theorem donor_min (h : Exact q y a m) (hx : 0 < x) :
    0 ≤ Dpoly x a m ∧ (Dpoly x a m = 0 ↔ x = q) := by
  have hq := h.q_pos
  have hp : 0 < kernel x q := by unfold kernel; positivity
  have he := squareD h x
  have hw := h.W_pos
  have hn : 0 ≤ Dpoly x a m * W q := by rw [he]; positivity
  refine ⟨nonneg_of_mul_nonneg_left hn hw, ?_⟩
  have h0 : Dpoly x a m * W q = 0 ↔ (x-q)^2*kernel x q = 0 := by rw [he]
  simpa only [mul_eq_zero,or_iff_left hw.ne',or_iff_left hp.ne',sq_eq_zero_iff,sub_eq_zero] using h0

theorem receiver_min (h : Exact q y a m) (hz : 0 < z) :
    0 ≤ Rpoly z a m ∧ (Rpoly z a m = 0 ↔ z = y) := by
  have hy := h.y_pos
  rw [squareR h]
  refine ⟨by positivity, ?_⟩
  simp [mul_eq_zero,(by positivity : 0 < z+2*y).ne',sq_eq_zero_iff, sub_eq_zero]

theorem numeratorD (hx : 0 < x) (hb : x < 1) (a m : ℝ) :
    (donor x+a*nominalD x-m)*(3*x*(1-x^3)) = Dpoly x a m := by
  have hp := sub_pos.mpr hb
  have hq : 0 < 1-x^3 := sub_pos.mpr (pow_lt_one₀ hx.le hb (by decide))
  unfold donor nominalD Dpoly
  field_simp; ring

theorem numeratorR (hz : 0 < z) (a m : ℝ) :
    (m-(recv z-a*nominalR z))*(2*z) = Rpoly z a m := by
  unfold recv nominalR Rpoly
  field_simp; ring

theorem donor_contact (h : Exact q y a m) (hx : 0 < x) (hb : x < 1) :
    m ≤ donor x+a*nominalD x ∧ (donor x+a*nominalD x = m ↔ x = q) := by
  have ht : 0 < 1-x^3 := sub_pos.mpr (pow_lt_one₀ hx.le hb (by decide))
  have hp : 0 < 3*x*(1-x^3) := by positivity
  obtain ⟨ha,he⟩ := donor_min h hx
  rw [← numeratorD hx hb] at ha he
  rw [mul_eq_zero,or_iff_left hp.ne',sub_eq_zero] at he
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left ha hp),he⟩

theorem receiver_contact (h : Exact q y a m) (hz : 0 < z) :
    recv z-a*nominalR z ≤ m ∧ (recv z-a*nominalR z = m ↔ z = y) := by
  have hp : 0 < 2*z := by positivity
  obtain ⟨ha,he⟩ := receiver_min h hz
  rw [← numeratorR hz] at ha he
  rw [mul_eq_zero,or_iff_left hp.ne',sub_eq_zero,eq_comm] at he
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left ha hp),he⟩

theorem ratio_contact (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (hz : 0 < z) (hd : z < 1) :
    ratio x z ≤ a ∧ (ratio x z = a ↔ x = q ∧ z = y) := by
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr hd
  have hp : 0 < nominalD x + nominalR z := by unfold nominalD nominalR; positivity
  obtain ⟨ha,he⟩ := donor_contact h hx hb
  obtain ⟨ha',he'⟩ := receiver_contact h hz
  unfold ratio
  rw [div_le_iff₀ hp,div_eq_iff hp.ne',← he,← he']
  exact ⟨by linarith,fun h0 => ⟨by linarith, by linarith⟩,
    fun h0 => by linarith [h0.1,h0.2]⟩

def envelopeValues : Set ℝ :=
  {r | ∃ x z : ℝ, 0 < x ∧ x < 1 ∧ 0 < z ∧ z < 1 ∧ ratio x z = r}

theorem optimal (h : Exact q y a m) : IsGreatest envelopeValues a := by
  refine ⟨⟨q,y,h.q_pos,h.q_lt,h.y_pos,h.y_lt,
    (ratio_contact h h.q_pos h.q_lt h.y_pos h.y_lt).2.mpr ⟨rfl,rfl⟩⟩,?_⟩
  rintro _ ⟨x,z,hx,hb,hz,hd,rfl⟩
  exact (ratio_contact h hx hb hz hd).1

theorem unique {q' y' a' m' : ℝ} (h : Exact q y a m) (h' : Exact q' y' a' m') :
    q' = q ∧ y' = y ∧ a' = a ∧ m' = m := by
  have ha := (optimal h').unique (optimal h)
  have he := (ratio_contact h' h'.q_pos h'.q_lt h'.y_pos h'.y_lt).2.mpr ⟨rfl,rfl⟩
  obtain ⟨hq,hy⟩ := (ratio_contact h h'.q_pos h'.q_lt h'.y_pos h'.y_lt).2.mp (he.trans ha)
  exact ⟨hq,hy,ha,by rw [h'.recvM,h.recvM,hy]⟩

end Three
