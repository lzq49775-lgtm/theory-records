import GainAtoms

noncomputable section
namespace Gain
open Real
variable {t : ℝ} {k : ℕ} {v : S}

/-- Algebraic version of the hyperbolic addition law in §4.2. -/
def qmap (f : ℝ) := (1-f)/(1+f)

theorem qrange {f : ℝ} (hf : 0 ≤ f) (hb : f ≤ 1) : 0 ≤ qmap f ∧ qmap f ≤ 1 := by
  unfold qmap
  exact ⟨div_nonneg (sub_nonneg.mpr hb) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem qprod {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    qmap (f*g)*(1+qmap f*qmap g) = qmap f+qmap g := by
  unfold qmap; field_simp; ring

theorem qstep (ht : 0 < t) (hb : t < 1)
    {f g F G : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hF : 0 ≤ F) (hF' : F ≤ 1) (hG : 0 ≤ G) (hG' : G ≤ 1)
    (ha : t*qmap f ≤ qmap F) (he : t*qmap g = qmap G) :
    t*qmap (f*g) ≤ qmap (F*G) := by
  obtain ⟨hf0,_⟩ := qrange hf hf'
  obtain ⟨hg0,_⟩ := qrange hg hg'
  obtain ⟨hF0,_⟩ := qrange hF hF'
  obtain ⟨hG0,hG1⟩ := qrange hG hG'
  have hq := (qrange (mul_nonneg hf hg) (mul_le_one₀ hf' hg hg')).1
  have hbase : t*qmap (f*g)*(1+t*qmap f*qmap G) ≤ t*qmap f + qmap G := by
    have hh : t*qmap f*qmap G ≤ qmap f*qmap g := by
      rw [← he,show t*qmap f*(t*qmap g) = t^2*(qmap f*qmap g) by ring]
      exact mul_le_of_le_one_left (by positivity) (by nlinarith)
    rw [← he, ← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [← qprod hf hg]
    exact mul_le_mul_of_nonneg_left (by rw [he]; linarith) hq
  apply le_of_mul_le_mul_right _ (show 0 < 1+t*qmap f*qmap G by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 1+qmap F*qmap G by positivity)
  linarith only [mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ 1+qmap F*qmap G),
    congrArg (· * (1+t*qmap f*qmap G)) (qprod hF hG),
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-qmap G^2 by nlinarith)]

theorem atom_q (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    t*qmap v.F ≤ qmap v.E := by
  induction h with
  | start _ q =>
    have hp : 0 < 1+(1-q.r/2) := by linarith [q.rb]
    have hP : 0 < 1+(1-q.R/2) := by linarith [q.Rb]
    dsimp [seed,qmap]
    rw [← mul_div_assoc,div_le_div_iff₀ hp hP]
    linarith only [q.link,mul_nonneg (sub_nonneg.mpr hb.le) (mul_nonneg q.rp.le q.Rp.le)]
  | @next j w q hw ih =>
    obtain ⟨_,he,hE,hf,hfe,_⟩ := atom_geometry ht hb hw
    have hp := sub_pos.mpr q.rb
    have hP := sub_pos.mpr q.Rb
    dsimp [shift]
    rw [mul_comm (1-q.r),mul_comm (1-q.R)]
    refine qstep ht hb hf (hfe.trans hE.le) hp.le (by linarith [q.rp])
      he.le hE.le hP.le (by linarith [q.Rp]) ih ?_
    unfold qmap
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    linarith only [q.link]

def kappa := 3-2*Real.sqrt 2

theorem kappa_lb : 1/6 < kappa := by
  unfold kappa
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem kappa_pos : 0 < kappa := lt_trans (by norm_num) kappa_lb

theorem square_constant (t q : ℝ) :
    (1-t)*q*(1+t*q) ≤ kappa*(1+q)*(1+(2-t)*q) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : kappa*(1+q)*(1+(2-t)*q)-(1-t)*q*(1+t*q) =
      ((Real.sqrt 2-1)+(t+Real.sqrt 2-2)*q)^2 := by
    unfold kappa
    ring_nf
    rw [hs]
    ring
  exact sub_nonneg.mp (h.symm ▸ sq_nonneg _)

theorem atom_temp (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    0 < temp t v := by
  obtain ⟨hz,he,hE,_⟩ := atom_geometry ht hb h
  unfold temp; rw [hz]; nlinarith

/-- (13), without transcendental functions. -/
theorem atom_marginal (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    t*(1-t)*(1-v.F) ≤ 2*kappa*temp t v := by
  obtain ⟨hz,he,hE,hf,hfe,_⟩ := atom_geometry ht hb h
  let q := qmap v.F
  have hq : 0 ≤ q := (qrange hf (hfe.trans hE.le)).1
  have h1 : t*q*(1+v.E) ≤ 1-v.E := (le_div_iff₀ (by positivity)).mp (atom_q ht hb h)
  have h2 : t*(1+(2-t)*q) ≤ temp t v*(1+t*q) := by
    rw [temp,hz]
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb.le)]
  have heq : (1-v.F)*(1+q) = 2*q := by unfold q qmap; field_simp; ring
  have hk := kappa_pos
  apply le_of_mul_le_mul_right _ (show 0 < (1+q)*(1+t*q) by positivity)
  linarith only [congrArg (· * (t*(1-t)*(1+t*q))) heq,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ kappa*(1+q)),
    mul_le_mul_of_nonneg_left (square_constant t q) ht.le]

/-- The high-flow score is small when the low-flow marginal is large. -/
theorem atom_trade (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    v.c*v.E ≤ temp t v*(1-v.E) := by
  induction h with
  | start j q =>
    have hT := atom_temp ht hb (Atom.start j q)
    have hE : (seed q).E ≤ 1 := by dsimp [seed]; linarith [q.Rp]
    have h0 : (seed q).c = temp t (seed q)*(1-(seed q).E) := by
      dsimp [seed,temp]; ring
    rw [h0]
    exact mul_le_of_le_one_right (mul_nonneg hT.le (sub_nonneg.mpr hE)) hE
  | @next j w q hw ih =>
    have hu := Atom.next q hw
    obtain ⟨_,he,hE,_⟩ := atom_geometry ht hb hw
    have hE' := (atom_geometry ht hb hu).2.2.1
    have ha := (atom_cap ht hb hw).1
    let T := temp t (shift q w)
    have hp : 0 < T := atom_temp ht hb hu
    have hD := mul_nonneg q.Rp.le (mul_nonneg (sub_nonneg.mpr hb.le) he.le)
    have hT : temp t w ≤ T := by dsimp [T,temp,shift]; linarith only [hD]
    have ha1 : (shift q w).a ≤ q.R*T := by
      apply mul_le_mul_of_nonneg_left _ q.Rp.le
      dsimp [T,temp,shift]; linarith only [hD,ha]
    have hc := ih.trans (mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hE.le))
    have hs := mul_le_of_le_one_right (mul_nonneg q.Rp.le hp.le) hE'.le
    have hh := mul_le_mul_of_nonneg_right ha1 (atom_geometry ht hb hu).2.1.le
    change (w.c+(shift q w).a)*((1-q.R)*w.E) ≤ T*(1-(1-q.R)*w.E)
    change _*((1-q.R)*w.E) ≤ _*((1-q.R)*w.E) at hh
    change _*((1-q.R)*w.E) ≤ _ at hs
    linarith only [hh,hs,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr q.Rb.le)]

end Gain
