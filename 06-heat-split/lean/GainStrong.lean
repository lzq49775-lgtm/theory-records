import GainRefined

noncomputable section
namespace Gain
open HeatSplit Bridge
variable {t : ℝ} {k : ℕ} {v : S}

/-- The full high/low flow ratio multiplies the secant. Keeping the
flow-ratio term in the high marginal gives a second improvement. -/
theorem atom_refined (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    1-v.E ≤ t*(4*v.p-2*v.b) ∧
    (1-t)*(1-v.E)^2+2*t*(1-v.E) ≤ 2*(1-v.J) := by
  induction h with
  | start _ q =>
    have hq : q.R ≤ 2*t*q.r := by
      linarith only [q.link,mul_nonneg q.Rp.le (sub_nonneg.mpr q.rb.le),
        mul_nonneg q.Rp.le (mul_nonneg ht.le q.rp.le)]
    dsimp [seed]
    exact ⟨by linarith only [hq],
      by linarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg q.R)]⟩
  | @next j w q hw ih =>
    obtain ⟨hz,_,hE,_⟩ := atom_geometry ht hb hw
    have hq : q.R ≤ 2*t*q.r := by
      linarith only [q.link,mul_nonneg q.Rp.le (sub_nonneg.mpr q.rb.le),
        mul_nonneg q.Rp.le (mul_nonneg ht.le q.rp.le)]
    have h0 := (atom_log ht hb hw).1
    have h1 := (atom_geometry ht hb (Atom.next q hw)).2.2.1
    dsimp [shift] at h1 ⊢
    rw [hz]
    constructor
    · linarith only [ih.1,hq,mul_le_mul_of_nonneg_left hE.le q.Rp.le,
        mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr q.rb.le) h0)]
    · linarith only [mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr q.Rb.le),
        mul_nonneg (sub_nonneg.mpr hb.le) (mul_nonneg q.Rp.le
          (mul_nonneg (sub_nonneg.mpr hE.le) (sub_nonneg.mpr h1.le)))]

theorem mix_refined (ht : 0 < t) (hb : t < 1) (h : Mix t k v) (a : ℝ) :
    v.z-v.E ≤ 4*t*v.p ∧
    (1-t)*(2*a*(v.z-v.E)-a^2*v.z)+2*t*(v.z-v.E) ≤ 2*(v.z-v.J) := by
  induction h with
  | empty => simp [nil]
  | @add w u d _ hd hu ih =>
    obtain ⟨h1,h2⟩ := atom_refined ht hb hu
    have hz := (atom_geometry ht hb hu).1
    have h3 : u.z-u.E ≤ 4*t*u.p := by
      rw [hz]
      linarith only [h1,mul_nonneg ht.le (atom_log ht hb hu).1]
    have h4 : (1-t)*(2*a*(u.z-u.E)-a^2*u.z)+2*t*(u.z-u.E) ≤ 2*(u.z-u.J) := by
      rw [hz]
      linarith only [h2,mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg (a-(1-u.E)))]
    dsimp [plus]
    exact ⟨by linarith only [ih.1,mul_le_mul_of_nonneg_left h3 hd.le],
      by linarith only [ih.2,mul_le_mul_of_nonneg_left h4 hd.le]⟩

theorem receiver_refined (ht : 0 < t) (hb : t < 1) (h : Mix t k v) (hz : 0 < v.z)
    (hj : 0 ≤ v.z-v.J) :
    rise t*(v.z-v.E)^3+2*(v.z-v.E)^2*v.z ≤ 8*v.p*(v.z-v.J)*v.z := by
  let a := (v.z-v.E)/v.z
  have he : (2*a*(v.z-v.E)-a^2*v.z)*v.z = (v.z-v.E)^2 := by
    unfold a; field_simp; ring
  obtain ⟨h1,h2⟩ := mix_refined ht hb h a
  have h3 : (1-t)*(v.z-v.E)^2+2*t*(v.z-v.E)*v.z ≤ 2*(v.z-v.J)*v.z := by
    linarith only [mul_le_mul_of_nonneg_right h2 hz.le,congrArg ((1-t)*·) he]
  have h4 := (support ht hb h 0).2.2.1
  rw [rise,div_mul_eq_mul_div,div_add' _ _ _ ht.ne', div_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h4),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hj hz.le)]

variable {n c x y : ℝ} {l : List Stage}

theorem receiver_strong (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) (hne : 0 < l.length) (hs : score l x = c) :
    (sec c l x y)^3+2*(sec c l x y)^2*costLo c l x y ≤
    8*(marginal l y/c)*costLo c l x y := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  have hu := decompose hxy hy hl hh
  have hh0 : 0 ≤ (run l x).t-(obs (x/y) (run l x) (run l y)).J := by
    dsimp [obs]; rw [sub_sub_cancel]; exact (half_pos (positive_score hh hne)).le
  have hb := receiver_refined (div_pos hx hy) ((div_lt_one hy).mpr hxy) hu (temp_pos hl hne) hh0
  have he : rise (x/y) = (y-x)/x := by unfold rise; field_simp
  rw [he] at hb
  change (run l x).P/2 = c at hs
  dsimp [obs] at hb
  rw [hs,sub_sub_cancel,div_mul_eq_mul_div,div_add' _ _ _ hx.ne',div_le_iff₀ hx] at hb
  rw [sec_eq hc hx hxy hl hh]
  unfold costLo heat marginal
  rw [(unit_state hl).2.1]
  dsimp [obs]
  rw [div_pow,div_pow,← mul_div_assoc 2,div_mul_div_comm,← mul_div_assoc 8,div_mul_div_comm,
    div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (y-x)*c^5 by positivity)]

/-- A homogeneous cubic estimate valid for all positive receiver slopes. -/
theorem cubic_strong (hn : 2 ≤ n) {r D R m M : ℝ}
    (hD : 0 ≤ D) (hR : 0 ≤ R) (h0 : r^2 ≤ 4*sigma*R)
    (h1 : r^3+2*r^2*R ≤ 8*m*R) (h2 : m ≤ M) (h3 : M ≤ (kappa*n+1)*D^2) :
    r^3*(2*sigma+r) ≤ 2*sigma*(innerBound n*(D+R))^3 := by
  obtain ⟨hp,he⟩ := inner_spec hn
  have hs := sigma_pos
  have h4 : 27*D^2*R ≤ 4*(D+R)^3 := by
    linarith only [mul_nonneg (sq_nonneg (D-2*R)) (show 0 ≤ 4*D+R by positivity)]
  have h5 : r^3+2*r^2*R ≤ (innerBound n*(D+R))^3 := by
    linarith only [h1,mul_le_mul_of_nonneg_right (h2.trans h3) hR,
      congrArg (· * (D^2*R)) he,
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ (innerBound n)^3 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h5 hs.le,mul_le_mul_of_nonneg_left h0 (sq_nonneg r)]

def peak (a z : ℝ) := min 1 (2*a + Real.sqrt (4*a^2+3*z*a))
def factor (a z : ℝ) :=
  (((peak a z-a)^3*z)/((peak a z)^3*(z+peak a z))) ^ ((3:ℝ)⁻¹)

theorem peak_bounds {a z : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hz : 0 < z) :
    a ≤ peak a z ∧ peak a z ≤ 1 ∧
    ∀ r : ℝ, r ≤ 1 → (r-peak a z)*((peak a z)^2-4*a*peak a z-3*z*a) ≥ 0 := by
  let b := 2*a+Real.sqrt (4*a^2+3*z*a)
  have he : b^2-4*a*b-3*z*a = 0 := by
    unfold b
    linarith only [Real.sq_sqrt (show 0 ≤ 4*a^2+3*z*a by positivity)]
  have h2 : 4*a ≤ b := by
    unfold b
    nlinarith [Real.sq_sqrt (show 0 ≤ 4*a^2+3*z*a by positivity),
      Real.sqrt_nonneg (4*a^2+3*z*a)]
  change a ≤ min 1 b ∧ _
  refine ⟨le_min h1 (by linarith),min_le_left _ _, ?_⟩
  intro r hr
  change 0 ≤ (r-min 1 b)*((min 1 b)^2-4*a*min 1 b-3*z*a)
  rcases le_total 1 b with h | h
  · rw [min_eq_left h]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by linarith only [he,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b+1-4*a by linarith)])
  · rw [min_eq_right h,he,mul_zero]

theorem factor_spec {a z : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hz : 0 < z) :
    0 ≤ factor a z ∧ (factor a z)^3 * ((peak a z)^3*(z+peak a z)) = (peak a z-a)^3*z := by
  have hp := (peak_bounds ha h1 hz).1
  have hq := ha.trans_le hp
  have hd : 0 < (peak a z)^3*(z+peak a z) := by positivity
  have hh : 0 ≤ (peak a z-a)^3*z/((peak a z)^3*(z+peak a z)) := by
    have := sub_nonneg.mpr hp
    positivity
  have he := Real.rpow_inv_natCast_pow hh (show (3:ℕ) ≠ 0 by decide)
  norm_num at he
  rw [one_div] at he
  unfold factor
  exact ⟨by positivity, by rw [he,div_mul_cancel₀ _ hd.ne']⟩

/-- Cubic rational optimization, proved by polynomial comparison at the peak. -/
theorem peak_ineq {a z r p : ℝ} (hz : 0 < z) (ha : 0 < a) (hr : a ≤ r)
    (hp : a ≤ p) (hc : 0 ≤ (r-p)*(p^2-4*a*p-3*z*a)) :
    (r-a)^3 * (p^3*(z+p)) ≤ (p-a)^3 * (r^3*(z+r)) := by
  let u := 3*r*(p+z)+p*(r-p)
  have h0 := ha.trans_le hp
  have h1 := ha.trans_le hr
  have hs := sub_nonneg.mpr hr
  have ht := sub_nonneg.mpr hp
  have h2 : 3*(z+p)*p*(r-a) ≤ (p-a)*u := by unfold u; linarith only [hc]
  have h3 : u^3 ≤ (3*r)^3*(p+z)^2*(r+z) := by
    unfold u
    have hs' : 0 ≤ (p^2-5*r*(p+z))^2+p^2*r*z+2*r^2*(p+z)^2 := by positivity
    linarith only [mul_nonneg (sq_nonneg (p-r)) hs']
  apply le_of_mul_le_mul_left _ (show 0 < 27*(z+p)^2 by positivity)
  linarith only [pow_le_pow_left₀ (by positivity) h2 3,
    mul_le_mul_of_nonneg_left h3 (pow_nonneg ht 3)]

theorem factor_bound {a z r X : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hz : 0 < z)
    (hr : a ≤ r) (hr1 : r ≤ 1) (hx : 0 ≤ X)
    (hc : r^3*(z+r) ≤ z*X^3) : r-a ≤ factor a z*X := by
  obtain ⟨hp,_,hh⟩ := peak_bounds ha h1 hz
  obtain ⟨hf,he⟩ := factor_spec ha h1 hz
  have hp' := ha.trans_le hp
  have ht := sub_nonneg.mpr hp
  have h2 := peak_ineq hz ha hr hp (hh _ hr1)
  have h3 : (r-a)^3 ≤ (factor a z*X)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < (peak a z)^3*(z+peak a z) by positivity)
    linarith only [h2,congrArg (· * X^3) he, mul_le_mul_of_nonneg_left hc (pow_nonneg ht 3)]
  by_contra! hbad
  exact (not_lt.mpr h3) (pow_lt_pow_left₀ hbad (by positivity) (by decide))

def strongBound (n : ℝ) := factor (2/n) (2*sigma)*innerBound n

theorem strong_nonneg (hn : 2 ≤ n) : 0 ≤ strongBound n := by
  have hp : 0 < n := by linarith
  have hz := sigma_pos
  exact mul_nonneg (factor_spec (by positivity) ((div_le_one hp).mpr hn) (by positivity)).1
    (inner_spec hn).1.le

theorem strong_le_refined (hn : 2 ≤ n) : strongBound n ≤ refinedBound n := by
  have hp : 0 < n := by linarith
  have hz := sigma_pos
  unfold strongBound refinedBound
  apply mul_le_mul_of_nonneg_right _ (inner_spec hn).1.le
  let a := 2/n
  let z := 2*sigma
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one hp).mpr hn
  have hz' : 0 < z := by unfold z; positivity
  obtain ⟨h1,h2,_⟩ := peak_bounds ha hb hz'
  have h3 := (factor_spec ha hb hz').2
  have hp' := ha.trans_le h1
  have h4 : peak a z-a ≤ (1-a)*peak a z := by
    linarith only [mul_le_mul_of_nonneg_left h2 ha.le]
  have h5 : (factor a z)^3 ≤ (1-a)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < (peak a z)^3*(z+peak a z) by positivity)
    rw [h3]
    have h6 := pow_le_pow_left₀ (sub_nonneg.mpr h1) h4 3
    linarith only [mul_le_mul h6 (le_add_of_nonneg_right hp'.le : z ≤ z+peak a z)
      hz'.le ((pow_nonneg (sub_nonneg.mpr h1) 3).trans h6)]
  by_contra! hbad
  exact (not_lt.mpr h5) (pow_lt_pow_left₀ hbad (sub_nonneg.mpr hb) (by decide))

theorem pair_strong (hn : 2 ≤ n) {d r D R m M : ℝ} (hd : 2/n ≤ d) (hr : r ≤ 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (h0 : r^2 ≤ 4*sigma*R)
    (h1 : r^3+2*r^2*R ≤ 8*m*R) (h2 : m ≤ M) (h3 : M ≤ (kappa*n+1)*D^2) :
    r-d ≤ strongBound n*(D+R) := by
  have hp : 0 < n := by linarith
  have hz := sigma_pos
  have hb := (inner_spec hn).1
  rcases le_total r (2/n) with he | he
  · exact (sub_nonpos.mpr (he.trans hd)).trans
      (mul_nonneg (strong_nonneg hn) (add_nonneg hD hR))
  rw [strongBound,mul_assoc]
  exact (sub_le_sub_left hd r).trans
    (factor_bound (by positivity) ((div_le_one hp).mpr hn) (by positivity)
      he hr (by positivity) (cubic_strong hn hD hR h0 h1 h2 h3))

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {L : ι → List Stage} {X Y : ι → ℝ} {b : ι → List Tube}

theorem finite_inner_strong (h : Nominal L X n c) (g : Compare L X Y)
    (ho : Ordered L X Y) :
    (total L Y-total L X)/total L X ≤ strongBound n := by
  have hm := strong_nonneg h.n_min
  have he : total L Y ≤ (1+strongBound n)*total L X := by
    apply network_of_pairs h g hm
    intro i j hi hj
    have hc := h.c_pos
    have hd := (sec_bounds h.n_min hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.nonempty i) (h.length i)).2.2 (h.equal i)
    have hr := (sec_bounds h.n_min hc (h.pos j) hj (h.hot j) (g.hot j)
      (h.nonempty j) (h.length j)).2.1 (h.equal j)
    have h0 := (receiver_physical hc (h.pos j) hj (h.hot j) (g.hot j)
      (h.nonempty j) (h.equal j)).1
    have h1 := receiver_strong hc (h.pos j) hj (h.hot j) (g.hot j) (h.nonempty j) (h.equal j)
    have h3 := (donor_physical hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.length i) (h.equal i)).2
    exact pair_strong h.n_min hd hr
      (div_pos (heat_pos (h.pos i) (h.hot i) (h.nonempty i)) (mul_pos (sub_pos.mpr hi) hc)).le
      (div_pos (heat_pos (h.pos j) (h.hot j) (h.nonempty j)) (mul_pos (sub_pos.mpr hj) hc)).le
      h0 h1 (div_le_div_of_nonneg_right (ho i j hi hj) hc.le) h3
  rw [div_le_iff₀ (total_pos h)]
  linarith only [he]

theorem attained_gain_strong (h : Nominal (model b) X n c)
    (hy : IsMaxOn (total (model b)) (domain b X) Y) (hf : Y ∈ domain b X) :
    (total (model b) Y-total (model b) X)/total (model b) X ≤
      min (anyBound n) (strongBound n) :=
  le_min (finite_gain h (admissible hf))
    (finite_inner_strong h (admissible hf) (attained_order hy hf))

end Gain
