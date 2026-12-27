import GainStrong

noncomputable section
namespace Gain
open HeatSplit Bridge

variable {t n : ℝ} {v : S} {k : ℕ}

def rho (t : ℝ) := 2*t/(1+t)
def tailLoss (t : ℝ) := (1-rho t)^2/2

theorem rho_spec (ht : 0 < t) (hb : t < 1) :
    0 < rho t ∧ rho t ≤ 1 ∧ rho t = (1+rho t)*cap t := by
  unfold rho cap
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),
    by field_simp; ring⟩

/-- Keeping both potentials implements the finite geometric-sum remainder
without an extremum argument over component parameters. -/
theorem atom_length (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    v.c ≤ (k-tailLoss t)*cap t*temp t v ∧
    v.c-rho t*v.a ≤ (k-tailLoss t-rho t)*cap t*temp t v := by
  obtain ⟨hr,hr1,he⟩ := rho_spec ht hb
  have hc := cap_pos ht
  have hd : 0 ≤ 1-rho t := by linarith
  induction h with
  | start j q =>
    have hq : q.R ≤ rho t := (le_div_iff₀ (by positivity : 0 < 1+t)).mpr
      (ratio_bounds ht hb q).2.1
    have hT := atom_temp ht hb (Atom.start j q)
    have h0 : 0 ≤ (j:ℝ)*cap t := by positivity
    have h1 : (1-rho t)*(rho t/2) = (1-tailLoss t-rho t)*cap t := by
      unfold tailLoss
      linarith only [he,congrArg (rho t*·) he]
    have h2 : rho t/2 ≤ (1-tailLoss t)*cap t := by
      unfold tailLoss
      linarith only [he,mul_nonneg hr.le (mul_nonneg hd hc.le)]
    have hs : (seed q).c = q.R/2*temp t (seed q) := rfl
    have ha : (seed q).a = (seed q).c := rfl
    rw [ha,hs,Nat.cast_add,Nat.cast_one]
    refine ⟨mul_le_mul_of_nonneg_right (by linarith only [h0,hq,h2]) hT.le, ?_⟩
    rw [← one_sub_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hT.le
    linarith only [h0,h1,mul_le_mul_of_nonneg_left hq hd]
  | @next j w q hw ih =>
    have hq : q.R ≤ rho t := (le_div_iff₀ (by positivity : 0 < 1+t)).mpr
      (ratio_bounds ht hb q).2.1
    have he0 := (atom_geometry ht hb hw).2.1
    let T := temp t (shift q w)
    have hD := mul_nonneg q.Rp.le (mul_nonneg (sub_nonneg.mpr hb.le) he0.le)
    have hT : temp t w ≤ T := by dsimp [T,temp,shift]; linarith only [hD]
    have haT := (atom_cap ht hb hw).2.1
    have hm1 : temp t w ≤ w.z-(1-q.R/2)*(1-t)*w.E := by
      dsimp [temp]; linarith only [hD]
    have hm2 : w.z-(1-q.R/2)*(1-t)*w.E ≤ T := by
      dsimp [T,temp,shift]; linarith only [hD]
    have hx : (shift q w).a ≤ rho t*(T-w.a) :=
      mul_le_mul hq (by linarith only [hm2]) (sub_nonneg.mpr (haT.trans hm1)) hr.le
    have hj : (1:ℝ) ≤ j := by cases hw <;> simp
    have hd0 : 0 ≤ (j:ℝ)-tailLoss t-rho t := by unfold tailLoss; nlinarith
    have hd1 : 0 ≤ (j:ℝ)-tailLoss t := by linarith
    have h0 := ih.1.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have h1 := ih.2.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have h2 : w.c+(shift q w).a ≤ (j+1-tailLoss t)*cap t*T := by
      linarith only [h1,hx,congrArg (· * T) he]
    rw [Nat.cast_add,Nat.cast_one]
    refine ⟨h2, ?_⟩
    change w.c+(shift q w).a-rho t*(shift q w).a ≤ _*T
    linarith only [mul_le_mul_of_nonneg_left h0 hr.le,mul_le_mul_of_nonneg_left h2 hd]

theorem mix_length (ht : 0 < t) (hb : t < 1) (h : Mix t k v) :
    v.c ≤ (k-tailLoss t)*cap t*temp t v := by
  induction h with
  | empty => simp [temp,nil]
  | @add w u d _ hd hu ih =>
    have h1 := (atom_length ht hb hu).1
    unfold temp at ih h1
    dsimp [plus,temp]
    linarith only [ih,mul_le_mul_of_nonneg_left h1 hd.le]

/-- A uniform rational correction to n, affecting only the donor cost. -/
theorem loss_length (ht : 0 < t) (hb : t < 1) (hn : 2 ≤ n) :
    9*(1-t)*(n-tailLoss t)*cap t ≤ 2*(n-4/35) := by
  obtain ⟨hr,hr1,_⟩ := rho_spec ht hb
  let a := 9*(1-t)*cap t/2
  have he : 1-a = (1-3*t)^2/(1+3*t) := by unfold a cap; field_simp; ring
  have h1 : 8/9*(1-2*rho t)^2 ≤ 1-a := by
    rw [he,show 1-2*rho t = (1-3*t)/(1+t) by unfold rho; field_simp; ring]
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg ((1-3*t)^2)]
  have h2 : 3/2 ≤ n-tailLoss t := by unfold tailLoss; nlinarith
  have h3 : 4/35 ≤ 4/3*(1-2*rho t)^2+tailLoss t := by
    unfold tailLoss; linarith only [sq_nonneg (35*rho t-19)]
  have h4 : 4/35 ≤ (1-a)*(n-tailLoss t)+tailLoss t := by
    linarith only [h3,mul_le_mul h1 h2 (by norm_num) ((by positivity : 0 ≤ 8/9*(1-2*rho t)^2).trans h1)]
  unfold a at h4; linarith only [h4]

theorem donor_length_mix (ht : 0 < t) (hb : t < 1) (h : Mix t k v)
    (hn : 2 ≤ n) (hk : (k:ℝ) ≤ n) (hT : 0 ≤ temp t v) :
    9*(1-t)*v.c ≤ 2*(n-4/35)*temp t v := by
  have hm := cap_pos ht
  have hi := mix_length ht hb h
  have h1 : v.c ≤ (n-tailLoss t)*cap t*temp t v :=
    hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hk _) hm.le) hT)
  linarith only [mul_le_mul_of_nonneg_right (loss_length ht hb hn) hT,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb.le)]

variable {x y c : ℝ} {l : List Stage}

theorem length_donor (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) (hn : 2 ≤ n)
    (hk : (l.length:ℝ) ≤ n) (hs : score l y = c) :
    9 ≤ 2*(n-4/35)*costHi c l x y := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  have ht := div_pos hx hy
  have hb := (div_lt_one hy).mpr hxy
  have hu := decompose hxy hy hl hh
  have hT : 0 ≤ temp (x/y) (obs (x/y) (run l x) (run l y)) := by
    rw [obs_temp hb]; exact (unit_state hh).2.2
  have ha := donor_length_mix ht hb hu hn hk hT
  rw [obs_temp hb,show 1-x/y = (y-x)/y by field_simp] at ha
  change (run l y).P/2 = c at hs
  dsimp [obs] at ha
  rw [hs,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hy] at ha
  unfold costHi heat
  rw [(unit_state hh).2.1,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [ha]

def scale (n : ℝ) := (n-4/35)/n
def lengthBound (n : ℝ) := scale n*anyBound (n/scale n)

theorem scale_spec (hn : 2 ≤ n) :
    0 < scale n ∧ scale n ≤ 1 ∧ 2 ≤ n/scale n ∧ scale n*n = n-4/35 := by
  have hp : 0 < n := by linarith
  have hs : 0 < scale n := div_pos (by linarith) hp
  have hu : scale n ≤ 1 := (div_le_one hp).mpr (by linarith)
  exact ⟨hs,hu,(le_div_iff₀ hs).mpr (by linarith),div_mul_cancel₀ _ hp.ne'⟩

theorem length_spec (hn : 2 ≤ n) :
    0 < lengthBound n ∧
    9/(2*(n-4/35))*lengthBound n^2+2/n*lengthBound n = sigma := by
  obtain ⟨hs,_,h1,he⟩ := scale_spec hn
  obtain ⟨hp,h2⟩ := any_spec h1
  have hn0 : 0 < n := by linarith
  refine ⟨mul_pos hs hp, ?_⟩
  unfold lengthBound
  rw [← he]
  rw [← mul_div_assoc,eq_div_iff hs.ne'] at h2
  field_simp
  linarith only [congrArg (· * (scale n*n)) h2]

theorem length_lt (hn : 2 ≤ n) : lengthBound n < anyBound n := by
  obtain ⟨hs,_,h1,_⟩ := scale_spec hn
  obtain ⟨hp,h2⟩ := any_spec h1
  obtain ⟨hm,h3⟩ := any_spec hn
  have h4 : scale n < 1 := (div_lt_one (by linarith : 0 < n)).mpr (by linarith)
  rw [← mul_div_assoc,eq_div_iff hs.ne'] at h2
  unfold lengthBound
  by_contra! hbad
  have h5 := pow_le_pow_left₀ hm.le hbad 2
  have h6 : (scale n * anyBound (n / scale n))^2 <
      scale n * anyBound (n / scale n)^2 := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  linarith only [hbad,h2,h3,h5,h6]

theorem pair_length (hn : 2 ≤ n) {d r D R : ℝ} (hd : 2/n ≤ d)
    (hD : 9 ≤ 2*(n-4/35)*D) (hr : r^2 ≤ 4*sigma*R) :
    r-d ≤ lengthBound n*(D+R) := by
  obtain ⟨hs,_,h1,he⟩ := scale_spec hn
  have h0 := (div_le_iff₀ (by linarith : 0 < n)).mp hd
  have h2 : 2 ≤ n/scale n*(scale n*d) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hs.ne',mul_comm]; exact h0
  have h3 : 9 ≤ 2*(n/scale n)*(scale n^2*D) := by
    rw [show 2*(n/scale n)*(scale n^2*D) = 2*(scale n*n)*D by field_simp; ring,he]
    exact hD
  have h4 : (scale n*r)^2 ≤ 4*sigma*(scale n^2*R) := by
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (scale n))]
  unfold lengthBound
  apply le_of_mul_le_mul_left _ hs
  linarith only [pair_any h1 h2 h3 h4]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {L : ι → List Stage} {X Y : ι → ℝ} {b : ι → List Tube}

theorem finite_length (h : Nominal L X n c) (g : Compare L X Y) :
    (total L Y-total L X)/total L X ≤ lengthBound n := by
  have he : total L Y ≤ (1+lengthBound n)*total L X := by
    apply network_of_pairs h g (length_spec h.n_min).1.le
    intro i j hi hj
    have hc := h.c_pos
    have hd := (sec_bounds h.n_min hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.nonempty i) (h.length i)).2.2 (h.equal i)
    exact pair_length h.n_min hd
      (length_donor hc (g.pos i) hi (g.hot i) (h.hot i) h.n_min (h.length i) (h.equal i))
      (receiver_physical hc (h.pos j) hj (h.hot j) (g.hot j) (h.nonempty j) (h.equal j)).1
  rw [div_le_iff₀ (total_pos h)]
  linarith only [he]

theorem supremum_length (h : Nominal L X n c) {D : Set (ι → ℝ)}
    (hd : D.Nonempty) (hg : ∀ y ∈ D, Compare L X y) :
    (sSup (total L '' D)-total L X)/total L X ≤ lengthBound n := by
  rw [div_le_iff₀ (total_pos h),sub_le_iff_le_add]
  apply csSup_le (hd.image _)
  rintro _ ⟨y,hy,rfl⟩
  exact sub_le_iff_le_add.mp ((div_le_iff₀ (total_pos h)).mp (finite_length h (hg y hy)))

theorem attained_length (h : Nominal (model b) X n c)
    (hy : IsMaxOn (total (model b)) (domain b X) Y) (hf : Y ∈ domain b X) :
    (total (model b) Y-total (model b) X)/total (model b) X ≤
      min (lengthBound n) (strongBound n) :=
  le_min (finite_length h (admissible hf))
    (finite_inner_strong h (admissible hf) (attained_order hy hf))

end Gain
