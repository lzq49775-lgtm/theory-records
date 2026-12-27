import PulseThermal.Profile

/-! Transferring a moment inequality from the design exponent to a
competitor. The endpoint-zero and endpoint-one profiles have opposite roles. -/
noncomputable section
open Set
namespace PulseThermal.Robust.Sites

variable {s : Sites} {a b p q : ℝ}

theorem negative_at_match (ha : a ∈ OpenUnit) (hp : p < 1)
    (he : s.F 0 a b p = 0) (h1 : s.F 0 a b 1 = 0) : s.G a b p < 0 := by
  have hx := s.scaled_F a b p
  have hz := s.scaled_F a b 1
  rw [he,zero_div] at hx
  rw [h1,zero_div] at hz
  have hh : s.H (1-a) a 1 ≤ s.H (1-a) a p := by linarith only [hx,hz]
  obtain ⟨x,hx',hx0⟩ := witness_le hp (s.H_cont _ _).continuousOn
    (fun y _ => s.H_diff _ _ y) hh
  have hn := (s.J_mono (sub_pos.mpr ha.2) ha.1 hx'.1).trans_le hx0
  have hi := s.scaled_F_deriv a b p
  rw [he,zero_div,zero_mul,add_zero] at hi
  have hl := hi.trans_lt hn
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos s.mid.1 p),zero_mul] at hl
  exact hl

theorem positive_at_match (ha : a ∈ OpenUnit) (hp : p ∈ OpenUnit)
    (he : s.F 1 a b p = 0) (h1 : s.F 1 a b 1 = 0) : 0 < s.G a b p := by
  have h0 : s.F 1 a b 0 = 0 := by simp [F,blend_self]
  obtain ⟨x,hx,hxg⟩ := witness_ge hp.1 (s.cont 1 a b).continuousOn
    (fun y _ => s.diff _ _ _ y) (h0.trans he.symm).le
  obtain ⟨z,hz,hzg⟩ := witness_ge hp.2 (s.cont 1 a b).continuousOn
    (fun y _ => s.diff _ _ _ y) (he.trans h1.symm).le
  exact s.G_middle ha hx.2 hz.1 hxg hzg

theorem left_above (ha : a ∈ OpenUnit) (hp : p < 1)
    (hg : s.G a b p < 0) (he : s.F 0 a b p ≤ s.F 0 a b 1) (hq : q < p) :
    s.F 0 a b p < s.F 0 a b q := by
  by_contra! h
  obtain ⟨x,hx,hxg⟩ := witness_ge hq (s.cont _ _ _).continuousOn (fun y _ => s.diff _ _ _ y) h
  obtain ⟨z,hz,hzg⟩ := witness_ge hp (s.cont _ _ _).continuousOn (fun y _ => s.diff _ _ _ y) he
  exact not_lt_of_ge hg.le (s.G_middle ha hx.2 hz.1 hxg hzg)

theorem left_below (ha : a ∈ OpenUnit) (hg : 0 < s.G a b p)
    (he : s.F 1 a b p ≤ 0) (hq : 0 < q) (hqp : q < p) : s.F 1 a b q < 0 := by
  by_contra! h
  have h0 : s.F 1 a b 0 = 0 := by simp [F,blend_self]
  obtain ⟨x,hx,hxg⟩ := witness_ge hq (s.cont 1 a b).continuousOn
    (fun y _ => s.diff _ _ _ y) (h0.le.trans h)
  obtain ⟨z,hz,hzg⟩ := witness_le hqp (s.cont 1 a b).continuousOn
    (fun y _ => s.diff _ _ _ y) (he.trans h)
  exact not_lt_of_ge hzg (s.G_middle ha (hx.2.trans hz.1) hz.2 hxg hg.le)

theorem right_above (ha : a ∈ OpenUnit) (hg : 0 < s.G a b p)
    (he : s.F 1 a b p ≤ s.F 1 a b 1) (hpq : p < q) (hq : q < 1) :
    s.F 1 a b p < s.F 1 a b q := by
  by_contra! h
  obtain ⟨x,hx,hxg⟩ := witness_le hpq (s.cont _ _ _).continuousOn (fun y _ => s.diff _ _ _ y) h
  obtain ⟨z,hz,hzg⟩ := witness_ge hq (s.cont _ _ _).continuousOn (fun y _ => s.diff _ _ _ y) (h.trans he)
  exact not_lt_of_ge hxg (s.G_middle ha hx.1 (hx.2.trans hz.1) hg.le hzg)

theorem right_below (ha : a ∈ OpenUnit) (he : s.F 0 a b p ≤ 0)
    (h1 : s.F 0 a b 1 ≤ 0) (hpq : p < q) (hq : q < 1) : s.F 0 a b q < 0 := by
  have hx := div_nonpos_of_nonpos_of_nonneg he (Real.rpow_pos_of_pos s.mid.1 p).le
  have hz := div_nonpos_of_nonpos_of_nonneg h1 (Real.rpow_pos_of_pos s.mid.1 1).le
  rw [s.scaled_F] at hx hz
  have hi := s.H_middle (sub_pos.mpr ha.2) ha.1 hpq hq (sub_nonpos.mp hx) (sub_nonpos.mp hz)
  have hl := (s.scaled_F a b q).trans_lt (sub_neg.mpr hi)
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos s.mid.1 q),zero_mul] at hl
  exact hl

end PulseThermal.Robust.Sites
