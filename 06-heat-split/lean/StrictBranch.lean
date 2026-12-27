import SharpDomain

/-! Keep a strictly positive slack from the final exchanger of a
nondecreasing-flow branch. Its size depends only on the original state. -/
noncomputable section
namespace Sharp
open HeatSplit Gain Bridge Three

variable {q y a m t x z : ℝ} {l : List Stage}

/-- Final exchanger duty at the starting flow times its residual fraction. -/
def credit : List Stage → ℝ → ℝ
  | [], _ => 0
  | s::l, x => x*(frac s x*(s.H-(run l x).t))*(1-frac s x)

theorem credit_bounds (hx : 0 < x) (hl : Heating l x) (hn : 0 < l.length) :
    0 < credit l x ∧ credit l x ≤ heat l x := by
  cases l with
  | nil => cases hn
  | cons s l =>
    have hv : heat (s::l) x = x*(run (s::l) x).t := (unit_state hl).2.1
    obtain ⟨hl,ht,hr,hb,_⟩ := hl
    have hp := mul_pos hx (mul_pos hr (sub_pos.mpr ht))
    rw [credit,hv]
    refine ⟨mul_pos hp (sub_pos.mpr hb),?_⟩
    simp only [run,step]
    linarith only [mul_pos hp hr,mul_nonneg hx.le (unit_state hl).2.2]

/-- The low-flow duty coefficient for a newly inserted unit rise can be
reduced from 1 to r by using just the 100 vertex and the fraction chord. -/
theorem seed_slack (h : Exact q y a m) (ht : 0 < t) (hb : t < 1) (s : Ratio t) :
    (1-t)*((seed s).z-(seed s).E-m*(seed s).p) ≤ a*t*s.r := by
  let u := (1-t)/(1+t)
  have hu : 0 < u := div_pos (sub_pos.mpr hb) (by positivity)
  have hb' : u < 1 := (div_lt_one (by positivity : 0 < 1+t)).mpr (by linarith)
  have he : (1-t)*(1+u) = 2*u := by unfold u; field_simp; ring
  have hc : s.R ≤ (1-u)*s.r := (slot s hb he ht).chord
  have hg := receiver_vertices h hu hb' (u:=1) (v:=0) (w:=0)
    (.inr rfl) (.inl rfl) (.inl rfl)
  unfold gapR half prodE at hg
  dsimp only [seed]
  apply le_of_mul_le_mul_left _ (show 0 < 1+u by positivity)
  linarith only [mul_nonneg hg s.rp.le,mul_le_mul_of_nonneg_left hc hu.le,
    congrArg (· * ((s.R-m*s.r)/2+a*s.r)) he]

theorem mix_slack (h : Exact q y a m) (ht : 0 < t) (hb : t < 1)
    {k : ℕ} {v : Gain.S} (hv : Mix t k v) (hk : k+1 ≤ 3)
    (s : Ratio t) {d : ℝ} (hd : 0 < d) :
    let w := plus (shift s v) d (seed s)
    (1-t)*(w.z-w.E-m*w.p) ≤ a*t*(w.z-d*(1-s.r)) := by
  have hs := (mix_bounds h ht hb (hv.shifted s) hk).1
  have hn := mul_le_mul_of_nonneg_left (seed_slack h ht hb s) hd.le
  dsimp only [plus] at *
  rw [show (seed s).z = 1 from rfl] at hn ⊢
  linarith only [hs,hn]

theorem increasing_slack (h : Exact q y a m) (hx : 0 < x) (hxz : x < z)
    (hl : Heating l x) (hh : Heating l z) (hk : l.length ≤ 3) :
    heat l z-(1+a)*heat l x+a*credit l x ≤ m*(z-x)*score l x := by
  have hz := hx.trans hxz
  have hr := div_pos hx hz
  have hb := (div_lt_one hz).mpr hxz
  have hl' := (unit_state hl).2.1
  have hh' := (unit_state hh).2.1
  cases l with
  | nil => simp [heat,score,run,credit]
  | cons s l =>
    obtain ⟨hl,ht,h1,h2,ps⟩ := hl
    obtain ⟨hh,_,h3,h4,_⟩ := hh
    let r : Ratio (x/z) := ⟨frac s x,frac s z,h1,h2,h3,h4,ratio_link hz h1 h3⟩
    let d := frac s x*(s.H-(run l x).t)
    let v := obs (x/z) (run (s::l) x) (run (s::l) z)
    have he : (1-x/z)*(v.z-v.E-m*v.p) ≤ a*(x/z)*(v.z-d*(1-r.r)) := by
      unfold v
      rw [run,run,step_mix ps (unit_state hl).1 (unit_state hh).1 hb r rfl rfl]
      exact mix_slack h hr hb (decompose hxz hz hl hh) hk r (mul_pos h1 (sub_pos.mpr ht))
    rw [show 1-x/z = (z-x)/z by field_simp,div_mul_eq_mul_div,← mul_div_assoc,
      div_mul_eq_mul_div,div_le_div_iff_of_pos_right hz] at he
    have hE : (z-x)*v.E = z*(v.z-(run (s::l) z).t) := by
      dsimp [v,obs]
      rw [show 1-x/z = (z-x)/z by field_simp]
      have hd := sub_pos.mpr hxz
      field_simp; ring
    unfold heat
    rw [hl',hh']
    change z*(run (s::l) z).t-(1+a)*(x*v.z)+a*(x*d*(1-r.r)) ≤ m*(z-x)*v.p
    linarith only [he,hE]

theorem nondecreasing_slack (h : Exact q y a m) (hx : 0 < x) (hxz : x ≤ z)
    (hl : Heating l x) (hh : Heating l z) (hn : 0 < l.length) (hk : l.length ≤ 3) :
    heat l z-(1+a)*heat l x+a*credit l x ≤ m*(z-x)*score l x := by
  rcases hxz.eq_or_lt with rfl | hp
  · linarith only [mul_le_mul_of_nonneg_left (credit_bounds hx hl hn).2 h.a_pos.le]
  · exact increasing_slack h hx hp hl hh hk

end Sharp
