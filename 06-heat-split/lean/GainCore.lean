import Bridge

/-!
Positive decomposition of two operating states of an actual AMTD train.
The smaller flow is x, the larger y, and t = x/y. All variables have
temperature units except the ratios r,R and t.
-/
noncomputable section
namespace Gain
open HeatSplit Bridge

structure Ratio (t : ℝ) where
  r : ℝ
  R : ℝ
  rp : 0 < r
  rb : r < 1
  Rp : 0 < R
  Rb : R < 1
  link : R * (2 - (1-t)*r) = 2*t*r

structure S where
  z : ℝ -- low-flow outlet
  E : ℝ -- z minus the secant
  F : ℝ -- z minus the low-flow marginal
  J : ℝ -- z minus the high-flow marginal
  b : ℝ -- last low-flow half increment
  p : ℝ -- low-flow half score
  a : ℝ -- last high-flow half increment
  c : ℝ -- high-flow half score

variable {t : ℝ} {k : ℕ} {u v : S}
def temp (t : ℝ) (v : S) := v.z - (1-t)*v.E
def nil : S := ⟨0,0,0,0,0,0,0,0⟩
def plus (v : S) (d : ℝ) (u : S) : S :=
  ⟨v.z+d*u.z, v.E+d*u.E, v.F+d*u.F, v.J+d*u.J,
   v.b+d*u.b, v.p+d*u.p, v.a+d*u.a, v.c+d*u.c⟩

def seed (q : Ratio t) : S :=
  let T := 1 - (1-t)*(1-q.R/2)
  ⟨1, 1-q.R/2, 1-q.r/2, 1-q.R/2*T, q.r/2, q.r/2, q.R/2*T, q.R/2*T⟩

def shift (q : Ratio t) (v : S) : S :=
  let b := q.r*(v.z-v.b)
  let a := q.R*(v.z-(1-q.R/2)*(1-t)*v.E-v.a)
  ⟨v.z, (1-q.R)*v.E, (1-q.r)*v.F, (1-q.R)*v.J+q.R*(1-q.R/2)*(1-t)*v.E,
    b, v.p+b, a, v.c+a⟩

/-- One unit of low-flow temperature rise inserted at an arbitrary stage. -/
inductive Atom (t : ℝ) : ℕ → S → Prop where
  | start (j : ℕ) (q : Ratio t) : Atom t (j+1) (seed q)
  | next {j : ℕ} {w : S} (q : Ratio t) : Atom t j w → Atom t (j+1) (shift q w)

/-- Positive sum of unit rises, including the empty prefix. -/
inductive Mix (t : ℝ) (k : ℕ) : S → Prop where
  | empty : Mix t k nil
  | add {w a : S} {d : ℝ} : Mix t k w → 0 < d → Atom t k a → Mix t k (plus w d a)

theorem Mix.shifted (h : Mix t k v) (q : Ratio t) : Mix t (k+1) (shift q v) := by
  induction h with
  | empty => simpa [shift, nil] using (Mix.empty : Mix t (k+1) nil)
  | @add w a d _ hd ha ih =>
    have he : shift q (plus w d a) = plus (shift q w) d (shift q a) := by
      simp only [shift, plus, S.mk.injEq]
      repeat' apply And.intro
      all_goals ring
    rw [he]
    exact Mix.add ih hd (Atom.next q ha)

def obs (t : ℝ) (l h : State) : S :=
  ⟨l.t,(l.t-h.t)/(1-t),l.t-l.C/2,l.t-h.C/2,l.a/2,l.P/2,h.a/2,h.P/2⟩

theorem obs_temp (ht : t < 1) (l h : State) : temp t (obs t l h) = h.t := by
  dsimp [temp, obs]
  rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  ring

theorem step_mix {s : Stage} {x y : ℝ} {l h : State}
    (ps : s.price = 1) (cl : l.C = l.S) (ch : h.C = h.S)
    (ht : t < 1) (q : Ratio t) (hr : frac s x = q.r) (hR : frac s y = q.R) :
    obs t (step s x l) (step s y h) =
    plus (shift q (obs t l h)) (frac s x*(s.H-l.t)) (seed q) := by
  have hn := (sub_pos.mpr ht).ne'
  have he : q.r*(1-(1-t)*(1-q.R/2)) = q.R := by linarith only [q.link]
  have h1 : q.r*(s.H-l.t)*(1-(1-t)*(1-q.R/2)) = q.R*(s.H-l.t) := by
    rw [mul_right_comm, he]
  have h2 := congrArg (q.R * ·) h1
  simp only [obs, step, shift, plus, seed, hr, hR, ps, cl, ch, S.mk.injEq]
  repeat' apply And.intro
  all_goals try ring1
  all_goals
    have h3 := mul_div_cancel₀ (l.t-h.t) hn
    have h4 := congrArg (q.R * ·) h3
    have h5 := congrArg (q.R ^ 2 * ·) h3
  · rw [div_eq_iff hn]
    linarith only [h1, h3, h4]
  all_goals linarith only [h2,h4,h5]

theorem ratio_link {s : Stage} {x y : ℝ} (hy : 0 < y)
    (hr : 0 < frac s x) (hR : 0 < frac s y) :
    frac s y * (2-(1-x/y)*frac s x) = 2*(x/y)*frac s x := by
  unfold frac at *
  have h1 : 1+s.d*x ≠ 0 := by intro h; simp [h] at hr
  have h2 : 1+s.d*y ≠ 0 := by intro h; simp [h] at hR
  field_simp
  ring

theorem unit_state {l : List Stage} {x : ℝ} (h : Heating l x) :
    (run l x).C = (run l x).S ∧ (run l x).V = x*(run l x).t ∧ 0 ≤ (run l x).t := by
  induction l with
  | nil => simp [run]
  | cons s l ih =>
    obtain ⟨hl, ht, hr, _, hp⟩ := h
    obtain ⟨hc,hv,hn⟩ := ih hl
    simp only [run,step,hp,hc,hv,one_mul]
    exact ⟨trivial, by ring, add_nonneg hn (mul_pos hr (sub_pos.mpr ht)).le⟩

theorem decompose {l : List Stage} {x y : ℝ} (hxy : x < y) (hy : 0 < y)
    (hl : Heating l x) (hh : Heating l y) :
    Mix (x/y) l.length (obs (x/y) (run l x) (run l y)) := by
  induction l with
  | nil => simpa [obs,run,nil] using (Mix.empty : Mix (x/y) 0 nil)
  | cons s l ih =>
    obtain ⟨hl,ht,hr,hb,ps⟩ := hl
    obtain ⟨hh,_,hR,hB,_⟩ := hh
    let q : Ratio (x/y) := ⟨frac s x,frac s y,hr,hb,hR,hB,ratio_link hy hr hR⟩
    rw [List.length_cons, run, run,
      step_mix ps (unit_state hl).1 (unit_state hh).1 (div_lt_one hy |>.mpr hxy) q rfl rfl]
    exact Mix.add ((ih hl hh).shifted q) (mul_pos hr (sub_pos.mpr ht))
      (Atom.start l.length q)

end Gain
