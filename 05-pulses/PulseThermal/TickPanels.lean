import PulseThermal.TickBound

/-! Summing the upper and lower chord bounds with nonnegative weights. -/
noncomputable section
namespace PulseThermal.Joint

structure Term where
  obs : Obs
  mult : ℕ

def tally (f : Obs → ℕ) : List Term → ℕ
  | [] => 0
  | c::s => Nat.add (Nat.mul c.mult (f c.obs)) (tally f s)

def total (f : Obs → ℝ) : List Term → ℝ
  | [] => 0
  | c::s => (c.mult:ℝ)*(f c.obs)+total f s

def fees (pos neg : List Term) (a b : ℕ) : ℕ :=
  Nat.add (tally (fun o => o.fee true a b) pos) (tally (fun o => o.fee false a b) neg)

def passes (pos neg : List Term) (a b x : ℕ) : Bool :=
  Nat.ble (Nat.add (tally (fun o => o.top x) pos) (fees pos neg a b))
    (tally (fun o => o.bottom x) neg)

def scan (pos neg : List Term) (stop : ℕ) : ℕ → List ℕ → Bool
  | a, [] => Nat.beq a stop
  | a, b::cs => Nat.ble a b && Nat.ble b W && passes pos neg a b a &&
      passes pos neg a b b && scan pos neg stop b cs

def dominance (pos neg : List Term) (x : ℝ) : Prop :=
  total (fun o => o.response x) pos ≤ total (fun o => o.response x) neg

def covered (pos neg : List Term) (a b : ℕ) : Prop :=
  ∀ x : ℝ, q a ≤ x → x ≤ q b → dominance pos neg x

def regularTerms (s : List Term) := ∀ c ∈ s, c.obs.valid

variable {pos neg : List Term} {a b c : ℕ}


theorem tally_eval (s : List Term) (f : Obs → ℕ) :
    q (tally f s) = total (fun o => q (f o)) s := by
  induction s with
  | nil => exact qzero
  | cons c s ih =>
    change q (c.mult * f c.obs + tally f s) = _
    rw [qadd,qmul,ih]
    rfl

theorem total_mono {s : List Term} {f g : Obs → ℝ}
    (h : ∀ c ∈ s, f c.obs ≤ g c.obs) : total f s ≤ total g s := by
  induction s with
  | nil => exact le_rfl
  | cons c s ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h c (List.mem_cons_self ..)) (Nat.cast_nonneg _))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem total_add (s : List Term) (f g : Obs → ℝ) :
    total (fun o => f o+g o) s = total f s + total g s := by
  induction s with
  | nil => simp [total]
  | cons c s ih => rw [total,ih,total,total]; ring

theorem total_mix (s : List Term) (t : ℝ) (f g : Obs → ℝ) :
    total (fun o => mix t (f o) (g o)) s = mix t (total f s) (total g s) := by
  induction s with
  | nil => simp [total,mix]
  | cons c s ih => rw [total,ih,total,total]; unfold mix; ring

theorem test_eq {x : ℕ} (h : passes pos neg a b x = true) :
    total (fun o => q (o.top x)) pos +
    (total (fun o => q (o.fee true a b)) pos + total (fun o => q (o.fee false a b)) neg)
    ≤ total (fun o => q (o.bottom x)) neg := by
  have e := qmono.mpr (Nat.le_of_ble_eq_true h)
  change q (tally (fun o => o.top x) pos + (tally (fun o => o.fee true a b) pos +
    tally (fun o => o.fee false a b) neg)) ≤ q (tally (fun o => o.bottom x) neg) at e
  simpa only [qadd,tally_eval] using e

theorem panel_dominance (hp : regularTerms pos) (hn : regularTerms neg)
    (hab : a ≤ b) (hb : b ≤ W) (u : passes pos neg a b a = true)
    (v : passes pos neg a b b = true) : covered pos neg a b := by
  intro x hx hy
  obtain ⟨t,ht,rfl⟩ := on_chord hx hy
  have hp1 := total_mono (s := pos)
    (f := fun o => o.response (mix t (q a) (q b)))
    (g := fun o => mix t (q (o.top a)) (q (o.top b)) + q (o.fee true a b))
    (fun c hc => (Obs.panel (hp c hc) hab hb ht).1)
  have hn1 := total_mono (s := neg)
    (f := fun o => mix t (q (o.bottom a)) (q (o.bottom b)))
    (g := fun o => o.response (mix t (q a) (q b)) + q (o.fee false a b))
    (fun c hc => (Obs.panel (hn c hc) hab hb ht).2)
  rw [total_add,total_mix] at hp1
  rw [total_mix,total_add] at hn1
  have he := mix_le ht (test_eq u) (test_eq v)
  unfold dominance
  unfold mix at hp1 hn1 he ⊢
  linarith only [hp1,hn1,he]

theorem join (h1 : covered pos neg a b) (h2 : covered pos neg b c) :
    covered pos neg a c := by
  intro x hx hy
  exact (le_total x (q b)).elim (h1 x hx) (fun h => h2 x h hy)

theorem path {cs : List ℕ} (hp : regularTerms pos) (hn : regularTerms neg)
    (h : scan pos neg b a cs = true) (hne : cs ≠ []) :
    covered pos neg a b := by
  induction cs generalizing a with
  | nil => contradiction
  | cons d cs ih =>
    simp only [scan,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨had,hd⟩,hu⟩,hv⟩,hs⟩ := h
    have hl := panel_dominance hp hn (Nat.le_of_ble_eq_true had)
      (Nat.le_of_ble_eq_true hd) hu hv
    by_cases hz : cs = []
    · subst cs
      have he : d=b := Nat.eq_of_beq_eq_true hs
      exact he ▸ hl
    exact join hl (ih hs hz)

theorem continuum (h : covered pos neg 0 W) {x : ℝ} (hx : x ∈ UnitSeg) :
    dominance pos neg x := h x (qzero.trans_le hx.1) (hx.2.trans_eq qW.symm)

end PulseThermal.Joint
