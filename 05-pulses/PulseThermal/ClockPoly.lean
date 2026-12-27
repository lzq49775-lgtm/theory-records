import PulseThermal.ClockScale

/-! Positivity test for a difference of nonnegative sparse polynomials.
The leading panel uses monotonicity. All further panels use the
second-order bound of Joint.power_chord and exact integer endpoint tests. -/

noncomputable section
namespace PulseThermal.Clock.Poly
open Joint

abbrev Terms := List (ℕ × ℕ)
def scaled (t : ℕ × ℕ) := Nat.mul t.2 (S^(30-t.1))
def value : Terms → ℕ → ℕ
  | [], _ => 0
  | t::s, x => Nat.add (Nat.mul (scaled t) (x^t.1)) (value s x)
def fee : Terms → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t::s, a, b =>
    Nat.add (Nat.mul (Nat.mul (Nat.mul (b-a) t.1) (scaled t)) (b^t.1-a^t.1)) (fee s a b)
def realVal : Terms → ℝ → ℝ
  | [], _ => 0
  | t::s, x => (scaled t:ℝ)*x^t.1+realVal s x
def eval : Terms → ℝ → ℝ
  | [], _ => 0
  | t::s, x => (t.2:ℝ)*x^t.1+eval s x

theorem scaled_eval (s : Terms) (h : ∀ t ∈ s, t.1 ≤ 30) (x : ℝ) :
    realVal s (S*x) = (S:ℝ)^30 * eval s x := by
  induction s with
  | nil => simp [realVal,eval]
  | cons t s ih =>
    have ht := h t (List.mem_cons_self ..)
    have hp : (S:ℝ)^(30-t.1)*(S:ℝ)^t.1 = (S:ℝ)^30 := by
      rw [← pow_add,Nat.sub_add_cancel ht]
    have he : (scaled t:ℝ) = t.2*(S:ℝ)^(30-t.1) := by
      change ((t.2*S^(30-t.1):ℕ):ℝ) = _
      push_cast
      rfl
    rw [realVal,eval,ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),he,mul_pow]
    linear_combination (t.2:ℝ)*x^t.1 * hp

theorem val_nat (s : Terms) (a : ℕ) : realVal s a = (value s a:ℝ) := by
  induction s with
  | nil => simp [realVal,value]
  | cons t s ih =>
    rw [realVal,ih]
    change _ = ((scaled t*a^t.1+value s a:ℕ):ℝ)
    push_cast
    rfl

theorem monotone (s : Terms) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    realVal s x ≤ realVal s y := by
  induction s with
  | nil => exact le_rfl
  | cons t s ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy t.1)
      (Nat.cast_nonneg _)) ih

variable {a b c : ℕ} {p q : Terms}

theorem chord (s : Terms) (hab : a ≤ b) {w : ℝ} (hw : w ∈ UnitSeg) :
    0 ≤ mix w (realVal s a) (realVal s b) - realVal s (mix w a b) ∧
    4*(a:ℝ)*(mix w (realVal s a) (realVal s b) - realVal s (mix w a b)) ≤
      (fee s a b:ℝ) := by
  induction s with
  | nil => simp [realVal,fee,mix]
  | cons t s ih =>
    let V := mix w ((a:ℝ)^t.1) ((b:ℝ)^t.1) - (mix w a b)^t.1
    have e := power_chord t.1 (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) hw
    have eq : mix w (realVal (t::s) a) (realVal (t::s) b) - realVal (t::s) (mix w a b) =
        (scaled t:ℝ)*V + (mix w (realVal s a) (realVal s b)-realVal s (mix w a b)) := by
      simp only [realVal,V,mix]
      ring
    rw [eq]
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) e.1) ih.1,?_⟩
    have hp : a^t.1 ≤ b^t.1 := Nat.pow_le_pow_left hab _
    change _ ≤ (((b-a)*t.1*(scaled t)*(b^t.1-a^t.1)+fee s a b:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,
      Nat.cast_sub hp,Nat.cast_pow,Nat.cast_pow,mul_add]
    exact add_le_add (by
      unfold V
      linarith only [mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α := ℝ) (scaled t))]) ih.2

def passes (p q : Terms) (a b x : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul 4 a) (value p x)) (fee q a b))
    (Nat.mul (Nat.mul 4 a) (value q x))

def cover (p q : Terms) (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a:ℝ) ≤ x → x ≤ b → realVal p x ≤ realVal q x

theorem endpoint {x : ℕ} (h : passes p q a b x = true) :
    4*(a:ℝ)*realVal p x + fee q a b ≤ 4*(a:ℝ)*realVal q x := by
  rw [val_nat,val_nat]
  have hh : 4*a*value p x + fee q a b ≤ 4*a*value q x := Nat.le_of_ble_eq_true h
  exact_mod_cast hh

theorem first (h : value p b ≤ value q 0) : cover p q 0 b := by
  intro x hx hy
  have hh : (0:ℝ) ≤ x := by simpa only [Nat.cast_zero] using hx
  refine (monotone p hh hy).trans (le_trans ?_ (monotone q (Nat.cast_nonneg 0) hx))
  rw [val_nat,val_nat]
  exact_mod_cast h

theorem panel (ha : 0 < a) (hab : a ≤ b) (l : passes p q a b a = true)
    (r : passes p q a b b = true) : cover p q a b := by
  intro x hx hy
  obtain ⟨w,hw,rfl⟩ := on_chord hx hy
  have hm := mix_le hw (endpoint l) (endpoint r)
  have hp := mul_le_mul_of_nonneg_left (chord p hab hw).1
    (show (0:ℝ) ≤ 4*a by positivity)
  have hn := (chord q hab hw).2
  unfold mix at hm hp hn ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*a by positivity)
  linarith only [hm,hp,hn]

def scan (p q : Terms) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => Nat.beq a b
  | a, x::xs => Nat.ble 1 a && Nat.ble a x && passes p q a x a &&
      passes p q a x x && scan p q b x xs

theorem join (hl : cover p q a b) (hr : cover p q b c) : cover p q a c := by
  intro x hx hy
  exact (le_total x b).elim (hl x hx) (fun h => hr x h hy)

theorem path {xs : List ℕ} (h : scan p q b a xs = true) (hne : xs ≠ []) : cover p q a b := by
  induction xs generalizing a with
  | nil => contradiction
  | cons d s ih =>
    simp only [scan,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha,had⟩,hu⟩,hv⟩,hs⟩ := h
    have hl := panel (Nat.le_of_ble_eq_true ha) (Nat.le_of_ble_eq_true had) hu hv
    by_cases hz : s = []
    · subst s
      have he : d=b := Nat.eq_of_beq_eq_true hs
      exact he ▸ hl
    exact join hl (ih hs hz)

theorem interval (hp : ∀ t ∈ p, t.1 ≤ 30) (hq : ∀ t ∈ q, t.1 ≤ 30)
    (hc : cover p q 0 S) {x : ℝ} (hx : x ∈ UnitSeg) : eval p x ≤ eval q x := by
  have e := hc (S*x) (by rw [Nat.cast_zero]; exact mul_nonneg pos.le hx.1)
    (mul_le_of_le_one_right pos.le hx.2)
  rw [scaled_eval p hp,scaled_eval q hq] at e
  exact le_of_mul_le_mul_left e (pow_pos pos _)

end PulseThermal.Clock.Poly
