import PulseThermal.FixedGrid

/-! Outward arithmetic on the signed mesh 1/(3 × 10^80). The exponential
operation is used on nonnegative intervals and computes exp of the negative. -/

noncomputable section
open Set
namespace PulseThermal.Root

def W : ℤ := Grid.S
def q (i : ℤ) : ℝ := (i:ℝ)/W

theorem Wpos : 0 < W := by unfold W; exact_mod_cast Grid.Spos
theorem Wr : (0:ℝ) < W := by exact_mod_cast Wpos
theorem qn (i : ℕ) : q (i:ℤ) = Grid.v i := by simp [q,W,Grid.v,Dyadic.val]
theorem qW : q W = 1 := div_self Wr.ne'
theorem q0 : q 0 = 0 := by simp [q]
theorem mono {a b : ℤ} : q a ≤ q b ↔ a ≤ b := by
  rw [q,q,div_le_div_iff_of_pos_right Wr,Int.cast_le]
theorem strict {a b : ℤ} : q a < q b ↔ a < b := lt_iff_lt_of_le_iff_le mono
theorem qadd (a b : ℤ) : q (a+b) = q a+q b := by simp [q,add_div]
theorem qneg (a : ℤ) : q (-a) = -q a := by simp [q,neg_div]
theorem qnat {a : ℤ} (ha : 0 ≤ a) : q a = Grid.v a.toNat := by
  rw [← qn,Int.toNat_of_nonneg ha]

theorem product_bound (a b : ℤ) :
    q (a*b/W) ≤ q a*q b ∧ q a*q b ≤ q (a*b/W+1) := by
  have h₁ : (((a*b/W:ℤ):ℝ))*W ≤ (a:ℝ)*b := by
    exact_mod_cast Int.ediv_mul_le (a*b) Wpos.ne'
  have h₂ : (a:ℝ)*b ≤ (((a*b/W+1:ℤ):ℝ))*W := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (a*b) Wpos).le
  unfold q
  rw [div_mul_div_comm]
  constructor
  · rw [div_le_div_iff₀ Wr (mul_pos Wr Wr)]
    linarith only [mul_le_mul_of_nonneg_right h₁ Wr.le]
  · rw [div_le_div_iff₀ (mul_pos Wr Wr) Wr]
    linarith only [mul_le_mul_of_nonneg_right h₂ Wr.le]

structure Interval where
  lo : ℤ
  hi : ℤ

namespace Interval

def holds (a : Interval) (x : ℝ) : Prop := q a.lo ≤ x ∧ x ≤ q a.hi
def point (a : ℤ) : Interval := ⟨a,a⟩
def neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩
def add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mul (a b : Interval) : Interval :=
  let u := a.lo*b.lo/W
  let v := a.lo*b.hi/W
  let w := a.hi*b.lo/W
  let z := a.hi*b.hi/W
  ⟨min (min u v) (min w z),max (max u v) (max w z)+1⟩

def decay (a : Interval) : Interval :=
  ⟨Grid.lo (a.hi.toNat*Grid.S),Grid.hi (a.lo.toNat*Grid.S)⟩

variable {a b : Interval} {x y : ℝ}

theorem mem_point (i : ℤ) : (point i).holds (q i) := ⟨le_rfl,le_rfl⟩
theorem zero : (point 0).holds 0 := q0 ▸ mem_point 0
theorem one : (point W).holds 1 := qW ▸ mem_point W

theorem negative (h : a.holds x) : a.neg.holds (-x) := by
  simp only [holds,neg,qneg,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem plus (h : a.holds x) (g : b.holds y) : (a.add b).holds (x+y) := by
  simp only [holds,add,qadd]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem between (h : a.holds x) (g : a.holds y) {z : ℝ} (hz : z ∈ Icc x y) :
    a.holds z := ⟨h.1.trans hz.1,hz.2.trans g.2⟩

theorem span {l u t : ℝ} (hl : a.holds (l*t)) (hu : a.holds (u*t))
    (hx : l ≤ x) (hx' : x ≤ u) : a.holds (x*t) := by
  rcases le_total 0 t with ht|ht
  · exact between hl hu ⟨mul_le_mul_of_nonneg_right hx ht,mul_le_mul_of_nonneg_right hx' ht⟩
  · exact between hu hl ⟨mul_le_mul_of_nonpos_right hx' ht,mul_le_mul_of_nonpos_right hx ht⟩

set_option maxHeartbeats 1000000 in
theorem times (h : a.holds x) (g : b.holds y) : (a.mul b).holds (x*y) := by
  have corner (i j : ℤ) (hi : i = a.lo ∨ i = a.hi) (hj : j = b.lo ∨ j = b.hi) :
      (a.mul b).holds (q i * q j) := by
    obtain ⟨lo,up⟩ := product_bound i j
    refine ⟨le_trans (mono.mpr ?_) lo,le_trans up (mono.mpr ?_)⟩ <;>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp only [mul,min_le_iff,add_le_add_iff_right,le_max_iff,le_refl,true_or,or_true]
  have side (i : ℤ) (hi : i = a.lo ∨ i = a.hi) : (a.mul b).holds (q i * y) := by
    rw [mul_comm]
    apply span (l := q b.lo) (u := q b.hi) _ _ g.1 g.2
    · rw [mul_comm]; exact corner i _ hi (Or.inl rfl)
    · rw [mul_comm]; exact corner i _ hi (Or.inr rfl)
  exact span (side _ (Or.inl rfl)) (side _ (Or.inr rfl)) h.1 h.2

theorem exp_neg (h : a.holds x) (ha : 0 ≤ a.lo) : a.decay.holds (Real.exp (-x)) := by
  have hb := ha.trans (mono.mp (h.1.trans h.2))
  have h1 := (Grid.decay_grid a.hi.toNat).1
  have h2 := (Grid.decay_grid a.lo.toNat).2
  have hl := h.1
  have hu := h.2
  rw [qnat ha] at hl
  rw [qnat hb] at hu
  simp only [holds,decay,qn]
  exact ⟨h1.trans (Real.exp_le_exp.mpr (neg_le_neg hu)),
    (Real.exp_le_exp.mpr (neg_le_neg hl)).trans h2⟩

theorem abs_bound (h : a.holds x) {d : ℤ} (hl : -d ≤ a.lo) (hu : a.hi ≤ d) :
    |x| ≤ q d := by
  have h1 := mono.mpr hl
  rw [qneg] at h1
  exact abs_le.mpr ⟨h1.trans h.1,h.2.trans (mono.mpr hu)⟩

end Interval
end PulseThermal.Root
