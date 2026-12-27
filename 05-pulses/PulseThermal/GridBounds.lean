import PulseThermal.FixedGrid

/-! Convert natural-number comparisons on boxes to real inequalities.
Two scales are used, S for coordinates, S² for products. -/

noncomputable section
open Set
namespace PulseThermal.Grid
open Dyadic Timing

variable {d p c s t e h : ℕ}

def w (a : ℕ) := val a (S*S)
theorem wmul (a b : ℕ) : w (a*b) = v a * v b := by
  rw [w,v,v,val,val,val,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
theorem wscale (a : ℕ) : w (S*a) = v a := by rw [wmul,base,one_mul]
theorem wadd (a b : ℕ) : w (a+b) = w a + w b := by simp [w,val,add_div]
theorem wmono {a b : ℕ} : w a ≤ w b ↔ a ≤ b := val_le (Nat.mul_pos Spos Spos)
theorem wstrict {a b : ℕ} : w a < w b ↔ a < b := lt_iff_lt_of_le_iff_le wmono

def plusLo (d p c s t : ℕ) := S*kLo d t + c*lo (s*p)
def minusHi (d c t : ℕ) := S*S + (d+c-S)*hi (t*S)
def plusHi (d p c s t : ℕ) := S*kHi d s + c*hi (t*p)
def minusLo (d c s : ℕ) := S*S + (d+c-S)*lo (s*S)
def lower (d p c s t : ℕ) := w (plusLo d p c s t) - w (minusHi d c t)
def upper (d p c s t : ℕ) := w (plusHi d p c s t) - w (minusLo d c s)

theorem box (hd : v d ∈ OpenUnit) (hc : S ≤ d+c) (hs : regular d s) (ht : regular d t)
    {x : ℝ} (hx : x ∈ Icc (point s) (point t)) :
    lower d p c s t ≤ gap (v d) (v p) (v c) x ∧
    gap (v d) (v p) (v c) x ≤ upper d p c s t := by
  have hs' := Ioo_subset_Icc_self (point_mem hs.1)
  have ht' := Ioo_subset_Icc_self (point_mem ht.1)
  have hx' : x ∈ UnitSeg := ⟨hs'.1.trans hx.1,hx.2.trans ht'.2⟩
  have hk1 := (kernel_grid ht).1.trans ((kernel_anti hd).antitoneOn hx' ht' hx.2)
  have hk2 := ((kernel_anti hd).antitoneOn hs' hx' hx.1).trans (kernel_grid hs).2
  have h1 := mul_le_mul_of_nonneg_left ((exponential_grid s p).1.trans
    (Real.rpow_le_rpow hs'.1 hx.1 (nn p))) (nn c)
  have h2 := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx'.1 hx.2 (nn p)).trans
    (exponential_grid t p).2) (nn c)
  have h3 := mul_le_mul_of_nonneg_left ((decay_grid s).1.trans hx.1) (nn (d+c-S))
  have h4 := mul_le_mul_of_nonneg_left (hx.2.trans (decay_grid t).2) (nn (d+c-S))
  rw [sub hc,add,base] at h3 h4
  unfold lower upper plusLo plusHi minusLo minusHi gap
  simp only [wadd,wscale,wmul,sub hc,add,base]
  constructor
  · linarith only [hk1,h1,h4]
  · linarith only [hk2,h2,h3]

def cmp (d p c s t : ℕ) : Prop :=
  plusHi d p c s s + minusHi d c t ≤ plusLo d p c t t + minusLo d c s

instance (d p c s t : ℕ) : Decidable (cmp d p c s t) := by unfold cmp; infer_instance

theorem compare_gap (hd : v d ∈ OpenUnit) (hc : S ≤ d+c) (hs : regular d s) (ht : regular d t)
    (hh : cmp d p c s t) :
    gap (v d) (v p) (v c) (point s) ≤ gap (v d) (v p) (v c) (point t) := by
  have hu := (box (p := p) hd hc hs hs (left_mem_Icc.mpr le_rfl)).2
  have hl := (box (p := p) hd hc ht ht (left_mem_Icc.mpr le_rfl)).1
  have h := wmono.mpr hh
  rw [wadd,wadd] at h
  unfold upper at hu
  unfold lower at hl
  linarith only [hu,hl,h]

def safe (d p c e U s t : ℕ) : Prop :=
  S*e+minusHi d c t ≤ plusLo d p c s t+S*U ∧
  plusHi d p c s t ≤ S*e+minusLo d c s+S*U

instance (d p c e U s t : ℕ) : Decidable (safe d p c e U s t) := by unfold safe; infer_instance

def difference (d p c e : ℕ) (x : ℝ) := gap (v d) (v p) (v c) x - v e

theorem within {U : ℕ} (hd : v d ∈ OpenUnit) (hc : S ≤ d+c) (hs : regular d s)
    (ht : regular d t) (hh : safe d p c e U s t) :
    ∀ x ∈ Icc (point s) (point t), |difference d p c e x| ≤ v U := by
  intro x hx
  have hm := box (p := p) hd hc hs ht hx
  have h1 := wmono.mpr hh.1
  have h2 := wmono.mpr hh.2
  simp only [wadd,wscale] at h1 h2
  unfold lower upper at hm
  unfold difference
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hm.1,hm.2]

/-- With a lower trial coefficient, prove directly that the site's gap
using the true pivot ratio exceeds twice the requested threshold. -/
def test (d p c h t s : ℕ) : Prop :=
  S ≤ d+c ∧ plusHi d p c t t ≤ minusLo d c t ∧ minusHi d c s + S*(h+h) < plusLo d p c s s

instance (d p c h t s : ℕ) : Decidable (test d p c h t s) := by unfold test; infer_instance

theorem test_sound (hd : v d ∈ OpenUnit) (hp : v p ∈ OpenUnit)
    (hs : regular d s) (ht : regular d t) (hh : test d p c h t s) :
    2*v h < gap (v d) (v p) (ratio (v p) (v d) (point t)) (point s) := by
  have hu := (box (p := p) hd hh.1 ht ht (left_mem_Icc.mpr le_rfl)).2
  have hl := (box (p := p) hd hh.1 hs hs (left_mem_Icc.mpr le_rfl)).1
  have hc : v c ≤ ratio (v p) (v d) (point t) := by
    have ht' := hu.trans (sub_nonpos.mpr (wmono.mpr hh.2.1))
    rw [gap_eq hp.2 (point_mem ht.1)] at ht'
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left ht' (denom hp.2 (point_mem ht.1)))
  have he := wstrict.mpr hh.2.2
  rw [wadd,wscale,add] at he
  have hle := mul_le_mul_of_nonneg_right hc (denom hp.2 (point_mem hs.1)).le
  unfold lower gap at hl
  unfold gap
  linarith only [he,hl,hle]

end PulseThermal.Grid
