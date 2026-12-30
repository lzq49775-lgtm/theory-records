import TiltBase

/-! Finite rational star data for one prefix. Residual capacities outside a
star equal the original capacities, so a common column type suffices. -/
open Finset
namespace Tilt

structure Data (E J : Type) [Fintype J] where
  c : J → ℚ
  r : E → J → ℚ
  k : E → ℚ
  a : E → ℚ
  s : ℚ
  demand : ℚ
  pos : ∀ e j, 0 ≤ r e j
  dec : ∀ e j, r e j ≤ c j
  rank : ∀ e, (univ.filter fun j => r e j ≠ c j).card ≤ 2
  pre : ∀ e, a e ≤ ∑ j, (c j - r e j)

variable {E J : Type} [Fintype E] [Fintype J]
def dot (v w : E → ℚ) := ∑ e, v e * w e
def total (f : ℚ → ℚ) (b : J → ℚ) := ∑ j, f (b j)

theorem dot_add (v w z : E → ℚ) :
    dot v (fun e => w e + z e) = dot v w + dot v z := by
  simp only [dot,mul_add,sum_add_distrib]

theorem dot_sub (v w z : E → ℚ) :
    dot v (fun e => w e - z e) = dot v w - dot v z := by
  simp only [dot,mul_sub,sum_sub_distrib]

theorem dot_scale (v w : E → ℚ) (a : ℚ) :
    dot v (fun e => a * w e) = a * dot v w := by
  rw [dot,dot,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_aff (v w z : E → ℚ) (a : ℚ) :
    dot v (fun e => w e + a * z e) = dot v w + a * dot v z := by
  rw [dot_add,dot_scale]

theorem total_aff {f g h : ℚ → ℚ} (b : J → ℚ) (a : ℚ)
    (hh : ∀ j, h (b j) = f (b j) - a * g (b j)) :
    total h b = total f b - a * total g b := by
  simp only [total,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => hh j

theorem total_mark (b : J → ℚ) (t u : ℚ) :
    total (mark t u) b = total (mark t 0) b +
      u * (total (mark t 1) b - total (mark t 0) b) := by
  simp only [total,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => mark_affine t u (b j)

variable (P : Data E J)

def sigma (t : ℚ) := P.s * t + total (tail t) P.c - P.demand
def w (t : ℚ) (e : E) := P.k e * t - P.a e + total (tail t) P.c - total (tail t) (P.r e)
def d (t u : ℚ) (e : E) := total (mark t u) P.c - total (mark t u) (P.r e)
def h (t u : ℚ) (e : E) := P.k e - d P t u e
def z (t u : ℚ) (e : E) := w P t e - t * h P t u e

def pot (y : E → ℚ) (A t : ℚ) := sigma P t - dot y (w P t) + 2*A*t
def slope (y : E → ℚ) (A t u : ℚ) :=
  P.s - total (mark t u) P.c - dot y (h P t u) + 2*A

def knots := insert 0 ((univ.image P.c) ∪ univ.biUnion fun e => univ.image (P.r e))

theorem mem_c (j : J) : P.c j ∈ knots P := by
  exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))

theorem mem_r (e : E) (j : J) : P.r e j ∈ knots P := by
  exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
    ⟨e,mem_univ e,mem_image_of_mem _ (mem_univ j)⟩))

theorem shift (y : E → ℚ) (A a b u : ℚ)
    (he : ∀ c ∈ knots P, tail b c = tail a c - (b-a)*mark a u c) :
    pot P y A b = pot P y A a + (b-a)*slope P y A a u := by
  have hc := total_aff (h := tail b) (f := tail a) (g := mark a u) P.c (b-a)
    (fun j => he _ (mem_c P j))
  have hw : w P b = fun e => w P a e + (b-a)*h P a u e := by
    funext e
    have hr := total_aff (h := tail b) (f := tail a) (g := mark a u) (P.r e) (b-a)
      (fun j => he _ (mem_r P e j))
    unfold w h d
    rw [hc,hr]
    ring
  unfold pot sigma slope
  rw [hw,dot_aff,hc]
  ring

theorem slope_aff (y : E → ℚ) (A t u : ℚ) :
    slope P y A t u = slope P y A t 0 + u * (slope P y A t 1 - slope P y A t 0) := by
  have hh : h P t u = fun e => h P t 0 e + u * (h P t 1 e - h P t 0 e) := by
    funext e
    unfold h d
    rw [total_mark P.c t u,total_mark (P.r e) t u]
    ring
  unfold slope
  rw [hh,dot_aff,dot_sub,total_mark P.c t u]
  ring

theorem mark_vanish (b : J → ℚ) (a : ℚ) (ha : ∀ j, b j ≤ a) :
    total (mark a 0) b = 0 := by
  exact sum_eq_zero fun j _ => by simp [mark,not_lt.mpr (ha j)]

structure Cut (y : E → ℚ) (A : ℚ) where
  t : ℚ
  u : ℚ
  knot : t ∈ knots P
  nonneg : 0 ≤ t
  lo : 0 ≤ u
  hi : u ≤ 1
  ge : 0 ≤ slope P y A t u
  comp : t * slope P y A t u = 0

theorem choose (y : E → ℚ) (A : ℚ) (hs : dot y P.k ≤ P.s + 2*A) :
    Nonempty (Cut P y A) := by
  have hr (a b : ℚ) (hab : Adj (knots P) a b) :
      pot P y A b = pot P y A a + (b-a)*slope P y A a 0 :=
    shift P y A a b 0 fun c hc => (chord hab.1.le (hab.2 c hc)).1
  have hl (a b : ℚ) (hab : Adj (knots P) a b) :
      pot P y A a = pot P y A b + (a-b)*slope P y A b 1 :=
    shift P y A b a 1 fun c hc => (chord hab.1.le (hab.2 c hc)).2
  have ht (a : ℚ) (ha : ∀ c ∈ knots P, c ≤ a) : 0 ≤ slope P y A a 0 := by
    have hc := mark_vanish P.c a fun j => ha _ (mem_c P j)
    have hh : h P a 0 = P.k := by
      funext e
      have hr' := mark_vanish (P.r e) a fun j => ha _ (mem_r P e j)
      simp [h,d,hc,hr']
    unfold slope
    rw [hc,hh]
    linarith
  obtain ⟨t,hk,ht',_,u,hu,hu',hg,hg'⟩ := choose_knot (knots P) (mem_insert_self _ _)
    (pot P y A) (slope P y A) hr hl ht (slope_aff P y A)
  exact ⟨⟨t,u,hk,ht',hu,hu',hg,hg'⟩⟩

end Tilt
