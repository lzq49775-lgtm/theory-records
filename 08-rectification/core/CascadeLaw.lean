import Ports

/-!
Two laws on 2n equal bands. The geometric factors may grow very large.
They are mathematical parameters and are not fitted material data.
-/
namespace Diode.Cascade
open Ports Material
noncomputable section

def width (t : ℝ) := 4*t^2
def cut (t : ℝ) (j : ℕ) := j*width t
def size (t : ℝ) (n : ℕ) := 2*cut t n
def g (t : ℝ) := t^6
def slopes (t l r : ℝ) := (l=t ∧ r=1) ∨ (l=1 ∧ r=t)
def geom (t q : ℝ) : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => min x (width t) + q*geom t q n (max (x-width t) 0)
def lawAt (t : ℝ) (n : ℕ) (q l r x : ℝ) :=
  l*geom t q n (min x (cut t n)) -
  r*geom t q n (min (size t n-x) (cut t n)) + r*geom t q n (cut t n)
def lib (t : ℝ) (n : ℕ) (l r : ℝ) : Lib
  | A => lawAt t n (g t) l r
  | B => lawAt t n (1/g t) r l
  | C => lawAt t n (g t) l r

variable {t q l r x y : ℝ} {n i : ℕ}

theorem positive (ht : 16 ≤ t) : 0 < t ∧ 0 < width t ∧ 0 < g t ∧
    0 < 1/g t ∧ 8*t < width t := by
  have h : 0 < t := by linarith
  unfold width g
  exact ⟨h,by positivity,by positivity,by positivity,by nlinarith⟩

theorem slopes.flip (h : slopes t l r) : slopes t r l := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · exact Or.inr ⟨f,e⟩
  · exact Or.inl ⟨f,e⟩

theorem slopes.bound (h : slopes t l r) (ht : 16 ≤ t) :
    1 ≤ l ∧ 1 ≤ r ∧ l ≤ t ∧ r ≤ t ∧ l ≤ t*r ∧ r ≤ t*l := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;>
    repeat' first | constructor | nlinarith

theorem cut_succ (t : ℝ) (i : ℕ) : cut t (i+1) = cut t i + width t := by
  unfold cut
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem cut_nonneg (t : ℝ) (i : ℕ) : 0 ≤ cut t i := by
  unfold cut width; positivity

theorem cut_mono (ht : 16 ≤ t) : StrictMono (cut t) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (positive ht).2.1

theorem size_pos (ht : 16 ≤ t) (hn : 0 < n) : 0 < size t n := by
  have z := (cut_mono ht) hn
  have z' : cut t 0 = 0 := by simp [cut]
  unfold size
  linarith

theorem geom_zero (ht : 16 ≤ t) (q : ℝ) (n : ℕ) : geom t q n 0 = 0 := by
  have w := (positive ht).2.1
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geom,min_eq_left w.le,max_eq_right (by linarith : 0-width t ≤ 0),ih]
    ring

theorem geom_strict (_ht : 16 ≤ t) (hq : 0 < q) (n : ℕ) : StrictMono (geom t q n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y h
    simp only [geom]
    rcases lt_or_ge x (width t) with u|u
    · exact add_lt_add_of_lt_of_le (by rw [min_eq_left u.le];exact lt_min h u)
        (mul_le_mul_of_nonneg_left (ih.monotone (max_le_max (sub_le_sub_right h.le _) le_rfl)) hq.le)
    · rw [min_eq_right u,min_eq_right (u.trans h.le),
        max_eq_left (sub_nonneg.mpr u),max_eq_left (sub_nonneg.mpr (u.trans h.le))]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (ih (sub_lt_sub_right h _)) hq)

theorem cell (ht : 16 ≤ t) (q : ℝ) (hi : i < n) (hx : 0 ≤ x) (hx' : x ≤ width t) :
    geom t q n (cut t i+x) = geom t q n (cut t i)+q^i*x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have w := (positive ht).2.1
      rw [show cut t 0 = 0 by simp [cut],zero_add,geom_zero ht]
      simp only [geom,min_eq_left hx',max_eq_right (sub_nonpos.mpr hx'),geom_zero ht,pow_zero]
      ring
    | succ i =>
      have h := cut_nonneg t i
      rw [cut_succ,geom,geom]
      rw [min_eq_right (by linarith : width t ≤ cut t i+width t+x),
        min_eq_right (by linarith : width t ≤ cut t i+width t),
        max_eq_left (by linarith : 0 ≤ cut t i+width t+x-width t),
        max_eq_left (by linarith : 0 ≤ cut t i+width t-width t)]
      rw [show cut t i+width t+x-width t = cut t i+x by ring,add_sub_cancel_right,
        ih (by omega),pow_succ]
      ring

theorem step (ht : 16 ≤ t) (q : ℝ) (hi : i < n) :
    geom t q n (cut t (i+1)) = geom t q n (cut t i)+q^i*width t := by
  rw [cut_succ]
  exact cell ht q hi (positive ht).2.1.le le_rfl

theorem before (ht : 16 ≤ t) (q : ℝ) (hi : i < n) (hx : 0 ≤ x) (hx' : x ≤ width t) :
    geom t q n (cut t (i+1)-x) = geom t q n (cut t (i+1))-q^i*x := by
  rw [step ht q hi,cut_succ,add_sub_assoc,cell ht q hi (sub_nonneg.mpr hx') (by linarith)]
  ring

theorem geometric_sum (ht : 16 ≤ t) (q : ℝ) (hi : i ≤ n) :
    (q-1)*geom t q n (cut t i) = (q^i-1)*width t := by
  induction i with
  | zero => simp [cut,geom_zero ht]
  | succ i ih =>
    rw [step ht q hi,pow_succ]
    linarith only [ih (by omega)]

theorem left (t q l r : ℝ) {x : ℝ} (h : x ≤ cut t n) :
    lawAt t n q l r x = l*geom t q n x := by
  have u : cut t n ≤ size t n-x := by unfold size;linarith
  simp only [lawAt,min_eq_left h,min_eq_right u];ring

theorem right (t q l r : ℝ) {x : ℝ} (h : x ≤ cut t n) :
    lawAt t n q l r (size t n-x) = (l+r)*geom t q n (cut t n) - r*geom t q n x := by
  have u : cut t n ≤ size t n-x := by unfold size;linarith
  simp only [lawAt,min_eq_right u,sub_sub_cancel,min_eq_left h];ring

theorem reflLaw (ht : 16 ≤ t) (q l r : ℝ) (n : ℕ) (x : ℝ) :
    lawAt t n q l r (size t n) - lawAt t n q l r (size t n-x) = lawAt t n q r l x := by
  have h := right t q l r (cut_nonneg t n)
  rw [sub_zero,geom_zero ht] at h
  rw [h]
  simp only [lawAt,sub_sub_cancel];ring

theorem mirror_lib (ht : 16 ≤ t) (l r : ℝ) (n : ℕ) :
    mirror (size t n) (lib t n l r) = lib t n r l := by
  funext m x
  cases m <;> exact reflLaw ht _ _ _ _ _

theorem strictAt (ht : 16 ≤ t) (hq : 0 < q) (h : slopes t l r) (n : ℕ) :
    StrictMono (lawAt t n q l r) := by
  intro x y o
  obtain ⟨hl,hr,_⟩ := h.bound ht
  have a : 0 < l := by linarith
  have b : 0 < r := by linarith
  have k := geom_strict ht hq n
  have u := mul_le_mul_of_nonneg_left (k.monotone (min_le_min o.le (le_refl (cut t n)))) a.le
  have v := mul_le_mul_of_nonneg_left
    (k.monotone (min_le_min (sub_le_sub_left o.le (size t n)) (le_refl (cut t n)))) b.le
  unfold lawAt
  rcases lt_or_ge x (cut t n) with e|e
  · have g := mul_lt_mul_of_pos_left (k (show min x (cut t n) < min y (cut t n) by
      rw [min_eq_left e.le];exact lt_min o e)) a
    linarith only [g,v]
  · have g := mul_lt_mul_of_pos_left (k (show min (size t n-y) (cut t n) < min (size t n-x) (cut t n) by
      have j : size t n-x ≤ cut t n := by unfold size; linarith
      rw [min_eq_left j,min_eq_left ((sub_le_sub_left o.le _).trans j)]
      exact sub_lt_sub_left o _)) b
    linarith only [g,u]

theorem strict (ht : 16 ≤ t) (h : slopes t l r) (n : ℕ) (m : Material) :
    StrictMono (lib t n l r m) := by
  have u := (positive ht).2.2.1
  have v := (positive ht).2.2.2.1
  cases m with
  | A | C => exact strictAt ht u h n
  | B => exact strictAt ht v h.flip n

theorem wall (ht : 16 ≤ t) (hq : 0 < q) (h : slopes t l r) (n : ℕ) :
    Antitone (fun x => lawAt t n q l r x+t*lawAt t n q l r (size t n-x)) := by
  intro x y o
  obtain ⟨_,_,_,_,a,b⟩ := h.bound ht
  have k := (geom_strict ht hq n).monotone
  have u := k (min_le_min o (le_refl (cut t n)))
  have v := k (min_le_min (sub_le_sub_left o (size t n)) (le_refl (cut t n)))
  simp only [lawAt,sub_sub_cancel]
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr u),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr v)]

theorem sp_le (ht : 16 ≤ t) (hn : 0 < n) {f r' : ℝ}
    (net : SP (lib t n t 1) 0 (size t n) (size t n) 0 f r') : f ≤ t*r' := by
  have h : slopes t t 1 := Or.inl ⟨rfl,rfl⟩
  apply net.compare (strict ht h n) (positive ht).1 (fun x => size t n-x)
  · intro m
    cases m with
    | A | C => exact wall ht (positive ht).2.2.1 h n
    | B => exact wall ht (positive ht).2.2.2.1 h.flip n
  · exact (size_pos ht hn).le
  · simp
  · simp

theorem sp_eq (ht : 16 ≤ t) (hn : 0 < n) :
    SP (lib t n t 1) 0 (size t n) (size t n) 0 t 1 := by
  have c := cut_nonneg t n
  have hc : 0 < cut t n := by have z := size_pos ht hn;unfold size at z;linarith
  have p {q : ℝ} (hq : 0 < q) : 0 < geom t q n (cut t n) := by
    simpa only [geom_zero ht] using (geom_strict ht hq n hc)
  apply SP.series (t := cut t n) (z := cut t n)
  · have a := p (positive ht).2.2.1
    convert SP.link (K := lib t n t 1) A (1/geom t (g t) n (cut t n))
      (by positivity) 0 (cut t n) (size t n) (cut t n) using 1 <;>
      simp only [lib,left t _ _ _ c,left t _ _ _ (le_refl (cut t n)),geom_zero ht]
    all_goals
      try
        have z := right t (g t) t 1 c
        rw [sub_zero,geom_zero ht] at z
        rw [z]
      field_simp
      <;> ring
  · have a := p (positive ht).2.2.2.1
    convert SP.link (K := lib t n t 1) B (1/geom t (1/g t) n (cut t n))
      (by positivity) (cut t n) (size t n) (cut t n) 0 using 1 <;>
      simp only [lib,left t _ _ _ c,left t _ _ _ (le_refl (cut t n)),geom_zero ht]
    all_goals
      try
        have z := right t (1/g t) 1 t c
        rw [sub_zero,geom_zero ht] at z
        rw [z]
      field_simp
      <;> ring

end
end Diode.Cascade

