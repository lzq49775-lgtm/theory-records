import CascadeLaw

/-! Local primitive data at one interface on the first half of the interval. -/
namespace Diode.Cascade
noncomputable section
open Ports Material

structure Band (t L c q l r : ℝ) (K : ℝ → ℝ) where
  B : ℝ
  E : ℝ
  z : ℝ
  w : ℝ
  hB : 0 < B
  hE : 0 < E
  hz : 0 < z
  hw : 0 < w
  previous : width t*z ≤ B
  next : width t*w ≤ E
  rising : q=g t → t^2*B ≤ w
  falling : q=1/g t → t^2*E ≤ z
  zero : K 0 = 0
  full : K L = (l+r)*(B+E)
  pre : ∀ a, 0 ≤ a → a ≤ width t → K (c-a) = l*(B-z*a)
  post : ∀ a, 0 ≤ a → a ≤ width t → K (c+a) = l*(B+w*a)
  upper : ∀ a, 0 ≤ a → a ≤ width t → K (L-(c-a)) = (l+r)*(B+E)-r*(B-z*a)
  lower : ∀ a, 0 ≤ a → a ≤ width t → K (L-(c+a)) = (l+r)*(B+E)-r*(B+w*a)

variable {t q l r : ℝ} {i n : ℕ}

private theorem big (ht : 16 ≤ t) : t^2*width t ≤ g t-1 := by
  obtain ⟨a,ha,eq⟩ : ∃ a : ℝ, 0 ≤ a ∧ t=16+a := ⟨t-16,by linarith,by ring⟩
  rw [eq]
  apply sub_nonneg.mp
  unfold width g
  ring_nf
  positivity

theorem band (ht : 16 ≤ t) (hi : i+1 < n) (hq : 0 < q) (l r : ℝ) :
    Nonempty (Band t (size t n) (cut t (i+1)) q l r (lawAt t n q l r)) := by
  have h := positive ht
  have hw := h.2.1
  have hk := (geom_strict ht hq n).monotone
  have ext := (cut_mono ht) hi
  let c := cut t (i+1)
  let B := geom t q n c
  let E := geom t q n (cut t n)-B
  let z := q^i
  let w := q^(i+1)
  have hz : 0 < z := pow_pos hq _
  have hw' : 0 < w := pow_pos hq _
  have inc : width t*z ≤ B := by
    have u := hk (cut_nonneg t i)
    rw [geom_zero ht] at u
    dsimp [B,c,z]
    rw [step ht q (by omega)]
    linarith
  have fin : width t*w ≤ E := by
    have v := hk ((cut_mono ht).monotone hi)
    rw [step ht q hi] at v
    dsimp [E,w,B,c]
    linarith only [v]
  have hB := (mul_pos hw hz).trans_le inc
  have hE := (mul_pos hw hw').trans_le fin
  have a {v : ℝ} (hv : 0 ≤ v) : c-v ≤ cut t n := (sub_le_self _ hv).trans ext.le
  have b {v : ℝ} (hv : v ≤ width t) : c+v ≤ cut t n := by
    have k := (cut_mono ht).monotone hi
    rw [cut_succ] at k
    exact (add_le_add le_rfl hv).trans k
  have be : B+E = geom t q n (cut t n) := by unfold E;ring
  refine ⟨⟨B,E,z,w,hB,hE,hz,hw',inc,fin,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro eq
    have g₁ : 0 < g t-1 := lt_of_lt_of_le (by have := h.1; positivity : 0 < t^2*width t) (big ht)
    have u : (g t-1)*B = (w-1)*width t := by
      rw [← eq]
      exact geometric_sum ht q hi.le
    apply le_of_mul_le_mul_left _ g₁
    linarith only [congrArg (fun v => t^2*v) u, mul_le_mul_of_nonneg_right (big ht) hw'.le,
      mul_nonneg (sq_nonneg t) hw.le]
  · intro eq
    have g₁ : 0 < g t-1 := lt_of_lt_of_le (by have := h.1; positivity : 0 < t^2*width t) (big ht)
    have rel : g t*q = 1 := by rw [eq,mul_one_div,div_self h.2.2.1.ne']
    have u := geometric_sum ht q (le_refl n)
    have v := geometric_sum ht q hi.le
    have s : (g t-1)*E = (z-g t*q^n)*width t := by
      dsimp only [E,B,c,z]
      rw [pow_succ] at v
      linarith only [congrArg (fun y => g t*y) u,congrArg (fun y => g t*y) v,
        congrArg (fun y => y*geom t q n (cut t n)) rel,
        congrArg (fun y => y*geom t q n (cut t (i+1))) rel,
        congrArg (fun y => y*q^i*width t) rel]
    apply le_of_mul_le_mul_left _ g₁
    have hh := h.2.2.1
    linarith only [congrArg (fun v => t^2*v) s,mul_le_mul_of_nonneg_right (big ht) hz.le,
      (by positivity : 0 ≤ t^2*g t*q^n*width t)]
  · rw [left t q l r (cut_nonneg t n),geom_zero ht,mul_zero]
  · have v := right t q l r (cut_nonneg t n)
    rw [sub_zero,geom_zero ht,mul_zero,sub_zero] at v
    rw [be];exact v
  · intro v hv hv'
    rw [left t q l r (a hv)]
    exact congrArg (l*·) (before ht q (by omega : i < n) hv hv')
  · intro v hv hv'
    rw [left t q l r (b hv')]
    exact congrArg (l*·) (cell ht q hi hv hv')
  · intro v hv hv'
    rw [right t q l r (a hv),be,before ht q (by omega : i < n) hv hv']
  · intro v hv hv'
    rw [right t q l r (b hv'),be,cell ht q hi hv hv']

end
end Diode.Cascade

