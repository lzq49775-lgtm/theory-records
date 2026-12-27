import Swing.DriftSigns

/-! Only the interior extrema carry thermal mass. The two endpoint
multipliers correspond to an unknown linear trend and bounded errors. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {a d q : ℝ}

theorem spectra (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n)) :
    ∃ A B : Net,
      amplitude A - amplitude B = 1 + excess n a ∧
      amplitude A + amplitude B = (curve n a).eval 1 + excess n a * (curve n a).eval 0 ∧
      ∀ k < n, reading A k - reading B k = excess n a - mult n a n * (-1:ℝ)^k := by
  let u := fun i => if i ∈ inner n then -site n a i else 1/2
  let f := fun i => (|mult n a i|+mult n a i)/2
  let g := fun i => (|mult n a i|-mult n a i)/2
  have hu (i : ℕ) : u i ∈ OpenUnit := by
    unfold u
    split
    next hi => exact ⟨neg_pos.mpr (site_box hn ha hi).2,neg_lt.mpr (site_box hn ha hi).1⟩
    next => constructor <;> norm_num
  have hf (i : ℕ) : 0 ≤ f i := by
    unfold f
    linarith only [neg_le_abs (mult n a i)]
  have hg (i : ℕ) : 0 ≤ g i := div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  obtain ⟨A,ha1,ha2⟩ := mixture (inner n) u f hu hf
  obtain ⟨B,hb1,hb2⟩ := mixture (inner n) u g hu hg
  refine ⟨A,B,?_,?_,?_⟩
  · rw [ha1,hb1,← Finset.sum_sub_distrib,← inner_mass hn ha]
    exact Finset.sum_congr rfl fun i _ => by unfold f g; ring
  · rw [ha1,hb1,← Finset.sum_add_distrib,← inner_variation hn ho ha]
    exact Finset.sum_congr rfl fun i _ => by unfold f g; ring
  intro k hk
  rw [ha2,hb2,← Finset.sum_sub_distrib,← inner_motion hn ha hk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [u,if_pos hi,f,g]
  ring

theorem displacement {A B : Net}
    (hr : ∀ k < n, reading A k - reading B k = 4*d-q*(-1:ℝ)^k) :
    ∀ k ≤ n, temperature A k - temperature B k =
      2*d*(1-(-1:ℝ)^k)-q*(k:ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := Thermo.equal (n:=0) A B (fun i hi => by omega) 0 le_rfl
    simp [h]
  | succ k ih =>
    intro hk
    have h := hr k hk
    rw [reading_eq,reading_eq] at h
    rw [← mul_sub] at h
    have hh : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
    let g := temperature A (k+1)-temperature A k-(temperature B (k+1)-temperature B k)
    have e : g = 4*d*(-1:ℝ)^k-q := by
      calc
        _ = ((-1:ℝ)^k*g)*(-1:ℝ)^k := by rw [mul_right_comm,hh,one_mul]
        _ = _ := by unfold g; rw [h,sub_mul,mul_assoc q,hh,mul_one]
    unfold g at e
    push_cast
    rw [pow_succ]
    linarith only [ih (Nat.le_of_succ_le hk),e]

theorem common {A B : Net} (hd : 0 ≤ d)
    (hr : ∀ k < n, reading A k - reading B k = 4*d-q*(-1:ℝ)^k) :
    ∃ t, sees n d A t ∧ sees n d B t := by
  let t := fun k : ℕ => temperature B k - d*(-1:ℝ)^k
  have h (k : ℕ) : |d*(-1:ℝ)^k| = d := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg hd]
  refine ⟨t,⟨-2*d,q,?_⟩,⟨0,0,?_⟩⟩
  · intro k hk
    have e : t k - (-2*d + q*(k:ℝ) + temperature A k) = d*(-1:ℝ)^k := by
      unfold t
      linarith only [displacement hr k hk]
    rw [e,h]
  · intro k _
    rw [show t k - (0+0*(k:ℝ)+temperature B k) = -(d*(-1:ℝ)^k) by unfold t; ring,
      abs_neg,h]

end PulseThermal.Swing.Cycle.Drift
