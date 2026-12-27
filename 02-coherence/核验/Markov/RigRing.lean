import RigTurn
noncomputable section
namespace Five.Bridge.Rigid
open Finset Real
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] {μ : ι → ℝ} {k : ι → ι → ℝ} {v : ι → ℂ}
    {s r ω p : ℝ} {e : Fin 5 ≃ ι}

/- Distinctness follows from the five-cycle, nonzero readings and a
rotation whose square is not one. -/
omit [Fintype ι] in
theorem values_injective (hs : s = 1 ∨ s = -1)
    (hv : ∀ i, v i ≠ 0) (hr : ∀ n : Fin 5, v (e (n+1)) = turn s * v (e n)) :
    Function.Injective v := by
  have h2 (n : Fin 5) : v (e (n+1+1)) ≠ v (e n) := by
    intro he
    have h : turn s ^ 2 * v (e n) = 1 * v (e n) := by
      rw [one_mul, sq,mul_assoc,← hr,← hr]
      exact he
    exact turn_sq_ne hs (mul_right_cancel₀ (hv _) h)
  have h1 (n : Fin 5) : v (e (n+1)) ≠ v (e n) := by
    intro he
    exact h2 n (by rw [hr (n+1),he,← hr n,he])
  have cases5 : ∀ n m : Fin 5, n=m ∨ n=m+1 ∨ n=m+1+1 ∨ m=n+1 ∨ m=n+1+1 := by decide
  intro i j hij
  obtain ⟨n,rfl⟩ := e.surjective i
  obtain ⟨m,rfl⟩ := e.surjective j
  rcases cases5 n m with h|h|h|h|h
  · rw [h]
  · rw [h] at hij
    exact absurd hij (h1 m)
  · rw [h] at hij
    exact absurd hij (h2 m)
  · rw [h] at hij
    exact absurd hij.symm (h1 n)
  · rw [h] at hij
    exact absurd hij.symm (h2 n)

omit [Fintype ι] in
lemma harmonic (hs : s = 1 ∨ s = -1)
    (hr : ∀ n : Fin 5, v (e (n+1)) = turn s * v (e n)) (n : Fin 5) :
    v (e n) = Complex.exp (((s*phi : ℝ) : ℂ) * Complex.I) ^ n.val * v (e 0) := by
  rw [← turn_exp s hs]
  have h1 : v (e 1) = turn s * v (e 0) := hr 0
  have h2 : v (e 2) = turn s * v (e 1) := hr 1
  have h3 : v (e 3) = turn s * v (e 2) := hr 2
  have h4 : v (e 4) = turn s * v (e 3) := hr 3
  fin_cases n
  · change v (e 0) = turn s ^ 0 * v (e 0)
    simp
  · change v (e 1) = turn s ^ 1 * v (e 0)
    rw [h1,pow_one]
  · change v (e 2) = turn s ^ 2 * v (e 0)
    rw [h2,h1]
    ring
  · change v (e 3) = turn s ^ 3 * v (e 0)
    rw [h3,h2,h1]
    ring
  · change v (e 4) = turn s ^ 4 * v (e 0)
    rw [h4,h3,h2,h1]
    ring

lemma no_chords (h : Tight (flow μ k) (xy v)) (hk : ∀ i j, 0 ≤ k i j)
    (hμ : ∀ i, 0 < μ i) (hi : Function.Injective v)
    (ht : ∀ i j, pos (flow μ k) i j → v j = turn s * v i)
    (hl : ∀ n : Fin 5, pos (flow μ k) (e n) (e (n+1))) :
    ∀ n m : Fin 5, m ≠ n → m ≠ n+1 → m ≠ n-1 → k (e n) (e m) = 0 := by
  have unique (a b : Fin 5) (hab : pos (flow μ k) (e a) (e b)) : b = a+1 :=
    e.injective (hi ((ht _ _ hab).trans (ht _ _ (hl a)).symm))
  intro n m h₀ h₁ h₂
  by_contra hn
  have hp : 0 < flow μ k (e n) (e m) :=
    mul_pos (hμ _) (lt_of_le_of_ne (hk _ _) (Ne.symm hn))
  rcases lt_trichotomy (flow μ k (e m) (e n)) (flow μ k (e n) (e m)) with he|he|he
  · exact h₁ (unique n m he)
  · obtain ⟨_,_,_,_,hu⟩ := tight_steps h
    have hv := hu _ _ hp he.symm
    have heq : v (e n) = v (e m) :=
      Complex.ext (congrArg Prod.fst hv) (congrArg Prod.snd hv)
    exact h₀ (e.injective (hi heq.symm))
  · exact h₂ (eq_sub_iff_add_eq.mpr (unique m n he).symm)

private lemma nearest_sum (hn : ∀ n m : Fin 5,
    m ≠ n → m ≠ n+1 → m ≠ n-1 → k (e n) (e m) = 0) (n : Fin 5) :
    generator k v (e n) =
      (k (e n) (e (n+1)) : ℂ) * (v (e (n+1)) - v (e n)) +
      (k (e n) (e (n-1)) : ℂ) * (v (e (n-1)) - v (e n)) := by
  classical
  let F (j : ι) := (k (e n) j : ℂ) * (v j - v (e n))
  have hdiff : e (n+1) ≠ e (n-1) :=
    e.injective.ne ((by decide : ∀ a : Fin 5, a+1 ≠ a-1) n)
  calc
    _ = ∑ j : ι, ((if j = e (n+1) then F j else 0) +
                   (if j = e (n-1) then F j else 0)) := by
      unfold generator
      refine sum_congr rfl (fun j _ => ?_)
      by_cases h1 : j = e (n+1)
      · subst j
        rw [if_pos rfl,if_neg hdiff,add_zero]
      by_cases h2 : j = e (n-1)
      · subst j
        rw [if_neg hdiff.symm,if_pos rfl,zero_add]
      rw [if_neg h1,if_neg h2,zero_add]
      obtain ⟨m,rfl⟩ := e.surjective j
      by_cases h0 : m = n
      · simp [h0]
      · rw [hn n m h0 (fun he => h1 (congrArg e he)) (fun he => h2 (congrArg e he))]
        simp
    _ = _ := by simp [sum_add_distrib,F]

private lemma rate_parts (hs : s = 1 ∨ s = -1)
    (hv : ∀ i, v i ≠ 0) (hm : mode k v r ω)
    (ht : ∀ n : Fin 5, v (e (n+1)) = turn s * v (e n))
    (hn : ∀ n m : Fin 5, m ≠ n → m ≠ n+1 → m ≠ n-1 → k (e n) (e m) = 0)
    (n : Fin 5) :
    (k (e n) (e (n+1)) + k (e n) (e (n-1))) * (1-Real.cos phi) = r ∧
    (k (e n) (e (n+1)) - k (e n) (e (n-1))) * (s*Real.sin phi) = ω := by
  have hb : v (e (n-1)) = turn (-s) * v (e n) := by
    have hu := ht (n-1)
    rw [sub_add_cancel] at hu
    rw [hu,← mul_assoc,turn_inverse hs,one_mul]
  have hu := hm (e n)
  rw [nearest_sum hn n,ht n,hb] at hu
  have he : (k (e n) (e (n+1)) : ℂ)*(turn s-1) + (k (e n) (e (n-1)) : ℂ)*(turn (-s)-1)
      = -(r : ℂ) + (ω : ℂ)*Complex.I := by
    apply mul_right_cancel₀ (hv (e n))
    rw [← hu]
    ring
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp [turn,Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos,-Complex.ofReal_sin] at hx hy
  constructor <;> linarith only [hx,hy]

/-- Classification up to the relabeling e. The diagonal is unrestricted
since it cancels from the jump generator and all currents. -/
def RingCase (μ : ι → ℝ) (k : ι → ι → ℝ) (v : ι → ℂ) (r ω p : ℝ) :=
  ∃ (e : Fin 5 ≃ ι) (A B s : ℝ),
    0 ≤ B ∧ B < A ∧ (s = 1 ∨ s = -1) ∧ 0 < s*ω ∧
    (∀ i, μ i = p) ∧
    (∀ n : Fin 5, k (e n) (e (n+1)) = A) ∧
    (∀ n : Fin 5, k (e n) (e (n-1)) = B) ∧
    (∀ n m : Fin 5, m ≠ n → m ≠ n+1 → m ≠ n-1 → k (e n) (e m) = 0) ∧
    v (e 0) ≠ 0 ∧
    (∀ n : Fin 5, v (e n) = Complex.exp (((s*phi : ℝ) : ℂ) * Complex.I) ^ n.val * v (e 0)) ∧
    (A+B)*(1-Real.cos phi) = r ∧ (A-B)*(s*Real.sin phi) = ω

theorem mode_necessary (hk : ∀ i j, 0 ≤ k i j) (hc : connected k)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i) (hb : balanced (flow μ k))
    (hv : v ≠ 0) (hm : mode k v r ω) (hω : ω ≠ 0)
    (he : p*ω^2 = k0*r*sigmaPS (flow μ k)) :
    RingCase μ k v r ω p := by
  obtain ⟨hn,hμ,q,hq,hu⟩ := mode_card hk hc hp hl hb hv hm hω he
  have h := mode_tight hk hp hl hb hv hm hω he
  obtain ⟨e,he'⟩ := labels h hn
  obtain ⟨s,hs,ht⟩ := common_turn h
  have hne (i : ι) : v i ≠ 0 := by
    intro h0
    have hh := hu i
    simp [xy,h0,norm2] at hh
    exact hq.ne hh
  have hr (n : Fin 5) := ht _ _ (he' n)
  have hi := values_injective hs hne hr
  have hch := no_chords h hk (fun i => hp.trans_le (hl i)) hi ht he'
  have hf := rate_parts hs hne hm hr hch
  let A := k (e 0) (e (0+1))
  let B := k (e 0) (e (0-1))
  have hsn : s*Real.sin phi ≠ 0 := mul_ne_zero
    (by rcases hs with rfl|rfl <;> norm_num) sine_pos.ne'
  have hconst (n : Fin 5) : k (e n) (e (n+1)) = A ∧ k (e n) (e (n-1)) = B := by
    have ha := mul_right_cancel₀ cpos.ne' ((hf n).1.trans (hf 0).1.symm)
    have hd := mul_right_cancel₀ hsn ((hf n).2.trans (hf 0).2.symm)
    dsimp only [A,B]
    constructor <;> linarith only [ha,hd]
  have hab : B < A := by
    have hu' := he' 0
    unfold pos flow at hu'
    have hbn : k (e (0+1)) (e 0) = B := by
      have hb' := (hconst (0+1)).2
      rwa [add_sub_cancel_right] at hb'
    rw [hbn,hμ,hμ] at hu'
    exact lt_of_mul_lt_mul_left hu' hp.le
  have hw : 0 < s*ω := by
    have hsi : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    have he0 : (A-B)*(s*Real.sin phi) = ω := (hf 0).2
    rw [← he0,show s * ((A-B)*(s*Real.sin phi)) = s^2 * ((A-B)*Real.sin phi) by ring,
      hsi,one_mul]
    exact mul_pos (sub_pos.mpr hab) sine_pos
  exact ⟨e,A,B,s,hk _ _,hab,hs,hw,hμ,fun n => (hconst n).1,fun n => (hconst n).2,
    hch,hne _,harmonic hs hr,(hf 0).1,(hf 0).2⟩

end Five.Bridge.Rigid
