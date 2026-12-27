import RigGraph
import FiveSharp
import Mathlib.Tactic.FinCases

/-! The midpoint equations imply a common rotation through ± 2π/5.
All five labels can be chosen along the positive net flow. -/
noncomputable section
namespace Five.Bridge.Rigid
open Real Finset
set_option maxHeartbeats 1500000

def turn (s : ℝ) : ℂ := (Real.cos phi : ℂ) + ((s * Real.sin phi : ℝ) : ℂ) * Complex.I

lemma sine_pos : 0 < Real.sin phi := by
  unfold phi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma cpos : 0 < 1 - Real.cos phi := by
  have hl := Real.cos_le_one phi
  by_contra! h
  have he : Real.cos phi = 1 := by linarith
  have hu := Real.sin_sq_add_cos_sq phi
  rw [he] at hu
  linarith [pow_pos sine_pos 2]

lemma cot_sin : (5*q0)*Real.sin phi = 1 + Real.cos phi := by
  have hp : 0 < Real.sin (π/5) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold q0 cotW phi
  rw [← div_eq_mul_one_div,Real.sin_two_mul,Real.cos_two_mul]
  field_simp
  ring

lemma cot_cos : (5*q0)*(1-Real.cos phi) = Real.sin phi := by
  apply mul_left_cancel₀ sine_pos.ne'
  linarith only [congrArg (fun v : ℝ => v*(1-Real.cos phi)) cot_sin,
    Real.sin_sq_add_cos_sq phi]

lemma turn_exp (s : ℝ) (hs : s = 1 ∨ s = -1) :
    turn s = Complex.exp (((s*phi : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  rcases hs with rfl|rfl <;> simp [turn]

lemma turn_sq_ne {s : ℝ} (hs : s = 1 ∨ s = -1) : turn s ^ 2 ≠ 1 := by
  have him : (turn s).im ≠ 0 := by
    rcases hs with rfl|rfl <;> simp [turn,sine_pos.ne',-Complex.ofReal_sin,-Complex.ofReal_cos]
  intro he
  rcases sq_eq_one_iff.mp he with h|h <;> simp [h] at him

lemma turn_inverse {s : ℝ} (hs : s = 1 ∨ s = -1) :
    turn (-s) * turn s = 1 := by
  rw [turn_exp s hs,turn_exp (-s) (by rcases hs with rfl|rfl <;> simp),← Complex.exp_add]
  simp

private lemma cayley (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 + ((s*(5*q0) : ℝ) : ℂ)*Complex.I) * turn s =
      -1 + ((s*(5*q0) : ℝ) : ℂ)*Complex.I := by
  rcases hs with rfl|rfl <;> apply Complex.ext <;> simp [turn,Complex.mul_re,Complex.mul_im,-Complex.ofReal_sin,-Complex.ofReal_cos] <;>
    linarith only [cot_sin,cot_cos]

private lemma rotate {s : ℝ} (hs : s = 1 ∨ s = -1) (v w : ℂ)
    (hx : (v.re+w.re)/5 = (s*q0)*(w.im-v.im))
    (hy : (v.im+w.im)/5 = -(s*q0)*(w.re-v.re)) :
    w = turn s * v := by
  have hne : 1 + ((s*(5*q0) : ℝ) : ℂ)*Complex.I ≠ 0 := by
    intro h
    have hu := congrArg Complex.re h
    simp at hu
  apply mul_left_cancel₀ hne
  rw [← mul_assoc _ (turn s) v,cayley s hs]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> linarith only [hx,hy]

variable {ι : Type*} [Fintype ι] {f : ι → ι → ℝ} {v : ι → ℂ}

theorem common_turn (h : Tight f (xy v)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i j, pos f i j → v j = turn s * v i := by
  obtain ⟨u,t,ht,hstep,_⟩ := tight_steps h
  let s : ℝ := if 0 < t then 1 else -1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  refine ⟨s,hs,?_⟩
  intro i j hij
  obtain ⟨l,hc,hd,hn⟩ := return_cycle h.bal hij
  obtain ⟨_,_,_,_,A,ha,hp,hx,hy⟩ := cycle_info u t ht hstep i j l hc hd hn
  have he : A = s*q0 := by
    unfold s
    split
    · rename_i h'
      rw [one_mul,← ha,abs_of_pos (pos_of_mul_pos_right hp h'.le)]
    · rename_i h'
      have ha' : A < 0 := by
        by_contra! h0
        exact not_le_of_gt hp (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h') h0)
      rw [neg_one_mul,← ha,abs_of_neg ha',neg_neg]
  rw [he] at hx hy
  exact rotate hs _ _ hx hy

private def label (i a b c d : ι) : Fin 5 → ι
  | 0 => i
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d

/-- A labeling in the direction of positive net flow. -/
theorem labels (h : Tight f (xy v)) (hn : Fintype.card ι = 5) :
    ∃ e : Fin 5 ≃ ι, ∀ n : Fin 5, pos f (e n) (e (n+1)) := by
  classical
  obtain ⟨x,y,hxy⟩ := current_exists h.bal h.nz
  obtain ⟨i,a,hia⟩ : ∃ i a, pos f i a := by
    rcases lt_or_gt_of_ne hxy with ht|ht
    · exact ⟨y,x,ht⟩
    · exact ⟨x,y,ht⟩
  obtain ⟨l,hc,hd,hnd⟩ := return_cycle h.bal hia
  have hl := (positive_cycle h i a l hc hd hnd).1
  obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro he; simp [he] at hl)
  obtain ⟨c,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro he; simp [he] at hl)
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro he; simp [he] at hl)
  obtain ⟨w,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro he; simp [he] at hl)
  have he : l = [] := by simpa using hl
  subst l
  change w = i at hd
  subst w
  have huniv : [a,b,c,d,i].toFinset = univ := by
    apply eq_univ_of_card
    rw [List.card_toFinset,List.dedup_eq_self.mpr hnd,hn]
    rfl
  have hs : Function.Surjective (label i a b c d) := by
    intro z
    have hz : z ∈ [a,b,c,d,i].toFinset := by rw [huniv]; exact mem_univ _
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩
  have hb := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hs,(Fintype.card_fin 5).trans hn.symm⟩
  refine ⟨Equiv.ofBijective _ hb,?_⟩
  intro n
  simp only [List.chain_cons] at hc
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := hc
  fin_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end Five.Bridge.Rigid
