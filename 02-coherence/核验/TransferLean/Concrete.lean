import Tangency
import Modes

/-! End-to-end composition conditional on the geometry of one reading
and on a positive-current decomposition with the lower estimate (4). -/
noncomputable section
namespace RingTransfer.Scalar
open Five Five.Bridge

variable {κ : Type*} {G : Geometry κ} {J L : κ → Prop} {C B u v lo x hi : ℝ}

/-- Here x is the single crossing in t-coordinates. The hypotheses specify
the two feasible domains, equality at x and the actual geometric data, with
no hypotheses about t-derivatives, ratio monotonicity, order of slopes,
transfer, global support or aggregate upper bounds. -/
structure Inputs (G : Geometry κ) (J L : κ → Prop) (C B u v lo x hi : ℝ) : Prop where
  Cpos : 0 < C
  Bpos : 0 < B
  vpos : 0 < v
  order : v < u
  left_ok : u < x
  right_ok : v ≤ lo
  lower : lo < x
  upper : x < hi
  crossing : fee C u x = fee B v x
  geom : ∀ c, 0 < G.area c → 0 < G.eff c ∧
    ∃ A > 0, ∀ b > 0, G.cost c b = kernel A (G.eff c) b
  regJ : ∀ c, 0 < G.area c → J c → ∀ b > 0, G.cost c b = kernel C (2*Real.sqrt (u/C)) b
  regL : ∀ c, 0 < G.area c → L c → ∀ b > 0, G.cost c b = kernel B (2*Real.sqrt (v/B)) b
  short : ∀ t, x < t → t < hi → ∀ c, Bad G (arm C u J) (slope C u t) c →
    G.eff c < 2*Real.sqrt (u/C)
  long : ∀ t, lo < t → t < x → ∀ c, Bad G (arm B v L) (slope B v t) c →
    2*Real.sqrt (v/B) < G.eff c
  exclusion : Excludes G (arm C u J) (arm B v L) x

theorem scalar_window (I : Inputs G J L C B u v lo x hi) :
    Window G (arm C u J) (arm B v L) lo x hi := by
  have hu := I.vpos.trans I.order
  refine ⟨tangency J I.Cpos hu, tangency L I.Bpos I.vpos,?_,?_,I.left_ok,I.right_ok,
    I.lower,I.upper,I.crossing,crossing_order I.Cpos I.Bpos I.vpos I.order I.left_ok I.crossing,
    I.short,I.long,I.exclusion⟩
  · apply comparison I.regJ _ I.geom
    exact ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hu I.Cpos)),C,I.Cpos,fun _ _ => rfl⟩
  · apply comparison I.regL _ I.geom
    exact ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos I.vpos I.Bpos)),B,I.Bpos,fun _ _ => rfl⟩

theorem selected_pos (I : Inputs G J L C B u v lo x hi) {t : ℝ} (ht : t ∈ Set.Ioo lo hi)
    (a : Arm κ) (ha : Chosen (arm C u J) (arm B v L) a x t) : 0 < a.F t := by
  rcases ha with ⟨hs,rfl⟩ | ⟨_,rfl⟩
  · exact fee_pos I.Cpos (I.vpos.trans I.order) (I.left_ok.trans_le hs)
  · exact fee_pos I.Bpos I.vpos (I.right_ok.trans_lt ht.1)

variable {ι : Type*} [Fintype ι] [Fintype κ] {μ : ι → ℝ} {k : ι → ι → ℝ}
    {z : ι → ℂ} {r ω p : ℝ}

/-- The upper bound for the selected branch and necessary equality
conditions. Identifying the envelope among all integers, constructing the
witness and completing the rigidity argument are separate tasks. -/
theorem scalar_mode (hk : ∀ i j, 0 ≤ k i j) (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0)
    (hQ : allMass (xy z) = 1)
    (P : Decomposition G (W (flow μ k) (xy z)) (D (flow μ k) (xy z)) (sigma (flow μ k)))
    (I : Inputs G J L C B u v lo x hi) (ht : r/|ω| ∈ Set.Ioo lo hi) :
    0 < r ∧ 0 < sigma (flow μ k) ∧ ∃ a b,
      Chosen (arm C u J) (arm B v L) a x (r/|ω|) ∧ Supports G a (r/|ω|) b ∧
      p*ω^2/(r*sigma (flow μ k)) ≤ 1/((r/|ω|) * a.F (r/|ω|)) ∧
      (p*ω^2/(r*sigma (flow μ k)) = 1/((r/|ω|) * a.F (r/|ω|)) →
        p = V μ z ∧ (∀ i, z i ≠ 0 → μ i = p) ∧ Saturated P a (r/|ω|) b) :=
  window_mode hk hp hl hb hz hm hω hQ P (scalar_window I) ht (selected_pos I ht)

#print axioms scalar_window
#print axioms selected_pos
#print axioms scalar_mode
end RingTransfer.Scalar
