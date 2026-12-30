import FixTight
import FixRemainder

/-! Common deletion vector for signed moments. Its total mass includes the
pre-rounding half-loss and the outputs still reading unfixed variables. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {G H : Peel.Model E V} {s a b D : Finset E} {n d r : ℕ}

def removed (H : Peel.Model E V) (b a D : Finset E) (y : E → ℚ) (e : E) : ℚ :=
  (if e ∈ b \ a then H.z e / 2 else 0) + (if e ∈ D then y e else 0)

omit [DecidableEq V] in
theorem removed_sum (H : Peel.Model E V) (hb : b ⊆ s) (ha : a ⊆ b) (hD : D ⊆ a)
    (y w : E → ℚ) :
    ∑ e ∈ s, removed H b a D y e * w e =
      (∑ e ∈ b \ a, H.z e * w e)/2 + ∑ e ∈ D, y e * w e := by
  have lift (u : Finset E) (hu : u ⊆ s) (f : E → ℚ) :
      (∑ e ∈ s, (if e ∈ u then f e else 0)*w e) = ∑ e ∈ u, f e * w e := by
    have he : s.filter (fun e => e ∈ u) = u := by
      ext e
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hu h,h⟩⟩
    simp only [ite_mul,zero_mul,← sum_filter,he]
  simp only [removed,add_mul,sum_add_distrib]
  rw [lift (b \ a) (Subset.trans sdiff_subset hb) (fun e => H.z e/2),
      lift D (Subset.trans (Subset.trans hD ha) hb) y]
  congr 1
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem removed_bound (hb : b ⊆ s) (ha : a ⊆ b) (hD : D ⊆ a) (hc : D.card ≤ charge r d)
    {y : E → ℚ} (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (hd : 2 ≤ d)
    (hl : (d : ℚ) * ∑ e ∈ b \ a, H.z e ≤ 12*n + 5*d*r) :
    (∀ e ∈ s, 0 ≤ removed H b a D y e) ∧
    ∑ e ∈ s, removed H b a D y e ≤ allowance n r d := by
  constructor
  · intro e _
    unfold removed
    split_ifs <;> linarith [H.pos e,(hy e).1]
  have heq := removed_sum H hb ha hD y (fun _ => 1)
  simp only [mul_one] at heq
  rw [heq]
  have hu : ∑ e ∈ D, y e ≤ (charge r d : ℚ) := by
    have h := sum_le_card_nsmul D y 1 (fun e _ => (hy e).2)
    rw [nsmul_eq_mul,mul_one] at h
    exact h.trans (by exact_mod_cast hc)
  have hp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ hp
  unfold allowance
  have he : (d : ℚ)*(6*(n : ℚ)/d) = 6*n := mul_div_cancel₀ _ hp.ne'
  linarith [mul_le_mul_of_nonneg_left hu hp.le]

variable [Fintype E]

/-- Main signed result. The only graph premise is six-colorability of small
cubic subinstances. All r statistics use the same matching and the same vector. -/
theorem signed (hs : Peel.Feas G s) (w : Fin r → E → ℚ)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d)
    (hcol : Colorable G s d) :
    ∃ S ⊆ s, Peel.Matching G S ∧ ∃ δ : E → ℚ,
      (∀ e ∈ s, 0 ≤ δ e) ∧ (∑ e ∈ s, δ e ≤ allowance rows.card r d) ∧
      ∀ j, (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e = ∑ e ∈ s, δ e * w j e := by
  obtain ⟨H,hH,b,hb,hfb,hsp,hstat⟩ := Peel.compress hs w rows hr
  obtain ⟨a,ha,core,k,hk,ho,hc,h3,hdeg,hl⟩ := layered3 hfb hsp hd
  have has := Subset.trans ha hb
  obtain ⟨key,time,p,pick,hsim,hbounds⟩ := simulate3 hdeg ho hc hk hd h3 (hfb.sub ha)
    (hcol.sub has hH)
  obtain ⟨S,hS,hok,D,hD,hcount,y,hy,hrem⟩ := hsim.residual_moments hbounds hd w
  obtain ⟨hn,hm⟩ := removed_bound hb ha hD hcount hy hd hl
  refine ⟨S,Subset.trans hS has,?_,removed H b a D y,hn,hm,?_⟩
  · unfold Peel.Matching at hok ⊢
    rwa [hH] at hok
  intro j
  rw [removed_sum H hb ha hD,← hstat j,← hrem j]
  have hh := sum_sdiff (f := fun e => H.z e * w j e) ha
  linarith

/-- Nonnegative moments give the simultaneous one-sided loss bound. -/
theorem from_six (hs : Peel.Feas G s) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d)
    (hcol : Colorable G s d) : Rounded G s w M rows.card d := by
  obtain ⟨S,hS,hok,δ,hn,hm,he⟩ := signed hs w rows hr hd hcol
  refine ⟨S,hS,hok,?_⟩
  intro j
  dsimp only
  rw [he j]
  constructor
  · exact sum_nonneg fun e he => mul_nonneg (hn e he) ((hw j).2 e he).1
  calc
    _ ≤ ∑ e ∈ s, δ e * M j :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left ((hw j).2 e he).2 (hn e he)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm (hw j).1

end Fixing
