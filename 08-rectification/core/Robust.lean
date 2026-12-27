import SmoothPairs
import TrialTable

/-! Uniform separation for all admissible primitive and geometry errors.
Geometry is fixed across both experiments. No solved internal temperatures
are assumptions of the estimate. -/
namespace Diode.Smooth
noncomputable section
open Bridge Bridge.Node Material

def Geometry (w : Bond Node → ℝ) :=
  ∀ e ∈ edges, 99/100*weight e ≤ w e ∧ w e ≤ 101/100*weight e

def flux (J : Material → ℝ → ℝ) (w : Bond Node → ℝ) (x : Node → ℝ) (e : Bond Node) :=
  w e*(J e.m (x e.b)-J e.m (x e.a))

def revFlux (J : Material → ℝ → ℝ) (w : Bond Node → ℝ) (x : Node → ℝ) (e : Bond Node) :=
  w e*(J e.m (x e.a)-J e.m (x e.b))

structure Steady (J : Material → ℝ → ℝ) (w : Bond Node → ℝ)
    (a b : Node → ℝ) (f r : ℝ) : Prop where
  terminals : a v0=0 ∧ a v4=21 ∧ b v0=21 ∧ b v4=0
  forward : ∀ φ, action (flux J w a) φ edges=f*(φ v4-φ v0)
  reverse : ∀ φ, action (revFlux J w b) φ edges=r*(φ v4-φ v0)

variable {J : Material → ℝ → ℝ} {w : Bond Node → ℝ}
variable {e : Bond Node} {x X f r : ℝ} {a b : Node → ℝ}

theorem Geometry.pos (g : Geometry w) (he : e ∈ edges) : 0 < w e :=
  (mul_pos (by norm_num) (nominal e he).1).trans_le (g e he).1

private theorem product (j : Perturbed J) (g : Geometry w)
    (he : e ∈ edges) (o : x < X) :
    9801/10000*(weight e*(K e.m X-K e.m x)) ≤ w e*(J e.m X-J e.m x) ∧
    w e*(J e.m X-J e.m x) ≤ 10201/10000*(weight e*(K e.m X-K e.m x)) := by
  have k := sub_pos.mpr (strict e.m o)
  have m := sub_pos.mpr (j.strictJ e.m o)
  have p := (nominal e he).1
  have u := g e he
  have v := j e.m _ _ o.le
  constructor
  · have s := mul_le_mul u.1 v.1 (mul_pos (by norm_num) k).le (g.pos he).le
    linarith only [s]
  have s := mul_le_mul u.2 v.2 m.le (mul_pos (by norm_num) p).le
  linarith only [s]

private theorem sums (j : Perturbed J) (g : Geometry w) (φ : Node → ℝ) :
    lowerSum φ edges ≤ action (flux J w U) φ edges ∧
    action (revFlux J w V) φ edges ≤ upperSum φ edges := by
  have step (l : List (Bond Node)) (h : ∀ k ∈ l, k ∈ edges) :
      lowerSum φ l ≤ action (flux J w U) φ l ∧
      action (revFlux J w V) φ l ≤ upperSum φ l := by
    induction l with
    | nil => exact ⟨le_rfl,le_rfl⟩
    | cons k l ih =>
      have hk := h k (List.mem_cons_self ..)
      obtain ⟨_,o,p,_⟩ := nominal k hk
      obtain ⟨q,t⟩ := integrate k hk
      have m := product j g hk o
      have n := product j g hk p
      have z := ih (fun e e' => h e (List.mem_cons_of_mem _ e'))
      rw [lowerSum,upperSum,action,action,q,t]
      by_cases a : φ k.b < φ k.a
      · rw [if_pos a,if_pos a]
        have u := sub_nonpos.mpr a.le
        exact ⟨add_le_add (mul_le_mul_of_nonpos_right m.2 u) z.1,
          add_le_add (mul_le_mul_of_nonpos_right n.1 u) z.2⟩
      rw [if_neg a,if_neg a]
      have u := sub_nonneg.mpr (le_of_not_gt a)
      exact ⟨add_le_add (mul_le_mul_of_nonneg_right m.1 u) z.1,
        add_le_add (mul_le_mul_of_nonneg_right n.2 u) z.2⟩
  exact step edges (fun _ h => h)

theorem bounds (j : Perturbed J) (g : Geometry w) (s : Steady J w a b f r) :
    low ≤ f ∧ r ≤ high := by
  have ne : v0 ≠ v4 := by intro h;cases h
  obtain ⟨l,h,k,t⟩ := s.terminals
  have mono (e : Bond Node) (he : e∈edges) :
      Monotone (fun x => w e*J e.m x) :=
    fun _ _ o => mul_le_mul_of_nonneg_left ((j.strictJ e.m).monotone o) (g.pos he).le
  constructor
  · apply trial_lower (u:=a) (U:=U) (T:=flux J w U) ne l h _ s.forward
      (fun φ hc => (cuts φ hc).1.trans (sums j g φ).1)
    intro e he
    exact ⟨_,mono e he,by unfold flux;ring,by unfold flux;ring⟩
  apply trial_upper (u:=b) (U:=V) (T:=revFlux J w V) ne k t _ s.reverse
    (fun φ hc => (sums j g φ).2.trans (cuts φ hc).2)
  intro e he
  exact ⟨_,mono e he,by unfold revFlux;ring,by unfold revFlux;ring⟩

/-- The same perturbed material laws are used for the bridge and for
both comparison classes. The competing geometry can be arbitrary. -/
theorem robust (j : Perturbed J) (g : Geometry w) (s : Steady J w a b f r)
    (hr : 0 < r) :
    404/99 < (41559:ℝ)/10000 ∧ 41559/10000 < worst ∧ worst ≤ ratio f r ∧
    (∀ F Q, SP J 0 21 21 0 F Q → 0 < F → 0 < Q → ratio F Q ≤ 404/99) ∧
    (∀ (Z : Type) (lo hi : Z) (u v : Z → ℝ) (es : List (Bond Z)) (F Q : ℝ),
      Device J 21 lo hi u v es F Q → 0 < F → 0 < Q →
      (∃ m, ∀ e ∈ es, e.m ≠ m) → ratio F Q ≤ 404/99) := by
  obtain ⟨hl,hh,e,p,q⟩ := arithmetic
  obtain ⟨l,u⟩ := bounds j g s
  have t : worst ≤ f/r := by
    rw [← e]
    rw [div_le_div_iff₀ hh hr]
    exact mul_le_mul l u hr.le (hl.le.trans l)
  have v : r < f := by
    have b := (lt_div_iff₀ hr).mp (q.trans_le t)
    linarith only [b,hr]
  refine ⟨p,q,?_,fun _ _ => j.sp,fun _ _ _ _ _ _ _ _ => j.pairs⟩
  rwa [ratio,max_eq_left v.le,min_eq_right v.le]

end
end Diode.Smooth

