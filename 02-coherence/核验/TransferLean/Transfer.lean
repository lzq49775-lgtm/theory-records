import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Two adjacent regular-ring costs and a family of geometric costs on one set
of readings. The cycle index need not be finite for the transfer argument.
The value of G.cost on zero-area cycles is irrelevant. -/
noncomputable section
namespace RingTransfer

variable {ι : Type*}

structure Geometry (ι : Type*) where
  area : ι → ℝ
  eff : ι → ℝ
  cost : ι → ℝ → ℝ

structure Arm (ι : Type*) where
  threshold : ℝ
  F : ℝ → ℝ
  β : ℝ → ℝ
  H : ℝ → ℝ
  len : ℝ
  standard : ι → Prop

/-- The value inequality in (5) and its exact contact criterion. -/
structure Tangent (j : Arm ι) : Prop where
  beta_pos : ∀ t, j.threshold < t → 0 < j.β t
  H_pos : ∀ b, 0 < b → 0 < j.H b
  majorant : ∀ t, j.threshold < t → ∀ b, 0 < b → j.H b ≤ j.F t + b*t
  contact : ∀ t, j.threshold < t → ∀ b, 0 < b → (j.H b = j.F t + b*t ↔ b = j.β t)

/-- Geometric facts from §§3–4. Only weak ratio monotonicity is needed. -/
structure Comparison (G : Geometry ι) (j : Arm ι) : Prop where
  regular : ∀ c, 0 < G.area c → j.standard c → ∀ b, 0 < b → G.cost c b = j.H b
  short : ∀ c, 0 < G.area c → G.eff c < j.len →
    AntitoneOn (fun b => G.cost c b / j.H b) (Set.Ioi 0)
  long : ∀ c, 0 < G.area c → j.len < G.eff c →
    MonotoneOn (fun b => G.cost c b / j.H b) (Set.Ioi 0)

def Bad (G : Geometry ι) (j : Arm ι) (b : ℝ) (c : ι) : Prop :=
  0 < G.area c ∧ ¬j.standard c ∧ G.cost c b ≤ j.H b

def Excludes (G : Geometry ι) (j l : Arm ι) (x : ℝ) : Prop :=
  ∀ c d, Bad G j (j.β x) c → Bad G l (l.β x) d → False

/-- A single positive slope works for all cycles. Equality forces the
specified standard geometry. This predicate contains no actual edge biases. -/
def Supports (G : Geometry ι) (j : Arm ι) (t b : ℝ) : Prop :=
  0 < b ∧ ∀ c, 0 < G.area c →
    j.F t + b*t ≤ G.cost c b ∧ (j.F t + b*t = G.cost c b → j.standard c)

variable {G : Geometry ι} {j l : Arm ι} {t x b : ℝ}

theorem Tangent.touch (T : Tangent j) (ht : j.threshold < t) :
    j.H (j.β t) = j.F t + j.β t*t :=
  (T.contact t ht _ (T.beta_pos t ht)).2 rfl

/-- The two supporting inequalities already imply the needed slope order. -/
theorem Tangent.antitone (T : Tangent j) : AntitoneOn j.β (Set.Ioi j.threshold) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with h | h
  · exact le_of_eq (congrArg j.β h.symm)
  have hu' := (T.touch hu).symm.trans_le (T.majorant v hv _ (T.beta_pos u hu))
  have hv' := (T.touch hv).symm.trans_le (T.majorant u hu _ (T.beta_pos v hv))
  by_contra! hβ
  linarith only [hu', hv', mul_pos (sub_pos.mpr hβ) (sub_pos.mpr h)]

theorem clean (K : Comparison G j) (hb : 0 < b) (h : ∀ c, ¬Bad G j b c)
    (c : ι) (ha : 0 < G.area c) :
    j.H b ≤ G.cost c b ∧ (j.H b = G.cost c b → j.standard c) := by
  by_cases hs : j.standard c
  · exact ⟨(K.regular c ha hs b hb).symm.le, fun _ => hs⟩
  have hlt : j.H b < G.cost c b := lt_of_not_ge (fun e => h c ⟨ha,hs,e⟩)
  exact ⟨hlt.le, fun e => (hlt.ne e).elim⟩

theorem direct (T : Tangent j) (K : Comparison G j)
    (ht : j.threshold < t) (h : ∀ c, ¬Bad G j (j.β t) c) :
    Supports G j t (j.β t) := by
  refine ⟨T.beta_pos t ht, fun c ha => ?_⟩
  rw [← T.touch ht]
  exact clean K (T.beta_pos t ht) h c ha

theorem at_crossing (T : Tangent j) (U : Tangent l)
    (K : Comparison G j) (L : Comparison G l)
    (hj : j.threshold < x) (hl : l.threshold < x) (h : Excludes G j l x) :
    Supports G j x (j.β x) ∨ Supports G l x (l.β x) := by
  by_cases H : ∃ c, Bad G j (j.β x) c
  · obtain ⟨c,hc⟩ := H
    exact Or.inr (direct U L hl (fun d => h c d hc))
  exact Or.inl (direct T K hj (not_exists.mp H))

/-- Propagate a candidate through any intermediate slope in the indicated
direction. Positivity is used only for the two reference denominators. -/
theorem move_candidate (T : Tangent j) (K : Comparison G j)
    {a : ℝ} {c : ι} (ha : 0 < a) (hb : 0 < b) (hc : Bad G j a c)
    (dir : (G.eff c < j.len ∧ a ≤ b) ∨ (j.len < G.eff c ∧ b ≤ a)) :
    Bad G j b c := by
  have hm : G.cost c b / j.H b ≤ G.cost c a / j.H a := by
    rcases dir with ⟨hs,hab⟩ | ⟨hs,hba⟩
    · exact K.short c hc.1 hs ha hb hab
    · exact K.long c hc.1 hs hb ha hba
  exact ⟨hc.1,hc.2.1,(div_le_one (T.H_pos b hb)).mp
    (hm.trans ((div_le_one (T.H_pos a ha)).mpr hc.2.2))⟩

/-- A comparison at the current point, proved without differentiating F. -/
theorem tilted_strict (T : Tangent j) (ht : j.threshold < t) (hx : j.threshold < x)
    (h : (b - j.β t)*(t-x) < 0) : j.F t + b*t < j.F x + b*x := by
  have h₀ := (T.touch ht).symm.trans_le (T.majorant x hx _ (T.beta_pos t ht))
  linarith only [h₀,h]

/-- Winner j at t, companion l at x. No evaluation of F_l at t is needed.
The two alternatives specify the order of x and t, the crossing slopes,
and the effective lengths of current candidates, as in §§4 and 7. -/
theorem away (T : Tangent j) (U : Tangent l) (K : Comparison G j) (L : Comparison G l)
    (ht : j.threshold < t) (hx : j.threshold < x) (hl : l.threshold < x)
    (hF : j.F x = l.F x) (h : Excludes G j l x)
    (side : (x < t ∧ l.β x < j.β x ∧ ∀ c, Bad G j (j.β t) c → G.eff c < j.len) ∨
            (t < x ∧ j.β x < l.β x ∧ ∀ c, Bad G j (j.β t) c → j.len < G.eff c)) :
    Supports G j t (j.β t) ∨
      (0 < l.β x ∧ ∀ c, 0 < G.area c → j.F t + l.β x*t < G.cost c (l.β x)) := by
  by_cases H : ∃ c, Bad G j (j.β t) c
  · obtain ⟨c,hc⟩ := H
    right
    have ha := T.beta_pos t ht
    have hb := U.beta_pos x hl
    have hc' : Bad G j (j.β x) c := by
      apply move_candidate T K ha (T.beta_pos x hx) hc
      rcases side with ⟨hs,_,hd⟩ | ⟨hs,_,hd⟩
      · exact Or.inl ⟨hd c hc,T.antitone hx ht hs.le⟩
      · exact Or.inr ⟨hd c hc,T.antitone ht hx hs.le⟩
    have other (d : ι) (hd : 0 < G.area d) : l.H (l.β x) ≤ G.cost d (l.β x) :=
      (clean L hb (fun d => h c d hc') d hd).1
    have impossible (hd : Bad G j (l.β x) c) (hne : l.β x ≠ j.β x) : False := by
      have hlt := lt_of_le_of_ne (T.majorant x hx _ hb)
        (fun e => hne ((T.contact x hx _ hb).mp e))
      rw [hF, ← U.touch hl] at hlt
      exact (not_le_of_gt hlt) ((other c hc.1).trans hd.2.2)
    have sign : (l.β x - j.β t)*(t-x) < 0 := by
      rcases side with ⟨hs,ho,hd⟩ | ⟨hs,ho,hd⟩
      · rcases lt_or_ge (l.β x) (j.β t) with hlt | hge
        · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hs)
        exact (impossible (move_candidate T K ha hb hc (.inl ⟨hd c hc,hge⟩)) ho.ne).elim
      · rcases lt_or_ge (j.β t) (l.β x) with hlt | hge
        · exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hs)
        exact (impossible (move_candidate T K ha hb hc (.inr ⟨hd c hc,hge⟩)) ho.ne').elim
    have hlt := tilted_strict T ht hx sign
    rw [hF, ← U.touch hl] at hlt
    exact ⟨hb,fun d hd => hlt.trans_le (other d hd)⟩
  exact Or.inl (direct T K ht (not_exists.mp H))

/-- Data for an interval in the reciprocal coordinate t = D/W.
j corresponds to k, l to k+1. The global comparison with other integers is
separate. The present theorem works with the indicated branch on each side. -/
structure Window (G : Geometry ι) (j l : Arm ι) (lo x hi : ℝ) : Prop where
  left_tangent : Tangent j
  right_tangent : Tangent l
  left_comparison : Comparison G j
  right_comparison : Comparison G l
  feasible_j : j.threshold < x
  feasible_l : l.threshold ≤ lo
  lower : lo < x
  upper : x < hi
  same : j.F x = l.F x
  slopes : l.β x < j.β x
  short : ∀ t, x < t → t < hi → ∀ c, Bad G j (j.β t) c → G.eff c < j.len
  long : ∀ t, lo < t → t < x → ∀ c, Bad G l (l.β t) c → l.len < G.eff c
  exclusion : Excludes G j l x

def Chosen (j l a : Arm ι) (x t : ℝ) : Prop :=
  (x ≤ t ∧ a = j) ∨ (t ≤ x ∧ a = l)

theorem of_strict (h : 0 < b ∧ ∀ c, 0 < G.area c → j.F t + b*t < G.cost c b) :
    Supports G j t b := by
  refine ⟨h.1,fun c hc => ⟨(h.2 c hc).le,fun e => ?_⟩⟩
  exact ((h.2 c hc).ne e).elim

theorem interval {lo hi : ℝ} (H : Window G j l lo x hi) :
    ∀ t ∈ Set.Ioo lo hi, ∃ a b, Chosen j l a x t ∧ Supports G a t b := by
  intro t ht
  have hl := H.feasible_l.trans_lt H.lower
  rcases lt_trichotomy x t with h | h | h
  · have r := away H.left_tangent H.right_tangent H.left_comparison H.right_comparison
      (H.feasible_j.trans h) H.feasible_j hl H.same H.exclusion
      (.inl ⟨h,H.slopes,H.short t h ht.2⟩)
    rcases r with r | r
    · exact ⟨j,_,.inl ⟨h.le,rfl⟩,r⟩
    · exact ⟨j,_,.inl ⟨h.le,rfl⟩,of_strict r⟩
  · subst t
    rcases at_crossing H.left_tangent H.right_tangent H.left_comparison H.right_comparison
        H.feasible_j hl H.exclusion with r | r
    · exact ⟨j,_,.inl ⟨le_rfl,rfl⟩,r⟩
    · exact ⟨l,_,.inr ⟨le_rfl,rfl⟩,r⟩
  · have r := away H.right_tangent H.left_tangent H.right_comparison H.left_comparison
      (H.feasible_l.trans_lt ht.1) hl H.feasible_j H.same.symm
      (fun c d hc hd => H.exclusion d c hd hc)
      (.inr ⟨h,H.slopes,H.long t ht.1 h⟩)
    rcases r with r | r
    · exact ⟨l,_,.inr ⟨h.le,rfl⟩,r⟩
    · exact ⟨l,_,.inr ⟨h.le,rfl⟩,of_strict r⟩

#print axioms Tangent.antitone
#print axioms at_crossing
#print axioms move_candidate
#print axioms tilted_strict
#print axioms away
#print axioms interval
end RingTransfer
