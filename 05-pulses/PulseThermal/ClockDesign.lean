import PulseThermal.ClockResult

/-! All minimax sampling pairs on the clock. At each transition there
are exactly two optimal designs. At all other budgets there is one. -/

noncomputable section
open Set
namespace PulseThermal.Clock

def selection (a b c e : ℝ) (i j : ℕ) : Prop :=
  (i=11 ∧ j=12 ∧ e ≤ a) ∨ (i=10 ∧ j=14 ∧ a ≤ e ∧ e ≤ b) ∨
  (i=9 ∧ j=17 ∧ b ≤ e ∧ e ≤ c) ∨ (i=8 ∧ j=20 ∧ c ≤ e)

variable {e z a b c : ℝ}

theorem Flips.order {f g : ℝ → ℝ} (h : Flips f g z) (he : e ∈ Icc (0:ℝ) 0.01) :
    (f e ≤ g e ↔ e ≤ z) ∧ (g e ≤ f e ↔ z ≤ e) := by
  rcases lt_trichotomy e z with hlt|heq|hgt
  · have hi := (h.2 e he).1 hlt
    exact ⟨iff_of_true hi.le hlt.le,iff_of_false (not_le.mpr hi) (not_le.mpr hlt)⟩
  · subst e
    exact ⟨iff_of_true h.1.le le_rfl,iff_of_true h.1.ge le_rfl⟩
  have hi := (h.2 e he).2 hgt
  exact ⟨iff_of_false (not_le.mpr hi) (not_le.mpr hgt),iff_of_true hi.le hgt.le⟩

theorem regimes (hab : a < b) (hbc : b < c)
    (ha : Flips (risk 11 12) (risk 10 14) a)
    (hb : Flips (risk 10 14) (risk 9 17) b)
    (hc : Flips (risk 9 17) (risk 8 20) c)
    (he : e ∈ Icc (0:ℝ) 0.01) :
    (risk 11 12 e = best e ↔ e ≤ a) ∧
    (risk 10 14 e = best e ↔ a ≤ e ∧ e ≤ b) ∧
    (risk 9 17 e = best e ↔ b ≤ e ∧ e ≤ c) ∧
    (risk 8 20 e = best e ↔ c ≤ e) := by
  obtain ⟨l1,r1⟩ := ha.order he
  obtain ⟨l2,r2⟩ := hb.order he
  obtain ⟨l3,r3⟩ := hc.order he
  obtain ⟨h1,h2,h3,h4⟩ := minima e
  refine ⟨⟨fun h => l1.mp (h.trans_le h2),?_⟩,
    ⟨fun h => ⟨r1.mp (h.trans_le h1),l2.mp (h.trans_le h3)⟩,?_⟩,
    ⟨fun h => ⟨r2.mp (h.trans_le h2),l3.mp (h.trans_le h4)⟩,?_⟩,
    ⟨fun h => r3.mp (h.trans_le h3),?_⟩⟩
  · intro h
    have hx := l1.mpr h
    have hy := hx.trans (l2.mpr (h.trans hab.le))
    have hz := hy.trans (l3.mpr (h.trans (hab.trans hbc).le))
    exact le_antisymm (le_min le_rfl (le_min hx (le_min hy hz))) h1
  · rintro ⟨hl,hr⟩
    have hx := r1.mpr hl
    have hy := l2.mpr hr
    have hz := hy.trans (l3.mpr (hr.trans hbc.le))
    exact le_antisymm (le_min hx (le_min le_rfl (le_min hy hz))) h2
  · rintro ⟨hl,hr⟩
    have hy := r2.mpr hl
    have hx := hy.trans (r1.mpr (hab.le.trans hl))
    have hz := l3.mpr hr
    exact le_antisymm (le_min hx (le_min hy (le_min le_rfl hz))) h3
  · intro h
    have hz := r3.mpr h
    have hy := hz.trans (r2.mpr (hbc.le.trans h))
    have hx := hy.trans (r1.mpr ((hab.trans hbc).le.trans h))
    exact le_antisymm (le_min hx (le_min hy (le_min hz le_rfl))) h4

/-- The three switches are isolated without assuming piecewise linearity
of the exact risks. Every tick pair and budget in the domain is included. -/
theorem phase_diagram :
    ∃ a b c : ℝ, a ∈ Ioo (0.00007862740263129:ℝ) 0.000078627402643151 ∧
    b ∈ Ioo (0.000481736792144637:ℝ) 0.00048173679222001 ∧
    c ∈ Ioo (0.009083930355004631:ℝ) 0.009083930355189563 ∧
    ∀ e ∈ Icc (0:ℝ) 0.01, ∀ i j, grid i j →
      (risk i j e = best e ↔ selection a b c e i j) := by
  obtain ⟨a,ha,fa⟩ := switch1
  obtain ⟨b,hb,fb⟩ := switch2
  obtain ⟨c,hc,fc⟩ := switch3
  have hab : a < b := ha.2.trans ((by norm_num :
    (0.000078627402643151:ℝ) < 0.000481736792144637).trans hb.1)
  have hbc : b < c := hb.2.trans ((by norm_num :
    (0.00048173679222001:ℝ) < 0.009083930355004631).trans hc.1)
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro e he i j hg
  obtain ⟨g1,g2,g3,g4⟩ := regimes hab hbc fa fb fc he
  constructor
  · intro eq
    cases screened hg.1 hg.2.1 hg.2.2 with
    | firstPair => exact Or.inl ⟨rfl,rfl,g1.mp eq⟩
    | secondPair => exact Or.inr (Or.inl ⟨rfl,rfl,g2.mp eq⟩)
    | thirdPair => exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,g3.mp eq⟩))
    | fourthPair => exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,g4.mp eq⟩))
    | fast h k => exact ((exclude_fast he h k).ne' eq).elim
    | slow h k => exact ((exclude_slow he h k).ne' eq).elim
  · rintro (⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩)
    · exact g1.mpr h
    · exact g2.mpr h
    · exact g3.mpr h
    · exact g4.mpr h

end PulseThermal.Clock
