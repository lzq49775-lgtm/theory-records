import Network
import Barrier
import Mathlib.Tactic.Positivity

/-!
A three-material separation at every contrast h^3 > 1.
Temperatures are scaled by 4 h^2 to avoid divisions, so the three band
widths are proportional to h^2, 1, h. No conductivity parameter or edge
multiplier is allowed to change between the two experiments.
-/

namespace Diode.Family
noncomputable section
open Material

def a (h : ℝ) := 4*h^4
def d (h : ℝ) := a h + 4*h^2
def L (h : ℝ) := d h + 4*h^3
def cut (h : ℝ) := a h + 4*h^3
def K (h : ℝ) := law (a h) (d h) (h^3-1)

private theorem pos_shift {h : ℝ} (hh : 1 < h) : ∃ z : ℝ, 0 < z ∧ h = 1+z :=
  ⟨h-1, sub_pos.mpr hh, by ring⟩

variable {h : ℝ}

private theorem ord (hh : 1 < h) :
    0 < a h ∧ a h < d h ∧ d h < cut h ∧ cut h < L h ∧ 0 < h^3-1 := by
  obtain ⟨z,hz,rfl⟩ := pos_shift hh
  unfold L cut d a
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    try apply sub_pos.mp
  all_goals ring_nf; positivity

theorem family_match (hh : 1 < h) :
    Match (a h) (d h) (h^3-1) (L h) h (a h) (cut h) := by
  obtain ⟨ha,had,hds,hsl,hq⟩ := ord hh
  have hs := had.trans hds
  have hl := hs.trans hsl
  refine ⟨ha.le, le_rfl, had.le, hds.le, hsl.le, hq.le, by linarith, ?_, ?_, ?_⟩
  all_goals
    simp only [height, ramp, hp_low (le_refl (a h)), hp_low hs.le,
      hp_low (le_refl (cut h)), hp_high hsl.le, hp_high hs.le, hp_high hl.le]
    simp only [L, cut, d, a]
    ring

theorem sp_max (hh : 1 < h) {f r : ℝ} (net : SP (K h) 0 (L h) (L h) 0 f r) :
    f ≤ h * r :=
  (family_match hh).bound net

private theorem hhpos (hh : 1 < h) : 0 < h := lt_trans zero_lt_one hh

theorem sp_exact (hh : 1 < h) :
    ∃ f r, SP (K h) 0 (L h) (L h) 0 f r ∧ 0 < r ∧ f = h * r := by
  have hpos := hhpos hh
  obtain ⟨ha,had,hds,hsl,_⟩ := ord hh
  refine ⟨4*h^5*(h+1), 4*h^4*(h+1), ?_, by positivity, by ring⟩
  apply SP.series (t := a h) (z := d h)
  · convert SP.link (K := K h) A (h*(h+1)) (by positivity) 0 (a h) (L h) (d h)
      using 1 <;> simp only [K, law, L, d, a] <;> ring
  · convert SP.link (K := K h) C 1 zero_lt_one (a h) (L h) (d h) 0 using 1 <;>
      simp only [K, law, hp_low ha.le, hp_high had.le, hp_low (le_refl (a h)),
        hp_high (had.trans (hds.trans hsl)).le] <;> simp only [L, d, a] <;> ring

inductive Node where
  | cold | p | m | j | hot
open Node

def xp (h : ℝ) := 2*h^2*(h^2+1)
def yp (h : ℝ) := d h + 4*h*(h-1)
def xm (h : ℝ) := a h + 2*(h-1)^2
def xj (h : ℝ) := L h - h*(h+1)^2

def u (h : ℝ) : Node → ℝ
  | cold => 0
  | p => xp h
  | m => xm h
  | j => xj h
  | hot => L h

def v (h : ℝ) : Node → ℝ
  | cold => L h
  | p => yp h
  | m => d h
  | j => a h
  | hot => 0

/-- Reverse currents in the shortcut, cross-link, and direct second arm. -/
def rj (h : ℝ) := 4*(h^2+1)^2
def rb (h : ℝ) := 2*h^2*(h-1)*(h^2+h+1)
def rm (h : ℝ) := 2*h*(2*h^3+2*h^2+3*h+1)
def fj (h : ℝ) := (h+1)^2*(h^2+1)^2
def fb (h : ℝ) := (h-1)*(h^2+1)*(h^2+h+1)
def fm (h : ℝ) := h*(h^2+1)*(2*h^3+2*h^2+3*h+1)

def bonds (h : ℝ) : List (Bond Node) :=
  [⟨cold,p,A,fj h+fb h,rj h+rb h⟩,
   ⟨cold,m,B,fm h,rm h⟩,
   ⟨p,m,C,fb h,rb h⟩,
   ⟨p,j,A,fj h,rj h⟩,
   ⟨j,hot,C,fj h,rj h⟩,
   ⟨m,hot,C,fb h+fm h,rb h+rm h⟩]

def F (h : ℝ) := h*(h+1)*(h^2+1)*(3*h^2+2*h+3)
def Q (h : ℝ) := 2*(h^2+1)*(h^3+4*h^2+h+2)

private theorem node_order (hh : 1 < h) :
    0 < xp h ∧ xp h < a h ∧ a h < xm h ∧ xm h < d h ∧
    a h < xj h ∧ xj h < L h ∧ d h < yp h ∧ yp h < L h := by
  obtain ⟨z,hz,rfl⟩ := pos_shift hh
  unfold xp xm xj yp L d a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply sub_pos.mp; ring_nf; positivity

set_option maxHeartbeats 3500000 in
private theorem physical (hh : 1 < h) : ∀ e ∈ bonds h, Bond.valid (K h) (u h) (v h) e := by
  obtain ⟨ha,had,hds,hsl,hq⟩ := ord hh
  obtain ⟨hp,hpa,ham,hmd,haj,hjl,hdp,hpl⟩ := node_order hh
  have hdl := hds.trans hsl
  have h₁ : 0 < fj h := by unfold fj; have := hhpos hh; positivity
  have h₂ : 0 < fb h := by unfold fb; have := sub_pos.mpr hh; positivity
  have h₃ : 0 < fm h := by unfold fm; have := hhpos hh; positivity
  intro e he
  simp only [bonds, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Bond.of_cross
  all_goals first
    | exact h₁
    | exact h₂
    | exact h₃
    | exact add_pos h₁ h₂
    | exact add_pos h₂ h₃
    | apply law_strict had.le hq.le; simp only [u]; linarith
    | skip
  all_goals
    simp only [K, law, u, v, ramp, hp_low ha.le, hp_low (ha.trans had).le,
      hp_low hpa.le, hp_low (le_refl (a h)), hp_high had.le, hp_low (le_refl (d h)),
      hp_high hdl.le, hp_high (had.trans hdl).le, hp_high ham.le, hp_low hmd.le,
      hp_high haj.le, hp_high hdp.le, hp_high (had.trans hdp).le]
    simp only [xp,xm,xj,yp,L,d,a,rj,rb,rm,fj,fb,fm]
    ring

set_option maxHeartbeats 1500000 in
theorem bridge (hh : 1 < h) :
    Device (K h) (L h) cold hot (u h) (v h) (bonds h) (F h) (Q h) := by
  constructor
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨ha,had,hds,hsl,_⟩ := ord hh
    obtain ⟨hp,hpa,ham,hmd,haj,hjl,hdp,hpl⟩ := node_order hh
    intro z
    cases z <;> simp only [u, v] <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · exact physical hh
  · intro φ; simp only [bonds, action, F, fj, fb, fm]; ring
  · intro φ; simp only [bonds, action, Q, rj, rb, rm]; ring

theorem gap (h : ℝ) : F h - h * Q h = h*(h-1)^3*(h^2+1) := by
  unfold F Q
  ring

theorem separation (hh : 1 < h) :
    Device (K h) (L h) cold hot (u h) (v h) (bonds h) (F h) (Q h) ∧
    0 < Q h ∧ h < F h / Q h ∧
    ¬ SP (K h) 0 (L h) (L h) 0 (F h) (Q h) := by
  have hpos := hhpos hh
  have hr : 0 < Q h := by unfold Q; positivity
  have hf : h * Q h < F h := by
    apply sub_pos.mp
    rw [gap]
    have := sub_pos.mpr hh
    positivity
  exact ⟨bridge hh, hr, (lt_div_iff₀ hr).mpr hf, fun sp => (not_le.mpr hf) (sp_max hh sp)⟩

end
end Diode.Family

