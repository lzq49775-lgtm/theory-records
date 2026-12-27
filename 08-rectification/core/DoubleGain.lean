import Symmetry

/-! A second six-bond construction. Set h = t², t ≥ 2.
The performance ratio of this explicit bridge relative to the exact
series-parallel optimum is strictly between 2 - 3/t and 2. -/

namespace Diode.DoubleGain
noncomputable section
open Material
open Family (a d L K Node)
open Family.Node

def P (t : ℝ) := a (t^2) - 4*t^7
def Y (t : ℝ) := d (t^2) + 4*t^4
def X (t : ℝ) := a (t^2) + 2*t^4
def J (t : ℝ) := L (t^2) - 4*t^4*(t^3+t^2+1)/(2*t^2+1)

def u (t : ℝ) : Node → ℝ
  | cold => 0
  | p => P t
  | m => X t
  | j => J t
  | hot => L (t^2)

def v (t : ℝ) : Node → ℝ
  | cold => L (t^2)
  | p => Y t
  | m => d (t^2)
  | j => a (t^2)
  | hot => 0

def I (t : ℝ) := 2*t^6-t^4-t^3-2*t-2
def S (t : ℝ) := t^4+t^2+1
def Z (t : ℝ) := 2*t^7-t^3-2*t^2-2

def rj (t : ℝ) := (2*t^2+1) * I t
def rb (t : ℝ) := 2*t^5 * S t
def rm (t : ℝ) := 2 * Z t
def fj (t : ℝ) := t^2*(t^3+t^2+1)*I t
def fb (t : ℝ) := t^2*(t^3+2)*S t
def fm (t : ℝ) := t^2*(t^2+2)*Z t

def bonds (t : ℝ) : List (Bond Node) :=
  [⟨cold,p,A,fj t+fb t,rj t+rb t⟩, ⟨cold,m,B,fm t,rm t⟩,
   ⟨p,m,C,fb t,rb t⟩, ⟨p,j,A,fj t,rj t⟩, ⟨j,hot,C,fj t,rj t⟩,
   ⟨m,hot,C,fb t+fm t,rb t+rm t⟩]

def F (t : ℝ) := fj t + fb t + fm t
def Q (t : ℝ) := rj t + rb t + rm t

variable {t : ℝ}

private theorem shift (ht : 2 ≤ t) : ∃ e : ℝ, 0 ≤ e ∧ t = 2+e :=
  ⟨t-2,by linarith,by ring⟩

private theorem positive (ht : 2 ≤ t) :
    1 < t^2 ∧ 0 < I t ∧ 0 < S t ∧ 0 < Z t := by
  obtain ⟨e,he,rfl⟩ := shift ht
  unfold I S Z
  refine ⟨sub_pos.mp ?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

private theorem order (ht : 2 ≤ t) :
    0 < P t ∧ P t < a (t^2) ∧ a (t^2) < X t ∧ X t < d (t^2) ∧
    d (t^2) < Y t ∧ Y t < L (t^2) ∧ a (t^2) < J t ∧ J t < L (t^2) := by
  have hJ : a (t^2) < J t := by
    unfold J
    rw [lt_sub_comm,div_lt_iff₀ (by positivity : (0:ℝ) < 2*t^2+1)]
    obtain ⟨e,he,rfl⟩ := shift ht
    unfold L d a
    apply sub_pos.mp
    ring_nf
    positivity
  have gJ : J t < L (t^2) := by
    have pos : 0 < t := by linarith
    unfold J
    exact sub_lt_self _ (by positivity)
  refine ⟨?_,?_,?_,?_,?_,?_,hJ,gJ⟩
  all_goals
    obtain ⟨e,he,rfl⟩ := shift ht
    simp only [P,Y,X,L,d,a]
    apply sub_pos.mp
    ring_nf
    positivity

set_option maxHeartbeats 5000000 in
private theorem physical (ht : 2 ≤ t) :
    ∀ b ∈ bonds t, Bond.valid (K (t^2)) (u t) (v t) b := by
  obtain ⟨h₀,hI,hS,hZ⟩ := positive ht
  obtain ⟨hp,hpa,hax,hxd,hdy,hyl,haj,hjl⟩ := order ht
  have had := hax.trans hxd
  have hdL := hdy.trans hyl
  have ha := hp.trans hpa
  have hq := (Family.family_match h₀).hq
  have hpos : 0 < t := by linarith only [ht]
  have h₁ : 0 < fj t := by unfold fj;positivity
  have h₂ : 0 < fb t := by unfold fb;positivity
  have h₃ : 0 < fm t := by unfold fm;positivity
  intro e he
  simp only [bonds,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Bond.of_cross
  all_goals first
    | exact h₁
    | exact h₂
    | exact h₃
    | exact add_pos h₁ h₂
    | exact add_pos h₂ h₃
    | apply law_strict had.le hq; simp only [u]; linarith
    | skip
  all_goals
    simp only [K,law,u,v,ramp,hp_low ha.le,hp_low (ha.trans had).le,
      hp_low hpa.le,hp_low (le_refl (a (t^2))),hp_high had.le,hp_low (le_refl (d (t^2))),
      hp_high hdL.le,hp_high (had.trans hdL).le,hp_high hax.le,hp_low hxd.le,
      hp_high haj.le,hp_high (had.trans hdy).le,hp_high hdy.le]
    simp only [P,X,Y,J,L,d,a,fj,fb,fm,rj,rb,rm,I,S,Z]
    first | ring1 | (field_simp;ring)

theorem bridge (ht : 2 ≤ t) :
    Device (K (t^2)) (L (t^2)) cold hot (u t) (v t) (bonds t) (F t) (Q t) := by
  constructor
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨hp,hpa,hax,hxd,hdy,hyl,haj,hjl⟩ := order ht
    intro b
    cases b <;> simp only [u,v] <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · exact physical ht
  · intro φ; simp only [bonds,action,F];ring
  · intro φ; simp only [bonds,action,Q];ring

set_option maxHeartbeats 2000000 in
private theorem sizes (ht : 2 ≤ t) :
    0 < Q t ∧ t^2*Q t < F t ∧ (2*t^2-3*t)*Q t < F t ∧ F t < (2*t^2)*Q t := by
  obtain ⟨e,he,rfl⟩ := shift ht
  simp only [F,Q,fj,fb,fm,rj,rb,rm,I,S,Z]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩
  all_goals ring_nf; positivity

theorem factor_two (ht : 2 ≤ t) :
    Achievable (K (t^2)) (L (t^2)) (F t/Q t) ∧ t^2 < F t/Q t ∧
    2*t^2-3*t < F t/Q t ∧ F t/Q t < 2*t^2 := by
  obtain ⟨hr,hf,hg,hu⟩ := sizes ht
  have h := (positive ht).1
  have he : Q t < F t := by linarith only [hf,mul_lt_mul_of_pos_right h hr]
  refine ⟨?_,(lt_div_iff₀ hr).mpr hf,(lt_div_iff₀ hr).mpr hg,(div_lt_iff₀ hr).mpr hu⟩
  simpa only [ratio,max_eq_left he.le,min_eq_right he.le] using
    (bridge ht).realize (hr.trans he) hr

theorem relative (ht : 2 ≤ t) :
    2 - 3/t < (F t/Q t)/t^2 ∧ (F t/Q t)/t^2 < 2 := by
  have hp : 0 < t := by linarith
  have h := (factor_two ht).2.2
  rw [lt_div_iff₀ (by positivity : 0 < t^2),div_lt_iff₀ (by positivity : 0 < t^2)]
  have e : (2-3/t)*t^2 = 2*t^2-3*t := by field_simp;ring
  rw [e]
  exact h

theorem arbitrarily_close {ε : ℝ} (he : 0 < ε) (ht : 2 ≤ t) (big : 3/ε < t) :
    2 - ε < (F t/Q t)/t^2 ∧ (F t/Q t)/t^2 < 2 := by
  have hpos : 0 < t := by linarith
  have sm : 3/t < ε := (div_lt_iff₀ hpos).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ he).mp big)
  exact ⟨(sub_lt_sub_left sm 2).trans (relative ht).1,(relative ht).2⟩

end
end Diode.DoubleGain

