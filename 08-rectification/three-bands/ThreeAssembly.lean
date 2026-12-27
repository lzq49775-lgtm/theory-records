import ThreeTree
import ThreeSP

/-! Joining the two trees and their common middle rod. -/
namespace Diode.Three
noncomputable section
open Filter Topology Material Bands

variable {t z a F R : ℝ}

def mainFlow (a R : ℝ) := (1-2*a)*(R+a)
def forward (a F R : ℝ) := 2*(1-F)+mainFlow a R
def reverse (a R : ℝ) := 2*(1-R)+(R+a)

private theorem join_eq (a U k : ℝ) (φ : Test) :
    out a O 1 U φ + term O (M a) (k-U) φ +
      (-(out a O 1 U (φ ∘ mirror) + term O (M a) (k-U) (φ ∘ mirror))) +
      term (M a) (mirror (M a)) k φ =
      term O H (2*(1-U)+k) φ := by
  have e : mirror O = H := by norm_num [mirror,O,H]
  have h : mirror H = O := by norm_num [mirror,O,H]
  simp only [out,term,Function.comp_apply,e,h]
  ring

theorem assemble (ha : 0 < a) (ha' : a < 1/4) (hR : 0 ≤ R)
    (h : Carry t z (out a O 1 F) (out a O 1 R))
    (e : Port t z O (M a) (mainFlow a R-F) a) :
    Port t z O H (forward a F R) (reverse a R) := by
  have e' : Port t z O (M a) (mainFlow a R-F) (R+a-R) := by
    rw [add_sub_cancel_left]; exact e
  have w := h.plus e'
  exact ((w.plus w.reflect).plus (trunk t z ha ha' (add_pos_of_nonneg_of_pos hR ha))).change
    (join_eq a F (mainFlow a R)) (join_eq a R (R+a))

private theorem sizes (ha : 0 < a) (ha' : a < 1/10) (hf : 0 ≤ F) (hr : R ≤ 1)
    (h : F+(1-R) < a) :
    a ≤ mainFlow a R-F ∧ 3-4*a < forward a F R ∧ forward a F R < 3 ∧
    1 < reverse a R ∧ reverse a R < 1+2*a := by
  have p : 0 < 1-2*a := by linarith
  have u := mul_lt_mul_of_pos_left (by linarith : 1 < R+a) p
  have v := mul_le_mul_of_nonneg_left (add_le_add_left hr a) p.le
  unfold forward reverse mainFlow
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith [sq_nonneg a]
  exact ⟨by linarith,by linarith⟩

theorem near_three (ha : 0 < a) (ha' : a < 1/10) :
    ∃ (z : ℝ) (hz : 0 < z) (S f r : ℝ),
      let d := table (show 1 < 1+a by linarith) hz
      d.Optimal S ∧ 1 ≤ S ∧ S ≤ 1+a ∧ d.Network f r ∧
      3-4*a < f ∧ f < 3 ∧ 1 < r ∧ r < 1+2*a ∧
      3-16*a < ratio f r / S ∧ ratio f r / S < 3 := by
  have ht : 1 < 1+a := by linarith
  have ha₀ : a < 1/4 := by linarith
  obtain ⟨F,R,hF,_,hR,k,e,w⟩ := separate ht ha ha₀
  obtain ⟨hi,fl,fu,rl,ru⟩ := sizes ha ha' hF k e
  obtain ⟨z,hz,p,q⟩ := (eventual_pos.and (w.and (inject ht ha ha₀ ha hi))).exists
  let f := forward a F R
  let r := reverse a R
  have hr : 0 < r := zero_lt_one.trans rl
  have ord : r < f := by dsimp [r,f];linarith only [ru,fl,ha']
  obtain ⟨S,s,hS,b⟩ := optimal_between ht hz
  have ok := (assemble ha ha₀ hR p q).network ht hz (hr.trans ord) hr
  refine ⟨z,hz,S,f,r,s,hS,b,ok,fl,fu,rl,ru,?_⟩
  rw [ratio,max_eq_left ord.le,min_eq_right ord.le]
  constructor
  · rw [lt_div_iff₀ s.1,lt_div_iff₀ hr]
    have pos : 0 < 3-16*a := by linarith
    have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pos.le) hr.le
    have u := mul_le_mul_of_nonneg_left ru.le (mul_pos pos (by linarith : 0 < 1+a)).le
    have step : (3-16*a)*(1+a)*(1+2*a) ≤ 3-4*a := by
      linarith only [ha,sq_nonneg a,pow_pos ha 3]
    exact (l.trans (u.trans step)).trans_lt fl
  · rw [div_lt_iff₀ s.1,div_lt_iff₀ hr]
    have g : 1 ≤ S*r := one_le_mul_of_one_le_of_one_le hS rl.le
    dsimp only [f]
    linarith only [fu,g]

theorem witness (ε : ℝ) (he : 0 < ε) :
    ∃ (d : Table Material) (S f r : ℝ), d.N = 3 ∧ (∀ i, d.T i = i) ∧
      d.Optimal S ∧ 1 ≤ S ∧ S < 1+ε ∧ d.Network f r ∧
      3-ε < ratio f r / S ∧ ratio f r / S < 3 := by
  let a := min (ε/32) (1/20)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have h₁ : a ≤ ε/32 := min_le_left _ _
  have h₂ : a ≤ 1/20 := min_le_right _ _
  obtain ⟨z,hz,S,f,r,s,b,c,w,_,_,_,_,l,u⟩ := near_three ha (by linarith)
  exact ⟨table (show 1 < 1+a by linarith) hz,S,f,r,rfl,fun _ => rfl,
    s,b,by linarith,w,lt_trans (by linarith : 3-ε < 3-16*a) l,u⟩

end
end Diode.Three
