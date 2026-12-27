import Swing.Bounded.Objective

/-! The optimal design is regular. Complementarity at each endpoint
determines how much of the available linear trend the worst pair uses. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {d M L j : ℝ} {z : Point}

theorem first_test (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (hu : z.1 < 1) :
    fg n d M j z ≤ 0 := by
  apply side_limit (u:=1) (v:=0) (continuous_fg hn d M j).continuousAt (sub_pos.mpr hu)
  intro t ht
  let y := (z.1+1*t,z.2+0*t)
  have hy : regular y := by
    unfold regular triangle y
    simp only [mem_setOf_eq]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      linarith only [ht.1,ht.2,hz.1.1,hz.1.2.1,hu]
  have h := direction hn ho hz hj hp hy
  have h1 : first n d M j y ≤ 0 := by
    apply le_of_mul_le_mul_right _ ht.1
    rw [show y.1-z.1=t by unfold y; dsimp; ring,
      show y.2-z.2=0 by unfold y; dsimp; ring,mul_zero,sub_zero] at h
    simpa only [zero_mul] using h
  rw [← first_eq hn hy]
  exact mul_nonpos_of_nonpos_of_nonneg h1 (zero_pos hn hy).le

theorem last_test (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (hu : -1 < z.2) :
    lg n M j z ≤ 0 := by
  apply side_limit (u:=0) (v:=-1) (continuous_lg hn M j).continuousAt (sub_pos.mpr hu)
  intro t ht
  let y := (z.1+0*t,z.2+(-1)*t)
  have hy : regular y := by
    unfold regular triangle y
    simp only [mem_setOf_eq]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      linarith only [ht.1,ht.2,hz.1.2.1,hz.1.2.2,hu]
  have h := direction hn ho hz hj hp hy
  have h1 : last n M j y ≤ 0 := by
    apply le_of_mul_le_mul_right _ ht.1
    rw [show y.1-z.1=0 by unfold y; dsimp; ring,
      show y.2-z.2= -t by unfold y; dsimp; ring] at h
    linarith only [h]
  rw [← last_eq hn ho hy]
  exact mul_nonpos_of_nonpos_of_nonneg h1 (bottom hn ho hy).le

theorem interior (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) : regular z := by
  refine ⟨hz.1,?_,?_⟩
  · apply lt_of_le_of_ne (hz.1.1.trans hz.1.2.1)
    intro he
    have h := first_test hn ho hz hj hp (by linarith only [he])
    rw [fg,merge_zero hn he.symm,mul_zero,add_zero] at h
    exact (not_le.mpr (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hp) (top hn z))) h
  · apply lt_of_le_of_ne (hz.1.2.1.trans hz.1.2.2)
    intro he
    have h := last_test hn ho hz hj hp (by linarith only [he])
    rw [lg,merge_last hn he,mul_zero,sub_zero] at h
    exact (not_le.mpr (mul_pos hp (top hn z))) h

theorem derivative (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j)
    (u v : ℝ) {q : ℝ} (hq : 0 < q)
    (hy : ∀ t ∈ Ioo 0 q, regular (z.1+u*t,z.2+v*t)) :
    first n d M j z*u - last n M j z*v ≤ 0 := by
  have h := interior hn ho hz hj hp
  have hc : ContinuousAt (fun y => first n d M j y*u-last n M j y*v) z :=
    ((continuous_first hn h d M j).mul continuousAt_const).sub
      ((continuous_last hn ho h M j).mul continuousAt_const)
  apply side_limit (u:=u) (v:=v) hc hq
  intro t ht
  have hd := direction hn ho hz hj hp (hy t ht)
  apply le_of_mul_le_mul_right _ ht.1
  dsimp only at hd ⊢
  linarith only [hd]

structure Conditions (n : ℕ) (d M j : ℝ) (z : Point) (m : ℝ) : Prop where
  reg : regular z
  lo : 0 ≤ m
  hi : m ≤ M
  slack : (M-m)*(z.1-z.2) = 0
  f : 0 ≤ first n d m j z
  g : 0 ≤ last n m j z
  tightF : first n d m j z * (1-z.1) = 0
  tightG : last n m j z * (1+z.2) = 0

theorem ordered (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (hM : 0 ≤ M) (hlt : z.2 < z.1) :
    Conditions n d M j z M := by
  have hr := interior hn ho hz hj hp
  have h1 : 0 ≤ first n d M j z := by
    have h := derivative hn ho hz hj hp (-1) 0 (sub_pos.mpr hlt) (by
      intro t ht
      refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp <;>
        linarith only [ht.1,ht.2,hz.1.1,hz.1.2.2,hlt])
    linarith only [h]
  have h2 : 0 ≤ last n M j z := by
    have h := derivative hn ho hz hj hp 0 1 (sub_pos.mpr hlt) (by
      intro t ht
      refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp <;>
        linarith only [ht.1,ht.2,hz.1.1,hz.1.2.2,hlt])
    linarith only [h]
  refine ⟨hr,hM,le_rfl,by ring,h1,h2,?_,?_⟩
  · rcases hz.1.2.2.eq_or_lt with he|he
    · rw [he,sub_self,mul_zero]
    have h := first_test hn ho hz hj hp he
    rw [← first_eq hn hr] at h
    have ha := nonpos_of_mul_nonpos_left h (zero_pos hn hr)
    rw [ha.antisymm h1,zero_mul]
  · rcases hz.1.1.eq_or_lt with he|he
    · rw [← he,add_neg_cancel,mul_zero]
    have h := last_test hn ho hz hj hp he
    rw [← last_eq hn ho hr] at h
    have ha := nonpos_of_mul_nonpos_left h (bottom hn ho hr)
    rw [ha.antisymm h2,zero_mul]

theorem equal (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (he : z.2 = z.1) :
    Conditions n d M j z (-j*mult n z n) := by
  have hr := interior hn ho hz hj hp
  have h1 := derivative hn ho hz hj hp 1 1 (sub_pos.mpr hr.2.2) (by
    intro t ht
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp <;>
      linarith only [ht.1,ht.2,he,hr.2.1,hr.2.2])
  have h2 := derivative hn ho hz hj hp (-1) (-1) (sub_pos.mpr hr.2.1) (by
    intro t ht
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> dsimp <;>
      linarith only [ht.1,ht.2,he,hr.2.1,hr.2.2])
  have h3 := last_test hn ho hz hj hp (by linarith only [hr.2.1,he])
  rw [← last_eq hn ho hr] at h3
  have h4 := nonpos_of_mul_nonpos_left h3 (bottom hn ho hr)
  have hf : first n d (-j*mult n z n) j z = 0 := by
    unfold first last at *
    linarith only [h1,h2]
  have hg : last n (-j*mult n z n) j z = 0 := sub_self _
  refine ⟨hr,(mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (mult_neg hn ho hr)).le,
    sub_nonpos.mp h4,by rw [he,sub_self,mul_zero],hf.ge,hg.ge,?_,?_⟩
  · rw [hf,zero_mul]
  · rw [hg,zero_mul]

theorem conditions (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (hM : 0 ≤ M) :
    ∃ m, Conditions n d M j z m := by
  rcases hz.1.2.1.eq_or_lt with h|h
  · exact ⟨_,equal hn ho hz hj hp h⟩
  · exact ⟨_,ordered hn ho hz hj hp hM h⟩

end PulseThermal.Swing.Cycle.Bounded
