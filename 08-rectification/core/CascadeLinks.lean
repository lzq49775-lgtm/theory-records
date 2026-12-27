import CascadeMain

/-! The two shortcuts and the main links of the cascade. -/
namespace Diode.Cascade
noncomputable section
open Ports Material

variable {t l r : ℝ} {n i : ℕ}

set_option maxHeartbeats 1600000 in
theorem sides (ht : 16 ≤ t) (hi : i+1 < n) (h : slopes t l r) :
    Port (lib t n l r) (size t n) (O (size t n)) (M t (size t n) (cut t (i+1))) (push t) (draw t) ∧
    Port (lib t n l r) (size t n) (P t (size t n) (cut t (i+1))) (H (size t n)) (push t) (draw t) := by
  obtain ⟨ht₀,hw,hg,hg',ht'⟩ := positive ht
  obtain ⟨_,hd,_,_,_,_,eq⟩ := budgets ht
  obtain ⟨a⟩ := band ht hi hg l r
  obtain ⟨b⟩ := band ht hi hg' r l
  obtain ⟨a₁,a₂,a₃⟩ := a.large ht h
  obtain ⟨b₁,b₂,b₃⟩ := b.small ht h.flip
  have hk := strict ht h n
  have c := cut_nonneg t i
  have e := cut_succ t i
  have q := cut_succ t (i+1)
  have z := (cut_mono ht).monotone hi
  have g : 0 < cut t (i+1) := by linarith
  have u := (cut_mono ht) hi
  have o : Inside (size t n) (O (size t n)) := by
    simp only [Inside,O,size];exact ⟨le_rfl,by linarith,by linarith,le_rfl⟩
  have w : Inside (size t n) (W t (size t n) (cut t (i+1))) := by
    simp only [Inside,W,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have zz : Inside (size t n) (Z t (size t n) (cut t (i+1))) := by
    simp only [Inside,Z,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have j : Inside (size t n) (J t (cut t (i+1))) := by
    simp only [Inside,J,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have fin : Inside (size t n) (H (size t n)) := by
    simp only [Inside,H,size];exact ⟨by linarith,le_rfl,le_rfl,by linarith⟩
  have x := synth o w hk (by simp only [O,W];linarith only [g]) hd eq
    (by decide : B ≠ C) (by decide : A ≠ C) b₁ a₁
  have y := synth zz j hk (by simp only [Z,J,size];linarith only [u]) hd eq
    (by decide : A ≠ C) (by decide : B ≠ C) a₂ b₂
  have v := synth j fin hk g hd eq (by decide : B ≠ C) (by decide : A ≠ C) b₃ a₃
  constructor
  · apply x.serial
    change Port _ _ (point _ (cut t (i+1)+2*t) (cut t (i+1)))
      (point _ (cut t (i+1)+4*t) (cut t (i+1)+4)) _ _
    apply matched ht hi h _ _ _ _ _ _ _ _ _ hd eq
    all_goals try first | exact le_rfl | linarith only [ht,ht',q]
    all_goals unfold target; ring_nf; nlinarith [mul_pos ht₀ (sq_pos_of_pos ht₀)]
  · refine Port.serial ?_ (y.serial v)
    change Port _ _ (point _ (cut t (i+1)-4*t) (cut t (i+1)-4))
      (point _ (cut t (i+1)-3*t) (cut t (i+1))) _ _
    apply matched ht (show i < n by omega) h _ _ _ _ _ _ _ _ _ hd eq
    all_goals try first | exact le_rfl | linarith only [ht,ht',e]
    all_goals unfold target; ring_nf; nlinarith [mul_pos ht₀ (sq_pos_of_pos ht₀)]

def start (t L : ℝ) (i : ℕ) := if i=0 then O L else M t L (cut t i)
def stop (t L : ℝ) (i : ℕ) (last : Bool) :=
  if last then (cut t (i+1),L-cut t (i+1)) else P t L (cut t (i+1))

private theorem amounts (ht : 16 ≤ t) {a b x y : ℝ} (o : b = a+width t)
    (e : (x=0 ∧ y=0) ∨ (x=4*t ∧ y=4) ∨ (x=8*t ∧ y=8)) :
    b-a-x ≤ (t-2)*(t*(b-a-y)) ∧ (t-2)*(b-a-y) ≤ t*(b-a-x) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 ≤ u ∧ t=16+u := ⟨t-16,by linarith,by ring⟩
  rcases e with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f,o,eq] <;>
    unfold width <;> constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

set_option maxHeartbeats 1600000 in
theorem mainLink (ht : 16 ≤ t) (hi : i < n) (h : slopes t l r) (last : Bool) :
    Port (lib t n l r) (size t n) (start t (size t n) i) (stop t (size t n) i last)
      (bulk t) (back t) := by
  obtain ⟨ht₀,hw,_,_,ht'⟩ := positive ht
  obtain ⟨hb,_,_,_,_,eq,_⟩ := budgets ht
  have e := cut_succ t i
  have zero := amounts ht e (x := 0) (y := 0) (.inl ⟨rfl,rfl⟩)
  have one := amounts ht e (x := 4*t) (y := 4) (.inr (.inl ⟨rfl,rfl⟩))
  have two := amounts ht e (x := 8*t) (y := 8) (.inr (.inr ⟨rfl,rfl⟩))
  have hx : start t (size t n) i = point (size t n) (cut t i) (cut t i) ∨
      start t (size t n) i = point (size t n) (cut t i+4*t) (cut t i+4) := by
    by_cases o : i=0
    · left;simp [start,o,cut,O,point]
    · right;simp [start,o,point,M]
  have hy : stop t (size t n) i last = point (size t n) (cut t (i+1)) (cut t (i+1)) ∨
      stop t (size t n) i last = point (size t n) (cut t (i+1)-4*t) (cut t (i+1)-4) := by
    cases last with
    | false => right;rfl
    | true => left;rfl
  rcases hx with x|x <;> rcases hy with y|y <;> rw [x,y] <;>
    apply matched ht hi h _ _ _ _ _ _ _ _ _ hb eq
  all_goals try first | exact le_rfl | linarith only [e,ht,ht']
  all_goals linarith only [zero.1,zero.2,one.1,one.2,two.1,two.2]

end
end Diode.Cascade

