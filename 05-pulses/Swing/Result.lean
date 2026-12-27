import Swing.Panels
import Swing.Screen

/-! The winning pair is unique at each of the three specified budgets.
The decimal rule need not attain the exact minimax risk. -/
noncomputable section
namespace PulseThermal.Swing
open Clock (S val val_mono vn)

def optimal (i j : ℕ) (e : ℝ) := grid i j ∧
  ∀ m n, grid m n → risk i j e ≤ risk m n e

structure Result (i j : ℕ) (e a b l u t : ℝ) : Prop where
  physical : grid i j
  estimate : safe i j e u (estimator a b)
  bounds : l ≤ risk i j e ∧ risk i j e ≤ u
  rounding : u - risk i j e < 3e-11
  strict : u < t
  reject : ∀ m n, grid m n → (m ≠ i ∨ n ≠ j) → t ≤ risk m n e
  unique : ∀ m n, optimal m n e ↔ m = i ∧ n = j
  attained : ∃ E, safe i j e (risk i j e) E

theorem assemble {i j e l t : ℕ} {a b u : ℝ}
    (hg : grid i j) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : band i j (val e) a b u)
    (hr : u - val l < 3e-11) (ht : u < val t)
    (hl : ∀ m n, grid m n → val (cut m n i j l t) ≤ risk m n (val e)) :
    Result i j (val e) a b (val l) u (val t) := by
  have hs := hu.safe ha hb
  have hh := hs.bound (vn e)
  have low : val l ≤ risk i j (val e) := by simpa [cut] using hl _ _ hg
  have far : ∀ m n, grid m n → (m ≠ i ∨ n ≠ j) → val t ≤ risk m n (val e) := by
    intro m n h hn
    have hf : ¬ (m=i ∧ n=j) := fun h => hn.elim (· h.1) (· h.2)
    simpa only [cut,if_neg hf] using hl m n h
  refine ⟨hg,hs,⟨low,hh⟩,by linarith only [low,hr],ht,far,?_,(minimax i j (vn e)).1⟩
  intro m n
  constructor
  · intro ho
    by_contra! h
    have hn : m ≠ i ∨ n ≠ j := by
      by_cases hm : m=i
      · exact Or.inr (h hm)
      · exact Or.inl hm
    exact (not_le.mpr ht) ((far m n ho.1 hn).trans ((ho.2 i j hg).trans hh))
  · rintro ⟨rfl,rfl⟩
    refine ⟨hg,?_⟩
    intro p q hp
    by_cases h : p=m ∧ q=n
    · rw [h.1,h.2]
    · have hd : p ≠ m ∨ q ≠ n := by
        by_cases hpm : p=m
        · exact Or.inr (fun hqn => h ⟨hpm,hqn⟩)
        · exact Or.inl hpm
      exact (hh.trans ht.le).trans (far _ _ hp hd)

theorem ideal :
    Result 10 12 0 3.546313390619 2.543469901486
      0.011700982327348163 0.01170098234 0.013 := by
  have h := assemble (i:=10) (j:=12) (e:=0) (l:=11700982327348163) (t:=13000000000000000)
    (a:=3.546313390619) (b:=2.543469901486) (u:=0.01170098234)
    (by unfold grid; decide) (by norm_num) (by norm_num)
    (by rw [Clock.v0]; exact Plan0.enclosed)
    (by norm_num [val,S]) (by norm_num [val,S]) (fun _ _ hg => (screen hg).1)
  norm_num [val,S] at h ⊢
  exact h

theorem permille :
    Result 9 13 0.001 2.048867615954 1.035327776109
      0.016624035237183970 0.01662403525 0.017 := by
  have h := assemble (i:=9) (j:=13) (e:=1000000000000000) (l:=16624035237183970)
    (t:=17000000000000000) (a:=2.048867615954) (b:=1.035327776109) (u:=0.01662403525)
    (by unfold grid; decide) (by norm_num) (by norm_num)
    (by rw [show val 1000000000000000 = 0.001 by norm_num [val,S]]; exact Plan1.enclosed)
    (by norm_num [val,S]) (by norm_num [val,S]) (fun _ _ hg => (screen hg).2.1)
  norm_num [val,S] at h ⊢
  exact h

theorem percent :
    Result 8 16 0.01 1.405739029574 0.392146728443
      0.040727603482351550 0.04072760350 0.041 := by
  have h := assemble (i:=8) (j:=16) (e:=10000000000000000) (l:=40727603482351550)
    (t:=41000000000000000) (a:=1.405739029574) (b:=0.392146728443) (u:=0.0407276035)
    (by unfold grid; decide) (by norm_num) (by norm_num)
    (by rw [show val 10000000000000000 = 0.01 by norm_num [val,S]]; exact Plan2.enclosed)
    (by norm_num [val,S]) (by norm_num [val,S]) (fun _ _ hg => (screen hg).2.2)
  norm_num [val,S] at h ⊢
  exact h

end PulseThermal.Swing
