import CascadeRates

/-! Parallel synthesis on a mirrored pair of bands, and the short connector. -/
namespace Diode.Cascade
noncomputable section
open Ports Material

variable {t L c q l r f s : ℝ} {n i : ℕ} {K : Lib} {X Y : Pt}

theorem synth (hx : Inside L X) (hy : Inside L Y) (hk : ∀ m, StrictMono (K m))
    (hv : Y.2 < X.2) (hs : 0 < s) (e : f/s = q) {a b : Material}
    (ha : a ≠ C) (hb : b ≠ C)
    (u : low (K a) X Y q) (v : high (K b) X Y q) :
    Port K L X Y f s := by
  apply Port.mix hx hy hk hv hs ha hb
  · rw [e,rate,div_le_iff₀ (sub_pos.mpr (hk a hv))]
    exact u
  · rw [e,rate,le_div_iff₀ (sub_pos.mpr (hk b hv))]
    exact v

def point (L x y : ℝ) : Pt := (x,L-y)

theorem cellMass (ht : 16 ≤ t) (hi : i < n) (q l r x y : ℝ)
    (hx : cut t i ≤ x) (hx' : x ≤ cut t (i+1)) (hy : cut t i ≤ y) (hy' : y ≤ cut t (i+1)) :
    lawAt t n q l r y - lawAt t n q l r x = l*q^i*(y-x) ∧
    lawAt t n q l r (size t n-x)-lawAt t n q l r (size t n-y) = r*q^i*(y-x) := by
  have e := (cut_mono ht).monotone hi
  have u (a : ℝ) (h : cut t i ≤ a) (h' : a ≤ cut t (i+1)) :
      geom t q n a = geom t q n (cut t i)+q^i*(a-cut t i) := by
    rw [cut_succ] at h'
    have z := cell ht q hi (sub_nonneg.mpr h) (show a-cut t i ≤ width t by linarith)
    rwa [add_sub_cancel] at z
  rw [left t q l r (hx'.trans e),left t q l r (hy'.trans e),
    right t q l r (hx'.trans e),right t q l r (hy'.trans e),u x hx hx',u y hy hy']
  constructor <;> ring

theorem matched (ht : 16 ≤ t) (hi : i < n) (h : slopes t l r)
    {x y u v : ℝ} (hx : cut t i ≤ x) (hx' : x ≤ cut t (i+1))
    (hy : cut t i ≤ y) (hy' : y ≤ cut t (i+1)) (hu : cut t i ≤ u)
    (hu' : u ≤ cut t (i+1)) (hv : cut t i ≤ v) (hv' : v ≤ cut t (i+1))
    (hyv : y < v) (hs : 0 < s) (e : f/s = q)
    (a : u-x ≤ q*(t*(v-y))) (b : q*(v-y) ≤ t*(u-x)) :
    Port (lib t n l r) (size t n) (point (size t n) x y) (point (size t n) u v) f s := by
  have c' := cut_nonneg t i
  have c'' := cut_nonneg t n
  have g' := (cut_mono ht).monotone hi
  have X : Inside (size t n) (point (size t n) x y) := by
    simp only [Inside,point,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have Y : Inside (size t n) (point (size t n) u v) := by
    simp only [Inside,point,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have V : (point (size t n) u v).2 < (point (size t n) x y).2 := sub_lt_sub_left hyv _
  have lo {w : ℝ} (hw : 0 < w) :
      low (lawAt t n w 1 t) (point (size t n) x y) (point (size t n) u v) q := by
    simp only [low,point,(cellMass ht hi w 1 t x u hx hx' hu hu').1,
        (cellMass ht hi w 1 t y v hy hy' hv hv').2]
    linarith only [mul_le_mul_of_nonneg_left a (pow_pos hw i).le]
  have up {w : ℝ} (hw : 0 < w) :
      high (lawAt t n w t 1) (point (size t n) x y) (point (size t n) u v) q := by
    simp only [high,point,(cellMass ht hi w t 1 x u hx hx' hu hu').1,
        (cellMass ht hi w t 1 y v hy hy' hv hv').2]
    linarith only [mul_le_mul_of_nonneg_left b (pow_pos hw i).le]
  have hk := strict ht h n
  have hi₁ := (positive ht).2.2.1
  have hi₂ := (positive ht).2.2.2.1
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩ <;> subst l <;> subst r
  · exact synth X Y hk V hs e (a := B) (b := A) (by decide) (by decide) (lo hi₂) (up hi₁)
  · exact synth X Y hk V hs e (a := A) (b := B) (by decide) (by decide) (lo hi₁) (up hi₂)

theorem centerLink (ht : 16 ≤ t) (hi : i+1 < n) (h : slopes t l r) :
    Port (lib t n l r) (size t n) (P t (size t n) (cut t (i+1)))
      (M t (size t n) (cut t (i+1))) (pass t) (pass t) := by
  obtain ⟨ht₀,hw,hg,hg',ht'⟩ := positive ht
  have w := cut_nonneg t i
  have o := cut_succ t i
  have z := (cut_mono ht).monotone hi
  rw [cut_succ t (i+1)] at z
  have x : Inside (size t n) (P t (size t n) (cut t (i+1))) := by
    simp only [Inside,P,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have y : Inside (size t n) (M t (size t n) (cut t (i+1))) := by
    simp only [Inside,M,size];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have v : (M t (size t n) (cut t (i+1))).2 < (P t (size t n) (cut t (i+1))).2 := by
    simp only [P,M];linarith
  have eq {w : ℝ} (hw : 0 < w) :
      rate (fun _ => lawAt t n w 1 t) (P t (size t n) (cut t (i+1)))
        (M t (size t n) (cut t (i+1))) A = 1 := by
    obtain ⟨k⟩ := band ht hi hw 1 t
    have ex := sub_pos.mpr (strictAt ht hw (show slopes t 1 t from Or.inr ⟨rfl,rfl⟩) n v)
    rw [rate,div_eq_iff ex.ne']
    simp only [P,M,k.pre (4*t) (by positivity) (by linarith),k.post (4*t) (by positivity)
      (by linarith),k.upper 4 (by norm_num) (by linarith),k.lower 4 (by norm_num) (by linarith)]
    ring
  have k := strict ht h n
  have hp := (budgets ht).2.2.1
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩ <;> subst l <;> subst r
  · have u := Port.rod x y (by decide : B ≠ C) (k B) v hp.le
    have d : rate (lib t n t 1) (P t (size t n) (cut t (i+1)))
        (M t (size t n) (cut t (i+1))) B = 1 := eq hg'
    rwa [d,one_mul] at u
  · have u := Port.rod x y (by decide : A ≠ C) (k A) v hp.le
    have d : rate (lib t n 1 t) (P t (size t n) (cut t (i+1)))
        (M t (size t n) (cut t (i+1))) A = 1 := eq hg
    rwa [d,one_mul] at u

end
end Diode.Cascade

