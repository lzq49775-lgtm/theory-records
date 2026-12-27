import PulseThermal.Coordinates

/-! A parameter t supports a lower candidate exactly on the interval
from the slow node to the fast node. -/
noncomputable section
open Set
namespace PulseThermal

def SupportedAt (μ : Law) (t : ℝ) := ∀ x, Active μ x → x = 0 ∨ x = t ∨ x = 1

namespace Triple
variable {p m n v t : ℝ}

theorem right (hp : p ∈ OpenUnit) (h : Feasible p m n) (ht : t ∈ OpenUnit) :
    t ≤ fastNode p m n ↔ t*n ≤ t^p*m := by
  obtain ⟨hf,_,he⟩ := fastNode_spec hp h
  have hn := h.hm.1.trans h.lower
  rw [← Real.rpow_le_rpow_iff ht.1.le hf.1.le (sub_pos.mpr hp.2),
    he,Real.rpow_sub ht.1, Real.rpow_one,div_le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _) hn]
  rw [mul_comm m]

theorem left (hp : p ∈ OpenUnit) (h : Feasible p m n) (ht : t ∈ OpenUnit)
    (hv : v ∈ OpenUnit) (hk : kernel p v = (1-n)/(1-m)) :
    v ≤ t ↔ (1-t^p)*(1-m) ≤ (1-n)*(1-t) := by
  have ha : kernel p t ≤ kernel p v ↔ v ≤ t := by
    constructor
    · intro hs
      exact le_of_not_gt (fun hlt => not_lt_of_ge hs (kernel_anti hp
        (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hv) hlt))
    · exact (kernel_anti hp).antitoneOn (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self ht)
  rw [hk, kernel_formula p ht.2.ne,
    div_le_div_iff₀ (sub_pos.mpr ht.2) (sub_pos.mpr h.hm.2)] at ha
  exact ha.symm

theorem domain (hp : p ∈ OpenUnit) (h : Feasible p m n) (ht : t ∈ OpenUnit)
    (hv : v ∈ OpenUnit) (hk : kernel p v = (1-n)/(1-m)) :
    (∃ μ : Law, Fits μ p m n ∧ SupportedAt μ t) ↔ t ∈ Icc v (fastNode p m n) := by
  rw [mem_Icc,left hp h ht hv hk,right hp h ht]
  have he := Real.self_lt_rpow_of_lt_one ht.1 ht.2 hp.2
  have h0 := Real.zero_rpow hp.1.ne'
  constructor
  · rintro ⟨μ,hμ,hs⟩
    have ha : μ.avg (fun x => (1-t^p)*(1-x)) ≤ μ.avg (fun x => (1-t)*(1-x^p)) := by
      apply Law.on_active
      intro x hx
      rcases hs x hx with h'|h'|h'
      · rw [h',h0]; linarith
      · rw [h',mul_comm]
      · simp [h']
    have hb : μ.avg (fun x => t*x^p) ≤ μ.avg (fun x => t^p*x) := by
      apply Law.on_active
      intro x hx
      rcases hs x hx with h'|h'|h'
      · simp [h',h0]
      · rw [h',mul_comm]
      · simpa [h'] using he.le
    rw [Law.avg_scale,Law.avg_scale,Law.avg_sub,Law.avg_sub,Law.avg_const] at ha
    rw [Law.avg_scale,Law.avg_scale] at hb
    change (1-t^p)*(1-μ.mean) ≤ (1-t)*(1-μ.moment p) at ha
    change t*μ.moment p ≤ t^p*μ.mean at hb
    rw [hμ.1,hμ.2] at ha hb
    exact ⟨by linarith only [ha], hb⟩
  · rintro ⟨hl,hu⟩
    let w := (n-m)/(t^p-t)
    have hd := sub_pos.mpr he
    have hw : 0 ≤ w := (div_pos (sub_pos.mpr h.lower) hd).le
    have heq : w*(t^p-t) = n-m := div_mul_cancel₀ _ hd.ne'
    have h1 : 0 ≤ m-w*t := by
      unfold w
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hd]
      linarith only [hu]
    have h2 : 0 ≤ 1-m-w*(1-t) := by
      unfold w
      rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ hd]
      linarith only [hl]
    let μ : Law := {
      n := 3
      x := ![0,t,1]
      w := ![1-m-w*(1-t),w,m-w*t]
      support := by
        intro i
        fin_cases i
        · exact ⟨le_rfl,zero_le_one⟩
        · exact Ioo_subset_Icc_self ht
        · exact ⟨zero_le_one,le_rfl⟩
      positive := by intro i; fin_cases i; exact h2; exact hw; exact h1
      mass := by
        simp only [Fin.sum_univ_three,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.cons_val_succ]
        ring }
    refine ⟨μ,⟨?_,?_⟩,?_⟩
    · simp only [Law.mean,Law.avg,μ,Fin.sum_univ_three,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ,id_eq]
      ring
    · simp only [Law.moment,Law.avg,μ,Fin.sum_univ_three,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ,h0,Real.one_rpow]
      linarith only [heq]
    · rintro x ⟨i,_,rfl⟩
      change Fin 3 at i
      fin_cases i <;> simp [μ]

end Triple
end PulseThermal
