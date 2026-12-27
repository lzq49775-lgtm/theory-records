import Allocation

/-!
Equivalent forms of the price test.  The first theorem translates the
recursive cap rule to pairwise price inequalities. The last theorem shows
that the same test exactly characterizes a universal equal-marginal rule
for two branches having the common price vector.
-/
noncomputable section
namespace AMTD
open HeatSplit Set Filter
open scoped Topology

/-- Reverse list t stores pₙ,...,p₃. Thus this is the usual
min(p₁,p₂) ≥ p₃ ≥ ... ≥ pₙ test, including the unconstrained two-stage case. -/
theorem price_order (p₁ p₂ : ℝ) (t : List ℝ) :
    Allowed (t ++ [p₂,p₁]) ↔ (t ++ [min p₁ p₂]).Pairwise (· ≤ ·) := by
  induction t with
  | nil => simp [Allowed]
  | cons p t ih =>
    rw [List.cons_append,Allowed,ih,List.cons_append,List.pairwise_cons,and_comm]
    have hn : 2 ≤ (t ++ [p₂,p₁]).length := by simp
    rw [imp_iff_right hn]
    refine and_congr_left fun h => ?_
    cases t with
    | nil => simp [cap,min_comm]
    | cons q t =>
      have hcap : cap ((q :: t) ++ [p₂,p₁]) = q := by
        match t with
        | [] => rfl
        | [_] => rfl
        | _ :: _ :: _ => rfl
      rw [hcap,List.cons_append,List.forall_mem_cons]
      rw [List.cons_append,List.pairwise_cons] at h
      exact ⟨fun hp => ⟨hp,fun x hx => hp.trans (h.1 x hx)⟩,fun hp => hp.1⟩

/-- The universal curvature test stated directly for prices in flow order. -/
theorem flow_order_iff (p₁ p₂ : ℝ) (tail : List ℝ)
    (hp : Positive (p₁ :: p₂ :: tail)) :
    (min p₁ p₂ :: tail).Pairwise (· ≥ ·) ↔
      ∀ t : List Stage, t.map Stage.price = (p₁ :: p₂ :: tail).reverse →
      ∀ S : Set ℝ, Convex ℝ S → Physical t S → StrictConcaveOn ℝ S (V t) := by
  have hn : (p₁ :: p₂ :: tail).reverse ≠ [] := by simp
  have hpr : Positive (p₁ :: p₂ :: tail).reverse := by
    intro p h
    exact hp p (List.mem_reverse.mp h)
  rw [← universal_iff hn hpr]
  have he := price_order p₁ p₂ tail.reverse
  rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
  change _ ↔ Allowed (tail.reverse ++ [p₂,p₁])
  rw [he,← List.reverse_cons,List.pairwise_reverse]

/-- Two identical price vectors suffice to test universality. Hardware and
hot inlets of the two branches can differ. The forward implication even holds
for different allowed price vectors by unique_best. -/
theorem universal_optimal_iff {ps : List ℝ} (hne : ps ≠ []) (hp : Positive ps) :
    Allowed ps ↔ ∀ l r : List Stage, l.map Stage.price = ps → r.map Stage.price = ps →
      ∀ (W : ℝ) (D : Set ℝ), Convex ℝ D → Physical l D → Physical r {u | W-u ∈ D} →
      ∀ x ∈ D, (run l x).C = (run r (W-x)).C →
      ∀ y ∈ D, y ≠ x → revenue l r W y < revenue l r W x := by
  constructor
  · intro ho l r hl hr W D hd hgl hgr x hx he
    have hgood : ∀ t : List Stage, t.map Stage.price = ps → Priced t := by
      intro t ht
      have hn : t ≠ [] := by intro he'; apply hne; rw [← ht,he']; rfl
      exact ⟨hn,ht.symm ▸ hp,ht.symm ▸ ho⟩
    refine unique_best (hgood l hl) (hgood r hr) hd ?_ hx he
    intro z hz
    exact ⟨hgl.1 z hz,hgr.1 (W-z) (show W-(W-z) ∈ D by rwa [sub_sub_cancel])⟩
  · intro hall
    by_contra hn
    obtain ⟨l,hl,hk,hu,hh⟩ := finite_violation hn
    obtain ⟨he,_,_,hmin⟩ := twin_minimum hu hh
    have hmirror : ∀ᶠ x in 𝓝 (1:ℝ), UnitHot l (2-x) := by
      have hc : ContinuousAt (fun x : ℝ => 2-x) 1 := by fun_prop
      exact hc.eventually (show ∀ᶠ y in 𝓝 ((2:ℝ)-1), UnitHot l y by
        rw [show (2:ℝ)-1 = 1 by norm_num]; exact unit_near hu)
    have h := ((unit_near hu).and hmirror).and hmin
    obtain ⟨a,b,h1,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    have hgl : Physical l (Ioo a b) := unit_physical hk fun _ hx => (hs hx).1.1
    have hgr : Physical l {u | 2-u ∈ Ioo a b} := by
      apply unit_physical hk
      intro u hu'
      simpa only [sub_sub_cancel] using (hs (show 2-u ∈ Ioo a b from hu')).1.2
    obtain ⟨y,hy,hy'⟩ := exists_between h1.2
    have hym : y ∈ Ioo a b := ⟨h1.1.trans hy,hy'⟩
    have hlo := (hs hym).2.2.2.2.2 hy.ne'
    have hhi := hall l l hl hl 2 (Ioo a b) (convex_Ioo a b) hgl hgr 1 h1 he y hym hy.ne'
    exact (not_lt.mpr hlo.le) hhi

end AMTD
