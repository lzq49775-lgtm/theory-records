import CascadeTable

/-!
Sharpness of the universal even-band bound in one common network model.
The ceiling allows any nonempty finite set of materials. The designs
approaching that ceiling have exactly two material labels and equal bands.
-/
namespace Diode.Cascade
noncomputable section
open Ports Material Bands

variable {t : ℝ}

private theorem bilayer (ht : 16 ≤ t) (i : ℕ) :
    SeriesOnly (table ht i).K 0 (table ht i).L (table ht i).L 0 t 1 := by
  rw [length ht i]
  have c := cut_nonneg t (i+1)
  have hc : 0 < cut t (i+1) := by
    have h := size_pos ht (Nat.succ_pos i)
    unfold size at h
    linarith
  have cs : cut t (i+1) ≤ size t (i+1) := by unfold size;linarith
  have z := (size_pos ht (Nat.succ_pos i)).le
  have p {q : ℝ} (hq : 0 < q) : 0 < geom t q (i+1) (cut t (i+1)) := by
    simpa only [geom_zero ht] using geom_strict ht hq (i+1) hc
  have one (m : Bool) := same ht i m le_rfl z
  have two (m : Bool) := same ht i m c cs
  have three (m : Bool) := same ht i m z le_rfl
  apply SeriesOnly.join (z := cut t (i+1)) (t := cut t (i+1))
  · have h := p (positive ht).2.2.1
    have u := right t (g t) t 1 c
    rw [sub_zero,geom_zero ht] at u
    convert SeriesOnly.link (K := (table ht i).K) true
      (1/geom t (g t) (i+1) (cut t (i+1))) (by positivity)
        0 (cut t (i+1)) (size t (i+1)) (cut t (i+1)) using 1 <;>
      simp only [one,two,three,name,lib,left t _ _ _ c,
        left t _ _ _ (le_refl (cut t (i+1))),geom_zero ht,u] <;> field_simp
    ring
  · have h := p (positive ht).2.2.2.1
    have u := right t (1/g t) 1 t c
    rw [sub_zero,geom_zero ht] at u
    convert SeriesOnly.link (K := (table ht i).K) false
      (1/geom t (1/g t) (i+1) (cut t (i+1))) (by positivity)
        (cut t (i+1)) (size t (i+1)) (cut t (i+1)) 0 using 1 <;>
      simp only [one,two,three,name,lib,left t _ _ _ c,
        left t _ _ _ (le_refl (cut t (i+1))),geom_zero ht,u] <;> field_simp
    ring

theorem optimum (ht : 16 ≤ t) (i : ℕ) : (table ht i).Optimal t :=
  ⟨(positive ht).1,bilayer ht i,fun _ _ h a b => ratio_le a b
    (tableLimit ht i h) (tableLimit ht i h.flip)⟩

private theorem currents (ht : 16 ≤ t) (i : ℕ) : 0 < Q t i ∧ Q t i < F t i := by
  constructor
  · obtain ⟨x,y,_⟩ := budgets ht
    unfold Q;positivity
  · obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0 ≤ x ∧ t=16+x := ⟨t-16,by linarith,by ring⟩
    rw [e]
    apply sub_pos.mp
    unfold Q F bulk back push draw
    ring_nf
    positivity

theorem actual (ht : 16 ≤ t) (i : ℕ) : (table ht i).Network (F t i) (Q t i) := by
  obtain ⟨u,v,es,_,net⟩ := network ht i
  let d := table ht i
  have one (m : Material) (p : Pt) :
      d.K (label m) (u p) = lib t (i+1) t 1 m (u p) :=
    sameLabel ht i m (net.range p).1 (net.range p).2.1
  have two (m : Material) (p : Pt) :
      d.K (label m) (v p) = lib t (i+1) t 1 m (v p) :=
    sameLabel ht i m (net.range p).2.2.1 (net.range p).2.2.2
  have convertList : ∀ l : List (Bond Pt),
      (∀ e ∈ l, Bond.valid (lib t (i+1) t 1) u v e) →
      ∃ rs : List (Rod Bool Pt), (∀ e ∈ rs, 0 < e.w) ∧
        (∀ φ, d.form u φ rs = action Bond.f φ l) ∧
        (∀ φ, d.form v φ rs = -action Bond.r φ l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[],by simp,fun _ => rfl,fun _ => by simp [Table.form,action]⟩
    | cons e l ih =>
      intro phys
      obtain ⟨w,hw,hf,hr⟩ := phys e (List.mem_cons_self ..)
      obtain ⟨rs,hp,hu,hv⟩ := ih (fun k a => phys k (List.mem_cons_of_mem _ a))
      refine ⟨⟨e.a,e.b,label e.m,w⟩::rs,?_,?_,?_⟩
      · intro b a
        rcases List.mem_cons.mp a with rfl|a
        · exact hw
        · exact hp b a
      · intro φ
        simp only [Table.form,action,hu,one,hf]
      · intro φ
        simp only [Table.form,action,hv,two,hr]
        ring
  obtain ⟨rs,hp,hu,hv⟩ := convertList es net.physical
  obtain ⟨a,b⟩ := currents ht i
  refine ⟨a.trans b,a,Pt,O (size t (i+1)),H (size t (i+1)),u,v,rs,
    ⟨?_,?_,hp,fun φ => (hu φ).trans (net.forward φ),?_⟩⟩
  · rw [length ht i];exact net.data
  · rw [length ht i];exact net.range
  · intro φ
    rw [hv,net.reverse]
    ring

end
end Diode.Cascade

namespace Diode.Bands
open Cascade

/-- For 2(i+1) common constant bands, the best uniform multiplier
over the exact series-parallel optimum is 2i+1. -/
theorem sharp_even (i : ℕ) :
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (d : Table ι), d.N = 2*(i+1) →
      ∃ R : ℝ, d.Optimal R ∧ ∀ f r : ℝ, d.Network f r → ratio f r/R ≤ 2*(i:ℝ)+1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (d : Table Bool) (R f r : ℝ), d.N = 2*(i+1) ∧
      (∀ j < d.N, d.T (j+1)-d.T j = d.T 1) ∧ d.Optimal R ∧ d.Network f r ∧
      2*(i:ℝ)+1-ε < ratio f r/R ∧ ratio f r/R < 2*(i:ℝ)+1) := by
  constructor
  · intro ι _ _ d e
    exact d.even_limit i e
  · intro ε he
    obtain ⟨t,ht,_,h,g⟩ := near i he
    refine ⟨table ht i,t,F t i,Q t i,rfl,?_,optimum ht i,actual ht i,?_⟩
    · intro j _
      change cut t (j+1)-cut t j = cut t 1
      rw [cut_succ]
      simp [cut]
    · have u := (Cascade.currents ht i).2
      simpa only [ratio,max_eq_left u.le,min_eq_right u.le,gain,limit] using And.intro h g

end Diode.Bands

