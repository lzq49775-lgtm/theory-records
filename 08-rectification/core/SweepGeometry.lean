import Facet

/-! A fixed integer shear makes the projections of all vertices distinct.
The actual field and all material tests remain in the original coordinates. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

def M : ℤ := 10000000000000000
def πx (p : Pair) := M*p.1+p.2
def Vertex.rank (v : Vertex) := M*v.x+v.y
def Facet.det (f : Facet) :=
  (f.C.rank-f.A.rank)*(f.B.y-f.A.y) - (f.B.rank-f.A.rank)*(f.C.y-f.A.y)

theorem mpos : (0:ℝ) < M := by norm_num [M]

theorem point_eq {p q : Pair} (e : πx p = πx q) (w : p.2 = q.2) : p = q := by
  apply Prod.ext _ w
  apply mul_left_cancel₀ mpos.ne'
  unfold πx at e
  linarith only [e,w]

@[simp] theorem vertex_rank (v : Vertex) : πx v.pos = (v.rank:ℝ) := by
  simp [πx,Vertex.pos,Vertex.rank]

theorem project_line (P Q : Pair) (s : ℝ) :
    πx (line s P Q) = πx P + (πx Q-πx P)*s := by
  simp only [line,blend,πx]
  ring

theorem project_mix (P Q R p : Pair) :
    πx (mix p P Q R) = lin (πx P) (πx Q) (πx R) p := by
  simp only [mix,lin,πx]
  ring

theorem project_map (f : Facet) (p : Pair) :
    πx (f.map p) = lin f.A.rank f.B.rank f.C.rank p := by
  simp only [Facet.map,project_mix,vertex_rank]

theorem line_mem {x y t : ℝ} (h : x < y) (l : x ≤ t) (r : t ≤ y) :
    ∃ s ∈ Icc (0:ℝ) 1, x+(y-x)*s = t := by
  have p := sub_pos.mpr h
  refine ⟨(t-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr l) p.le,
    (div_le_one p).mpr (sub_le_sub_right r _)⟩,?_⟩
  rw [mul_div_cancel₀ _ p.ne']
  ring

variable {f : Facet} {p q : Pair}

structure Sweepable (f : Facet) : Prop where
  ab : (f.A.rank:ℝ) < f.B.rank
  bc : (f.B.rank:ℝ) < f.C.rank
  ne : (f.det:ℝ) ≠ 0

theorem Sweepable.ac (h : Sweepable f) : (f.A.rank:ℝ) < f.C.rank := h.ab.trans h.bc

theorem vertical (e : πx (f.map p) = πx (f.map q)) :
    ((f.C.rank:ℝ)-f.A.rank)*((f.map p).2-(f.map q).2) =
      (f.det:ℝ)*(p.1-q.1) := by
  rw [project_map,project_map] at e
  unfold lin at e
  simp only [Facet.map,mix,Vertex.pos,Facet.det,Int.cast_sub,Int.cast_mul]
  linarith only [congrArg (fun t : ℝ => ((f.C.y:ℝ)-f.A.y)*t) e]

theorem Sweepable.inj (h : Sweepable f) : Function.Injective f.map := by
  intro p q e
  have he := congrArg πx e
  have hv := vertical he
  rw [e,sub_self,mul_zero] at hv
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left h.ne)
  apply Prod.ext eq
  rw [project_map,project_map] at he
  unfold lin at he
  apply mul_left_cancel₀ (sub_pos.mpr h.ac).ne'
  rw [eq] at he
  linarith only [he]

theorem Sweepable.paint (h : Sweepable f) : ∃ W, Painted W f := by
  let b := Function.invFun f.map
  refine ⟨fun x y => f.net.bez (b (x,y)) (b (x,y)) (b (x,y)), ?_⟩
  intro p _
  simp only [Prod.mk.eta,b,Function.leftInverse_invFun h.inj p]

theorem Sweepable.shadow (h : Sweepable f) (hp : simplex p) :
    (f.A.rank:ℝ) ≤ πx (f.map p) ∧ πx (f.map p) ≤ f.C.rank := by
  rw [project_map]
  unfold lin
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.ab.le) hp.1,
      mul_nonneg (sub_nonneg.mpr h.ac.le) hp.2.1]
  · linarith only [mul_nonneg (sub_nonneg.mpr h.bc.le) hp.1,
      mul_nonneg (sub_nonneg.mpr h.ac.le) (sub_nonneg.mpr hp.2.2)]

def base (p : Pair) : Prop := simplex p ∧ p.1 = 0
def fork (p : Pair) : Prop := simplex p ∧ (p.2=0 ∨ p.1+p.2=1)

theorem Sweepable.base_at (h : Sweepable f) {t : ℝ} (lo : (f.A.rank:ℝ) ≤ t)
    (hi : t ≤ f.C.rank) : ∃ p, base p ∧ πx (f.map p) = t := by
  obtain ⟨s,hs,eq⟩ := line_mem h.ac lo hi
  exact ⟨(0,s),⟨⟨le_rfl,hs.1,by simpa using hs.2⟩,rfl⟩,by
    simpa [project_map,lin] using eq⟩

theorem Sweepable.fork_at (h : Sweepable f) {t : ℝ} (lo : (f.A.rank:ℝ) ≤ t)
    (hi : t ≤ f.C.rank) : ∃ p, fork p ∧ πx (f.map p) = t := by
  rcases le_total t (f.B.rank:ℝ) with u|u
  · obtain ⟨s,hs,eq⟩ := line_mem h.ab lo u
    exact ⟨(s,0),⟨⟨hs.1,le_rfl,by simpa using hs.2⟩,Or.inl rfl⟩,by
      simpa [project_map,lin] using eq⟩
  · obtain ⟨s,hs,eq⟩ := line_mem h.bc u hi
    refine ⟨(1-s,s),⟨⟨sub_nonneg.mpr hs.2,hs.1,by dsimp;linarith⟩,
      Or.inr (by dsimp;ring)⟩,?_⟩
    simp only [project_map,lin]
    linarith only [eq]

theorem Sweepable.fork_max (h : Sweepable f) (hp : simplex p) (hq : fork q)
    (e : πx (f.map p) = πx (f.map q)) : p.1 ≤ q.1 := by
  rw [project_map,project_map] at e
  unfold lin at e
  by_contra! bad
  rcases hq.2 with t|t
  · rw [t] at e
    linarith only [mul_pos (sub_pos.mpr h.ab) (sub_pos.mpr bad),
      mul_nonneg (sub_nonneg.mpr h.ac.le) hp.2.1, e]
  · linarith only [mul_pos (sub_pos.mpr h.bc) (sub_pos.mpr bad),
      mul_le_mul_of_nonneg_left hp.2.2 (sub_nonneg.mpr h.ac.le),
      congrArg (fun r : ℝ => ((f.C.rank:ℝ)-f.A.rank)*r) t, e]

theorem Sweepable.minimal (h : Sweepable f) (hp : simplex p)
    (e : πx (f.map p) = f.A.rank) : p = (0,0) := by
  rw [project_map] at e
  unfold lin at e
  have e₁ : ((f.B.rank:ℝ)-f.A.rank)*p.1=0 := by
    linarith only [e,mul_nonneg (sub_nonneg.mpr h.ab.le) hp.1,
      mul_nonneg (sub_nonneg.mpr h.ac.le) hp.2.1]
  have e₂ : ((f.C.rank:ℝ)-f.A.rank)*p.2=0 := by linarith only [e,e₁]
  exact Prod.ext ((mul_eq_zero.mp e₁).resolve_left (sub_pos.mpr h.ab).ne')
    ((mul_eq_zero.mp e₂).resolve_left (sub_pos.mpr h.ac).ne')

theorem Sweepable.maximal (h : Sweepable f) (hp : simplex p)
    (e : πx (f.map p) = f.C.rank) : p = (0,1) := by
  rw [project_map] at e
  unfold lin at e
  have e₁ : ((f.C.rank:ℝ)-f.B.rank)*p.1=0 := by
    linarith only [e,mul_nonneg (sub_nonneg.mpr h.bc.le) hp.1,
      mul_nonneg (sub_nonneg.mpr h.ac.le) (sub_nonneg.mpr hp.2.2)]
  have q := (mul_eq_zero.mp e₁).resolve_left (sub_pos.mpr h.bc).ne'
  apply Prod.ext q
  apply mul_left_cancel₀ (sub_pos.mpr h.ac).ne'
  rw [q] at e
  dsimp
  linarith only [e]

theorem between {z : Pair} (hp : simplex p) (hq : simplex q)
    (e : πx (f.map p) = πx z) (e' : πx (f.map q) = πx z)
    (l : (f.map p).2 ≤ z.2) (r : z.2 ≤ (f.map q).2) : z ∈ f.zone := by
  rcases (l.trans r).eq_or_lt with he | ht
  · exact ⟨p,hp,point_eq e (by linarith)⟩
  obtain ⟨s,hs,eq⟩ := line_mem ht l r
  have hl : simplex (line s p q) := by
    simp only [simplex,line,blend]
    have nn := sub_nonneg.mpr hs.2
    exact ⟨by linarith only [mul_nonneg nn hp.1,mul_nonneg hs.1 hq.1],
      by linarith only [mul_nonneg nn hp.2.1,mul_nonneg hs.1 hq.2.1],
      by linarith only [mul_le_mul_of_nonneg_left hp.2.2 nn,
        mul_le_mul_of_nonneg_left hq.2.2 hs.1]⟩
  refine ⟨line s p q,hl,?_⟩
  have affine : f.map (line s p q) = line s (f.map p) (f.map q) := by
    apply Prod.ext <;> simp only [Facet.map,mix,line,blend] <;> ring
  rw [affine]
  apply point_eq _ eq
  rw [project_line,e,e',sub_self,zero_mul,add_zero]

end
end Diode.Cubic

