import Advance

/-! The initial front follows the bottom and right sides. The final front
follows the left and top sides. The guard invariant and closedness then
give coverage of the entire square, including all seams and corners. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

def chainTo (N : ℤ) (v : Vertex) : List Arc → Bool
  | [] => decide (v.x=N ∧ v.y=N)
  | e::es => decide (v=e.l ∧ e.l.rank < e.r.rank) && chainTo N e.r es

def full (N : ℤ) (s : Front) := decide (s.west=[] ∧ s.focus.x=0 ∧ s.focus.y=0) &&
  chainTo N s.focus s.east

def lowEdge (N : ℤ) (H : Val) (e : Arc) := decide
   ((e.l.y=0 ∧ e.r.y=0 ∧ e.r.x≤N ∧ (e.r.x=N → e.r.z=H)) ∨
    (e.l.x=N ∧ e.r.x=N ∧ 0≤e.l.y ∧ (e.l.y=0 → e.l.z=H)))

def topEdge (N : ℤ) (e : Arc) := decide
  ((e.l.x=0 ∧ e.r.x=0) ∨ (e.l.y=N ∧ e.r.y=N))

def initial (N : ℤ) (H : Val) (s : Front) := full N s && s.east.all (lowEdge N H)

def terminal (N : ℤ) (C : Val) (s : Front) :=
  full N s && s.east.all (topEdge N) &&
    s.east.any (fun e => decide (e.l.x=0 ∧ e.l.y=N ∧ e.l.z=C))

variable {a d N : ℤ} {s t : Front} {H C : Val} {v : Vertex} {es : List Arc} {e : Arc}

theorem chain_good (h : chainTo N v es = true) : East v es := by
  induction es generalizing v with
  | nil => exact .start _
  | cons e es ih =>
    simp only [chainTo,Bool.and_eq_true,decide_eq_true_eq] at h
    exact east_cons.mpr ⟨h.1.1,h.1.2,ih h.2⟩

theorem chain_arc (h : East v es) (he : e ∈ es) : e.l.rank < e.r.rank := by
  induction h with
  | start => simp at he
  | push lt _ ih =>
    rcases List.mem_cons.mp he with rfl|u
    · exact lt
    · exact ih u

theorem chain_cover (h : chainTo N v es = true) {r : ℝ}
    (l : v.rank ≤ r) (u : r < (M:ℝ)*N + N) :
    ∃ e ∈ es, ∃ z ∈ Icc (0:ℝ) 1, πx (e.atPoint z) = r := by
  induction es generalizing v with
  | nil =>
    simp only [chainTo,decide_eq_true_eq] at h
    simp only [Vertex.rank,h.1,h.2,Int.cast_add,Int.cast_mul] at l
    exact False.elim ((not_lt.mpr l) u)
  | cons e es ih =>
    simp only [chainTo,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1.1] at l
    rcases le_total r (e.r.rank:ℝ) with hz|hz
    · have hv : (e.l.rank:ℝ) < e.r.rank := by exact_mod_cast h.1.2
      obtain ⟨z,hz,eq⟩ := line_mem hv l hz
      exact ⟨e,List.mem_cons_self ..,z,hz,by rw [e.project,eq]⟩
    · obtain ⟨b,hb,w,hw,t⟩ := ih h.2 hz
      exact ⟨b,List.mem_cons_of_mem e hb,w,hw,t⟩

private theorem first_rim (h : lowEdge N H e = true) (ord : e.l.rank < e.r.rank) :
    Rim N (fun _ _ => H.toPair) {((N:ℝ),0)} e := by
  intro s hs
  have hv : (e.l.rank:ℝ) < e.r.rank := by exact_mod_cast ord
  have hor : (e.atPoint s).2 = 0 ∨ (e.atPoint s).1 = N := by
    rcases of_decide_eq_true h with t|t
    · left; simp [Arc.atPoint,Vertex.pos,line,blend,t.1,t.2.1]
    · right; simp [Arc.atPoint,Vertex.pos,line,blend,t.1,t.2.1]
  constructor
  · rintro p (rfl : p = ((N:ℝ),0)) eq
    rcases hor with t|t
    · exact le_of_eq t.symm
    · simp only [πx,t,add_zero] at eq
      dsimp
      linarith only [eq]
  · intro hm
    change e.atPoint s = ((N:ℝ),0) at hm
    have eq := congrArg πx hm
    rw [e.project] at eq
    rcases of_decide_eq_true h with t|t
    · have ht : (e.r.rank:ℝ) ≤ πx ((N:ℝ),0) := by
        simp only [Vertex.rank,πx,t.2.1,Int.cast_add,Int.cast_mul,Int.cast_zero,add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.2.2.1) mpos.le
      have he : s=1 := by
        rcases hs.2.eq_or_lt with g|g
        · exact g
        · linarith only [eq,ht,mul_pos (sub_pos.mpr hv) (sub_pos.mpr g)]
      subst s
      rw [e.ending.1] at hm
      have ex : e.r.x=N := by
        have a : (e.r.x:ℝ) = N := congrArg Prod.fst hm
        exact_mod_cast a
      rw [e.ending.2,t.2.2.2 ex]
    · have ht : πx ((N:ℝ),0) ≤ e.l.rank := by
        simp only [Vertex.rank,πx,t.1,Int.cast_add,Int.cast_mul]
        have : (0:ℝ) ≤ e.l.y := by exact_mod_cast t.2.2.1
        linarith
      have he : s=0 := by
        rcases hs.1.eq_or_lt with g|g
        · exact g.symm
        · linarith only [eq,ht,mul_pos (sub_pos.mpr hv) g]
      subst s
      rw [e.starting.1] at hm
      have ey : e.l.y=0 := by
        have a : (e.l.y:ℝ) = 0 := congrArg Prod.snd hm
        exact_mod_cast a
      rw [e.starting.2,t.2.2.2 ey]
  · intro p hp eq hy
    rcases hor with t|t
    · exact False.elim ((not_lt.mpr hp.2.1) (hy.trans_eq t))
    · unfold πx at eq
      rw [t] at eq
      exfalso
      linarith only [eq,hy,mul_le_mul_of_nonneg_left hp.1.2 mpos.le]

theorem start (a d : ℤ) (h : initial N H s = true) : Stable a d N H.toPair s := by
  simp only [initial,full,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hr := chain_good h.1.2
  refine ⟨h.1.1.1.symm ▸ West.start s.focus,hr,fun _ _ => H.toPair,
    {((N:ℝ),0)},Tiled.init _,rfl,rfl,?_,?_⟩
  · simp [LineOK,h.1.1.1]
  · exact fun e he => first_rim (h.2 _ he) (chain_arc hr he)

theorem finish {W : Field} {R : Set Pair} (h : terminal N C t = true)
    (pos : 0 < N) (closed : IsClosed R) (br : LineOK N W R t.east) :
    square N ⊆ R ∧ W 0 N = C.toPair := by
  simp only [terminal,full,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at h
  have hn : (0:ℝ) < N := by exact_mod_cast pos
  have s : square N ⊆ R := by
    have inside : (Ioc (0:ℝ) N ×ˢ Ico (0:ℝ) N) ⊆ R := by
      intro p hp
      have h₁ : (t.focus.rank:ℝ) ≤ πx p := by
        simp only [Vertex.rank,h.1.1.1.2.1,h.1.1.1.2.2,Int.cast_add,
          Int.cast_mul,Int.cast_zero,mul_zero,add_zero,πx]
        exact add_nonneg (mul_nonneg mpos.le hp.1.1.le) hp.2.1
      have h₂ : πx p < (M:ℝ)*N+N :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.1.2 mpos.le) hp.2.2
      obtain ⟨e,he,z,hz,eq⟩ := chain_cover h.1.1.2 h₁ h₂
      apply (br _ he z hz).fill p ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1,hp.2.2.le⟩⟩ eq.symm
      rcases of_decide_eq_true (h.1.2 e he) with w|w
      · have z0 : (e.atPoint z).1=0 := by
          simp [Arc.atPoint,line,blend,Vertex.pos,w.1,w.2]
        unfold πx at eq
        rw [z0,mul_zero,zero_add] at eq
        linarith only [eq,mul_pos mpos hp.1.1]
      · have zy : (e.atPoint z).2=N := by
          simp [Arc.atPoint,line,blend,Vertex.pos,w.1,w.2]
        exact hp.2.2.trans_eq zy.symm
    have ca := closure_minimal inside closed
    rw [closure_prod_eq,closure_Ioc hn.ne,closure_Ico hn.ne] at ca
    exact ca
  obtain ⟨e,he,hx,hy,hc⟩ := h.2
  have pt : e.atPoint 0 = ((0:ℝ),(N:ℝ)) := by
    rw [e.starting.1]
    simp only [Vertex.pos,hx,hy,Int.cast_zero]
  have hm : e.atPoint 0 ∈ R := by
    rw [pt]
    exact s ⟨⟨le_rfl,hn.le⟩,⟨hn.le,le_rfl⟩⟩
  have g := (br e he 0 (left_mem_Icc.mpr zero_le_one)).color hm
  rw [pt,e.starting.2,hc] at g
  exact ⟨s,g⟩

private theorem scale_pos {D : ℝ} (h : 0 < D) (a x : ℝ) : hp (D*a) (D*x) = D*hp a x := by
  unfold hp
  rw [← mul_sub,mul_max_of_nonneg _ _ h.le,mul_zero]

private theorem scale_law {D : ℝ} (h : 0 < D) (a d x : ℝ) (m : Material) :
    law (D*a) (D*d) 63 m (D*x) = D*law a d 63 m x := by
  cases m <;> simp only [law,ramp,scale_pos h] <;> ring

/-- Whole-square upper bound from a certified sweep. -/
theorem bound {D : ℤ} {ops : List Op}
    (params : 0 < D ∧ 0 < N ∧ a ≤ d)
    (h₀ : initial (D*N) H s = true)
    (h : run (D*a) (D*d) s ops = some t)
    (h₁ : terminal (D*N) C t = true)
    {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}
    (net : Device (law a d 63) N lo hi u v es f r) :
    f*((H.f:ℝ)-C.f) ≤ r*((H.g:ℝ)-C.g) := by
  obtain ⟨hd,hn,had⟩ := params
  obtain ⟨W,R,hr,_,he,_,hb⟩ := (run_sound (start _ _ h₀) h).area
  obtain ⟨covered,nw⟩ := finish h₁ (mul_pos hd hn) hr.closed hb
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  let F := fun x y : ℝ => (W (D*x) (D*y)).1
  let G := fun x y : ℝ => (W (D*x) (D*y)).2
  have step : ∀ (m : Material) (x y X Y : ℝ),
      (0 ≤ x ∧ x ≤ N ∧ 0 ≤ y ∧ y ≤ N) → (0 ≤ X ∧ X ≤ N ∧ 0 ≤ Y ∧ Y ≤ N) →
      (law a d 63 m X - law a d 63 m x) * (F X Y - F x y) +
      (law a d 63 m Y - law a d 63 m y) * (G X Y - G x y) ≤ 0 := by
    intro m x y X Y e e'
    have z := hr.safe (mul_le_mul_of_nonneg_left had hd.le) covered m
    simp only [Int.cast_mul] at z
    have i {t : ℝ} (j : 0 ≤ t) := mul_nonneg hd'.le j
    have j {t : ℝ} (k : t ≤ N) := mul_le_mul_of_nonneg_left k hd'.le
    have b := z (i e.1) (j e.2.1) (i e.2.2.1) (j e.2.2.2)
      (i e'.1) (j e'.2.1) (i e'.2.2.1) (j e'.2.2.2)
    simp only [sec,scale_law hd',← mul_sub,mul_assoc,← mul_add] at b
    exact nonpos_of_mul_nonpos_right b hd'
  rw [Int.cast_mul] at he nw
  simpa only [F,G,mul_zero,he,nw,Val.toPair] using net.secant F G step

end
end Diode.Cubic

