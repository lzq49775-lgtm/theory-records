import ThreeLaw

/-! A pair of boundary actions is implemented by a finite list of rods.
All tests on the temperature plane are allowed. -/
namespace Diode.Three
noncomputable section
open Material Bands Filter Topology
abbrev Pt := ℝ × ℝ
abbrev Test := Pt → ℝ
abbrev Trace := Test → ℝ

def O : Pt := (0,3)
def H : Pt := (3,0)
def mirror (a : Pt) : Pt := (3-a.1,3-a.2)
def Inside (a : Pt) := 0 ≤ a.1 ∧ a.1 ≤ 3 ∧ 0 ≤ a.2 ∧ a.2 ≤ 3
def term (a b : Pt) (f : ℝ) : Trace := fun φ => f*(φ b-φ a)

def Carry (t z : ℝ) (F R : Trace) : Prop :=
  ∃ es : List (Bond Pt),
    (∀ e ∈ es, Inside e.a ∧ Inside e.b ∧ Bond.valid (K t z) Prod.fst Prod.snd e) ∧
    (∀ φ, action Bond.f φ es = F φ) ∧ (∀ φ, action Bond.r φ es = R φ)

def Port (t z : ℝ) (a b : Pt) (f r : ℝ) := Carry t z (term a b f) (term a b r)

variable {t z f r g s : ℝ} {F R F' R' : Trace} {a b c : Pt}

theorem Carry.plus (h : Carry t z F R) (k : Carry t z F' R') :
    Carry t z (fun φ => F φ + F' φ) (fun φ => R φ + R' φ) := by
  obtain ⟨u,hu,uf,ur⟩ := h
  obtain ⟨v,hv,vf,vr⟩ := k
  have add (l : List (Bond Pt)) (J : Bond Pt → ℝ) (φ : Test) :
      action J φ (l++v) = action J φ l + action J φ v := by
    induction l with
    | nil => simp [action]
    | cons e l ih => simp [action,ih,add_assoc]
  refine ⟨u++v,?_,fun φ => by rw [add,uf,vf],fun φ => by rw [add,ur,vr]⟩
  exact fun e he => (List.mem_append.mp he).elim (hu e) (hv e)

theorem Carry.change (h : Carry t z F R) (hf : ∀ φ, F φ = F' φ) (hr : ∀ φ, R φ = R' φ) :
    Carry t z F' R' := by rw [← funext hf,← funext hr]; exact h

theorem Port.serial (h : Port t z a b f r) (k : Port t z b c f r) :
    Port t z a c f r := by
  apply Carry.change (Carry.plus h k) <;> intro φ <;> unfold term <;> ring

theorem Port.parallel (h : Port t z a b f r) (k : Port t z a b g s) :
    Port t z a b (f+g) (r+s) := by
  apply Carry.change (Carry.plus h k) <;> intro φ <;> unfold term <;> ring

def turn (e : Bond Pt) : Bond Pt := ⟨mirror e.b,mirror e.a,flip e.m,e.f,e.r⟩

theorem Inside.mirror_in (h : Inside a) : Inside (mirror a) := by
  obtain ⟨_,_,_,_⟩ := h
  simp only [Inside,mirror]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Carry.reflect (h : Carry t z F R) :
    Carry t z (fun φ => -F (φ ∘ mirror)) (fun φ => -R (φ ∘ mirror)) := by
  obtain ⟨es,hp,hf,hr⟩ := h
  have rev (l : List (Bond Pt)) (J : Bond Pt → ℝ) (hj : ∀ e, J (turn e) = J e) (φ : Test) :
      action J φ (l.map turn) = -action J (φ ∘ mirror) l := by
    induction l with
    | nil => simp [action]
    | cons e l ih =>
      simp only [List.map_cons,action,hj,ih,Function.comp_apply]
      simp only [turn]
      ring
  refine ⟨es.map turn,?_,fun φ => by rw [rev _ _ (fun _ => rfl),hf],
    fun φ => by rw [rev _ _ (fun _ => rfl),hr]⟩
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,w,hw,hu,hv⟩ := hp k hk
  refine ⟨hb.mirror_in,ha.mirror_in,w,hw,?_,?_⟩ <;>
    simp only [turn,mirror,hu,hv,reflected] <;> ring

def dx (t z : ℝ) (a b : Pt) (m : Material) := K t z m b.1 - K t z m a.1
def dy (t z : ℝ) (a b : Pt) (m : Material) := K t z m a.2 - K t z m b.2

theorem Port.one (ha : Inside a) (hb : Inside b) (m : Material) {w : ℝ} (hw : 0 < w)
    (hf : f = w * dx t z a b m) (hr : r = w * dy t z a b m) : Port t z a b f r := by
  refine ⟨[⟨a,b,m,f,r⟩],?_,fun φ => by simp [action,term],fun φ => by simp [action,term]⟩
  intro e he
  rw [List.mem_singleton] at he
  subst e
  exact ⟨ha,hb,w,hw,hf,hr⟩

private theorem mixture {x y X Y : ℝ} (hy : 0 < y) (hY : 0 < Y) (hr : 0 < r)
    (h : x*r < f*y) (k : f*Y < X*r) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u*x+v*X = f ∧ u*y+v*Y = r := by
  have hd : 0 < X*y-x*Y := by
    apply pos_of_mul_pos_left _ hr.le
    linarith only [mul_lt_mul_of_pos_right h hY,mul_lt_mul_of_pos_right k hy]
  refine ⟨(X*r-f*Y)/(X*y-x*Y),(f*y-x*r)/(X*y-x*Y),
    div_pos (sub_pos.mpr k) hd,div_pos (sub_pos.mpr h) hd,?_,?_⟩ <;>
    field_simp <;> ring

theorem Port.mix (ht : 1 < t) (ha : Inside a) (hb : Inside b) (hv : b.2 < a.2)
    (hr : 0 < r) (i j : Material)
    (l : dx t 0 a b i*r < f*dy t 0 a b i)
    (u : f*dy t 0 a b j < dx t 0 a b j*r) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Port t z a b f r := by
  have cx (m : Material) : Continuous fun z => dx t z a b m * r :=
    ((continuous_z _ _ _).sub (continuous_z _ _ _)).mul continuous_const
  have cy (m : Material) : Continuous fun z => f * dy t z a b m :=
    continuous_const.mul ((continuous_z _ _ _).sub (continuous_z _ _ _))
  filter_upwards [eventual_pos,near (cx i) (cy i) l,near (cy j) (cx j) u] with z hz h k
  have hy (m : Material) : 0 < dy t z a b m :=
    sub_pos.mpr (strict ht hz m hb.2.2.1 hv)
  obtain ⟨p,q,hp,hq,e₁,e₂⟩ := mixture (hy i) (hy j) hr h k
  rw [← e₁,← e₂]
  exact (Port.one ha hb i hp rfl rfl).parallel (Port.one ha hb j hq rfl rfl)

private def clamp (x : ℝ) := max 0 (min x 3)
private theorem rangeClamp (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 3 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem Port.network (ht : 1 < t) (hz : 0 < z) (hf : 0 < f) (hr : 0 < r)
    (h : Port t z O H f r) : (table ht hz).Network f r := by
  let d := table ht hz
  let U : Pt → ℝ := fun p => clamp p.1
  let V : Pt → ℝ := fun p => clamp p.2
  have cv (m : Material) (p : Pt) (hp : Inside p) :
      d.K m (U p) = K t z m p.1 ∧ d.K m (V p) = K t z m p.2 := by
    obtain ⟨h1,h2,h3,h4⟩ := hp
    simp only [U,V,clamp,min_eq_left h2,min_eq_left h4,max_eq_right h1,max_eq_right h3]
    exact ⟨primitive ht hz m h1,primitive ht hz m h3⟩
  obtain ⟨es,ok,ef,er⟩ := h
  have convertList : ∀ l : List (Bond Pt),
      (∀ e ∈ l, Inside e.a ∧ Inside e.b ∧ Bond.valid (K t z) Prod.fst Prod.snd e) →
      ∃ rs : List (Rod Material Pt), (∀ e ∈ rs, 0 < e.w) ∧
        (∀ φ, d.form U φ rs = action Bond.f φ l) ∧
        (∀ φ, d.form V φ rs = -action Bond.r φ l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[],by simp,fun _ => rfl,fun _ => by simp [Table.form,action]⟩
    | cons e l ih =>
      intro phys
      obtain ⟨ha,hb,w,hw,hu,hv⟩ := phys e (List.mem_cons_self ..)
      obtain ⟨rs,hp,fu,fv⟩ := ih (fun k a => phys k (List.mem_cons_of_mem _ a))
      refine ⟨⟨e.a,e.b,e.m,w⟩::rs,?_,?_,?_⟩
      · intro b a
        rcases List.mem_cons.mp a with rfl|a
        · exact hw
        · exact hp b a
      · intro φ
        simp only [Table.form,action,fu,(cv e.m e.a ha).1,(cv e.m e.b hb).1,hu]
      · intro φ
        simp only [Table.form,action,fv,(cv e.m e.a ha).2,(cv e.m e.b hb).2,hv]
        ring
  obtain ⟨rs,hp,hu,hv⟩ := convertList es ok
  refine ⟨hf,hr,Pt,O,H,U,V,rs,⟨?_,?_,hp,fun φ => (hu φ).trans (ef φ),?_⟩⟩
  · rw [length ht hz]; norm_num [U,V,O,H,clamp]
  · intro p; rw [length ht hz]
    exact ⟨(rangeClamp _).1,(rangeClamp _).2,rangeClamp _⟩
  · intro φ; rw [hv,er]; unfold term; ring

end
end Diode.Three
