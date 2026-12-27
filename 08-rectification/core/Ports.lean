import Symmetry

/-!
Synthesis of two-field networks by addition of terminal actions. A virtual
port may be replaced by a parallel pair of actual rods. Every witness is
a finite list. Labels C are excluded and no terminal equation is assumed.
-/
namespace Diode.Ports
noncomputable section
open Material
abbrev Pt := ℝ × ℝ
abbrev Lib := Material → ℝ → ℝ
abbrev Test := Pt → ℝ
abbrev Trace := Test → ℝ

def O (L : ℝ) : Pt := (0,L)
def H (L : ℝ) : Pt := (L,0)
def Inside (L : ℝ) (z : Pt) := 0 ≤ z.1 ∧ z.1 ≤ L ∧ 0 ≤ z.2 ∧ z.2 ≤ L
def term (a b : Pt) (f : ℝ) : Trace := fun φ => f*(φ b-φ a)

def Physical (K : Lib) (L : ℝ) (e : Bond Pt) :=
  Inside L e.a ∧ Inside L e.b ∧ e.m ≠ C ∧ Bond.valid K Prod.fst Prod.snd e
def Carry (K : Lib) (L : ℝ) (F R : Trace) : Prop :=
  ∃ es : List (Bond Pt), (∀ e ∈ es, Physical K L e) ∧
    (∀ φ, action Bond.f φ es = F φ) ∧ (∀ φ, action Bond.r φ es = R φ)
def Port (K : Lib) (L : ℝ) (a b : Pt) (f r : ℝ) : Prop :=
  Carry K L (term a b f) (term a b r)

variable {K : Lib} {L : ℝ} {F R F' R' : Trace} {a b c : Pt} {f r : ℝ}

theorem Carry.plus (h : Carry K L F R) (t : Carry K L F' R') :
    Carry K L (fun φ => F φ + F' φ) (fun φ => R φ + R' φ) := by
  obtain ⟨l,hl,lf,lr⟩ := h
  obtain ⟨k,hk,kf,kr⟩ := t
  have add (l : List (Bond Pt)) (J : Bond Pt → ℝ) (φ : Test) :
      action J φ (l++k) = action J φ l + action J φ k := by
    induction l with
    | nil => simp [action]
    | cons e es ih => simp [action,ih,add_assoc]
  refine ⟨l++k,?_,fun φ => by rw [add,lf,kf],fun φ => by rw [add,lr,kr]⟩
  intro e he
  exact (List.mem_append.mp he).elim (hl e) (hk e)

theorem Carry.change (h : Carry K L F R) (hf : ∀ φ, F φ = F' φ) (hr : ∀ φ, R φ = R' φ) :
    Carry K L F' R' := by rw [← funext hf,← funext hr];exact h

theorem Port.serial (h : Port K L a b f r) (t : Port K L b c f r) :
    Port K L a c f r := by
  apply Carry.change (Carry.plus h t) <;> intro φ <;> unfold term <;> ring

theorem Port.parallel {g s : ℝ} (h : Port K L a b f r) (t : Port K L a b g s) :
    Port K L a b (f+g) (r+s) := by
  apply Carry.change (Carry.plus h t) <;> intro φ <;> unfold term <;> ring

def rate (K : Lib) (a b : Pt) (m : Material) :=
  (K m b.1-K m a.1)/(K m a.2-K m b.2)

theorem Port.rod (ha : Inside L a) (hb : Inside L b) {m : Material} (hm : m ≠ C)
    (hk : StrictMono (K m)) (hv : b.2 < a.2) (hr : 0 ≤ r) :
    Port K L a b (rate K a b m*r) r := by
  rcases hr.eq_or_lt with t|t
  · subst r
    exact ⟨[],by simp,fun φ => by simp [term,action],fun φ => by simp [term,action]⟩
  let e : Bond Pt := ⟨a,b,m,rate K a b m*r,r⟩
  have d := sub_pos.mpr (hk hv)
  refine ⟨[e],?_,fun φ => by simp [action,e,term],fun φ => by simp [action,e,term]⟩
  intro k w
  rw [List.mem_singleton] at w
  subst k
  refine ⟨ha,hb,hm,r/(K m a.2-K m b.2),div_pos t d,?_,?_⟩
  · simp only [e,rate]
    ring
  · exact (div_mul_cancel₀ _ d.ne').symm

theorem Port.mix (ha : Inside L a) (hb : Inside L b) (hk : ∀ m, StrictMono (K m))
    (hv : b.2 < a.2) (hr : 0 < r) {i j : Material} (hi : i ≠ C) (hj : j ≠ C)
    (l : rate K a b i ≤ f/r) (u : f/r ≤ rate K a b j) : Port K L a b f r := by
  let x := rate K a b i
  let y := rate K a b j
  have h₁ : x*r ≤ f := (le_div_iff₀ hr).mp l
  have h₂ : f ≤ y*r := (div_le_iff₀ hr).mp u
  rcases (l.trans u).eq_or_lt with eq|lt
  · have g : x = y := eq
    have e : f = x*r := by linarith only [h₁,h₂,congrArg (fun t => t*r) g]
    rw [e]
    exact Port.rod ha hb hi (hk i) hv hr.le
  have hp : 0 < y-x := sub_pos.mpr lt
  let w := (f-x*r)/(y-x)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr h₁) hp.le
  have hs : 0 ≤ r-w := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith only [h₂]))
  have e : x*(r-w)+y*w = f := by
    have z : w*(y-x) = f-x*r := div_mul_cancel₀ _ hp.ne'
    linarith only [z]
  have q : Port K L a b (x*(r-w)+y*w) (r-w+w) :=
    (Port.rod ha hb hi (hk i) hv hs).parallel (Port.rod ha hb hj (hk j) hv hw)
  rwa [e,sub_add_cancel] at q

def reflect (L : ℝ) (z : Pt) : Pt := (L-z.1,L-z.2)
def mirror (L : ℝ) (K : Lib) : Lib := fun m x => K m L - K m (L-x)
def turn (L : ℝ) (e : Bond Pt) : Bond Pt :=
  ⟨reflect L e.b,reflect L e.a,e.m,e.f,e.r⟩

theorem Inside.refl (h : Inside L a) : Inside L (reflect L a) := by
  obtain ⟨_,_,_,_⟩ := h
  simp only [Inside,reflect]
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩

theorem Carry.turnAround (h : Carry (mirror L K) L F R) :
    Carry K L (fun φ => -F (φ ∘ reflect L)) (fun φ => -R (φ ∘ reflect L)) := by
  obtain ⟨es,hp,hf,hr⟩ := h
  have rev (es : List (Bond Pt)) (J : Bond Pt → ℝ) (hj : ∀ e, J (turn L e) = J e) (φ : Test) :
      action J φ (es.map (turn L)) = -action J (φ ∘ reflect L) es := by
    induction es with
    | nil => simp [action]
    | cons e l ih =>
      simp only [List.map_cons,action,hj,ih,Function.comp_apply]
      simp only [turn]
      ring
  refine ⟨es.map (turn L),?_,fun φ => by rw [rev _ _ (fun _ => rfl),hf],
    fun φ => by rw [rev _ _ (fun _ => rfl),hr]⟩
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,hm,w,hw,hu,hv⟩ := hp k hk
  refine ⟨hb.refl,ha.refl,hm,w,hw,?_,?_⟩
  · simp only [turn,reflect,hu,mirror]
    ring
  · simp only [turn,reflect,hv,mirror]
    ring

def clip (L x : ℝ) := max 0 (min L x)

theorem Port.device (h : Port K L (O L) (H L) f r) (hL : 0 < L) :
    ∃ (u v : Pt → ℝ) (es : List (Bond Pt)), (∀ e ∈ es, e.m ≠ C) ∧
      Device K L (O L) (H L) u v es f r := by
  obtain ⟨es,hp,hf,hr⟩ := h
  refine ⟨fun z => clip L z.1,fun z => clip L z.2,es,fun e w => (hp e w).2.2.1,
    ⟨?_,?_,?_,hf,hr⟩⟩
  · simp [O,H,clip,hL.le]
  · intro z
    have g (x : ℝ) : 0 ≤ clip L x ∧ clip L x ≤ L :=
      ⟨le_max_left _ _,max_le hL.le (min_le_left _ _)⟩
    exact ⟨(g _).1,(g _).2,g _⟩
  · intro e he
    obtain ⟨⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩,m,w,hw,s,t⟩ := hp e he
    refine ⟨w,hw,?_,?_⟩ <;>
      simp only [clip,min_eq_right a₂,min_eq_right a₄,min_eq_right b₂,min_eq_right b₄,
        max_eq_right a₁,max_eq_right a₃,max_eq_right b₁,max_eq_right b₃] <;> assumption

end
end Diode.Ports

