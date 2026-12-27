import Realise

/-! Linear resistor response on the same rod list.  The vertex type may
be infinite. Only finitely many rods matter. A rank-one argument proves
existence for loads vanishing on every potential with zero edge drops. -/
namespace Diode.Bands.Response
noncomputable section
variable {ι V : Type}

def drop (e : Rod ι V) (x : V → ℝ) : ℝ := x e.b - x e.a

def shift (x : V → ℝ) (c : ℝ) (y : V → ℝ) : V → ℝ := fun i => x i+c*y i

theorem dropShift (e : Rod ι V) (x y : V → ℝ) (c : ℝ) :
    drop e (shift x c y) = drop e x + c*drop e y := by
  unfold drop shift
  ring

def E (x y : V → ℝ) : List (Rod ι V) → ℝ
  | [] => 0
  | e::es => e.w*drop e x*drop e y+E x y es

def Flat (es : List (Rod ι V)) (x : V → ℝ) := ∀ e ∈ es, drop e x=0

def Positive (es : List (Rod ι V)) := ∀ e ∈ es, 0<e.w

variable (es : List (Rod ι V)) (x y z : V → ℝ)

theorem swap : E x y es=E y x es := by
  induction es with
  | nil => rfl
  | cons e l ih => rw [E,E,ih];ring

theorem add (c : ℝ) : E (shift x c y) z es=E x z es+c*E y z es := by
  induction es with
  | nil => simp [E]
  | cons e l ih =>
    rw [E,E,E,dropShift,ih]
    ring

theorem zero (h : Flat es x) : E x y es=0 := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    have a := h e (List.mem_cons_self ..)
    have b : Flat l x := fun i hi => h i (List.mem_cons_of_mem e hi)
    rw [E,a,ih b]
    ring

theorem nonneg (hp : Positive es) : 0 ≤ E x x es := by
  induction es with
  | nil => exact le_refl _
  | cons e l ih =>
    have a := hp e (List.mem_cons_self ..)
    have b : Positive l := fun i hi => hp i (List.mem_cons_of_mem e hi)
    rw [E,mul_assoc]
    exact add_nonneg (mul_nonneg a.le (mul_self_nonneg _)) (ih b)

theorem flat_of_zero (hp : Positive es) (h : E x x es=0) : Flat es x := by
  induction es with
  | nil => intro e he;simp at he
  | cons e l ih =>
    have a := hp e (List.mem_cons_self ..)
    have b : Positive l := fun i hi => hp i (List.mem_cons_of_mem e hi)
    have u := nonneg l x b
    rw [E,mul_assoc] at h
    have r : drop e x=0 := by
      by_contra bad
      have w := mul_pos a (mul_self_pos.mpr bad)
      linarith only [u,w,h]
    rw [r] at h
    have tail := ih b (by linarith only [h])
    intro t ht
    rcases List.mem_cons.mp ht with p|p
    · rw [p,r]
    exact tail t p

variable {es}
def AddLoad (F : (V → ℝ) → ℝ) :=
  ∀ (x : V → ℝ) (c : ℝ) (y : V → ℝ), F (shift x c y) = F x+c*F y

/-- A finite weighted graph can carry any compatible load. -/
theorem represent (hp : Positive es) (F : (V → ℝ) → ℝ) (lin : AddLoad F)
    (van : ∀ x, Flat es x → F x=0) : ∃ h, ∀ x, E h x es=F x := by
  induction es generalizing F with
  | nil =>
    refine ⟨fun _ => 0, fun x => (van x ?_).symm⟩
    intro i hi
    simp at hi
  | cons e l ih =>
    have a := hp e (List.mem_cons_self ..)
    have b : Positive l := fun i hi => hp i (List.mem_cons_of_mem e hi)
    have kill (x : V → ℝ) (p : Flat l x) (u : drop e x=0) : F x=0 := by
      apply van
      intro i hi
      rcases List.mem_cons.mp hi with g|g
      · rw [g,u]
      exact p i g
    by_cases linked : ∀ x, Flat l x → drop e x=0
    · obtain ⟨h,H⟩ := ih b F lin (fun x hx => kill x hx (linked x hx))
      obtain ⟨g,G⟩ := ih b (drop e) (fun x c y => dropShift e x y c) linked
      have u : 0 ≤ drop e g := by rw [← G];exact nonneg l g b
      have v : 0 < 1+e.w*drop e g := by linarith only [mul_nonneg a.le u]
      let t := -(e.w*drop e h)/(1+e.w*drop e g)
      have t0 : e.w*(drop e h+t*drop e g)+t=0 := by
        have eq : t*(1+e.w*drop e g) = -(e.w*drop e h) := div_mul_cancel₀ _ v.ne'
        linarith only [eq]
      refine ⟨shift h t g,fun x => ?_⟩
      rw [E,add,dropShift,H,G]
      linarith only [congrArg (fun q => q*drop e x) t0]
    push_neg at linked
    obtain ⟨g,G,dg⟩ := linked
    let k := F g / drop e g
    let R := fun x => F x - k*drop e x
    have lr : AddLoad R := by
      intro x c y
      unfold R
      rw [lin,dropShift]
      ring
    have vr : ∀ x, Flat l x → R x=0 := by
      intro x hx
      let t := -(drop e x)/drop e g
      have p : Flat l (shift x t g) := by
        intro i hi
        rw [dropShift,hx i hi,G i hi]
        ring
      have q : drop e (shift x t g) = 0 := by
        rw [dropShift,show t*drop e g= -(drop e x) from div_mul_cancel₀ _ dg]
        ring
      have z := kill (shift x t g) p q
      rw [lin] at z
      change F x - F g/drop e g*drop e x=0
      unfold t at z
      linarith only [show F x-F g/drop e g*drop e x=F x+-drop e x/drop e g*F g by ring,z]
    obtain ⟨h,H⟩ := ih b R lr vr
    let t := (k/e.w-drop e h)/drop e g
    have m : e.w*(drop e h+t*drop e g)=k := by
      rw [show t*drop e g=k/e.w-drop e h from div_mul_cancel₀ _ dg,
        add_sub_cancel,mul_div_cancel₀ _ a.ne']
    refine ⟨shift h t g,fun x => ?_⟩
    rw [E,add,dropShift,H,m,zero l g x G]
    unfold R
    ring

end
end Diode.Bands.Response

