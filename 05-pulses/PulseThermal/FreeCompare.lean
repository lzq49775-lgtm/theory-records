import PulseThermal.FreeSign

/-! An alternation obstruction for the confluent limit of two samples.
The strict obstruction also applies to exact equality of the error bounds. -/

noncomputable section
open Set
namespace PulseThermal.Free

def slopeStep (f g : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ z : ℝ, HasDerivAt f (g z * Real.exp (-p*z)) z

variable {f g : ℝ → ℝ} {a b c u v A B C p E x y z : ℝ}

theorem slopeStep.cont (h : slopeStep f g p) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

theorem slopeStep.up (h : slopeStep f g p) (hxy : x < y) (hf : f x ≤ f y) :
    ∃ t ∈ Ioo x y, 0 ≤ g t := by
  obtain ⟨t,ht,he⟩ := witness_ge (g := fun s => g s * Real.exp (-p*s))
    hxy h.cont.continuousOn (fun s _ => h s) hf
  exact ⟨t,ht,nonneg_of_mul_nonneg_left he (Real.exp_pos _)⟩

theorem slopeStep.down (h : slopeStep f g p) (hxy : x < y) (hf : f y ≤ f x) :
    ∃ t ∈ Ioo x y, g t ≤ 0 := by
  obtain ⟨t,ht,he⟩ := witness_le (g := fun s => g s * Real.exp (-p*s))
    hxy h.cont.continuousOn (fun s _ => h s) hf
  exact ⟨t,ht,nonpos_of_mul_nonpos_left he (Real.exp_pos _)⟩

theorem slopeStep.flat (h : slopeStep f g p) (hxy : x < y) (hf : f x = f y) :
    ∃ t ∈ Ioo x y, g t = 0 := by
  obtain ⟨t,ht,he⟩ := mvt (g := fun s => g s * Real.exp (-p*s))
    hxy h.cont.continuousOn (fun s _ => h s)
  rw [hf,sub_self,eq_comm] at he
  exact ⟨t,ht,(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_pos.mpr hxy).ne')).resolve_right
    (Real.exp_pos _).ne'⟩

theorem expRate (p z : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (p*x)) (Real.exp (p*z)*p) z := by
  simpa using ((hasDerivAt_id' z).const_mul p).exp

def limitPlane (A B C p z : ℝ) := A-(B+C*z)*Real.exp (-p*z)
def difference (u v a b c A B C p z : ℝ) :=
  trial u v a b c z - limitPlane A B C p z
def cmp1 (u v b c B C p z : ℝ) :=
  -b*u*Real.exp ((p-u)*z)-c*v*Real.exp ((p-v)*z)+C-p*(B+C*z)
def cmp2 (u v b c C p z : ℝ) :=
  -b*u*(p-u)*Real.exp ((p-u)*z)-c*v*(p-v)*Real.exp ((p-v)*z)-p*C
def cmp3 (u v b c p z : ℝ) :=
  -b*u*(p-u)^2*Real.exp ((v-u)*z)-c*v*(p-v)^2

theorem firstStep : slopeStep (difference u v a b c A B C p) (cmp1 u v b c B C p) p := by
  intro t
  have e (s : ℝ) : Real.exp (-s*t) = Real.exp ((p-s)*t) * Real.exp (-p*t) := by
    rw [← Real.exp_add]; congr 1; ring
  have l := (((expRate (-u) t).const_mul b).const_add a).add ((expRate (-v) t).const_mul c)
  have r := ((((hasDerivAt_id' t).const_mul C).const_add B).mul (expRate (-p) t)).const_sub A
  convert l.sub r using 1
  unfold cmp1
  rw [e u,e v]
  ring

theorem secondStep : slopeStep (cmp1 u v b c B C p) (cmp2 u v b c C p) 0 := by
  intro t
  have l := ((expRate (p-u) t).const_mul (-b*u)).sub ((expRate (p-v) t).const_mul (c*v))
  have r := (((hasDerivAt_id' t).const_mul C).const_add B).const_mul p
  convert (l.add_const C).sub r using 1
  simp only [cmp2,neg_zero,zero_mul,Real.exp_zero]
  ring

theorem thirdStep : slopeStep (cmp2 u v b c C p) (cmp3 u v b c p) (v-p) := by
  intro t
  have l := ((expRate (p-u) t).const_mul (-b*u*(p-u))).sub
    ((expRate (p-v) t).const_mul (c*v*(p-v)))
  convert l.sub_const (p*C) using 1
  have e : Real.exp ((p-u)*t) = Real.exp ((v-u)*t)*Real.exp ((p-v)*t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show -(v-p) = p-v by ring,e]
  unfold cmp3
  ring


theorem cmp2_no_peak (hu : 0 < u) (huv : u < v) (hb : b < 0)
    (hp : 0 < p) (hC : 0 < C) (hxy : x < y) (hyz : y < z)
    (hx : cmp2 u v b c C p x ≤ 0) (hy : 0 ≤ cmp2 u v b c C p y)
    (hz : cmp2 u v b c C p z ≤ 0) : False := by
  obtain ⟨l,hl,hl0⟩ := thirdStep.up hxy (hx.trans hy)
  obtain ⟨r,hr,hr0⟩ := thirdStep.down hyz (hz.trans hy)
  have hlt := hl.2.trans hr.1
  by_cases h : p = u
  · subst p
    have hv := hu.trans huv
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr huv.ne)
    have he : c*v*(u-v)^2 = 0 := by
      simp only [cmp3,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
        zero_mul] at hl0 hr0
      linarith only [hl0,hr0]
    have hc : c = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hsq.ne')).resolve_right hv.ne'
    rw [hc] at hy
    simp only [cmp2,sub_self,mul_zero,zero_mul,sub_zero] at hy
    linarith only [hy,mul_pos hu hC]
  · have ht := mul_pos (mul_pos (neg_pos.mpr hb) hu)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    have hm := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (sub_pos.mpr huv))) ht
    unfold cmp3 at hl0 hr0
    linarith only [hl0,hr0,hm]

theorem no_five {t₀ t₁ t₂ t₃ t₄ : ℝ} (hu : 0 < u) (huv : u < v)
    (hb : b < 0) (hp : 0 < p) (hC : 0 < C)
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄)
    (h0 : difference u v a b c A B C p t₀ ≤ 0)
    (h1 : 0 ≤ difference u v a b c A B C p t₁)
    (h2 : difference u v a b c A B C p t₂ ≤ 0)
    (h3 : 0 ≤ difference u v a b c A B C p t₃)
    (h4 : difference u v a b c A B C p t₄ ≤ 0) : False := by
  obtain ⟨x,hx,hx0⟩ := firstStep.up h01 (h0.trans h1)
  obtain ⟨y,hy,hy0⟩ := firstStep.down h12 (h2.trans h1)
  obtain ⟨z,hz,hz0⟩ := firstStep.up h23 (h2.trans h3)
  obtain ⟨w,hw,hw0⟩ := firstStep.down h34 (h4.trans h3)
  obtain ⟨l,hl,hl0⟩ := secondStep.down (hx.2.trans hy.1) (hy0.trans hx0)
  obtain ⟨m,hm,hm0⟩ := secondStep.up (hy.2.trans hz.1) (hy0.trans hz0)
  obtain ⟨r,hr,hr0⟩ := secondStep.down (hz.2.trans hw.1) (hw0.trans hz0)
  exact cmp2_no_peak hu huv hb hp hC (hl.2.trans hm.1) (hm.2.trans hr.1) hl0 hm0 hr0

def residual (A B C p z : ℝ) := dataKernel z - limitPlane A B C p z

/-- A five-site witness for a comparison against all two-time estimators. -/
structure Contacts (A B C p E l t r s : ℝ) : Prop where
  hp : 0 < p
  hC : 0 < C
  hE : E ≤ 0.0013
  hl : 0 < l
  lt : l < t
  tr : t < r
  rs : r < s
  at0 : residual A B C p 0 ≤ -E
  at1 : E ≤ residual A B C p l
  at2 : residual A B C p t ≤ -E
  at3 : E ≤ residual A B C p r
  at4 : residual A B C p s ≤ -E

theorem Contacts.impossible {l t r s : ℝ} (h : Contacts A B C p E l t r s)
    (hu : 0 < u) (huv : u < v) : ¬achievable (1/2) u v E := by
  intro he
  obtain ⟨a,b,c,H⟩ := (affine Half.unit.1 hu (hu.trans huv)).mp he
  have hb := slow_negative hu huv h.hE H
  have lo (x : ℝ) (hx : 0 ≤ x) (hx' : E ≤ residual A B C p x) :
      0 ≤ difference u v a b c A B C p x := by
    unfold difference
    unfold residual at hx'
    linarith only [hx',(abs_le.mp (in_z H x hx)).2]
  have hi (x : ℝ) (hx : 0 ≤ x) (hx' : residual A B C p x ≤ -E) :
      difference u v a b c A B C p x ≤ 0 := by
    unfold difference
    unfold residual at hx'
    linarith only [hx',(abs_le.mp (in_z H x hx)).1]
  have ht := h.hl.trans h.lt
  have hr := ht.trans h.tr
  exact no_five hu huv hb h.hp h.hC h.hl h.lt h.tr h.rs (hi 0 le_rfl h.at0)
    (lo _ h.hl.le h.at1) (hi _ ht.le h.at2) (lo _ hr.le h.at3)
    (hi _ (hr.trans h.rs).le h.at4)

end PulseThermal.Free

