import Weights
import Curvature
import Mathlib.Analysis.Convex.Deriv

/-!
The input recurrence computes actual second derivatives of HeatSplit.run.
All temperatures and hardware parameters are held fixed as w varies.
-/
noncomputable section
namespace AMTD
open HeatSplit Curvature Set Filter
open scoped Topology

def T (l : List Stage) (w : ℝ) := (run l w).t
def V (l : List Stage) (w : ℝ) := (run l w).V

theorem T_nil : T [] = fun _ => 0 := rfl
theorem V_nil : V [] = fun _ => 0 := rfl

def Good : List Stage → ℝ → Prop
  | [], w => 0 < w
  | s :: l, w => Good l w ∧ 0 < s.d ∧ T l w < s.H ∧ frac s w < 1

variable {l : List Stage} {w : ℝ}

theorem hw_hd (hg : Good l w) : 0 < w ∧ ∀ s ∈ l, 0 < s.d := by
  induction l with
  | nil => exact ⟨hg, by simp⟩
  | cons s l ih =>
    obtain ⟨hl,hd,_⟩ := hg
    exact ⟨(ih hl).1,List.forall_mem_cons.mpr ⟨hd,(ih hl).2⟩⟩

theorem marginal (hg : Good l w) :
    HasDerivAt (V l) ((run l w).C/2) w :=
  (branch_deriv l (hw_hd hg).1 (hw_hd hg).2).2

theorem T_cons (s : Stage) (t : List Stage) :
    T (s::t) = outlet s.H (T t) (amtd s.d) := by
  funext x
  simp only [T,run,step,frac,outlet,amtd]

theorem V_cons (s : Stage) (t : List Stage) :
    V (s::t) = fun x => V t x + s.price*(weighted (T (s::t)) x - weighted (T t) x) := by
  funext x
  simp only [T,V,run,step,weighted]
  ring

/-- Twice differentiable cumulative duty, using Curvature.Regular. -/
theorem regular_weighted {f : ℝ → ℝ} (h : Regular f w) : Regular (weighted f) w := by
  have he : deriv (weighted f) =ᶠ[𝓝 w] fun x => f x + x * deriv f x := by
    filter_upwards [h.1] with x hx
    simpa only [weighted, one_mul] using ((hasDerivAt_id' x).mul hx.hasDerivAt).deriv
  constructor
  · filter_upwards [h.1] with x hx
    exact ((hasDerivAt_id' x).mul hx.hasDerivAt).differentiableAt
  · exact ((h.1.self_of_nhds.hasDerivAt.add ((hasDerivAt_id' w).mul
      h.2.hasDerivAt)).congr_of_eventuallyEq he).differentiableAt

theorem regular_update {f g t : ℝ → ℝ} (p : ℝ)
    (hf : Regular f w) (hg : Regular g w) (ht : Regular t w) :
    Regular (fun x => f x + p*(g x - t x)) w ∧
    deriv (deriv (fun x => f x + p*(g x - t x))) w =
      deriv (deriv f) w + p*(deriv (deriv g) w - deriv (deriv t) w) := by
  have he : deriv (fun x => f x + p*(g x - t x)) =ᶠ[𝓝 w]
      fun x => deriv f x + p*(deriv g x - deriv t x) := by
    filter_upwards [hf.1,hg.1,ht.1] with x hx hy hz
    exact (hx.hasDerivAt.add ((hy.hasDerivAt.sub hz.hasDerivAt).const_mul p)).deriv
  have h2 := (hf.2.hasDerivAt.add ((hg.2.hasDerivAt.sub
    ht.2.hasDerivAt).const_mul p)).congr_of_eventuallyEq he
  refine ⟨⟨?_,h2.differentiableAt⟩,h2.deriv⟩
  filter_upwards [hf.1,hg.1,ht.1] with x hx hy hz
  exact (hx.hasDerivAt.add ((hy.hasDerivAt.sub hz.hasDerivAt).const_mul p)).differentiableAt

def eta (r : ℝ) := r * (1-r/2)

theorem eta_pos {r : ℝ} (hr : 0 < r) (hb : r < 1) : 0 < eta r :=
  mul_pos hr (by linarith)

theorem eta_deriv {d : ℝ} (hd : 0 < d) (hw : 0 < w) :
    -w * deriv (amtd d) w = eta (amtd d w) := by
  have hn : 0 < 1 + d*w := by positivity
  have hr := (hasDerivAt_const w (2 : ℝ)).div
    (((hasDerivAt_id' w).const_mul d).const_add 1) hn.ne'
  unfold amtd eta
  rw [hr.deriv]
  field_simp
  ring

def inputs : List Stage → ℝ → List Input
  | [], _ => []
  | s :: t, x => ⟨frac s x, eta (frac s x) * (s.H - T t x), s.price⟩ :: inputs t x

theorem input_prices (t : List Stage) (x : ℝ) :
    (inputs t x).map Input.p = t.map Stage.price := by
  induction t <;> simp_all [inputs]

theorem valid_inputs (hg : Good l w) : ∀ i ∈ inputs l w, i.Valid := by
  induction l with
  | nil => simp [inputs]
  | cons s l ih =>
    obtain ⟨hl,hd,hH,hb⟩ := hg
    have hw := (hw_hd hl).1
    have hr : 0 < frac s w := by unfold frac; positivity
    rw [inputs,List.forall_mem_cons]
    exact ⟨⟨hr,hb,mul_pos (eta_pos hr hb) (sub_pos.mpr hH)⟩,ih hl⟩

theorem T_signs (hg : Good l w) :
    Regular (T l) w ∧ deriv (T l) w ≤ 0 ∧ curvature (T l) w ≤ 0 := by
  induction l with
  | nil =>
    have h : Regular (T []) w := by simp [Regular,T_nil,differentiableAt_const]
    rw [product_rule h]
    exact ⟨h,by simp [T_nil],by simp [T_nil]⟩
  | cons s l ih =>
    obtain ⟨hl,hd,hH,hb⟩ := hg
    obtain ⟨ht,ht',ht''⟩ := ih hl
    have hw := (hw_hd hl).1
    obtain ⟨hr,hr',_,hf⟩ := amtd_curvature hd hw
    obtain ⟨hu,hu',_,hu''⟩ := stage s.H ht hr hw hH hb ht' ht'' hr' hf
    rw [T_cons]
    exact ⟨hu,hu'.le,hu''.le⟩

theorem T_first (s : Stage) (hg : Good (s::l) w) :
    deriv (T (s::l)) w =
      (1-amtd s.d w)*deriv (T l) w + deriv (amtd s.d) w*(s.H - T l w) := by
  obtain ⟨hl,hd,_⟩ := hg
  have ht := (T_signs hl).1.1.self_of_nhds.hasDerivAt
  have hr := (amtd_curvature hd (hw_hd hl).1).1.1.self_of_nhds.hasDerivAt
  rw [T_cons]
  change deriv (fun x => T l x + amtd s.d x * (s.H - T l x)) w = _
  rw [(ht.add (hr.mul (HasDerivAt.const_sub s.H ht))).deriv]
  ring

/-- The bridge includes regularity. Consequently the second derivative below
is never a default value supplied by deriv at a nondifferentiable point. -/
theorem jet_identity (hg : Good l w) :
    Regular (V l) w ∧
    (jets (inputs l w)).X = -w * deriv (T l) w ∧
    (jets (inputs l w)).Y = -w * curvature (T l) w ∧
    (jets (inputs l w)).Z = -w * deriv (deriv (V l)) w := by
  induction l with
  | nil =>
    have ht := (T_signs hg).1
    rw [product_rule ht]
    simp [V_nil,T_nil,Regular,differentiableAt_const,inputs,jets]
  | cons s l ih =>
    obtain ⟨hl,hd,hH,hb⟩ := hg
    have hg : Good (s::l) w := ⟨hl,hd,hH,hb⟩
    have hw := (hw_hd hl).1
    obtain ⟨hv,hx,hy,hz⟩ := ih hl
    obtain ⟨ht,ht',ht''⟩ := T_signs hl
    obtain ⟨hr,hr',hF,hf⟩ := amtd_curvature hd hw
    have hcurv : curvature (T (s::l)) w =
        (1-amtd s.d w)*curvature (T l) w -
        2*w*deriv (amtd s.d) w*deriv (T l) w + curvature (amtd s.d) w*(s.H-T l w) := by
      rw [T_cons]
      exact (stage s.H ht hr hw hH hb ht' ht'' hr' hf).2.2.1
    have he := eta_deriv hd hw
    have H : 2 * (-w * deriv (amtd s.d) w) = amtd s.d w * (2 - amtd s.d w) := by
      rw [he,eta]
      ring
    have hy' : (jets (inputs (s::l) w)).Y = -w * curvature (T (s::l)) w := by
      rw [hcurv,hF,inputs,jets]
      simp only [advance,hy,hx]
      change (1-amtd s.d w)*(-w*curvature (T l) w) +
        amtd s.d w*(2-amtd s.d w)*(-w*deriv (T l) w) +
        amtd s.d w*(eta (amtd s.d w)*(s.H-T l w)) = _
      rw [← H,← he]
      ring
    obtain ⟨hreg,hupdate⟩ := regular_update s.price hv
      (regular_weighted (T_signs hg).1) (regular_weighted ht)
    refine ⟨by rw [V_cons]; exact hreg,?_,hy',?_⟩
    · rw [T_first s hg,inputs,jets]
      simp only [advance,hx]
      change (1-amtd s.d w)*(-w*deriv (T l) w) + eta (amtd s.d w)*(s.H-T l w) = _
      rw [← he]
      ring
    · change (jets (inputs l w)).Z + s.price *
        ((jets (inputs (s::l) w)).Y - (jets (inputs l w)).Y) = _
      rw [hy',hy,hz,V_cons,hupdate]
      unfold curvature
      ring

theorem negative_second (hg : Good l w) (hne : l ≠ [])
    (hp : Positive (l.map Stage.price)) (ho : Allowed (l.map Stage.price)) :
    deriv (deriv (V l)) w < 0 := by
  rw [← input_prices l w] at hp ho
  have hn : inputs l w ≠ [] := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons => simp [inputs]
  have h := price_positive (valid_inputs hg) hn hp ho
  rw [(jet_identity hg).2.2.2] at h
  by_contra! h'
  exact (not_le.mpr h) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw_hd hg).1.le) h')

theorem strict_concavity {D : Set ℝ} (hD : Convex ℝ D)
    (hg : ∀ x ∈ D, Good l x) (hne : l ≠ [])
    (hp : Positive (l.map Stage.price)) (ho : Allowed (l.map Stage.price)) :
    StrictConcaveOn ℝ D (V l) := by
  apply strictConcaveOn_of_deriv2_neg' hD
  · exact fun x hx => (marginal (hg x hx)).continuousAt.continuousWithinAt
  · exact fun x hx => negative_second (hg x hx) hne hp ho

end AMTD
