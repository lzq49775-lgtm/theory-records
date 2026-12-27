import Weights

/-!
Necessity on the polynomial side. An algebraic boundary pulse isolates one
violated price inequality. Continuity moves all entries into the open domain.
No zero driving force, zero conductance or infinite conductance is needed
for any final witness.
-/
noncomputable section
namespace AMTD
open Filter
open scoped Topology

def Input.Closed (i : Input) : Prop := 0 ≤ i.r ∧ i.r ≤ 1 ∧ 0 ≤ i.a

def pulse (p q b : ℝ) (i : Input) (t : List Input) :=
  Input.mk 1 0 p :: Input.mk 1 0 q :: {i with r := b, a := 1} :: t

def dormant (ps : List ℝ) := ps.map (fun p => Input.mk 0 0 p)

theorem dormant_data (ps : List ℝ) :
    (dormant ps).map Input.p = ps ∧
    (∀ i ∈ dormant ps, i.Closed) ∧ jets (dormant ps) = ⟨0,0,0⟩ := by
  induction ps with
  | nil => simp [dormant,jets]
  | cons p ps ih =>
    obtain ⟨hm,hc,hj⟩ := ih
    change (Input.mk 0 0 p :: dormant ps).map Input.p = _ ∧
      (∀ i ∈ Input.mk 0 0 p :: dormant ps, i.Closed) ∧
      jets (Input.mk 0 0 p :: dormant ps) = _
    rw [List.map_cons,List.forall_mem_cons,jets,hm,hj]
    exact ⟨rfl,⟨by norm_num [Input.Closed],hc⟩,by simp [advance]⟩

/-- The initial fraction b = 0 selects q-p and b = 1 selects r-p. -/
theorem pulse_eq (p q r b : ℝ) (t : List ℝ) :
    jets (pulse p q b ⟨0,0,r⟩ (dormant t)) = ⟨0,0,r*b+q*(1-b)-p⟩ := by
  simp only [pulse,jets,(dormant_data t).2.2,advance]
  congr 1 <;> ring

def BoundaryWitness (ps : List ℝ) : Prop := ∃ l : List Input,
  l.map Input.p = ps ∧ (∀ i ∈ l, i.Closed) ∧
  (jets l).X = 0 ∧ (jets l).Y = 0 ∧ (jets l).Z < 0

theorem pulse_bad {p q r b : ℝ} (t : List ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hlt : r*b+q*(1-b) < p) :
    BoundaryWitness (p::q::r::t) := by
  obtain ⟨hm,hc,_⟩ := dormant_data t
  refine ⟨pulse p q b ⟨0,0,r⟩ (dormant t),?_,?_,?_⟩
  · simp only [pulse,List.map_cons,hm]
  · simp only [pulse,List.forall_mem_cons]
    exact ⟨by norm_num [Input.Closed],by norm_num [Input.Closed],
      ⟨hb,hb',zero_le_one⟩,hc⟩
  · rw [pulse_eq]
    exact ⟨rfl,rfl,sub_neg.mpr hlt⟩

theorem preserve_bad (p : ℝ) {ps : List ℝ} (hw : BoundaryWitness ps) :
    BoundaryWitness (p::ps) := by
  obtain ⟨l,hm,hc,hx,hy,hz⟩ := hw
  refine ⟨Input.mk 0 0 p :: l,by simp [hm],List.forall_mem_cons.mpr
    ⟨by norm_num [Input.Closed],hc⟩,?_⟩
  simp [jets,advance,hx,hy,hz]

theorem boundary_bad {ps : List ℝ} (h : ¬ Allowed ps) : BoundaryWitness ps := by
  induction ps with
  | nil => simp [Allowed] at h
  | cons p ps ih =>
    by_cases ht : Allowed ps
    · have hn : ¬ (2 ≤ ps.length → p ≤ cap ps) := fun hh => h ⟨ht,hh⟩
      match ps with
      | [] => simp at hn
      | [_] => simp at hn
      | [q,r] =>
        have hl : min q r < p := lt_of_not_ge (fun hp => hn (fun _ => hp))
        rcases min_lt_iff.mp hl with hq | hr
        · exact pulse_bad (b:=0) [] le_rfl zero_le_one (by simpa)
        · exact pulse_bad (b:=1) [] zero_le_one le_rfl (by simpa)
      | q :: r :: k :: l =>
        have hl : q < p := by simpa [cap] using hn
        exact pulse_bad (b:=0) (k::l) le_rfl zero_le_one (by simpa)
    · exact preserve_bad p (ih ht)

def perturb (e : ℝ) (i : Input) : Input :=
  ⟨(1-e)*i.r + e/2, i.a+e, i.p⟩

theorem perturb_valid {i : Input} (hi : i.Closed) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    (perturb e i).Valid := by
  obtain ⟨hr,hb,ha⟩ := hi
  have h : 0 < 1-e := sub_pos.mpr he'
  simp only [perturb,Input.Valid]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left hb h.le,he],by positivity⟩

theorem perturb_cont (l : List Input) :
    ContinuousAt (fun e => (jets (l.map (perturb e))).X) 0 ∧
    ContinuousAt (fun e => (jets (l.map (perturb e))).Y) 0 ∧
    ContinuousAt (fun e => (jets (l.map (perturb e))).Z) 0 := by
  induction l with
  | nil => exact ⟨continuousAt_const,continuousAt_const,continuousAt_const⟩
  | cons i t ih =>
    obtain ⟨hx,hy,hz⟩ := ih
    simp only [List.map_cons,jets,advance,perturb]
    repeat' apply And.intro
    all_goals fun_prop

theorem interior_bad {ps : List ℝ} (h : ¬ Allowed ps) :
    ∃ l : List Input, l.map Input.p = ps ∧ (∀ i ∈ l, i.Valid) ∧ (jets l).Z < 0 := by
  obtain ⟨l,hm,hc,_,_,hz⟩ := boundary_bad h
  have hid : perturb 0 = id := by
    funext i
    simp [perturb]
  have h0 : (jets (l.map (perturb 0))).Z < 0 := by simpa [hid]
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), (jets (l.map (perturb e))).Z < 0 ∧ e < 1 :=
    (((perturb_cont l).2.2.eventually (gt_mem_nhds h0)).and
      (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,⟨hn,he'⟩,he⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨l.map (perturb e),?_,?_,hn⟩
  · rw [List.map_map]
    exact hm
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact perturb_valid (hc j hj) he he'

end AMTD
