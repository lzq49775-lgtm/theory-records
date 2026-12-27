import Swing.Network

/-! Finite measurements vanishing at a slow mode cannot recover a linear
functional with a positive limit there to relative accuracy below one.
The proof preserves the measurements exactly with positive spectra. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing

variable {ι : Type}

def vanishes (A : ℝ → Net) :=
  ∀ f : Obs, Tendsto (fun x => response (A x) f) (𝓝 1) (𝓝 0)

theorem vanishes.add {A B : ℝ → Net} (h : vanishes A) (k : vanishes B) :
    vanishes (fun x => A x ++ B x) := by
  intro f
  simpa only [response_append,zero_add] using (h f).add (k f)

theorem vanishes.scaled {c : ℝ → ℝ} (h : Tendsto c (𝓝 1) (𝓝 0)) (L : Net) :
    vanishes (fun x => scale (c x) L) := by
  intro f
  have hl : Tendsto (fun x => max (c x) 0) (𝓝 1) (𝓝 0) := by
    simpa only [max_self] using h.max (tendsto_const_nhds (x := (0:ℝ)))
  simpa only [response_scale,zero_mul] using hl.mul_const (response L f)

/-- Two vanishing corrections reproduce a unit branch, exactly on F.
The weights of the corrections may depend on the site x. -/
theorem correctors (f : ι → Obs) (hf : ∀ i, Tendsto (f i) (𝓝 1) (𝓝 0))
    (F : Finset ι) : ∃ A B : ℝ → Net, vanishes A ∧ vanishes B ∧
      ∀ x ∈ OpenUnit, ∀ i ∈ F, response (A x) (f i) - response (B x) (f i) = f i x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h : vanishes (fun _ => []) := fun _ => by simp
    exact ⟨_,_,h,h,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨A,B,hA,hB,he⟩ := ih
    let u : ℝ → ℝ := fun x => f i x - (response (A x) (f i) - response (B x) (f i))
    by_cases hz : ∀ x ∈ OpenUnit, u x = 0
    · refine ⟨A,B,hA,hB,?_⟩
      intro x hx j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (sub_eq_zero.mp (hz x hx)).symm
      · exact he x hx j hj
    push_neg at hz
    obtain ⟨p,hp,hne⟩ := hz
    let C := single p 1 hp zero_le_one ++ B p
    let D := A p
    let c := fun x => u x / u p
    have lim : Tendsto c (𝓝 1) (𝓝 0) := by
      simpa only [c,u,sub_zero,zero_div] using
        ((hf i).sub ((hA (f i)).sub (hB (f i)))).div_const (u p)
    have ln : Tendsto (fun x => -c x) (𝓝 1) (𝓝 0) := by
      simpa only [neg_zero] using lim.neg
    let A' := fun x => A x ++ scale (c x) C ++ scale (-c x) D
    let B' := fun x => B x ++ scale (c x) D ++ scale (-c x) C
    refine ⟨A',B',(hA.add (vanishes.scaled lim C)).add (vanishes.scaled ln D),
      (hB.add (vanishes.scaled lim D)).add (vanishes.scaled ln C),?_⟩
    intro x hx j hj
    have corr : response (A' x) (f j) - response (B' x) (f j) =
        response (A x) (f j) - response (B x) (f j) +
        c x * (f j p - (response (A p) (f j) - response (B p) (f j))) := by
      simp only [A',B',C,D,response_append,response_scale,response_single,one_mul]
      rcases le_total (c x) 0 with ha|ha
      · rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha)]
        ring
      · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
        ring
    rw [corr]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have hmul : c x * u p = u x := div_mul_cancel₀ _ hne
      unfold u at hmul
      rw [hmul]
      ring
    · simp only [he p hp j hj,he x hx j hj,sub_self,mul_zero,add_zero]

def view (f : ι → Obs) (L : Net) : ι → ℝ := fun i => response L (f i)

/-- Any prescribed factor can be exceeded at identical finite observations. -/
theorem separation [Fintype ι] (f : ι → Obs) (g : Obs)
    (hf : ∀ i, Tendsto (f i) (𝓝 1) (𝓝 0))
    (hg : ∀ x ∈ OpenUnit, 0 < g x) (hc : ContinuousAt g 1) (hp : 0 < g 1)
    (K : ℝ) :
    ∃ A B : Net, view f A = view f B ∧ 0 < response A g ∧ 0 < response B g ∧
      K * response A g < response B g := by
  obtain ⟨A,B,hA,hB,h⟩ := correctors f hf Finset.univ
  have hh : (1/2:ℝ) ∈ OpenUnit := by constructor <;> norm_num
  let base := single (1/2) 1 hh zero_le_one
  let Z := fun x : ℝ => scale (1-x) base
  have hv : vanishes Z := vanishes.scaled
    (by simpa only [sub_self] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)))) base
  have ev : ∀ᶠ x in 𝓝 (1:ℝ),
      K * response (A x ++ Z x) g < response (B x ++ Z x) g + g x :=
    Filter.Tendsto.eventually_lt (((hA.add hv) g).const_mul K)
      (((hB.add hv) g).add hc.tendsto) (by simpa using hp)
  have hi : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ OpenUnit :=
    ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨x,hx,hlt⟩ := (hi.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  have hpz : 0 < response (Z x) g := by
    simp only [Z,base,response_scale,response_single,one_mul]
    exact mul_pos (lt_of_lt_of_le (sub_pos.mpr hx.2) (le_max_left _ _)) (hg _ hh)
  have hpL (L : Net) : 0 < response (L ++ Z x) g := by
    rw [response_append]
    exact add_pos_of_nonneg_of_pos (response_nonneg L g fun _ hy => (hg _ hy).le) hpz
  refine ⟨A x ++ Z x,B x ++ Z x ++ single x 1 hx zero_le_one,?_,hpL _,?_,?_⟩
  · funext i
    simp only [view,response_append,response_single,one_mul]
    linarith only [h x hx i (Finset.mem_univ _)]
  · rw [response_append,response_single,one_mul]
    exact add_pos (hpL _) (hg _ hx)
  · rwa [response_append (B x ++ Z x),response_single,one_mul]

theorem exact_floor [Fintype ι] {f : ι → Obs} {g : Obs}
    (hf : ∀ i, Tendsto (f i) (𝓝 1) (𝓝 0))
    (hg : ∀ x ∈ OpenUnit, 0 < g x) (hc : ContinuousAt g 1) (hp : 0 < g 1)
    {r : ℝ} {E : (ι → ℝ) → ℝ}
    (hs : ∀ L, 0 < response L g → |E (view f L) - response L g| ≤ r * response L g) :
    1 ≤ r := by
  by_contra! hlt
  obtain ⟨A,B,s,ha,hb,h⟩ := separation f g hf hg hc hp ((1+r)/(1-r))
  rw [div_mul_eq_mul_div,(div_lt_iff₀ (sub_pos.mpr hlt))] at h
  have h₁ := (abs_le.mp (hs A ha)).2
  have h₂ := (abs_le.mp (hs B hb)).1
  rw [s] at h₁
  linarith only [h,h₁,h₂]

theorem step_limit (s : ℝ) : Tendsto (step s) (𝓝 1) (𝓝 0) := by
  have h : ContinuousAt (step s) 1 :=
    continuousAt_const.sub ((continuousAt_id.pow 20).rpow_const (Or.inl (by norm_num)))
  simpa [step] using h.tendsto

theorem high_cont {d : ℝ} (hd : d ∈ OpenUnit) : ContinuousAt (high d) 1 :=
  (continuous_kernel hd.1).continuousAt.comp (continuousAt_id.pow 20)

theorem peak_unbounded [Fintype ι] (times : ι → ℝ) {d : ℝ} (hd : d ∈ OpenUnit) (K : ℝ) :
    ∃ A B : Net, view (fun i => step (times i)) A = view (fun i => step (times i)) B ∧
      0 < response A (high d) ∧ 0 < response B (high d) ∧
      K * response A (high d) < response B (high d) := by
  apply separation _ _ (fun i => step_limit _) (fun y hy => (kernel_bounds hd (period hy)).1)
    (high_cont hd)
  simpa [high] using hd.1

theorem peak_floor [Fintype ι] (times : ι → ℝ) {d r : ℝ} (hd : d ∈ OpenUnit)
    (E : (ι → ℝ) → ℝ)
    (hs : ∀ L, 0 < response L (high d) →
        |E (view (fun i => step (times i)) L) - response L (high d)| ≤
          r * response L (high d)) : 1 ≤ r := by
  exact exact_floor (fun _ => step_limit _) (fun _ hy => (kernel_bounds hd (period hy)).1)
    (high_cont hd) (by simpa [high] using hd.1) hs

end PulseThermal.Swing
