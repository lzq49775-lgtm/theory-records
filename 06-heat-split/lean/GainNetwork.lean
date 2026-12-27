import GainPairs

noncomputable section
namespace Gain
open HeatSplit Bridge Finset

variable {ι : Type*} [Fintype ι]

/-- A single supporting price can replace a transportation plan. -/
theorem aggregate (f q : ι → ℝ) (hf : ∑ i, f i = 0)
    (hz : ∀ i, f i = 0 → q i ≤ 0)
    (hp : ∀ i j, f i < 0 → 0 < f j → q j / f j ≤ q i / f i) :
    ∑ i, q i ≤ 0 := by
  classical
  let s := univ.filter (fun i => f i < 0)
  by_cases he : s.Nonempty
  · obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun i => q i/f i) he
    have hkn := (mem_filter.mp hk).2
    have hs : ∀ i, q i ≤ (q k/f k)*f i := by
      intro i
      rcases lt_trichotomy (f i) 0 with hi | hi | hi
      · exact (le_div_iff_of_neg hi).mp (hmin i (mem_filter.mpr ⟨mem_univ i,hi⟩))
      · simpa only [hi,mul_zero] using hz i hi
      · exact (div_le_iff₀ hi).mp (hp k i hkn hi)
    exact (sum_le_sum (fun i _ => hs i)).trans_eq (by rw [← mul_sum,hf,mul_zero])
  · have hn : ∀ i ∈ univ, 0 ≤ f i := by
      intro i hi
      exact le_of_not_gt (fun h => he ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
    exact sum_nonpos (fun i hi => hz i ((sum_eq_zero_iff_of_nonneg hn).mp hf i hi))

def total (l : ι → List Stage) (x : ι → ℝ) := ∑ i, heat (l i) (x i)

variable {l : ι → List Stage} {x y : ι → ℝ} {n c : ℝ}

structure Nominal (l : ι → List Stage) (x : ι → ℝ) (n c : ℝ) : Prop where
  n_min : 2 ≤ n
  c_pos : 0 < c
  pos : ∀ i, 0 < x i
  hot : ∀ i, Heating (l i) (x i)
  nonempty : ∀ i, 0 < (l i).length
  length : ∀ i, ((l i).length : ℝ) ≤ n
  equal : ∀ i, score (l i) (x i) = c

structure Compare (l : ι → List Stage) (x y : ι → ℝ) : Prop where
  same : ∑ i, y i = ∑ i, x i
  pos : ∀ i, 0 < y i
  hot : ∀ i, Heating (l i) (y i)

def Ordered (l : ι → List Stage) (x y : ι → ℝ) : Prop :=
  ∀ i j, y i < x i → x j < y j → marginal (l j) (y j) ≤ marginal (l i) (y i)

theorem total_pos [Nonempty ι] (h : Nominal l x n c) : 0 < total l x :=
  sum_pos (fun i _ => heat_pos (h.pos i) (h.hot i) (h.nonempty i)) univ_nonempty

/-- Lift any uniform receiver–donor estimate to the whole finite network. -/
theorem network_of_pairs (h : Nominal l x n c) (g : Compare l x y) {M : ℝ} (hM : 0 ≤ M)
    (hpairs : ∀ i j, y i < x i → x j < y j →
      sec c (l j) (x j) (y j)-sec c (l i) (y i) (x i) ≤
      M*(costHi c (l i) (y i) (x i)+costLo c (l j) (x j) (y j))) :
    total l y ≤ (1+M)*total l x := by
  let f := fun i => (y i-x i)*c
  let q := fun i => heat (l i) (y i)-(1+M)*heat (l i) (x i)
  have hf : ∑ i, f i = 0 := by
    dsimp [f]; rw [← sum_mul,sum_sub_distrib,g.same,sub_self,zero_mul]
  have hc := h.c_pos
  have hz : ∀ i, f i = 0 → q i ≤ 0 := by
    intro i hi
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hc.ne')
    dsimp [q]; rw [he]
    linarith only [mul_nonneg hM (heat_pos (h.pos i) (h.hot i) (h.nonempty i)).le]
  have hp : ∀ i j, f i < 0 → 0 < f j → q j / f j ≤ q i / f i := by
    intro i j hi hj
    have h1 : y i < x i := by
      by_contra! hbad
      exact (not_lt.mpr (mul_nonneg (sub_nonneg.mpr hbad) hc.le)) hi
    have h2 : x j < y j := by
      by_contra! hbad
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad) hc.le)) hj
    have h3 := hpairs i j h1 h2
    have h4 : q j / f j = sec c (l j) (x j) (y j)-M*costLo c (l j) (x j) (y j) := by
      dsimp [q,f,sec,costLo]; ring
    have h5 : q i / f i = sec c (l i) (y i) (x i)+M*costHi c (l i) (y i) (x i) := by
      dsimp [q,f,sec,costHi]
      rw [show y i-x i = -(x i-y i) by ring,neg_mul,div_neg_eq_neg_div]
      ring
    linarith only [h3,h4,h5]
  have hh := aggregate f q hf hz hp
  dsimp [q] at hh
  rw [sum_sub_distrib, ← mul_sum] at hh
  exact sub_nonpos.mp hh

theorem network (h : Nominal l x n c) (g : Compare l x y) {M : ℝ} (hM : 0 ≤ M)
    (hcase : M = anyBound n ∨ (M = innerBound n ∧ Ordered l x y) ∨ (M = 0 ∧ n = 2)) :
    total l y ≤ (1+M)*total l x := by
  apply network_of_pairs h g hM
  intro i j h1 h2
  obtain ⟨hA,hB,hC⟩ := physical_pairs h.n_min h.c_pos
    (h.pos j) h2 (h.hot j) (g.hot j) (h.nonempty j) (h.length j) (h.equal j)
    (g.pos i) h1 (g.hot i) (h.hot i) (h.nonempty i) (h.length i) (h.equal i)
  rcases hcase with hcase | ⟨hcase,ho⟩ | ⟨hcase,hn⟩
  · rw [hcase]; exact hA
  · rw [hcase]; exact hB (ho i j h1 h2)
  · rw [hcase,zero_mul]; exact hC hn

/-- Unrestricted comparison including extra constraints at the endpoints. -/
theorem finite_gain [Nonempty ι] (h : Nominal l x n c) (g : Compare l x y) :
    (total l y-total l x)/total l x ≤ anyBound n := by
  rw [div_le_iff₀ (total_pos h)]
  linarith only [network h g (any_spec h.n_min).1.le (.inl rfl)]

/-- Order at the comparison point suffices, even under additional constraints. -/
theorem finite_inner [Nonempty ι] (h : Nominal l x n c) (g : Compare l x y)
    (ho : Ordered l x y) :
    (total l y-total l x)/total l x ≤ innerBound n := by
  rw [div_le_iff₀ (total_pos h)]
  linarith only [network h g (inner_spec h.n_min).1.le (.inr (.inl ⟨rfl,ho⟩))]

/-- Includes all one-stage networks by choosing the length cap 2. -/
theorem short_network (h : Nominal l x 2 c) (g : Compare l x y) : total l y ≤ total l x := by
  simpa using network h g le_rfl (.inr (.inr ⟨rfl,rfl⟩))

/-- The bound passes to the supremum on every nonempty comparison set. -/
theorem supremum_gain [Nonempty ι] (h : Nominal l x n c) {D : Set (ι → ℝ)}
    (hd : D.Nonempty) (hg : ∀ y ∈ D, Compare l x y) :
    (sSup (total l '' D)-total l x)/total l x ≤ anyBound n := by
  have hu : sSup (total l '' D) ≤ (1+anyBound n)*total l x := by
    apply csSup_le (hd.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact network h (hg y hy) (any_spec h.n_min).1.le (.inl rfl)
  rw [div_le_iff₀ (total_pos h)]
  linarith only [hu]

end Gain
