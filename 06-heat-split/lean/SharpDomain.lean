import ThreeNetwork
import GainOptimum

/-! Physical network classes. The constants of the sharp inequality
appear only in the proofs and never in the definitions of these sets. -/
noncomputable section
namespace Sharp
open HeatSplit Gain Three

/-- One fixed strict AMTD network with an equal-published-score split.
No optimality, sign of the score, or gain bound is postulated. -/
structure Initial (ι : Type) where
  b : ι → List Tube
  X : ι → ℝ
  c : ℝ
  lengths : ∀ i, 0 < (b i).length ∧ (b i).length ≤ 3
  start : ∀ i, feasible (b i) (X i)
  equal : ∀ i, score (model b i) (X i) = c

variable {ι : Type} [Fintype ι] [Nonempty ι] {q y a m : ℝ}

def value (s : Initial ι) (Y : ι → ℝ) :=
  (total (model s.b) Y-total (model s.b) s.X)/total (model s.b) s.X

/-- Relative gain using the supremum of total duty for this fixed
equipment. No assumption of attainment on an open set. -/
def best (s : Initial ι) :=
  (sSup (total (model s.b) '' domain s.b s.X)-total (model s.b) s.X)/
    total (model s.b) s.X

def gains : Set ℝ :=
  {g | ∃ (I : Type) (fi : Fintype I) (_ : Nonempty I) (s : Initial I) (Y : I → ℝ),
    Y ∈ @domain I fi s.b s.X ∧ @value I fi s Y = g}

def bestGains : Set ℝ :=
  {g | ∃ (I : Type) (fi : Fintype I) (_ : Nonempty I) (s : Initial I), @best I fi s = g}

/-- A smaller class of endpoint gains. Two three-stage trains,
one unit transferred from true to false, common score one,
strict approaches throughout the transfer and beyond. -/
def twoGains : Set ℝ :=
  {g | ∃ (s : Initial Bool) (Y : Bool → ℝ),
    (∀ i, (s.b i).length = 3) ∧ s.c = 1 ∧
    s.X true - Y true = 1 ∧ Y false - s.X false = 1 ∧
    (∀ i w, min (s.X i) (Y i) ≤ w → feasible (s.b i) w) ∧
    Y ∈ domain s.b s.X ∧ value s Y = g}

theorem nominal (s : Initial ι) : Nominal (model s.b) s.X 3 s.c := by
  exact balanced (by norm_num) s.start (fun i => (s.lengths i).1)
    (fun i => by exact_mod_cast (s.lengths i).2) s.equal

omit [Nonempty ι] in
theorem inhabited_domain (s : Initial ι) : s.X ∈ domain s.b s.X :=
  ⟨rfl,s.start⟩

theorem two_subset : twoGains ⊆ gains := by
  rintro g ⟨s,Y,_,_,_,_,_,hf,hg⟩
  exact ⟨Bool,inferInstance,inferInstance,s,Y,hf,hg⟩

theorem bound (h : Exact q y a m) : a ∈ upperBounds gains := by
  rintro g ⟨I,fi,ne,s,Y,hf,rfl⟩
  exact physical_gain h (nominal s) (admissible hf)

theorem best_bound (h : Exact q y a m) : a ∈ upperBounds bestGains := by
  rintro g ⟨I,fi,ne,s,rfl⟩
  exact physical_supremum h (nominal s) ⟨s.X,inhabited_domain s⟩ (fun _ hf => admissible hf)

theorem below_best (s : Initial ι) {Y : ι → ℝ} (hf : Y ∈ domain s.b s.X) :
    value s Y ≤ best s := by
  obtain ⟨_,_,a',_,h,_⟩ := Three.existence
  have h0 := nominal s
  have hb : BddAbove (total (model s.b) '' domain s.b s.X) := by
    refine ⟨(1+a')*total (model s.b) s.X,?_⟩
    rintro _ ⟨Z,hZ,rfl⟩
    exact physical_total h h0 (admissible hZ)
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (le_csSup hb ⟨Y,hf,rfl⟩) _) (total_pos h0).le

theorem dominates {g : ℝ} (hg : g ∈ gains) : ∃ G ∈ bestGains, g ≤ G := by
  obtain ⟨I,fi,ne,s,Y,hf,rfl⟩ := hg
  exact ⟨best s,⟨I,fi,ne,s,rfl⟩,below_best s hf⟩

end Sharp
