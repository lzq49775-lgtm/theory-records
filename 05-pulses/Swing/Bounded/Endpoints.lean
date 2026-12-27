import Swing.Bounded.Upper

/-! At one half-cycle the drift uncertainty can be absorbed exactly
into the endpoint resolution. At every positive even length the trend
costs nothing, whatever its allowed magnitude. -/
noncomputable section
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {d M L r : ℝ} {A : Net} {t : ℕ → ℝ} {F : Thermo.Est n}

theorem forget (hM : 0 ≤ M) (hf : safe n d M L r F) : Thermo.guard n d L r 0 F := by
  rintro A ha he t ⟨c,h⟩
  rw [add_zero]
  exact hf A ha he t ⟨c,0,by simpa using hM,by simpa only [zero_mul,add_zero] using h⟩

theorem even_optimal (hn : 0 < n) (he : Even n) (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    solves n d M L (Thermo.radius n d L) (Thermo.affine n d (Thermo.radius n d L) 0) := by
  have h := add_pos_of_pos_of_nonneg hL hd
  refine ⟨?_,fun r E hE => (Thermo.optimal hn hd hL.le h).2 r E (forget hM hE)⟩
  rintro A ha hl t ⟨c,m,_,hc⟩
  exact (Drift.even_optimal hn he hd hL.le h).1 A ha hl t ⟨c,m,hc⟩

theorem clip (hd : 0 ≤ d) (hM : 0 ≤ M) {x : ℝ} (hx : |x| ≤ 2*d+M) :
    ∃ m, |m| ≤ M ∧ |x-m| ≤ 2*d := by
  obtain ⟨hu,hv⟩ := abs_le.mp hx
  by_cases h : M ≤ x
  · refine ⟨M,(abs_of_nonneg hM).le,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  by_cases h' : x ≤ -M
  · refine ⟨-M,by rw [abs_neg,abs_of_nonneg hM],abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  exact ⟨x,abs_le.mpr ⟨(not_le.mp h').le,(not_le.mp h).le⟩,
    by rw [sub_self,abs_zero]; positivity⟩

theorem first_record (hd : 0 ≤ d) (hM : 0 ≤ M) :
    sees 1 d M A t ↔ Thermo.sees 1 (d+M/2) A t := by
  constructor
  · rintro ⟨c,m,hm,h⟩
    obtain ⟨h0,h1⟩ := abs_le.mp hm
    refine ⟨c+m/2,?_⟩
    intro k hk
    obtain ⟨hu,hv⟩ := abs_le.mp (h k hk)
    have hcases : k=0 ∨ k=1 := by omega
    rcases hcases with rfl|rfl <;> push_cast at hu hv <;> rw [abs_le] <;>
      constructor <;> linarith only [h0,h1,hu,hv]
  rintro ⟨c,h⟩
  have u := abs_le.mp (h 0 (by decide))
  have v := abs_le.mp (h 1 le_rfl)
  let x := t 1-temperature A 1-(t 0-temperature A 0)
  have hv : |x| ≤ 2*d+M := by
    unfold x
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2,v.1,v.2]
  obtain ⟨m,hm,hx⟩ := clip hd hM hv
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  unfold x at h1 h2
  refine ⟨(t 0-temperature A 0+t 1-temperature A 1-m)/2,m,hm,?_⟩
  intro k hk
  have hcases : k=0 ∨ k=1 := by omega
  rcases hcases with rfl|rfl <;> push_cast <;> rw [abs_le] <;>
    constructor <;> linarith only [h1,h2]

theorem one (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    solves 1 d M L (Thermo.radius 1 (d+M/2) L)
      (Thermo.affine 1 (d+M/2) (Thermo.radius 1 (d+M/2) L) 0) := by
  have h := Thermo.optimal (by decide : 0 < 1) (show 0 ≤ d+M/2 by positivity) hL.le
    (by positivity)
  constructor
  · intro A ha he t hv
    simpa only [add_zero] using h.1 A ha he t ((first_record hd hM).mp hv)
  intro s E hE
  apply h.2 s E
  intro A ha he t hv
  rw [add_zero]
  exact hE A ha he t ((first_record hd hM).mpr hv)

end PulseThermal.Swing.Cycle.Bounded
