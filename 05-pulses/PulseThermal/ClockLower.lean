import PulseThermal.ClockBand

/-! Fully rational lower certificates. The two model laws have supports
(a/S,b/S) and (c/S,d/S) in y=x^(1/20). Their second masses are p/D
and q/D. All four sites must be strictly physical. -/
noncomputable section
namespace PulseThermal.Clock

def site (a : ℕ) : Prop := 0 < a ∧ a < S
def base (a : ℕ) := S^10+a^10
def den (a b : ℕ) := base a*base b
def num (a b D p : ℕ) := ((D-p)*base b+p*base a)*S^10
def momentNum (a b D p n : ℕ) := (D-p)*a^n+p*b^n
def near (x y D n e : ℕ) : Prop :=
  x*S ≤ y*S+2*e*D*S^n ∧ y*S ≤ x*S+2*e*D*S^n

structure Witness where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  D : ℕ
  p : ℕ
  q : ℕ

def Witness.test (w : Witness) (i j e l : ℕ) : Prop :=
  site w.a ∧ site w.b ∧ site w.c ∧ site w.d ∧ 0 < w.D ∧ w.p ≤ w.D ∧ w.q ≤ w.D ∧
  near (momentNum w.a w.b w.D w.p i) (momentNum w.c w.d w.D w.q i) w.D i e ∧
  near (momentNum w.a w.b w.D w.p j) (momentNum w.c w.d w.D w.q j) w.D j e ∧
  2*l*w.D*den w.a w.b*den w.c w.d + S*num w.c w.d w.D w.q*den w.a w.b ≤
    S*num w.a w.b w.D w.p*den w.c w.d

instance (w : Witness) (i j e l : ℕ) : Decidable (w.test i j e l) := by
  unfold Witness.test site near
  infer_instance

variable {a b c d D p q i j n e l : ℕ}

theorem site.open (h : site a) : val a ∈ OpenUnit :=
  ⟨div_pos (by exact_mod_cast h.1) pos,(div_lt_one pos).mpr (by exact_mod_cast h.2)⟩

theorem site.physical (h : site a) : val a ^ 20 ∈ OpenUnit :=
  ⟨pow_pos h.open.1 _,pow_lt_one₀ (vn _) h.open.2 (by decide)⟩

theorem base_pos (a : ℕ) : (0:ℝ) < base a := by
  have h := pos
  unfold base
  push_cast
  positivity

theorem den_pos (a b : ℕ) : (0:ℝ) < den a b := by
  rw [den,Nat.cast_mul]
  exact mul_pos (base_pos a) (base_pos b)

theorem peak_at (h : site a) : kernel (1/2) (val a^20) = (S:ℝ)^10/base a := by
  rw [tick_peak (Set.Ioo_subset_Icc_self h.open)]
  have hS := pos
  have hb := base_pos a
  rw [val,div_pow,div_eq_div_iff (by positivity) hb.ne']
  unfold base
  push_cast
  field_simp

set_option maxHeartbeats 900000 in
theorem law_of (ha : site a) (hb : site b) (hD : 0 < D) (hp : p ≤ D) :
    ∃ μ : Law, μ.Physical ∧
      (∀ k : ℕ, see k μ = (momentNum a b D p k:ℝ)/(D*(S:ℝ)^k)) ∧
      μ.peak (1/2) = (num a b D p:ℝ)/((D:ℝ)*den a b) := by
  have hS := pos
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hw : (p:ℝ)/D ∈ UnitSeg :=
    ⟨div_nonneg (Nat.cast_nonneg _) hd.le,(div_le_one hd).mpr (by exact_mod_cast hp)⟩
  refine ⟨Law.pair (Set.Ioo_subset_Icc_self ha.physical) (Set.Ioo_subset_Icc_self hb.physical)
    hw,?_,?_,?_⟩
  · intro k
    dsimp [Law.pair]
    split
    · exact ha.physical
    · exact hb.physical
  · intro k
    rw [see,Law.moment,Law.pair_avg,tick_power k (vn a),tick_power k (vn b)]
    simp only [momentNum,val,div_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp]
    field_simp
  rw [Law.peak,Law.pair_avg,peak_at ha,peak_at hb]
  simp only [num,den,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp]
  have h1 := base_pos a
  have h2 := base_pos b
  field_simp
  ring

theorem near_sound {x y : ℕ} (hd : 0 < D) (h : near x y D n e) :
    |(x:ℝ)/(D*(S:ℝ)^n)-(y:ℝ)/(D*(S:ℝ)^n)| ≤ 2*val e := by
  have hS := pos
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have h1 : (x:ℝ)*S ≤ y*S+2*(e:ℝ)*D*(S:ℝ)^n := by exact_mod_cast h.1
  have h2 : (y:ℝ)*S ≤ x*S+2*(e:ℝ)*D*(S:ℝ)^n := by exact_mod_cast h.2
  rw [← sub_div,val,abs_le,← mul_div_assoc,← neg_div,
    div_le_div_iff₀ hS (by positivity),div_le_div_iff₀ (by positivity) hS]
  constructor <;> linarith only [h1,h2]

theorem witness (w : Witness) (h : w.test i j e l) : val l ≤ risk i j (val e) := by
  rcases h with ⟨ha,hb,hc,hd,hD,hp,hq,hi,hj,hu⟩
  obtain ⟨μ,hm,em,km⟩ := law_of ha hb hD hp
  obtain ⟨ν,hn,en,kn⟩ := law_of hc hd hD hq
  apply lower
  refine ⟨μ,ν,hm,hn,?_,?_,?_⟩
  · rw [em,en]
    exact near_sound hD hi
  · rw [em,en]
    exact near_sound hD hj
  have ht : (2:ℝ)*l*w.D*den w.a w.b*den w.c w.d + (S:ℝ)*num w.c w.d w.D w.q*den w.a w.b ≤
      (S:ℝ)*num w.a w.b w.D w.p*den w.c w.d := by exact_mod_cast hu
  have hs := pos
  have ho : (0:ℝ) < w.D := by exact_mod_cast hD
  have hl := den_pos w.a w.b
  have hr := den_pos w.c w.d
  have eq (x y : ℝ) :
      x/((w.D:ℝ)*den w.a w.b)-y/((w.D:ℝ)*den w.c w.d) =
      (x*den w.c w.d-y*den w.a w.b)/((w.D:ℝ)*den w.a w.b*den w.c w.d) := by
    field_simp
    ring
  rw [km,kn,val,eq,← mul_div_assoc,div_le_div_iff₀ hs (by positivity)]
  linarith only [ht]

end PulseThermal.Clock
