import Swing.Shifted
import Swing.Cycling

/-! A sharp weighted estimator. The engineering interval also permits a
fixed absolute allowance, without dividing by a small true swing. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle

def raw {n : ℕ} (x : Fin n → ℝ) := ∑ i, weight i*x i
def estimate {n : ℕ} (e : ℝ) (x : Fin n → ℝ) := raw x / (gain n+e)
def optimum (n : ℕ) (e d : ℝ) :=
  (1 + e*gain n + d*(gain n-1))/(gain n + e)

variable {n : ℕ} {e d : ℝ}

theorem raw_shape (n : ℕ) (u : ℝ) :
    ∑ i : Fin n, weight i * shape i.val u = gain n - H n (-u) := by
  simp only [shape,mul_sub,mul_one,Finset.sum_sub_distrib,weight_sum]
  rw [expansion n (-u)]
  ring

theorem raw_band (n : ℕ) (L : Net) :
    (gain n-1)*amplitude L ≤ ∑ i : Fin n, weight i * reading L i ∧
    ∑ i : Fin n, weight i * reading L i ≤ (gain n+1)*amplitude L := by
  induction L with
  | nil => simp [reading,amplitude]
  | cons b L ih =>
    have hp : b.y^10 ∈ UnitSeg := ⟨pow_nonneg b.hy.1.le _,pow_le_one₀ b.hy.1.le b.hy.2.le⟩
    have hmul := mul_nonneg b.hm (wave_pos b.hy).le
    have h := abs_le.mp (H_bound n hp)
    have eq : ∑ i : Fin n, weight i * reading (b::L) i =
        b.m*wave b.y*(gain n-H n (-(b.y^10))) + ∑ i : Fin n, weight i * reading L i := by
      rw [← raw_shape,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [reading,response_cons,motion]
      ring
    rw [eq,show amplitude (b::L) = b.m*wave b.y + amplitude L from response_cons ..]
    constructor <;> linarith only [ih.1,ih.2,mul_le_mul_of_nonneg_left h.1 hmul,
      mul_le_mul_of_nonneg_left h.2 hmul]

theorem readout {x : Fin n → ℝ} (L : Net)
    (h : ∀ k : Fin n, |x k - reading L k| ≤ e*reading L k + d) :
    |raw x - ∑ i : Fin n, weight i * reading L i| ≤
      e*(∑ i : Fin n, weight i * reading L i) + d*(gain n-1) := by
  have h₀ := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 (weight_nonneg i)
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 (weight_nonneg i)
  change |(∑ i, weight i * x i) - _| ≤ _
  rw [abs_le]
  have eq : (∑ i : Fin n, weight i*(e*reading L i + d)) =
      e*(∑ i : Fin n, weight i * reading L i) + d*(gain n-1) := by
    rw [← weight_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← eq]
  simpa only [mul_neg,Finset.sum_neg_distrib,mul_sub,Finset.sum_sub_distrib] using And.intro h₀ h₁

theorem robust (hn : 0 < n) (he : e ∈ Icc (0:ℝ) 1) {x : Fin n → ℝ}
    (L : Net) (h : ∀ k : Fin n, |x k - reading L k| ≤ e*reading L k + d) :
    |estimate e x - amplitude L| ≤
      ((1 + e*gain n)*amplitude L + d*(gain n-1))/(gain n+e) := by
  have hp : 0 < gain n + e := by linarith [gain_gt hn,he.1]
  have ht := abs_le.mp (readout L h)
  obtain ⟨ha,hb⟩ := raw_band n L
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he.2)
  have h2 := mul_le_mul_of_nonneg_left hb (add_nonneg zero_le_one he.1)
  rw [estimate,abs_le,← neg_div]
  constructor
  · rw [le_sub_iff_add_le,div_add' _ _ _ hp.ne',div_le_div_iff_of_pos_right hp]
    linarith only [ht.1,h1]
  · rw [sub_le_iff_le_add,div_add' _ _ _ hp.ne',div_le_div_iff_of_pos_right hp]
    linarith only [ht.2,h2]

theorem upper (hn : 0 < n) (he : e ∈ Icc (0:ℝ) 1) (d : ℝ) :
    safe n e d (optimum n e d) (estimate e) := by
  intro L x hx
  have h := robust hn he L hx.2
  rw [optimum,div_mul_eq_mul_div]
  convert h using 1
  ring

theorem thermometer_bound (hn : 0 < n) (L : Net) (t : ℕ → ℝ) (base : ℝ)
    (h : ∀ k ≤ n, |t k - (base + temperature L k)| ≤ d) :
    |estimate 0 (fun k : Fin n => (-1:ℝ)^k.val*(t (k.val+1)-t k.val)) - amplitude L| ≤
      (amplitude L+2*d*(gain n-1))/gain n := by
  have hh := robust hn (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (x:=fun k : Fin n => (-1:ℝ)^k.val*(t (k.val+1)-t k.val)) (d:=2*d) L
    (fun k => by simpa only [zero_mul,zero_add] using thermometer t base h k)
  simpa only [zero_mul,add_zero,one_mul] using hh

end PulseThermal.Swing.Cycle
