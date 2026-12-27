import PulseThermal.Principal

/-! Joint consistency of many step and periodic readings taken at integer
ticks. One unknown decay x per tick is shared across all observations.
A second-order chord bound avoids a first-order grid test near contacts. -/
noncomputable section
namespace PulseThermal.Joint

def mix (t u v : ℝ) := (1-t)*u+t*v
def part (n : ℕ) (x : ℝ) := if n = 0 then 1 else 1-x^n

variable {a b t x : ℝ}

theorem between (ht : t ∈ UnitSeg) (hab : a ≤ b) :
    a ≤ mix t a b ∧ mix t a b ≤ b := by
  unfold mix
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hab)]
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]

theorem mix_le (ht : t ∈ UnitSeg) {c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) :
    mix t a c ≤ mix t b d :=
  add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h2 ht.1)

theorem mix_constant (t u : ℝ) : mix t u u = u := by unfold mix; ring

theorem on_chord (h1 : a ≤ x) (h2 : x ≤ b) : ∃ t ∈ UnitSeg, x = mix t a b := by
  rcases (h1.trans h2).eq_or_lt with h|h
  · subst b
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mix_constant]; exact h2.antisymm h1⟩
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right h2 _)⟩,?_⟩
  unfold mix
  field_simp [(sub_pos.mpr h).ne']
  ring

theorem power_chord (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ UnitSeg) :
    0 ≤ mix t (a^n) (b^n) - (mix t a b)^n ∧
    4*a*(mix t (a^n) (b^n) - (mix t a b)^n) ≤ (b-a)*n*(b^n-a^n) := by
  induction n with
  | zero => simp [mix_constant]
  | succ n ih =>
    let z := mix t a b
    let e := mix t (a^n) (b^n) - z^n
    let δ := (b-a)*(b^n-a^n)
    have hn : 0 ≤ b^n-a^n := sub_nonneg.mpr (pow_le_pow_left₀ ha hab n)
    have hd : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr hab) hn
    have hz := between ht hab
    have hz0 : 0 ≤ z := ha.trans hz.1
    have he : mix t (a^(n+1)) (b^(n+1)) - (mix t a b)^(n+1) =
        z*e + t*(1-t)*δ := by
      unfold e z δ mix
      rw [pow_succ,pow_succ,pow_succ]
      ring
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg hz0 ih.1)
        (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hd)
    have h1 : 4*a*(z*e) ≤ b*n*δ := by
      calc
        4*a*(z*e) = z*(4*a*e) := by ring
        _ ≤ b*((b-a)*n*(b^n-a^n)) :=
          mul_le_mul hz.2 ih.2 (by exact mul_nonneg (by positivity) ih.1) (ha.trans hab)
        _ = _ := by unfold δ; ring
    have h2 : 4*a*(t*(1-t)*δ) ≤ b*δ := by
      have hq : 4*(t*(1-t)) ≤ 1 := by linarith only [sq_nonneg (2*t-1)]
      calc
        _ = (4*(t*(1-t)))*(a*δ) := by ring
        _ ≤ 1*(a*δ) := mul_le_mul_of_nonneg_right hq (mul_nonneg ha hd)
        _ ≤ b*δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hab hd
    have h3 : b*(b^n-a^n) ≤ b^(n+1)-a^(n+1) := by
      rw [pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hab (pow_nonneg ha n)]
    push_cast
    calc
      _ ≤ b*n*δ + b*δ := by rw [mul_add]; exact add_le_add h1 h2
      _ = (b-a)*((n:ℝ)+1)*(b*(b^n-a^n)) := by unfold δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr hab) (by positivity))

theorem part_chord (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ UnitSeg) :
    0 ≤ part n (mix t a b) - mix t (part n a) (part n b) ∧
    4*a*(part n (mix t a b) - mix t (part n a) (part n b)) ≤
      (b-a)*n*(part n a-part n b) := by
  by_cases hn : n=0
  · simp [hn,part,mix_constant]
  have h := power_chord n ha hab ht
  simp only [part,if_neg hn,mix] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem part_anti (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) : part n b ≤ part n a := by
  unfold part
  split
  · exact le_rfl
  exact sub_le_sub_left (pow_le_pow_left₀ ha hab n) _

theorem part_nonneg (n : ℕ) (hx : x ∈ UnitSeg) : 0 ≤ part n x := by
  unfold part
  split
  · exact zero_le_one
  exact sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)

/-- On-time n and cycle length m are integer multiples of one common tick.
m=0 denotes a single step. The value field is the observed ordinate. -/
structure Obs where
  n : ℕ
  m : ℕ
  value : ℕ
deriving DecidableEq

namespace Obs

def regular (o : Obs) := 0 < o.n ∧ (o.m=0 ∨ o.n < o.m)
def response (o : Obs) (x : ℝ) :=
  if o.m = 0 then part o.n x else kernel ((o.n:ℝ)/o.m) (x^o.m)

variable {o : Obs}

theorem duty (h : o.regular) (hm : o.m ≠ 0) : (o.n:ℝ)/o.m ∈ OpenUnit := by
  have hp : 0 < (o.m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  exact ⟨div_pos (by exact_mod_cast h.1) hp,
    (div_lt_one hp).mpr (by exact_mod_cast h.2.resolve_left hm)⟩

theorem anti (h : o.regular) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    o.response b ≤ o.response a := by
  unfold response
  split
  · exact part_anti o.n ha hab
  next hm =>
    exact (kernel_anti (duty h hm)).antitoneOn
      ⟨pow_nonneg ha _,pow_le_one₀ ha (hab.trans hb)⟩
      ⟨pow_nonneg (ha.trans hab) _,pow_le_one₀ (ha.trans hab) hb⟩
      (pow_le_pow_left₀ ha hab _)

theorem nonneg (h : o.regular) (hx : x ∈ UnitSeg) : 0 ≤ o.response x := by
  apply le_trans _ (anti h hx.1 hx.2 le_rfl)
  unfold response
  split
  · exact part_nonneg _ ⟨zero_le_one,le_rfl⟩
  next hm =>
    rw [one_pow,kernel_one]
    exact (duty h hm).1.le

theorem identity (h : o.regular) (hx : x ∈ UnitSeg) :
    o.response x * part o.m x = part o.n x := by
  unfold response
  split
  next hm => simp [hm,part]
  next hm =>
    simp only [part,if_neg hm,if_neg h.1.ne']
    rcases hx.2.eq_or_lt with h1|h1
    · simp [h1]
    have hmt : x^o.m < 1 := pow_lt_one₀ hx.1 h1 hm
    have he : (x^o.m)^((o.n:ℝ)/o.m)=x^o.n := by
      have hc : (o.m:ℝ) ≠ 0 := by exact_mod_cast hm
      rw [← Real.rpow_natCast_mul hx.1,mul_div_cancel₀ _ hc,Real.rpow_natCast]
    rw [kernel_formula _ hmt.ne,he,div_mul_cancel₀ _ (sub_pos.mpr hmt).ne']

/-- Bound both signs of the deviation from a common linear interpolant. -/
theorem chord (h : o.regular) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : t ∈ UnitSeg) :
    let f := o.response
    let D := part o.m
    let N := part o.n
    let e := f (mix t a b) - mix t (f a) (f b)
    4*a*D b*e ≤ (b-a)*o.n*(N a-N b)+a*((f a-f b)*(D a-D b)) ∧
    4*a*D b*(-e) ≤ f a*(b-a)*o.m*(D a-D b) := by
  let z := mix t a b
  let f := o.response
  let D := part o.m
  let N := part o.n
  let M := mix t (f a) (f b)
  let e := f z-M
  let u := N z-mix t (N a) (N b)
  let v := D z-mix t (D a) (D b)
  let k := (f a-f b)*(D a-D b)
  have hz := between ht hab
  have haz : a ≤ z := hz.1
  have hzb : z ≤ b := hz.2
  have hza : z ∈ UnitSeg := ⟨ha.trans haz,hzb.trans hb⟩
  have haa : a ∈ UnitSeg := ⟨ha,hab.trans hb⟩
  have hbb : b ∈ UnitSeg := ⟨ha.trans hab,hb⟩
  have hd : D b ≤ D z := part_anti _ hza.1 hzb
  have hfb : 0 ≤ f b := nonneg h hbb
  have hfa : 0 ≤ f a := nonneg h haa
  have hf : f b ≤ f a := anti h ha hab hb
  have hm0 : 0 ≤ M := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hfa) (mul_nonneg ht.1 hfb)
  have hm1 : M ≤ f a := (mix_le ht le_rfl hf).trans_eq (mix_constant t (f a))
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (part_anti o.m ha hab))
  have he : D z*e = u-M*v+t*(1-t)*k := by
    have E (w : ℝ) (hw : w ∈ UnitSeg) : f w * D w = N w := identity h hw
    unfold e u v k M mix
    rw [← E _ hza,← E _ haa,← E _ hbb]
    ring
  have hv : 0 ≤ v := (part_chord o.m ha hab ht).1
  have hu : 0 ≤ u := (part_chord o.n ha hab ht).1
  have hq : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hq1 : 4*(t*(1-t)) ≤ 1 := by linarith only [sq_nonneg (2*t-1)]
  have h4 : 0 ≤ 4*a := by positivity
  have hb0 : 0 ≤ D b := part_nonneg o.m hbb
  have up : D b*e ≤ u + t*(1-t)*k := by
    rcases le_total 0 e with h0|h0
    · exact (mul_le_mul_of_nonneg_right hd h0).trans (by linarith only [he,mul_nonneg hm0 hv])
    exact (mul_nonpos_of_nonneg_of_nonpos hb0 h0).trans (add_nonneg hu (mul_nonneg hq hk))
  have dn : D b*(-e) ≤ f a*v := by
    rcases le_total 0 (-e) with h0|h0
    · exact (mul_le_mul_of_nonneg_right hd h0).trans (by
        linarith only [he,hu,mul_le_mul_of_nonneg_right hm1 hv,mul_nonneg hq hk])
    exact (mul_nonpos_of_nonneg_of_nonpos hb0 h0).trans (mul_nonneg hfa hv)
  constructor
  · change 4*a*D b*e ≤ (b-a)*o.n*(N a-N b)+a*k
    calc
      _ ≤ 4*a*(u+t*(1-t)*k) := by rw [mul_assoc (4*a)]; exact mul_le_mul_of_nonneg_left up h4
      _ = 4*a*u+4*(t*(1-t))*(a*k) := by ring
      _ ≤ _ := add_le_add (part_chord o.n ha hab ht).2
        ((mul_le_mul_of_nonneg_right hq1 (mul_nonneg ha hk)).trans_eq (one_mul _))
  · change 4*a*D b*(-e) ≤ f a*(b-a)*o.m*(D a-D b)
    calc
      _ ≤ 4*a*(f a*v) := by rw [mul_assoc (4*a)]; exact mul_le_mul_of_nonneg_left dn h4
      _ = f a*(4*a*v) := by ring
      _ ≤ f a*((b-a)*o.m*(D a-D b)) :=
        mul_le_mul_of_nonneg_left (part_chord o.m ha hab ht).2 hfa
      _ = _ := by ring

/-- Physical meaning of one tick θ, with a single time constant shared
by the step at nθ and the periodic peak for on-time nθ and period mθ. -/
theorem tick (h : o.regular) (θ τ : ℝ) :
    o.response (decay θ τ) =
    if o.m = 0 then 1-decay (o.n*θ) τ
    else kernel ((o.n:ℝ)/o.m) (decay (o.m*θ) τ) := by
  simp only [response,part,if_neg h.1.ne',decay_scale,Real.rpow_natCast]

end Obs
end PulseThermal.Joint
