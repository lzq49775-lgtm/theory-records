import Shooting
import Symmetry

/-!
Every comparison path has a finite series realisation. This proves a
sharp result over the entire two-terminal series-parallel class.
-/
namespace Diode.Bands
noncomputable section

inductive SeriesOnly {ι : Type} (K : ι → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | link (m : ι) (w : ℝ) (hw : 0 < w) (x X y Y : ℝ) :
      SeriesOnly K x X y Y (w*(K m X-K m x)) (w*(K m y-K m Y))
  | join {x z X y t Y f r : ℝ} : SeriesOnly K x z y t f r → SeriesOnly K z X t Y f r →
      SeriesOnly K x X y Y f r

theorem SeriesOnly.sp {ι : Type} {K : ι → ℝ → ℝ} {x X y Y f r : ℝ}
    (h : SeriesOnly K x X y Y f r) : SP K x X y Y f r := by
  induction h with
  | link m w hw x X y Y => exact SP.link m w hw x X y Y
  | join _ _ a b => exact SP.series a b

namespace Table
variable {ι : Type} [Fintype ι] [Nonempty ι] {d : Table ι}
variable {x X R : ℝ} {v : ℝ → ℝ} {i j : ℕ}

omit [Fintype ι] [Nonempty ι] in
theorem splitX {P : ℝ → ℝ → Prop} (hx : 0 ≤ x) (o : x < X) (hX : X ≤ d.L)
    (join : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (step : ∀ i < d.N, ∀ a b, x ≤ a → a < b → b ≤ X →
      d.T i ≤ a → b ≤ d.T (i+1) → P a b) : P x X := by
  have g := traverse (P := fun a b => x ≤ a → b ≤ X → P a b) d.ordered
    (fun a b c ha hb u w l r => join a b c ha hb (u l (hb.le.trans r)) (w (l.trans ha.le) r))
    (fun i hi a b u e t l r => step i hi a b l e r u t) (d.zero.trans_le hx) o hX
  exact g le_rfl le_rfl

theorem Walk.splitY {P : ℝ → ℝ → Prop} (w : d.Walk R v)
    (hx : 0 ≤ x) (o : x < X) (hX : X ≤ d.L)
    (join : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (step : ∀ i < d.N, ∀ a b, x ≤ a → a < b → b ≤ X →
      d.T i ≤ v b → v a ≤ d.T (i+1) → P a b) : P x X := by
  let Q := fun y Y => ∀ a b, x ≤ a → a < b → b ≤ X → v b = y → v a = Y → P a b
  have jl : ∀ p q r, p < q → q < r → Q p q → Q q r → Q p r := by
    intro p q r hp hr f g a b ha u hb hy hY
    obtain ⟨c,hc,eq⟩ := intermediate_value_Icc' u.le w.cont.continuousOn
      (show q ∈ Set.Icc (v b) (v a) from ⟨hy.trans_le hp.le,hr.le.trans hY.ge⟩)
    have l : a < c := hc.1.lt_of_ne (by intro h;rw [← h,hY] at eq;linarith)
    have t : c < b := hc.2.lt_of_ne (by intro h;rw [h,hy] at eq;linarith)
    exact join a c b l t (g a c ha l (t.le.trans hb) eq hY) (f c b (ha.trans l.le) t hb hy eq)
  have k : ∀ i < d.N, ∀ a b, d.T i ≤ a → a < b → b ≤ d.T (i+1) → Q a b :=
    fun i hi _ _ l _ r a b u e t hy hY => step i hi a b u e t (l.trans hy.ge) (hY.trans_le r)
  exact traverse d.ordered jl k
    (d.zero.trans_le (w.inRange (hx.trans o.le) hX).1)
    (w.dec hx o hX) (w.inRange hx (o.le.trans hX)).2 _ _ le_rfl o le_rfl rfl rfl

theorem Walk.rectangle (w : d.Walk R v) (hi : i < d.N) (hj : j < d.N)
    (hx : d.T i ≤ x) (o : x < X) (hX : X ≤ d.T (i+1))
    (hy : d.T j ≤ v X) (hY : v x ≤ d.T (j+1)) :
    d.A i j*(X-x) = R*(v x-v X) := by
  have a : 0 ≤ x := d.zero.ge.trans ((d.ordered.monotone (Nat.zero_le i)).trans hx)
  have b : X ≤ d.L := hX.trans (d.ordered.monotone hi)
  have h := (w.dec a o b).le
  have e := w.localX hi hx o.le hX
  rw [d.lowerCell i hj hy (h.trans hY) (hy.trans h) hY] at e
  rw [e]
  have t := d.Apos i j
  field_simp

theorem Walk.localY (w : d.Walk R v) (hj : j < d.N)
    (hx : 0 ≤ x) (o : x < X) (hX : X ≤ d.L)
    (hy : d.T j ≤ v X) (hY : v x ≤ d.T (j+1)) :
    d.U j X-d.U j x = R*(v x-v X) := by
  apply splitX (P := fun a b => d.U j b-d.U j a = R*(v a-v b)) hx o hX
  · intro a b c _ _ p q;linarith only [p,q]
  intro i hi a b u h t ha hb
  have l := hy.trans (w.anti (hx.trans (u.trans h.le)) t hX)
  have r := (w.anti hx u ((h.le.trans t).trans hX)).trans hY
  rw [d.upperCell j hi ha (h.le.trans hb) (ha.trans h.le) hb]
  exact w.rectangle hi hj ha h hb l r

theorem Walk.series (w : d.Walk R v) : SeriesOnly d.K 0 d.L d.L 0 R 1 := by
  have z : SeriesOnly d.K 0 d.L (v 0) (v d.L) R 1 := by
    let P := fun a b => SeriesOnly d.K a b (v a) (v b) R 1
    have nodes : ∀ a b c, a < b → b < c → P a b → P b c → P a c :=
      fun _ _ _ _ _ => SeriesOnly.join
    apply splitX (P := P) le_rfl d.Lpos le_rfl nodes
    intro i hi x X hx o hX u t
    apply w.splitY (P := P) hx o hX nodes
    intro j hj a b l h r ha hb
    have L := u.trans l
    have H := r.trans t
    have e := w.rectangle hi hj L h H ha hb
    let m := d.pick i j
    have s := w.dec (hx.trans l) h (r.trans hX)
    have g : 0 < d.K m (v a) - d.K m (v b) := sub_pos.mpr (d.strict m s)
    have k : d.K m b - d.K m a = R*(d.K m (v a)-d.K m (v b)) := by
      rw [d.cell m hi L (h.le.trans H) (L.trans h.le) H,
        d.cell m hj ha (s.le.trans hb) (ha.trans s.le) hb]
      change d.k m i / d.k m j*(b-a) = R*(v a-v b) at e
      rw [div_mul_eq_mul_div,div_eq_iff (d.kp _ _).ne'] at e
      linarith only [e]
    have edge := SeriesOnly.link (K := d.K) m (1/(d.K m (v a)-d.K m (v b)))
      (one_div_pos.mpr g) a b (v a) (v b)
    rw [k,one_div_mul_cancel g.ne',mul_left_comm,one_div_mul_cancel g.ne',mul_one] at edge
    exact edge
  rwa [w.start,w.finish] at z

theorem Walk.wall (w : d.Walk R v) (m : ι) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) :
    d.K m X+R*d.K m (v X) ≤ d.K m x+R*d.K m (v x) := by
  rcases o.eq_or_lt with e|e
  · rw [e]
  apply splitX (P := fun a b => d.K m b+R*d.K m (v b) ≤ d.K m a+R*d.K m (v a))
    hx e hX (fun _ _ _ _ _ p q => q.trans p)
  intro i hi a b l h r u t
  have ha := hx.trans l
  have hb := r.trans hX
  have c := (w.dec ha h hb).le
  have k := d.compareB i m (w.inRange (ha.trans h.le) hb).1 c (w.inRange ha (h.le.trans hb)).2
  have z := w.localX hi u h.le t
  have eq := d.cell m hi u (h.le.trans t) (u.trans h.le) t
  have p := d.kp m i
  rw [one_div,inv_mul_eq_div,le_div_iff₀ p] at k
  linarith only [eq,mul_le_mul_of_nonneg_left k w.pos.le,
    congrArg (fun x => d.k m i*x) z]

theorem Walk.ceiling (w : d.Walk R v) {f r : ℝ} (h : SP d.K 0 d.L d.L 0 f r) : f ≤ R*r :=
  h.localCompare d.strict w.pos v (fun m _ _ => w.wall m)
    le_rfl le_rfl d.Lpos.le w.start.le w.finish.ge

theorem sharp (d : Table ι) :
    ∃ R : ℝ, 0 < R ∧ SeriesOnly d.K 0 d.L d.L 0 R 1 ∧
      ∀ f r : ℝ, SP d.K 0 d.L d.L 0 f r → 0 < f → 0 < r → ratio f r ≤ R := by
  obtain ⟨R,v,w⟩ := d.path
  exact ⟨R,w.pos,w.series,fun _ _ h hf hr => ratio_le hf hr (w.ceiling h) (w.ceiling h.flip)⟩

end Table
end
end Diode.Bands

