import PulseThermal.SignedBand
import PulseThermal.RobustLower

/-! Directed tests for the two chord weights and the sign of their
signed early-moment derivative. No interval division is needed. -/
noncomputable section
open Set
namespace PulseThermal.Grid
open Robust

structure TripleBox where
  l : Band
  t : Band
  r : Band
  lp : Band
  tp : Band
  rp : Band
  L : Band
  T : Band
  R : Band

namespace TripleBox

structure Covers (z : TripleBox) (s : Sites) (p : ℝ) : Prop where
  l : z.l.Holds s.l
  t : z.t.Holds s.t
  r : z.r.Holds s.r
  lp : z.lp.Holds (s.l^p)
  tp : z.tp.Holds (s.t^p)
  rp : z.rp.Holds (s.r^p)
  L : z.L.Holds (-Real.log s.l)
  T : z.T.Holds (-Real.log s.t)
  R : z.R.Holds (-Real.log s.r)

def det (z : TripleBox) (e : Band) :=
  (z.r-z.l)*(z.tp-e) - (z.rp-z.lp)*(z.t-e)

def a (z : TripleBox) (e u v : Band) :=
  (v+v-z.l+e)*(z.tp-e) + (u+u+z.lp-e)*(z.t-e)

def b (z : TripleBox) (e u v : Band) :=
  (v+v-z.l+e)*(z.rp-z.lp) + (u+u+z.lp-e)*(z.r-z.l)

def slope (z : TripleBox) (e u v : Band) :=
  z.b e u v * (z.tp*z.T) - ((z.det e-z.a e u v)*(z.lp*z.L) + z.a e u v*(z.rp*z.R))

def valid (z : TripleBox) (e u v : Band) : Prop :=
  0 < (z.a e u v).low ∧ (z.a e u v).high < (z.det e).low ∧
  0 < (z.b e u v).low ∧ (z.b e u v).high < (z.det e).low
instance (z : TripleBox) (e u v : Band) : Decidable (z.valid e u v) := by
  unfold valid
  infer_instance

def plate (z : TripleBox) (h : ℕ) : Prop :=
  let y := Band.range 0 h
  let x := Band.pin 0
  let w := Band.pin S
  z.valid x y y ∧ z.valid w y y ∧ z.valid x (y+y) x ∧
  (z.slope x y y).high < 0 ∧ 0 < (z.slope w y y).low

instance (z : TripleBox) (h : ℕ) : Decidable (z.plate h) := by
  unfold plate
  infer_instance

variable {s : Sites} {z : TripleBox} {E U V : Band} {e p u y : ℝ}

theorem Covers.determinant (c : z.Covers s p) (he : E.Holds e) :
    (z.det E).Holds (s.det p e) :=
  ((c.r.sub c.l).mul (c.tp.sub he)).sub ((c.rp.sub c.lp).mul (c.t.sub he))

theorem Covers.numerators (c : z.Covers s p) (hp : p ∈ OpenUnit) (hx : e = 0 ∨ e = 1)
    (he : E.Holds e) (hu : U.Holds u) (hv : V.Holds y) :
    (z.a E U V).Holds (s.A p e u y * s.det p e) ∧
    (z.b E U V).Holds (s.B p e u y * s.det p e) := by
  have h := (s.det_pos hp hx).ne'
  rw [Sites.A,Sites.B,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h]
  have h1 := ((hv.add hv).sub c.l).add he
  have h2 := ((hu.add hu).add c.lp).sub he
  have he1 := (h1.mul (c.tp.sub he)).add (h2.mul (c.t.sub he))
  have he2 := (h1.mul (c.rp.sub c.lp)).add (h2.mul (c.r.sub c.l))
  constructor
  · convert he1 using 1
    ring
  · convert he2 using 1
    ring

theorem Covers.weights (c : z.Covers s p) (hp : p ∈ OpenUnit) (hx : e = 0 ∨ e = 1)
    (he : E.Holds e) (hu : U.Holds u) (hv : V.Holds y) (ht : z.valid E U V) :
    s.valid p e u y := by
  obtain ⟨ha,hb⟩ := c.numerators hp hx he hu hv
  have hd := c.determinant he
  have key {X : Band} {w : ℝ} (hw : X.Holds (w*s.det p e))
      (h0 : 0 < X.low) (h1 : X.high < (z.det E).low) : w ∈ OpenUnit := by
    have hD := s.det_pos hp hx
    constructor
    · exact pos_of_mul_pos_left (hw.pos h0) hD.le
    · apply lt_of_mul_lt_mul_right _ hD.le
      simpa only [one_mul] using hw.lt hd h1
  exact ⟨key ha ht.1 ht.2.1,key hb ht.2.2.1 ht.2.2.2⟩

theorem Covers.derivative (c : z.Covers s p) (hp : p ∈ OpenUnit) (hx : e = 0 ∨ e = 1)
    (he : E.Holds e) (hu : U.Holds u) (hv : V.Holds y) :
    (z.slope E U V).Holds (s.slope p e u y * s.det p e) := by
  obtain ⟨ha,hb⟩ := c.numerators hp hx he hu hv
  have hd := c.determinant he
  have hh := (hb.mul (c.tp.mul c.T)).sub
    (((hd.sub ha).mul (c.lp.mul c.L)).add (ha.mul (c.rp.mul c.R)))
  convert hh using 1
  unfold Sites.slope Sites.G blend
  ring

theorem Covers.good (c : z.Covers s p) (hp : p ∈ OpenUnit) {h : ℕ} (ht : z.plate h)
    (hu : u ∈ Icc 0 (v h)) (hv : y ∈ Icc 0 (v h)) : s.Good p 1 u y := by
  have hz : v 0 = 0 := by simp [v,Dyadic.val]
  have h0 : (Band.pin 0).Holds 0 := hz ▸ Band.pinned 0
  have h1 : (Band.pin S).Holds 1 := base ▸ Band.pinned S
  have h2 : (Band.range 0 h).Holds u := Band.contains (by rw [hz]; exact hu)
  have h3 : (Band.range 0 h).Holds y := Band.contains (by rw [hz]; exact hv)
  obtain ⟨ha,hb,hc,hd,he⟩ := ht
  refine ⟨c.weights hp (Or.inl rfl) h0 h2 h3 ha,c.weights hp (Or.inr rfl) h1 h2 h3 hb,
    ?_,?_,?_⟩
  · rw [one_mul]
    exact c.weights hp (Or.inl rfl) h0 (h2.add h3) h0 hc
  · have hneg := (c.derivative hp (Or.inl rfl) h0 h2 h3).2.trans_lt
      ((Band.strict.mpr hd).trans_eq Band.zero)
    exact neg_of_mul_neg_left hneg (s.det_pos hp (Or.inl rfl)).le
  · have hpos := (c.derivative hp (Or.inr rfl) h1 h2 h3).pos he
    exact pos_of_mul_pos_left hpos (s.det_pos hp (Or.inr rfl)).le

end TripleBox
end PulseThermal.Grid
