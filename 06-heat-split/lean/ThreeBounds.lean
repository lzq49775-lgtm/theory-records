import ThreeDonor
import GainAtoms

noncomputable section
namespace Three
open Gain

/-- The two real fractions operating at low and high flows. Zeros
represent padding at the end of a one- or two-stage suffix. -/
structure Slot (x : ℝ) where
  r : ℝ
  R : ℝ
  low : InBox r
  pos : 0 ≤ R
  chord : R ≤ (1-x)*r

variable {q y a m x t : ℝ} {k : ℕ} {v : S}

def zz (x : ℝ) : Slot x := ⟨0,0,⟨le_rfl,zero_le_one⟩,le_rfl,by simp⟩

theorem Slot.high (s : Slot x) (hx : x < 1) : s.R ≤ 1-x :=
  s.chord.trans (mul_le_of_le_one_right (sub_nonneg.mpr hx.le) s.low.2)

def slot (s : Ratio t) (hb : t < 1) (he : (1-t)*(1+x) = 2*x)
    (ht : 0 < t) : Slot x :=
  ⟨s.r,s.R,⟨s.rp.le,s.rb.le⟩,s.Rp.le,by
    have h0 : (1-x)*(1+t) = 2*t := by linarith only [he]
    apply le_of_mul_le_mul_right _ (show 0 < 1+t by positivity)
    linarith only [s.link,congrArg (· * s.r) h0,
      mul_nonneg s.Rp.le (mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr s.rb.le))]⟩

def first (t : ℝ) (s : Slot x) : S :=
  let T := 1-(1-t)*(1-s.R/2)
  ⟨1,1-s.R/2,1-s.r/2,1-s.R/2*T,s.r/2,s.r/2,s.R/2*T,s.R/2*T⟩

def next (t : ℝ) (s : Slot x) (v : S) : S :=
  let b := s.r*(v.z-v.b)
  let a := s.R*(v.z-(1-s.R/2)*(1-t)*v.E-v.a)
  ⟨v.z,(1-s.R)*v.E,(1-s.r)*v.F,(1-s.R)*v.J+s.R*(1-s.R/2)*(1-t)*v.E,
    b,v.p+b,a,v.c+a⟩

def packed (t : ℝ) (i j l : Slot x) := next t l (next t j (first t i))

def view (v : S) := (v.z,v.E,v.p,v.c)

theorem pad (t x : ℝ) (v : S) : view (next t (zz x) v) = view v := by
  simp [view,next,zz]

theorem suffix (ht : 0 < t) (hb : t < 1) (he : (1-t)*(1+x) = 2*x)
    (h : Atom t k v) (hk : k ≤ 3) :
    ∃ i j l : Slot x, view v = view (packed t i j l) := by
  cases h with
  | start _ s =>
    exact ⟨slot s hb he ht,zz x,zz x,by rw [packed,pad,pad]; rfl⟩
  | next l h =>
    cases h with
    | start _ i =>
      exact ⟨slot i hb he ht,slot l hb he ht,zz x,by rw [packed,pad]; rfl⟩
    | next j h =>
      cases h with
      | start _ i => exact ⟨slot i hb he ht,slot j hb he ht,slot l hb he ht,rfl⟩
      | next _ h => cases h <;> omega

set_option maxHeartbeats 600000 in
theorem high_identity (i j l : Slot x) (he : (1-t)*(1+x) = 2*x) :
    (1+x)*(packed t i j l).c = highScore x i.R j.R l.R := by
  let K := (1-i.R/2)*(-half i.R j.R l.R+j.R*(j.R/2+l.R*(1-j.R/2))+
      (1-j.R)*l.R*(l.R/2))
  have h1 : (packed t i j l).c = half i.R j.R l.R + (1-t)*K := by
    dsimp [packed,next,first,K,half]; ring
  have h2 : highScore x i.R j.R l.R = (1+x)*half i.R j.R l.R+2*x*K := by
    unfold highScore K; ring
  rw [h1,h2]; linarith only [congrArg (· * K) he]

def Bounds (t a m : ℝ) (v : S) : Prop :=
  (1-t)*(v.z-v.E-m*v.p) ≤ a*t*v.z ∧
  (1-t)*(m*v.c-v.z+v.E) ≤ a*temp t v

theorem packed_bounds (h : Exact q y a m) (hx : 0 < x) (hb : x < 1)
    (he : (1-t)*(1+x) = 2*x) (i j l : Slot x) : Bounds t a m (packed t i j l) := by
  let v := packed t i j l
  have hz : v.z = 1 := rfl
  have he' : v.E = prodE i.R j.R l.R := by dsimp [v,packed,next,first,prodE]; ring
  have hp : v.p = half i.r j.r l.r := rfl
  have hc : (1+x)*v.c = highScore x i.R j.R l.R := high_identity i j l he
  have hR := receiver_cube h hx hb i.low j.low l.low i.chord j.chord l.chord
  have hD := donor_scaled h hx hb i.pos (i.high hb) j.pos (j.high hb) l.pos (l.high hb)
  unfold residual at hD
  rw [← he',← hp] at hR
  rw [← he',← hc] at hD
  have hx' : 0 < 1+x := by positivity
  change Bounds t a m v
  unfold Bounds temp
  rw [hz]
  constructor
  · apply le_of_mul_le_mul_left _ hx'
    linarith only [hR,congrArg (· * (1-v.E-m*v.p+a)) he]
  · apply le_of_mul_le_mul_left _ (mul_pos hx' hx')
    linarith only [hD,congrArg (· * ((1+x)*(m*v.c-1+v.E+a*v.E))) he]

theorem atom_bounds (h : Exact q y a m) (ht : 0 < t) (hb : t < 1)
    (ha : Atom t k v) (hk : k ≤ 3) : Bounds t a m v := by
  let x := (1-t)/(1+t)
  have hx : 0 < x := div_pos (sub_pos.mpr hb) (by positivity)
  have hb' : x < 1 := (div_lt_one (by positivity : 0 < 1+t)).mpr (by linarith)
  have he : (1-t)*(1+x) = 2*x := by unfold x; field_simp; ring
  obtain ⟨i,j,l,hv⟩ := suffix ht hb he ha hk
  simp only [view, Prod.mk.injEq] at hv
  unfold Bounds temp
  rw [hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
  exact packed_bounds h hx hb' he i j l

/-- Both separator inequalities now apply to every train of length ≤ 3. -/
theorem mix_bounds (h : Exact q y a m) (ht : 0 < t) (hb : t < 1)
    (ha : Mix t k v) (hk : k ≤ 3) : Bounds t a m v := by
  induction ha with
  | empty => simp [Bounds,temp,nil]
  | @add w u d _ hd hu ih =>
    have hh := atom_bounds h ht hb hu hk
    unfold Bounds temp at ih hh ⊢
    dsimp [plus]
    exact ⟨by linarith only [ih.1,mul_le_mul_of_nonneg_left hh.1 hd.le],
      by linarith only [ih.2,mul_le_mul_of_nonneg_left hh.2 hd.le]⟩

end Three
