import Network

/-! A kernel-checkable ledger for large rational network witnesses.
Coordinates and currents are integers.  A ledger entry records the net
forward and reverse current credited to one temperature pair.  Order
does not affect its interpretation.  The initial credit at the source
must end up at the sink.  Edge laws are checked by cross multiplication. -/

namespace Diode.Ledger
noncomputable section

structure Pt where
  x : ℤ
  y : ℤ
  deriving DecidableEq

structure Packet where
  p : Pt
  f : ℤ
  r : ℤ
  deriving DecidableEq

structure Edge where
  src : Pt
  dst : Pt
  m : Material
  f : ℤ
  r : ℤ

def credit (c : Packet) : List Packet → List Packet
  | [] => [c]
  | a::tail =>
    if a.p = c.p then
      if a.f+c.f = 0 ∧ a.r+c.r = 0 then tail
      else ⟨a.p,a.f+c.f,a.r+c.r⟩ :: tail
    else a :: credit c tail

def post (e : Edge) (s : List Packet) :=
  credit ⟨e.dst,e.f,e.r⟩ (credit ⟨e.src,-e.f,-e.r⟩ s)

def swim (s : List Packet) : List Edge → List Packet
  | [] => s
  | e::es => swim (post e s) es

def val (forward : Bool) (φ : Pt → ℝ) : List Packet → ℝ
  | [] => 0
  | c::cs => ((if forward then c.f else c.r : ℤ):ℝ)*φ c.p + val forward φ cs

theorem credit_val (b : Bool) (φ : Pt → ℝ) (c : Packet) (s : List Packet) :
    val b φ (credit c s) =
      ((if b then c.f else c.r : ℤ):ℝ)*φ c.p + val b φ s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [credit]
    split
    · rename_i eq
      split
      · rename_i h
        have hf : (a.f:ℝ)+(c.f:ℝ) = 0 := by exact_mod_cast h.1
        have hr : (a.r:ℝ)+(c.r:ℝ) = 0 := by exact_mod_cast h.2
        cases b <;> simp [val,eq] <;>
          first | linarith only [congrArg (fun x : ℝ => x * φ c.p) hf]
                | linarith only [congrArg (fun x : ℝ => x * φ c.p) hr]
      · cases b <;> simp [val,eq] <;> ring
    · rw [val,ih,val]
      ring

def Edge.bond (e : Edge) : Bond Pt := ⟨e.src,e.dst,e.m,e.f,e.r⟩

def measure (b : Bool) (e : Bond Pt) : ℝ := if b then e.f else e.r

theorem total (b : Bool) (φ : Pt → ℝ) (s : List Packet) (es : List Edge) :
    action (measure b) φ (es.map Edge.bond) + val b φ s = val b φ (swim s es) := by
  induction es generalizing s with
  | nil => simp [swim,action]
  | cons e es ih =>
    rw [List.map_cons,action,swim,← ih,post,credit_val,credit_val]
    cases b <;> simp [measure,Edge.bond] <;> ring

def clip (N z : ℤ) := max 0 (min z N)
def temp (D L x : ℤ) : ℝ := (clip (D*L) x : ℝ)/D
def U (D L : ℤ) (p : Pt) := temp D L p.x
def V (D L : ℤ) (p : Pt) := temp D L p.y
def source (D L : ℤ) : Pt := ⟨0,D*L⟩
def sink (D L : ℤ) : Pt := ⟨D*L,0⟩

def prim (a d : ℤ) : Material → ℤ → ℤ
  | .A, x => x
  | .B, x => x + 63 * (max (x-a) 0 - max (x-d) 0)
  | .C, x => x + 63 * max (x-a) 0

variable {a d D L : ℤ}

theorem prim_law (hD : 0 < D) (m : Material) (x : ℤ) :
    (prim (D*a) (D*d) m (clip (D*L) x) : ℝ) =
      D * law a d 63 m (temp D L x) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have e : (clip (D*L) x : ℝ) = D * temp D L x :=
    (mul_div_cancel₀ _ hd.ne').symm
  have q (t : ℤ) :
      ((max (clip (D*L) x - D*t) 0 : ℤ) : ℝ) = D * hp t (temp D L x) := by
    simp only [Int.cast_max,Int.cast_sub,Int.cast_mul,Int.cast_zero,hp,e,← mul_sub,
      mul_max_of_nonneg _ _ hd.le,mul_zero]
  cases m <;> simp only [prim,law,ramp,Int.cast_add,Int.cast_mul,Int.cast_sub, q,e] <;>
    push_cast <;> ring

def ok (a d D L : ℤ) (e : Edge) : Bool :=
  let k := fun x => prim (D*a) (D*d) e.m (clip (D*L) x)
  let df := k e.dst.x - k e.src.x
  let dr := k e.src.y - k e.dst.y
  decide (0 < e.f ∧ 0 < df ∧ e.r*df = e.f*dr)

theorem valid (hD : 0 < D) {e : Edge} (h : ok a d D L e = true) :
    Bond.valid (law a d 63) (U D L) (V D L) e.bond := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  unfold ok at h
  dsimp only at h
  obtain ⟨hf,hu,he⟩ := of_decide_eq_true h
  have h₁ := Int.cast_lt (R:=ℝ) |>.mpr hu
  have h₂ := congrArg (fun x : ℤ => (x:ℝ)) he
  simp only [Int.cast_zero,Int.cast_mul,Int.cast_sub,prim_law hD,← mul_sub] at h₁ h₂
  apply Bond.of_cross
  · simpa only [Edge.bond,Int.cast_pos] using hf
  · exact sub_pos.mp (pos_of_mul_pos_right h₁ hd.le)
  · simp only [Edge.bond,U,V]
    rw [mul_left_comm _ (D:ℝ),mul_left_comm (e.f:ℝ) (D:ℝ)] at h₂
    exact mul_left_cancel₀ hd.ne' h₂

def verified (a d D L : ℤ) (s : List Packet) (es : List Edge) (t : List Packet) : Bool :=
  es.all (ok a d D L) && decide (swim s es = t)

variable {es fs : List Edge} {s t w : List Packet}

theorem chain (h₁ : verified a d D L s es t = true)
    (h₂ : verified a d D L t fs w = true) :
    verified a d D L s (es++fs) w = true := by
  have eq : ∀ z : List Packet, swim z (es++fs) = swim (swim z es) fs := by
    clear h₁ h₂
    intro z
    induction es generalizing z with
    | nil => rfl
    | cons e l ih => exact ih _
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,List.all_append,eq] at *
  exact ⟨⟨h₁.1,h₂.1⟩,by rw [h₁.2,h₂.2]⟩

theorem sound {f r : ℤ} (hD : 0 < D) (hL : 0 < L)
    (h : verified a d D L [⟨source D L,f,r⟩] es [⟨sink D L,f,r⟩] = true) :
    Device (law a d 63) L (source D L) (sink D L) (U D L) (V D L)
      (es.map Edge.bond) f r := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hp := mul_pos hD hL
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have range (z : ℤ) : 0 ≤ temp D L z ∧ temp D L z ≤ L := by
    unfold temp
    have hr : 0 ≤ clip (D*L) z ∧ clip (D*L) z ≤ D*L :=
      ⟨le_max_left _ _,max_le hp.le (min_le_right _ _)⟩
    refine ⟨div_nonneg (by exact_mod_cast hr.1) hd.le, (div_le_iff₀ hd).mpr ?_⟩
    rw [mul_comm (L:ℝ) (D:ℝ)]
    exact_mod_cast hr.2
  constructor
  · simp [U,V,source,sink,temp,clip,min_eq_left hp.le,max_eq_right hp.le,
      mul_div_cancel_left₀ _ hd.ne']
  · intro z
    exact ⟨(range z.x).1,(range z.x).2,range z.y⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact valid hD (h.1 b hb)
  · intro φ
    have j := total true φ [⟨source D L,f,r⟩] es
    rw [h.2] at j
    rw [show (measure true) = Bond.f by rfl] at j
    simp [val] at j
    linarith only [j]
  · intro φ
    have j := total false φ [⟨source D L,f,r⟩] es
    rw [h.2] at j
    rw [show (measure false) = Bond.r by rfl] at j
    simp [val] at j
    linarith only [j]

theorem witness {f r n q : ℤ} (hD : 0 < D) (hL : 0 < L)
    (h : verified a d D L [⟨source D L,f,r⟩] es [⟨sink D L,f,r⟩] = true)
    (bounds : 0 < r ∧ 0 < q ∧ n*r < f*q) :
    ∃ F R : ℝ, Device (law a d 63) L (source D L) (sink D L) (U D L) (V D L)
      (es.map Edge.bond) F R ∧ 0 < R ∧ (n:ℝ)/q < F/R := by
  have hr : (0:ℝ) < r := by exact_mod_cast bounds.1
  have hq : (0:ℝ) < q := by exact_mod_cast bounds.2.1
  refine ⟨_,_,sound hD hL h,hr,(div_lt_div_iff₀ hq hr).mpr ?_⟩
  exact_mod_cast bounds.2.2

end
end Diode.Ledger

