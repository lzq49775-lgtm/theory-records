import ThreeFinite
/- Odd unit bands. The Boolean m selects the row (true = inward growing).
   The Boolean s selects the coordinate system of the half under construction.
   All primitive differences use the v1.1.0 definition of Table.K. -/
namespace Diode.Dual
noncomputable section
open Bands Filter Topology
def L (n : ℕ) : ℝ := 2*n+1
def W (z : ℝ) (i : ℕ) := (1-z)*z^i
def c (t : ℝ) (s m : Bool) := if s=m then t else 1
def w (n : ℕ) (z : ℝ) (m : Bool) (i : ℕ) := W z (if m then n-i else i)
def slope (n : ℕ) (t z : ℝ) (s m : Bool) (i : ℕ) : ℝ :=
  if i < n then c t s m * w n z m i
  else if i=n then if m then 1-z else t*W z n
  else c t (!s) m * w n z m (2*n-i)
def Good (t z : ℝ) := 1 < t ∧ 0 < z ∧ z < 1
def tab (n : ℕ) (t z : ℝ) (s : Bool) : Table Bool where
  N := 2*n+1
  pos := by omega
  T := fun i => i
  zero := Nat.cast_zero
  ordered := fun _ _ h => Nat.cast_lt.mpr h
  k := fun m i => if 1 < t ∧ 0 < z ∧ z < 1 then slope n t z s m i else 1
  kp := by
    intro m i
    split
    next h =>
      have hp : 0 < t := zero_lt_one.trans h.1
      have hz := h.2.1
      have hu := sub_pos.mpr h.2.2
      cases m <;> simp only [slope,w,c,W] <;> split_ifs <;> positivity
    exact one_pos

abbrev K (n : ℕ) (t z : ℝ) (s : Bool) := (tab n t z s).K
variable {s : Bool} {n i : ℕ} {t z x y : ℝ}
theorem len (n : ℕ) (t z : ℝ) (s : Bool) : (tab n t z s).L = L n := by
  change ((2*n+1:ℕ):ℝ) = _
  simp [L]

theorem ev (ht : 1 < t) : ∀ᶠ z in 𝓝[>] (0:ℝ), Good t z := by
  filter_upwards [Three.eventual_pos,Three.near (f:=fun z => z) (g:=fun _ => 1)
    continuous_id continuous_const zero_lt_one] with z hz h using ⟨ht,hz,h⟩

theorem cell (g : Good t z) (m : Bool) (hi : i ≤ 2*n)
    (a : (i:ℝ) ≤ x) (b : x ≤ i+1) (c : (i:ℝ) ≤ y) (d : y ≤ i+1) :
    K n t z s m y - K n t z s m x = slope n t z s m i * (y-x) := by
  have e : (tab n t z s).T (i+1) = (i:ℝ)+1 := Nat.cast_add_one i
  rw [(tab n t z s).cell m (show i < 2*n+1 by omega) a (by rwa [e]) c (by rwa [e])]
  simp only [tab,if_pos (show 1<t ∧ 0<z ∧ z<1 from g)]

theorem symmSlope (n : ℕ) (t z : ℝ) (s m : Bool) (hi : i ≤ 2*n) :
    slope n t z (!s) m (2*n-i) = slope n t z s m i := by
  rcases lt_trichotomy i n with h|h|h
  · simp [slope,h,show ¬2*n-i<n by omega,show 2*n-i ≠ n by omega,
      show 2*n-(2*n-i)=i by omega]
  · subst i; simp [slope,show 2*n-n=n by omega]
  · simp [slope,show 2*n-i<n by omega,not_lt.mpr h.le,h.ne']

theorem zeroK (n : ℕ) (t z : ℝ) (s m : Bool) : K n t z s m 0 = 0 := by
  let d := tab n t z s
  suffices ∀ i, lines d.T (d.k m) i 0 = 0 from this d.N
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    have u : 0 ≤ d.T i := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le i))
    simp [lines,u,ih]

theorem revDrop (s : Bool) (g : Good t z) (m : Bool) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ L n) :
    K n t z (!s) m (L n-x) - K n t z (!s) m (L n-y) =
      K n t z s m y - K n t z s m x := by
  rcases b.eq_or_lt with h|h
  · simp [h]
  let d := tab n t z s
  apply traverse (P := fun x y => K n t z (!s) m (L n-x) - K n t z (!s) m (L n-y) =
    K n t z s m y - K n t z s m x) (n:=2*n+1) d.ordered
    (fun _ _ _ _ _ p q => by linarith only [p,q]) _ (d.zero.trans_le a) h (c.trans (len n t z s).ge)
  intro i hi x y l o r
  change (i:ℝ) ≤ x at l
  change y ≤ ((i+1:ℕ):ℝ) at r
  rw [Nat.cast_add_one] at r
  have u : i ≤ 2*n := by omega
  have e : ((2*n-i:ℕ):ℝ) = L n - i - 1 := by
    rw [Nat.cast_sub u,Nat.cast_mul,Nat.cast_ofNat];unfold L;ring
  rw [cell g m u l (o.le.trans r) (l.trans o.le) r,
    cell g m (show 2*n-i ≤ 2*n by omega) (by rw [e];linarith)
      (by rw [e];linarith) (by rw [e];linarith) (by rw [e];linarith),symmSlope _ _ _ _ _ u]
  ring

theorem pref (s : Bool) (g : Good t z) (h : i ≤ n) :
    K n t z s false i = c t s false * (1-z^i) ∧
    K n t z s true i = c t s true * (z^(n-i+1)-z^(n+1)) := by
  induction i with
  | zero => simp [zeroK]
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have k (m : Bool) := cell (s:=s) g m (show i ≤ 2*n by omega)
      (le_refl (i:ℝ)) (by linarith) (show (i:ℝ) ≤ i+1 by linarith) le_rfl
    have e : n-i+1 = n-(i+1)+1+1 := by omega
    have u : n-i = n-(i+1)+1 := by omega
    rw [e,pow_succ] at q
    rw [Nat.cast_succ,pow_succ]
    have ka := k false
    have kb := k true
    simp only [slope,if_pos (show i<n by omega),w,W,Bool.false_eq_true,if_false,if_true] at ka kb
    rw [u] at kb
    exact ⟨by linarith only [ka,p],by linarith only [kb,q]⟩

theorem gap (s : Bool) (g : Good t z) (h : i ≤ n) :
    K n t z s false (L n-i) - K n t z s false i ≤ (t+1)*z^i ∧
    1-z ≤ K n t z s true (L n-i) - K n t z s true i := by
  have low : (i:ℝ) ≤ n := Nat.cast_le.mpr h
  have l : L n-n ≤ L n-i := by linarith
  have d := revDrop (!s) g false (Nat.cast_nonneg i) low
    (show (n:ℝ) ≤ L n by unfold L;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have k (m : Bool) := cell (s:=s) g m (show n ≤ 2*n by omega)
    (le_refl (n:ℝ)) (by linarith) (show (n:ℝ) ≤ n+1 by linarith) le_rfl
  have e : L n-n = (n:ℝ)+1 := by unfold L;ring
  simp only [slope,lt_self_iff_false,if_false,if_true,W] at k
  rw [e,Bool.not_not] at d
  have ka := k false
  have kb := k true
  simp at ka kb
  constructor
  · have p := (pref s g h).1
    have q := (pref (!s) g h).1
    have u := (pref s g (le_refl n)).1
    have v := (pref (!s) g (le_refl n)).1
    have r := pow_pos g.2.1 n
    have r' := mul_pos (mul_pos (zero_lt_one.trans g.1) g.2.1) r
    cases s <;> simp [c] at p q u v d ⊢ <;> linarith only [ka,d,p,q,u,v,r,r']
  · have a : K n t z s true i ≤ K n t z s true n := (tab n t z s).strict true |>.monotone low
    have b : K n t z s true (L n-n) ≤ K n t z s true (L n-i) :=
      (tab n t z s).strict true |>.monotone l
    rw [e] at b
    linarith only [a,b,kb]

theorem coeff (ht : 1<t) (s m : Bool) : 1 ≤ c t s m ∧ c t s m ≤ t := by
  unfold c; split <;> constructor <;> linarith

end
end Diode.Dual
