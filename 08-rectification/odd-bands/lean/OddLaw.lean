import ThreeFinite

/- Three rows on 2n+1 unit bands. K is the original Table.K.
   The fallback value one merely totalizes the parameterization. -/
namespace Diode.Odd
noncomputable section
open Material Bands Filter Topology
abbrev flip := Three.flip
def L (n : ℕ) : ℝ := 2*n+1
def W (z : ℝ) (i : ℕ) := (1-z)*z^i
def slope (n : ℕ) (t z : ℝ) (m : Material) (i : ℕ) : ℝ :=
  if i < n then
    match m with
    | A => t * W z i
    | B => W z i
    | C => W z (n-i)
  else if i = n then
    match m with
    | A | B => (t+1)*z^n
    | C => 1-z
  else
    match m with
    | A => W z (2*n-i)
    | B => t * W z (2*n-i)
    | C => W z (i-n)

def Good (t z : ℝ) := 1 < t ∧ 0 < z ∧ z < 1
def tab (n : ℕ) (t z : ℝ) : Table Material where
  N := 2*n+1
  pos := by omega
  T := fun i => i
  zero := Nat.cast_zero
  ordered := fun _ _ h => Nat.cast_lt.mpr h
  k := fun m i => if 1 < t ∧ 0 < z ∧ z < 1 then slope n t z m i else 1
  kp := by
    intro m i
    split
    next h =>
      have hp : 0 < t := zero_lt_one.trans h.1
      have hz := h.2.1
      have hu := sub_pos.mpr h.2.2
      cases m <;> unfold slope <;> split_ifs <;> simp only [W] <;> positivity
    exact one_pos

abbrev K (n : ℕ) (t z : ℝ) := (tab n t z).K
variable {n i : ℕ} {t z x y : ℝ}
theorem len (n : ℕ) (t z : ℝ) : (tab n t z).L = L n := by
  change ((2*n+1:ℕ):ℝ) = _
  simp [L]

theorem ev (ht : 1 < t) : ∀ᶠ z in 𝓝[>] (0:ℝ), Good t z := by
  filter_upwards [Three.eventual_pos,Three.near (f:=fun z => z) (g:=fun _ => 1)
    continuous_id continuous_const zero_lt_one] with z hz h using ⟨ht,hz,h⟩

theorem cell (g : Good t z) (m : Material) (hi : i ≤ 2*n)
    (a : (i:ℝ) ≤ x) (b : x ≤ i+1) (c : (i:ℝ) ≤ y) (d : y ≤ i+1) :
    K n t z m y - K n t z m x = slope n t z m i * (y-x) := by
  have e : (tab n t z).T (i+1) = (i:ℝ)+1 := Nat.cast_add_one i
  rw [(tab n t z).cell m (show i < 2*n+1 by omega) a (by rwa [e]) c (by rwa [e])]
  simp only [tab,if_pos (show 1<t ∧ 0<z ∧ z<1 from g)]

theorem symmSlope (n : ℕ) (t z : ℝ) (m : Material) (hi : i ≤ 2*n) :
    slope n t z (flip m) (2*n-i) = slope n t z m i := by
  rcases lt_trichotomy i n with h|h|h
  · have e : 2*n-(2*n-i) = i := by omega
    have d : 2*n-i-n=n-i := by omega
    cases m <;> simp [flip,Three.flip,slope,h,show ¬2*n-i<n by omega,
      show 2*n-i ≠ n by omega,e,d]
  · subst i
    cases m <;> simp [flip,Three.flip,slope,show 2*n-n=n by omega]
  · cases m <;> simp [flip,Three.flip,slope,not_lt.mpr h.le,h.ne',
      show 2*n-i<n by omega,show n-(2*n-i)=i-n by omega]

theorem zeroK (n : ℕ) (t z : ℝ) (m : Material) : K n t z m 0 = 0 := by
  let d := tab n t z
  suffices ∀ i, lines d.T (d.k m) i 0 = 0 from this d.N
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    have u : 0 ≤ d.T i := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le i))
    simp [lines,u,ih]

theorem revDrop (g : Good t z) (m : Material) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ L n) :
    K n t z (flip m) (L n-x) - K n t z (flip m) (L n-y) =
      K n t z m y - K n t z m x := by
  rcases b.eq_or_lt with h|h
  · simp [h]
  let d := tab n t z
  apply traverse (P := fun x y => K n t z (flip m) (L n-x) - K n t z (flip m) (L n-y) =
    K n t z m y - K n t z m x) (n:=2*n+1) d.ordered
    (fun _ _ _ _ _ p q => by linarith only [p,q]) _ (d.zero.trans_le a) h (c.trans (len n t z).ge)
  intro i hi x y l o r
  change (i:ℝ) ≤ x at l
  change y ≤ ((i+1:ℕ):ℝ) at r
  rw [Nat.cast_add_one] at r
  have u : i ≤ 2*n := by omega
  have e : ((2*n-i:ℕ):ℝ) = L n - i - 1 := by
    rw [Nat.cast_sub u,Nat.cast_mul,Nat.cast_ofNat];unfold L;ring
  rw [cell g m u l (o.le.trans r) (l.trans o.le) r,
    cell g (flip m) (show 2*n-i ≤ 2*n by omega) (by rw [e];linarith)
      (by rw [e];linarith) (by rw [e];linarith) (by rw [e];linarith),symmSlope _ _ _ _ u]
  ring

theorem pref (g : Good t z) (h : i ≤ n) :
    K n t z A i = t*(1-z^i) ∧ K n t z B i = 1-z^i ∧
    K n t z C i = z^(n-i+1)-z^(n+1) := by
  induction i with
  | zero => simp [zeroK]
  | succ i ih =>
    obtain ⟨p,q,r⟩ := ih (by omega)
    have k (m : Material) := cell g m (show i ≤ 2*n by omega)
      (le_refl (i:ℝ)) (by linarith) (show (i:ℝ) ≤ i+1 by linarith) le_rfl
    have e : n-i+1 = n-(i+1)+1+1 := by omega
    have u : n-i = n-(i+1)+1 := by omega
    simp only [slope,if_pos (show i<n by omega),W] at k
    rw [e,pow_succ] at r
    rw [Nat.cast_succ,pow_succ]
    have ka := k A
    have kb := k B
    dsimp only at ka kb
    refine ⟨by linarith only [ka,p],by linarith only [kb,q],?_⟩
    have w := k C
    dsimp only at w
    rw [u] at w
    linarith only [w,r]

theorem gap (g : Good t z) (h : i ≤ n) :
    K n t z A (L n-i) - K n t z A i = (t+1)*z^i ∧
    K n t z B (L n-i) - K n t z B i = (t+1)*z^i := by
  have low : (i:ℝ) ≤ n := Nat.cast_le.mpr h
  have d (m : Material) := revDrop (n:=n) g m (Nat.cast_nonneg i) low
    (by unfold L;linarith [Nat.cast_nonneg (α:=ℝ) n])
  have k (m : Material) := cell g m (show n ≤ 2*n by omega)
    (le_refl (n:ℝ)) (by linarith) (show (n:ℝ) ≤ n+1 by linarith) le_rfl
  have e : L n-n = (n:ℝ)+1 := by unfold L;ring
  simp only [slope,lt_self_iff_false,if_false,if_true] at k
  rw [e] at d
  obtain ⟨p,q,_⟩ := pref g h
  obtain ⟨r,s,_⟩ := pref g (le_refl n)
  have a := d A
  have b := d B
  simp only [flip,Three.flip] at a b
  have ka := k A
  have kb := k B
  dsimp only at ka kb
  constructor
  · linarith only [b,ka,p,r,q,s]
  · linarith only [a,kb,p,r,q,s]

end
end Diode.Odd
