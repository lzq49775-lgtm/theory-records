import ThreeLaw

/-! Independent check of the exact series-parallel denominator for the
three-row construction. No property of the branching network is used. -/
namespace Diode.Three.Exact
open Material Bands
noncomputable section
variable {t z s x X : ℝ}

private def first (t z s x : ℝ) :=
  if t*x ≤ s then 3 - t*x/s else 2 - (t*x-s)/(s*z)

private def path (t z s x : ℝ) :=
  if x ≤ 1 then first t z s x else
  if x ≤ 2 then 3/2 + (3/2-x)/s else 3-first t z s (3-x)

private structure Data (t z s : ℝ) : Prop where
  ht : 1 < t
  hz : 0 < z
  hz' : z ≤ 1
  hs : 1 < s
  eq : s*(2+z) = 2*t+z

private theorem Data.sp (h : Data t z s) : 0 < s := zero_lt_one.trans h.hs
private theorem Data.tp (h : Data t z s) : 0 < t := zero_lt_one.trans h.ht

private theorem first_one (h : Data t z s) :
    first t z s 1 = 3/2 + (3/2-1)/s := by
  have st : s < t := by nlinarith only [h.eq,mul_pos (sub_pos.mpr h.hs) h.hz]
  rw [first, if_neg (by linarith : ¬ t * 1 ≤ s)]
  have hs := h.sp
  have hz := h.hz
  field_simp
  linarith only [congrArg (fun x : ℝ => s*x) h.eq]

private theorem center_path (h : Data t z s) (lo : 1 ≤ x) (hi : x ≤ 2) :
    path t z s x = 3/2 + (3/2-x)/s := by
  rcases lo.eq_or_lt with rfl|k
  · simp [path,first_one h]
  simp [path,not_le.mpr k,hi]

private theorem path_symm (h : Data t z s) (hi : x ≤ 1) :
    path t z s (3-x) = 3-path t z s x := by
  rcases hi.eq_or_lt with rfl|k
  · rw [center_path h (by norm_num : (1:ℝ) ≤ 3-1) (by norm_num : (3:ℝ)-1 ≤ 2),
        center_path h le_rfl (by norm_num : (1:ℝ) ≤ 2)]
    ring
  rw [path,if_neg (by linarith : ¬ 3-x ≤ 1),if_neg (by linarith : ¬ 3-x ≤ 2),
      sub_sub_cancel, path, if_pos hi]

private def Decr (g : ℝ → ℝ) (a b : ℝ) :=
  ∀ x X, a ≤ x → x ≤ X → X ≤ b → g X ≤ g x

private theorem join {g : ℝ → ℝ} {a b c : ℝ}
    (p : Decr g a b) (q : Decr g b c) : Decr g a c := by
  intro x X u o v
  rcases le_total X b with m|m
  · exact p x X u o m
  rcases le_total b x with n|n
  · exact q x X n o v
  exact (q b X le_rfl m v).trans (p x b u n le_rfl)

private def value (t z s : ℝ) (m : Material) (x : ℝ) :=
  K t z m x + s*K t z m (path t z s x)

private theorem outside (h : Data t z s) (m : Material) :
    Decr (value t z s m) 0 1 := by
  have H := h.ht
  have Z := h.hz
  have hs := h.sp
  have st : s < t := by nlinarith only [h.eq,mul_pos (sub_pos.mpr h.hs) Z]
  have b : s/t ≤ 1 := (div_le_one h.tp).mpr st.le
  apply join (b := s/t)
  · have form (y : ℝ) (u : y ≤ s/t) :
        value t z s m y = left t z m*y +
          s*(left t z m + mid z m + left t z (flip m)) - left t z (flip m)*(t*y) := by
      have q := u.trans b
      have e : t*y ≤ s := by rw [mul_comm]; exact (le_div_iff₀ h.tp).mp u
      have k := (div_le_one hs).mpr e
      rw [value, low q,path,if_pos q,first,if_pos e,high (by linarith : 2 ≤ 3-t*y/s)]
      field_simp
      ring
    intro x X _ o v
    rw [form X v, form x (o.trans v)]
    have c : left t z m ≤ left t z (flip m)*t := by
      cases m <;> simp only [left,flip] <;> nlinarith
    linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr o)]
  · have form (y : ℝ) (u : s/t ≤ y) (v : y ≤ 1) :
        z*value t z s m y = z*left t z m*y +
         z*s*(left t z m + mid z m) - mid z m*(t*y-s) := by
      have e : s ≤ t*y := by rw [mul_comm]; exact (div_le_iff₀ h.tp).mp u
      have q : first t z s y = 2 - (t*y-s)/(s*z) := by
        rcases e.eq_or_lt with eq|l
        · norm_num [first, ← eq, hs.ne']
        exact if_neg (not_le.mpr l)
      have r : (t*y-s)/(s*z) ≤ 1 := by
        apply (div_le_one (mul_pos hs Z)).mpr
        linarith only [h.eq, mul_le_mul_of_nonneg_left v h.tp.le, Z, mul_pos hs Z]
      have d := div_nonneg (sub_nonneg.mpr e) (mul_pos hs Z).le
      rw [value,low v,path,if_pos v,q,center (by linarith : 1 ≤ 2 - (t*y-s)/(s*z))
        (by linarith : 2 - (t*y-s)/(s*z) ≤ 2)]
      field_simp
      ring
    intro x X u o v
    apply le_of_mul_le_mul_left _ Z
    rw [form X (u.trans o) v,form x u (o.trans v)]
    have c : z*left t z m ≤ mid z m*t := by
      have := h.hz'
      cases m <;> simp only [left,mid] <;> nlinarith
    linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr o)]


private theorem whole (h : Data t z s) (m : Material) :
    Decr (value t z s m) 0 3 := by
  apply join (outside h m)
  apply join (b := 2)
  · have eq (y : ℝ) (u : 1 ≤ y) (v : y ≤ 2) :
        value t z s m y = (1+s)*(left t z m + mid z m/2) := by
      have hs := h.sp
      have w := h.hs
      have p : -(1/2) ≤ (3/2-y)/s := (le_div_iff₀ hs).mpr (by linarith)
      have q : (3/2-y)/s ≤ 1/2 := (div_le_iff₀ hs).mpr (by linarith)
      rw [value,center u v,center_path h u v,center
        (by linarith : 1 ≤ 3/2 + (3/2-y)/s) (by linarith : 3/2 + (3/2-y)/s ≤ 2)]
      field_simp
      ring
    intro x X u o v
    exact (eq X (u.trans o) v).trans_le (eq x u (o.trans v)).ge
  · have sym (y : ℝ) (u : 2 ≤ y) :
        value t z s m y = (1+s)*K t z (flip m) 3 - value t z s (flip m) (3-y) := by
      have v : 3-y ≤ 1 := by linarith
      have e := path_symm h v
      rw [sub_sub_cancel] at e
      have law (r : ℝ) : K t z m (3-r) = K t z (flip m) 3-K t z (flip m) r := by
        have a := reflected t z (flip m) r
        cases m <;> exact a
      have y' := law (3-y)
      rw [sub_sub_cancel] at y'
      rw [value,value,e,y',law]
      ring
    intro x X u o v
    rw [sym X (u.trans o),sym x u]
    exact sub_le_sub_left (outside h (flip m) (3-X) (3-x)
      (by linarith) (by linarith) (by linarith)) _

private theorem ceiling (ht : 1 < t) (hz : 0 < z) (h : Data t z s) {f r : ℝ}
    (p : SP (table ht hz).K 0 3 3 0 f r) : f ≤ s*r := by
  have bounds (y : ℝ) (u : 0 ≤ y) (v : y ≤ 3) : 0 ≤ path t z s y := by
    have endp : path t z s 3 = 0 := by norm_num [path,first,h.sp.le]
    apply le_of_not_gt
    intro a
    have g := whole h A y 3 u v le_rfl
    have k : K t z A y ≤ K t z A 3 := by
      rw [← primitive ht hz A u, ← primitive ht hz A (by norm_num : (0:ℝ) ≤ 3)]
      exact (table ht hz).strict A |>.monotone v
    have b : K t z A (path t z s y) < K t z A 0 := by
      rw [low (by linarith : path t z s y ≤ 1),low (by norm_num : (0:ℝ) ≤ 1)]
      exact mul_lt_mul_of_pos_left a h.tp
    unfold value at g
    rw [endp] at g
    exact (not_lt_of_ge g) (add_lt_add_of_le_of_lt k (mul_lt_mul_of_pos_left b h.sp))
  apply p.localCompare (a := 0) (b := 3) (table ht hz).strict h.sp (path t z s)
  · intro m x X u o v
    rw [primitive ht hz m (u.trans o), primitive ht hz m (bounds X (u.trans o) v),
        primitive ht hz m u,primitive ht hz m (bounds x u (o.trans v))]
    exact whole h m x X u o v
  · exact le_rfl
  · exact le_rfl
  · norm_num
  · simp [path,first,h.sp.le]
  · exact bounds 3 (by norm_num) le_rfl

/-- The exact denominator uses the actual material table for both biases. -/
theorem optimal (ht : 1 < t) (hz : 0 < z) (hz' : z ≤ 1) :
    (table ht hz).Optimal ((2*t+z)/(2+z)) := by
  let s := (2*t+z)/(2+z)
  have den : 0 < 2+z := by linarith
  have h : Data t z s :=
    ⟨ht,hz,hz',(one_lt_div den).mpr (by linarith),div_mul_cancel₀ _ den.ne'⟩
  unfold Table.Optimal
  rw [length]
  refine ⟨h.sp, ?_, fun _ _ p a b => ratio_le a b (ceiling ht hz h p) (ceiling ht hz h p.flip)⟩
  have hw : 0 < 2/(2+z) := by positivity
  have h0 : (0:ℝ) ≤ 3/2 := by norm_num
  have h3 : (0:ℝ) ≤ 3 := by norm_num
  apply SeriesOnly.join (z := 3/2) (t := 3/2)
  · convert SeriesOnly.link (K := (table ht hz).K) A _ hw 0 (3/2) 3 (3/2) using 1 <;>
      simp only [primitive ht hz _ h0,primitive ht hz _ h3,primitive ht hz _ (le_refl (0:ℝ)),
        center (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 ≤ 2),
        low (by norm_num : (0:ℝ) ≤ 1), high (by norm_num : (2:ℝ) ≤ 3),left,mid,flip] <;>
      field_simp <;> ring
  · convert SeriesOnly.link (K := (table ht hz).K) B _ hw (3/2) 3 (3/2) 0 using 1 <;>
      simp only [primitive ht hz _ h0,primitive ht hz _ h3,primitive ht hz _ (le_refl (0:ℝ)),
        center (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 ≤ 2),
        low (by norm_num : (0:ℝ) ≤ 1), high (by norm_num : (2:ℝ) ≤ 3),left,mid,flip] <;>
      field_simp <;> ring

end
end Diode.Three.Exact

#print axioms Diode.Three.Exact.optimal
