import OddPort
namespace Diode.Odd
noncomputable section
open Material Bands Filter Topology

def X (n i : ℕ) (x y : ℝ) : Pt := (i+1-x,L n-(i+1-y))
def M (n j : ℕ) (a : ℝ) : Pt := (j+a,L n-j)
def J (j : ℕ) : Pt := (j,j)
variable {i j n : ℕ} {x y a b t z f r u v : ℝ}

theorem dim (h : i<n) : 2*((i:ℝ)+1)+1 ≤ L n := by
  have e : (i:ℝ)+1 ≤ n := by exact_mod_cast h
  unfold L;linarith

theorem box (h : i < n) (hx : 0 ≤ x) (ux : x ≤ 1) (hy : 0 ≤ y) (uy : y ≤ 1) :
    InBox n (X n i x y) := by
  have l := dim h
  have p := Nat.cast_nonneg (α:=ℝ) i
  simp only [InBox,X]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem ext (h : j ≤ n) : (j:ℝ)+1 ≤ L n-j := by
  have k : (j:ℝ) ≤ n := Nat.cast_le.mpr h
  unfold L;linarith

theorem boxM (h : j ≤ n) (a₀ : 0 ≤ a) (a₁ : a ≤ 1) : InBox n (M n j a) := by
  have w := ext h
  have p := Nat.cast_nonneg (α:=ℝ) j
  simp only [InBox,M];exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem boxJ (h : j ≤ n) : InBox n (J j) := by
  have w := ext h
  have p := Nat.cast_nonneg (α:=ℝ) j
  exact ⟨p,by simp only [J];linarith,p,by simp only [J];linarith⟩

theorem falls (h : i < n) (g : Good t z) (x₀ : 0 ≤ x) (x₁ : x ≤ 1)
    (y₀ : 0 ≤ y) (y₁ : y ≤ 1) :
    let P := X n i x y
    let j := ((i+1:ℕ):ℝ)
    K n t z A j - K n t z A P.1 = t*W z i*x ∧
    K n t z B j - K n t z B P.1 = W z i*x ∧
    K n t z A P.2 - K n t z A (L n-j) = W z i*y ∧
    K n t z B P.2 - K n t z B (L n-j) = t*W z i*y := by
  have e (m : Material) (w : ℝ) (p : 0 ≤ w) (q : w ≤ 1) :=
    cell g m (show i ≤ 2*n by omega) (show (i:ℝ) ≤ i+1-w by linarith) (by linarith)
      (show (i:ℝ) ≤ i+1 by linarith) le_rfl
  have a (m : Material) := revDrop (n:=n) g m (show 0 ≤ (i:ℝ)+1-y by
    linarith [Nat.cast_nonneg (α:=ℝ) i]) (show (i:ℝ)+1-y ≤ i+1 by linarith)
    (by linarith [dim h,Nat.cast_nonneg (α:=ℝ) i])
  have p := e A x x₀ x₁
  have q := e B x x₀ x₁
  have r := e A y y₀ y₁
  have s := e B y y₀ y₁
  have b := a A
  have c := a B
  simp only [slope,if_pos h,flip,Three.flip,X,Nat.cast_add_one] at p q r s b c ⊢
  exact ⟨by linarith only [p],by linarith only [q],by linarith only [c,s],by linarith only [b,r]⟩

theorem pair (h : i<n) (g : Good t z) (x₁ : x ≤ 1) (y₁ : y ≤ 1)
    (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) (a : u < x) (b : v < y) (hr : 0 < r)
    (p : (x-u)*r < f*(t*(y-v))) (q : f*(y-v) < t*(x-u)*r) :
    Link n t z (X n i x y) (X n i u v) f r := by
  obtain ⟨ax,bx,ay,by'⟩ := falls h g (u₀.trans a.le) x₁ (v₀.trans b.le) y₁
  obtain ⟨au,bu,av,bv⟩ := falls h g u₀ (a.le.trans x₁) v₀ (b.le.trans y₁)
  have wp := mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 i)
  change 0 < W z i at wp
  apply mix (box h (u₀.trans a.le) x₁ (v₀.trans b.le) y₁)
    (box h u₀ (a.le.trans x₁) v₀ (b.le.trans y₁)) (by simp only [X];linarith) hr B A
  · unfold dx dy
    linarith only [mul_lt_mul_of_pos_left p wp,congrArg (fun w => w*r) bx,
      congrArg (fun w => w*r) bu,congrArg (fun w => f*w) by',congrArg (fun w => f*w) bv]
  · unfold dx dy
    linarith only [mul_lt_mul_of_pos_left q wp,congrArg (fun w => w*r) ax,
      congrArg (fun w => w*r) au,congrArg (fun w => f*w) ay,congrArg (fun w => f*w) av]

theorem entry (h : i<n) (ht : 1<t) (a₀ : 0 ≤ a) (a₁ : a < 1/2)
    (e : 1 < t*(1-2*a)) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z (M n i a) (X n i (1/2) (1/2)) 1 1 := by
  have eq : M n i a = X n i (1-a) 1 := by simp only [X,M];congr 1 <;> ring
  rw [eq]
  filter_upwards [ev ht] with z g
  apply pair h g <;> linarith

theorem smallGap (ht : 1<t) (i : ℕ) (hp : 0 < x) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), (t+1)*z^(i+1) < (t-1)*W z i*x := by
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ), (t+1)*z < (t-1)*(1-z)*x :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using mul_pos (sub_pos.mpr ht) hp)
  filter_upwards [h,Three.eventual_pos] with z e p
  rw [pow_succ];unfold W
  linarith only [mul_lt_mul_of_pos_right e (pow_pos p i)]

set_option maxHeartbeats 600000 in
theorem exitLink (h : i<n) (ht : 1<t) (x₀ : 0 < x) (x₁ : x ≤ 1)
    (y₀ : 0 < y) (y₁ : y ≤ 1) (hf : 0 < f) (hr : 0 < r) (eq : x*r=f*y)
    (Q : Pt) (hq : InBox n Q) (l : ((i+1:ℕ):ℝ) ≤ Q.1) (u : Q.1 ≤ L n-((i+1:ℕ):ℝ))
    (l' : ((i+1:ℕ):ℝ) ≤ Q.2) (u' : Q.2 ≤ L n-((i+1:ℕ):ℝ)) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z (X n i x y) Q f r := by
  filter_upwards [ev ht,smallGap ht i x₀,smallGap ht i y₀] with z g sx sy
  obtain ⟨ax,bx,ay,by'⟩ := falls h g x₀.le x₁ y₀.le y₁
  obtain ⟨ga,gb⟩ := gap g (show i+1≤n from h)
  have xa := (tab n t z).strict A |>.monotone l
  have xb := (tab n t z).strict B |>.monotone u
  have ya := (tab n t z).strict A |>.monotone l'
  have yb := (tab n t z).strict B |>.monotone u'
  have low : dx n t z (X n i x y) Q B < t*W z i*x := by
    unfold dx K; unfold K at gb bx
    linarith only [xb,gb,bx,sx]
  have high : dy n t z (X n i x y) Q A < t*W z i*y := by
    unfold dy K;unfold K at ga ay
    linarith only [ya,ga,ay,sy]
  have lx : t*W z i*x ≤ dx n t z (X n i x y) Q A := by
    unfold dx K;unfold K at ax;linarith only [xa,ax]
  have ly : t*W z i*y ≤ dy n t z (X n i x y) Q B := by
    unfold dy K;unfold K at by';linarith only [yb,by']
  have s : t*W z i*x*r=f*(t*W z i*y) := by
    linarith only [congrArg (fun w => t*W z i*w) eq]
  apply mix (box h x₀.le x₁ y₀.le y₁) hq
    (by simp only [X];rw [Nat.cast_add_one] at u';linarith) hr B A
  · exact (mul_lt_mul_of_pos_right low hr).trans_le (s.trans_le (mul_le_mul_of_nonneg_left ly hf.le))
  · exact (mul_lt_mul_of_pos_left high hf).trans_le (s.symm.trans_le (mul_le_mul_of_nonneg_right lx hr.le))
end
end Diode.Odd
