import DualPort
namespace Diode.Dual
noncomputable section
open Bands Filter Topology

def X (n i : ℕ) (x y : ℝ) : Pt := (i+1-x,L n-(i+1-y))
def M (n j : ℕ) (a : ℝ) : Pt := (j+a,L n-j)
def J (j : ℕ) : Pt := (j,j)
variable {s : Bool} {i j n : ℕ} {x y a b t z f r u v : ℝ}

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

theorem falls (s m : Bool) (h : i < n) (g : Good t z) (x₀ : 0 ≤ x) (x₁ : x ≤ 1)
    (y₀ : 0 ≤ y) (y₁ : y ≤ 1) :
    let P := X n i x y
    let j := ((i+1:ℕ):ℝ)
    K n t z s m j - K n t z s m P.1 = c t s m*w n z m i*x ∧
    K n t z s m P.2 - K n t z s m (L n-j) = c t (!s) m*w n z m i*y := by
  have e (s : Bool) (v : ℝ) (p : 0 ≤ v) (q : v ≤ 1) :=
    cell (s:=s) g m (show i ≤ 2*n by omega) (show (i:ℝ) ≤ i+1-v by linarith) (by linarith)
      (show (i:ℝ) ≤ i+1 by linarith) le_rfl
  have a := revDrop (!s) (n:=n) g m (show 0 ≤ (i:ℝ)+1-y by
    linarith [Nat.cast_nonneg (α:=ℝ) i]) (show (i:ℝ)+1-y ≤ i+1 by linarith)
    (by linarith [dim h,Nat.cast_nonneg (α:=ℝ) i])
  have p := e s x x₀ x₁
  have q := e (!s) y y₀ y₁
  simp only [slope,if_pos h,X,Nat.cast_add_one,Bool.not_not] at p q a ⊢
  exact ⟨by linarith only [p],by linarith only [a,q]⟩

theorem weights (n i : ℕ) (m : Bool) (g : Good t z) : 0 < w n z m i :=
  mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 _)

theorem pair (h : i<n) (g : Good t z) (x₁ : x ≤ 1) (y₁ : y ≤ 1)
    (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) (a : u < x) (b : v < y) (hr : 0 < r)
    (p : (x-u)*r < f*(t*(y-v))) (q : f*(y-v) < t*(x-u)*r) :
    Link n t z s (X n i x y) (X n i u v) f r := by
  obtain ⟨ax,ay⟩ := falls s s h g (u₀.trans a.le) x₁ (v₀.trans b.le) y₁
  obtain ⟨bx,by'⟩ := falls s (!s) h g (u₀.trans a.le) x₁ (v₀.trans b.le) y₁
  obtain ⟨au,av⟩ := falls s s h g u₀ (a.le.trans x₁) v₀ (b.le.trans y₁)
  obtain ⟨bu,bv⟩ := falls s (!s) h g u₀ (a.le.trans x₁) v₀ (b.le.trans y₁)
  simp [c] at ax ay bx by' au av bu bv
  apply mix (box h (u₀.trans a.le) x₁ (v₀.trans b.le) y₁)
    (box h u₀ (a.le.trans x₁) v₀ (b.le.trans y₁)) (by simp only [X];linarith) hr (!s) s
  · unfold dx dy
    linarith only [mul_lt_mul_of_pos_left p (weights n i (!s) g),congrArg (fun w => w*r) bx,
      congrArg (fun w => w*r) bu,congrArg (fun w => f*w) by',congrArg (fun w => f*w) bv]
  · unfold dx dy
    linarith only [mul_lt_mul_of_pos_left q (weights n i s g),congrArg (fun w => w*r) ax,
      congrArg (fun w => w*r) au,congrArg (fun w => f*w) ay,congrArg (fun w => f*w) av]

theorem entry (h : i<n) (ht : 1<t) (a₀ : 0 ≤ a) (a₁ : a < 1/2)
    (e : 1 < t*(1-2*a)) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z s (M n i a) (X n i (1/2) (1/2)) 1 1 := by
  have eq : M n i a = X n i (1-a) 1 := by simp only [X,M];congr 1 <;> ring
  rw [eq]
  filter_upwards [ev ht] with z g
  apply pair h g <;> linarith

end
end Diode.Dual
