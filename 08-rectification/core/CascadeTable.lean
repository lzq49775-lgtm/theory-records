import NetworkLimit
import Cascade

/-!
Identification of the two explicit primitives with columns of a finite
table. A single temperature scaling gives width 4t² to every band.
-/
namespace Diode.Cascade
noncomputable section
open Ports Material Bands

variable {t l r x X : ℝ} {n i j : ℕ}

def slope (_t : ℝ) (n : ℕ) (q l r : ℝ) (j : ℕ) :=
  if j < n then l*q^j else r*q^(2*n-1-j)

def name : Bool → Material
  | true => A
  | false => B

def label : Material → Bool
  | A | C => true
  | B => false

def table (ht : 16 ≤ t) (i : ℕ) : Table Bool where
  N := 2*(i+1)
  pos := by omega
  T := cut t
  zero := by simp [cut]
  ordered := cut_mono ht
  k := fun z j => if z then slope t (i+1) (g t) t 1 j else slope t (i+1) (1/g t) 1 t j
  kp := by
    intro m j
    obtain ⟨_,_,_,_,_⟩ := positive ht
    cases m <;> simp only [Bool.false_eq_true,if_false,if_true,slope] <;> split <;> positivity

theorem length (ht : 16 ≤ t) (i : ℕ) : (table ht i).L = size t (i+1) := by
  change cut t (2*(i+1)) = size t (i+1)
  simp only [size,cut,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem mirrorCut (t : ℝ) (h : j ≤ 2*n) :
    cut t (2*n-j) = size t n-cut t j := by
  simp only [cut,size,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem increment (ht : 16 ≤ t) (q l r : ℝ) (hj : j < 2*n)
    (a : cut t j ≤ x) (o : x < X) (b : X ≤ cut t (j+1)) :
    lawAt t n q l r X - lawAt t n q l r x = slope t n q l r j * (X-x) := by
  unfold slope
  split
  next h => exact (cellMass ht h q l r x X a (o.le.trans b) (a.trans o.le) b).1
  next h =>
    have k : 2*n-1-j < n := by omega
    have e : cut t (2*n-1-j) = size t n-cut t (j+1) := by
      rw [show 2*n-1-j = 2*n-(j+1) by omega]
      exact mirrorCut t hj
    have f : cut t (2*n-1-j+1) = size t n-cut t j := by
      rw [show 2*n-1-j+1=2*n-j by omega]
      exact mirrorCut t hj.le
    have u := (cellMass ht k q l r (size t n-X) (size t n-x)
      (by rw [e];linarith) (by rw [f];linarith)
      (by rw [e];linarith) (by rw [f];linarith)).2
    rw [sub_sub_cancel,sub_sub_cancel] at u
    linarith only [u]

theorem same (ht : 16 ≤ t) (i : ℕ) (m : Bool) (hx : 0 ≤ x) (hx' : x ≤ size t (i+1)) :
    (table ht i).K m x = lib t (i+1) t 1 (name m) x := by
  let d := table ht i
  let k := lib t (i+1) t 1 (name m)
  have z : d.K m 0 = k 0 := by
    have a (n : ℕ) : lines d.T (d.k m) n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have u : 0 ≤ d.T n := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le n))
        simp [lines,u,ih]
    have b : k 0 = 0 := by
      cases m <;> simp only [k,name,lib,left t _ _ _ (cut_nonneg t (i+1)),geom_zero ht,mul_zero]
    rw [b];exact a _
  rcases hx.eq_or_lt with h|h
  · subst x;exact z
  have u : d.K m x-d.K m 0=k x-k 0 := by
    have b : x ≤ d.L := hx'.trans (length ht i).ge
    apply traverse (P := fun a b => d.K m b - d.K m a = k b-k a)
      d.ordered _ _ d.zero.le h b
    · intro a b c _ _ r s;linarith only [r,s]
    intro j hj a b l o r
    rw [d.cell m hj l (o.le.trans r) (l.trans o.le) r]
    cases m with
    | true => exact (increment ht (g t) t 1 (n:=i+1) hj l o r).symm
    | false => exact (increment ht (1/g t) 1 t (n:=i+1) hj l o r).symm
  exact sub_left_inj.mp (by rwa [z] at u : d.K m x-k 0=k x-k 0)

theorem sameLabel (ht : 16 ≤ t) (i : ℕ) (m : Material)
    (hx : 0 ≤ x) (hx' : x ≤ size t (i+1)) :
    (table ht i).K (label m) x = lib t (i+1) t 1 m x := by
  rw [same ht i (label m) hx hx']
  cases m <;> rfl

theorem tableLimit (ht : 16 ≤ t) (i : ℕ) {f r : ℝ}
    (h : SP (table ht i).K 0 (table ht i).L (table ht i).L 0 f r) : f ≤ t*r := by
  rw [length ht i] at h
  have a := size_pos ht (Nat.succ_pos i)
  apply h.localCompare (table ht i).strict (positive ht).1 (fun z => size t (i+1)-z)
    (a := 0) (b := size t (i+1)) _ le_rfl le_rfl a.le (by simp) (by simp)
  intro m s u hs e hu
  rw [same ht i m (hs.trans e) hu,same ht i m hs (e.trans hu),
    same ht i m (sub_nonneg.mpr hu) (sub_le_self _ (hs.trans e)),
    same ht i m (sub_nonneg.mpr (e.trans hu)) (sub_le_self _ hs)]
  have k : slopes t t 1 := Or.inl ⟨rfl,rfl⟩
  cases m with
  | true => exact wall ht (positive ht).2.2.1 k (i+1) e
  | false => exact wall ht (positive ht).2.2.2.1 k.flip (i+1) e

end
end Diode.Cascade

