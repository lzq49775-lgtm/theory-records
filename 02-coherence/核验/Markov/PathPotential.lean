import FivePolygon
import Mathlib.Data.Fintype.List

/-! From the normalized polygon estimate to a simultaneous potential on all
ordered pairs of a finite set. No hypothesis about the existence of cycles
or decomposition of a flow is needed. -/
noncomputable section
namespace Five.Bridge
open Finset Real
set_option maxHeartbeats 1200000

variable {ι : Type*}

def walk (f : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 0
  | i, j::l => f i j + walk f j l

def finish : ι → List ι → ι
  | i, [] => i
  | _, j::l => finish j l

private lemma finish_last (i j : ι) (l : List ι) : finish i (l ++ [j]) = j := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih => exact ih k

private lemma walk_cut (f : ι → ι → ℝ) (i j : ι) (s t : List ι) :
    walk f i (s ++ j::t) = walk f i (s ++ [j]) + walk f j t := by
  induction s generalizing i with
  | nil => simp [walk]
  | cons k s ih => simp only [List.cons_append, walk, ih k, add_assoc]

/-- A longest-walk potential, with the sign convention of maximum cost.
Only the list of *destinations* must be duplicate-free in the maximum. -/
theorem potential (f : ι → ι → ℝ) [Fintype ι]
    (h : ∀ i s, (s ++ [i]).Nodup → walk f i (s ++ [i]) ≤ 0) :
    ∃ u : ι → ℝ, ∀ i j, f i j + u j ≤ u i := by
  classical
  let S := {l : List ι // l.Nodup}
  have hs : (univ : Finset S).Nonempty := ⟨⟨[],by simp⟩,mem_univ _⟩
  have best (i : ι) : ∃ l : S, ∀ t : S, walk f i t.val ≤ walk f i l.val := by
    obtain ⟨l,_,hl⟩ := exists_max_image univ (fun t : S => walk f i t.val) hs
    exact ⟨l,fun t => hl t (mem_univ _)⟩
  choose b hb using best
  refine ⟨fun i => walk f i (b i).val, ?_⟩
  intro i j
  dsimp only
  have hn := (b j).property
  by_cases hj : j ∈ (b j).val
  · obtain ⟨s,t,he⟩ := List.append_of_mem hj
    rw [he] at hn ⊢
    have hn' : (s ++ [j]).Nodup := by
      apply List.Nodup.of_append_left (l₂ := t)
      simpa only [List.append_assoc,List.singleton_append] using hn
    have hu : f i j + walk f j t ≤ walk f i (b i).val :=
      hb i ⟨j::t,hn.of_append_right⟩
    rw [walk_cut]
    linarith only [hu,h j s hn']
  · exact hb i ⟨j::(b j).val,List.nodup_cons.mpr ⟨hj,hn⟩⟩

def stretch (t : ℝ) (u : Pt) : Pt := (t*u.1,t*u.2)
def len (u v : Pt) := √(norm2 (v-u))

lemma norm2_nn (u : Pt) : 0 ≤ norm2 u := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma len_nn (u v : Pt) : 0 ≤ len u v := Real.sqrt_nonneg _
lemma len_sq (u v : Pt) : len u v ^ 2 = norm2 (v-u) := Real.sq_sqrt (norm2_nn _)
lemma len_symm (u v : Pt) : len u v = len v u := by
  unfold len
  congr 1
  simp only [norm2,Prod.fst_sub,Prod.snd_sub]
  ring
lemma len_self (u : Pt) : len u u = 0 := by simp [len,norm2]
lemma len_pos {u v : Pt} (h : u ≠ v) : 0 < len u v := by
  apply Real.sqrt_pos.mpr
  by_contra! h'
  apply h
  simp only [norm2,Prod.fst_sub,Prod.snd_sub] at h'
  exact Prod.ext (by nlinarith [sq_nonneg (v.2-u.2)]) (by nlinarith [sq_nonneg (v.1-u.1)])

variable (z : ι → Pt)

def per := walk (fun i j => len (z i) (z j))
def signed := walk (fun i j => wedge (z i) (z j))
def mass (l : List ι) := (l.map (fun i => norm2 (z i))).sum

/-- Produce a list in the representation used by Five.polygon. Zero-length
steps disappear, with their nonnegative contribution dropped from Q. -/
private lemma make_edges (t : ℝ) (ht : 0 < t) (i : ι) (l : List ι) :
    ∃ e : List Edge,
      (∀ a ∈ e, 0 < a.2 ∧ norm2 a.1 = a.2^2) ∧
      displacement e = stretch t (z (finish i l) - z i) ∧
      total e = t * per z i l ∧
      area e = t^2 * (signed z i l - wedge (z i) (z (finish i l))) ∧
      Q (stretch t (z (finish i l))) e ≤
        t^2 * (mass z l + norm2 (z i) - norm2 (z (finish i l))) := by
  induction l generalizing i with
  | nil =>
    refine ⟨[], ?_⟩
    simp [displacement,total,area,Q,finish,per,signed,mass,walk,stretch,wedge,mul_comm]
  | cons j l ih =>
    obtain ⟨e,hw,hd,hp,ha,hq⟩ := ih j
    have hm : mass z (j::l) = norm2 (z j) + mass z l := by simp [mass]
    have hp' : per z i (j::l) = len (z i) (z j) + per z j l := rfl
    have ha' : signed z i (j::l) = wedge (z i) (z j) + signed z j l := rfl
    simp only [finish,hm,hp',ha']
    by_cases hz : z i = z j
    · refine ⟨e,hw,?_,?_,?_,?_⟩
      · rw [hz,hd]
      · rw [hz,len_self,zero_add,hp]
      · rw [hz,show wedge (z j) (z j) = 0 by simp [wedge,mul_comm],zero_add,ha]
      · rw [hz]
        linarith only [hq,mul_nonneg (sq_nonneg t) (norm2_nn (z j))]
    · let a : Edge := (stretch t (z j-z i), t * len (z i) (z j))
      have hd' : displacement (a::e) = stretch t (z (finish j l) - z i) := by
        rw [displacement,hd]
        ext <;> simp [a,stretch] <;> ring
      refine ⟨a::e,?_,hd',?_,?_,?_⟩
      · rw [List.forall_mem_cons]
        refine ⟨⟨mul_pos ht (len_pos hz),?_⟩,hw⟩
        change norm2 (stretch t (z j-z i)) = (t * len (z i) (z j))^2
        rw [mul_pow,len_sq]
        unfold stretch norm2
        dsimp
        ring
      · rw [total,hp]
        dsimp [a]
        ring
      · rw [area,hd,ha]
        simp only [a,stretch,wedge,Prod.fst_sub,Prod.snd_sub]
        ring
      · rw [Q,hd']
        have he : norm2 (stretch t (z (finish j l)) - stretch t (z (finish j l)-z i))
            = t^2 * norm2 (z i) := by
          simp only [norm2,stretch,Prod.fst_sub,Prod.snd_sub]
          ring
        rw [he]
        linarith only [hq]

private lemma per_cases (i : ι) (l : List ι) :
    0 < per z i l ∨ per z i l = 0 ∧ signed z i l = 0 := by
  induction l generalizing i with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons j l ih =>
    change 0 < len (z i) (z j) + per z j l ∨
      len (z i) (z j) + per z j l = 0 ∧ wedge (z i) (z j) + signed z j l = 0
    rcases ih j with hp | ⟨hp,ha⟩
    · exact .inl (add_pos_of_nonneg_of_pos (len_nn _ _) hp)
    · by_cases h : z i = z j
      · right
        simp [h,len_self,hp,ha,wedge,mul_comm]
      · exact .inl (add_pos_of_pos_of_nonneg (len_pos h) hp.ge)

lemma kpos : 0 < k0 := by unfold k0; positivity

/-- Unnormalized closed walks, allowing repeated vertices, zero steps and
arbitrary orientation. The starting vertex is counted as the last arrival. -/
theorem closed_walk (i : ι) (l : List ι) (hc : finish i l = i) :
    signed z i l ^ 2 ≤ k0 * mass z l * per z i l ^ 2 := by
  rcases per_cases z i l with hp | ⟨hp,ha⟩
  · let t := (per z i l)⁻¹
    have ht : 0 < t := inv_pos.mpr hp
    obtain ⟨e,hw,hd,hl,ha,hq⟩ := make_edges z t ht i l
    rw [hc,sub_self,show stretch t 0 = 0 by simp [stretch]] at hd
    rw [hc,show wedge (z i) (z i) = 0 by simp [wedge,mul_comm],sub_zero] at ha
    rw [hc,add_sub_cancel_right] at hq
    have h := (Five.polygon e (stretch t (z i)) hd (hl.trans (inv_mul_cancel₀ hp.ne')) hw).trans
      (mul_le_mul_of_nonneg_left hq kpos.le)
    rw [sq_abs,ha] at h
    change (t ^ 2 * signed z i l) ^ 2 ≤ k0 * (t ^ 2 * mass z l) at h
    apply le_of_mul_le_mul_left _ (pow_pos ht 4)
    calc
      _ = (t ^ 2 * signed z i l) ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := by dsimp [t]; field_simp; ring
  · simp [hp,ha]

def cost (K : ℝ) (i j : ι) := wedge (z i) (z j) - K * len (z i) (z j)

private lemma walk_cost (K : ℝ) (i : ι) (l : List ι) :
    walk (cost z K) i l = signed z i l - K * per z i l := by
  induction l generalizing i with
  | nil => simp [walk,per,signed]
  | cons j l ih =>
    rw [walk,ih]
    simp only [cost,signed,per,walk]
    ring

variable [Fintype ι]
def allMass := ∑ i, norm2 (z i)

theorem polygon_potential :
    ∃ u : ι → ℝ, ∀ i j,
    |wedge (z i) (z j) + (u j - u i)| ≤ √(k0 * allMass z) * len (z i) (z j) := by
  classical
  let K := √(k0 * allMass z)
  have hmass : 0 ≤ allMass z := sum_nonneg (fun _ _ => norm2_nn _)
  have hk : K ^ 2 = k0 * allMass z := Real.sq_sqrt (mul_nonneg kpos.le hmass)
  have hcost (i : ι) (s : List ι) (hs : (s ++ [i]).Nodup) :
      walk (cost z K) i (s ++ [i]) ≤ 0 := by
    let l := s ++ [i]
    have hm : mass z l ≤ allMass z := by
      rw [mass,← List.sum_toFinset _ hs]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm2_nn _)
    have hp : 0 ≤ per z i l := (per_cases z i l).elim le_of_lt (fun h => h.1.ge)
    have ha : signed z i l ^ 2 ≤ (K * per z i l) ^ 2 := by
      rw [mul_pow,hk]
      exact (closed_walk z i l (finish_last _ _ _)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm kpos.le) (sq_nonneg _))
    have he := sq_le_sq.mp ha
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp)] at he
    rw [walk_cost]
    exact sub_nonpos.mpr ((le_abs_self _).trans he)
  obtain ⟨u,hu⟩ := potential _ hcost
  refine ⟨u, fun i j => ?_⟩
  have a := hu i j
  have b := hu j i
  unfold cost at a b
  rw [len_symm (z j),show wedge (z j) (z i) = -wedge (z i) (z j) by unfold wedge; ring] at b
  change |wedge (z i) (z j) + (u j - u i)| ≤ K * len (z i) (z j)
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
end Five.Bridge
