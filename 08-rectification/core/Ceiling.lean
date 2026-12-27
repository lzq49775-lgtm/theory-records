import DoubleGain
import Patch

/-!
An analytic bound matching the limiting performance of the six-edge bridge.
Two strips divided by y = d use different conductivity envelopes. The bound
applies to all finite networks, including edges whose two current signs differ.
-/
namespace Diode.Ceiling
noncomputable section
open Aux Patch Material
open Family (a d L K)

variable {h : ℝ}

def s (h : ℝ) := 4*h^2
def b (h : ℝ) := L h - a h
def p (h : ℝ) := h*b h
def D (h : ℝ) := p h * a h

def hotF (h x y : ℝ) := p h * (2*h*(L h-y) - K h B x)
def hotG (h y : ℝ) := p h*h^2*(L h-y)
def coolF (h x y : ℝ) := D h + s h*(h^3*(L h-x) - 2*h*K h C y)
def coolG (h y : ℝ) := h*D h + s h*h^2*(K h C (d h) - K h C y)
def top (h x y : ℝ) := max 0 (hotF h x y)
def bot (h x y : ℝ) := max (top h x (d h)) (min (D h) (coolF h x y))
def W (h : ℝ) : Field := fun x y =>
  if d h ≤ y then (top h x y,hotG h y) else (bot h x y,coolG h y)

private theorem base (hh : 1 < h) :
    0 < h ∧ 0 < a h ∧ a h < d h ∧ d h < L h ∧ 0 < s h ∧ 0 < p h ∧
    0 < D h ∧ 0 ≤ h^3-1 := by
  have ht := (Family.family_match hh)
  have hh' : 0 < h := lt_trans zero_lt_one hh
  have ha : 0 < a h := by unfold a; positivity
  have had : a h < d h := by unfold d; exact lt_add_of_pos_right _ (by positivity)
  have hdl : d h < L h := by unfold L; exact lt_add_of_pos_right _ (by positivity)
  have hp : 0 < p h := mul_pos hh' (sub_pos.mpr (had.trans hdl))
  exact ⟨hh',ha,had,hdl,by unfold s; positivity,hp,mul_pos hp ha,ht.hq⟩

private theorem strict (hh : 1 < h) (m : Material) : StrictMono (K h m) := by
  obtain ⟨_,_,o,_,_,_,_,q⟩ := base hh
  exact law_strict o.le q m

private theorem bounds (hh : 1 < h) (x X : ℝ) (hx : x ≤ X) :
    X-x ≤ K h B X - K h B x ∧
    K h B X - K h B x ≤ K h C X - K h C x ∧
    K h C X - K h C x ≤ h^3*(X-x) := by
  obtain ⟨_,_,o,_,_,_,_,q⟩ := base hh
  have hr := mul_le_mul_of_nonneg_left (ramp_mono o.le hx) q
  have hq := mul_le_mul_of_nonneg_left (hp_mono (d h) hx) q
  have ht : hp (a h) X - hp (a h) x ≤ X-x := by
    rcases le_total X (a h) with hu|hu
    · rw [hp_low hu,hp_low (hx.trans hu)];linarith
    · rw [hp_high hu]
      have t : x-a h ≤ hp (a h) x := le_max_left _ _
      linarith
  simp only [K,law,ramp] at hr ⊢
  exact ⟨by linarith only [hr],by linarith only [hq],
    by linarith only [mul_le_mul_of_nonneg_left ht q]⟩

private theorem first (hh : 1 < h) (m : Material) :
    ∃ w, 0 < w ∧ (∀ x X, x ≤ X → w*(K h m X-K h m x) ≤ K h B X-K h B x) ∧
      ∀ y Y, d h ≤ y → y ≤ Y → Y ≤ L h → Y-y ≤ w*(K h m Y-K h m y) := by
  obtain ⟨h₀,_,had,_,_,_,_,_⟩ := base hh
  cases m with
  | A =>
    exact ⟨1,zero_lt_one,fun x X u => by rw [one_mul];exact (bounds hh x X u).1,
      fun _ _ _ _ _ => by rw [one_mul];exact le_rfl⟩
  | B =>
    exact ⟨1,zero_lt_one,fun _ _ _ => by rw [one_mul],
      fun y Y _ u _ => by rw [one_mul];exact (bounds hh y Y u).1⟩
  | C =>
    refine ⟨1/h^3,by positivity,?_,?_⟩
    · intro x X u
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < h^3),mul_comm _ (h^3)]
      exact (bounds hh x X u).2.2.trans (mul_le_mul_of_nonneg_left
        (bounds hh x X u).1 (by positivity))
    · intro y Y hy u _
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : 0 < h^3)]
      simp only [K,law,hp_high (had.le.trans hy),hp_high ((had.le.trans hy).trans u)]
      linarith

private theorem second (hh : 1 < h) (m : Material) :
    ∃ w, 0 < w ∧ (∀ x X, x ≤ X → w*(K h m X-K h m x) ≤ h^3*X-h^3*x) ∧
      ∀ y Y, 0 ≤ y → y ≤ Y → Y ≤ d h → K h C Y-K h C y ≤ w*(K h m Y-K h m y) := by
  have h₀ := (base hh).1
  cases m with
  | A =>
    exact ⟨h^3,by positivity,fun _ _ _ => by rw [← mul_sub];exact le_rfl,
      fun y Y _ u _ => (bounds hh y Y u).2.2⟩
  | B =>
    refine ⟨1,zero_lt_one,?_,?_⟩
    · intro x X u
      rw [one_mul,← mul_sub]
      exact (bounds hh x X u).2.1.trans (bounds hh x X u).2.2
    · intro y Y _ u hy
      simp only [one_mul,K,law,ramp,hp_low hy,hp_low (u.trans hy),sub_zero,le_refl]
  | C =>
    exact ⟨1,zero_lt_one,fun x X u => by rw [one_mul,← mul_sub];exact (bounds hh x X u).2.2,
      fun _ _ _ _ _ => by rw [one_mul]⟩

private theorem firstGood (hh : 1 < h) (m : Material) :
    Good (K h m) (top h) (hotG h) (L h) (d h) (L h) := by
  obtain ⟨_,_,_,_,_,hp,_,_⟩ := base hh
  obtain ⟨w,hw,hx,hy⟩ := first hh m
  have hk := (strict hh m).monotone
  have hg : Antitone (hotG h) := fun x y u =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left u _) (by positivity)
  have g := scaled (L := L h) (U := K h B) (B := fun v => v) hk monotone_id hw
    (fun _ _ _ o _ => hx _ _ o) hy
    h (p h*(2*h*L h)) (p h*h^2*L h) hp.le
  have t : Good (K h m) (hotF h) (hotG h) (L h) (d h) (L h) := by
    apply Safe.congr g
    intro x y _ _ _ _
    simp only [pair,hotF,hotG]
    congr 1 <;> ring
  exact (flat hk hg (B := fun _ => (0:ℝ)) (fun _ _ _ => le_rfl)).sup t

private theorem secondGood (hh : 1 < h) (m : Material) :
    Good (K h m) (bot h) (coolG h) (L h) 0 (d h) := by
  obtain ⟨_,_,_,_,hs,hp,_,_⟩ := base hh
  obtain ⟨w,hw,hx,hy⟩ := second hh m
  have hk := (strict hh m).monotone
  have hc := (strict hh C).monotone
  have hg : Antitone (coolG h) := by
    intro x y u
    unfold coolG
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hc u) _) (by positivity))
  have g := scaled (L := L h) (U := fun u => h^3*u) (B := K h C) hk hc hw
    (fun _ _ _ o _ => hx _ _ o) hy
    h (D h+s h*h^3*L h) (h*D h+s h*h^2*K h C (d h)) hs.le
  have t : Good (K h m) (coolF h) (coolG h) (L h) 0 (d h) := by
    apply Safe.congr g
    intro x y _ _ _ _
    simp only [pair,coolF,coolG]
    congr 1 <;> ring
  have hb : Antitone (fun x => top h x (d h)) := by
    intro x y u
    apply max_le_max le_rfl
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((strict hh B).monotone u) _) hp.le
  exact (flat hk hg hb).sup ((flat hk hg (B := fun _ => D h) (fun _ _ _ => le_rfl)).inf t)



private theorem joinF (hh : 1 < h) (x : ℝ) :
    bot h x (d h) = top h x (d h) := by
  obtain ⟨_,_,had,_,hs,hp,_,_⟩ := base hh
  have q : coolF h x (d h) = s h*h^3*(a h-x) := by
    simp only [coolF,K,law,hp_high had.le]
    simp only [D,p,b,s,L,d,a]
    ring
  unfold bot
  apply max_eq_left
  rcases le_total x (a h) with u|u
  · apply (min_le_left _ _).trans
    apply le_trans _ (le_max_right _ _)
    have t : K h B x = x := by
      simp [K,law,ramp,hp_low u,hp_low (u.trans had.le)]
    unfold D hotF
    rw [t]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have e : 2*h*(L h-d h) = 2*a h := by unfold L a;ring
    rw [e]
    linarith
  · apply (min_le_right _ _).trans
    apply le_trans _ (le_max_left _ _)
    rw [q]
    have ht := (base hh).1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr u)

private theorem joinG (h : ℝ) : coolG h (d h) = hotG h (d h) := by
  simp only [coolG,hotG,D,p,b,s,L,d,a]
  ring

theorem safe (hh : 1 < h) (m : Material) :
    Safe (K h m) (W h) 0 (L h) 0 (L h) := by
  apply safe_stack (e := d h) (strict hh m) (continuous_law _ _ _ m)
  · apply Safe.congr (secondGood hh m)
    intro x y _ _ _ t
    rcases t.eq_or_lt with rfl|t
    · simp only [W,pair,if_pos le_rfl,joinF hh,joinG]
    · simp only [W,pair,if_neg (not_le.mpr t)]
  · apply Safe.congr (firstGood hh m)
    intro x y _ _ t _
    simp only [W,pair,if_pos t]

theorem terms (hh : 1 < h) :
    W h 0 (L h) = (0,0) ∧ W h (L h) 0 = (D h,2*h*D h) := by
  obtain ⟨h₀,ha,had,hd,_,hp,hD,_⟩ := base hh
  have h₁ := ha.trans had
  have h₂ := had.trans hd
  have b₀ : K h B 0 = 0 := by simp [K,law,ramp,hp_low ha.le,hp_low h₁.le]
  have c₀ : K h C 0 = 0 := by simp [K,law,hp_low ha.le]
  have u : coolF h (L h) 0 = D h := by
    simp only [coolF,c₀,s,D,p,b,L,d,a]
    ring
  have v : coolG h 0 = 2*h*D h := by
    simp only [coolG,c₀]
    simp only [K,law,hp_high had.le]
    simp only [s,D,p,b,L,d,a]
    ring
  have t : top h (L h) (d h) ≤ D h := by
    apply max_le hD.le
    have z := (strict hh B).monotone h₂.le
    have w : K h B (a h) = a h := by simp [K,law,ramp,hp_low had.le,hp_low (le_refl (a h))]
    rw [w] at z
    have e : 2*h*(L h-d h) = 2*a h := by unfold L a;ring
    unfold hotF D
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [e]
    linarith
  constructor
  · simp [W,hd.le,top,hotF,hotG,b₀]
  · simp only [W,if_neg (not_le.mpr h₁),bot,u,v,min_self,
      max_eq_right t]

theorem upper {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}
    (hh : 1 < h) (net : Device (K h) (L h) lo hi u v es f r) : f ≤ (2*h)*r := by
  have k := net.secant (fun x y => (W h x y).1) (fun x y => (W h x y).2)
    (fun m _ _ _ _ hx hy => safe hh m hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)
  simp only [(terms hh).1,(terms hh).2, sub_zero] at k
  apply le_of_mul_le_mul_right _ (base hh).2.2.2.2.2.2.1
  linarith only [k]

theorem universal (hh : 1 < h) {R : ℝ} (dev : Achievable (K h) (L h) R) : R ≤ 2*h := by
  obtain ⟨V,lo,hi,u,v,es,f,r,net,hf,hr,rfl⟩ := dev
  exact ratio_le hf hr (upper hh net) (upper hh net.flip)

/-- Uniform sharp factor over h. The witness for every positive tolerance
is a finite six-edge device, while the upper bound needs no size limit. -/
theorem sharp_factor :
    (∀ h : ℝ, 1 < h → ∀ R : ℝ, Achievable (K h) (L h) R → R/h ≤ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h R : ℝ, 1 < h ∧ Achievable (K h) (L h) R ∧ 2-ε < R/h) := by
  constructor
  · intro h hh R net
    exact (div_le_iff₀ (lt_trans zero_lt_one hh)).mpr (universal hh net)
  · intro ε he
    let t := 2 + 3/ε
    have p : 0 < 3/ε := by positivity
    have ht : 2 ≤ t := le_add_of_nonneg_right p.le
    have he' : 3/ε < t := lt_add_of_pos_left _ (by norm_num)
    exact ⟨t^2,DoubleGain.F t/DoubleGain.Q t,
      by nlinarith [sq_nonneg (t-2)],(DoubleGain.factor_two ht).1,
      (DoubleGain.arbitrarily_close he ht he').1⟩

end
end Diode.Ceiling
