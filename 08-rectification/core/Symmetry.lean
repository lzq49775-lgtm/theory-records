import Pairs

/-! Interchange the two terminal experiments. The ratio below is total
larger current divided by total smaller current. -/
namespace Diode
noncomputable section

variable {K : Material → ℝ → ℝ} {x X y Y f r L q : ℝ}

theorem SP.flip {ι : Type} {J : ι → ℝ → ℝ} (h : SP J x X y Y f r) : SP J Y y X x r f := by
  induction h with
  | link m w hw u U v V => exact SP.link m w hw V v U u
  | series _ _ l k => exact SP.series k l
  | parallel _ _ l k => exact SP.parallel l k

variable {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)}

def Bond.flip (e : Bond V) : Bond V := ⟨e.b,e.a,e.m,e.r,e.f⟩

theorem Device.flip (h : Device K L lo hi u v es f r) :
    Device K L hi lo v u (es.map Bond.flip) r f := by
  refine ⟨⟨h.data.2.2.2,h.data.2.2.1,h.data.2.1,h.data.1⟩,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨a,b,c,d⟩ := h.range z
    exact ⟨c,d,a,b⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨w,hw,hf,hr⟩ := h.physical _ hb
    exact ⟨w,hw,hr,hf⟩
  · intro φ
    have sw (l : List (Bond V)) :
        action Bond.f φ (l.map Bond.flip) = -action Bond.r φ l := by
      induction l with
      | nil => simp [action]
      | cons e t ih =>
        rw [List.map_cons,action,ih,action]
        simp only [Bond.flip]
        ring
    rw [sw,h.reverse];ring
  · intro φ
    have sw (l : List (Bond V)) :
        action Bond.r φ (l.map Bond.flip) = -action Bond.f φ l := by
      induction l with
      | nil => simp [action]
      | cons e t ih =>
        rw [List.map_cons,action,ih,action]
        simp only [Bond.flip]
        ring
    rw [sw,h.forward];ring

def ratio (f r : ℝ) := max f r / min f r

theorem ratio_le (hf : 0 < f) (hr : 0 < r) (b : f ≤ q*r) (b' : r ≤ q*f) :
    ratio f r ≤ q := by
  unfold ratio
  rcases le_total f r with e|e
  · rw [max_eq_right e,min_eq_left e]
    exact (div_le_iff₀ hf).mpr b'
  · rw [max_eq_left e,min_eq_right e]
    exact (div_le_iff₀ hr).mpr b

theorem ratio_gt (hq : 1 ≤ q) (hr : 0 < r) (h : q < f/r) :
    0 < f ∧ q < ratio f r := by
  have hf := (lt_div_iff₀ hr).mp (hq.trans_lt h)
  rw [one_mul] at hf
  exact ⟨hr.trans hf,by simpa [ratio,max_eq_left hf.le,min_eq_right hf.le] using h⟩

def Achievable (K : Material → ℝ → ℝ) (L t : ℝ) : Prop :=
  ∃ (V : Type) (i j : V) (u v : V → ℝ) (es : List (Bond V)) (f r : ℝ),
    Device K L i j u v es f r ∧ 0 < f ∧ 0 < r ∧ t = ratio f r

theorem Device.realize (h : Device K L lo hi u v es f r) (hf : 0 < f) (hr : 0 < r) :
    Achievable K L (ratio f r) :=
  ⟨V,lo,hi,u,v,es,f,r,h,hf,hr,rfl⟩

structure Enclosure (K : Material → ℝ → ℝ) (L sp lower upper : ℝ) : Prop where
  sharp : SP K 0 L L 0 sp 1
  ceiling : ∀ f r, SP K 0 L L 0 f r → 0 < f → 0 < r → ratio f r ≤ sp
  gain : sp < lower
  feasible : ∃ t, Achievable K L t ∧ lower < t
  universal : ∀ t, Achievable K L t → t ≤ upper

namespace Family
variable {h : ℝ}

theorem sp_ratio (hh : 1 < h) (s : SP (Family.K h) 0 (Family.L h) (Family.L h) 0 f r)
    (hf : 0 < f) (hr : 0 < r) : ratio f r ≤ h :=
  ratio_le hf hr (sp_max hh s) (sp_max hh s.flip)

theorem pair_ratio (hh : 1 < h) (net : Device (Family.K h) (Family.L h) lo hi u v es f r)
    (absent : ∃ m, ∀ e ∈ es, e.m ≠ m) (hf : 0 < f) (hr : 0 < r) :
    ratio f r ≤ h := by
  refine ratio_le hf hr (two_materials hh net absent) (two_materials hh net.flip ?_)
  obtain ⟨m,h⟩ := absent
  refine ⟨m,?_⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact h b hb

theorem explicit_gain (hh : 1 < h) : Achievable (Family.K h) (Family.L h)
    (h + h*(h-1)^3 / (2*(h^3+4*h^2+h+2))) := by
  obtain ⟨net,hr,t,_⟩ := separation hh
  have gt := (lt_div_iff₀ hr).mp (hh.trans t)
  rw [one_mul] at gt
  have hp : 0 < h := lt_trans zero_lt_one hh
  have e : h + h*(h-1)^3 / (2*(h^3+4*h^2+h+2)) = ratio (F h) (Q h) := by
    rw [ratio,max_eq_left gt.le,min_eq_right gt.le]
    unfold F Q
    field_simp
    ring
  rw [e]
  exact net.realize (hr.trans gt) hr

end Family
end
end Diode

