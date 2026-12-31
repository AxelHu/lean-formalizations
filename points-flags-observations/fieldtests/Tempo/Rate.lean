import Tempo.Operator

/-! # A common linear drift with bounded error -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Intervals

variable {I : Type*} {F : ℕ → I → ℝ} {D : ℝ}

/-- Allow the starting point of the next piece to differ from that of the
whole word. This keeps the original constant in the linear approximation. -/
def Bounded (F : ℕ → I → ℝ) (D : ℝ) :=
  (∀ x, F 0 x = 0) ∧
  ∀ n k x y, |F (n+k) y - F k y - F n x| ≤ D

lemma Bounded.many (h : Bounded F D) (n k : ℕ) (x y : I) :
    |F (n*k) y - k*F n x| ≤ k*D := by
  induction k with
  | zero => simp [h.1]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Nat.cast_succ]
    have he : F (n+n*k) y - ((k:ℝ)+1)*F n x =
        (F (n+n*k) y - F (n*k) y - F n x) + (F (n*k) y - k*F n x) := by ring
    rw [he]
    exact (abs_add_le ..).trans ((add_le_add (h.2 _ _ _ _) ih).trans_eq (by ring))

lemma Bounded.cross (h : Bounded F D) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (x y : I) : (F n x - D) / n ≤ (F k y + D) / k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := (abs_le.mp (h.many n k x x)).1
  have h₂ := (abs_le.mp (h.many k n y x)).2
  rw [Nat.mul_comm k n] at h₂
  linarith

theorem Bounded.linear [Nonempty I] (h : Bounded F D) (hd : 0 ≤ D) :
    ∃ l : ℝ, ∀ (n : ℕ) x, |F n x - n*l| ≤ D := by
  let S : Set ℝ := {z | ∃ n : ℕ, 0 < n ∧ ∃ x, z = (F n x - D)/n}
  obtain ⟨u⟩ : Nonempty I := inferInstance
  have hn : S.Nonempty := ⟨_,1,one_pos,u,rfl⟩
  have hu {k : ℕ} (hk : 0 < k) (y : I) : (F k y + D)/k ∈ upperBounds S := by
    rintro z ⟨n,hn,x,rfl⟩
    exact h.cross hn hk x y
  have hb : BddAbove S := ⟨_,hu one_pos u⟩
  refine ⟨sSup S,?_⟩
  intro n x
  rcases Nat.eq_zero_or_pos n with he|hp
  · simpa [he,h.1] using hd
  have h₁ := (div_le_iff₀' (by positivity : (0:ℝ)<n)).mp
    (le_csSup hb (show (F n x - D)/n ∈ S from ⟨n,hp,x,rfl⟩))
  have h₂ := (le_div_iff₀' (by positivity : (0:ℝ)<n)).mp
    (csSup_le hn (hu hp x))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Intervals

section Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] [Nontrivial E]
    {L c : ℝ}

def Slope (m : Paired.Action p μ z n) (L c : ℝ) :=
  ∀ k : ℕ, ∀ x : E, ‖x‖ = 1 → |mean (word m k) x - k*L| ≤ c

theorem slope (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D) :
    ∃ L : ℝ, Slope m L (D/α) := by
  let F (k : ℕ) (x : UnitProbe E) := mean (word m k) x.val
  have hh : Bounded F (D/α) :=
    ⟨fun x ↦ mean_zero m _ x.property,fun d k x y ↦ compare hm hs h d k x.property y.property⟩
  letI : Nonempty (UnitProbe E) := have_probe
  obtain ⟨L,hL⟩ := hh.linear (div_nonneg h.finite.le h.pos.le)
  exact ⟨L,fun k x hx ↦ hL k ⟨x,hx⟩⟩

theorem exponential (hm : Coeff m s) (hs : 0 < s) (h : Rates m α r D)
    (hL : Slope m L c) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ k : ℕ,
    (words p k).real {w | k*ε+c < |Real.log ‖(word m k).B w‖ - k*L|} ≤ (2+D)*b^k := by
  obtain ⟨b,hb,hb',hh⟩ := operator_tail hm hs h he
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  refine ⟨b,hb,hb',fun k ↦ le_trans (measureReal_mono ?_) (hh k x x.property)⟩
  intro w hw
  exact lt_of_not_ge fun h₁ ↦ not_lt_of_ge
    ((abs_sub_le _ (mean (word m k) x.val) _).trans
      (add_le_add h₁ (hL k _ x.property))) hw

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma Slope.unique (h₁ : Slope m L c) (h₂ : Slope m a t) : L = a := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  by_contra h
  have hh : 0 < |L-a| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt ((c+t)/|L-a|)
  have hu := h₁ k x.val x.property
  have hv := h₂ k x.val x.property
  have hz := abs_sub_le (k*L) (mean (word m k) x.val) (k*a)
  rw [abs_sub_comm] at hu
  have hl := (div_lt_iff₀ hh).mp hk
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hz
  linarith

end Rate

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    [Nontrivial E] {L c : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Endo E)] [BorelSpace (Endo E)] in
lemma one_lower (m : Paired.Action p μ z n) (hx : ‖x‖ = 1) (w : W) :
    -Real.log ‖m.A w‖ ≤ stretch m x w := by
  letI := FiniteDimensional.complete ℝ E
  have he := (ContinuousLinearMap.adjoint (m.A w)).le_opNorm (m.dual w x)
  rw [m.dual_inv,hx,ContinuousLinearMap.adjoint.norm_map] at he
  have h := Real.log_nonneg he
  rw [Real.log_mul (m.matrix_log w).1.ne' (m.dual_log w hx).1.ne'] at h
  exact neg_le_iff_add_nonneg'.mpr h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [BorelSpace E] in
lemma log_finite (hm : Coeff m s) (hs : 0 < s) :
    Integrable (fun w ↦ Real.log ‖m.A w‖) p := by
  refine (hm.moment.div_const s).mono hm.mA.norm.log.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have he : 0 ≤ size m w := zero_le_one.trans (amount_big ..)
  exact (Real.norm_eq_abs _).trans_le (((m.matrix_log w).2.trans
    (Real.log_le_rpow_div he hs)).trans (Real.le_norm_self _))

theorem mean_lower (hm : Coeff m s) (hs : 0 < s) (k : ℕ) (hx : ‖x‖ = 1) :
    k*(-∫ w, Real.log ‖m.A w‖ ∂p) ≤ mean (word m k) x := by
  induction k generalizing x with
  | zero => simp [mean_zero m x hx]
  | succ k ih =>
    let g := -(∫ w, Real.log ‖m.A w‖ ∂p)
    have hi := (log_finite hm hs).neg
    have hj := integrable_const (μ := p) (k*g)
    obtain ⟨hh,he⟩ := expected_data hm hs k hx
    have hu : (∫ w, (-Real.log ‖m.A w‖) + k*g ∂p) ≤ mean (word m (k+1)) x := by
      rw [← he]
      exact integral_mono (hi.add hj) hh (fun w ↦ add_le_add
        (one_lower m hx w) (ih (after_unit m hx w)))
    rw [integral_add (show Integrable (fun w ↦ -Real.log ‖m.A w‖) p from hi) hj,
      integral_neg,integral_const,probReal_univ,one_smul] at hu
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact hu

theorem Slope.lower (h : Slope m L c) (hm : Coeff m s) (hs : 0 < s) :
    -(∫ w, Real.log ‖m.A w‖ ∂p) ≤ L := by
  obtain ⟨x⟩ : Nonempty (UnitProbe E) := have_probe
  by_contra! he
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(-(∫ w, Real.log ‖m.A w‖ ∂p)-L))
  have hu := (abs_le.mp (h k _ x.property)).2
  have hv := mean_lower hm hs k x.property
  linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hk]

end Positive

end Tempo
end
