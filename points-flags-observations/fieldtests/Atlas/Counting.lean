import Atlas.Relative
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-! # Counting reports by integer grids in a translated box -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas

section Digits

/-- An integer vector per sample suffices. There is no measurability or
selection hypothesis on the vectors used to cover a fibre. -/
theorem digit_list {Ω D J : Type*} [Fintype J] (S : Set Ω) (d : Ω → D)
    (f : Ω → J → ℤ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ w ∈ S, ∀ i, |(f w i : ℝ)| ≤ b)
    (h : ∀ w ∈ S, ∀ v ∈ S, f w = f v → d w = d v) :
    ∃ F : Finset D, (F.card : ℝ) ≤ (2*b+3)^Fintype.card J ∧ ∀ w ∈ S, d w ∈ F := by
  classical
  let r := ⌈b⌉
  have hr : 0 ≤ r := Int.ceil_nonneg hb
  let V := Finset.Icc (-r) r
  have hcard : (V.card : ℝ) ≤ 2*b+3 := by
    have h' : (V.card : ℤ) = r+1-(-r) := Int.card_Icc_of_le _ _ (by omega)
    have h'' := congrArg (fun z : ℤ => (z : ℝ)) h'
    push_cast at h''
    rw [h'']
    have ht : (r : ℝ) < b+1 := Int.ceil_lt_add_one _
    linarith
  let tag (w : S) (i : J) : ↥V := ⟨f w i,by
    have he := abs_le.mp ((hf w w.property i).trans (Int.le_ceil b))
    apply Finset.mem_Icc.mpr
    exact_mod_cast he⟩
  by_cases hn : Nonempty S
  · let decode (t : J → ↥V) := d (Function.invFun tag t).val
    refine ⟨Finset.univ.image decode,?_,?_⟩
    · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hcard _
    · intro w hw
      refine Finset.mem_image.mpr ⟨tag ⟨w,hw⟩,Finset.mem_univ _,?_⟩
      have he := Function.invFun_eq (f := tag) (show ∃ z, tag z = tag ⟨w,hw⟩ from ⟨_,rfl⟩)
      apply h _ (Function.invFun tag (tag ⟨w,hw⟩)).property w hw
      funext i
      exact congrArg Subtype.val (congrFun he i)
  · exact ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero]; positivity,
      fun w hw => (hn ⟨⟨w,hw⟩⟩).elim⟩

theorem floor_bound {x b : ℝ} (h : |x| ≤ b) : |(⌊x⌋ : ℝ)| ≤ b+1 := by
  have hu := Int.floor_le x
  have hl := Int.lt_floor_add_one x
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem same_bin {x y a : ℝ} (ha : 0 < a)
    (h : ⌊a*x⌋ = ⌊a*y⌋) : |x-y| ≤ 1/a := by
  have hx := Int.floor_le (a*x)
  have hy := Int.lt_floor_add_one (a*x)
  rw [h] at hx hy
  rw [le_div_iff₀ ha,← abs_of_pos ha,← abs_mul]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (a*y),Int.lt_floor_add_one (a*y)]

end Digits

section Scale

variable {I : Type*} [Fintype I] [DecidableEq I] {a b : ℝ} {z x y : Basis I}

def Fits (b : ℝ) (z x : Basis I) : Prop :=
  Bound ((z⁻¹ * x : Basis I) : Square I) b ∧ Bound ((x⁻¹ * z : Basis I) : Square I) b

theorem Fits.symm (h : Fits b z x) : Fits b x z := ⟨h.2,h.1⟩

theorem Fits.weaken {c : ℝ} (h : Fits b z x) (hb : b ≤ c) : Fits c z x :=
  ⟨fun i j => (h.1 i j).trans hb,fun i j => (h.2 i j).trans hb⟩

theorem Bound.chain {c : ℝ} (h : Bound ((z⁻¹ * x : Basis I) : Square I) b)
    (g : Bound ((x⁻¹ * y : Basis I) : Square I) c) :
    Bound ((z⁻¹ * y : Basis I) : Square I) (Fintype.card I * (b*c)) := by
  have ht := h.mul g
  rw [← Units.val_mul,mul_assoc, mul_inv_cancel_left] at ht
  exact ht

theorem Fits.move (ha : 1 ≤ a) (hb : 0 ≤ b) (hi : compare I ≤ b)
    (hz : Fits b z x) (h : Close (radius a) y x) : Fits (b^2) z y := by
  have hs : (Fintype.card I : ℝ) * (b*2) ≤ b^2 := by
    unfold compare at hi
    nlinarith [mul_le_mul_of_nonneg_right hi hb]
  constructor
  · intro i j
    exact (hz.1.chain (near_bound h.2 (radius_mem ha).2) i j).trans hs
  · intro i j
    rw [mul_comm b 2] at hs
    exact ((near_bound h.1 (radius_mem ha).2).chain hz.2 i j).trans hs

def bins (b : ℝ) (z x : Basis I) (ij : I × I) : ℤ :=
  ⌊b^4 * ((z⁻¹ * x : Basis I) : Square I) ij.1 ij.2⌋

theorem bins_bound (hz : Fits (b^2) z x) (ij : I × I) :
    |(bins b z x ij : ℝ)| ≤ b^6+1 := by
  apply floor_bound
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^4)]
  exact (mul_le_mul_of_nonneg_left (hz.1 _ _) (by positivity : 0 ≤ b^4)).trans_eq (by ring)

theorem bins_separate (ha : 1 ≤ a) (hab : a ≤ b) (hi : compare I ≤ b)
    (hx : Fits (b^2) z x) (hy : Fits (b^2) z y)
    (he : bins b z x = bins b z y) : Close (radius a) x y := by
  have hp : 0 < a := by linarith
  have hb : 0 < b := hp.trans_le hab
  have hq : sep ((z⁻¹ * x : Basis I) : Square I) ((z⁻¹ * y : Basis I) : Square I)
      ≤ 1/b^4 := by
    apply sep_le (by positivity)
    intro i j
    exact same_bin (by positivity : 0 < b^4) (congrFun he (i,j))
  have hcut : (Fintype.card I : ℝ) * (b^2 * (1/b^4)) ≤ radius a := by
    have he' : (Fintype.card I : ℝ)*2*a ≤ b^2 := by
      rw [sq]
      exact mul_le_mul hi hab hp.le hb.le
    unfold radius
    field_simp
    nlinarith
  constructor
  · have h := link (sq_nonneg _) hx.2 y x
    rw [inv_mul_cancel, Units.val_one] at h
    unfold sep at hq
    rw [dist_comm] at hq
    refine h.trans (le_trans ?_ hcut)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by positivity)
  · have h := link (sq_nonneg _) hy.2 x y
    rw [inv_mul_cancel, Units.val_one] at h
    refine h.trans (le_trans ?_ hcut)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by positivity)

end Scale

section Count

variable {I W Ω : Type*} [Fintype I] [DecidableEq I]
    {S : Set W} {X : W → Basis I} {a b : ℝ}

abbrev Label (I : Type*) := I ⊕ (I × I)

theorem Survey.count (r : Survey X S a) (ha : 1 ≤ a) (h : 2 ≤ b)
    (hab : a ≤ b) (hi : compare I ≤ b)
    (p : Ω → W) (t : Ω → I → ℤ) (z : (I → ℤ) → Basis I) (U : Set Ω)
    (hU : ∀ w ∈ U, p w ∈ S)
    (ht : ∀ w ∈ U, ∀ i, |(t w i : ℝ)| ≤ b)
    (hz : ∀ w ∈ U, Fits b (z (t w)) (X (p w))) :
    ∃ F : Finset ℕ, (F.card : ℝ) ≤ (2*(b^6+1)+3)^Fintype.card (Label I) ∧
      ∀ w ∈ U, r.report (p w) ∈ F := by
  let v := fun w => X (r.centre (r.report (p w)))
  have hm (w : Ω) (hw : w ∈ U) : Fits (b^2) (z (t w)) (v w) :=
    (hz w hw).move ha (by linarith) hi (r.near _ (hU w hw))
  let code (w : Ω) : Label I → ℤ := Sum.elim (t w) (bins b (z (t w)) (v w))
  refine digit_list U (r.report ∘ p) code (by positivity : 0 ≤ b^6+1) ?_ ?_
  · intro w hw i
    cases i with
    | inl i =>
      have hb : b ≤ b^6 := le_self_pow₀ (by linarith) (by decide)
      exact (ht w hw i).trans (by linarith)
    | inr ij => exact bins_bound (hm w hw) ij
  · intro w hw u hu hcode
    have he : t w = t u := funext fun i => congrFun hcode (.inl i)
    have hk : bins b (z (t w)) (v w) = bins b (z (t u)) (v u) :=
      funext fun ij => congrFun hcode (.inr ij)
    have hw' := hm w hw
    rw [he] at hk hw'
    exact r.separated _ (hU w hw) _ (hU u hu) (bins_separate ha hab hi hw' (hm u hu) hk)

def price (I : Type*) [Fintype I] : ℝ := 9 * (Fintype.card (Label I) + 1 : ℝ)

theorem price_pos (I : Type*) [Fintype I] : 0 < price I := by
  unfold price
  positivity

omit [DecidableEq I] in
theorem cost {x : ℝ} (hx : 0 ≤ x) (h : 2 ≤ exp x) :
    (2*((exp x)^6+1)+3)^Fintype.card (Label I) ≤ exp (price I * x) := by
  have hk : 2*((exp x)^6+1)+3 ≤ exp (9*x) := by
    have h₁ : 1 ≤ (exp x)^6 := one_le_pow₀ (by linarith)
    have h₂ : 7 ≤ (exp x)^3 := by
      have h' := pow_le_pow_left₀ zero_le_two h 3
      norm_num at h'
      exact le_trans (by norm_num) h'
    calc
      _ ≤ 7 * (exp x)^6 := by linarith
      _ ≤ (exp x)^3 * (exp x)^6 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by rw [← pow_add,← Real.exp_nat_mul]; norm_num
  refine (pow_le_pow_left₀ (by positivity) hk _).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold price
  linarith

end Count

end LocalTest.Masked.Atlas
end
