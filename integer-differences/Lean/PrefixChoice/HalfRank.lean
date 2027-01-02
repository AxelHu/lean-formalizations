module
public import PrefixChoice.Decode

/-!
# The second rank bound by integral lifting

Only the ordinary binary kernel of the rows with odd coefficients is
used. The even identity is divided term by term before reduction.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset Matrix Module
open scoped Classical

variable {R S : Type} [Fintype R] [Fintype S]
  {u v : R → S → ℤ} {a : R → ℤ} {d : ℤ}

omit [Fintype R] in
theorem width_union (u : R → S → ℤ) (A B : Finset R) :
    width (reduce u (A ∪ B)) ≤ width (reduce u A) + B.card := by
  have hr : Set.range (reduce u (A ∪ B)) =
      Set.range (reduce u A) ∪ Set.range (reduce u B) := by
    let f := fun r i => (u r i : BitField)
    have hj (C : Finset R) : Set.range (reduce u C) = f '' (C : Set R) :=
      (Set.image_eq_range f (C : Set R)).symm
    rw [hj,hj,hj,coe_union,Set.image_union]
  have hu := (width_le (reduce u B)).trans_eq (Fintype.card_coe B)
  unfold width at hu ⊢
  rw [hr,Submodule.span_union]
  exact le_trans (Nat.le_add_right _ _) <|
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).trans_le (Nat.add_le_add_left hu _)

theorem Decode.half (h : Decode u v a (2*d)) (hd : ¬2 ∣ d)
    (A B : Finset R) (ha : ∀ r ∉ A, 2 ∣ a r) (hb : ∀ r ∉ B, 4 ∣ a r) :
    Fintype.card S ≤ width (reduce v A) + width (reduce u B) := by
  let W := Submodule.span BitField (Set.range (reduce u B))
  have hk : LinearMap.ker (of (reduce v A)).mulVecLin ≤ W := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    let p := fun r => a r * (v r ⬝ᵥ liftBits z)
    have he (r : R) : 2 ∣ p r := by
      by_cases hr : r ∈ A
      · refine dvd_mul_of_dvd_right ((parity_zero _).mp ?_) _
        rw [dot_lift]
        exact congrFun hz (⟨r,hr⟩ : ↥A)
      exact dvd_mul_of_dvd_left (ha r hr) _
    choose c hc using he
    have hq : ∑ r, (c r : BitField) • (fun i => (u r i : BitField)) = (d : BitField) • z := by
      funext i
      have hi : ∑ r, c r * u r i = d * liftBits z i := by
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        rw [mul_sum,← mul_assoc 2 d]
        simp_rw [← mul_assoc,← hc]
        exact h.act _ _
      simpa [sum_apply,liftBits] using congrArg (Int.cast (R := BitField)) hi
    have hw : (d : BitField) • z ∈ W := by
      rw [← hq]
      apply W.sum_mem
      intro r _
      by_cases hr : r ∈ B
      · exact W.smul_mem _ (Submodule.subset_span (Set.mem_range.mpr
          ⟨(⟨r,hr⟩ : ↥B),rfl⟩))
      have h4 : 4 ∣ p r := dvd_mul_of_dvd_left (hb r hr) _
      rw [hc] at h4
      have h2 : 2 ∣ c r := by omega
      rw [(parity_zero _).mpr h2,zero_smul]
      exact W.zero_mem
    have hne : (d : BitField) ≠ 0 := mt (parity_zero _).mp hd
    simpa [hne] using W.smul_mem (d : BitField)⁻¹ hw
  rw [← width_nullity (reduce v A)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hk) _

theorem Decode.double_cost (h : Decode u v a (2*d)) (hd : ¬2 ∣ d)
    (Q L Z : Finset R) (hq : ∀ r, r ∈ Q ↔ ¬2 ∣ a r)
    (hz : ∀ r ∉ L ∪ Z, 4 ∣ a r)
    (hl : ∀ r ∈ L, ∃ b e, Decode u v b e ∧ 2 ∣ e ∧ ¬2 ∣ b r ∧ ∀ s ∉ L, 2 ∣ b s) :
    2 * Fintype.card S ≤ L.card + Q.card + 2 * Z.card := by
  have ha (r : R) (hr : r ∉ Q) : 2 ∣ a r := by simpa [hq] using hr
  have hu := h.half hd Q (L ∪ Z) ha hz
  have hv := h.transpose.half hd Q (L ∪ Z) ha hz
  have hQ := support_cost u v Q
    (fun r hr => ⟨a,2*d,h,dvd_mul_right _ _,(hq r).mp hr,ha⟩)
  have hL := support_cost u v L hl
  have h₁ := width_union u L Z
  have h₂ := width_union v L Z
  omega

end PrefixChoice.Stencil
