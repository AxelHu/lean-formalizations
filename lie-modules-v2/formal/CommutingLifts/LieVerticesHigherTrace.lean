module

public import CommutingLifts.LieVerticesHigherTensor

/-!
# Trace-one endomorphisms give exact cyclic columns
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A M : Type} [CommRing R] [Group G] [Group B] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

variable [Fintype B] (ρ : Rep R (G × B) A) (s : B)

/-- Sufficient condition for exactness of the positive cyclic rows.
No division by the group order is involved. -/
def TraceOne : Prop :=
  ∃ e : End R A, ∀ x : A, ∑ b, vertical ρ b (e (vertical ρ b⁻¹ x)) = x

theorem difference_range (hs : Generates s) (b : B) (x : A) :
    vertical ρ b x - x ∈ LinearMap.range (period ρ s false) := by
  obtain ⟨n,rfl⟩ := hs b
  induction n with
  | zero => rw [pow_zero,map_one,one_apply_eq_self,sub_self]; exact zero_mem _
  | succ n ih =>
    rw [pow_succ',map_mul,mul_apply_eq_comp]
    have ht : vertical ρ s (vertical ρ (s^n) x) - vertical ρ (s^n) x ∈
        LinearMap.range (period ρ s false) := ⟨_,rfl⟩
    have he := add_mem ht ih
    rwa [sub_add_sub_cancel] at he

theorem trace_exact (hs : Generates s) (ht : TraceOne ρ) :
    Tensor.ExactColumns (cyclic ρ s) := by
  obtain ⟨e,he⟩ := ht
  intro j x hx
  cases j with
  | false =>
    have hz : ∑ b, e (vertical ρ b⁻¹ x) = 0 := by
      have hrev : (∑ b, vertical ρ b⁻¹ x) = ∑ b, vertical ρ b x :=
        Equiv.sum_comp (Equiv.inv B) (fun b => vertical ρ b x)
      rw [← map_sum,hrev,
        ← norm ρ s,show period ρ s true x = 0 from hx,map_zero]
    change x ∈ LinearMap.range (period ρ s false)
    have h : (∑ b, (vertical ρ b (e (vertical ρ b⁻¹ x)) - e (vertical ρ b⁻¹ x))) ∈
        LinearMap.range (period ρ s false) :=
      Submodule.sum_mem _ fun b _ => difference_range ρ s hs b _
    rwa [sum_sub_distrib,he,hz,sub_zero] at h
  | true =>
    have hf := generator_fixed ρ hs (x := x) (sub_eq_zero.mp hx)
    refine ⟨e x,?_⟩
    change period ρ s true (e x) = _
    rw [norm]
    simpa only [show ∀ b, vertical ρ b x = x from hf] using he x

theorem trace_coind (R G B A : Type) [CommRing R] [Group G] [Group B] [Fintype B]
    [AddCommGroup A] [Module R A] : TraceOne (coind R (G × B) A) := by
  let e : End R (G × B → A) :=
    { toFun := fun x t => if t.2 = 1 then x t else 0
      map_add' := by intro x y; funext t; by_cases h : t.2 = 1 <;> simp [h]
      map_smul' := by intro r x; funext t; by_cases h : t.2 = 1 <;> simp [h] }
  refine ⟨e,fun x => ?_⟩
  funext t
  rw [Finset.sum_apply,sum_eq_single t.2⁻¹]
  · change (if t.2 * t.2⁻¹ = 1 then x (t * (1,t.2⁻¹) * (1,(t.2⁻¹)⁻¹)) else 0) = x t
    simp [mul_assoc]
    exact congrArg x (mul_one t)
  · intro b _ hb
    change (if t.2 * b = 1 then x (t * (1,b) * (1,b⁻¹)) else 0) = 0
    exact ite_eq_right fun h => hb (inv_eq_of_mul_eq_one_right h).symm
  simp

end
end CommutingLifts.LieVertices.Higher
