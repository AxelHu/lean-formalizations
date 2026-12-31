module

public import CommutingLifts.LieVerticesHigherCyclic

/-!
# The periodic model resolves the invariants functor
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B A M : Type} [CommRing R] [Group B] [Fintype B]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

namespace Cyclic

variable (s : B) (hs : Generates s)

theorem trace (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    TraceOne (extended (coind R B A)) := by
  let e : End R (B → A) :=
    { toFun := fun x b => if b = 1 then x b else 0
      map_add' := by intro u v; funext b; by_cases h : b = 1 <;> simp [h]
      map_smul' := by intro r v; funext b; by_cases h : b = 1 <;> simp [h] }
  refine ⟨e,fun x => ?_⟩
  funext t
  rw [Finset.sum_apply,sum_eq_single t⁻¹]
  · change (if t * t⁻¹ = 1 then x (t * t⁻¹ * (t⁻¹)⁻¹) else 0) = x t
    simp
  · intro b _ hb
    exact ite_eq_right fun h => hb (inv_eq_of_mul_eq_one_right h).symm
  simp

theorem resolves (R : Type) [CommRing R] : (model R s hs).Resolves := by
  intro A _ _ n x hx
  have hc : period (extended (coind R B A)) s (!(odd n)) (x ()) = 0 := by
    rw [← odd_succ]
    exact congrFun hx ()
  obtain ⟨v,hv⟩ := trace_exact _ s hs (trace (B := B) R A) (odd n) (x ()) hc
  exact ⟨fun _ => v,funext fun () => hv⟩

end Cyclic

end
end CommutingLifts.LieVertices.Higher
