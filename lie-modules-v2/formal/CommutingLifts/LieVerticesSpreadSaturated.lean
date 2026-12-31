module
public import CommutingLifts.LieVerticesSpreadSpan

/-!
# A saturated integral submodule commutes with every scalar change on its span.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Submodule Smith Norms Dynkin
namespace Spread

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [Module R B]
    {ι : Type} {f : A →ₗ[ℤ] B}
variable [Fintype ι] {N : Submodule ℤ A} {C : Type} [AddCommGroup C] [Module R C] {r : ℕ}
    (s : Basis.SmithNormalForm N ι r) {g : N →ₗ[ℤ] C}
    (j : C →ₗ[R] B) (hj : ∀ x, j (g x) = f x.val)

include hj in
theorem restriction_independent (h : IsBaseChange R f) (hn : Saturated N) :
    LinearIndependent R (g ∘ s.bN) := by
  apply LinearIndependent.of_comp j
  let a : Fin r → Rˣ := fun i =>
    ((Int.isUnit_iff_natAbs_eq.mpr ((one_iff s).mp hn i)).map (algebraMap ℤ R)).unit
  have eq : ⇑j ∘ (g ∘ s.bN) = a • ((f ∘ s.bM) ∘ s.f) := by
    funext i
    simp only [Function.comp_apply,hj,s.snf,map_zsmul]
    change (s.a i) • f (s.bM (s.f i)) = (algebraMap ℤ R (s.a i)) • _
    rw [algebraMap_smul]
    rfl
  rw [eq]
  exact ((independent h s.bM).comp s.f s.f.injective).units_smul a

include hj s in
theorem restriction_base (h : IsBaseChange R f) (hn : Saturated N)
    (hc : ⊤ ≤ span R (Set.range g)) : IsBaseChange R g := by
  have hs := span_basis s.bN hc
  have hi := restriction_independent s j hj h hn
  exact MapInduce.base_of_basis s.bN (Basis.mk hi hs) (fun i => (Basis.mk_apply hi hs i).symm)

end Spread

end LieVertices

end
end CommutingLifts
