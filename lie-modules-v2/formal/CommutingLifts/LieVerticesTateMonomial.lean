module
public import CommutingLifts.LieVerticesTateSylow
public import CommutingLifts.LieVerticesTateFibres
public import CommutingLifts.LieVerticesStableHomLie
public import CommutingLifts.LieVerticesLocalDefect

/-!
# Uniform local elementary divisors on the actual monomial cokernel.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher Dynkin Smith
namespace TransferZero

variable {R M X : Type} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {n p m : ℕ} [Fact p.Prime] [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X)
    {q : R} (hp : ¬IsUnit (p : R)) (hq : Factor p m q)
    (hn : 1 ≤ n) (hc : ∀ g x, (b.c g x)^m = 1)

include hp hq hn hc in
theorem dual_type :
    HasFactors q q
      (Submodule.torsion R (Dual R M ⧸ (ρ.asAlgebraHom (element R n)).dualMap.range)) := by
  let _ := Free.of_basis b.basis
  have H := from_points (q := q) (V := ↥(ideal (element R n))) b (lieRep R n)
    (fun x => restriction hp hq hn (MulAction.stabilizer (Sn n) x)
      (b.character x) (fun u => hc u.val x))
  exact H.ofEquiv (StableHom.lieEquiv ρ hn).symm

include hp hq hn hc in
theorem local_type [IsPrincipalIdealRing R] :
    HasFactors q q (Submodule.torsion R (M ⧸ (ρ.asAlgebraHom (element R n)).range)) := by
  let _ := Free.of_basis b.basis
  let _ := Module.Finite.of_basis b.basis
  exact (dual_type b hp hq hn hc).ofEquiv (LocalDefect.dualTorsion _)

include hp hq hn hc in
theorem uniform_copies [IsPrincipalIdealRing R] :
    ∃ d : ℕ, Nonempty
      (Submodule.torsion R (M ⧸ (ρ.asAlgebraHom (element R n)).range)
        ≃ₗ[R] (Fin d → R ⧸ Ideal.span {q})) :=
  ChartTransfer.prime_only (local_type b hp hq hn hc)

end TransferZero

end LieVertices

end
end CommutingLifts
