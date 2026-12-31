module
public import CommutingLifts.LieVerticesTranslationKernel
public import CommutingLifts.LieVerticesFlatNorm

/-!
# Residual translations identify the whole Weyl norm on every proper local affine complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction
namespace Flags.Flat.Shift
variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
    (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

variable [Finite V] {K : Type} [Field K] [CharP K p]
    {P : Subgroup G} (grp : IsPGroup p P)
open Symmetry

theorem reduced_action (g : Weyl P) (v : coflags (ZMod p) (V ⧸ s.span (ZMod p) P) K) :
    s.localRep (ZMod p) K grp g (s.read (ZMod p) P K v) =
    s.read (ZMod p) P K ((s.reduced P (ZMod p)).rho (ZMod p) K g v) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  let := (s.reduced P (ZMod p)).symmetry (ZMod p)
  exact (s.residual (ZMod p) K grp g v).trans
    (congrArg (s.read (ZMod p) P K) (outer_eq K (toWeyl P g) v).symm)

theorem local_null [Fintype (Weyl P)] (h : Function.Bijective s.move) (ne : P ≠ ⊤)
    (K : Type) [Field K] [CharP K p] :
    (∑ g : Weyl P, s.localRep (ZMod p) K grp g) = 0 := by
  let : Nontrivial (V ⧸ s.span (ZMod p) P) := s.proper P h.1 ne
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (s.read (ZMod p) P K).surjective y
  rw [LinearMap.sum_apply]
  simp only [s.reduced_action grp]
  rw [← map_sum (s.read (ZMod p) P K),← LinearMap.sum_apply,
    null _ _ (s.regular_quotient P h) K,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
