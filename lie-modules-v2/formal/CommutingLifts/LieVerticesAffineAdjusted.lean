module
public import CommutingLifts.LieVerticesAffineRational

/-!
# The modular orientation line leaves each local dimension unchanged.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction
open Flags Flags.Flat Flags.Flat.Shift Flags.Symmetry
open scoped Flags.Boolean Flags.Partition
namespace OrbitRank

variable {G V : Type} [Group G] [AddCommGroup V] [Fintype G] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (s : Shift G V) (reg : Function.Bijective s.move) (gp : IsPGroup p G)

omit [Fintype G] in
theorem afford_iso {K X M : Type} [Field K] [Fintype X] [DecidableEq X] [MulAction G X]
    [AddCommGroup M] [Module K M] {ρ : Representation K G M}
    {c : Box.System G K X} (e : ρ.asModule ≃ₗ[MonoidAlgebra K G] c.space) :
    Affords c ρ := by
  refine ⟨(ρ.asModuleEquiv.symm.trans (e.restrictScalars K)).trans c.rep.asModuleEquiv,?_⟩
  intro g v
  change c.rep g (c.rep.asModuleEquiv (e (ρ.asModuleEquiv.symm v))) =
    c.rep.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g v)))
  rw [Representation.asModuleEquiv_symm_map_rho, map_smul, Source.equiv_apply]

variable (X : Type) [Fintype X] [MulAction G X]
include reg gp

theorem adjusted_affords :
    letI := s.symmetry (ZMod p)
    Affords (s.adjusted (p := p) (ZMod p) X) (s.homology (p := p) (ZMod p)) := by
  let := s.symmetry (ZMod p)
  exact afford_iso (s.without_line (ZMod p) reg gp X).some

theorem adjusted_trace {d : Subgroup G → ℤ}
    (hd : letI := s.symmetry (ZMod p)
          ∀ Q, (s.adjusted (p := p) (ZMod p) X).At Q (d Q)) (g : G) :
    letI := s.symmetry (ZMod p)
    LinearMap.trace ℚ _ (s.homology (p := p) ℚ g) =
      (-1 : ℚ) ^ (height p (Subgroup.zpowers g) : ℤ) *
        level (s.adjusted (p := p) (ZMod p) X) (Subgroup.zpowers g) := by
  let := s.symmetry (ZMod p)
  have h : Affords (down G (AffineSubspace (ZMod p) V) (ZMod p))
      (s.homology (p := p) (ZMod p)) := ⟨LinearEquiv.refl _ _,fun _ _ => rfl⟩
  have e := same_level (gp.to_subgroup (Subgroup.zpowers g)) h
    (s := fun Q => (height p G : ℤ) - height p Q + 1)
    (fun Q => s.chains_at (ZMod p) (gp.to_subgroup Q) reg)
    (adjusted_affords s reg gp X) hd
  rw [affine_trace s reg gp, e]

end OrbitRank

end LieVertices

end
end CommutingLifts
