module
public import CommutingLifts.LieVerticesIntegralLieRational

/-!
# Every modular affine-to-Lie map lifts, for each free elementary subgroup.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Flat.Shift
open scoped Flags.Partition
open Counting Norms Smith OrbitRank
namespace LieLattice

variable {n p : ℕ} [hp : Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

open MapLift
open scoped Flags.Flat Flags.Boolean
variable {V A Aq Ap : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (b : Flat.Shift P V) (reg : Function.Bijective b.move)
    [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
    [AddCommGroup Aq] [Module ℚ Aq] [AddCommGroup Ap] [Module (ZMod p) Ap]
    {ρ : Representation ℤ P A} {ρq : Representation ℚ P Aq}
    {ρp : Representation (ZMod p) P Ap}
    {aq : A →ₗ[ℤ] Aq} {ap : A →ₗ[ℤ] Ap}
    (haq : Change ρ ρq aq) (hap : Change ρ ρp ap)

include s hn reg haq hap

theorem lift_affine
    (h1 : letI := b.symmetry (ZMod p)
          Affords (down P (AffineSubspace (ZMod p) V) ℚ) ρq)
    (h2 : letI := b.symmetry (ZMod p)
          Affords (down P (AffineSubspace (ZMod p) V) (ZMod p)) ρp)
    (u : Ap →ₗ[ZMod p] ideal (element (ZMod p) n))
    (hu : u ∈ hom ρp ((lieRep (ZMod p) n).comp (into P))) :
    ∃ v : A →ₗ[ℤ] integralLie n, v ∈ hom ρ ((lieRep ℤ n).comp (into P)) ∧
      ∀ x, u (ap x) = lieMap (ZMod p) n (v x) := by
  let := b.symmetry (ZMod p)
  have gp := (elementary s).pgroup
  let x : Letter n := ⟨1, mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  choose D hD using b.matching_degrees (ZMod p) reg gp x s.2.2
  obtain ⟨e,he⟩ := h2
  have ha : Affords (b.adjusted (p := p) (ZMod p) (Letter n)) ρp :=
    (adjusted_affords b reg gp (Letter n)).change e he
  refine signed_lift haq (comp ℚ (cast_change ℚ hn) (into P)) hap
    (comp (ZMod p) (cast_change (ZMod p) hn) (into P)) gp ha (modular_lie s hn (ZMod p))
    (s := D) (fun Q => (hD Q).symm) (fun Q => (Flat.Shift.height p Q : ℤ)) ?_
    (rational_lie s hn) u hu
  intro g
  obtain ⟨f,hf⟩ := h1
  have heq : f.conj (ρq g) = b.homology (p := p) ℚ g := by
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := f.surjective z
    change f (ρq g (f.symm (f v))) = _
    rw [f.symm_apply_apply]
    exact (hf g v).symm
  rw [← LinearMap.trace_conj' _ f,heq]
  exact adjusted_trace b reg gp (Letter n) (d := D) (fun Q => (hD Q).2) g

end LieLattice

end LieVertices

end
end CommutingLifts
