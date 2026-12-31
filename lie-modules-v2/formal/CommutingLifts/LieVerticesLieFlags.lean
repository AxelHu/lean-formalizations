module
public import CommutingLifts.LieVerticesCoflagDynkin
public import CommutingLifts.LieVerticesActualFlags
public import CommutingLifts.LieVerticesClassification

/-!
# The Brauer endomorphism algebra of the actual Lie module at every p-subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

open Dynkin FlagAction Symmetry Actual MulAction

variable (K : Type) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Subgroup (Sn n)} (grp : IsPGroup p P)

abbrev localRep :=
  inner grp (d := mat (Setoid (Letter n)) K) (matrix (G := Sn n) K) (square K _ _)

/-- The comparison with fixed partition flags uses no supplied isomorphisms. -/
theorem lie_model (hn : 1 ≤ n) :
    Nonempty (Model K P (lie K n) (localRep K grp).asModule) := by
  let a : Letter n := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty (Letter n) := ⟨a⟩
  apply exists_model grp (matrix (G := Sn n) K) (square K _ _)
    (localRep K grp).asModuleEquiv.symm _
    (fun g : P => fun x => congrArg Neg.neg (grades g.val x)) (homogeneous K) _
    (Path.dynkin K hn)
  · intro g
    refine ⟨Path.twist K g,?_,Path.read_dynkin K hn g⟩
    exact left_ne_zero_of_mul ((Path.twist_sq K g).symm ▸ one_ne_zero)
  · exact fun g => ⟨1,one_ne_zero,by
      rw [one_smul]
      exact rho_read (weylHom P _) (weyl_entries (matrix (G := Sn n) K))
        (restricted_square grp (matrix (G := Sn n) K) (square K _ _)) (toWeyl P g)⟩
  · intro Q hQ
    obtain ⟨r,j,hr⟩ := admits (grp.to_le hQ) a
    refine ⟨-j,(restricted_matching K r hr).concentrated ?_ ?_⟩
    · exact fun i k => homogeneous K i.val k.val
    · exact restricted_square (grp.to_le hQ) (matrix (G := Sn n) K) (square K _ _)

include grp in
theorem lie_zero (hn : 1 ≤ n) (bad : ¬Supported P (Letter n) p) :
    Subsingleton (Brauer P (Module.End K (lie K n))) := by
  obtain ⟨c⟩ := lie_model K grp hn
  let a : Letter n := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let := vanishes grp a K bad
  let : Subsingleton (localRep K grp).asModule :=
    (localRep K grp).asModuleEquiv.injective.subsingleton
  exact c.iso.injective.subsingleton

include grp in
theorem necessary (hn : 1 ≤ n) {U : Type} [AddCommGroup U]
    [Module K U] [Module (MonoidAlgebra K (Sn n)) U]
    [IsScalarTower K (MonoidAlgebra K (Sn n)) U]
    (s : Retract (MonoidAlgebra K (Sn n)) (lie K n) U)
    (hi : Indecomposable (MonoidAlgebra K (Sn n)) U)
    (hv : Vertex K P U) : Supported P (Letter n) p := by
  by_contra h
  let := lie_zero K grp hn h
  let : StablePowers (Module.End K (lie K n)) := StablePowers.finite_dimension K _
  exact ((s.vertex hi P).mp hv).nonzero s.projector_idem
    (Subtype.ext (Subsingleton.elim _ _))
end Flags.Partition

end LieVertices

end
end CommutingLifts
