module
public import CommutingLifts.LieVerticesFlagScalar
public import CommutingLifts.LieVerticesLieFlags

/-!
# A comparison with prescribed action on every chain map for the actual Lie ideal.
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

theorem lie_tracked [Nonempty (Letter n)] (hn : 1 ≤ n) :
    ∃ c : Model K P (lie K n) (localRep K grp).asModule,
      Tracks grp (matrix (G := Sn n) K) (square K _ _) (Path.dynkin K hn)
        (localRep K grp).asModuleEquiv.symm c := by
  let a : Letter n := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  refine tracked grp (matrix (G := Sn n) K) (square K _ _) (Path.dynkin K hn)
    (localRep K grp).asModuleEquiv.symm ?_ ?_
    (fun g : P => fun x => congrArg Neg.neg (grades g.val x)) (homogeneous K) ?_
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

end Flags.Partition

end LieVertices

end
end CommutingLifts
