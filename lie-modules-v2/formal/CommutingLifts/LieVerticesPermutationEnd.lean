module
public import CommutingLifts.LieVerticesLinearSplit
public import CommutingLifts.LieVerticesOrbitBasis

/-!
# A Sylow-permuted basis on endomorphisms of concentrated homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]
    {d : Matrix X X K} {A : Type} [AddCommGroup A] [Module K A]

attribute [local instance] action

variable {P : Subgroup G} [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]

open Actual Cancellation

def asTable (K X : Type) [Field K] : (X × X → K) ≃ₗ[K] Matrix X X K where
  toFun u := Matrix.of fun i j => u (i,j)
  invFun t := fun ij => t ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def EndoPermutation (K : Type) [Field K] (P : Subgroup G) (A : Type) [AddCommGroup A]
    [Module K A] [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A] :=
  ∃ (I : Type) (_ : Fintype I) (b : Basis I K (End K A)), ∀ (g : P) i, ∃ j, g • b i = b j

theorem basis_of_split (hp : IsPGroup p P) {t : Split d (End K A)}
    (h : t.Equivariant P) (l : LinearSplit t) : EndoPermutation K P A := by
  let q : Matrix X X K →ₗ[K] End K A := { t.proj with map_smul' := l.1 }
  let s : End K A →ₗ[K] Matrix X X K := { t.sectionMap with map_smul' := l.2 }
  let e := asTable K X
  apply Packet.permuted hp (q.comp e.toLinearMap) (e.symm.toLinearMap.comp s)
    _ (fun g u => g • u)
  · intro g x
    exact h.proj g (e x)
  · intro g u
    exact congrArg e.symm (h.sectionMap g u)
  · intro v
    change q (e (e.symm (s v))) = _
    rw [e.apply_symm_apply]
    exact t.retract v

theorem permuted_end (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)
    {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i) (step : Step w d)
    (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n)
    (b : Homology (lin d) ≃ₗ[K] A)
    (he : ∀ g : G, ∃ c : K, c ≠ 0 ∧
      read sq b (cyclePerm (toPerm g) (hd g)) = c • act K G A g) :
    EndoPermutation K P A := by
  obtain ⟨_,ht,l,_⟩ := has_linear sq b hp hd hw step loc he
  exact basis_of_split hp ht l

end FlagAction

namespace Flags.Partition

open FlagAction Symmetry Dynkin

variable (K : Type) [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p]
    {P : Subgroup (Sn n)}

/-- The entire Lie module has p-permutation endomorphisms.
The group P need not act freely or be elementary abelian. -/
theorem endo (hp : IsPGroup p P) (hn : 1 ≤ n) : EndoPermutation K P (lie K n) := by
  let a : Letter n := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : Nonempty (Letter n) := ⟨a⟩
  apply permuted_end hp (matrix (G := Sn n) K) (square K _ _)
    (fun g : P => fun x => congrArg Neg.neg (grades g.val x)) (homogeneous K) _
    (Path.dynkin K hn)
  · intro g
    refine ⟨Path.twist K g,?_,Path.read_dynkin K hn g⟩
    exact left_ne_zero_of_mul ((Path.twist_sq K g).symm ▸ one_ne_zero)
  · intro Q hQ
    obtain ⟨r,j,hr⟩ := admits (hp.to_le hQ) a
    refine ⟨-j,(restricted_matching K r hr).concentrated ?_ ?_⟩
    · exact fun i k => homogeneous K i.val k.val
    · exact restricted_square (hp.to_le hQ) (matrix (G := Sn n) K) (square K _ _)

end Flags.Partition

end LieVertices

end
end CommutingLifts
