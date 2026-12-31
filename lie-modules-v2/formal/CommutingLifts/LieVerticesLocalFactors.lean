module
public import CommutingLifts.LieVerticesUpperFlags
public import CommutingLifts.LieVerticesUniformBlocks

/-!
# The fixed partition complex as copies of the smaller partition and building factors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction FlagAction
namespace Flags.Partition
open scoped Symmetry TensorProduct
open Cut
variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G} {p : ℕ}
    [Fintype X] [Fintype G] {K : Type} [Field K]

abbrev Building (K : Type) [Field K] (P : Type) [Group P] [Fintype P] :=
  H K (⊥ : Subgroup P) ⊤

abbrev OrbitCoh (K : Type) [Field K] (P : Subgroup G) (X : Type)
    [MulAction G X] [Fintype X] := H K (⊥ : Setoid (Index P X)) ⊤

abbrev StableCoh (K : Type) [Field K] (P : Subgroup G) (X : Type)
    [MulAction G X] [Fintype X] := H K (⊥ : Inv P X) ⊤

def leftSide (K : Type) [Field K] (y : Sections P X) :
    OrbitCoh K P X ≃ₗ[K] H K ⊥ y.val :=
  Send.pass K (lower y) (minimum y) (maximum y) (full y)

def rightSide (K : Type) [Field K] (a : X) (s : Supported P X p) (y : Sections P X) :
    Building K P ≃ₗ[K] H K y.val ⊤ :=
  let c := chart a y
  let h := free_block a s y
  Send.pass K (upper a s y) (c.minimum h) (c.maximum h) (c.full h)

abbrev Bundle (K : Type) [Field K] (P : Subgroup G) (X : Type)
    [MulAction G X] [Fintype X] :=
  Sections P X → OrbitCoh K P X ⊗[K] Building K P

theorem factors (K : Type) [Field K] [Fact p.Prime] (grp : IsPGroup p P)
    (a : X) (s : Supported P X p) :
    ∃ e : Bundle K P X ≃ₗ[K] StableCoh K P X,
      ∀ y x v, e (Pi.single y (x ⊗ₜ[K] v)) =
        pair (leftSide K y x) (rightSide K a s y v) := by
  obtain ⟨u,h₁,-⟩ := rooted_basis (label P a)
  let A := fun y : Sections P X => Send.rule (lower y) (minimum y) (maximum y) (full y) u
  choose B hB using fun y : Sections P X => (chart a y).exists_rule grp
  let n : ℤ := (Fintype.card (Index P X) : ℤ) - 1
  have left (y : Sections P X) : (A y).Single n :=
    Send.single (lower y) (minimum y) (maximum y) (full y) u h₁
  have right (y : Sections P X) : (B y).Single (degree p P a - n) := by
    have he : degree p P a - n = Chart.rank p ((chart a y).sub y.val) := by
      change n + Chart.rank p (stabilizer P a) - n = Chart.rank p (block a y.val)
      rw [stabilizer_block]
      abel
    rw [he]
    exact (hB y).1
  exact Complement.uniform (z := orbitPart P X) (t := fun _ => n) (n := degree p P a)
    bot_le le_top transverse_anti A B left right (leftSide K) (rightSide K a s)

end Flags.Partition

end LieVertices

end
end CommutingLifts
