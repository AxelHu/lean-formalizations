module
public import CommutingLifts.LieVerticesDeflationElementary

/-!
# Deflation multiplies the actual multiplicities by the relative building ranks.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Higher
open Flags.Flat.Shift
namespace Deflation

variable {G T : Type} [Group G] [Group T] {p : ℕ} [Fact p.Prime] (φ : G →* T)
    (hφ : Function.Surjective φ)

variable [Fintype G] [Fintype T] {I A : Type} [Fintype I] [AddCommGroup A]
    [Module (Zp p) A] {ρ : Rep (Zp p) G A} {V : I → Subgroup G}
    (h : ∀ i, Source.Elementary (V i) p)

def occurrences (p : ℕ) (φ : G →* T) (V : Subgroup G) : ℕ :=
  amount p (height p V) (height p (V.map φ))

def indexed (D : Components (N := fun i => ↥(Norms.induced ((h i).translation (Zp p)))) ρ
    (fun i => Norms.act ((h i).translation (Zp p)))) :
    LieLattice.copies (fun i => image φ (h i)) (Zp p)
      (IndFixed.deflate ρ φ hφ) (fun i => occurrences p φ (V i)) :=
  IndFixed.copies (σ := fun i => (h i).translation (Zp p))
    (τ := fun i => (image φ (h i)).translation (Zp p))
    (e := fun i => occurrences p φ (V i)) D φ hφ
    (fun i => actual (φ.subgroupMap (V i)) (φ.subgroupMap_surjective (V i)) (h i))

def grouped {m : I → ℕ} (D : LieLattice.copies h (Zp p) ρ m) :
    LieLattice.copies (fun i => image φ (h i)) (Zp p)
      (IndFixed.deflate ρ φ hφ) (fun i => m i * occurrences p φ (V i)) :=
  IndFixed.multiply (σ := fun i => (h i).translation (Zp p))
    (τ := fun i => (image φ (h i)).translation (Zp p))
    (e := fun i => occurrences p φ (V i)) D φ hφ
    (fun i => actual (φ.subgroupMap (V i)) (φ.subgroupMap_surjective (V i)) (h i))

end Deflation

end LieVertices

end
end CommutingLifts
