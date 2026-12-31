module
public import CommutingLifts.LieVerticesLocalFunctor
public import CommutingLifts.LieVerticesDetectionGlobal

/-!
# Splitting from injection or surjection on additive Brauer quotients at every subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module
namespace LocalBasis.Term

variable {T X K : Type} [Group T] [MulAction T X] [Field K]

open Matrix

variable {Y : Type} [MulAction T Y] [Fintype X] {f : Matrix Y X K}


variable [Fintype T] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p T)
    (h : ∀ (a : T) i j, f (a • i) (a • j) = f i j)

def relative (Q : Subgroup T) : Quot Q X K →ₗ[K] Quot Q Y K :=
  induce (f := f) (T := Q)
    ⟨fun a => ⟨a,h a.val⟩,fun a => ⟨a,h a.val⟩⟩ (hp.to_subgroup Q)

theorem injective (hi : ∀ Q : Subgroup T, Function.Injective (relative hp h Q)) :
    ∃ w : Matrix X Y K, (∀ (g : T) i j, w (g • i) (g • j) = w i j) ∧ w * f = 1 := by
  have hf : Detection.Intertwines (⊤ : Subgroup T) f := fun g => h g.val
  have hc (Q : Subgroup T) (_ : Q ≤ ⊤) : Function.Injective (Detection.part Q f).mulVecLin :=
    (detection (f := f) (T := Q) ⟨fun g => ⟨g,h g.val⟩,fun g => ⟨g,h g.val⟩⟩
      (hp.to_subgroup Q)).1.mp (hi Q)
  obtain ⟨w,hw,he⟩ := Detection.injective (hp.to_subgroup ⊤) hf hc
  exact ⟨w,fun g => hw ⟨g,Subgroup.mem_top _⟩,he⟩

theorem surjective (hi : ∀ Q : Subgroup T, Function.Surjective (relative hp h Q)) :
    ∃ w : Matrix X Y K, (∀ (g : T) i j, w (g • i) (g • j) = w i j) ∧ f * w = 1 := by
  have hf : Detection.Intertwines (⊤ : Subgroup T) f := fun g => h g.val
  have hc (Q : Subgroup T) (_ : Q ≤ ⊤) : Function.Surjective (Detection.part Q f).mulVecLin :=
    (detection (f := f) (T := Q) ⟨fun g => ⟨g,h g.val⟩,fun g => ⟨g,h g.val⟩⟩
      (hp.to_subgroup Q)).2.mp (hi Q)
  obtain ⟨w,hw,he⟩ := Detection.surjective (hp.to_subgroup ⊤) hf hc
  exact ⟨w,fun g => hw ⟨g,Subgroup.mem_top _⟩,he⟩

end LocalBasis.Term

end LieVertices

end
end CommutingLifts
