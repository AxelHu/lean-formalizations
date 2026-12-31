module
public import CommutingLifts.LieVerticesDeflationTable

/-!
# Passing affine presentations through a split map and a change of covering group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed Dynkin
namespace Deflation

variable {G J T : Type} [Group G] [Group T] [Fintype T] [Group J] {p : ℕ} [Fact p.Prime]
    {A B : Type} [AddCommGroup A] [Module (Zp p) A] [AddCommGroup B] [Module (Zp p) B]

theorem cut {ρ : Rep (Zp p) T A} {τ : Rep (Zp p) T B} (ht : IsPGroup p T)
    (s : Retract τ ρ) (d : SupportedCopies p ρ) :
    SupportedCopies p τ := by
  obtain ⟨I,fi,Q,h,m,⟨D⟩⟩ := d
  obtain ⟨k,_,e⟩ := LieLattice.bounded (τ := τ) h D s.ins s.ret s.hi s.hr s.hs
    (fun i => LieLattice.local_test ht (h i))
  exact ⟨I,fi,Q,h,k,e⟩

theorem cover (ρ : Rep (Zp p) G A) (σ : Rep (Zp p) J A) (φ : G →* T) (ψ : J →* T)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (e : G ≃* J)
    (he : ∀ g, ψ (e g) = φ g) (ha : ∀ g, σ (e g) = ρ g)
    (d : SupportedCopies (A := ↥(invariants σ ψ)) (R := Zp p) p (deflate σ ψ hψ)) :
    SupportedCopies (A := ↥(invariants ρ φ)) (R := Zp p) p (deflate ρ φ hφ) := by
  obtain ⟨I,fi,Q,h,m,⟨D⟩⟩ := d
  refine ⟨I,fi,Q,h,m,⟨?_⟩⟩
  unfold LieLattice.copies InducedCopies at D ⊢
  exact matchFactors ρ σ φ ψ hφ hψ e he ha D

end Deflation

end LieVertices

end
end CommutingLifts
