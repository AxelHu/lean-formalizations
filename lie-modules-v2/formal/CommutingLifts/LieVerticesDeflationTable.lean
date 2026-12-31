module
public import CommutingLifts.LieVerticesDeflationPull

/-!
# The complete multiplicity rule for a p-group quotient of a permutation p-group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Smith IndFixed Dynkin Counting Flags.Partition
namespace Deflation

variable {n p : ℕ} [Fact p.Prime] {H : Subgroup (Sn n)} {T : Type} [Group T] [Fintype T]
    (φ : H →* T) (hφ : Function.Surjective φ)

abbrev quotientLie (R : Type) [CommRing R] (φ : H →* T) (hφ : Function.Surjective φ) :=
  deflate (Norms.sub (lieRep R n) H) φ hφ

def SupportedCopies {J A : Type} [Group J] [Fintype J] (p : ℕ) [Fact p.Prime]
    {R : Type} [CommRing R] [AddCommGroup A] [Module R A] (ρ : Rep R J A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → Subgroup J)
    (h : ∀ i, Source.Elementary (Q i) p) (m : I → ℕ), Nonempty (LieLattice.copies h R ρ m)

theorem by_restriction {J A : Type} [Group J] [Fintype J] {R : Type} [CommRing R]
    [AddCommGroup A] [Module R A] {ρ : Rep R J A} (d : SupportedCopies p ρ) :
    ByRestriction (PrimeLine.B p) ρ := by
  obtain ⟨I,fi,Q,h,m,⟨d⟩⟩ := d
  exact .ofCopies (σ := fun i => (h i).translation R)
    (a := fun i => Flags.Flat.Shift.height p (Q i)) (m := m) d
    (fun i => (h i).listed R)

theorem on_pgroup (hn : 1 ≤ n) (hg : IsPGroup p H) :
    ∃ (I : Type) (_ : Fintype I) (V : I → Subgroup H)
      (h : ∀ i, Supported (V i) (Letter n) p),
      Copies p (Letter n) V (localSize p n) ∧
      Nonempty (LieLattice.copies (fun i => image φ (elementary (h i))) (Zp p)
        (quotientLie (Zp p) φ hφ) (fun i => occurrences p φ (V i))) := by
  obtain ⟨I,fi,V,h,hc,_,D,_⟩ := LieLattice.integral hn hg
  exact ⟨I,fi,V,h,hc,⟨indexed φ hφ (fun i => elementary (h i)) D⟩⟩

theorem pgroup (hn : 1 ≤ n) (hg : IsPGroup p H) :
    SupportedCopies (R := Zp p) (J := T)
      (A := ↥(invariants (Norms.sub (lieRep (Zp p) n) H) φ))
      p (quotientLie (Zp p) φ hφ) := by
  obtain ⟨I,fi,V,h,_,D⟩ := on_pgroup φ hφ hn hg
  exact ⟨I,fi,fun i => (V i).map φ,fun i => image φ (elementary (h i)),
    fun i => occurrences p φ (V i),D⟩

end Deflation

end LieVertices

end
end CommutingLifts
