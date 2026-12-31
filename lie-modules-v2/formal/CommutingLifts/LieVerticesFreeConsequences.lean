module
public import CommutingLifts.LieVerticesFreeCanonical
public import CommutingLifts.LieVerticesPositiveClosed
public import CommutingLifts.LieVerticesEulerSmith

/-!
# Integral norms and ordinary bar cohomology on the intrinsic multilinear module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Dynkin Word Smith MonoidAlgebra
namespace Multilinear

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

open Young

open Higher Norms

theorem natural (hn : 1 ≤ n) (H : Subgroup (Sn n)) :
    Higher.Equivariant (sub (lieRep R n) H) (sub (action R hn) H)
      (identify R hn).toLinearMap := fun g => equivariant hn g.val

theorem norm_move (hn : 1 ≤ n) (H : Subgroup (Sn n)) (x : ideal (element R n)) :
    identify R hn ((sub (lieRep R n) H).norm x) =
      (sub (action R hn) H).norm (identify R hn x) := by
  rw [norm_apply,norm_apply,map_sum]
  exact sum_congr rfl fun g _ => natural hn H g x

theorem norm_image (hn : 1 ≤ n) (H : Subgroup (Sn n)) :
    fixed (sub (action ℤ hn) H) = (sub (action ℤ hn) H).norm.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v,rfl⟩ := (identify ℤ hn).surjective x
    have hv : v ∈ fixed (sub (lieRep ℤ n) H) := by
      intro g
      apply (identify ℤ hn).injective
      exact (natural hn H g v).trans (hx g)
    rw [(Euler.smith hn).1 H] at hv
    obtain ⟨u,hu⟩ := hv
    exact ⟨_,(norm_move hn H u).symm.trans (congrArg (identify ℤ hn) hu)⟩
  rintro _ ⟨v,rfl⟩
  exact norm_fixed _ v

def bar (R : Type) [CommRing R] (hn : 1 ≤ n) (H : Subgroup (Sn n)) (i : ℕ) :
    (Bar.ordinary R H).H (sub (action R hn) H) i ≃ₗ[R] GroupH (sub (lieRep R n) H) i :=
  (Bar.iso _ _).trans (groupIso (identify R hn) (natural hn H) i).symm

def integral_positive (hn : 1 ≤ n) {p : ℕ} [Fact p.Prime] {T : Subgroup (Sn n)}
    (ht : IsPGroup p T) (s : ℕ) :
    (Bar.ordinary ℤ T).H (sub (action ℤ hn) T) (s+1) ≃ₗ[ℤ]
    (Fin (LieLattice.RankProfile.tally p n T (fun b =>
      LieLattice.RankProfile.copies p b s)) → ZMod p) :=
  (bar ℤ hn T (s+1)).trans (LieLattice.RankProfile.series_iso hn ht s)

def first_sixteen (T : Sylow 2 (Sn 16)) :
    (Bar.ordinary ℤ T).H (sub (action ℤ (show 1 ≤ 16 by decide)) T.toSubgroup) 1 ≃ₗ[ℤ]
      (Fin 16585 → ZMod 2) :=
  (bar ℤ (by decide) T.toSubgroup 1).trans (LieLattice.RankProfile.sixteen T)

end Multilinear

end LieVertices

end
end CommutingLifts
