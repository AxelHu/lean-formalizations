module

public import CommutingLifts.LieVerticesHigherScalar

/-!
# Augmentation in split coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

abbrev source (n : ℕ) := (tensorModel C s hs).window (middle χ ρ) (n+1)

abbrev target (B : Type) [Fintype B] (n : ℕ) :=
  (C.adjacent ρ n).low.prod (prior C (scalar ρ (Fintype.card B : R)) n true)

def send (n : ℕ) : Tot C n (Families I B A) →ₗ[R] Tot C n A := post (aug R I B A)

include hs in
theorem send_diff (n : ℕ) (x : Tot C n (Families I B A)) :
    send C (n+1) (diff C (cyclic (middle χ ρ) s) n false x) =
      diff C (scalar ρ (Fintype.card B : R)) n false (send C n x) := by
  have h := (tensorModel C s hs).natural _ _ _ (aug_move χ ρ) n x
  change diff C (cyclic (inflated ρ B) s) n false (send C n x) =
    send C (n+1) (diff C (cyclic (middle χ ρ) s) n false x) at h
  rw [inflated_cyclic] at h
  exact h.symm

def out (n : ℕ) : Tot C (n+1) (Families I B A) →ₗ[R] (Row C (n+1) A × Tot C n A) :=
  (cut C (n+1)).toLinearMap.comp (send C (n+1))

def outNeg (n : ℕ) : Tot C (n+1) (Families I B A) →ₗ[R] (Row C (n+1) A × Tot C n A) :=
  (front.comp (send C (n+1))).prod (-(back.comp (send C (n+1))))

theorem onto (n : ℕ) : Function.Surjective (out (I := I) (B := B) (A := A) C n) :=
  (cut C (n+1)).surjective.comp (post_onto aug_onto)

omit [CommGroup B] in
theorem out_kernel (n : ℕ) (x : Tot C (n+1) (Families I B A)) :
    out C n x = 0 ↔ post (aug R I B A) x = 0 :=
  ⟨fun h => (cut C (n+1)).injective (h.trans (map_zero _).symm),
    fun h => (congrArg (cut C (n+1)) h).trans (map_zero _)⟩

omit [CommGroup B] in
theorem neg_kernel (n : ℕ) (x : Tot C (n+1) (Families I B A)) :
    outNeg C n x = 0 ↔ post (aug R I B A) x = 0 := by
  rw [← out_kernel C n x]
  change (front (send C _ x),-back (send C _ x)) = (0,0) ↔
    (front (send C _ x),back (send C _ x)) = (0,0)
  rw [Prod.mk.injEq,Prod.mk.injEq,neg_eq_zero]

end Line

end
end CommutingLifts.LieVertices.Higher
