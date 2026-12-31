module
public import CommutingLifts.LieVerticesMarksMeasure

/-!
# A split module cuts out the whole corresponding corner after taking Brauer quotients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual

namespace Marks

variable {G M U K : Type} [Group G] [Fintype G] [Field K]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U] (P : Subgroup G)
    (s : Retract (MonoidAlgebra K G) M U)

def lift (i : U →ₗ[MonoidAlgebra K G] M) (r : M →ₗ[MonoidAlgebra K G] U) :
    Brauer P (End K U) →+ Brauer P (End K M) :=
  brauerMap (corner i r).toAddMonoidHom (fun g x => corner_equivariant i r x g.val)

def push := lift (K := K) P s.i s.r

def pull := lift (K := K) P s.r s.i

theorem push_mul (x y : Brauer P (End K U)) :
    push P s (x*y) = push P s x * push P s y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  let j := fixedMap (corner s.i s.r).toAddMonoidHom
    (fun (g : P) x => corner_equivariant s.i s.r x g.val)
  rw [← map_mul]
  change br P (j (a*b)) = br P (j a) * br P (j b)
  rw [← map_mul]
  apply congrArg (br P)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change s.i (a.val (b.val (s.r z))) = s.i (a.val (s.r (s.i (b.val (s.r z)))))
  rw [s.left]

theorem pull_push (x : Brauer P (End K U)) :
    pull P s (push P s x) = x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply congrArg (br P)
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change s.r (s.i (a.val (s.r (s.i z)))) = _
  rw [s.left,s.left]

theorem push_one : push P s 1 = br P (restrict P s.projector) := by
  rw [← map_one (br P)]
  rfl

theorem push_pull (x : Brauer P (End K M)) :
    push P s (pull P s x) = push P s 1 * x * push P s 1 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [push_one,← map_mul,← map_mul]
  rfl

theorem summand {m : ℕ} (h : Size (1 : Brauer P (End K U)) m) :
    Size (br P (restrict P s.projector)) m := by
  rw [← push_one]
  refine h.corner (push P s) (push_mul P s)
    (Function.LeftInverse.injective (pull_push P s)) ?_
  intro y hy
  exact ⟨pull P s y,by rw [push_pull,hy.1,hy.2]⟩

end Marks

end LieVertices

end
end CommutingLifts
