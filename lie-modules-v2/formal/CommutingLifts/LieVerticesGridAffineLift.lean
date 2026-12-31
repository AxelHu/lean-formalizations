module

public import CommutingLifts.LieVerticesGridAffineStabilizer

/-!
# The split lift of group automorphisms and permutations of the orbits
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

/-- Keep the distinguished section and lift both coordinates together. -/
def l : D P →* B.H where
  toFun d := ⟨(B.lift B d.1 d.2).val,
    (B.mem_H (B.lift B d.1 d.2)).mpr (B.slices B d.1 d.2)⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
    exact B.at_lift B 1 1 h i
  map_mul' d e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨⟨h,i⟩,rfl⟩ := B.e.surjective x
    change (B.lift B (d.1*e.1) (d.2*e.2)).val (B.e (h,i)) =
      (B.lift B d.1 d.2).val ((B.lift B e.1 e.2).val (B.e (h,i)))
    rw [at_lift,at_lift,at_lift]
    rfl

theorem l_apply (d : D P) (k : P) (i : Index P X) :
    (B.l d).val (B.e (k,i)) = B.e (d.1 k,d.2 i) :=
  B.at_lift B d.1 d.2 k i

theorem ι_l (d : D P) : B.ι (B.l d) = B.lift B d.1 d.2 := rfl

@[simp] theorem π_l (d : D P) : B.π (B.l d) = d :=
  Prod.ext (B.linear_lift B d.1 d.2) (B.slots_lift B d.1 d.2)

theorem π_surjective : Function.Surjective B.π := fun d => ⟨B.l d,B.π_l d⟩

theorem l_injective : Function.Injective B.l :=
  Function.LeftInverse.injective B.π_l

/-- The same split lift in the normalizer quotient. -/
def inc : D P →* Weyl P := ((toWeyl P).comp B.ι).comp B.l

theorem inc_def (d : D P) : B.inc d = toWeyl P (B.ι (B.l d)) := rfl

theorem linear_inc (s : Supported P X p) (d : D P) : linear s (B.inc d) = d.1 :=
  B.linear_lift B d.1 d.2

theorem slots_inc (d : D P) : onSlots P (B.inc d) = d.2 :=
  B.slots_lift B d.1 d.2

theorem sections_inc (d : D P) : onSections P (B.inc d) B.slice = B.slice :=
  B.slices B d.1 d.2

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
