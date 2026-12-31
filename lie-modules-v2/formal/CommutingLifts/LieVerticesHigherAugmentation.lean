module

public import CommutingLifts.LieVerticesHigherRegular

/-!
# The coefficient kernel and the equivariant sum of augmentations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

variable [Fintype B] [Fintype I]

def aug (R I B A : Type) [CommRing R] [Fintype I] [Fintype B] [AddCommGroup A] [Module R A] :
    Families I B A →ₗ[R] A where
  toFun x := ∑ i, ∑ b, x i b
  map_add' u v := by simp only [Pi.add_apply,sum_add_distrib]
  map_smul' r u := by simp only [Pi.smul_apply,smul_sum,RingHom.id_apply]

theorem aug_onto : Function.Surjective (aug R I B A) := by
  intro a
  refine ⟨fun i b => if i = none then (if b = 1 then a else 0) else 0,?_⟩
  simp [aug,Fintype.sum_option]

theorem aug_move : Equivariant (middle χ ρ) (inflated ρ B) (aug R I B A) := by
  intro g x
  change ∑ i, ∑ b, ρ g.1 (x i (b * label (χ i) g)) = ρ g.1 (∑ i, ∑ b, x i b)
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  exact Equiv.sum_comp (Equiv.mulRight (label (χ i) g)) (fun b => ρ g.1 (x i b))

omit [CommGroup B] in
theorem aug_constants (x : Copies I A) :
    aug R I B A (constants R I B A x) =
      (Fintype.card B : R) • (x none + ∑ i, x (some i)) := by
  change ∑ i, ∑ _ : B, x i = _
  simp only [sum_const,card_univ,← Finset.smul_sum,Fintype.sum_option,Nat.cast_smul_eq_nsmul]

abbrev kerAug (R I B A : Type) [CommRing R] [Fintype I] [Fintype B]
    [AddCommGroup A] [Module R A] := LinearMap.ker (aug R I B A)

def recursion : Rep R (G × B) (kerAug R I B A) where
  toFun g := (middle χ ρ g).restrict (fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [aug_move χ ρ,hv,map_zero])
  map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one (middle χ ρ)) v.val)
  map_mul' g h := LinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (map_mul (middle χ ρ) g h) v.val)

theorem recursive_move :
    Equivariant (recursion χ ρ) (middle χ ρ) (kerAug R I B A).subtype :=
  fun _ _ => rfl

end Line

end
end CommutingLifts.LieVertices.Higher
