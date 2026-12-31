module

public import CommutingLifts.LieVerticesHigherFixed

/-!
# Fixed elements of the kernel in degree zero
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

variable [Fintype I] [Fintype B]

abbrev Inv := fixedSub (recursion χ ρ)

def values (x : Inv χ ρ) : Option I → A := fun i => x.val.val i 1

theorem constant_values (x : Inv χ ρ) : constants R I B A (values χ ρ x) = x.val.val := by
  funext i b
  have hf := ((fixed_mem _ _).mp x.property) ((1 : G),b)
  have he : vertical (middle χ ρ) b x.val.val i 1 = x.val.val i 1 :=
    congrArg (fun t : kerAug R I B A => t.val i 1) hf
  rw [middle_translate,one_mul] at he
  exact he.symm

theorem values_fixed (x : Inv χ ρ) (i : Option I) : values χ ρ x i ∈ fixedSub ρ := by
  apply (fixed_mem _ _).mpr
  intro g
  have hf := ((fixed_mem _ _).mp x.property) (g,(1 : B))
  have he : middle χ ρ (g,1) x.val.val i 1 = x.val.val i 1 :=
    congrArg (fun t : kerAug R I B A => t.val i 1) hf
  rw [middle_step,← constant_values χ ρ x] at he
  exact he

def read : Inv χ ρ →ₗ[R] (Option I → fixedSub ρ) where
  toFun x i := ⟨values χ ρ x i,values_fixed χ ρ x i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective : Function.Injective (read χ ρ) := by
  intro x y h
  have he : values χ ρ x = values χ ρ y :=
    funext fun i => congrArg Subtype.val (congrFun h i)
  exact Subtype.ext (Subtype.ext ((constant_values χ ρ x).symm.trans
    ((congrArg (constants R I B A) he).trans (constant_values χ ρ y))))

theorem values_sum (x : Inv χ ρ) :
    (Fintype.card B : R) • (values χ ρ x none + ∑ i, values χ ρ x (some i)) = 0 := by
  rw [← aug_constants,constant_values]
  exact x.val.property

theorem realize (v : Option I → fixedSub ρ)
    (hv : (Fintype.card B : R) • ((v none).val + ∑ i, (v (some i)).val) = 0) :
    ∃ x, read χ ρ x = v := by
  let y := constants R I B A (fun i => (v i).val)
  have hy : y ∈ kerAug R I B A := by
    rw [LinearMap.mem_ker,aug_constants]
    exact hv
  refine ⟨⟨⟨y,hy⟩,(fixed_mem _ _).mpr ?_⟩,?_⟩
  · intro g
    apply Subtype.ext
    funext i b
    exact (fixed_mem _ _).mp (v i).property g.1
  rfl

end Line

end
end CommutingLifts.LieVertices.Higher
