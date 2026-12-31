module

public import CommutingLifts.LieVerticesHigherComponents

/-!
# Cohomology of a product of coefficient modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

namespace Components

variable {ρ : Rep R G A} {σ : ∀ i, Rep R G (N i)} (D : Components ρ σ)

variable (C : Model R G) (n : ℕ)

theorem read_onto : Function.Surjective (D.readMap C n) := by
  intro y
  choose x hx using fun i => (C.window (σ i) n).rep (y i)
  let v : ∀ i, C.idx (n+1) → N i := fun i => (x i).val
  have hv : C.d ρ (n+1) (D.assemble v) = 0 := by
    apply D.joint
    intro i
    rw [← C.natural _ _ _ (D.equivariant i),D.recover,map_zero]
    exact (x i).property
  refine ⟨⟨D.assemble v,hv⟩,funext fun i => ?_⟩
  exact (congrArg (C.window (σ i) n).proj (Subtype.ext (D.recover v i))).trans (hx i)

theorem read_exact (x : (C.window ρ n).cycles) :
    D.readMap C n x = 0 ↔ ∃ z, C.d ρ n z = x.val := by
  constructor
  · intro hx
    have he (i : I) : ∃ z, C.d (σ i) n z = post (D.coord i) x.val :=
      ((C.window (σ i) n).exact_iff
        (C.cycles (D.coord i) n (D.equivariant i) x)).mp (congrFun hx i)
    choose z hz using he
    refine ⟨D.assemble z,D.joint fun i => ?_⟩
    exact (C.natural _ _ _ (D.equivariant i) n _).symm.trans
      ((congrArg (C.d (σ i) n) (D.recover z i)).trans (hz i))
  rintro ⟨z,hz⟩
  funext i
  exact ((C.window (σ i) n).exact_iff
    (C.cycles (D.coord i) n (D.equivariant i) x)).mpr
    ⟨post (D.coord i) z,(C.natural _ _ _ (D.equivariant i) n z).trans
      (congrArg (post (D.coord i)) hz)⟩

def iso : GroupH ρ n ≃ₗ[R] (∀ i, GroupH (σ i) n) :=
  let E := Standard.model R G
  (E.window ρ n).compare (D.readMap E n) (D.read_onto E n) (D.read_exact E n)

end Components

end
end CommutingLifts.LieVertices.Higher
