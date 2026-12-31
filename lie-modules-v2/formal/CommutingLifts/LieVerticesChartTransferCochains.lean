module

public import CommutingLifts.LieVerticesHigherChart

/-!
# The change of coefficients on cohomology in each degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open Cohomology Standard

variable {R S G A M : Type} [CommRing R] [CommRing S] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup M] [Module S M] [Module R M]
    [Algebra R S] [IsScalarTower R S M]
    (ρ : Rep R G A) (σ : Rep S G M) (f : A →ₗ[R] M)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (n : ℕ)

/-- Extension of a cocycle by applying the coefficient map in each entry. -/
def cycle (x : ((model R G).window ρ n).cycles) : ((model S G).window σ n).cycles :=
  ⟨post f x.val,by
    have h : diff R G (n+1) ρ x.val = 0 := x.property
    change diff S G (n+1) σ (post f x.val) = 0
    exact (change_ring ρ σ f hf _ x.val).trans ((congrArg (post f) h).trans (map_zero _))⟩

omit [Algebra R S] [IsScalarTower R S M] in
@[simp] theorem cycle_value (x : ((model R G).window ρ n).cycles) (i : ix G (n+1)) :
    (cycle ρ σ f hf n x).val i = f (x.val i) := rfl

omit [Algebra R S] [IsScalarTower R S M] in
theorem cycle_add (x y : ((model R G).window ρ n).cycles) :
    cycle ρ σ f hf n (x + y) = cycle ρ σ f hf n x + cycle ρ σ f hf n y :=
  Subtype.ext (map_add (post f) x.val y.val)

theorem cycle_smul (r : R) (x : ((model R G).window ρ n).cycles) :
    cycle ρ σ f hf n (r • x) = algebraMap R S r • cycle ρ σ f hf n x := by
  apply Subtype.ext
  funext i
  change f (r • x.val i) = algebraMap R S r • f (x.val i)
  rw [map_smul,IsScalarTower.algebraMap_smul]

variable [Module R (GroupH σ n)] [IsScalarTower R S (GroupH σ n)]

def cycleClass : ((model R G).window ρ n).cycles →ₗ[R] GroupH σ n where
  toFun x := ((model S G).window σ n).proj (cycle ρ σ f hf n x)
  map_add' x y := by rw [cycle_add,map_add]
  map_smul' r x := by
    rw [cycle_smul,map_smul,RingHom.id_apply,IsScalarTower.algebraMap_smul]

/-- The actual change-of-coefficients map on cohomology. -/
def push : GroupH ρ n →ₗ[R] GroupH σ n :=
  ((model R G).window ρ n).boundaries.liftQ (cycleClass ρ σ f hf n) (by
    intro x hx
    apply (((model S G).window σ n).exact_iff _).mpr
    obtain ⟨y,hy⟩ : ∃ y, diff R G n ρ y = x.val := hx
    exact ⟨post f y,(change_ring ρ σ f hf n y).trans (congrArg (post f) hy)⟩)

theorem push_proj (x : ((model R G).window ρ n).cycles) :
    push ρ σ f hf n (((model R G).window ρ n).proj x) =
      ((model S G).window σ n).proj (cycle ρ σ f hf n x) := rfl

end
end CommutingLifts.LieVertices.ChartTransfer
