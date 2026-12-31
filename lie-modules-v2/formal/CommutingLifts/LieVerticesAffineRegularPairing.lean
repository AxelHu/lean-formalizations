module

public import CommutingLifts.LieVerticesAffineRegularPanel
public import CommutingLifts.LieVerticesAffineRegularDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The perfect pairing between chamber homology and bounded cochains
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual
namespace View

variable {P D : Type} [Lattice P] [BoundedOrder P] [Geometry P]
    [Lattice D] [BoundedOrder D] (d : P ≃o Dᵒᵈ)

open Differential
variable [Fintype P] [Fintype D] {K : Type} [Field K]

abbrev Coh (K D : Type) [Field K] [Lattice D] [BoundedOrder D] [Fintype D] :=
  Flags.Cut.H K (⊥ : D) ⊤

abbrev Z (K D : Type) [Field K] [Lattice D] [BoundedOrder D] [Fintype D] :=
  Flags.Cut.Z K (⊥ : D) ⊤

def value (f : B K (⊤ : P)) : Dual K (Z K D) where
  toFun v := ∑ t, v.val t * write d K f t
  map_add' v w := by simp only [Submodule.coe_add,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r v := by
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

theorem vanishes (f : B K (⊤ : P)) :
    boundaries (Flags.Cut.d K (⊥ : D) ⊤) ≤ LinearMap.ker (value d f) := by
  intro v hv
  obtain ⟨u,hu⟩ := (show v.val ∈ LinearMap.range (Flags.Cut.d K (⊥ : D) ⊤) from hv)
  change (∑ t, v.val t * write d K f t) = 0
  rw [← hu]
  change (∑ t : Flags.Full D,
    (∑ w, Flags.incidence K t.val w.val * u w) * write d K f t) = 0
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  rw [← show (∑ t : Flags.Full D, Flags.incidence K t.val w.val * write d K f t) * u w =
      ∑ t, Flags.incidence K t.val w.val * u w * write d K f t from by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _,boundary d f w,zero_mul]

def functional (f : B K (⊤ : P)) : Dual K (Coh K D) :=
  (boundaries _).liftQ (value d f) (vanishes d f)

theorem value_at (f : B K (⊤ : P)) (v : Z K D) :
    functional d f (Flags.Cut.q K v) = ∑ t, v.val t * write d K f t := rfl

variable (K : Type) [Field K]

def pair : B K (⊤ : P) →ₗ[K] Dual K (Coh K D) where
  toFun f := functional d f
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (boundaries _).mkQ_surjective x
    change (∑ t, v.val t * write d K (f+g) t) =
      (∑ t, v.val t * write d K f t) + ∑ t, v.val t * write d K g t
    rw [map_add]
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r f := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (boundaries _).mkQ_surjective x
    change (∑ t, v.val t * write d K (r • f) t) = r * ∑ t, v.val t * write d K f t
    rw [map_smul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem unit_at (f : B K (⊤ : P)) (x : Flags.Full D)
    (h : x.val.card = height d ⊤ + 1) :
    pair d K f (Flags.Cut.q K (Flags.Ranked.unitCycle K (increasing d) x h)) =
      write d K f x := by
  change (∑ t, (Pi.single x 1 : Flags.Full D → K) t * write d K f t) = _
  simp [Pi.single_apply]

theorem injective : Function.Injective (pair d K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hc : Interior ⊤ ⊥ f.val := f.property
  apply Subtype.ext
  funext a
  by_contra hn
  have ha := hc.support hn
  let x : Flags.Full D := ⟨pack d a,valid d ha⟩
  have he := unit_at d K f x (pack_length d ha)
  rw [hf,write_at d f ha x rfl] at he
  exact hn he.symm

def perfect : B K (⊤ : P) ≃ₗ[K] Dual K (Coh K D) :=
  LinearEquiv.ofInjectiveOfFinrankEq _ (injective d K)
    ((equal_rank d K).symm.trans Subspace.dual_finrank_eq.symm)

/-- The cohomological realization, with the two original endpoints. -/
def cohomology : Coh K D ≃ₗ[K] Dual K (B K (⊤ : P)) :=
  (Module.evalEquiv K _).trans (perfect d K).dualMap

theorem cohomology_at (v : Z K D) (f : B K (⊤ : P)) :
    cohomology d K (Flags.Cut.q K v) f = ∑ t, v.val t * write d K f t := rfl

end View

end
end CommutingLifts.LieVertices.AffineRegular
