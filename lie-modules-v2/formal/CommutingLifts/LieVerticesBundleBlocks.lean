module
public import CommutingLifts.LieVerticesBundleAction

/-!
# A decomposition of the differential into blocks with varying bases
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {I Z K : Type} {Y : I → Type} [Field K] {D : Matrix Z Z K} {d : ∀ i, Matrix (Y i) (Y i) K}

/-- All diagonal blocks and the vanishing of the remaining blocks. -/
structure Blocks (D : Matrix Z Z K) (d : ∀ i, Matrix (Y i) (Y i) K) where
  e : (Σ i, Y i) ≃ Z
  same : ∀ i x y, D (e ⟨i,x⟩) (e ⟨i,y⟩) = d i x y
  off : ∀ i j, i ≠ j → ∀ x y, D (e ⟨i,x⟩) (e ⟨j,y⟩) = 0

namespace Blocks

variable (a : Blocks D d)

def get (i : I) : (Z → K) →ₗ[K] (Y i → K) :=
  LinearMap.pi fun x => LinearMap.proj (a.e ⟨i,x⟩)

def join (v : ∀ i, Y i → K) (z : Z) : K := v (a.e.symm z).1 (a.e.symm z).2

theorem inject {v w : Z → K} (h : ∀ i, a.get i v = a.get i w) : v = w := by
  funext z
  obtain ⟨⟨i,x⟩,rfl⟩ := a.e.surjective z
  exact congrFun (h i) x

theorem get_join (i : I) (v : ∀ i, Y i → K) : a.get i (a.join v) = v i := by
  funext x
  change a.join v (a.e ⟨i,x⟩) = _
  unfold join
  rw [a.e.symm_apply_apply]

theorem below {w : Z → ℤ} {v : Z → K} {n : ℤ} :
    Below w n v ↔ ∀ i, Below (fun x => w (a.e ⟨i,x⟩)) n (a.get i v) := by
  constructor
  · exact fun h i x => h _
  · intro h z
    obtain ⟨⟨i,x⟩,rfl⟩ := a.e.surjective z
    exact h i x

variable [Fintype I] [Fintype Z] [∀ i, Fintype (Y i)] [DecidableEq Z] [∀ i, DecidableEq (Y i)]

theorem differential (i : I) (v : Z → K) :
    a.get i (lin D v) = lin (d i) (a.get i v) := by
  funext x
  change (∑ z, D (a.e ⟨i,x⟩) z * v z) = ∑ y, d i x y * v (a.e ⟨i,y⟩)
  rw [← Equiv.sum_comp a.e,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [a.same]
  · intro j _ ne
    exact Finset.sum_eq_zero fun y _ => by rw [a.off i j (Ne.symm ne),zero_mul]
  · simp

theorem cycle {v : Z → K} : lin D v = 0 ↔ ∀ i, lin (d i) (a.get i v) = 0 := by
  simp only [← a.differential]
  exact ⟨fun h i => by rw [h,map_zero],fun h => a.inject fun i => by rw [h,map_zero]⟩

theorem boundary {v : Z → K} :
    v ∈ LinearMap.range (lin D) ↔ ∀ i, a.get i v ∈ LinearMap.range (lin (d i)) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,(a.differential i y).symm⟩
  · intro h
    choose y hy using fun i => LinearMap.mem_range.mp (h i)
    exact ⟨a.join y,a.inject fun i => by rw [a.differential,a.get_join,hy]⟩

theorem concentrated {w : Z → ℤ} {n : ℤ}
    (h : ∀ i, Concentrated (fun x => w (a.e ⟨i,x⟩)) (d i) n) :
    Concentrated w D n := by
  constructor
  · intro v hv
    choose u hu using fun i => (h i).1 _ (a.cycle.mp hv i)
    refine ⟨a.join u,a.cycle.mpr ?_,a.below.mpr ?_,a.boundary.mpr ?_⟩
    · intro i
      rw [a.get_join]
      exact (hu i).1
    · intro i
      rw [a.get_join]
      exact (hu i).2.1
    · intro i
      rw [map_sub,a.get_join]
      exact (hu i).2.2
  · intro v hv hb
    exact a.boundary.mpr fun i => (h i).2 _ (a.cycle.mp hv i) (a.below.mp hb i)

end Blocks
end Bundle

end LieVertices

end
end CommutingLifts
