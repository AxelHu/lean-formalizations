import MahlerCurves.Persistence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Integer arrays, one and two columns, with the Euclidean metric. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {m n : ℕ}

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
abbrev Column (n : ℕ) := EuclideanSpace ℝ (Fin n)

def integral (ι : Type*) [Fintype ι] : Submodule ℤ (EuclideanSpace ℝ ι) where
  carrier := {v | ∀ i, ∃ z : ℤ, v i = (z : ℝ)}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨j,hj⟩ := hx i
    obtain ⟨k,hk⟩ := hy i
    exact ⟨j+k,by simp [hj,hk]⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨j,hj⟩ := hx i
    exact ⟨c*j,by simp [hj,zsmul_eq_mul]⟩

theorem integral_form (ι : Type*) [Fintype ι] : IntPairing (integral ι) := by
  intro x hx y hy
  change ∀ i, ∃ z : ℤ, x i = (z : ℝ) at hx
  change ∀ i, ∃ z : ℤ, y i = (z : ℝ) at hy
  choose a ha using hx
  choose b hb using hy
  refine ⟨∑ i, b i * a i,?_⟩
  refine (EuclideanSpace.inner_eq_star_dotProduct x y).trans ?_
  simp [dotProduct,ha,hb]

def pair (x y : Column n) : Plane n := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

def fstC (n : ℕ) : Plane n →ₗ[ℝ] Column n where
  toFun x := WithLp.toLp 2 (fun i => x (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndC (n : ℕ) : Plane n →ₗ[ℝ] Column n where
  toFun x := WithLp.toLp 2 (fun i => x (.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fst_pair (x y : Column n) : fstC n (pair x y) = x := rfl
@[simp] theorem snd_pair (x y : Column n) : sndC n (pair x y) = y := rfl
@[simp] theorem pair_fst_snd (x : Plane n) : pair (fstC n x) (sndC n x) = x := by
  ext i
  cases i <;> rfl

theorem pair_int (x : Plane n) :
    x ∈ integral _ ↔ fstC n x ∈ integral _ ∧ sndC n x ∈ integral _ := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · intro h i
    cases i with
    | inl i => exact h.1 i
    | inr i => exact h.2 i

theorem pair_square (x : Plane n) : ‖x‖^2 = ‖fstC n x‖^2 + ‖sndC n x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  rfl

theorem fst_norm (x : Plane n) : ‖fstC n x‖ ≤ ‖x‖ := by
  nlinarith [pair_square x,sq_nonneg ‖sndC n x‖,norm_nonneg x]

theorem snd_norm (x : Plane n) : ‖sndC n x‖ ≤ ‖x‖ := by
  nlinarith [pair_square x,sq_nonneg ‖fstC n x‖,norm_nonneg x]

theorem column_rank (L : Submodule ℤ (Column n)) [DiscreteTopology L] : rk L ≤ n := by
  simpa only [Column,finrank_euclideanSpace,Fintype.card_fin] using rank_le L

theorem plane_rank (L : Submodule ℤ (Plane n)) [DiscreteTopology L] : rk L ≤ n+n := by
  simpa only [Plane,finrank_euclideanSpace,Fintype.card_sum,Fintype.card_fin] using rank_le L

end MahlerCurves
