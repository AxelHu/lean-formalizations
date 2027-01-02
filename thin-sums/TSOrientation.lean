import TSDeterminant
import TSNormals

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ThinSums

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Finset Function
variable {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ} {u : E}
variable {r : ι → ℕ} {L : ι → V →ₗ[ℝ] ℝ}

def appendCol (v : ι → V) (w : V) : Option ι → V := fun b => b.casesOn' w v

def stackForm (f : V →ₗ[ℝ] ℝ) (R : ι → V →ₗ[ℝ] ℝ) :
    V [⋀^Option ι]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi (fun i : Option ι => i.casesOn' f R))

/-- Add the missing row and a final vector annihilated by all old rows.
    The full determinant stays equal to one simultaneously for all choices. -/
theorem RecoveryOn.augmented_det (h : RecoveryOn A σ u univ r L)
    (w : V) (hw : ∀ i, L i w = 0) (f : V →ₗ[ℝ] ℝ) (hf : f w = 1)
    (p : ι → E) (hp : ∀ i, σ (p i) = 1) :
    stackForm f L (appendCol (fun j => A j (p j)) w) = 1 := by
  let R (i : Option ι) := i.casesOn' f L
  let d (i : Option ι) := i.casesOn' (Fintype.card ι) r
  have hr (i : ι) : r i < Fintype.card ι := by simpa using h.1 i (mem_univ i)
  have hd : Function.Injective d := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((hr j).ne' he).elim
    | some i =>
      cases j with
      | none => exact ((hr i).ne he).elim
      | some j => exact congrArg some (h.2.1 i (mem_univ i) j (mem_univ j) he)
  let b := appendCol (fun j => A j (p j)) w
  let M : Matrix (Option ι) (Option ι) ℝ := Matrix.of (fun i j => R i (b j))
  change M.transpose.det = 1
  rw [Matrix.det_transpose]
  apply det_one_of_order M hd
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => simpa only [if_pos rfl] using hf
    | some j => exact ((hr j).not_ge hij).elim
  | some i =>
    cases j with
    | none =>
      rw [if_neg (by simp)]
      exact hw i
    | some j =>
      change L i (A j (p j)) = _
      rw [h.2.2.2 i (mem_univ i) j (mem_univ j) hij, hp]
      simp

theorem normalized_form [FiniteDimensional ℝ V] (h : FullColumns A σ) (hu : σ u = 1)
    (hd : Module.finrank ℝ V = Fintype.card ι + 1) :
    ∃ w : V, ∃ D : V [⋀^Option ι]→ₗ[ℝ] ℝ,
      ∀ p : ι → E, (∀ i, σ (p i) = 1) →
        D (appendCol (fun j => A j (p j)) w) = 1 := by
  obtain ⟨r, L, hr⟩ := successive_recovery h hu univ
  have hlt : Module.finrank ℝ (ι → ℝ) < Module.finrank ℝ V := by
    rw [Module.finrank_pi, hd]
    omega
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi L) hlt)
  have hw0 (i : ι) : L i w = 0 := congrFun (LinearMap.mem_ker.mp hw) i
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  exact ⟨w, stackForm f L, hr.augmented_det w hw0 f hf⟩

end ThinSums
