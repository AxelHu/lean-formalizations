import TSRecovery
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Finset
namespace ThinSums

variable {𝕜 ι E V : Type*} [Field 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]

variable {A : ι → E →ₗ[𝕜] V} {σ : E →ₗ[𝕜] 𝕜} {u : E}
variable [Fintype ι] [DecidableEq ι] {r : ι → ℕ} {L : ι → V →ₗ[𝕜] 𝕜}

/-- A triangular family rules out every nontrivial dependence, by the
    first nonzero coefficient of that dependence in the recovery order. -/
theorem RecoveryOn.independent (h : RecoveryOn A σ u univ r L) :
    FullColumns A σ := by
  classical
  intro p hp
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra hi
  let s := univ.filter (fun j => a j ≠ 0)
  have hn : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image r hn
  have hzero := congrArg (L b) ha
  rw [map_sum, map_zero, sum_eq_single b] at hzero
  · have hbb := h.2.2.2 b (mem_univ b) b (mem_univ b) le_rfl (p b)
    exact (mem_filter.mp hb).2 (by simpa [hbb, hp] using hzero)
  · intro j hj hjb
    by_cases hz : a j = 0
    · simp [hz]
    have hle := hmin j (mem_filter.mpr ⟨hj, hz⟩)
    rw [map_smul, h.2.2.2 b (mem_univ b) j hj hle, if_neg hjb, smul_zero]
  · simp

theorem full_iff_recovery [Infinite 𝕜] (hu : σ u = 1) :
    FullColumns A σ ↔ ∃ r L, RecoveryOn A σ u univ r L := by
  constructor
  · exact fun h => successive_recovery h hu _
  · rintro ⟨r, L, h⟩
    exact h.independent

lemma RecoveryOn.surjective (h : RecoveryOn A σ u univ r L) :
    Function.Surjective (LinearMap.pi L) := by
  refine fun y => ⟨∑ i, y i • A i u, ?_⟩
  ext i
  change L i (∑ j, y j • A j u) = y i
  rw [map_sum, sum_eq_single i]
  · simp [h.2.2.1 i (mem_univ i) i (mem_univ i)]
  · intro j hj hji
    simp [h.2.2.1 i (mem_univ i) j hj, hji]
  · simp

/-- In the square target, the final block depends only on its sum. -/
theorem RecoveryOn.last_block [FiniteDimensional 𝕜 V]
    (h : RecoveryOn A σ u univ r L)
    (hd : Module.finrank 𝕜 V = Fintype.card ι)
    {b : ι} (hb : ∀ i, r i ≤ r b) (x : E) :
    A b x = σ x • A b u := by
  have he : Module.finrank 𝕜 V = Module.finrank 𝕜 (ι → 𝕜) := by
    rw [hd, Module.finrank_pi]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h.surjective
  ext i
  change L i (A b x) = L i (σ x • A b u)
  rw [h.2.2.2 i (mem_univ i) b (mem_univ b) (hb i) x,
      map_smul, h.2.2.1 i (mem_univ i) b (mem_univ b)]
  split <;> simp

theorem some_last_block [Nonempty ι] [Infinite 𝕜] [FiniteDimensional 𝕜 V]
    (h : FullColumns A σ) (hu : σ u = 1)
    (hd : Module.finrank 𝕜 V = Fintype.card ι) :
    ∃ b, ∀ x, A b x = σ x • A b u := by
  obtain ⟨r, L, ht⟩ := successive_recovery h hu univ
  obtain ⟨b, _, hb⟩ := univ.exists_max_image r univ_nonempty
  exact ⟨b, ht.last_block hd (fun i => hb i (mem_univ i))⟩

end ThinSums
