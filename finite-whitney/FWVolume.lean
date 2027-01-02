import FWResidual
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Set (κ → ℝ)}

theorem pick_rows (hS : IsCompact S) (A : Matrix κ κ ℝ) (ha : ∀ i, A i ∈ S)
    (hdet : A.det ≠ 0) :
    ∃ B : Matrix κ κ ℝ, (∀ i, B i ∈ S) ∧ B.det ≠ 0 ∧
      ∀ i, ∀ v ∈ S, |(B.updateRow i v).det| ≤ |B.det| := by
  have hc : IsCompact {B : Matrix κ κ ℝ | ∀ i, B i ∈ S} :=
    isCompact_pi_infinite (s := fun _ : κ => S) (fun _ => hS)
  obtain ⟨B, hb, hp⟩ := hc.exists_isMaxOn ⟨A, ha⟩
    (continuous_id.matrix_det.abs.continuousOn)
  have hle : |A.det| ≤ |B.det| := hp ha
  refine ⟨B, hb, abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hdet) hle), ?_⟩
  intro i v hv
  apply hp
  intro k
  change B.updateRow i v k ∈ S
  by_cases he : k = i
  · rwa [he, updateRow_self]
  · rw [updateRow_ne he]
    exact hb k

lemma bound_coordinates {B : Matrix κ κ ℝ} (hb : B.det ≠ 0)
    (v : κ → ℝ) (hv : ∀ i, |(B.updateRow i v).det| ≤ |B.det|) :
    ∀ i, |(v ᵥ* B⁻¹) i| ≤ 1 := by
  let c := v ᵥ* B⁻¹
  have he : ∑ k, c k • B k = v := by
    rw [← vecMul_eq_sum, show c = v ᵥ* B⁻¹ from rfl, vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb), vecMul_one]
  intro i
  have h := det_updateRow_sum B i c
  rw [he, smul_eq_mul] at h
  have ht := hv i
  rw [h, abs_mul] at ht
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (abs_pos.mpr hb)

lemma row_spread {B : Matrix κ κ ℝ} (hb : B.det ≠ 0) (v : κ → ℝ)
    (hv : ∀ i, |(B.updateRow i v).det| ≤ |B.det|)
    (c : κ → ℝ) {R : ℝ} (hR : ∀ i, |B i ⬝ᵥ c| ≤ R) :
    |v ⬝ᵥ c| ≤ Fintype.card κ * R := by
  have he : v ᵥ* B⁻¹ ⬝ᵥ (B *ᵥ c) = v ⬝ᵥ c := by
    rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),
      vecMul_one]
  have hm := bound_coordinates hb v hv
  rw [← he, dotProduct]
  calc
    _ ≤ ∑ i, |(v ᵥ* B⁻¹) i * (B *ᵥ c) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : κ, R := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hm i)).trans (hR i)
    _ = _ := by simp

/-- Add a scaled coordinate basis before maximising. Real data replace any
auxiliary rows in the output list, with repetitions permitted. -/
theorem finite_observations (hS : IsCompact S) (hne : S.Nonempty) {r : ℝ}
    (hr : 0 < r) :
    ∃ X : Matrix κ κ ℝ, (∀ i, X i ∈ S) ∧
      ∀ c : κ → ℝ, ∀ R : ℝ,
        (∀ i, |r * c i| ≤ R) → (∀ i, |X i ⬝ᵥ c| ≤ R) →
        ∀ v ∈ S, |v ⬝ᵥ c| ≤ Fintype.card κ * R := by
  classical
  let A := r • (1 : Matrix κ κ ℝ)
  let T := S ∪ Set.range A
  have hA : A.det ≠ 0 := by
    unfold A
    rw [det_smul, det_one, mul_one]
    exact pow_ne_zero _ hr.ne'
  have hc : IsCompact T := hS.union (Set.finite_range A).isCompact
  obtain ⟨B, hb, hp, hu⟩ := pick_rows hc A (fun i => Or.inr ⟨i, rfl⟩) hA
  obtain ⟨v₀, hv₀⟩ := hne
  let X : Matrix κ κ ℝ := Matrix.of fun i => if B i ∈ S then B i else v₀
  have hX (i : κ) : X i = if B i ∈ S then B i else v₀ := rfl
  refine ⟨X, fun i => ?_, ?_⟩
  · rw [hX]
    split
    · assumption
    · exact hv₀
  intro c R hd hs v hv
  apply row_spread hp v (fun i => hu i v (Or.inl hv)) c
  intro i
  rcases hb i with hir | ⟨j, hj⟩
  · simpa only [hX, if_pos hir] using hs i
  · rw [← hj]
    have h : A j ⬝ᵥ c = r * c j := by
      change (A *ᵥ c) j = _
      rw [show A = r • 1 from rfl, smul_mulVec, one_mulVec]
      rfl
    rw [h]
    exact hd j

end FiniteWhitney
