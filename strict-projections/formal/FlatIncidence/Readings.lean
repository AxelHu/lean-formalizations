import FlatIncidence.Incidence

/-! The scalar rank increment and its exact optimization over a witness family. -/

noncomputable section

namespace FlatIncidence

namespace Readings

open Module

variable {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Exact gain from a scalar reading, expressed on the part still invisible. -/
theorem scalar_gain (B : E →ₗ[𝕜] F) (c : E →ₗ[𝕜] 𝕜) (J : Submodule 𝕜 E) :
    finrank 𝕜 (J.map (B.prod c)) =
      finrank 𝕜 (J.map B) + finrank 𝕜 ((J ⊓ B.ker : Submodule 𝕜 E).map c) := by
  have eq₁ := Schubert.map_inf B J
  have eq₂ := Schubert.map_inf c (J ⊓ B.ker)
  have eq₃ := Schubert.map_inf (B.prod c) J
  rw [LinearMap.ker_prod, ← inf_assoc] at eq₃
  omega

theorem scalar_upper (B : E →ₗ[𝕜] F) (c : E →ₗ[𝕜] 𝕜) (J : Submodule 𝕜 E) :
    finrank 𝕜 (J.map (B.prod c)) ≤ finrank 𝕜 (J.map B) + 1 := by
  have h := ((J ⊓ B.ker : Submodule 𝕜 E).map c).finrank_le
  rw [finrank_self] at h
  exact (scalar_gain B c J).le.trans (Nat.add_le_add_left h _)

theorem gain_if_active (B : E →ₗ[𝕜] F) (c : E →ₗ[𝕜] 𝕜) (J : Submodule 𝕜 E)
    (active : ∃ v ∈ J, B v = 0 ∧ c v ≠ 0) :
    finrank 𝕜 (J.map (B.prod c)) = finrank 𝕜 (J.map B) + 1 := by
  have h : J ⊓ (B.prod c).ker < J ⊓ B.ker := by
    rw [LinearMap.ker_prod, ← inf_assoc]
    refine lt_iff_le_not_ge.mpr ⟨inf_le_left, ?_⟩
    rintro hge
    obtain ⟨v, hv, hb, hc⟩ := active
    exact hc ((hge (show v ∈ J ⊓ B.ker from ⟨hv, hb⟩)).2)
  have dim := Submodule.finrank_lt_finrank_of_lt h
  have eq₁ := Schubert.map_inf B J
  have eq₂ := Schubert.map_inf (B.prod c) J
  have bound := scalar_upper B c J
  omega

variable {ι : Type*}

/-- An attained minimum, including the lower bound for every index. -/
def Represents (s : ℝ) (f : ι → ℝ) : Prop :=
  (∀ i, s ≤ f i) ∧ ∃ i, f i = s

/-- Once the pointwise rank formula holds, checking activity only on each
remaining nonzero kernel suffices for the exact truncated addition law. -/
theorem add_active (J : ι → Submodule 𝕜 E) (t : ι → ℝ) (B : E →ₗ[𝕜] F)
    (c : E →ₗ[𝕜] 𝕜) {s b : ℝ}
    (base : Represents s fun i => t i + finrank 𝕜 (J i))
    (linear : Represents b fun i => t i + finrank 𝕜 ((J i).map B))
    (active : ∀ i, finrank 𝕜 ((J i).map B) < finrank 𝕜 (J i) →
      ∃ v ∈ J i, B v = 0 ∧ c v ≠ 0) :
    Represents (min s (b + 1)) fun i => t i + finrank 𝕜 ((J i).map (B.prod c)) := by
  have lower (i : ι) :
      min s (b + 1) ≤ t i + finrank 𝕜 ((J i).map (B.prod c)) := by
    by_cases h : finrank 𝕜 ((J i).map B) < finrank 𝕜 (J i)
    · rw [gain_if_active B c (J i) (active i h), Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact min_le_of_right_le (add_le_add_left (linear.1 i) 1)
    · have h₁ := scalar_gain B c (J i)
      have h₂ : finrank 𝕜 (J i) ≤ finrank 𝕜 ((J i).map (B.prod c)) := by omega
      exact min_le_of_left_le ((base.1 i).trans (add_le_add_right (by exact_mod_cast h₂) _))
  refine ⟨lower, ?_⟩
  rcases le_total s (b + 1) with h | h
  · obtain ⟨i, hi⟩ := base.2
    refine ⟨i, le_antisymm ?_ (lower i)⟩
    rw [min_eq_left h, ← hi]
    exact add_le_add_right (by exact_mod_cast Submodule.finrank_map_le (B.prod c) (J i)) _
  · obtain ⟨i, hi⟩ := linear.2
    refine ⟨i, le_antisymm ?_ (lower i)⟩
    rw [min_eq_right h, ← hi, add_assoc]
    exact add_le_add_right (by exact_mod_cast scalar_upper B c (J i)) _

/-- If earlier points span the largest possible rank on each witness, the
new contribution is the number of readings capped at the source dimension. -/
theorem general_position {t : ι → ℝ} {j : ι → ℕ} {s : ℝ} (k : ℕ)
    (base : Represents s fun i => t i + j i)
    (nonneg : ∀ i, 0 ≤ t i) (top : ∃ i, t i = 0) :
    Represents (min s (k : ℝ)) fun i => t i + (min (j i) k : ℕ) := by
  have lower (i : ι) : min s (k : ℝ) ≤ t i + (min (j i) k : ℕ) := by
    rw [Nat.cast_min, add_min]
    exact le_min (min_le_of_left_le (base.1 i))
      (min_le_of_right_le (le_add_of_nonneg_left (nonneg i)))
  refine ⟨lower, ?_⟩
  rcases le_total s (k : ℝ) with h | h
  · obtain ⟨i, hi⟩ := base.2
    refine ⟨i, le_antisymm ?_ (lower i)⟩
    dsimp only at hi ⊢
    rw [min_eq_left h, ← hi, Nat.cast_min]
    exact add_le_add_right (min_le_left _ _) _
  · obtain ⟨i, hi⟩ := top
    refine ⟨i, le_antisymm ?_ (lower i)⟩
    dsimp only
    rw [min_eq_right h, hi, zero_add, Nat.cast_min]
    exact min_le_right _ _

end Readings

end FlatIncidence
