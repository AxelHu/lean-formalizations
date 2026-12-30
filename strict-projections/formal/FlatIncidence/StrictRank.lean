import FlatIncidence.Incidence

/-! Strict witnesses for an antitone rate with monotone rate-plus-dimension. -/

noncomputable section

namespace FlatIncidence

namespace RankProfile

open Module

variable {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- In the nonrotating model the observations are off deterministic kernels. -/
def cost (f : Submodule 𝕜 E → ℝ) (J : Submodule 𝕜 E) := f J + finrank 𝕜 J

def Strict (f : Submodule 𝕜 E → ℝ) (J : Submodule 𝕜 E) : Prop :=
  (∀ H, H < J → f J < f H) ∧ (∀ H, J < H → cost f J < cost f H)

theorem largest (f : Submodule 𝕜 E → ℝ) (S : Submodule 𝕜 E) :
    ∃ U, S ≤ U ∧ cost f U = cost f S ∧
      ∀ H, U < H → cost f H ≠ cost f S := by
  classical
  let P (k : ℕ) := ∃ U, S ≤ U ∧ cost f U = cost f S ∧ finrank 𝕜 U = k
  have p : P (finrank 𝕜 S) := ⟨S, le_rfl, rfl, rfl⟩
  obtain ⟨U, hU, hcost, hdim⟩ := Nat.findGreatest_spec S.finrank_le p
  refine ⟨U, hU, hcost, ?_⟩
  intro H lt heq
  have h := Nat.le_findGreatest H.finrank_le
    (show P (finrank 𝕜 H) from ⟨H, hU.trans lt.le, heq, rfl⟩)
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge (h.trans_eq hdim.symm)

theorem smallest (f : Submodule 𝕜 E → ℝ) (U : Submodule 𝕜 E) :
    ∃ J, J ≤ U ∧ f J = f U ∧ ∀ H, H < J → f H ≠ f U := by
  classical
  let P (k : ℕ) := ∃ J, J ≤ U ∧ f J = f U ∧ finrank 𝕜 J = k
  have p : ∃ k, P k := ⟨finrank 𝕜 U, U, le_rfl, rfl, rfl⟩
  obtain ⟨J, hJ, hval, hdim⟩ := Nat.find_spec p
  refine ⟨J, hJ, hval, ?_⟩
  intro H lt heq
  exact Nat.find_min p ((Submodule.finrank_lt_finrank_of_lt lt).trans_eq hdim)
    ⟨H, lt.le.trans hJ, heq, rfl⟩

theorem rank_bound {f : Submodule 𝕜 E → ℝ} (anti : Antitone f)
    (mono : Monotone (cost f)) (B : E →ₗ[𝕜] F) (J : Submodule 𝕜 E) :
    f B.ker ≤ f J + finrank 𝕜 (J.map B) := by
  have h₁ := anti (show J ≤ J ⊔ B.ker from le_sup_left)
  have h₂ := mono (show B.ker ≤ J ⊔ B.ker from le_sup_right)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq J B.ker
  have h₄ := Schubert.map_inf B J
  unfold cost at h₂
  have eq : finrank 𝕜 (J ⊔ B.ker : Submodule 𝕜 E) =
      finrank 𝕜 B.ker + finrank 𝕜 (J.map B) := by omega
  rw [eq, Nat.cast_add] at h₂
  linarith

/-- The two nested extremizations produce a strict witness for every linear map.
The argument requires no entropy submodularity. -/
theorem witness {f : Submodule 𝕜 E → ℝ} (anti : Antitone f)
    (mono : Monotone (cost f)) (B : E →ₗ[𝕜] F) :
    ∃ J, Strict f J ∧ f B.ker = f J + finrank 𝕜 (J.map B) := by
  obtain ⟨U, hU, cU, big⟩ := largest f B.ker
  obtain ⟨J, hJ, jU, small⟩ := smallest f U
  refine ⟨J, ⟨?_, ?_⟩, le_antisymm (rank_bound anti mono B J) ?_⟩
  · intro H lt
    refine lt_of_le_of_ne (anti lt.le) ?_
    exact fun h => small H lt (h.symm.trans jU)
  · intro H lt
    by_cases h : H ≤ U
    · have rank : (finrank 𝕜 J : ℝ) < finrank 𝕜 H := by
        exact_mod_cast Submodule.finrank_lt_finrank_of_lt lt
      exact add_lt_add_of_le_of_lt (jU.le.trans (anti h)) rank
    · have l : U < H ⊔ U := lt_of_le_of_ne le_sup_right (fun he =>
        h (le_sup_left.trans he.ge))
      have more : cost f U < cost f (H ⊔ U) :=
        lt_of_le_of_ne (mono l.le) (fun e => big _ l (e.symm.trans cU))
      have hr := Submodule.finrank_mono (show J ≤ H ⊓ U from le_inf lt.le hJ)
      have hs := Submodule.finrank_sup_add_finrank_inf_eq H U
      have gap : (finrank 𝕜 (H ⊔ U : Submodule 𝕜 E) : ℝ) + finrank 𝕜 J ≤
          finrank 𝕜 H + finrank 𝕜 U := by exact_mod_cast (show
          finrank 𝕜 (H ⊔ U : Submodule 𝕜 E) + finrank 𝕜 J ≤
            finrank 𝕜 H + finrank 𝕜 U by omega)
      have aux := anti (show H ≤ H ⊔ U from le_sup_left)
      unfold cost at more ⊢
      linarith
  · have bound := Submodule.finrank_mono (Submodule.map_mono (f := B) hJ)
    have eq := Schubert.map_inf B U
    rw [inf_eq_right.mpr hU] at eq
    have gap : (finrank 𝕜 (J.map B) : ℝ) + finrank 𝕜 B.ker ≤ finrank 𝕜 U := by
      exact_mod_cast (Nat.add_le_add_right bound (finrank 𝕜 B.ker)).trans_eq eq
    unfold cost at cU
    linarith

end RankProfile

end FlatIncidence
