module
public import CommutingLifts.LieVerticesCountingMobius
public import Mathlib.Algebra.Module.ZMod

/-!
# The integral Möbius identity on the lattice of actual subspaces
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Module

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [AddCommGroup A] [Module (ZMod p) A]

def toGroups : Submodule (ZMod p) A ≃o Subgroup (Multiplicative A) :=
  (AddSubgroup.toZModSubmodule p).symm.trans AddSubgroup.toSubgroup

theorem regular_supported (E : Submodule (ZMod p) A) :
    Supported (toGroups p E) (Multiplicative A) p := by
  apply supported_iff.mpr
  refine ⟨fun _ _ _ _ => mul_comm _ _,?_,?_⟩
  · intro x _
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · intro x _ a h
    apply mul_right_cancel (b := a)
    exact h.trans (one_mul a).symm

variable [Finite A]

theorem height_space (E : Submodule (ZMod p) A) :
    height p (toGroups p E) = finrank (ZMod p) E :=
  log_dim p (U := E)

def subspaces (V E : Submodule (ZMod p) A) : Finset (Submodule (ZMod p) A) :=
  letI := Fintype.ofFinite (Submodule (ZMod p) A)
  univ.filter (fun Q => V ≤ Q ∧ Q < E)

@[simp] theorem mem_subspaces {V E Q : Submodule (ZMod p) A} :
    Q ∈ subspaces p V E ↔ V ≤ Q ∧ Q < E := by simp [subspaces]

/-- Formula (mobius) with summation over subspaces, not their dimensions. -/
theorem subspace_mobius {V E : Submodule (ZMod p) A} (hv : V ≤ E) :
    (∑ Q ∈ subspaces p V E,
      beta p (finrank (ZMod p) E - finrank (ZMod p) Q)) =
      ((finrank (ZMod p) E - finrank (ZMod p) V : ℕ) : ℤ) := by
  let := Fintype.ofFinite (Multiplicative A)
  have hE := regular_supported p E
  have h := mobius hE ((toGroups p).monotone hv)
  rw [height_space, height_space] at h
  refine Eq.trans ?_ h
  refine sum_bij (fun Q _ => toGroups p Q) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [mem_proper hE, (toGroups p).le_iff_le, (toGroups p).lt_iff_lt]
    exact mem_subspaces p |>.mp hQ
  · exact fun _ _ _ _ hq => (toGroups p).injective hq
  · intro R hR
    obtain ⟨Q,rfl⟩ := (toGroups p).surjective R
    rw [mem_proper hE, (toGroups p).le_iff_le, (toGroups p).lt_iff_lt] at hR
    exact ⟨Q,(mem_subspaces p).mpr hR,rfl⟩
  · intro Q _
    rw [height_space]

end
end CommutingLifts.LieVertices.Counting
