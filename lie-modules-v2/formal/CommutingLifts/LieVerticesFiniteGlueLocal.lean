module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi

/-!
# Localization of a module with finite underlying set
-/

@[expose] public section

namespace CommutingLifts.LieVertices.FiniteGlue
noncomputable section

open scoped Classical

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A]

/-- On a finite module, multiplication by a scalar has eventually periodic powers. -/
theorem periodic (M : Type*) [AddCommGroup M] [Module R M] [Finite M] (r : R) :
    ∃ i k : ℕ, ∀ x : M, r ^ i • (r ^ (k + 1) • x) = r ^ i • x := by
  let _ := Fintype.ofFinite M
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => fun x : M => r ^ i • x)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨i, j - i - 1, fun x => ?_⟩
    rw [← mul_smul, ← pow_add, show i + (j - i - 1 + 1) = j by omega]
    exact (congrFun he x).symm
  · refine ⟨j, i - j - 1, fun x => ?_⟩
    rw [← mul_smul, ← pow_add, show j + (i - j - 1 + 1) = i by omega]
    exact congrFun he x

variable [Finite M]

/-- All local fractions of a finite module already have representatives in the module. -/
theorem local_surjective (S : Submonoid R) (f : M →ₗ[R] A) [IsLocalizedModule S f] :
    Function.Surjective f := by
  intro y
  obtain ⟨⟨x, s⟩, hy⟩ := IsLocalizedModule.surj S f y
  change s • y = f x at hy
  obtain ⟨i, k, h⟩ := periodic M (s : R)
  refine ⟨(s : R) ^ k • x, (IsLocalizedModule.smul_injective f s) ?_⟩
  change s • f ((s : R) ^ k • x) = s • y
  rw [hy]
  apply IsLocalizedModule.smul_injective f (s ^ i)
  change (s : R) ^ i • ((s : R) • f ((s : R) ^ k • x)) = (s : R) ^ i • f x
  simp only [← f.map_smul]
  rw [← mul_smul (s : R), ← pow_succ', h x]

theorem local_finite (S : Submonoid R) (f : M →ₗ[R] A) [IsLocalizedModule S f] :
    Finite A :=
  Finite.of_surjective f (local_surjective S f)

/-- In the localization at a prime, each element of that prime acts nilpotently.
The exponent is uniform in the vector. -/
theorem nilpotent (P : Ideal R) [P.IsPrime] (f : M →ₗ[R] A)
    [IsLocalizedModule P.primeCompl f] {r : R} (hr : r ∈ P) :
    ∃ i : ℕ, ∀ x : M, f (r ^ i • x) = 0 := by
  obtain ⟨i, k, h⟩ := periodic M r
  have hs : 1 - r ^ (k + 1) ∈ P.primeCompl := by
    apply Ideal.mem_primeCompl_iff.mpr
    intro he
    have hm := P.add_mem he (P.pow_mem_of_mem hr _ (Nat.succ_pos k))
    exact P.one_notMem (by simpa only [sub_add_cancel] using hm)
  refine ⟨i, fun x => (IsLocalizedModule.smul_injective f ⟨_, hs⟩) ?_⟩
  change (1 - r ^ (k + 1)) • f (r ^ i • x) = (1 - r ^ (k + 1)) • (0 : A)
  rw [smul_zero, ← f.map_smul, sub_smul, one_smul, smul_comm (r ^ (k + 1)), h x,
    sub_self, map_zero]

end
end CommutingLifts.LieVertices.FiniteGlue
