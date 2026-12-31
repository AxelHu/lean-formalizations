module

public import CommutingLifts.LieVerticesHigherFinitenessGlobal
public import Mathlib.Data.Nat.Squarefree

/-!
# An elementary support-ideal test for square-free exponent
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

namespace Localize

theorem over_prime (Q : Ideal R) [hQ : Q.IsPrime] {n : ℕ} (hn : n ≠ 0)
    (h : (n : R) ∈ Q) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : R) ∈ Q := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact (Q.one_notMem (by simpa using h)).elim
  | prime p hp => exact ⟨p,hp,dvd_refl p,h⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul] at h
    obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hn
    rcases hQ.mem_or_mem h with h|h
    · obtain ⟨p,hp,hd,hq⟩ := ha ha' h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hq⟩
    obtain ⟨p,hp,hd,hq⟩ := hb hb' h
    exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hq⟩

/-- Testing the annihilator at the maximal ideals over divisors of a
known global annihilator suffices, including for ramified coefficient rings. -/
theorem radical_zero (R : Type) [CommRing R] [Module R M] {n : ℕ} (hn : n ≠ 0)
    (x : M) (hx : n • x = 0)
    (h : ∀ (p : ℕ), p.Prime → p ∣ n → ∀ (Q : Ideal R), Q.IsMaximal →
      (p : R) ∈ Q → ∃ d : R, d ∉ Q ∧ d • p • x = 0) :
    (∏ p ∈ n.primeFactors, p) • x = 0 := by
  let y := (∏ p ∈ n.primeFactors, p) • x
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M y)
  have hy : (n : R) ∈ J := by
    change (n : R) • y = 0
    rw [Nat.cast_smul_eq_nsmul]
    exact (smul_comm n _ x).trans (by rw [hx,smul_zero])
  suffices J = ⊤ by
    have hk : (1 : R) • y = 0 := (Ideal.eq_top_iff_one J).mp this
    exact (one_smul R y).symm.trans hk
  by_contra hJ
  obtain ⟨Q,hQ,hsub⟩ := Ideal.exists_le_maximal J hJ
  let := hQ.isPrime
  obtain ⟨p,hp,hd,hq⟩ := over_prime Q hn (hsub hy)
  obtain ⟨d,hout,hkill⟩ := h p hp hd Q hQ hq
  obtain ⟨r,hr⟩ := dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
  apply hout
  apply hsub
  change d • y = 0
  unfold y
  rw [hr,mul_comm p,mul_smul,smul_comm d r,hkill,smul_zero]

end Localize

end
end CommutingLifts.LieVertices.Higher
