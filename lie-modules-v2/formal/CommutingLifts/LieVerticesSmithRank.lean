module

public import CommutingLifts.LieVerticesSmithExtension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Int

/-!
# Full rank at all primes detects saturation

Reduction never loses rank precisely when every Smith factor
is a unit. The same count in characteristic two will compare
signed and unsigned operators.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Submodule

variable {M V K ι : Type} [AddCommGroup M] [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] {r : ℕ} {f : M →ₗ[ℤ] V} {F : End ℤ M} {T : End K V}

variable (s : Basis.SmithNormalForm F.range ι r)

omit [Fintype ι] in
theorem full_count (K : Type) [Field K] :
    Fintype.card (live K s) = r ↔ ∀ i, (s.a i : K) ≠ 0 := by
  constructor
  · intro hc i hi
    have hn : ¬ Function.Surjective (fun x : live K s => x.val) := by
      intro he
      obtain ⟨x,hx⟩ := he i
      change x.val = i at hx
      exact x.property (hx.symm ▸ hi)
    have h := Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective hn
    rw [hc,Fintype.card_fin] at h
    exact (lt_irrefl _ h)
  · intro h
    let e : live K s ≃ Fin r := ⟨Subtype.val,fun i => ⟨i,h i⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

include s in
theorem rank_char_zero [CharZero K] (h : Extension K f) (ht : ∀ x, T (f x) = f (F x)) :
    finrank K T.range = r := by
  rw [rank_reduced h s ht,full_count]
  exact fun i => Int.cast_ne_zero.mpr (nonzero s i)

include s in
theorem rank_of_saturated (hs : Saturated F.range) (h : Extension K f)
    (ht : ∀ x, T (f x) = f (F x)) : finrank K T.range = r := by
  rw [rank_reduced h s ht,full_count]
  intro i
  rcases Int.natAbs_eq_iff.mp ((one_iff s).mp hs i) with hi | hi <;> simp [hi]

theorem saturated_of_primes
    (h : ∀ (K : Type) [Field K], Fintype.card (live K s) = r) :
    Saturated F.range := by
  rw [one_iff s]
  intro i
  by_contra hi
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hi
  let : Fact p.Prime := ⟨hp⟩
  apply (full_count s (ZMod p)).mp (h (ZMod p)) i
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact hp'

theorem count_ones [CharP K 2] (hs : Bound 2 F.range) (h : Extension K f)
    (ht : ∀ x, T (f x) = f (F x)) :
    finrank K T.range = Fintype.card {i : Fin r // (s.a i).natAbs = 1} := by
  rw [rank_reduced h s ht]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro i
  change (s.a i : K) ≠ 0 ↔ (s.a i).natAbs = 1
  rw [Ne,CharP.intCast_eq_zero_iff K 2,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  rcases (two_iff s).mp hs i with h | h <;> rw [h] <;> decide

end
end CommutingLifts.LieVertices.Smith
