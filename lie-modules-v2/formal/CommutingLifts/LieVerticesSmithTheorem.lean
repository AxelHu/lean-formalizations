module

public import CommutingLifts.LieVerticesSmithCounts
public import CommutingLifts.LieVerticesSmithCosetEquivalence

/-!
# The Smith theorem for the actual Dynkin element

The general argument applies to every integral group-ring element
whose regular image is saturated and norm-covered. Only the local
norm hypothesis remains for the Dynkin element. Both left and
right signed permutation actions are included.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Signs Dynkin Norms

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]
    (u : Side) (s : Signs G X) {w : A ℤ G}

theorem unsigned_bound (X : Type) [MulAction G X] [Fintype X]
    (hs : Saturated (ideal w)) (h : Covered (action w)) :
    Saturated (operator u (plain G X) ℤ w).range := by
  cases u with
  | right => exact permutation_saturated _ hs h
  | left => exact push_bound _ (permutation_saturated _ hs h)

theorem all_bounds (hs : Saturated (ideal w)) (h : Covered (action w)) :
    Bound 2 (operator u s ℤ w).range := by
  cases u with
  | right => exact signed_bound s hs h
  | left => exact push_bound _ (signed_bound s hs h)

theorem all_profiles (hs : Saturated (ideal w)) (h : Covered (action w))
    {ι : Type} [Fintype ι] {r : ℕ}
    (b : Basis.SmithNormalForm (operator u s ℤ w).range ι r) : Profile u s w b :=
  profile_of_bounds u s w (unsigned_bound u X hs h) (all_bounds u s hs h) b

variable {n : ℕ}

theorem integral_iff_permutation (hn : 1 ≤ n) :
    Covered (lieRep ℤ n) ↔
      ∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side),
        Saturated (operator u (plain (Sn n) X) ℤ (element ℤ n)).range := by
  constructor
  · intro h X _ _ v
    exact unsigned_bound v X (lattice_saturated hn) h
  · intro h H
    exact ((integral_iff_coset hn H).mpr (h (Sn n ⧸ H) .right)).le

/-- The three statements in the introduction for every subgroup and
every finite signed basis, with Smith bases in arbitrary order. -/
theorem smith_intro (hn : 1 ≤ n) (h : LocalPowers (lieRep ℤ n)) :
    (∀ H : Subgroup (Sn n), fixed (sub (lieRep ℤ n) H) =
      LinearMap.range (sub (lieRep ℤ n) H).norm) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side),
      Saturated (operator u (plain (Sn n) X) ℤ (element ℤ n)).range) ∧
    (∀ (X : Type) [Fintype X] [MulAction (Sn n) X] (u : Side) (s : Signs (Sn n) X)
      {ι : Type} [Fintype ι] {r : ℕ}
      (b : Basis.SmithNormalForm (operator u s ℤ (element ℤ n)).range ι r),
        Profile u s (element ℤ n) b) := by
  refine ⟨integral_fixed h,(integral_iff_permutation hn).mp (covers _ h),?_⟩
  intro X _ _ v σ ι _ r b
  exact all_profiles v σ (lattice_saturated hn) (covers _ h) b

theorem dynkin_profile (hn : 1 ≤ n) (h : LocalPowers (lieRep ℤ n))
    {X : Type} [Fintype X] [MulAction (Sn n) X] (u : Side) (σ : Signs (Sn n) X)
    {ι : Type} [Fintype ι] {r : ℕ}
    (b : Basis.SmithNormalForm (operator u σ ℤ (element ℤ n)).range ι r) :
    Profile u σ (element ℤ n) b :=
  (smith_intro hn h).2.2 X u σ b

end
end CommutingLifts.LieVertices.Smith
