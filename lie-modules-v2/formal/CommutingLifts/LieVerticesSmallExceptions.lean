module

public import CommutingLifts.LieVerticesSmallForcedTop
public import CommutingLifts.LieVerticesSmallEven
public import CommutingLifts.LieVerticesSmallTwice

/-!
# The three exceptional degrees and all of characteristic two

These conclusions concern the actual sum of nonprojective
occurrences in an arbitrary complete decomposition. They do
not require an input comparing a building factor with Steinberg.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Selected Bounds

variable {K ι : Type} [Field K] [Fintype ι] {p n : ℕ}

theorem prime_indecomposable [hp : Fact p.Prime] [CharP K p]
    (D : Parts K (Sn p) (lie K p) ι) :
    Indecomposable (GroupRing K p) (projectiveFreePart D) :=
  small_indecomposable D (m := 1) (d := 1) le_rfl hp.out.not_dvd_one
    (by simp) (by simp) le_rfl (by decide)

theorem double_prime_indecomposable [Fact p.Prime] [CharP K p] (hp : ¬p ∣ 2)
    (D : Parts K (Sn (p*2)) (lie K (p*2)) ι) :
    Indecomposable (GroupRing K (p*2)) (projectiveFreePart D) :=
  small_indecomposable D (m := 2) (d := 1) (by decide) hp
    (by simp) (by simp) le_rfl le_rfl

theorem four_indecomposable [CharP K 2] (D : Parts K (Sn 4) (lie K 4) ι) :
    Indecomposable (GroupRing K 4) (projectiveFreePart D) :=
  small_indecomposable D (p := 2) (m := 1) (d := 2) le_rfl (by decide)
    rfl (by decide) (by decide) (by decide)

theorem eight_indecomposable [CharP K 2] (D : Parts K (Sn 8) (lie K 8) ι) :
    Indecomposable (GroupRing K 8) (projectiveFreePart D) :=
  small_indecomposable D (p := 2) (m := 1) (d := 3) le_rfl (by decide)
    rfl (by decide) (by decide) (by decide)

theorem nine_indecomposable [CharP K 3] (D : Parts K (Sn 9) (lie K 9) ι) :
    Indecomposable (GroupRing K 9) (projectiveFreePart D) :=
  small_indecomposable D (p := 3) (m := 1) (d := 2) le_rfl (by decide)
    rfl (by decide) (by decide) (by decide)

theorem even_iff [CharP K 2] (D : Parts K (Sn n) (lie K n) ι)
    (hn : 1 ≤ n) (hd : 2 ∣ n) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔
      n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
  constructor
  · intro h
    have hlt : ¬ 10 ≤ n := fun h' => h.2 (even_projective_free_splits K h' hd D)
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact prime_indecomposable D
    · exact four_indecomposable D
    · exact six_indecomposable D
    · exact eight_indecomposable D

end
end CommutingLifts.LieVertices.Small
