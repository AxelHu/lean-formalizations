module

public import CommutingLifts.LieVerticesYoungFreeGrading
public import CommutingLifts.LieVerticesYoungColors
public import CommutingLifts.LieVerticesYoungSingle
public import CommutingLifts.LieVerticesYoungRestricted

/-!
# The full dimension formula in composition coordinates and integral Witt ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D : Type} [Fintype D] {n p : ℕ}

/-- Intrinsic interpretation by the restricted Lie polynomials of the prescribed weight. -/
def fixedRestrictedEquiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hn : 1 ≤ n) (f : Letter n → D) :
    invariants K f ≃ₗ[K] restrictedPiece K p singleWeight (content f) :=
  (fixedEquiv K hn f).trans (LinearEquiv.ofEq _ _ <|
    primitive_powers K p (single_positive D) (single_bounded D n) (content_card f).le)

theorem divides_ofCounts (a : D → ℕ) (k : ℕ) : Divides k (ofCounts a) ↔ ∀ d, k ∣ a d := by
  simp only [divides_counts,count_ofCounts]

theorem quotient_ofCounts (a : D → ℕ) {k : ℕ} (hk : 0 < k) (h : ∀ d, k ∣ a d) :
    quotient k (ofCounts a) = ofCounts (fun d => a d / k) := by
  apply Multiset.ext.mpr
  intro d
  rw [quotient_count hk ((divides_ofCounts a k).mpr h),count_ofCounts,count_ofCounts]

theorem content_ofCounts [DecidableEq D] (f : Letter n → D) (a : D → ℕ)
    (ha : ∀ d, #{i : Letter n | f i = d} = a d) : content f = ofCounts a := by
  apply Multiset.ext.mpr
  intro d
  rw [content_count,ha,count_ofCounts]

theorem excess_integral (hp : 0 < p) (a : D → ℕ) (ha : (ofCounts a).card = n) :
    excess p (ofCounts a) =
      ∑ j ∈ (Icc 1 n).filter (fun j => ∀ d, p^j ∣ a d),
        finrank ℤ (freePiece ℤ singleWeight (ofCounts (fun d => a d / p^j))) := by
  rw [excess,ha]
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    rw [mem_filter,mem_range,divides_ofCounts] at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hi.2⟩
  · intro i _ j _ he
    exact Nat.succ.inj he
  · intro j hj
    rw [mem_filter,mem_Icc] at hj
    refine ⟨j-1,?_,by omega⟩
    rw [mem_filter,mem_range,divides_ofCounts,show j-1+1 = j by omega]
    exact ⟨by omega,hj.2⟩
  intro i hi
  rw [mem_filter,divides_ofCounts] at hi
  rw [quotient_ofCounts a (pow_pos hp _) hi.2,witt_integral]

/-- For every coloring, the subgroup preserving each fiber is the required Young
subgroup. The summands are multidegree ranks inside FreeLieAlgebra ℤ D. -/
theorem composition_formula [DecidableEq D] (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (f : Letter n → D) (a : D → ℕ) (ha : ∀ d, #{i : Letter n | f i = d} = a d) :
    finrank (ZMod p) (Higher.fixedSub ((Smith.lieRep (ZMod p) n).comp (subgroup f).subtype)) -
      finrank ℚ (Higher.fixedSub ((Smith.lieRep ℚ n).comp (subgroup f).subtype)) =
      ∑ j ∈ (Icc 1 n).filter (fun j => ∀ d, p^j ∣ a d),
        finrank ℤ (freePiece ℤ singleWeight (ofCounts (fun d => a d / p^j))) := by
  have hp : Nat.Prime p := Fact.out
  rw [young_excess p hn,content_ofCounts f a ha]
  exact excess_integral hp.pos a (by rw [← content_ofCounts f a ha,content_card])

theorem exponent_bound {a : D → ℕ} (ha : ∑ d, a d = n) (hn : 1 ≤ n)
    [Fact p.Prime] {j : ℕ} (hj : ∀ d, p^j ∣ a d) : j < n := by
  obtain ⟨β,hβ⟩ := (divides_ofCounts _ _).mpr hj
  have hcard := (card_ofCounts a).trans ha
  rw [← hβ,Multiset.card_nsmul] at hcard
  have ht : 0 < β.card := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hcard
    omega)
  have h := power_bound ht hβ
  rwa [card_ofCounts,ha] at h

end
end CommutingLifts.LieVertices.Young
