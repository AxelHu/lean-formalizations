import RenewalWindows
import RenewalRelations

/-! Relations of unequal lengths and the residual entropy under
blocking. Only the last estimate uses cancellation. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Window

variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X} {u v : List A}

/-- Equality at all lengths when there are at least two positive
symbols and all labels are in the support. -/
theorem injective_iff [Nontrivial A] (cost : FiniteLetters p)
    (pos : ∀ i, 0 < p.real {i}) (f : A → X → X) :
    rateBits p f = letterH p ↔ Function.Injective (branch f) :=
  (full_support_iff cost pos f).trans all_lengths_iff

theorem commuting_loss (cost : FiniteLetters p)
    (a : 0 < probability p u) (b : 0 < probability p v)
    (commute : branch f (u ++ v) = branch f (v ++ u)) (ne : u ++ v ≠ v ++ u) :
    2 * probability p u * probability p v ≤ letterH p - rateBits p f := by
  have left : 0 < probability p (u ++ v) := by rw [probability_append]; exact mul_pos a b
  have right : 0 < probability p (v ++ u) := by rw [probability_append]; exact mul_pos b a
  have h := collision_loss cost left right (by simp only [List.length_append,add_comm]) commute ne
  rw [probability_append,probability_append,mul_comm (probability p v),
    charge_equal (mul_pos a b),← mul_assoc] at h
  exact h

theorem different_lengths_loss (cost : FiniteLetters p)
    (a : 0 < probability p u) (b : 0 < probability p v)
    (eq : branch f u = branch f v) (short : u.length < v.length)
    {z : A} (hz : 0 < p.real {z}) (avoid : z ≠ v[u.length]) :
    2 * probability p u * probability p v * p.real {z} ≤ letterH p - rateBits p f := by
  have left : 0 < probability p (u ++ z :: v) := by
    rw [probability_append,probability_cons]
    exact mul_pos a (mul_pos hz b)
  have right : 0 < probability p (v ++ z :: u) := by
    rw [probability_append,probability_cons]
    exact mul_pos b (mul_pos hz a)
  have h := collision_loss cost left right
    (by simp only [List.length_append,List.length_cons]; omega)
    (interchange eq [z]) (distinguish short avoid)
  rw [probability_append,probability_append,probability_cons,probability_cons,
    show probability p v * (p.real {z} * probability p u) =
      probability p u * (p.real {z} * probability p v) by ring,
    charge_equal (mul_pos a (mul_pos hz b))] at h
  exact le_trans (le_of_eq (by ring)) h

/-- The actual rate deficit persists through any collision-free prefix. -/
theorem residual_prefix (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    {m k : ℕ} (le : m ≤ k)
    (free : ∀ w z : List A, 0 < probability p w → 0 < probability p z →
      w.length = m → z.length = m → branch f w = branch f z → w = z) :
    m * (letterH p - rateBits p f) ≤ positionBits p f k - k * rateBits p f := by
  have h := residual_lower cost inj le
  rwa [entropy_at_length cost m free, ← mul_sub] at h

/-- The bound uses only relations in the positive-mass support. -/
theorem fixed_block (cost : FiniteLetters p)
    (inj : ∀ i, Function.Injective (f i)) {u v : List A}
    (a : 0 < probability p u) (b : 0 < probability p v)
    (len : u.length = v.length) (eq : branch f u = branch f v) (ne : u ≠ v)
    (first : ∀ w z : List A, 0 < probability p w → 0 < probability p z →
      w.length < u.length → w.length = z.length → branch f w = branch f z → w = z)
    (k : ℕ) :
    let m := min k (u.length - 1)
    m * charge (probability p u) (probability p v) ≤ (m : ℝ) * (letterH p - rateBits p f) ∧
      m * (letterH p - rateBits p f) ≤ positionBits p f k - k * rateBits p f := by
  obtain ⟨i,hi,_⟩ := first_difference len ne
  refine ⟨mul_le_mul_of_nonneg_left (collision_loss cost a b len eq ne)
    (Nat.cast_nonneg _), residual_prefix cost inj (min_le_left _ _) ?_⟩
  intro w z hw hz lw lz
  exact first w z hw hz (by omega) (lw.trans lz.symm)

end Renewal.Window
end
