import RenewalSlopes
import RenewalPairs

/-! A collision costs the full binary entropy of the two masses per
step. A common prefix can be cancelled before charging the first
letter. There is no division by the length of the relation. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

/-- A collision in which the first symbols differ forces uncertainty
about that symbol even after the whole product has been observed. -/
theorem visible_loss (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i)) {u v : List A} {n : ℕ}
    (hu : u.length = n+1) (hv : v.length = n+1)
    (eq : branch f u = branch f v) (ne : u.head? ≠ v.head?) :
    charge (probability p u) (probability p v) ≤ headUncertainty p f n := by
  have pu : 0 < (draw p (n+1)).real {u} := by
    rw [← hu]
    exact probability_pos p pos u
  have pv : 0 < (draw p (n+1)).real {v} := by
    rw [← hv]
    exact probability_pos p pos v
  have mc := marked_cost cost inj n
  have pc := position_cost cost f (n+1)
  unfold probability
  rw [hu,hv]
  exact pair_lower mc.1 pc.1
    (fun _ _ h => (read_eq _ _ _).mpr ((marked_eq _ _ _).mp h).1) pu pv
    (fun h => ne ((marked_eq _ _ _).mp h).2) ((read_eq _ _ _).mpr eq)

/-- Removing the common prefix can only increase the charge. The lost
information persists for all products at least as long as the relation. -/
theorem collision_head (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i)) {u v : List A}
    (len : u.length = v.length) (eq : branch f u = branch f v)
    (ne : u ≠ v) {n : ℕ} (hn : u.length ≤ n+1) :
    charge (probability p u) (probability p v) ≤ headUncertainty p f n := by
  induction u generalizing v with
  | nil => exact (ne (List.length_eq_zero_iff.mp len.symm).symm).elim
  | cons i u ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      by_cases h : i = j
      · subst j
        have eq' : branch f u = branch f v :=
          funext fun x => inj i (congrFun eq x)
        have tail := ih (Nat.succ.inj len) eq'
          (fun e => ne (congrArg (List.cons i) e)) (Nat.le_of_succ_le hn)
        rw [probability_cons,probability_cons,charge_scale (pos i)]
        exact (mul_le_of_le_one_left
          (charge_pos (probability_pos p pos u) (probability_pos p pos v)).le
          measureReal_le_one).trans tail
      exact (visible_loss cost pos inj (n := u.length) rfl len.symm eq (by simpa using h)).trans
        (uncertainty_monotone cost inj (Nat.le_of_succ_le_succ hn))

/-- Each additional step starting at the first possible occurrence
of the collision incurs at least its charge. The occurrences may overlap. -/
theorem collision_window (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i)) {u v : List A}
    (len : u.length = v.length) (eq : branch f u = branch f v)
    (ne : u ≠ v) (n : ℕ) :
    ((n+1 - u.length : ℕ) : ℝ) * charge (probability p u) (probability p v)
      ≤ n * letterH p - positionBits p f n := by
  induction n with
  | zero =>
    have h : 1 ≤ u.length := by
      by_contra! h
      have a : u.length = 0 := by omega
      exact ne ((List.length_eq_zero_iff.mp a).trans
        (List.length_eq_zero_iff.mp (len.symm.trans a)).symm)
    rw [Nat.zero_add,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul]
    simpa only [Nat.cast_zero] using sub_nonneg.mpr (position_cost cost f 0).2
  | succ n ih =>
    by_cases h : u.length ≤ n+1
    · have a := collision_head cost pos inj len eq ne h
      rw [uncertainty_eq cost inj] at a
      rw [show n.succ + 1 - u.length = (n+1-u.length)+1 by omega,
        Nat.cast_succ,Nat.cast_succ]
      linarith only [ih,a]
    rw [Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge h),Nat.cast_zero,zero_mul]
    exact sub_nonneg.mpr (position_cost cost f (n+1)).2

theorem collision_loss (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i)) {u v : List A}
    (len : u.length = v.length) (eq : branch f u = branch f v)
    (ne : u ≠ v) :
    charge (probability p u) (probability p v) ≤ letterH p - rateBits p f := by
  have a := collision_head cost pos inj len eq ne (Nat.le_succ _)
  rw [uncertainty_eq cost inj] at a
  exact a.trans (sub_le_sub_left (rate_le_slope cost inj _) _)

theorem free_rate_iff (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (inj : ∀ i, Function.Injective (f i)) :
    rateBits p f = letterH p ↔ FreeAtLengths f := by
  refine ⟨fun eq u v len prod => ?_,free_rate cost⟩
  by_contra ne
  have loss := collision_loss cost pos inj len prod ne
  rw [eq,sub_self] at loss
  exact (charge_pos (probability_pos p pos u) (probability_pos p pos v)).not_ge loss

theorem one_entropy (cost : FiniteLetters p) (distinct : Function.Injective f) :
    positionBits p f 1 = letterH p := by
  have a := draw_cost cost 1
  have b := equivalent_cost (Y := readProduct f) a.1
    ((size_draw p 1).mono fun x hx => (size_draw p 1).mono fun y hy => by
      refine ⟨fun e => congrArg (readProduct f) e,fun e => ?_⟩
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hy
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hx
      exact congrArg (fun k => [k]) (distinct ((read_eq _ _ _).mp e)))
  rw [H_product,a.2,Nat.cast_one,one_mul] at b
  exact b.2

/-- If one letter is already one actual map, every nonempty product
retains at least as much excess over the rate as one letter did. -/
theorem every_loss (cost : FiniteLetters p) (distinct : Function.Injective f)
    (inj : ∀ i, Function.Injective (f i)) {k : ℕ} (hk : 1 ≤ k) :
    letterH p - rateBits p f ≤ positionBits p f k - k * rateBits p f := by
  have e := residual_lower cost inj hk
  rwa [one_entropy cost distinct,Nat.cast_one,one_mul] at e

end Renewal
end
