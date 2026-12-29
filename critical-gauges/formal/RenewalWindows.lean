import RenewalWindowRate

/-! Collision bounds and the equality criterion for an arbitrary
action, allowing both non-injective maps and zero-mass labels. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Window

open Report
variable {A X : Type*} {u v : List A}

theorem first_difference (len : u.length = v.length) (ne : u ≠ v) :
    ∃ i, i < u.length ∧ u.take i = v.take i ∧ u.take (i+1) ≠ v.take (i+1) := by
  induction u generalizing v with
  | nil => exact (ne (List.length_eq_zero_iff.mp len.symm).symm).elim
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      by_cases h : a = b
      · subst b
        obtain ⟨i,hi,yes,no⟩ := ih (Nat.succ.inj len) (fun e => ne (congrArg (List.cons a) e))
        exact ⟨i+1,Nat.succ_lt_succ hi,congrArg (List.cons a) yes,
          fun e => no (List.cons.inj e).2⟩
      exact ⟨0,Nat.zero_lt_succ _,rfl,fun e => h (List.cons.inj e).1⟩

variable [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

/-- At the first difference of the two lists, the product and earlier
letters do not resolve the two possibilities. -/
theorem collision_local (cost : FiniteLetters p)
    (a : 0 < probability p u) (b : 0 < probability p v)
    (len : u.length = v.length) (eq : branch f u = branch f v) (ne : u ≠ v) :
    ∃ i, i < u.length ∧ charge (probability p u) (probability p v) ≤ d p f u.length i := by
  obtain ⟨i,hi,same,diff⟩ := first_difference len ne
  refine ⟨i,hi,?_⟩
  unfold probability at a b ⊢
  rw [← len] at b ⊢
  exact pair_lower (view_finite cost f u.length (i+1)) (view_finite cost f u.length i)
    (fun _ _ e => less (Nat.le_succ _) e) a b
    (fun h => diff ((view_eq _ _ _ _).mp h).2) ((view_eq _ _ _ _).mpr ⟨eq,same⟩)

/-- Overlapping translates of the same collision count separately. -/
theorem collision_window (cost : FiniteLetters p)
    (a : 0 < probability p u) (b : 0 < probability p v)
    (len : u.length = v.length) (eq : branch f u = branch f v)
    (ne : u ≠ v) (n : ℕ) :
    ((n+1-u.length : ℕ) : ℝ) * charge (probability p u) (probability p v)
      ≤ n * letterH p - positionBits p f n := by
  obtain ⟨i,hi,h⟩ := collision_local cost a b len eq ne
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (pack cost f hi n)

theorem collision_loss (cost : FiniteLetters p)
    (a : 0 < probability p u) (b : 0 < probability p v)
    (len : u.length = v.length) (eq : branch f u = branch f v) (ne : u ≠ v) :
    charge (probability p u) (probability p v) ≤ letterH p - rateBits p f := by
  obtain ⟨i,hi,h⟩ := collision_local cost a b len eq ne
  exact h.trans (local_le cost f hi)

/-- Only words with positive probability enter this predicate. -/
def FreeOnSupport (p : Measure A) (f : A → X → X) : Prop :=
  ∀ u v : List A, 0 < probability p u → 0 < probability p v →
    u.length = v.length → branch f u = branch f v → u = v

theorem positive_words (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    ∀ᵐ w ∂draw p n, w.length = n ∧ 0 < probability p w := by
  filter_upwards [size_draw p n,live (draw p n) (identityReport _)] with w hw h
  refine ⟨hw,?_⟩
  rw [probability,hw]
  exact h

theorem entropy_at_length (cost : FiniteLetters p) (n : ℕ)
    (free : ∀ u v, 0 < probability p u → 0 < probability p v →
      u.length = n → v.length = n → branch f u = branch f v → u = v) :
    positionBits p f n = n * letterH p := by
  have a := draw_cost cost n
  have b := equivalent_cost (Y := readProduct f) a.1
    ((positive_words p n).mono fun x hx => (positive_words p n).mono fun y hy =>
      ⟨fun e => congrArg (readProduct f) e,fun e =>
        free _ _ hy.2 hx.2 hy.1 hx.1 ((read_eq _ _ _).mp e)⟩)
  rw [H_product,a.2] at b
  exact b.2

theorem free_rate_iff (cost : FiniteLetters p) (f : A → X → X) :
    rateBits p f = letterH p ↔ FreeOnSupport p f := by
  constructor
  · intro h u v a b len eq
    by_contra ne
    have loss := collision_loss cost a b len eq ne
    rw [h,sub_self] at loss
    exact (charge_pos a b).not_ge loss
  intro free
  refine tendsto_nhds_unique (rate_limit cost f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : positionBits p f n = n * letterH p :=
    entropy_at_length cost n fun u v a b left right => free u v a b (left.trans right.symm)
  rw [h,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem full_support_iff (cost : FiniteLetters p) (pos : ∀ i, 0 < p.real {i})
    (f : A → X → X) : rateBits p f = letterH p ↔ FreeAtLengths f := by
  rw [free_rate_iff cost]
  exact ⟨fun h u v => h u v (probability_pos p pos u) (probability_pos p pos v),
    fun h u v _ _ => h u v⟩

end Renewal.Window
end
