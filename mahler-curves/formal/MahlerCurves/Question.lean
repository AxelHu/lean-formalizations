import MahlerCurves.Comparison

/-! The three-map consequence of the isolated lattice inequality.
All words and all restrictions use the very same parameter set. -/

noncomputable section
namespace MahlerCurves
open Real Filter
open scoped Topology Polynomial
variable {n : ℕ} {a t b : ℝ}

variable {p : Fin 3 → ℝ} {s : Region}

theorem Lift.word_bound (h : Lift a t s) (hi : LatticeInput) (hp : Law p) (n : ℕ) :
    0 ≤ H p s n - H p {(a,t)} n ∧ H p s n - H p {(a,t)} n ≤ (n:ℝ) * errorTerm a := by
  rw [point_H]
  exact h.product hi (r := fun _ => p) (fun _ => hp)

theorem Lift.rate_bound (h : Lift a t s) (hi : LatticeInput) (hp : Law p) :
    0 ≤ rate p s - rate p {(a,t)} ∧ rate p s - rate p {(a,t)} ≤ errorTerm a := by
  have ht := (rate_tendsto hp s).sub (rate_tendsto hp {(a,t)})
  constructor
  · apply ge_of_tendsto ht
    filter_upwards with n
    rw [← sub_div]
    exact div_nonneg (h.word_bound hi hp n).1 (Nat.cast_nonneg _)
  · apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← sub_div,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
    exact (h.word_bound hi hp n).2

theorem single_curve (hi : LatticeInput) (ha : a ∈ Set.Ioo 0 1) (t : ℝ) :
    ∃ s, Admissible s ∧ (a,t) ∈ s ∧
      ∀ p : Fin 3 → ℝ, Law p →
        (∀ n, 0 ≤ H p s n - H p {(a,t)} n ∧
          H p s n - H p {(a,t)} n ≤ (n:ℝ) * errorTerm a) ∧
        (0 ≤ rate p s - rate p {(a,t)} ∧ rate p s - rate p {(a,t)} ≤ errorTerm a) := by
  obtain ⟨s,h⟩ := select ha t
  exact ⟨s,h.allowed,h.through,fun _ hp => ⟨h.word_bound hi hp,h.rate_bound hi hp⟩⟩

theorem small_cost {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℝ, 1 ≤ m ∧ m⁻¹ < ε / 2 ∧ ∀ b ≥ m, cost b < ε / 2 := by
  have h := cost_limit.eventually_lt_const (half_pos he)
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have h' : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  obtain ⟨u,hu⟩ := eventually_atTop.1 (h'.eventually_lt_const (half_pos he))
  refine ⟨max 1 (max m u),le_max_left _ _,hu _ ?_,fun b hb => hm b ?_⟩
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hb

theorem general_threshold (hi : LatticeInput) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℝ, 1 ≤ m ∧ ∀ (a t cap : ℝ) (p : Fin 3 → ℝ),
      a ∈ Set.Ioo 0 1 → Law p → rate p {(a,t)} ≤ cap - ε →
      (∀ s : Region, Admissible s → (a,t) ∈ s → cap - 1/m ≤ rate p s) →
      BoundedMahler a m := by
  obtain ⟨m,hm,hm',hcost⟩ := small_cost he
  refine ⟨m,hm,?_⟩
  intro a t cap p ha hp hpt halls
  obtain ⟨s,h⟩ := select ha t
  have hg := halls s h.allowed h.through
  rw [one_div] at hg
  have hlarge : ε/2 < errorTerm a := by linarith [(h.rate_bound hi hp).2]
  unfold errorTerm at hlarge
  split_ifs at hlarge with hx
  · exact ⟨hx,le_of_not_ge (fun hge => (hcost _ hge).not_ge hlarge.le)⟩
  · exact False.elim (hlarge.not_ge (half_pos he).le)

def uniform : Fin 3 → ℝ := fun _ => 1/3

theorem uniform_law : Law uniform := by
  constructor
  · intro i
    norm_num [uniform]
  · norm_num [uniform]

def capacity (a : ℝ) := min (log 3) (log (1/a))

/-- Rapaport--Varjú, Question 1.5. Only vertical lines and rational
graphs arising from actual words are needed in the hypothesis. -/
theorem question_1_5 (hi : LatticeInput) (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℝ, 1 ≤ m ∧ ∀ a t : ℝ, a ∈ Set.Ioo 0 1 →
      rate uniform {(a,t)} ≤ capacity a - ε →
      (∀ s : Region, Admissible s → (a,t) ∈ s →
        capacity a - 1/m ≤ rate uniform s) →
      IsAlgebraic ℚ a ∧ measure (primitive a) ≤ m := by
  obtain ⟨m,hm,h⟩ := general_threshold hi he
  exact ⟨m,hm,fun a t ha => h a t (capacity a) uniform ha uniform_law⟩

end MahlerCurves
