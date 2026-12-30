import RootLikelihood
import Mathlib.Order.Interval.Finset.Nat

/-! ### BandDelay -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! A failure, once visible, prevents later charges. -/
variable {Ω : Type*}

def live (d : ℕ) (e : ℕ → Ω → Prop) (i : ℕ) (ω : Ω) : Prop :=
  ∀ j, j + d ≤ i → ¬ e j ω

def failed (e : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) : Prop :=
  ∃ j < n, e j ω

lemma live_mono (d : ℕ) (e : ℕ → Ω → Prop) (i : ℕ) (ω : Ω) :
    mark (live d e (i+1)) ω ≤ mark (live d e i) ω := by
  by_cases h : live d e (i+1) ω
  · have h' : live d e i ω := fun j hj => h j (Nat.le_succ_of_le hj)
    simp [mark, h, h']
  · simpa [mark, h] using mark_pos (live d e i) ω

lemma final_mark {d : ℕ} (hd : 0 < d) (e : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) :
    1 ≤ mark (live d e n) ω + mark (failed e n) ω := by
  by_cases h : failed e n ω
  · simpa [mark, h] using mark_pos (live d e n) ω
  · have hl : live d e n ω := fun j hj hj' => h ⟨j, by omega, hj'⟩
    simp [mark, h, hl]

theorem charge (d : ℕ) (e : ℕ → Ω → Prop) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, mark (live d e i) ω * mark (e i) ω) ≤
    d * mark (failed e n) ω := by
  by_cases h : failed e n ω
  · have has : ∃ j, e j ω := by
      obtain ⟨j, _, hj⟩ := h
      exact ⟨j, hj⟩
    let a := Nat.find has
    have ha : e a ω := Nat.find_spec has
    have bound (i : ℕ) :
        mark (live d e i) ω * mark (e i) ω ≤
        if i ∈ Finset.Ico a (a+d) then 1 else 0 := by
      by_cases he : e i ω
      · by_cases hl : live d e i ω
        · have hi : a ≤ i := Nat.find_min' has he
          have hi' := lt_of_not_ge (fun hi' => hl a hi' ha)
          simp [mark, he, hl, hi, hi']
        · simp only [mark, if_neg hl, zero_mul]
          split <;> norm_num
      · simp only [mark, if_neg he, mul_zero]
        split <;> norm_num
    calc
      _ ≤ ∑ i ∈ Finset.range n, (if i ∈ Finset.Ico a (a+d) then (1:ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => bound i
      _ ≤ ∑ _i ∈ Finset.Ico a (a+d), (1:ℝ) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi =>
          (Finset.mem_filter.mp hi).2) fun _ _ _ => zero_le_one
      _ = _ := by simp [Nat.card_Ico, mark, h]
  · have hn (i : ℕ) (hi : i ∈ Finset.range n) : ¬ e i ω :=
      fun he => h ⟨i, Finset.mem_range.mp hi, he⟩
    rw [Finset.sum_eq_zero (fun i hi => by simp [mark, hn i hi])]
    simp [mark, h]

end BandEnergy
end

/-! ### BandTree -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! A nested sequence of observations with extra information in the labels. -/

variable {Ω X Y : Type*} [Fintype Y]

structure Tree (Ω X Y : Type*) [Fintype Y] where
  v : ℕ → View Ω X Y
  prev : ℕ → X → X
  seen : ℕ → X → Y
  history : ∀ j ω, prev j ((v (j+1)).label ω) = (v j).label ω
  outcome : ∀ j ω, seen j ((v (j+1)).label ω) = (v j).child ω

namespace Tree

variable (T : Tree Ω X Y)

/-- Visibility of a failure at the specified later level. -/
def delay (d : ℕ) (e : ℕ → Ω → Prop) : Prop :=
  ∀ j ω ω', (T.v (j+d)).label ω = (T.v (j+d)).label ω' → (e j ω ↔ e j ω')

lemma refines {i n : ℕ} (hin : i ≤ n) {ω ω' : Ω}
    (h : (T.v n).label ω = (T.v n).label ω') :
    (T.v i).label ω = (T.v i).label ω' := by
  induction n, hin using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    apply ih
    rw [← T.history j ω, ← T.history j ω', h]

def visible (d : ℕ) (e : ℕ → Ω → Prop) (j : ℕ) (x : X) : Prop :=
  ∃ ω, (T.v j).label ω = x ∧ live d e j ω

lemma detectable {d : ℕ} {e : ℕ → Ω → Prop} (h : T.delay d e) (j : ℕ) (ω : Ω) :
    mark (T.visible d e j) ((T.v j).label ω) = mark (live d e j) ω := by
  have hlive : T.visible d e j ((T.v j).label ω) ↔ live d e j ω := by
    constructor
    · rintro ⟨ω', hx, hl⟩ i hi
      exact fun hf => hl i hi ((h i ω' ω (T.refines hi hx)).mpr hf)
    · exact fun hl => ⟨ω, rfl, hl⟩
  simp [mark, hlive]

variable [Fintype Ω]

def weight (w : Ω → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | j+1 => fun x => (T.v j).next w (weight w j) (T.prev j x) (T.seen j x)

def z (w : Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ := T.weight w j ((T.v j).label ω)

lemma weight_bounds (w : Ω → ℝ) (j : ℕ) (x : X) :
    0 ≤ T.weight w j x ∧ T.weight w j x ≤ 1 := by
  induction j generalizing x with
  | zero => simp [weight]
  | succ j ih =>
    exact (T.v j).next_bounds (fun l => (ih l).1) w _ _

lemma z_bounds (w : Ω → ℝ) (j : ℕ) (ω : Ω) : 0 ≤ T.z w j ω ∧ T.z w j ω ≤ 1 :=
  T.weight_bounds w j _

lemma z_succ (w : Ω → ℝ) (j : ℕ) (ω : Ω) :
    T.z w (j+1) ω =
    (T.v j).next w (T.weight w j) ((T.v j).label ω) ((T.v j).child ω) := by
  simp only [z, weight, T.history, T.outcome]

def debt (w : Ω → ℝ) (d : ℕ) (e : ℕ → Ω → Prop) (j : ℕ) : ℝ :=
  avg w (fun ω => mark (live d e j) ω * (1 - T.z w j ω)^2)

variable [Fintype X]

lemma increment {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {d : ℕ}
    {e : ℕ → Ω → Prop} (h : T.delay d e) (j : ℕ) :
    T.debt w d e (j+1) ≤ T.debt w d e j +
      2 * ((T.v j).compare w (e j) + avg w (fun ω => mark (live d e j) ω * mark (e j) ω)) := by
  have ht := (T.v j).layer_loss hw (e j)
    (fun x => (T.weight_bounds w j x).2)
    (mark_pos (T.visible d e j)) (mark_le (T.visible d e j))
  simp only [T.detectable h, ← T.z_succ] at ht
  apply le_trans _ ht
  exact avg_mono hw fun ω => mul_le_mul_of_nonneg_right (live_mono d e j ω) (sq_nonneg _)

end Tree

end BandEnergy
end

/-! ### BandBound -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! The total cost of delayed failures and the clipped likelihood. -/

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

theorem total_charge {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (d : ℕ) (e : ℕ → Ω → Prop) (n : ℕ) :
    (∑ i ∈ Finset.range n, avg w (fun ω => mark (live d e i) ω * mark (e i) ω)) ≤
    d * avg w (mark (failed e n)) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← Finset.mul_sum, mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (charge d e n ω) (hw ω)

namespace Tree
variable (T : Tree Ω X Y)

def error (w : Ω → ℝ) (d : ℕ) (e : ℕ → Ω → Prop) (n : ℕ) : ℝ :=
  2 * (∑ j ∈ Finset.range n, (T.v j).compare w (e j)) +
    (2 * d + 1) * avg w (mark (failed e n))

theorem deficit {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {d : ℕ} (hd : 0 < d)
    {e : ℕ → Ω → Prop} (h : T.delay d e) (n : ℕ) :
    avg w (fun ω => (1 - T.z w n ω)^2) ≤ T.error w d e n := by
  have t := Finset.sum_le_sum (s := Finset.range n) fun j _ =>
    sub_le_iff_le_add'.mpr (T.increment hw h j)
  rw [Finset.sum_range_sub, ← Finset.mul_sum, Finset.sum_add_distrib] at t
  have start : T.debt w d e 0 = 0 := by simp [debt, z, weight, avg]
  have restore_last : avg w (fun ω => (1 - T.z w n ω)^2) ≤
      T.debt w d e n + avg w (mark (failed e n)) := by
    unfold debt avg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw ω)
    have hb := T.z_bounds w n ω
    have hs : (1 - T.z w n ω)^2 ≤ 1 := by
      nlinarith only [hb.1, hb.2]
    have hmark := final_mark hd e n ω
    have aux := mul_le_mul_of_nonneg_right hmark (sq_nonneg (1 - T.z w n ω))
    have aux' := mul_le_of_le_one_right (mark_pos (failed e n) ω) hs
    linarith only [aux, aux']
  unfold error
  linarith only [t, start, restore_last, total_charge hw d e n]

/-- A terminal test evaluated backwards at the desired target probabilities.
The label at a level can reveal more than the observations used in the test. -/
structure Test where
  value : ℕ → X → ℝ
  after : ℕ → X → Y → ℝ
  pos : ∀ j x y, 0 ≤ after j x y
  step : ∀ j x, value j x = ∑ y, (T.v j).u x y * after j x y
  agrees : ∀ j ω, value (j+1) ((T.v (j+1)).label ω) =
    after j ((T.v j).label ω) ((T.v j).child ω)

def testMass (w : Ω → ℝ) (A : T.Test) (n : ℕ) : ℝ :=
  avg w (fun ω => T.z w n ω ^ 2 * A.value n ((T.v n).label ω))

theorem uniform {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : T.Test) (n : ℕ) :
    T.testMass w A n ≤ avg w (fun ω => A.value 0 ((T.v 0).label ω)) := by
  induction n with
  | zero => simp [testMass, z, weight]
  | succ n ih =>
    have aux := (T.v n).layer_test hw (fun x => (T.weight_bounds w n x).1) (A.pos n)
    simp only [← T.z_succ, ← A.step, ← A.agrees] at aux
    exact aux.trans ih

/-- Finite event bound. The exceptional term uses the probability of a union. -/
theorem event_bound {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {d : ℕ} (hd : 0 < d)
    {e : ℕ → Ω → Prop} (h : T.delay d e) (A : T.Test) (n : ℕ)
    (hA : ∀ x, 0 ≤ A.value n x ∧ A.value n x ≤ 1) :
    avg w (fun ω => A.value n ((T.v n).label ω)) ≤
    2 * avg w (fun ω => A.value 0 ((T.v 0).label ω)) + 2 * T.error w d e n := by
  have aux : avg w (fun ω => A.value n ((T.v n).label ω)) ≤
      2 * T.testMass w A n + 2 * avg w (fun ω => (1 - T.z w n ω)^2) := by
    unfold testMass avg
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have ha := hA ((T.v n).label ω)
    have ht := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg (1 - T.z w n ω))
    have hu := mul_nonneg (sq_nonneg (1 - 2 * T.z w n ω)) ha.1
    rw [mul_left_comm (2:ℝ) (w ω), mul_left_comm (2:ℝ) (w ω), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht, hu]) (hw ω)
  linarith only [aux, T.uniform hw A n, T.deficit hw hd h n]

end Tree

end BandEnergy
end
