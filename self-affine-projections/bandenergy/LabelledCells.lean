import RootLikelihood
import Delays

/-! ### BandGrouping -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Grouping atoms, and comparison at a prescribed upper mass. -/

variable {Ω D : Type*} [Fintype Ω]

def basket (w : Ω → ℝ) (b : Ω → D) (i : D) : ℝ :=
  ∑ ω, if b ω = i then w ω else 0

lemma basket_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (b : Ω → D) (i : D) :
    0 ≤ basket w b i := by
  refine Finset.sum_nonneg fun ω _ => ?_
  split
  · exact hw ω
  · exact le_rfl

variable [Fintype D]

lemma basket_total (w : Ω → ℝ) (b : Ω → D) : (∑ i, basket w b i) = ∑ ω, w ω := by
  unfold basket
  rw [Finset.sum_comm]
  simp

lemma contraction {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (b : Ω → D) :
    distance (basket p b) (basket q b) ≤ distance p q := by
  unfold distance
  rw [← basket_total (fun ω => loss (p ω) (q ω)) b]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := fun ω => if b ω = i then p ω else 0
  let v := fun ω => if b ω = i then q ω else 0
  have hu : ∀ ω, 0 ≤ u ω := fun ω => by
    unfold u
    split
    · exact hp ω
    · exact le_rfl
  have hv : ∀ ω, 0 ≤ v ω := fun ω => by
    unfold v
    split
    · exact hq ω
    · exact le_rfl
  have aux := Real.sum_sqrt_mul_sqrt_le Finset.univ hu hv
  change loss (∑ ω, u ω) (∑ ω, v ω) ≤ _
  calc
    _ ≤ ∑ ω, loss (u ω) (v ω) := by
      rw [expand (Finset.sum_nonneg fun ω _ => hu ω) (Finset.sum_nonneg fun ω _ => hv ω)]
      simp_rw [fun ω => expand (hu ω) (hv ω), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [aux]
    _ = _ := by
      unfold basket
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : b ω = i <;> simp [h, u, v, loss]

def overflow (p c : D → ℝ) : ℝ :=
  ∑ i, max (Real.sqrt (p i) - Real.sqrt (c i)) 0 ^ 2

lemma overflow_le {p q c : D → ℝ} (h : ∀ i, q i ≤ c i) :
    overflow p c ≤ distance p q := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold loss
  rw [sq_le_sq, abs_of_nonneg (le_max_right _ 0)]
  exact max_le ((sub_le_sub_left (Real.sqrt_le_sqrt (h i)) _).trans (le_abs_self _))
    (abs_nonneg _)

lemma tilted {w z : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hz : ∀ ω, 0 ≤ z ω) :
    distance w (fun ω => w ω * z ω ^ 2) = avg w (fun ω => (1-z ω)^2) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold loss
  rw [Real.sqrt_mul (hw ω), Real.sqrt_sq (hz ω)]
  have he : Real.sqrt (w ω) - Real.sqrt (w ω) * z ω = Real.sqrt (w ω) * (1-z ω) := by ring
  rw [he, mul_pow, Real.sq_sqrt (hw ω)]

end BandEnergy
end

/-! ### BandProjection -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Project the comparison away from the extra labels. -/

variable {Ω X Y D : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype D]

namespace Tree
variable (T : Tree Ω X Y)

/-- For each terminal cell use the test of reaching that cell under the target
transitions. Its initial mass can be bounded by volume times the coarsest density. -/
theorem projected {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {d : ℕ} (hd : 0 < d)
    {e : ℕ → Ω → Prop} (h : T.delay d e) (n : ℕ)
    (b : Ω → D) (cap : D → ℝ) (A : D → T.Test)
    (last : ∀ i ω, (A i).value n ((T.v n).label ω) = if b ω = i then 1 else 0)
    (first : ∀ i, avg w (fun ω => (A i).value 0 ((T.v 0).label ω)) ≤ cap i) :
    overflow (basket w b) cap ≤ T.error w d e n := by
  let q := fun ω => w ω * T.z w n ω ^ 2
  have hq : ∀ ω, 0 ≤ q ω := fun ω => mul_nonneg (hw ω) (sq_nonneg _)
  have hc : ∀ i, basket q b i ≤ cap i := by
    intro i
    have ht := (T.uniform hw (A i) n).trans (first i)
    refine le_trans (le_of_eq ?_) ht
    unfold basket testMass avg
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hcell : b ω = i <;> simp [last, q, hcell]
  calc
    _ ≤ distance (basket w b) (basket q b) := overflow_le hc
    _ ≤ distance w q := contraction hw hq b
    _ = avg w (fun ω => (1 - T.z w n ω)^2) :=
      tilted hw fun ω => (T.z_bounds w n ω).1
    _ ≤ _ := T.deficit hw hd h n

end Tree

end BandEnergy
end

/-! ### BandWindows -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Finite geometric ranges. Two end windows pay for all increments. -/

open Finset

theorem offset_sum (f : ℕ → ℝ) (m n : ℕ) :
    (∑ j ∈ range n, (f (m+j) - f j)) =
    ∑ i ∈ range m, (f (n+i) - f i) := by
  have h : ∑ i ∈ range (m+n), f i = ∑ i ∈ range (n+m), f i := by rw [Nat.add_comm m n]
  rw [sum_range_add, sum_range_add f n m] at h
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith only [h]

lemma bounded_windows {f : ℕ → ℝ} {top : ℝ} (hf : Monotone f) (h : ∀ j, f j ≤ top)
    (m n : ℕ) :
    (∑ j ∈ range n, (f (m+j) - f j)) ≤ m * (top - f 0) := by
  rw [offset_sum]
  calc
    _ ≤ ∑ _i ∈ range m, (top - f 0) := sum_le_sum fun i _ =>
      sub_le_sub (h _) (hf (Nat.zero_le i))
    _ = _ := by simp [mul_sub]

variable {Ω X Y D : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype D]

namespace Tree
variable (T : Tree Ω X Y)

/-- Quantitative output after summing the boundary information increments. -/
theorem estimate {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {d : ℕ} (hd : 0 < d)
    {e : ℕ → Ω → Prop} (h : T.delay d e) (n : ℕ)
    (b : Ω → D) (cap : D → ℝ) (A : D → T.Test)
    (last : ∀ i ω, (A i).value n ((T.v n).label ω) = if b ω = i then 1 else 0)
    (first : ∀ i, avg w (fun ω => (A i).value 0 ((T.v 0).label ω)) ≤ cap i)
    {f err : ℕ → ℝ} {top : ℝ} (hf : Monotone f) (hub : ∀ j, f j ≤ top)
    (step : ∀ j < n, (T.v j).compare w (e j) ≤
      3 * (err j + (f (d+j) - f j))) :
    overflow (basket w b) cap ≤
    6 * ((∑ j ∈ range n, err j) + d * (top - f 0)) +
    (2 * d + 1) * avg w (mark (failed e n)) := by
  apply (T.projected hw hd h n b cap A last first).trans
  have hs := sum_le_sum (s := range n) fun j hj => step j (mem_range.mp hj)
  rw [← mul_sum, sum_add_distrib] at hs
  unfold error
  linarith only [hs, bounded_windows hf hub d n]

end Tree

end BandEnergy
end
