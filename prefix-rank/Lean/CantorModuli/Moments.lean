module
public import CantorModuli.Optimal

/-!
# The actual balanced process, in rational arithmetic

The normalized state at a parent is a*x. No probability axioms
or independence beyond the prescribed uniform children are assumed.
-/

@[expose] public section
namespace CantorModuli
open Finset

namespace Rule
variable (d : Rule)

def unit (a : ℚ) : ℚ := a*d.dst/d.src

def value (a : ℚ) (x i : ℕ) : ℚ := d.unit a * d.split x i

theorem src_pos : (0:ℚ) < d.src := by exact_mod_cast d.hsrc

theorem unit_pos {a : ℚ} (ha : 0 < a) : 0 < d.unit a :=
  div_pos (mul_pos ha d.pos) d.src_pos

@[simp] theorem mean_const (c : ℚ) : d.mean (fun _ => c) = c := by
  unfold mean
  rw [sum_const,card_range,nsmul_eq_mul,div_eq_iff d.pos.ne']
  ring

theorem mean_add (f g : ℕ → ℚ) :
    d.mean (fun i => f i + g i) = d.mean f + d.mean g := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_sub (f g : ℕ → ℚ) :
    d.mean (fun i => f i - g i) = d.mean f - d.mean g := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_mul (c : ℚ) (f : ℕ → ℚ) :
    d.mean (fun i => c * f i) = c * d.mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]

theorem mean_eq {f g : ℕ → ℚ} (e : ∀ i, f i = g i) : d.mean f = d.mean g :=
  congrArg d.mean (funext e)

theorem mean_value (a : ℚ) (x : ℕ) : d.mean (d.value a x) = a*x := by
  have ht : (∑ i ∈ range d.dst, (d.split x i:ℚ)) = d.src*(x:ℚ) := by
    exact_mod_cast d.sum_split x
  unfold value mean unit
  rw [← mul_sum,ht]
  field_simp [d.src_pos.ne',d.pos.ne']

theorem mean_square (a t : ℚ) (x : ℕ) :
    d.mean (fun i => (d.value a x i - t)^2) =
      (a*x - t)^2 + d.mean (fun i => (d.value a x i - a*x)^2) := by
  have ex (i : ℕ) :
      (d.value a x i - t)^2 =
       (a*x-t)^2 + (d.value a x i - a*x)^2 + 2*(a*x-t)*(d.value a x i - a*x) := by
    ring
  rw [d.mean_eq ex, d.mean_add, d.mean_add, d.mean_const,
    d.mean_mul, d.mean_sub, d.mean_value, d.mean_const]
  ring

theorem split_bounds (x i : ℕ) :
    d.dst*d.split x i ≤ d.src*x + d.dst ∧ d.src*x ≤ d.dst*d.split x i + d.dst := by
  have ht := d.total x
  have he := d.rem_lt x
  rcases d.one_of_two x i with eq | eq
  · rw [eq]; omega
  rw [eq,Nat.mul_add,Nat.mul_one]
  omega

theorem scaled (a : ℚ) (x i : ℕ) :
    (d.dst:ℚ)*(d.value a x i - a*x) =
    d.unit a * ((d.dst:ℚ) * d.split x i - (d.src:ℚ)*x) := by
  unfold value unit
  field_simp [d.src_pos.ne']

theorem value_bounds {a : ℚ} (ha : 0 < a) (x i : ℕ) :
    -(d.unit a) ≤ d.value a x i - a*x ∧ d.value a x i - a*x ≤ d.unit a := by
  obtain ⟨h,k⟩ := d.split_bounds x i
  have h₁ : (d.dst:ℚ)*d.split x i ≤ d.src*(x:ℚ) + d.dst := by exact_mod_cast h
  have h₂ : d.src*(x:ℚ) ≤ (d.dst:ℚ)*d.split x i + d.dst := by exact_mod_cast k
  have hu := (d.unit_pos ha).le
  constructor
  · apply le_of_mul_le_mul_left _ d.pos
    rw [d.scaled]
    linarith only [mul_le_mul_of_nonneg_left h₂ hu]
  · apply le_of_mul_le_mul_left _ d.pos
    rw [d.scaled]
    linarith only [mul_le_mul_of_nonneg_left h₁ hu]

theorem step_square {a : ℚ} (ha : 0 < a) (x i : ℕ) :
    (d.value a x i - a*x)^2 ≤ d.unit a ^ 2 := by
  obtain ⟨u,v⟩ := d.value_bounds ha x i
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem mean_variance {a : ℚ} (ha : 0 < a) (x : ℕ) :
    d.mean (fun i => (d.value a x i - a*x)^2) ≤ d.unit a ^ 2 :=
  (d.mean_mono (g := fun _ => d.unit a^2) (fun i _ => d.step_square ha x i)).trans_eq
    (d.mean_const _)

theorem jump_cost {a : ℚ} (x i : ℕ)
    (hne : d.dst*d.split x i ≠ d.src*x) :
    d.unit a ^ 2 ≤ (d.dst:ℚ)^2 * (d.value a x i - a*x)^2 := by
  rw [← mul_pow,d.scaled,mul_pow]
  have h : (1:ℚ) ≤ ((d.dst:ℚ) * d.split x i - (d.src:ℚ)*x)^2 := by
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have hn : (d.dst:ℚ)*d.split x i + 1 ≤ d.src*(x:ℚ) := by exact_mod_cast hl
      nlinarith only [hn]
    · have hn : d.src*(x:ℚ) + 1 ≤ (d.dst:ℚ)*d.split x i := by exact_mod_cast hl
      nlinarith only [hn]
  simpa using mul_le_mul_of_nonneg_left h (sq_nonneg (d.unit a))

end Rule

theorem best_le_one (rs : List Rule) (x : ℕ) : best occupied rs x ≤ 1 := by
  induction rs generalizing x with
  | nil => simp only [best, occupied]; split <;> simp
  | cons d _ ih =>
    exact (d.mean_mono (g := fun _ => 1) (fun _ _ => ih _)).trans_eq (d.mean_const _)

end CantorModuli
