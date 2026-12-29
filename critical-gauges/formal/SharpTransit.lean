import SharpStrict
import SharpDynamics
import SharpMoments

/-!
## Bounds on the pieces between return times

A single integrable-square budget controls the largest return letter and
the maximal change during one unfinished return. There is no independence
requirement between the clock and the matrices.
-/

noncomputable section
open Filter Topology ProbabilityTheory MeasureTheory Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem block_split (P : ℕ → V →L[ℝ] V) (i u v : ℕ) :
    block P i (u+v) = block P (i+u) v * block P i u := by
  rw [block, ← List.range'_append_1, prod_append]
  rfl

/-- Dilation in both directions, written with a chosen inverse. -/
structure Control (P : ℕ → V →L[ℝ] V) (M : ℕ → ℝ) : Prop where
  inj : ∀ i, Function.Injective (P i)
  nn : ∀ i, 0 ≤ M i
  up : ∀ i, height (P i) ≤ M i
  inv : ∀ i, ∃ U : V →L[ℝ] V, Function.Injective U ∧ U * P i = 1 ∧ height U ≤ M i

def charge (M : ℕ → ℝ) (i m : ℕ) := ∑ j ∈ range m, M (i+j)

theorem charge_mono {M : ℕ → ℝ} (nn : ∀ i, 0 ≤ M i) (i : ℕ) {m n : ℕ} (le : m ≤ n) :
    charge M i m ≤ charge M i n :=
  sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => nn _)

variable {T A : ℕ → V →L[ℝ] V} {M : ℕ → ℝ} {t : ℕ → ℕ}

/-- The return letters are the actual products over their excursions. -/
def Returns (T A : ℕ → V →L[ℝ] V) (t : ℕ → ℕ) : Prop :=
  ∀ n, A n = block T (t n) (t (n+1) - t n)

theorem Returns.link (h : Returns T A t) (zero : t 0 = 0) (mono : Monotone t) (n : ℕ) :
    block A 0 n = block T 0 (t n) := by
  induction n with
  | zero => rw [zero, block_zero, block_zero]
  | succ n ih =>
    rw [block_succ, ih, zero_add, h]
    have add := block_split T 0 (t n) (t (n+1) - t n)
    rwa [Nat.add_sub_of_le (mono (Nat.le_succ n)), zero_add, eq_comm] at add

def budget (M : ℕ → ℝ) (t : ℕ → ℕ) (n : ℕ) :=
  charge M (t n) (t (n+1) - t n)

variable [Nontrivial V]

theorem Control.upper (c : Control T M) (i m : ℕ) : cost T i m ≤ charge M i m := by
  induction m with
  | zero => simp [cost,charge,height,prodOp]
  | succ m ih =>
    change height (block T i (m+1)) ≤ _
    rw [block_succ,charge,sum_range_succ]
    have b := comp_log (c.inj (i+m)) (prod_inj c.inj (List.range' i m))
    change height (T (i+m) * block T i m) ≤ height (T (i+m)) + cost T i m at b
    rw [add_comm _ (M (i+m))]
    exact b.trans (add_le_add (c.up _) ih)

theorem Control.drop (c : Control T M) (i m : ℕ) :
    cost T 0 i ≤ cost T 0 (i+m) + charge M i m := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    obtain ⟨U,ui,left,b⟩ := c.inv (i+m)
    have d : height (U * block T 0 (i+m+1)) ≤ height U + cost T 0 (i+m+1) :=
      comp_log ui (prod_inj c.inj (List.range' 0 (i+m+1)))
    rw [block_succ,zero_add,← mul_assoc,left,one_mul] at d
    change cost T 0 (i+m) ≤ _ at d
    rw [charge,sum_range_succ,← Nat.add_assoc]
    unfold charge at ih
    linarith only [b,d,ih]

theorem Returns.envelope (h : Returns T A t) (c : Control T M)
    (gap : Tendsto (fun n => |budget M t n| / iteratedScale n) atTop (𝓝 0)) :
    Envelope A := by
  intro ε he
  filter_upwards [small_max gap ε he] with n small
  intro i hi
  rw [h]
  exact (c.upper _ _).trans ((le_abs_self _).trans (small i hi.le))

variable {J K : Type*} [Fintype J] [Fintype K] [Nonempty K]
  {W : J → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
  {P R : ∀ j, ℕ → W j →L[ℝ] W j} {a : K → J → ℝ}

theorem link_total (h : ∀ j, Returns (P j) (R j) t) (zero : t 0 = 0)
    (mono : Monotone t) (a : K → J → ℝ) (n : ℕ) :
    total a P (t n) = total a R n := by
  have eq (j) : cost (P j) 0 (t n) = cost (R j) 0 n :=
    congrArg height ((h j).link zero mono n).symm
  simp only [total,eq]

variable [∀ j, Nontrivial (W j)]

theorem downward (c : ∀ j, Control (P j) M) (nn : ∀ i, 0 ≤ M i)
    (pos : ∀ k j, 0 ≤ a k j)
    (gap : Tendsto (fun n => |budget M t n| / iteratedScale n) atTop (𝓝 0)) :
    Downward (total a P) t := by
  let C := ∑ k, ∑ j, a k j
  have cp : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun j _ => pos _ j
  intro ε he
  have lim := gap.const_mul C
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const he,scale_pos] with n small pn
  intro m left right
  rw [← mul_div_assoc] at small
  have ch : ∀ j, cost (P j) 0 (t n) ≤ cost (P j) 0 m + |budget M t n| := by
    intro j
    have d := (c j).drop (t n) (m - t n)
    rw [Nat.add_sub_of_le left] at d
    exact d.trans (add_le_add le_rfl ((charge_mono nn (t n) (Nat.sub_le_sub_right right.le _)).trans
      (le_abs_self _)))
  refine sup'_le _ _ fun k hk => ?_
  have w : ∑ j, a k j ≤ C := single_le_sum (f := fun k => ∑ j, a k j)
    (fun k _ => sum_nonneg fun j _ => pos k j) hk
  have cmp := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (ch j) (pos k j)
  simp only [mul_add,sum_add_distrib,← sum_mul] at cmp
  refine cmp.trans (add_le_add ?_ ((mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans
    ((div_lt_iff₀ pn).mp small).le))
  exact le_sup' (fun i => ∑ j, a i j * cost (P j) 0 m) hk

end FlagRecovery.Barrier.Passage.Sharp
end
