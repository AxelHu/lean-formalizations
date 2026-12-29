import ExchangeLaw

/-! Concatenating arbitrary finite permutations at random block sizes. -/
noncomputable section
open MeasureTheory Finset
namespace Critical.Shuffle
structure Plan where
  cut : ℕ → ℕ
  start : cut 0 = 0
  growth : StrictMono cut
  perm : ℕ → Equiv.Perm ℕ
  local_perm : ∀ n i, perm n i < cut (n+1) - cut n ↔ i < cut (n+1) - cut n

namespace Plan
variable (b : Plan)

theorem exists_cut (i : ℕ) : ∃ n, i < b.cut (n+1) :=
  ⟨i,lt_of_lt_of_le (Nat.lt_succ_self _) (b.growth.id_le _)⟩

def part (i : ℕ) := Nat.find (b.exists_cut i)

theorem part_lt (i n : ℕ) : b.part i < n ↔ i < b.cut n := by
  constructor
  · intro h
    exact lt_of_lt_of_le (Nat.find_spec (b.exists_cut i)) (b.growth.monotone h)
  · cases n with
    | zero => simp [b.start]
    | succ n => exact fun h => Nat.lt_succ_of_le (Nat.find_min' (b.exists_cut i) h)

theorem bounds (i : ℕ) :
    b.cut (b.part i) ≤ i ∧ i < b.cut (b.part i + 1) :=
  ⟨le_of_not_gt fun h => (lt_irrefl _ ((b.part_lt i _).mpr h)),Nat.find_spec (b.exists_cut i)⟩

def index (i : ℕ) :=
  b.cut (b.part i) + b.perm (b.part i) (i - b.cut (b.part i))

theorem same_part (i : ℕ) : b.part (b.index i) = b.part i := by
  have bd := b.bounds i
  have small := (b.local_perm (b.part i) (i - b.cut (b.part i))).mpr (by omega)
  have top := (b.part_lt (b.index i) (b.part i + 1)).mpr (by unfold index; omega)
  have low := mt (b.part_lt (b.index i) (b.part i)).mp
    (by unfold index; exact Nat.not_lt.mpr (Nat.le_add_right _ _))
  omega

def reverse : Plan where
  cut := b.cut
  start := b.start
  growth := b.growth
  perm n := (b.perm n).symm
  local_perm n i := by simpa using (b.local_perm n ((b.perm n).symm i)).symm

theorem cancel (i : ℕ) : b.reverse.index (b.index i) = i := by
  have h : b.reverse.part (b.index i) = b.part i := b.same_part i
  rw [index,h]
  change b.cut (b.part i) +
    (b.perm (b.part i)).symm (b.index i - b.cut (b.part i)) = i
  rw [index,Nat.add_sub_cancel_left,Equiv.symm_apply_apply,
    Nat.add_sub_of_le (b.bounds i).1]

def reorder : Equiv.Perm ℕ :=
  ⟨b.index,b.reverse.index,b.cancel,b.reverse.cancel⟩

theorem stable (n i : ℕ) : b.reorder i < b.cut n ↔ i < b.cut n := by
  rw [← part_lt,← part_lt]
  change b.part (b.index i) < n ↔ _
  rw [same_part]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_index (B : Ω → Plan)
    (mc : ∀ i, Measurable fun w => (B w).cut i)
    (mp : ∀ n i, Measurable fun w => (B w).perm n i)
    (i : ℕ) : Measurable fun w => (B w).reorder i := by
  have ma : Measurable (fun w => (B w).part i) :=
    measurable_find (p := fun w n => i < (B w).cut (n+1))
      (fun w => (B w).exists_cut i) (fun n => measurableSet_lt measurable_const (mc _))
  have eval {f : Ω → ℕ → ℕ} (mf : ∀ n, Measurable fun w => f w n)
      {a : Ω → ℕ} (m : Measurable a) : Measurable fun w => f w (a w) :=
    (measurable_from_prod_countable_right
      (f := fun z : ℕ × Ω => f z.2 z.1) mf).comp (m.prodMk measurable_id)
  have x := eval (f := fun w => (B w).cut) mc ma
  exact x.add (eval (f := fun w n => (B w).perm n (i - (B w).cut ((B w).part i)))
    (fun n => eval (f := fun w => (B w).perm n) (mp n) (measurable_const.sub x)) ma)

end Plan
end Critical.Shuffle
