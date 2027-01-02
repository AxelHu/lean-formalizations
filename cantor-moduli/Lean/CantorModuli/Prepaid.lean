module
public import CantorModuli.Composition

/-!
# The other budget uses the first power

Follow the least occupied child in the same actual split. Every
nonzero normalized jump on this path has the same sign.
-/

@[expose] public section
namespace CantorModuli

def minimumCount : List Rule → ℕ → ℕ
  | [], x => x
  | d::rs, x => minimumCount rs (d.low x)

def firstCost : List Rule → ℚ → ℚ
  | [], _ => 0
  | d::rs, a => d.unit a + firstCost rs (d.unit a)

def StepCap (W : ℚ) : List Rule → ℚ → Prop
  | [], _ => True
  | d::rs, a => d.unit a ≤ W ∧ StepCap W rs (d.unit a)

variable {d : Rule} {p t : List Rule} {a D v W : ℚ} {x : ℕ}

theorem Rule.least (d : Rule) (x : ℕ) :
    d.split x (d.extra x) = d.low x := by simp [split]

theorem Rule.drop_bounds (d : Rule) (ha : 0 < a) (x : ℕ) :
    0 ≤ a*x-d.unit a*d.low x ∧ a*x-d.unit a*d.low x ≤ d.unit a := by
  have ht : (d.dst:ℚ)*d.low x ≤ d.src*(x:ℚ) := by
    exact_mod_cast (show d.dst*d.low x ≤ d.src*x from
      (Nat.le_add_right _ _).trans_eq (d.total x))
  have hs := (d.value_bounds ha x (d.extra x)).1
  rw [value, d.least] at hs
  constructor
  · rw [unit]
    apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ d.src_pos]
    linarith only [mul_le_mul_of_nonneg_left ht ha.le]
  · linarith only [hs]

@[simp] theorem minimum_zero (p : List Rule) : minimumCount p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [minimumCount,Rule.low,ih]

theorem suffix_pos (p : List Rule) (ha : 0 < a) : 0 < finish p a := by
  induction p generalizing a with
  | nil => exact ha
  | cons d _ ih => exact ih (d.unit_pos ha)

theorem drop_range (p : List Rule) (ha : 0 < a) (x : ℕ) :
    0 ≤ a*x - finish p a * minimumCount p x ∧
    a*x - finish p a * minimumCount p x ≤ firstCost p a := by
  induction p generalizing x a with
  | nil => simp [minimumCount,finish,firstCost]
  | cons d t ih =>
    obtain ⟨l,r⟩ := ih (d.unit_pos ha) (d.low x)
    obtain ⟨u,v⟩ := d.drop_bounds ha x
    rw [minimumCount,finish,firstCost]
    constructor
    · linarith only [l,u]
    · linarith only [v,r]

theorem Spend.on_minimum (sp : Spend D p a x v) (cap : StepCap W p a)
    (ha : 0 < a) (hx : a*x ≤ D) (pos : 0 < minimumCount p x) :
    v ≤ W * (a*x - finish p a * minimumCount p x) := by
  induction p generalizing a v x with
  | nil =>
    rcases sp with high | hz | done
    · exact (high.not_ge hx).elim
    · simp [hz] at pos
    simpa [finish,minimumCount] using done
  | cons d rs ih =>
    rcases sp with high | hz | h
    · exact (high.not_ge hx).elim
    · simp [hz] at pos
    obtain ⟨hp,ht⟩ := cap
    have next := h _ (d.rem_lt x)
    rw [Rule.least, Rule.value, Rule.least] at next
    obtain ⟨l,u⟩ := d.drop_bounds ha x
    have part := ih next ht (d.unit_pos ha) ((sub_nonneg.mp l).trans hx) pos
    rw [finish, minimumCount]
    linarith only [part,mul_le_mul_of_nonneg_right (u.trans hp) l]

@[simp] theorem count_append (p t : List Rule) (x : ℕ) :
    minimumCount (p++t) x = minimumCount t (minimumCount p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons d _ ih => exact ih (d.low x)

@[simp] theorem finish_append (p t : List Rule) (a : ℚ) :
    finish (p++t) a = finish t (finish p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons d _ ih => exact ih (d.unit a)

inductive FirstBound (D : ℚ) : List Rule → ℚ → ℚ → Prop where
  | part {p : List Rule} {a v W : ℚ} (hw : 0 < W)
      (cap : StepCap W p a) (input : Certified D p a (W*v)) : FirstBound D p a v
  | skip (p : List Rule) (a : ℚ) : FirstBound D p a 0
  | append {p t : List Rule} {a v u : ℚ} (head : FirstBound D p a v)
      (tail : FirstBound D t (finish p a) u) : FirstBound D (p++t) a (v+u)

theorem FirstBound.necessary (h : FirstBound D p a v)
    (ha : 0 < a) (hx : a*x ≤ D) (pos : 0 < minimumCount p x) :
    v ≤ a*x - finish p a * minimumCount p x := by
  induction h generalizing x with
  | part hw cap input =>
    exact le_of_mul_le_mul_left ((input.spend x).on_minimum cap ha hx pos) hw
  | skip => exact (drop_range _ ha x).1
  | @append p t a _ _ _ _ he ht =>
    rw [count_append] at pos
    have pos' : 0 < minimumCount p x := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,minimum_zero] at pos
      exact (lt_irrefl _ pos)
    have h₁ := he ha hx pos'
    have h₂ := ht (suffix_pos p ha) ((sub_nonneg.mp (drop_range p ha x).1).trans hx) pos
    rw [count_append,finish_append]
    linarith only [h₁,h₂]

theorem prepaid (h : FirstBound x p 1 v) :
    (0 < minimumCount p x → v < x) ∧ (firstCost p 1 < x → 0 < minimumCount p x) := by
  constructor
  · intro hp
    have he := h.necessary one_pos (by simp : (1:ℚ)*x ≤ x) hp
    have hl := mul_pos (suffix_pos p one_pos) (show 0 < (minimumCount p x:ℚ) by
      exact_mod_cast hp)
    linarith only [hl,he]
  · intro hs
    by_contra! hw
    have he := (drop_range p one_pos x).2
    rw [Nat.eq_zero_of_le_zero hw] at he
    simp at he
    exact hs.not_ge he

end CantorModuli
