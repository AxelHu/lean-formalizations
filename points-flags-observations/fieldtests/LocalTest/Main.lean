import LocalTest.Observation

/-! # One observation for all tests and the shell-sensitive entropy theorem -/

noncomputable section
open Finset Real
namespace LocalTest

section Record

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace Reading

open scoped Classical
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : J → Set Ω)

def code (z : Ω) (i : J) : Bool := if z ∈ E i then true else false

def record (hm : ∀ i, MeasurableSet (E i)) : Reading Ω (J → Bool) where
  out := code E
  measurable := by
    intro y
    have eq : {z | code E z = y} = ⋂ i, {z | code E z i = y i} := by
      ext z
      simp only [Set.mem_setOf,Set.mem_iInter,funext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro i
    cases y i with
    | true => simpa [code] using hm i
    | false =>
        have hc : {z | code E z i = false} = (E i)ᶜ := by
          ext z
          simp [code]
        rw [hc]
        exact (hm i).compl

variable [DecidableEq J]

def yes (i : J) : Finset (J → Bool) := univ.filter fun y => y i = true

theorem exact_event (hm : ∀ i, MeasurableSet (E i)) (i : J) :
    {z | (record E hm).out z ∈ yes i} = E i := by
  ext z
  simp [record,yes,code]

end Reading

namespace Channel

variable {X Ω : Type*} [MeasurableSpace Ω] (A : Channel X Ω) {P : Finset X}

open scoped Classical in
theorem read_event {J : Type*} [Fintype J] [DecidableEq J] (E : J → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (x : X) (i : J) :
    (A.readout (Reading.record E hm)).hit x (Reading.yes i) = (A.row x).real (E i) := by
  let R := Reading.record E hm
  change ∑ y ∈ Reading.yes i, (A.row x).real (R.part y) = _
  rw [R.total,Reading.exact_event E hm i]

end Channel

end Record

section Local

open MeasureTheory InformationTheory
open scoped ENNReal NNReal
namespace Channel

variable {X Ω : Type*} [MeasurableSpace Ω] (A : Channel X Ω) {P : Finset X}
    (M : Frame X) (u : Parameters) {L : ℕ} {t : ℝ}

open scoped Classical

def works (j : ℕ) (x : X) (ℓ : ℕ) (E : Set Ω) : Prop :=
  (∀ y ∈ M.base, M.d j x y ≤ 1/(2:ℝ)^ℓ → u.b ≤ (A.row y).real E) ∧
  (∀ y ∈ M.base, (2:ℝ)^(-(u.τ*ℓ)) ≤ M.d j x y → M.d j x y ≤ 1 →
    (A.row y).real E ≤ (2:ℝ)^(-(u.γ*ℓ)))

/-- Local tests on one arbitrary measurable observation. Only scales
before the last possible occupied shell need to be tested. -/
def Local (L : ℕ) : Prop :=
  ∀ j < M.depth, ∀ x ∈ M.base, ∀ ℓ : ℕ, u.first ≤ ℓ → ℓ ≤ L →
    ∃ E : Set Ω, MeasurableSet E ∧ A.works M u j x ℓ E

abbrev Queries (M : Frame X) (L : ℕ) := Fin M.depth × ↥M.base × Fin (L+1)

theorem record_tests (h : A.Local M u L) :
    ∃ R : Reading Ω (Queries M L → Bool), (A.readout R).testRange M u L := by
  have one (i : Queries M L) : ∃ E : Set Ω, MeasurableSet E ∧
      (u.first ≤ i.2.2.val → A.works M u i.1.val i.2.1.val i.2.2.val E) := by
    by_cases hk : u.first ≤ i.2.2.val
    · obtain ⟨E,hm,he⟩ := h _ i.1.isLt _ i.2.1.property _ hk (Nat.le_of_lt_succ i.2.2.isLt)
      exact ⟨E,hm,fun _ => he⟩
    exact ⟨∅,MeasurableSet.empty,fun e => (hk e).elim⟩
  choose E spec using one
  let hm := fun i => (spec i).1
  refine ⟨Reading.record E hm,?_⟩
  intro j hj x hx ℓ hf hl
  let i : Queries M L := (⟨j,hj⟩,⟨x,hx⟩,⟨ℓ,Nat.lt_succ_of_le hl⟩)
  have he : A.works M u j x ℓ (E i) := (spec i).2 hf
  refine ⟨Reading.yes i,?_,?_⟩
  · intro y hy hd
    rw [A.read_event E hm y i]
    exact he.1 y hy hd
  · intro y hy hl' hr
    rw [A.read_event E hm y i]
    exact he.2 y hy hl' hr

end Channel

end Local

section Main

open MeasureTheory InformationTheory
open scoped ENNReal NNReal
namespace Channel

variable {X Ω : Type*} [MeasurableSpace Ω] (A : Channel X Ω) {P : Finset X}
    (M : Frame X) (u : Parameters) {L : ℕ} {t : ℝ}

open scoped Classical

theorem information_nn (P : Finset X) : 0 ≤ A.information P :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg)
    log_two_pos.le

theorem shells_nn : 0 ≤ A.shells M :=
  sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)

theorem exponential (h : A.normalized M.base) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : A.Local M u L)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    A.entropy M.base ≤ u.constant * ((t/L) * A.information M.base +
      exp (-t) * A.shells M) := by
  obtain ⟨R,hR⟩ := A.record_tests M u tests
  have he := (A.readout R).finite_exp M u (A.support h) hd hb hR hl ht
  rw [A.entropy_eq R h] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (A.processing R h) (zero_le_one.trans (u.frac hl ht))) _)
    (zero_le_one.trans u.constant_le))

/-- Local testing theorem in bits with no finiteness, topology
or regularity assumption on the measurable output space. -/
theorem main (h : A.normalized M.base) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : A.Local M u L)
    (hl : u.threshold ≤ L) (ht : (L:ℝ) ≤ t) :
    A.entropy M.base ≤ u.constant * ((t/L) * A.information M.base +
      (2:ℝ)^(-t) * A.shells M) := by
  obtain ⟨R,hR⟩ := A.record_tests M u tests
  have he := (A.readout R).finite_bound M u (A.support h) hd hb hR hl ht
  rw [A.entropy_eq R h] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (A.processing R h) (zero_le_one.trans (u.frac hl ht))) _)
    (zero_le_one.trans u.constant_le))

theorem ratio (h : A.normalized M.base) (hd : M.Doubling u.D)
    (hb : u.b ≤ 1) (tests : A.Local M u L) (hl : u.threshold ≤ L)
    (hh : 0 < A.entropy M.base) :
    A.entropy M.base * L / (L + logPlus (A.shells M / A.entropy M.base)) ≤
      loss u.constant * A.information M.base := by
  exact optimize hh (A.information_nn _) (A.shells_nn M) u.constant_le
    (by exact_mod_cast u.threshold_pos.trans_le hl : (1:ℝ) ≤ L)
    (fun _ ht => A.exponential M u h hd hb tests hl ht)

end Channel

end Main

end LocalTest
end
