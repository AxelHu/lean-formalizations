module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Matching pivots in two filtrations

A vector has last nonzero coordinate i for the first order. Among all
such witnesses choose the earliest possible last coordinate j for the
second order. A single elimination shows that different i give different
j. This compares *any* two orders for which all inversions have the
right weight sign. No dimension formula or enumeration of bases is needed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Finset
open scoped Classical

variable {K I A B R : Type*} [Field K] [LinearOrder A] [LinearOrder B]

/-- The vector has final nonzero entry at i in the order given by the key a. -/
def EndsAt (a : I → A) (x : I → K) (i : I) : Prop :=
  x i ≠ 0 ∧ ∀ t, a i < a t → x t = 0

/-- A pivot of an arbitrary subspace, with the order supplied as a key. -/
def Pivot (a : I → A) (U : Submodule K (I → K)) (i : I) : Prop :=
  ∃ x ∈ U, EndsAt a x i

/-- The second pivot is as early as possible among first-order witnesses. -/
def Matched (a : I → A) (b : I → B) (U : Submodule K (I → K)) (i j : I) : Prop :=
  (∃ x ∈ U, EndsAt a x i ∧ EndsAt b x j) ∧
  ∀ z ∈ U, EndsAt a z i → ∃ t, b j ≤ b t ∧ z t ≠ 0

theorem match_exists [Fintype I] (a : I → A) (b : I → B) (U : Submodule K (I → K))
    {i : I} (hi : Pivot a U i) : ∃ j, Matched a b U i j := by
  let s := univ.filter (fun j => ∃ x ∈ U, EndsAt a x i ∧ EndsAt b x j)
  have witness (x : I → K) (hx : x ∈ U) (he : EndsAt a x i) :
      ∃ j ∈ s, x j ≠ 0 := by
    have hn : (univ.filter (fun t => x t ≠ 0)).Nonempty :=
      ⟨i, mem_filter.mpr ⟨mem_univ _, he.1⟩⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_image _ b hn
    have hne := (mem_filter.mp hj).2
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, x, hx, he, hne, ?_⟩, hne⟩
    intro t hlt
    by_contra ht
    exact (not_le_of_gt hlt) (hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩))
  obtain ⟨x, hx, he⟩ := hi
  obtain ⟨j, hj, _⟩ := witness x hx he
  obtain ⟨k, hk, hmin⟩ := exists_min_image s b ⟨j, hj⟩
  refine ⟨k, (mem_filter.mp hk).2, ?_⟩
  intro z hz hez
  obtain ⟨l, hl, hlz⟩ := witness z hz hez
  exact ⟨l, hmin l hl, hlz⟩

theorem match_no_collision {a : I → A} {b : I → B} (hb : Function.Injective b)
    {U : Submodule K (I → K)} {i k j : I} (h : Matched a b U i j)
    (h' : Matched a b U k j) (hlt : a k < a i) : False := by
  obtain ⟨x, hx, hxi, hxj⟩ := h.1
  obtain ⟨y, hy, hyk, hyj⟩ := h'.1
  let z := y j • x - x j • y
  have hz : z ∈ U := U.sub_mem (U.smul_mem _ hx) (U.smul_mem _ hy)
  have he : EndsAt a z i := by
    constructor
    · simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyk.2 i hlt, mul_zero, sub_zero]
      exact mul_ne_zero hyj.1 hxi.1
    · intro t ht
      simp [z, hxi.2 t ht, hyk.2 t (hlt.trans ht)]
  obtain ⟨t, hle, hne⟩ := h.2 z hz he
  rcases hle.eq_or_lt with heq | hgt
  · have : j = t := hb heq
    subst t
    exact hne (by simp [z, mul_comm])
  · exact hne (by simp [z, hxj.2 t hgt, hyj.2 t hgt])

variable [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def pivots (a : I → A) (U : Submodule K (I → K)) : Finset I :=
  univ.filter (Pivot a U)

@[simp] theorem mem_pivots {a : I → A} {U : Submodule K (I → K)} {i : I} :
    i ∈ pivots a U ↔ Pivot a U i := by simp [pivots]

def mass (p : I → R) (a : I → A) (U : Submodule K (I → K)) : R :=
  ∑ i ∈ pivots a U, p i

theorem mass_le_of_inversions (p : I → R) (hp : ∀ i, 0 ≤ p i)
    {a : I → A} {b : I → B} (ha : Function.Injective a) (hb : Function.Injective b)
    (hinv : ∀ i j, a j ≤ a i → b i ≤ b j → p i ≤ p j)
    (U : Submodule K (I → K)) : mass p a U ≤ mass p b U := by
  have ex (i : I) : ∃ j, i ∈ pivots a U → Matched a b U i j := by
    by_cases h : i ∈ pivots a U
    · obtain ⟨j, hj⟩ := match_exists a b U (mem_pivots.mp h)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => (h h').elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (pivots a U : Set I) := by
    intro i hi k hk he
    have h := hf i hi
    have h' := hf k hk
    rw [← he] at h'
    rcases lt_trichotomy (a i) (a k) with hlt | heq | hgt
    · exact (match_no_collision hb h' h hlt).elim
    · exact ha heq
    · exact (match_no_collision hb h h' hgt).elim
  have sub : (pivots a U).image f ⊆ pivots b U := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨x, hx, _, he⟩ := (hf i hi).1
    exact mem_pivots.mpr ⟨x, hx, he⟩
  calc
    mass p a U ≤ ∑ i ∈ pivots a U, p (f i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨x, _, hxi, hxj⟩ := (hf i hi).1
      exact hinv i (f i) (le_of_not_gt fun h => hxj.1 (hxi.2 _ h))
        (le_of_not_gt fun h => hxi.1 (hxj.2 _ h))
    _ = ∑ j ∈ (pivots a U).image f, p j := (sum_image inj).symm
    _ ≤ mass p b U := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hp i)

end TriplePrice
