module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Artinian.Module

/-!
# Removing a line from two flags

Choose a vector in the first nonzero intersection with the first flag.
A functional cutting out this vector can be made to vanish on every step
of the second flag that misses it. Only chain conditions are used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

def Nested (S : Set (Submodule K W)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≤ B ∨ B ≤ A

theorem first_line {S : Set (Submodule K W)} (hS : Nested S)
    {H : Submodule K W} (hn : H ≠ ⊥) :
    ∃ x ∈ H, x ≠ (0 : W) ∧ ∀ A ∈ S, H ⊓ A ≠ ⊥ → x ∈ A := by
  let P := {N : Submodule K W | N ≠ ⊥ ∧ (N = H ∨ ∃ A ∈ S, N = H ⊓ A)}
  obtain ⟨N, ⟨hnz, hN⟩, hmin⟩ :=
    wellFounded_lt.has_min P ⟨H, hn, Or.inl rfl⟩
  obtain ⟨x, hx, hnx⟩ := exists_mem_ne_zero_of_ne_bot hnz
  have hle : N ≤ H := by
    rcases hN with rfl | ⟨A, _, rfl⟩
    · exact le_rfl
    · exact inf_le_left
  refine ⟨x, hle hx, hnx, ?_⟩
  intro A hA ha
  have hm := hmin (H ⊓ A) ⟨ha, Or.inr ⟨A, hA, rfl⟩⟩
  have hcmp : N ≤ H ⊓ A ∨ H ⊓ A ≤ N := by
    rcases hN with rfl | ⟨B, hB, rfl⟩
    · exact Or.inr inf_le_left
    rcases hS A hA B hB with h | h
    · exact Or.inr (inf_le_inf_left H h)
    · exact Or.inl (inf_le_inf_left H h)
  have hna : N ≤ H ⊓ A := hcmp.elim id fun h => by
    by_contra h'
    exact hm (lt_of_le_not_ge h h')
  exact (mem_inf.mp (hna hx)).2

theorem last_kernel {T : Set (Submodule K W)} (hT : Nested T)
    {x : W} (hx : x ≠ 0) :
    ∃ f : Dual K W, f x ≠ 0 ∧ ∀ A ∈ T, x ∉ A → ∀ y ∈ A, f y = 0 := by
  let P := {N : Submodule K W | x ∉ N ∧ (N = ⊥ ∨ N ∈ T)}
  obtain ⟨N, ⟨hn, hN⟩, hmax⟩ :=
    wellFounded_gt.has_min P ⟨⊥, by simpa using hx, Or.inl rfl⟩
  obtain ⟨f, hfx, hf⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨f, hfx, ?_⟩
  intro A hA hax y hy
  have hm := hmax A ⟨hax, Or.inr hA⟩
  have hcmp : A ≤ N ∨ N ≤ A := by
    rcases hN with rfl | h
    · exact Or.inr bot_le
    · exact hT A hA N h
  have han : A ≤ N := hcmp.elim id fun h => by
    by_contra h'
    exact hm (lt_of_le_not_ge h h')
  have h : f y ∈ N.map f := ⟨y, han hy, rfl⟩
  rwa [hf, mem_bot] at h

/-- The rank-one projection onto x preserves every induced step of both
flags. A choice of scalar independent of the step is essential. -/
theorem peel {S T : Set (Submodule K W)} (hS : Nested S) (hT : Nested T)
    {H : Submodule K W} (hn : H ≠ ⊥) :
    ∃ x ∈ H, ∃ J : Submodule K W, J < H ∧ x ∉ J ∧
      ∀ y ∈ H, ∃ a : K, y - a • x ∈ J ∧
        ∀ A ∈ insert ⊤ (S ∪ T), y ∈ A → a = 0 ∨ x ∈ A := by
  obtain ⟨x, hx, hx₀, hxS⟩ := first_line hS hn
  obtain ⟨f, hf, hfT⟩ := last_kernel hT hx₀
  let J := H ⊓ LinearMap.ker f
  have nx : x ∉ J := fun h => hf ((LinearMap.mem_ker).mp (mem_inf.mp h).2)
  refine ⟨x, hx, J, lt_of_le_not_ge inf_le_left (fun h => nx (h hx)), nx, ?_⟩
  intro y hy
  refine ⟨f y / f x, mem_inf.mpr ⟨H.sub_mem hy (H.smul_mem _ hx), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf, sub_self]
  intro A hA hya
  rcases hA with rfl | ha | ha
  · exact Or.inr mem_top
  · by_cases h : H ⊓ A = ⊥
    · have hz : y ∈ H ⊓ A := ⟨hy, hya⟩
      rw [h, mem_bot] at hz
      exact Or.inl (by simp [hz])
    · exact Or.inr (hxS A ha h)
  by_cases h : x ∈ A
  · exact Or.inr h
  exact Or.inl (by rw [hfT A ha h y hya, zero_div])

end TriplePrice.Flags
