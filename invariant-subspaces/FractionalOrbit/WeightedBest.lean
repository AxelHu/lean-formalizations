module
public import FractionalOrbit.PackingBest

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι : Type*} [Fintype ι]
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Select a nondecreasing-objective packing whose nonzero support has no
nontrivial direction annihilating every active dimension inequality. -/
theorem select_weighted_packing (U : ι → Submodule K V) (c x0 : ι → ℚ)
    (hr : ∀ i, 0 < finrank K (U i))
    (hx0 : ∀ i, 0 ≤ x0 i) (hf0 : feasible U x0) :
    ∃ x : ι → ℚ, (∀ i, 0 ≤ x i) ∧ feasible U x ∧
      (∑ i, c i * x0 i) ≤ ∑ i, c i * x i ∧
      ∀ z : ι → ℚ, (∀ i, x i = 0 → z i = 0) →
        (∀ A, tight U x A → rowValue z (profile U A) = 0) → z = 0 := by
  classical
  let R := (finite_profiles U).toFinset
  have hmem (A : Submodule K V) : (profile U A, finrank K A) ∈ R :=
    (Set.Finite.mem_toFinset _).2 ⟨A, rfl⟩
  have hactual (c : R) : ∃ A : Submodule K V,
      (profile U A, finrank K A) = c.val :=
    (Set.Finite.mem_toFinset _).1 c.property
  let L : R ⊕ ι → (ι → ℚ) →ₗ[ℚ] ℚ :=
    Sum.elim (fun a => rowLinear a.val.1) negCoord
  let b : R ⊕ ι → ℚ := Sum.elim (fun a => (a.val.2 : ℚ)) (fun _ => 0)
  let O : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ i, c i * x i
      map_add' := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring }
  have hL (c : R) (x : ι → ℚ) :
      L (Sum.inl c) x = rowValue x c.val.1 := rfl
  have hb (c : R) : b (Sum.inl c) = c.val.2 := rfl
  have hLneg (i : ι) (x : ι → ℚ) : L (Sum.inr i) x = - x i := rfl
  have hbneg (i : ι) : b (Sum.inr i) = 0 := rfl
  have hO (x : ι → ℚ) : O x = ∑ i, c i * x i := rfl
  have hbound : ∀ z : ι → ℚ, z ≠ 0 → ∃ c, 0 < L c z := by
    intro z hz
    by_cases hn : ∃ i, z i < 0
    · obtain ⟨i, hi⟩ := hn
      exact ⟨Sum.inr i, by rw [hLneg]; linarith⟩
    push Not at hn
    have hpos : ∃ i, 0 < z i := by
      by_contra! hall
      apply hz
      ext i
      exact le_antisymm (hall i) (hn i)
    obtain ⟨i, hi⟩ := hpos
    let c : R := ⟨(profile U (U i), finrank K (U i)), hmem (U i)⟩
    refine ⟨Sum.inl c, ?_⟩
    rw [hL]
    change 0 < rowValue z (profile U (U i))
    unfold rowValue
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hn j) (by positivity)
    · refine ⟨i, Finset.mem_univ _, mul_pos hi ?_⟩
      unfold profile
      rw [show U i ⊓ U i = U i from inf_idem _]
      exact_mod_cast hr i
  have hinit : ∀ c, L c x0 ≤ b c := by
    intro c
    cases c with
    | inl c =>
      obtain ⟨A, hA⟩ := hactual c
      rw [hL, hb, ← hA]
      exact hf0 A
    | inr i => rw [hLneg, hbneg]; linarith [hx0 i]
  obtain ⟨x, hxall, hOx, hnull⟩ := select_full_tight L b O hbound x0 hinit
  rw [hO, hO] at hOx
  refine ⟨x, ?_, ?_, hOx, ?_⟩
  · intro i
    have h := hxall (Sum.inr i)
    rw [hLneg, hbneg] at h
    linarith
  · intro A
    have h := hxall (Sum.inl (⟨(profile U A, finrank K A), hmem A⟩ : R))
    exact h
  · intro z hz0 hzt
    apply hnull z
    intro c hc
    cases c with
    | inl c =>
      obtain ⟨A, hA⟩ := hactual c
      rw [hL, hb, ← hA] at hc
      rw [hL, ← hA]
      exact hzt A hc
    | inr i =>
      rw [hLneg, hbneg] at hc
      rw [hLneg, hz0 i (by linarith), neg_zero]


end DotExplore.Packing

end
