module
public import FractionalOrbit.TightChain
public import FractionalOrbit.Perturb

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι : Type*} [Fintype ι]

def rowLinear (a : ι → ℕ) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun x := rowValue x a
  map_add' x y := by simp [rowValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [rowValue, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

def negCoord (i : ι) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun x := -x i
  map_add' x y := by simp [Pi.add_apply, add_comm]
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- There are finitely many rank profiles even when the scalar field is infinite. -/
theorem finite_profiles (U : ι → Submodule K V) :
    (Set.range (fun A : Submodule K V => (profile U A, finrank K A))).Finite := by
  classical
  let d := finrank K V
  let f : ((ι → Fin (d+1)) × Fin (d+1)) → (ι → ℕ) × ℕ :=
    fun p => (fun i => (p.1 i).val, p.2.val)
  apply (Set.finite_range f).subset
  rintro p ⟨A, rfl⟩
  let aa : ι → Fin (d+1) := fun i => ⟨profile U A i, by
    have hm : profile U A i ≤ d := Submodule.finrank_le _
    omega⟩
  have ha : finrank K A < d+1 := Nat.lt_succ_of_le (Submodule.finrank_le _)
  exact ⟨(aa, ⟨finrank K A, ha⟩), rfl⟩

/-- Select a nondecreasing-objective packing whose nonzero support has no
nontrivial direction annihilating every active dimension inequality. -/
theorem select_best_packing (U : ι → Submodule K V) (x0 : ι → ℚ)
    (hr : ∀ i, 0 < finrank K (U i))
    (hx0 : ∀ i, 0 ≤ x0 i) (hf0 : feasible U x0) :
    ∃ x : ι → ℚ, (∀ i, 0 ≤ x i) ∧ feasible U x ∧
      (∑ i, x0 i) ≤ ∑ i, x i ∧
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
    Sum.elim (fun c => rowLinear c.val.1) negCoord
  let b : R ⊕ ι → ℚ := Sum.elim (fun c => (c.val.2 : ℚ)) (fun _ => 0)
  let O : (ι → ℚ) →ₗ[ℚ] ℚ := rowLinear (fun _ => 1)
  have hL (c : R) (x : ι → ℚ) :
      L (Sum.inl c) x = rowValue x c.val.1 := rfl
  have hb (c : R) : b (Sum.inl c) = c.val.2 := rfl
  have hLneg (i : ι) (x : ι → ℚ) : L (Sum.inr i) x = - x i := rfl
  have hbneg (i : ι) : b (Sum.inr i) = 0 := rfl
  have hO (x : ι → ℚ) : O x = ∑ i, x i := by
    change (∑ i, x i * ((1 : ℕ) : ℚ)) = _
    simp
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
