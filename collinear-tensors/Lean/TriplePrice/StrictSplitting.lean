module
public import TriplePrice.ImageSteps

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


/-- A map of decreasing filtrations. -/
def Carries (F : Steps K X) (G : Steps K Y) (f : X →ₗ[K] Y) :=
  ∀ u x, x ∈ F.atLevel u → f x ∈ G.atLevel u

variable {J : Type*}

omit [FiniteDimensional K W] in
theorem axis_mem {F : Steps K W} {B : Basis J K W} {a : J → ℝ}
    (h : F.Splits B a) (j : J) : B j ∈ F.atLevel (a j) := by
  classical
  apply (h _ _).mpr
  intro k hk
  by_cases he : j = k
  · exact le_of_eq (congrArg a he)
  · exact (hk (by simp [he])).elim

omit [FiniteDimensional K W] [FiniteDimensional K X] in
theorem constr_carries [Fintype J] {F : Steps K W} {B : Basis J K W} {a : J → ℝ}
    (h : F.Splits B a) (D : Steps K X) (f : J → X) (hf : ∀ j, f j ∈ D.atLevel (a j)) :
    Carries F D (B.constr K f) := by
  intro u x hx
  rw [B.constr_apply_fintype (S := K) f x]
  simp only [Basis.equivFun_apply]
  apply sum_mem
  intro j _
  by_cases hj : B.repr x j = 0
  · simp [hj]
  exact (D.atLevel u).smul_mem _ (D.anti ((h u x).mp hx j hj) (hf j))

omit [FiniteDimensional K W] in
theorem section_of_quotient [Fintype J] (D : Degree K X) (p : X →ₗ[K] W)
    (hp : Function.Surjective p) {B : Basis J K W} {a : J → ℝ}
    (h : (D.projection p hp).Splits B a) :
    ∃ s : W →ₗ[K] X, p.comp s = LinearMap.id ∧ Carries (D.projection p hp) D.steps s := by
  have hm (j : J) : ∃ x ∈ D.step (a j), p x = B j := axis_mem h j
  choose f hf he using hm
  refine ⟨B.constr K f, ?_, constr_carries h D.steps f hf⟩
  apply B.ext
  intro j
  rw [LinearMap.comp_apply, B.constr_basis, he, LinearMap.id_apply]

/- To retract, split the target flag simultaneously with the image subspace,
lift its basis vectors in the range and send the remaining ones to zero. -/
omit [FiniteDimensional K W] in
theorem retraction_of_subspace (E : Degree K Y) (i : W →ₗ[K] Y)
    (hi : Function.Injective i) :
    ∃ r : Y →ₗ[K] W, r.comp i = LinearMap.id ∧ Carries E.steps (E.intersection i hi) r := by
  classical
  have hS : Nested ({LinearMap.range i} : Set (Submodule K Y)) := by
    intro A hA C hC
    rw [Set.mem_singleton_iff] at hA hC
    subst A C
    exact Or.inl le_rfl
  obtain ⟨B, hB⟩ := common_basis E.steps.nested hS
  have h := E.steps.labelled B fun u => hB _ (Or.inl ⟨u,rfl⟩)
  have hr := hB _ (Or.inr (Set.mem_singleton _))
  let b := fun j => E.steps.label (B j)
  have hex (j) : ∃ x ∈ (E.intersection i hi).atLevel (b j),
      (B j ∈ LinearMap.range i → i x = B j) := by
    by_cases hj : B j ∈ LinearMap.range i
    · obtain ⟨x,hx⟩ := hj
      refine ⟨x, ?_, fun _ => hx⟩
      change i x ∈ E.steps.atLevel (b j)
      rw [hx]
      exact axis_mem h j
    exact ⟨0, Submodule.zero_mem _, fun hj' => (hj hj').elim⟩
  choose f hf he using hex
  refine ⟨B.constr K f, ?_, constr_carries h _ f hf⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  apply hi
  rw [B.constr_apply_fintype (S := K) f (i x), map_sum]
  simp only [Basis.equivFun_apply]
  conv_rhs => rw [← B.sum_repr (i x)]
  apply sum_congr rfl
  intro j _
  rw [map_smul]
  by_cases hj : B.repr (i x) j = 0
  · simp [hj]
  rw [he j ((hr (i x)).mp ⟨x,rfl⟩ j hj)]

end TriplePrice.Flags
