module
public import FractionalOrbit.WeightedRounding

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- Arbitrary ambient vector spaces, finite subspaces, nonnegative rational
objective weights. The selected subfamily spans an actual direct sum. -/
theorem fractional_direct_sum_rounding (U : ι → Submodule K V)
    [∀ i, FiniteDimensional K (U i)] (r : ℕ)
    (hr : 0 < r) (hrU : ∀ i, finrank K (U i) = r)
    (c x : ι → ℚ) (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ A : Submodule K V, FiniteDimensional K A →
      rowValue x (profile U A) ≤ (finrank K A : ℚ)) :
    ∃ J : Finset ι, DirectRank U r J ∧
      ∑ i, c i*x i ≤ roundFactor r * ∑ i ∈ J, c i := by
  classical
  let Z : Submodule K V := ⨆ i, U i
  let : FiniteDimensional K Z := Submodule.finiteDimensional_iSup U
  let U' : ι → Submodule K Z := fun i => (U i).comap Z.subtype
  have hinj : Function.Injective Z.subtype := Subtype.val_injective
  have hmap (i : ι) : (U' i).map Z.subtype = U i := by
    apply Submodule.map_comap_eq_of_le
    rw [Submodule.range_subtype]
    exact le_iSup U i
  have hmapinf (A B : Submodule K Z) :
      (A ⊓ B).map Z.subtype = A.map Z.subtype ⊓ B.map Z.subtype := by
    rw [Submodule.map_inf_eq_map_inf_comap, Submodule.comap_map_eq_of_injective hinj]
  have hdim (A : Submodule K Z) :
      finrank K A = finrank K (A.map Z.subtype) :=
    (Submodule.equivMapOfInjective Z.subtype hinj A).finrank_eq
  have hprofile (A : Submodule K Z) (i : ι) :
      profile U' A i = profile U (A.map Z.subtype) i := by
    unfold profile
    rw [hdim, hmapinf, hmap]
  let S : Finset ι := Finset.univ.filter (fun i => 0 < c i)
  have hpack (A : Submodule K Z) :
      ∑ i ∈ S, x i*(profile U' A i : ℚ) ≤ (finrank K A : ℚ) := by
    have hh := hf (A.map Z.subtype) (by infer_instance)
    rw [← hdim A] at hh
    unfold rowValue at hh
    calc
      _ ≤ ∑ i, x i*(profile U' A i : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (hx i) (by positivity))
      _ ≤ _ := by simpa only [hprofile] using hh
  obtain ⟨J,hJS,hJ,hobj⟩ := weighted_rounding_finset U' r hr
    (fun i => by rw [hdim,hmap,hrU]) S c x
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ => hx i) hpack
  have hmap_sum (J' : Finset ι) : (J'.sup U').map Z.subtype = J'.sup U := by
    induction J' using Finset.induction_on with
    | empty => simp
    | insert i J' hi ih =>
      rw [Finset.sup_insert, Submodule.map_sup, hmap, ih, Finset.sup_insert]
  have hJorig : DirectRank U r J := by
    unfold DirectRank at *
    rw [← hmap_sum J, ← hdim]
    exact hJ
  have hsum : (∑ i ∈ S, c i*x i) = ∑ i, c i*x i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hzero : c i = 0 := le_antisymm
      (le_of_not_gt (fun hp => hi (by simp [S,hp]))) (hc i)
    simp [hzero]
  rw [hsum] at hobj
  exact ⟨J,hJorig,hobj⟩

/-- The unweighted direct-sum packing bound, with the selected finite
subfamily explicitly produced. -/
theorem fractional_direct_sum (U : ι → Submodule K V)
    [∀ i, FiniteDimensional K (U i)] (r : ℕ)
    (hr : 0 < r) (hrU : ∀ i, finrank K (U i) = r)
    (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ A : Submodule K V, FiniteDimensional K A →
      rowValue x (profile U A) ≤ (finrank K A : ℚ)) :
    ∃ J : Finset ι, DirectRank U r J ∧
      ∑ i, x i ≤ roundFactor r * (J.card : ℚ) := by
  obtain ⟨J,hJ,hobj⟩ := fractional_direct_sum_rounding U r hr hrU
    (fun _ => 1) x (fun _ => zero_le_one) hx hf
  exact ⟨J,hJ,by simpa using hobj⟩

end DotExplore.Packing

end
