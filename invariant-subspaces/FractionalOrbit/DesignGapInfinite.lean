module
public import FractionalOrbit.DesignGap

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The finite family needs finite-rank members, not a finite-dimensional ambient space. -/
theorem fractional_no_design_infinite (U : ι → Submodule K V)
    [∀ i, FiniteDimensional K (U i)] (r t v : ℕ)
    (ht : 0 < t) (htr : t < r) (hv : 1<v)
    (hvα : (v:ℚ)=(r:ℚ)*(((r:ℚ)-1)/(t:ℚ)+1/(r:ℚ)))
    (hno : ¬ HasIncidenceDesign r t)
    (hrU : ∀ i, finrank K (U i) = r)
    (hinter : ∀ i j, t ≤ finrank K (U i ⊓ U j : Submodule K V))
    (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ A : Submodule K V, FiniteDimensional K A →
      rowValue x (profile U A) ≤ (finrank K A : ℚ)) :
    ∑ i, x i ≤ (r:ℚ)*(v-1:ℕ)/((t:ℚ)*(v-1:ℕ)+((r:ℚ)-t)) := by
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
  apply fractional_no_design U' r t v ht htr hv hvα hno
    (fun i => by rw [hdim, hmap, hrU])
    (fun i j => by rw [hdim, hmapinf, hmap, hmap]; exact hinter i j)
    x hx
  intro A
  have hfin : FiniteDimensional K (A.map Z.subtype) := inferInstance
  have hh := hf (A.map Z.subtype) hfin
  rw [← hdim A] at hh
  unfold rowValue at *
  simpa only [hprofile] using hh

end DotExplore.Packing

end
