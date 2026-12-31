module

public import CommutingLifts.LieVerticesInducedCornerEmbed

/-!
# A projection given by an explicit sum of right translations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)

variable [Fintype D] [DecidableEq D]

/-- Projection onto the embedded copy of the module induced from the tensor product at H. -/
def proj : Module.End K (indSpace K P S) := A.embed.comp A.descend

omit [Fintype D] in
theorem coeff_eq (d : D) : A.coeff d = A.i (A.j (Pi.single d 1)) 1 := rfl

theorem proj_apply (f : indSpace K P S) (g : G) :
    (A.proj f).val g = ∑ d, A.coeff d • A.σ (A.l d) (f.val (g * (A.l d).val)) := by
  rw [proj, LinearMap.comp_apply, A.embed_apply, A.value_descend, assemble, map_sum]
  simp only [A.contract_pure, coeff, transport]

/-- Any other section gives exactly the same operator, term by term. -/
theorem proj_apply_section (r : D → H) (hr : ∀ d, A.π (r d) = d)
    (f : indSpace K P S) (g : G) :
    (A.proj f).val g = ∑ d, A.coeff d • A.σ (r d) (f.val (g * (r d).val)) := by
  rw [A.proj_apply]
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (A.coeff d • ·) (A.transport_lift f g d (r d) (hr d))

theorem proj_shift (z : G) (f : indSpace K P S) :
    A.proj (shift z f) = shift z (A.proj f) := by
  rw [proj, LinearMap.comp_apply, A.descend_shift, A.embed_shift, LinearMap.comp_apply]

theorem proj_embed (F : indSpace K H A.tensorRep.asModule) :
    A.proj (A.embed F) = A.embed F := by
  rw [proj, LinearMap.comp_apply, A.descend_embed]

theorem proj_proj (f : indSpace K P S) : A.proj (A.proj f) = A.proj f :=
  A.proj_embed (A.descend f)

theorem proj_idempotent : IsIdempotentElem A.proj :=
  LinearMap.ext (fun f => A.proj_proj f)

theorem range_eq : A.proj.range = A.embed.range := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact ⟨A.descend f, rfl⟩
  · rintro _ ⟨F, rfl⟩
    exact ⟨A.embed F, A.proj_embed F⟩

theorem mem_range_iff {f : indSpace K P S} : f ∈ A.proj.range ↔ A.proj f = f := by
  constructor
  · rintro ⟨u, rfl⟩
    exact A.proj_proj u
  exact fun h => ⟨f, h⟩

end Data

end
end CommutingLifts.LieVertices.InducedCorner
