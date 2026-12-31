module
public import CommutingLifts.LieVerticesRelativeRealization

/-!
# The inverse affine chart is the actual homogeneous linear span
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {D : AffineSubspace K V} {X : Space K (K × V)}


def homogeneous (D : AffineSubspace K V) : Space K (K × V) :=
  toDual (Submodule.span K ((fun v => ((1 : K),v)) '' (D : Set V)))

theorem homogeneous_mem {v : V} (hv : v ∈ D) : ((1 : K),v) ∈ ofDual (homogeneous D) :=
  Submodule.subset_span ⟨v,hv,rfl⟩

theorem flat_homogeneous (hd : D ≠ ⊥) : flat (homogeneous D) = D := by
  obtain ⟨p,hp⟩ := D.nonempty_iff_ne_bot.mpr hd
  let l := LinearMap.snd K K V - (LinearMap.fst K K V).smulRight p
  have hl (v : V) : l (1,v) ∈ D.direction ↔ v ∈ D := by
    change v - (1 : K) • p ∈ D.direction ↔ _
    rw [one_smul]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem hp _
  have he : ofDual (homogeneous D) ≤ D.direction.comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact (hl v).mpr hv
  exact le_antisymm (fun v hv => (hl v).mp (he (mem_flat.mp hv)))
    (fun _ hv => mem_flat.mpr (homogeneous_mem hv))

theorem transverse (hd : D ≠ ⊥) :
    homogeneous D ⊓ toDual (standard K V).plane = ⊥ := by
  obtain ⟨p,hp⟩ := D.nonempty_iff_ne_bot.mpr hd
  change ofDual (homogeneous D) ⊔ (standard K V).plane = ⊤
  rw [eq_top_iff]
  rintro ⟨t,v⟩ _
  have he := (ofDual (homogeneous D)).smul_mem t (homogeneous_mem hp)
  exact Submodule.mem_sup.mpr ⟨_,he,(0,v-t • p),rfl,
    Prod.ext (show t * 1 + 0 = t by simp) (show t • p + (v - t • p) = v by abel)⟩

theorem homogeneous_flat (hx : X ⊓ toDual (standard K V).plane = ⊥) :
    homogeneous (flat X) = X := by
  have h := (flat X).nonempty_iff_ne_bot.mp (point X hx)
  exact le_antisymm ((detect hx).mp (flat_homogeneous h).ge)
    ((detect (transverse h)).mp (flat_homogeneous h).le)

theorem homogeneous_vertex (h₀ : ⊥ < D) (h₁ : D < ⊤) :
    Vertex ⊤ (toDual (standard K V).plane) (homogeneous D) := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_,le_top,transverse h₀.ne'⟩
  intro he
  have hp := flat_homogeneous h₀.ne'
  rw [he,flat_bot] at hp
  exact h₁.ne hp.symm

variable [FiniteDimensional K V]

def properFlats (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    {x : Space K (K × V) // Vertex ⊤ (toDual (standard K V).plane) x} ≃
      {D : AffineSubspace K V // ⊥ < D ∧ D < ⊤} where
  toFun x := ⟨flat x.val,(view K V).proper x.property⟩
  invFun D := ⟨homogeneous D.val,homogeneous_vertex D.property.1 D.property.2⟩
  left_inv x := Subtype.ext (homogeneous_flat x.property.2.2)
  right_inv D := Subtype.ext (flat_homogeneous D.property.1.ne')

end Affine

end
end CommutingLifts.LieVertices.Relative
