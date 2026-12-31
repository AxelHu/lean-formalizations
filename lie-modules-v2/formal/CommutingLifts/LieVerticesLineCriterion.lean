module
public import CommutingLifts.LieVerticesTracedZero
public import CommutingLifts.LieVerticesSmallVertexOrder
public import CommutingLifts.LieVerticesSmallOccurrences

/-!
# A line at the full group and no other vertices force a single cap
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Cap
variable {G K M Y : Type} [Group G] [Fintype G] [Field K]
  [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
  [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]

theorem line (h : finrank K Y = 1) : Primitive (1 : End K Y) := by
  let : Nontrivial Y := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  refine ⟨one_ne_zero,one_mul _,?_⟩
  intro e _ he hn
  obtain ⟨x,hx⟩ : ∃ x, e x ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  apply LinearMap.ext
  intro y
  have hy : y ∈ Submodule.span K {e x} := by
    rw [(finrank_eq_one_iff_of_ne_zero _ hx).mp h]
    exact Submodule.mem_top
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul,one_apply_eq_self]
  exact congrArg (c • ·) (LinearMap.congr_fun he.eq x)

local notation "S" => invariantRing G (End K M)
local notation "T" => (⊤ : Subgroup G)
local notation "W" => Weyl (⊤ : Subgroup G)

variable [Module (MonoidAlgebra K (Weyl (⊤ : Subgroup G))) Y]
  [IsScalarTower K (MonoidAlgebra K (Weyl (⊤ : Subgroup G))) Y]
  (c : Model K (⊤ : Subgroup G) M Y) (h : finrank K Y = 1)

def topRead (c : Model K (⊤ : Subgroup G) M Y) : S →+* End K Y :=
  c.iso.toRingHom.comp ((br T).comp (restrict T))

include h in
theorem seen (e : S) (he : Primitive e) (he' : AtVertex T e) :
    topRead c e = 1 := by
  apply (line h).minimal _ ⟨one_mul _,mul_one _⟩ (he.idem.map _)
  intro hz
  refine he'.nonzero he.idem (Subtype.ext (c.iso.injective ?_))
  exact hz.trans (map_zero c.iso).symm

include c h in
theorem single [FiniteDimensional K M] (only : ∀ e : S, Primitive e → AtVertex T e) :
    Indecomposable (MonoidAlgebra K G) M ∧ Vertex K T M := by
  obtain ⟨ι,fi,⟨d⟩⟩ := exists_parts (K := K) (G := G) (M := M)
  have seen' (i : ι) := seen c h (d.p i) (d.prim i) (only _ (d.prim i))
  have nz : (1 : End K Y) ≠ 0 := (line h).nonzero
  have hi : ∃ i, (d.p i) ≠ 0 := by
    by_contra! he
    have eq := d.total
    simp only [he,sum_const_zero] at eq
    exact nz (by simpa using congrArg (topRead c) eq.symm)
  obtain ⟨i,-⟩ := hi
  have card : Fintype.card ι = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨i,?_⟩
    intro j
    by_contra ne
    have eq := congrArg (topRead c) (d.orthogonal j i ne)
    rw [map_mul,seen',seen',one_mul,map_zero] at eq
    exact nz eq
  have ind := (Small.parts_one d).mp card
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let id : Retract (MonoidAlgebra K G) M M := ⟨1,1,fun _ => rfl⟩
  exact ⟨ind,(id.vertex ind T).mpr (only _ (id.projector_primitive.mpr ind))⟩

end Cap

end LieVertices

end
end CommutingLifts
