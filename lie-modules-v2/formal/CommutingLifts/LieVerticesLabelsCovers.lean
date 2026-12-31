module
public import CommutingLifts.LieVerticesLabelsClassification

/-!
# Every finite indecomposable projective covers exactly one regular shape.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Labels

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime] [CharP K p]
local notation "R" => GroupRing K n

variable {U V : Type} [AddCommGroup U] [Module K U] [Module (GroupRing K n) U]
    [IsScalarTower K (GroupRing K n) U] [AddCommGroup V] [Module (GroupRing K n) V]

def Covers (K : Type) [Field K] (u : Shapes n p)
    (U : Type) [AddCommGroup U] [Module (GroupRing K n) U] : Prop :=
  ∃ f : U →ₗ[GroupRing K n] irreducible K u, Head.Cover f

variable {u v : Shapes n p}

omit [Module K U] [IsScalarTower K (GroupRing K n) U] in
theorem covers_eq (a : Covers K u U) (b : Covers K v U) : u = v := by
  let := simple K u
  let := simple K v
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  apply distinguish K
  by_contra hn
  exact Head.nonzero hg (off_head hf g hn)

omit [Module K U] [IsScalarTower K (GroupRing K n) U] in
theorem covers_iso (hi : Indecomposable R U) (a : Covers K u U) (b : Covers K u V) :
    Nonempty (U ≃ₗ[R] V) := by
  let := simple K u
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  let := hf.projective
  obtain ⟨l,hl⟩ := projective_lifting_property g f hg.onto
  exact ⟨LinearEquiv.ofBijective l (Head.detects hg hi l (hl.symm ▸ Head.nonzero hf))⟩

omit [Module K U] [IsScalarTower K (GroupRing K n) U] in
theorem iso_covers (a : Covers K u U) (b : Covers K v V)
    (e : U ≃ₗ[R] V) : u = v := by
  let := simple K u
  let := simple K v
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  apply distinguish K
  by_contra hn
  have hz := off_head hf (g.comp e.toLinearMap) hn
  apply Head.nonzero hg
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact LinearMap.congr_fun hz y

variable [FiniteDimensional K U]

theorem projective_shape (hi : Indecomposable R U) (hp : Projective R U) :
    ∃! u : Shapes n p, Covers K u U := by
  let := hi.1
  let : IsNoetherian R U := isNoetherian_of_tower K (inferInstance : IsNoetherian K U)
  obtain ⟨m,hm⟩ := IsCoatomic.exists_coatom (Submodule R U)
  let : IsSimpleModule R (U ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm
  obtain ⟨u,⟨e⟩,_⟩ := classification K p n (U ⧸ m)
  let := simple K u
  let : StablePowers (End R U) := group_stable (K := K)
  let f := e.toLinearMap.comp m.mkQ
  have hs : Function.Surjective f := e.surjective.comp m.mkQ_surjective
  have hn : f ≠ 0 := by
    obtain ⟨z,hz⟩ := @exists_ne _ (IsSimpleModule.nontrivial R (irreducible K u)) 0
    obtain ⟨x,rfl⟩ := hs z
    exact fun he => hz (LinearMap.congr_fun he x)
  have h : Covers K u U := ⟨f,Head.of_projective hi hp hn⟩
  exact ⟨u,h,fun v hv => covers_eq hv h⟩

end Labels

end LieVertices

end
end CommutingLifts
