module
public import CommutingLifts.LieVerticesHomologyNaturality

/-!
# Equivariant relabelling identifies actual group-algebra modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction Matrix MulAction
namespace Move
variable {X Y K G : Type} [Field K] [Group G] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : Matrix X X K} {b : Matrix Y Y K}
    (π : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (hd : ∀ g i j, d (π g i) (π g j) = d i j)
    (hb : ∀ g i j, b (τ g i) (τ g j) = b i j)
    (sd : d*d = 0) (sb : b*b = 0)
    (f : X ≃ Y) (hf : ∀ i j, b (f i) (f j) = d i j)
    (comm : ∀ g i, τ g (f i) = f (π g i))

include comm in
theorem on_rep (g : G) (v : Homology (lin d)) :
    rho τ hb sb g (hom f hf v) = hom f hf (rho π hd sd g v) := by
  refine (rho_eq τ hb sb g _).trans ?_
  refine Eq.trans ?_ (congrArg (hom f hf) (rho_eq π hd sd g v).symm)
  exact square (d := d) (e := b) f hf (π g) (τ g) f (a := d) (b := b)
    (hd g) (hb g) hf (comm g) v

theorem equivModule {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (a : Representation K G A) (c : Representation K G B) (t : A ≃ₗ[K] B)
    (ht : ∀ g v, c g (t v) = t (a g v)) :
    Nonempty (a.asModule ≃ₗ[MonoidAlgebra K G] c.asModule) := by
  let e := (a.asModuleEquiv.trans t).trans c.asModuleEquiv.symm
  refine ⟨{ e.toAddEquiv with map_smul' := linear_of_generators e.toLinearMap ?_ }⟩
  intro g v
  have hg := a.asModuleEquiv_symm_map_rho g (a.asModuleEquiv v)
  rw [LinearEquiv.symm_apply_apply] at hg
  change c.asModuleEquiv.symm (t (a.asModuleEquiv (MonoidAlgebra.of K G g • v))) =
    MonoidAlgebra.of K G g • c.asModuleEquiv.symm (t (a.asModuleEquiv v))
  rw [← hg,LinearEquiv.apply_symm_apply,← ht]
  exact c.asModuleEquiv_symm_map_rho _ _

include comm hf in
theorem equivalent :
    Nonempty ((rho π hd sd).asModule ≃ₗ[MonoidAlgebra K G] (rho τ hb sb).asModule) :=
  equivModule (rho π hd sd) (rho τ hb sb) (hom f hf) (on_rep π τ hd hb sd sb f hf comm)

end Move

end LieVertices

end
end CommutingLifts
