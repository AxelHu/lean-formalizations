module
public import CommutingLifts.LieVerticesDadePoint
public import CommutingLifts.LieVerticesPermutationEnd

/-!
# Localizing the endomorphism algebra in the tensor representation itself
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

variable [DecidableEq X] {c : Box.System G K X}
    {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] {P : Subgroup G}
    (gp : IsPGroup p P)

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem Models.identify (h : a.Models c) :
    ∃ b : c.H ≃ₗ[K] a.ρ.asModule, ∀ g : G,
      FlagAction.read c.square b (cyclePerm (toPerm g) (c.hd g)) = act K G a.ρ.asModule g := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.symm.trans a.ρ.asModuleEquiv.symm,?_⟩
  intro g
  rw [read_conjugate]
  apply LinearMap.ext
  intro x
  change a.ρ.asModuleEquiv.symm (u.symm (c.rep g (u (a.ρ.asModuleEquiv x)))) =
    MonoidAlgebra.of K G g • x
  rw [hu,u.symm_apply_apply,a.ρ.asModuleEquiv_symm_map_rho,a.ρ.asModuleEquiv.symm_apply_apply]

include gp in
theorem Models.at_subgroup (h : a.Models c) (hc : ∀ V, c.At V (s V)) :
    Nonempty (Model K P a.ρ.asModule (inner gp c.hd c.square).asModule) ∧
    EndoPermutation K P a.ρ.asModule := by
  obtain ⟨b,hb⟩ := h.identify
  have he (g : G) : ∃ z : K, z ≠ 0 ∧
      FlagAction.read c.square b (cyclePerm (toPerm g) (c.hd g)) =
        z • act K G a.ρ.asModule g :=
    ⟨1,one_ne_zero,by rw [one_smul,hb]⟩
  refine ⟨?_,permuted_end gp c.hd c.square (fun g => c.hw g.val)
    c.step (fun Q _ => ⟨_,hc Q⟩) b he⟩
  apply exists_model gp c.hd c.square (inner gp c.hd c.square).asModuleEquiv.symm _
    (fun g => c.hw g.val) c.step (fun Q _ => ⟨_,hc Q⟩) b he
  intro g
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  exact rho_read (weylHom P X) (weyl_entries c.hd) (restricted_square gp c.hd c.square)
    (toWeyl P g)

end Space
end Dade

end LieVertices

end
end CommutingLifts
