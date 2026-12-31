module

public import CommutingLifts.LieVerticesPolytabloidCollision
public import Mathlib.RepresentationTheory.Basic

/-!
# The row tabloid representation and its invariant pairing
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

/-- Relabelling acts by inverse substitution on row tabloid coordinates. -/
def tabRep : Representation K (Sn n) (t.Tabloid → K) where
  toFun g := {
    toFun := fun u a => u (g⁻¹ • a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro u
    funext a
    change u ((1 : Sn n)⁻¹ • a) = u a
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    funext a
    change u ((g * h)⁻¹ • a) = u (h⁻¹ • g⁻¹ • a)
    rw [mul_inv_rev, mul_smul]

abbrev Space := (t.tabRep K).asModule

def coords : t.Space K ≃ₗ[K] (t.Tabloid → K) := (t.tabRep K).asModuleEquiv

def delta (a : t.Tabloid) : t.Space K := (t.coords K).symm (Pi.single a 1)

theorem coords_delta (a : t.Tabloid) :
    t.coords K (t.delta K a) = Pi.single a 1 := (t.coords K).apply_symm_apply _

variable {K}

theorem coords_smul (g : Sn n) (u : t.Space K) (a : t.Tabloid) :
    t.coords K (monomial K g • u) a = t.coords K u (g⁻¹ • a) := by
  obtain ⟨v, rfl⟩ := (t.tabRep K).asModuleEquiv.symm.surjective u
  unfold coords monomial
  rw [← Representation.asModuleEquiv_symm_map_rho, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem smul_delta (K : Type) [Field K] (g : Sn n) (a : t.Tabloid) :
    monomial K g • t.delta K a = t.delta K (g • a) := by
  apply (t.coords K).injective
  funext x
  simp only [t.coords_smul, t.coords_delta, Pi.single_apply, inv_smul_eq_iff]

theorem expansion (u : t.Space K) :
    ∑ a, t.coords K u a • t.delta K a = u := by
  apply (t.coords K).injective
  simp only [map_sum, map_smul, t.coords_delta, ← Pi.single_smul, smul_eq_mul,
    mul_one, Finset.univ_sum_single]

def pair (u v : t.Space K) : K := t.coords K u ⬝ᵥ t.coords K v

theorem pair_delta (a : t.Tabloid) (u : t.Space K) :
    t.pair (t.delta K a) u = t.coords K u a := by
  simp [pair, coords_delta]

theorem pair_smul (g : Sn n) (u v : t.Space K) :
    t.pair (monomial K g • u) v = t.pair u (monomial K g⁻¹ • v) := by
  unfold pair dotProduct
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  simp only [t.coords_smul, MulAction.toPerm_apply, inv_smul_smul, inv_inv]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
