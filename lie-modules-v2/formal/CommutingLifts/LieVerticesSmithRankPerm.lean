module

public import CommutingLifts.LieVerticesSmithPowers

/-!
# Factorization for the genuine p-local Lie representation

The conclusion is the finite free version of Corollary rankperm.
Only norm surjectivity on p-subgroups at the chosen prime is used.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Dynkin Norms

variable (p : ℕ) [Fact p.Prime] {G U : Type} [Group G] [AddCommGroup U] [Module (Zp p) U]

/-- A finite basis permuted by a Sylow subgroup suffices. -/
def PPermutation (σ : Representation (Zp p) G U) : Prop :=
  ∃ (T : Sylow p G) (X : Type) (_ : Fintype X) (_ : MulAction T.toSubgroup X)
    (b : Basis X (Zp p) U), ∀ (g : T.toSubgroup) (x : X), σ g.val (b x) = b (g • x)

theorem rankperm {n : ℕ} (h : NormsAt p n) (H : Subgroup (Sn n))
    (σ : Representation (Zp p) H U) (hb : PPermutation p σ) :
    Factors (sub (lieRep (Zp p) n) H) σ ∧ Factors σ (sub (lieRep (Zp p) n) H) := by
  let := zp_charZero p
  let := zp_pid p
  obtain ⟨T,X,t,a,b,hb⟩ := hb
  exact rankperm_of_basis _ σ T.toSubgroup b hb (sylow_index_unit p T)
    (covered_p_sub p _ (powers_at_sub p _ h H) _ T.isPGroup)

end
end CommutingLifts.LieVertices.Smith
