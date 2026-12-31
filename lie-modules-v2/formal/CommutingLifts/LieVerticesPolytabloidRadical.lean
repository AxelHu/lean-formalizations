module

public import CommutingLifts.LieVerticesPolytabloidSpecht

/-!
# The submodule theorem and simplicity of the nonzero pairing quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

/-- The radical of the restricted row tabloid pairing. -/
def radical : Submodule (GroupRing K n) (t.specht K) where
  carrier := {u | ∀ y : t.specht K, t.pair y.val u.val = 0}
  zero_mem' := by
    intro y
    simp [pair]
  add_mem' := by
    intro u v hu hv y
    change t.pair y.val (u.val + v.val) = 0
    rw [pair, map_add, dotProduct_add, ← pair, ← pair, hu y, hv y, add_zero]
  smul_mem' := by
    intro a u hu y
    change t.pair y.val (a • u.val) = 0
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [← inv_inv g, ← t.pair_smul]
      exact hu (monomial K g⁻¹ • y)
    | add a b ha hb =>
      rw [add_smul, pair, map_add, dotProduct_add, ← pair, ← pair, ha, hb, add_zero]
    | smul r a ha =>
      rw [smul_assoc, pair, map_smul, dotProduct_smul, ← pair, ha, smul_zero]

abbrev subquotient {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (L : Submodule R S) := S ⧸ L

/-- The pairing quotient. It may be zero for a singular shape. -/
abbrev SimpleQuot := subquotient (t.specht K) (t.radical K)

variable {K}

theorem mem_radical (u : t.specht K) :
    u ∈ t.radical K ↔ ∀ y : t.specht K, t.pair y.val u.val = 0 := Iff.rfl

/-- A submodule either contains the Specht module or is orthogonal to it. -/
theorem submodule_theorem (U : Submodule (GroupRing K n) (t.Space K)) :
    t.specht K ≤ U ∨ ∀ u ∈ U, ∀ y : t.specht K, t.pair y.val u = 0 := by
  by_cases hp : t.poly K ∈ U
  · left
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = t.poly K)
    exact hp
  right
  have ho : ∀ u ∈ U, t.pair (t.poly K) u = 0 := by
    intro u hu
    by_contra he
    apply hp
    apply (U.smul_mem_iff he).mp
    rw [← t.alt_smul]
    exact U.smul_mem _ hu
  intro u hu y
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.property
  rw [← ha]
  clear ha
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [t.pair_smul]
    exact ho _ (U.smul_mem _ hu)
  | add a b ha hb =>
    rw [add_smul, pair, map_add, add_dotProduct, ← pair, ← pair, ha, hb, add_zero]
  | smul r a ha =>
    rw [smul_assoc, pair, map_smul, smul_dotProduct, ← pair, ha, smul_zero]

theorem specht_submodule (U : Submodule (GroupRing K n) (t.specht K)) :
    U = ⊤ ∨ U ≤ t.radical K := by
  rcases t.submodule_theorem (U.map (t.specht K).subtype) with h | h
  · left
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (h x.property)
    exact (show y = x from Subtype.ext he) ▸ hy
  · exact Or.inr fun _ hu => h _ (Submodule.mem_map_of_mem hu)

/-- Simplicity follows directly whenever the quotient is nonzero. -/
theorem simple_quotient (h : Nontrivial (t.SimpleQuot K)) :
    IsSimpleModule (GroupRing K n) (t.SimpleQuot K) := by
  refine isSimpleModule_iff_isCoatom.mpr ⟨Submodule.Quotient.nontrivial_iff.mp h, ?_⟩
  intro U hU
  exact (t.specht_submodule U).resolve_right hU.not_ge

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
