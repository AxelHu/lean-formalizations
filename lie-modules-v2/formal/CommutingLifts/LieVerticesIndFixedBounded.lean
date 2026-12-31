module

public import CommutingLifts.LieVerticesIndFixedQuotients
public import CommutingLifts.LieVerticesLocalSplitBounded

/-!
# A bounded multiplicity table for the quotient module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G T A I : Type} [Group G] [Finite G] [Group T]
    [AddCommGroup A] [Module (Smith.Zp p) A] [Fintype I]
    (ρ : Representation (Smith.Zp p) G A)
    (φ : G →* T) (hφ : Function.Surjective φ) (P : Sylow p G) (ht : IsPGroup p T)
    {V : I → Subgroup P} {M N : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (Smith.Zp p) (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module (Smith.Zp p) (N i)]
    {σ : ∀ i, Representation (Smith.Zp p) (V i) (M i)}
    {τ : ∀ i, Representation (Smith.Zp p) ((V i).map (φ.comp P.toSubgroup.subtype)) (N i)}
    {m e : I → ℕ}

include ht in
/-- The quotient admits a table with pointwise upper bound m·e. Only the
positive multiplicities need source coordinates or local endomorphism rings. -/
theorem sylow_bounded
    (D : Higher.InducedCopies (Norms.sub ρ P.toSubgroup) σ m)
    (C : ∀ i, 0 < m i → Higher.Components (down (σ i) (φ.comp P.toSubgroup.subtype))
      (fun _ : Fin (e i) => τ i))
    (h : ∀ i, 0 < m i * e i → LocalSplit.Local (act (τ i))) :
    ∃ n : I → ℕ, n ≤ (fun i => m i * e i) ∧
      Nonempty (Higher.InducedCopies (deflate ρ φ hφ) τ n) := by
  let U := sylow φ hφ P ht ρ
  let E := multiplyPositive D (φ.comp P.toSubgroup.subtype) (sylow_surjective φ hφ P ht) C
  exact LocalSplit.bounded E U.ins U.ret U.hi U.hr U.hs h

end
end CommutingLifts.LieVertices.IndFixed
