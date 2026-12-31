module

public import CommutingLifts.LieVerticesIndFixedSylow
public import CommutingLifts.LieVerticesIndFixedMultiply
public import CommutingLifts.LieVerticesIndFixedSelection

/-!
# Quotient decompositions via a Sylow subgroup of a covering group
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
    {e : I → ℕ}
    (C : ∀ i, Higher.Components (down (σ i) (φ.comp P.toSubgroup.subtype))
      (fun _ : Fin (e i) => τ i))
    (h : ∀ i, LocalSplit.Local (act (τ i)))

include hφ ht C h in
/-- The quotient module consists of selected induced terms. The original
decomposition is only needed on a Sylow subgroup of the covering group. -/
theorem sylow_select
    (D : Higher.Components (Norms.sub ρ P.toSubgroup) (fun i => act (σ i))) :
    ∃ J : Finset ((i : I) × Fin (e i)),
      Nonempty (Higher.Components (deflate ρ φ hφ) (fun j : J => act (τ j.val.1))) :=
  (sylow φ hφ P ht ρ).select
    (copies D (φ.comp P.toSubgroup.subtype) (sylow_surjective φ hφ P ht) C) h

include hφ ht C h in
/-- A multiplicity-sensitive form for a restriction table on the Sylow subgroup. -/
theorem sylow_multiply {m : I → ℕ}
    (D : Higher.InducedCopies (Norms.sub ρ P.toSubgroup) σ m) :
    ∃ J : Finset ((i : I) × Fin (m i * e i)),
      Nonempty (Higher.Components (deflate ρ φ hφ) (fun j : J => act (τ j.val.1))) :=
  (sylow φ hφ P ht ρ).select
    (multiply D (φ.comp P.toSubgroup.subtype) (sylow_surjective φ hφ P ht) C) h

end
end CommutingLifts.LieVertices.IndFixed
