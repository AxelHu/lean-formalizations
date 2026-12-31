module

public import CommutingLifts.LieVerticesLocalSplitInduced

/-!
# Application to direct summands of a family of induced lattices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Smith

variable {G I A T : Type} [Group G] [Fintype G] [Fintype I]
    {p : ℕ} [Fact p.Prime] [AddCommGroup A] [Module (Zp p) A]
    [AddCommGroup T] [Module (Zp p) T] {ρ : Representation (Zp p) G A}
    {τ : Representation (Zp p) G T} {P : I → Subgroup G}
    {M L V : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Free ℤ (M i)]
    [∀ i, Module.Finite ℤ (M i)] [∀ i, AddCommGroup (L i)] [∀ i, Module (Zp p) (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod p) (V i)]
    {σ : ∀ i, Representation ℤ (P i) (M i)}
    {σp : ∀ i, Representation (ZMod p) (P i) (V i)}
    {σl : ∀ i, Representation (Zp p) (P i) (L i)}
    {f : ∀ i, M i →ₗ[ℤ] V i}
    (hf : ∀ i, MapLift.Change (σ i) (σp i) (f i))
    (a : ∀ i, M i →ₗ[ℤ] L i) [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (a i)]
    (ha : ∀ i t x, a i (σ i t x) = σl i t (a i x))
    (h : ∀ i, Actual.Indecomposable (MonoidAlgebra (ZMod p) G) (Norms.act (σp i)).asModule)
    (ins : T →ₗ[Zp p] A) (ret : A →ₗ[Zp p] T)
    (hi : ins ∈ MapLift.hom τ ρ) (hr : ret ∈ MapLift.hom ρ τ)
    (hs : ∀ x, ret (ins x) = x)

include hf a ha h hi hr hs in
theorem summand_induced (D : Higher.Components ρ (fun i => Norms.act (σl i))) :
    ∃ J : Finset I, Nonempty (Higher.Components τ (fun j : J => Norms.act (σl j.val))) :=
  summand D ins ret hi hr hs (fun i => induced_local (hf i) (a i) (ha i) (h i))

include hf a ha h hi hr hs in
theorem summand_copies {m : I → ℕ} (D : Higher.InducedCopies ρ σl m) :
    ∃ J : Finset ((i : I) × Fin (m i)),
      Nonempty (Higher.Components τ (fun j : J => Norms.act (σl j.val.1))) :=
  summand D ins ret hi hr hs (fun j => induced_local (hf j.1) (a j.1) (ha j.1) (h j.1))

end
end CommutingLifts.LieVertices.LocalSplit
