module

public import CommutingLifts.LieVerticesMapInduceBlockResidue

/-!
# The original modular coordinates on every localized vector
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

open Smith
variable {G I A Ap : Type} [Group G] [Fintype G] [Fintype I] [AddCommGroup A]
    {P : I → Subgroup G} {B Bp : I → Type} [∀ i, AddCommGroup (B i)]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Ap] [Module (ZMod p) Ap]
    [∀ i, AddCommGroup (Bp i)] [∀ i, Module (ZMod p) (Bp i)]
    {ρ : Representation ℤ G A} {σ : ∀ i, Representation ℤ (P i) (B i)}
    {ρp : Representation (ZMod p) G Ap}
    {σp : ∀ i, Representation (ZMod p) (P i) (Bp i)}
    {f : A →ₗ[ℤ] Ap} {g : ∀ i, B i →ₗ[ℤ] Bp i}
    (hf : MapLift.Change ρ ρp f) (hg : ∀ i, MapLift.Change (σ i) (σp i) (g i))
    (D : Higher.Components ρp (fun i => act (σp i)))
    (liftEach : ∀ i (u : Bp i →ₗ[ZMod p] Ap), u ∈ MapLift.hom (σp i) (Norms.sub ρp (P i)) →
      ∃ v : B i →ₗ[ℤ] A, v ∈ MapLift.hom (σ i) (Norms.sub ρ (P i)) ∧
        ∀ x, u (g i x) = f (v x))

variable [Free ℤ A] [Module.Finite ℤ A] [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {Al : Type} [AddCommGroup Al] [Module (Zp p) Al]
    {Bl : I → Type} [∀ i, AddCommGroup (Bl i)] [∀ i, Module (Zp p) (Bl i)]
    {ρl : Representation (Zp p) G Al}
    {σl : ∀ i, Representation (Zp p) (P i) (Bl i)}
    (a : A →ₗ[ℤ] Al) (b : ∀ i, B i →ₗ[ℤ] Bl i)
    [IsLocalizedModule (primeIdeal p).primeCompl a]
    [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (b i)]
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
    (hb : ∀ i t x, b i (σ i t x) = σl i t (b i x))

include hf liftEach ha in
theorem reduces :
    ∃ (w : Space σ →ₗ[ℤ] A) (U : Higher.Components ρl (fun i => act (σl i))),
      w ∈ MapLift.hom (blocks σ) ρ ∧
      (∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) ∧
      (∀ x, U.e.symm (blockMap σ σl b hb x) = a (w x)) ∧
      ∀ y, D.e (residue (p := p) a f y) = blockResidue hg b hb (U.e y) := by
  obtain ⟨w,U,hw,h,hU⟩ := simultaneous hf hg D liftEach a b ha hb
  refine ⟨w,U,hw,h,hU,?_⟩
  let := local_blocks σ σl b hb
  intro y
  have he : D.e.symm (blockResidue hg b hb (U.e y)) =
      residue (p := p) a f (U.e.symm (U.e y)) :=
    residue_square (p := p) a (blockMap σ σl b hb) f
      (blockMap σ σp g (fun i => (hg i).move)) w
      (U.e.symm.toLinearMap.restrictScalars ℤ)
      (D.e.symm.toLinearMap.restrictScalars ℤ) hU h (U.e y)
  rw [U.e.symm_apply_apply] at he
  exact (congrArg D.e he.symm).trans (D.e.apply_symm_apply _)

include hf hg liftEach ha hb in
/-- The prescribed modular coordinates are recovered for all local vectors, not
just on the image of an integral map. -/
theorem components_residue :
    ∃ U : Higher.Components ρl (fun i => act (σl i)),
      ∀ y i t, (D.e (residue (p := p) a f y) i).val t =
        residue (p := p) (b i) (g i) ((U.e y i).val t) := by
  obtain ⟨_,U,_,_,_,h⟩ := reduces hf hg D liftEach a b ha hb
  refine ⟨U,fun y i t => ?_⟩
  rw [h y,blockResidue_apply]

end
end CommutingLifts.LieVertices.MapInduce
