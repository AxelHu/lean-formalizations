module

public import CommutingLifts.LieVerticesMapInduceLocalInverse

/-!
# A prescribed modular decomposition lifts to the local lattices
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
theorem simultaneous :
    ∃ (w : Space σ →ₗ[ℤ] A) (U : Higher.Components ρl (fun i => act (σl i))),
      w ∈ MapLift.hom (blocks σ) ρ ∧
      (∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) ∧
      ∀ x, U.e.symm (blockMap σ σl b hb x) = a (w x) := by
  obtain ⟨w,hw,h⟩ := lift_inverse hf hg D liftEach
  obtain ⟨U,hU⟩ := localize_inverse hf hg D a b ha hb w hw h
  exact ⟨w,U,hw,h,hU⟩

include hf hg D liftEach a b ha hb in
theorem components :
    Nonempty (Higher.Components ρl (fun i => act (σl i))) := by
  obtain ⟨_,U,_⟩ := simultaneous hf hg D liftEach a b ha hb
  exact ⟨U⟩

include hf hg D liftEach ha hb in
theorem matching :
    ∃ (w : Space σ →ₗ[ℤ] A) (U : Higher.Components ρl (fun i => act (σl i))),
      w ∈ MapLift.hom (blocks σ) ρ ∧
      (∀ x i t, (D.e (f (w x)) i).val t = g i ((x i).val t)) ∧
      ∀ x i t, (U.e (a (w x)) i).val t = b i ((x i).val t) := by
  obtain ⟨w,U,hw,h,hU⟩ := simultaneous hf hg D liftEach a b ha hb
  refine ⟨w,U,hw,fun x i t => ?_,fun x i t => ?_⟩
  · rw [← h x,D.e.apply_symm_apply]
    rfl
  · rw [← hU x,U.e.apply_symm_apply]
    rfl

end
end CommutingLifts.LieVertices.MapInduce
