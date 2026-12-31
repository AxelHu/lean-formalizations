module

public import CommutingLifts.LieVerticesMapInduceBaseBasis

/-!
# One integral inverse lift works over every coefficient ring away from its denominator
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

variable [Free ℤ A] [Module.Finite ℤ A] [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {S : Type} [CommRing S]
    {Al : Type} [AddCommGroup Al] [Module S Al]
    {Bl : I → Type} [∀ i, AddCommGroup (Bl i)] [∀ i, Module S (Bl i)]
    {ρl : Representation S G Al}
    {σl : ∀ i, Representation S (P i) (Bl i)}
    {a : A →ₗ[ℤ] Al} {b : ∀ i, B i →ₗ[ℤ] Bl i}
    (fa : IsBaseChange S a) (fb : ∀ i, IsBaseChange S (b i))
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
    (hb : ∀ i t x, b i (σ i t x) = σl i t (b i x))

include hf fa fb ha in
/-- The same integral map works simultaneously for all such `S`. No arithmetic
property of `S` is used except invertibility of the indicated scalars. -/
theorem invert_over (hu : ∀ k : ℤ, ¬(p : ℤ) ∣ k → IsUnit (algebraMap ℤ S k))
    (w : Space σ →ₗ[ℤ] A) (hw : w ∈ MapLift.hom (blocks σ) ρ)
    (h : ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) :
    ∃ U : Higher.Components ρl (fun i => act (σl i)), ∀ x, U.e.symm (changeBlocks σ σl b hb x) = a (w x) := by
  obtain ⟨hi,k,hk,hk'⟩ := inverse_regular hf hg D w h
  have hc := base_blocks σ σl b hb fb
  let e := LinearEquiv.ofBijective (hc.lift (a.comp w)) (base_invert hc fa w hi k hk' (hu k hk))
  have he : e.toLinearMap ∈ MapLift.hom (blocks σl) ρl :=
    base_move hc w hw (changeBlocks_move σ σl b hb) ha
  exact ⟨from_inverse _ _ e he,fun x => hc.lift_eq (a.comp w) x⟩

include hf fa fb ha in
theorem invert_local [IsLocalRing S] (hp : ¬ IsUnit (p : S))
    (w : Space σ →ₗ[ℤ] A) (hw : w ∈ MapLift.hom (blocks σ) ρ)
    (h : ∀ x, D.e.symm (blockMap σ σp g (fun i => (hg i).move) x) = f (w x)) :
    ∃ U : Higher.Components ρl (fun i => act (σl i)), ∀ x, U.e.symm (changeBlocks σ σl b hb x) = a (w x) :=
  invert_over hf hg D fa fb ha hb (unit_away hp) w hw h

end
end CommutingLifts.LieVertices.MapInduce
