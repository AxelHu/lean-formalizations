module

public import CommutingLifts.LieVerticesMapInduceSquare

/-!
# Reducing a localized block is pointwise reduction of its coefficient functions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

section
variable {R G I : Type} [CommRing R] [Group G]
    {P : I → Subgroup G} {B : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    (σ : ∀ i, Representation R (P i) (B i))

def value (i : I) (t : G) : Space σ →ₗ[ℤ] B i :=
  ((LinearMap.proj t).comp ((induced (σ i)).subtype.comp
    (LinearMap.proj i))).restrictScalars ℤ

end

open Smith

variable {G I : Type} [Group G] [Fintype G] [Fintype I]
    {P : I → Subgroup G} {B Bp Bl : I → Type} [∀ i, AddCommGroup (B i)]
    [∀ i, Free ℤ (B i)] [∀ i, Module.Finite ℤ (B i)]
    {p : ℕ} [Fact p.Prime] [∀ i, AddCommGroup (Bp i)] [∀ i, Module (ZMod p) (Bp i)]
    [∀ i, AddCommGroup (Bl i)] [∀ i, Module (Zp p) (Bl i)]
    {σ : ∀ i, Representation ℤ (P i) (B i)}
    {σp : ∀ i, Representation (ZMod p) (P i) (Bp i)}
    {σl : ∀ i, Representation (Zp p) (P i) (Bl i)}
    {g : ∀ i, B i →ₗ[ℤ] Bp i}
    (hg : ∀ i, MapLift.Change (σ i) (σp i) (g i))
    (b : ∀ i, B i →ₗ[ℤ] Bl i) [∀ i, IsLocalizedModule (primeIdeal p).primeCompl (b i)]
    (hb : ∀ i t x, b i (σ i t x) = σl i t (b i x))

def blockResidue : Space σl →ₗ[ℤ] Space σp := by
  let := local_blocks σ σl b hb
  exact residue (p := p) (blockMap σ σl b hb) (blockMap σ σp g (fun i => (hg i).move))

theorem blockResidue_apply (y : Space σl) (i : I) (t : G) :
    (blockResidue hg b hb y i).val t = residue (p := p) (b i) (g i) ((y i).val t) := by
  let := local_blocks σ σl b hb
  exact residue_square (p := p) (b i) (blockMap σ σl b hb) (g i)
    (blockMap σ σp g (fun i => (hg i).move))
    (value σ i t) (value σl i t) (value σp i t) (fun _ => rfl) (fun _ => rfl) y

theorem blockResidue_eq :
    blockResidue hg b hb = blockMap σl σp (fun i => residue (p := p) (b i) (g i))
      (fun i => residue_move (b i) (g i) (hg i).move (hb i)) := by
  apply LinearMap.ext
  intro y
  funext i
  apply Subtype.ext
  exact funext (blockResidue_apply hg b hb y i)

end
end CommutingLifts.LieVertices.MapInduce
