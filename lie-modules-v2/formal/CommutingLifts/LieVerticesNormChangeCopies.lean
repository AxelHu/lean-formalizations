module

public import CommutingLifts.LieVerticesNormChangeToNorm

/-!
# Scalar transport of an induced decomposition of quotient invariants
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable (p : ℕ) [Fact p.Prime] {G T A L B S : Type} [Group G] [Group T]
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L] [AddCommGroup B]
    [CommRing S] [Algebra (Zp p) S] [Module (Zp p) B] [Module S B] [IsScalarTower (Zp p) S B]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L} {ρS : Representation S G B}
    (φ : G →* T) (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (c : A →ₗ[ℤ] B) (ha : ∀ g x, a (ρ g x) = ρl g (a x))
    (hm : ∀ g x, c (ρ g x) = ρS g (c x))
variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)
variable [Fintype T] {I : Type} [Fintype I] {P : I → Subgroup T}
    {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (Zp p) (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module (Zp p) (N i)]
    [∀ i, Module S (N i)] [∀ i, IsScalarTower (Zp p) S (N i)]
    {σ : ∀ i, Representation (Zp p) (P i) (M i)}
    {τ : ∀ i, Representation S (P i) (N i)} {m : I → ℕ}
    (hc : IsBaseChange S c) (hφ : Function.Surjective φ)
    (D : Higher.InducedCopies (deflate ρl φ hφ) σ m)
    {b : ∀ i, M i →ₗ[Zp p] N i}
    (fb : ∀ i, IsBaseChange S (b i))
    (hb : ∀ i t x, b i (σ i t x) = τ i t (b i x))

/-- Transport a quotient decomposition to the norm image with precisely
the original labels and multiplicities, also in residual characteristic. -/
def normCopies : Higher.InducedCopies (normDeflate ρS φ hφ) τ m :=
  MapInduce.baseCopies D (toNorm_base p φ a c ha hm h hc) fb
    (toNorm_move p φ a c ha hm h hφ) hb

theorem normCopies_value (x : invariants ρl φ) (j : (i : I) × Fin (m i)) (t : T) :
    ((normCopies p φ a c ha hm h hc hφ D fb hb).e (toNorm p φ a c ha hm h x) j).val t =
      b j.1 ((D.e x j).val t) :=
  MapInduce.baseCopies_value D (toNorm_base p φ a c ha hm h hc) fb
    (toNorm_move p φ a c ha hm h hφ) hb x j t

variable (hr : IsRegular (Fintype.card φ.ker : S))

/-- For regular kernel order the same transport works for the full
quotient module of invariants. -/
def fixedCopies : Higher.InducedCopies (deflate ρS φ hφ) τ m :=
  MapInduce.baseCopies D (toFixed_base p φ a c ha hm h hc hr) fb
    (toFixed_move p φ a c ha hm hφ) hb

theorem fixedCopies_value (x : invariants ρl φ) (j : (i : I) × Fin (m i)) (t : T) :
    ((fixedCopies p φ a c ha hm h hc hφ D fb hb hr).e (toFixed p φ a c ha hm x) j).val t =
      b j.1 ((D.e x j).val t) :=
  MapInduce.baseCopies_value D (toFixed_base p φ a c ha hm h hc hr) fb
    (toFixed_move p φ a c ha hm hφ) hb x j t

end
end CommutingLifts.LieVertices.NormChange
