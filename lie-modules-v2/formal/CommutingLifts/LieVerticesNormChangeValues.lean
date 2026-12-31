module

public import CommutingLifts.LieVerticesNormChangeCopies

/-!
# Direct formulas on integral inputs and actual target norms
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

theorem toNorm_on_norm (x : A) :
    (toNorm p φ a c ha hm h
      (normInto ρl φ _ (norm_le ρl φ) (a x))).val = (Norms.sub ρS φ.ker).norm (c x) := by
  rw [toNorm_apply,normInto_apply,← norm_commute φ a ha,extend_apply,norm_commute φ c hm]

omit [Free ℤ A] [Module.Finite ℤ A] in
theorem toFixed_on_norm (x : A) :
    (toFixed p φ a c ha hm (normInto ρl φ _ (norm_le ρl φ) (a x))).val =
      (Norms.sub ρS φ.ker).norm (c x) := by
  rw [toFixed_apply,normInto_apply,← norm_commute φ a ha,extend_apply,norm_commute φ c hm]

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

/-- Direct evaluation on an actual target norm of an integral generator. -/
theorem normCopies_integral (x : A) (j : (i : I) × Fin (m i)) (t : T) :
    ((normCopies p φ a c ha hm h hc hφ D fb hb).e
      ⟨(Norms.sub ρS φ.ker).norm (c x),⟨c x,rfl⟩⟩ j).val t =
      b j.1 ((D.e (normInto ρl φ _ (norm_le ρl φ) (a x)) j).val t) := by
  rw [← normCopies_value p φ a c ha hm h hc hφ D fb hb]
  have e : (⟨(Norms.sub ρS φ.ker).norm (c x),⟨c x,rfl⟩⟩ : normSpace ρS φ) =
      toNorm p φ a c ha hm h (normInto ρl φ _ (norm_le ρl φ) (a x)) :=
    Subtype.ext (toNorm_on_norm p φ a c ha hm h x).symm
  rw [e]

theorem fixedCopies_integral (hr : IsRegular (Fintype.card φ.ker : S))
    (x : invariants ρ φ) (j : (i : I) × Fin (m i)) (t : T) :
    ((fixedCopies p φ a c ha hm h hc hφ D fb hb hr).e (fixedMap φ c hm x) j).val t =
      b j.1 ((D.e (fixedMap φ a ha x) j).val t) := by
  rw [← toFixed_integral p φ a c ha hm,fixedCopies_value]

end
end CommutingLifts.LieVertices.NormChange
