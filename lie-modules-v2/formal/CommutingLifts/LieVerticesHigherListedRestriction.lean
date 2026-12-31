module

public import CommutingLifts.LieVerticesHigherSources

/-!
# Global formula and local factors from ordinary restriction data
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {B : Type} [CommGroup B] [Fintype B]

/-- An ordinary coefficient decomposition of the kind used for
subquotients. There is no character and no cohomology in this hypothesis. -/
inductive ByRestriction (B : Type) [CommGroup B] [Fintype B] (ρ : Rep R G A) : Prop
  | ofCopies {I : Type} [Finite I] {N : I → Type}
      [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      {P : I → Subgroup G} {σ : ∀ i, Rep R (P i) (N i)} {a m : I → ℕ}
      (D : InducedCopies ρ σ m) (h : ∀ i, Listed B (σ i) (a i)) : ByRestriction B ρ

theorem ByRestriction.factors [IsDomain R] [IsPrincipalIdealRing R]
    {ρ : Rep R G A} (d : ByRestriction B ρ)
    (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (m : ℕ)
    (χ : G →* Rˣ) (hm : ∀ x, (χ x)^m = 1) (n : ℕ) :
    HasFactors (Fintype.card B : R) (Character.extra R s m)
      (GroupH (twistBy ρ χ) (n+1)) := by
  cases d with
  | ofCopies D h =>
    exact InducedCopies.factors D χ (n+1) fun i =>
      (h i).factors s hs hr hp m _ (fun x => hm x.val) n

namespace Series

variable {k I N : Type} [Field k] [AddCommGroup N] [Module k N] [Fintype I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {Q : I → Subgroup G} {ρ : Rep k G N} {σ : ∀ i, Rep k (Q i) (V i)}
    {a m : I → ℕ}

theorem restriction (D : InducedCopies ρ σ m) (h : ∀ i, Listed B (σ i) (a i))
    (s : B) (hs : Generates s) (hp : (Fintype.card B : k) = 0) :
    gen (dim ρ) = ∑ i, (m i : PS) * P (Fintype.card B) (a i) :=
  allcohom D (fun i => ((h i).tower s hs).some) hp

end Series

end
end CommutingLifts.LieVertices.Higher
