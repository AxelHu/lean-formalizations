module

public import CommutingLifts.LieVerticesInducedSupportRange
public import CommutingLifts.LieVerticesInducedCornerDimension

/-!
# Restriction to P in the individual coset coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

variable {G : Type} [Group G] {P N : Subgroup G}

/-- The element of P acting on the coordinate at x under translation by p. -/
def conjugateP (hN : N ≤ NormGroup P) (x : N) (p : P) : P :=
  ⟨x.val⁻¹ * p.val * x.val, conjugate_mem (Subgroup.inclusion hN x) p⟩

theorem conjugateP_val (hN : N ≤ NormGroup P) (x : N) (p : P) :
    (conjugateP hN x p).val = x.val⁻¹ * p.val * x.val := rfl

/-- Each conjugate is isomorphic to S. No compatibility between different choices is required. -/
def ConjugacyStable (K S : Type) [Field K] [AddCommGroup S] [Module K S]
    [Module (MonoidAlgebra K P) S] (hN : N ≤ NormGroup P) : Prop :=
  ∀ x : N, ∃ e : S ≃ₗ[K] S, ∀ (p : P) (s : S),
    e (MonoidAlgebra.of K P (conjugateP hN x p) • s) = MonoidAlgebra.of K P p • e s

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)
    {N : Subgroup G} (h : H ≤ N)

/-- The inflated factor is trivial on P. -/
theorem tensor_on_P (p : P) (s : S) (t : T) :
    A.tensorRep (Subgroup.inclusion A.le p) (s ⊗ₜ[K] t) =
      (MonoidAlgebra.of K P p • s) ⊗ₜ[K] t := by
  rw [A.tensorRep_pure, A.extendsP, A.map_inclusion, map_one, one_apply_eq_self]

/-- At the representative x, translation by p acts by the conjugate of p under x⁻¹. -/
theorem localValue_P (hN : N ≤ NormGroup P) (p : P) (F : A.localSpace h) (x : N) :
    A.localValue h (shift (Subgroup.inclusion (A.le.trans h) p) F) x =
      A.tensorRep (Subgroup.inclusion A.le (conjugateP hN x p)) (A.localValue h F x) := by
  let q := Subgroup.inclusion A.le (conjugateP hN x p)
  let u := (Subgroup.subgroupOfEquivOfLe h).symm q
  have he : (Subgroup.inclusion (A.le.trans h) p)⁻¹ * x = x * (u⁻¹).val := by
    apply Subtype.ext
    change p.val⁻¹ * x.val = x.val * (x.val⁻¹ * p.val * x.val)⁻¹
    group
  change A.localValue h F ((Subgroup.inclusion (A.le.trans h) p)⁻¹ * x) =
    A.tensorRep q (A.localValue h F x)
  rw [he, A.localValue_mul, map_inv (Subgroup.subgroupOfEquivOfLe h), inv_inv]
  exact congrArg (fun a => A.tensorRep a (A.localValue h F x))
    ((Subgroup.subgroupOfEquivOfLe h).apply_symm_apply q)

/-- One tensor coordinate per left coset of H in N. -/
def localCosets : A.localSpace h ≃ₗ[K] (N ⧸ H.subgroupOf N → S ⊗[K] T) :=
  Bundle.evaluate.trans (LinearEquiv.piCongrRight fun _ => (A.localRep h).asModuleEquiv)

theorem localCosets_apply (F : A.localSpace h) (q : N ⧸ H.subgroupOf N) :
    A.localCosets h F q = A.localValue h F (rep q) := rfl

theorem localCosets_P (hN : N ≤ NormGroup P) (p : P) (F : A.localSpace h)
    (q : N ⧸ H.subgroupOf N) :
    A.localCosets h (shift (Subgroup.inclusion (A.le.trans h) p) F) q =
      A.tensorRep (Subgroup.inclusion A.le (conjugateP hN (rep q) p)) (A.localCosets h F q) :=
  A.localValue_P h hN p F (rep q)

end Data

end
end CommutingLifts.LieVertices.InducedCorner
