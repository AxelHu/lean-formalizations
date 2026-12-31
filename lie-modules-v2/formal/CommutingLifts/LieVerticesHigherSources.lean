module

public import CommutingLifts.LieVerticesHigherLocalTypes

/-!
# Rank-labelled equivariant sources include groups in arbitrary coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {B : Type} [CommGroup B] [Fintype B]

/-- A rank-labelled source, up to change of group and module coordinates.
Rank zero is a free scalar line on the one-element group. -/
inductive Listed (B : Type) [CommGroup B] [Fintype B] (ρ : Rep R G A) : ℕ → Prop
  | zero [Subsingleton G] (e : A ≃ₗ[R] R) : Listed B ρ 0
  | positive {H U : Type} [CommGroup H] [AddCommGroup U] [Module R U] {a : ℕ}
      {τ : Rep R H U} (d : Ladder R B τ a) (e : Relabel τ ρ) : Listed B ρ (a+1)

namespace Listed

variable {a : ℕ} {ρ : Rep R G A} (d : Listed B ρ a)

include d in
theorem tower (s : B) (hs : Generates s) :
    Nonempty (Tower (Fintype.card B) 0 (Ladder.scalar R) ρ a) := by
  cases d with
  | zero e =>
    let φ : Unit ≃* G :=
      { toFun := fun _ => 1
        invFun := fun _ => ()
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (one_mul _).symm }
    let b : Relabel (Ladder.scalar R) ρ :=
      ⟨φ,e.symm,fun _ x => (LinearMap.congr_fun (map_one ρ) (e.symm x)).symm⟩
    exact ⟨Tower.change .root b⟩
  | positive l e => exact ⟨(l.ordinaryTower s hs).change e⟩

include d in
theorem factors [IsDomain R] [IsPrincipalIdealRing R]
    (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (m : ℕ)
    (χ : G →* Rˣ) (hm : ∀ x, (χ x)^m = 1) (n : ℕ) :
    HasFactors (Fintype.card B : R) (Character.extra R s m)
      (GroupH (twistBy ρ χ) (n+1)) := by
  cases d with
  | zero e =>
    have k : HasFactors (Fintype.card B : R) (Character.extra R s m) (Empty → R) :=
      HasFactors.empty
    exact k.ofEquiv (acyclicIso _ (acyclic_trivial _) n)
  | positive l e =>
    let b := e.twist (χ := χ.comp e.φ.toMonoidHom) (τ := χ) fun _ => rfl
    exact (l.factors s hs hr hp m _ (fun x => hm (e.φ x)) n).ofEquiv (b.iso (n+1)).symm

end Listed

end
end CommutingLifts.LieVertices.Higher
