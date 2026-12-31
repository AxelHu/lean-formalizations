module

public import CommutingLifts.LieVerticesHigherLadder

/-!
# A single normalized twisted step from ordinary equivariance
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Character

omit [Fintype B] in
theorem generator_ne (χ : B →* Rˣ) (s : B) (hs : Generates s) (hn : χ ≠ 1) :
    χ s ≠ 1 := by
  intro h
  apply hn
  refine MonoidHom.ext fun b => ?_
  obtain ⟨n,rfl⟩ := hs b
  rw [map_pow,h,one_pow]
  rfl

theorem twist_source (χ : B →* Rˣ) : twistBy (source (1 : B →* Rˣ)) χ = source χ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  rw [twist_apply]
  apply Subtype.ext
  change (χ g : R) • ((1 : R) • (coind R B R g x.val)) =
    (χ g : R) • coind R B R g x.val
  rw [one_smul]

end Character

theorem pull_ne {H : Type} [Group H] (φ : G ≃* H) (τ : H →* Rˣ) (hn : τ ≠ 1) :
    τ.comp φ.toMonoidHom ≠ 1 := by
  intro h
  apply hn
  refine MonoidHom.ext fun y => ?_
  obtain ⟨x,rfl⟩ := φ.surjective y
  exact DFunLike.congr_fun h x

namespace Ladder

variable [IsDomain R] {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)
    {L : Type} [AddCommGroup L] [Module R L] {κ : Rep R (G × B) L}

include d in
theorem normalized (hc : Covariant κ) (hp : (Fintype.card B).Prime)
    (χ : G × B →* Rˣ) (hn : χ ≠ 1) :
    ∃ τ : G →* Rˣ, τ ≠ 1 ∧ Nonempty
      (Relabel (twistBy κ (τ.comp (MonoidHom.fst G B))) (twistBy κ χ)) := by
  let := d.finite
  obtain ⟨j,f,hj⟩ := d.hasLine
  obtain ⟨τ,φ,ht,h⟩ := Character.normalize χ hp d.exponent j f hj hn
  obtain ⟨u,hu⟩ := hc φ
  let b : Relabel κ κ := ⟨φ,u,hu⟩
  exact ⟨τ,ht,⟨b.twist h⟩⟩

end Ladder

end
end CommutingLifts.LieVertices.Higher
