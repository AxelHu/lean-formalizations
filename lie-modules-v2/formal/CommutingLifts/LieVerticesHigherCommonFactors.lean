module

public import CommutingLifts.LieVerticesHigherUniform

/-!
# Uniform elementary factors in the integral character formula
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

def Series.Law.secondFactor {q q' : R} {p k : ℕ} {ρ : Rep R G A} {U V : Series.PS}
    (l : Series.Law ρ p q k U V) (e : Reduction q R ≃ₗ[R] Reduction q' R) :
    Series.Law ρ p q' k U V where
  f := l.f
  g := l.g
  first := l.first
  second := l.second
  profile := {
    zero := l.profile.zero
    positive := fun n => (l.profile.positive n).trans (LinearEquiv.prodCongr
      (LinearEquiv.refl _ _) (LinearEquiv.piCongrRight fun _ => e)) }

namespace Ladder

variable {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- A single primitive line character specifies the second elementary
factor simultaneously for every rank and every nontrivial twist. -/
def twist (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0)
    (hp : (Fintype.card B).Prime) (ζ : B →* Rˣ) (hζ : ζ s ≠ 1)
    (χ : G →* Rˣ) (hn : χ ≠ 1) :
    Series.Twist (twistBy ρ χ) (Fintype.card B) a (Character.q ζ s) := by
  let v := d.nontrivial s hs hr hp χ hn
  let τ := v.choose
  let w := v.choose_spec
  exact w.2.some.secondFactor (sameFactor
    (Character.q_dvd hp τ ζ s hs w.1) (Character.q_dvd hp ζ τ s hs hζ))

end Ladder

end
end CommutingLifts.LieVertices.Higher
