module

public import CommutingLifts.LieVerticesHigherAllCohomology

/-!
# Taking the character through the coefficient short exact sequence
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G H A M : Type} [CommRing R] [Group G] [Group H] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

/-- Here the convention is multiplication by χ, not by the inverse.
`Norms.twist` is the contragredient convention for weighted norms. -/
def twistBy (ρ : Rep R G A) (χ : G →* Rˣ) : Rep R G A := Norms.twist ρ χ⁻¹

theorem twist_apply (ρ : Rep R G A) (χ : G →* Rˣ) (g : G) (x : A) :
    twistBy ρ χ g x = (χ g : R) • ρ g x := by
  change (↑(((χ g)⁻¹)⁻¹) : R) • ρ g x = _
  rw [inv_inv]

theorem twist_trivial (ρ : Rep R G A) : twistBy ρ 1 = ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  rw [twist_apply]
  exact one_smul _ _

def Relabel.twist {ρ : Rep R G A} {σ : Rep R H M}
    (b : Relabel ρ σ) {χ : G →* Rˣ} {τ : H →* Rˣ} (h : ∀ g, τ (b.φ g) = χ g) :
    Relabel (twistBy ρ χ) (twistBy σ τ) where
  φ := b.φ
  e := b.e
  move := by
    intro g x
    change b.e.toLinearMap (twistBy ρ χ g x) = twistBy σ τ (b.φ g) (b.e.toLinearMap x)
    rw [twist_apply,twist_apply,h,map_smul]
    exact congrArg ((χ g : R) • ·) (b.move g x)

variable {B I L : Type} [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L]
    [Module R L] {u : Option I → G →* B} {κ : Rep R (G × B) L} {ρ : Rep R G A}

def Line.Sequence.twist (e : Line.Sequence u ρ κ) (χ : G →* Rˣ) :
    Line.Sequence u (twistBy ρ χ) (twistBy κ (χ.comp (MonoidHom.fst G B))) where
  i := e.i
  injective := e.injective
  exact := e.exact
  equivariant := by
    intro g x
    rw [twist_apply,map_smul,e.equivariant]
    funext i b
    exact (twist_apply ρ χ g.1 _).symm

end
end CommutingLifts.LieVertices.Higher
