module
public import PrefixChoice.RigidFourth

/-!
# Arbitrary recombination along one factor
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {A B : Type} {T : Channel ι 𝕜}

namespace Split

variable (P : Split T A B) {x y z : ι}

def across (x y : ι) : Prop := T.Edge x y ∧ P.l x = P.l y

theorem fixed (h : Relation.ReflTransGen P.across x z) : P.l x = P.l z := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.2

variable [Infinite 𝕜]

/-- Move a final change of the left label past the entire run of
right changes. Left loops can simply be dropped. -/
theorem shift (h : Relation.ReflTransGen P.across x y)
    (he : T.Edge y z) (hr : P.r y = P.r z) :
    ∃ u, P.r x = P.r u ∧ Relation.ReflTransGen P.across u z := by
  induction h generalizing z with
  | refl => exact ⟨z,hr,.refl⟩
  | @tail w y hw hy ih =>
    by_cases hl : P.l w = P.l z
    · have h0 := P.identify (hy.2.symm.trans hl) hr
      subst z
      exact ⟨x,rfl,hw.tail hy⟩
    by_cases ho : P.r w = P.r z
    · have h0 := P.identify hy.2 (ho.trans hr.symm)
      subst y
      exact ih he ho
    obtain ⟨u,h₁,h₂,h₃,h₄⟩ := P.fourth hl ho hy.2 hr hy.1 he
    obtain ⟨v,hv,hvu⟩ := ih h₃ h₁
    exact ⟨v,hv,hvu.tail ⟨h₄,h₂⟩⟩

theorem arrange (h : T.Reach x z) (P : Split T A B) :
    ∃ u, P.r x = P.r u ∧ Relation.ReflTransGen P.across u z := by
  induction h with
  | refl => exact ⟨x,rfl,.refl⟩
  | @tail y z _ he ih =>
    obtain ⟨u,hru,huy⟩ := ih
    rcases P.one_axis he with h | h
    · exact ⟨u,hru,huy.tail ⟨he,h⟩⟩
    obtain ⟨v,huv,hvz⟩ := P.shift huy he h
    exact ⟨v,hru.trans huv,hvz⟩

/-- One coordinate from each of two arbitrary realisations.
The zero-time matrix has equal columns, and time one is the identity. -/
theorem recombine [CharZero 𝕜] (P : Split T A B) (x z : ι) :
    ∃ u, P.l u = P.l z ∧ P.r u = P.r x := by
  obtain ⟨u,hu,hz⟩ := P.arrange (T.connected x z)
  exact ⟨u,P.fixed hz,hu.symm⟩

end Split

end PrefixChoice.Rigid
