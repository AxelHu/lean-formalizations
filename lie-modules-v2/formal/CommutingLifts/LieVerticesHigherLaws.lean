module

public import CommutingLifts.LieVerticesHigherPlainLine

/-!
# Twisted and untwisted conclusions from one ordinary presentation per rank
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A : Type} [CommRing R] [CommGroup G] [CommGroup B] [Fintype B]
    [AddCommGroup A] [Module R A]

namespace Ladder

variable {a : ℕ} {ρ : Rep R G A} (d : Ladder R B ρ a)

variable (s : B) (hs : Generates s)

def ordinaryTower : Tower (Fintype.card B) 0 (scalar R) ρ (a+1) := by
  induction d with
  | line =>
    have q : Tower (Fintype.card B) 0 (scalar R) (scalar R) 0 := .root
    exact (q.extend (lineSequence R B) s hs rfl (by simp)).change (identifyLine R B)
  | change t e h => exact h.change e
  | extend t e hi hc h => exact h.extend e s hs rfl hi

variable [IsDomain R] [IsPrincipalIdealRing R] (hr : (Fintype.card B : R) ≠ 0)

def plain : Series.Plain ρ (Fintype.card B) (a+1) (Fintype.card B : R) :=
  (d.ordinaryTower s hs).plain hr

include d hs hr in
theorem nontrivial (hp : (Fintype.card B).Prime) (χ : G →* Rˣ) (hn : χ ≠ 1) :
    ∃ ζ : B →* Rˣ, ζ s ≠ 1 ∧
      Nonempty (Series.Twist (twistBy ρ χ) (Fintype.card B) a (Character.q ζ s)) := by
  obtain ⟨ζ,hζ,⟨t⟩⟩ := d.characterTower hp s hs χ hn
  exact ⟨ζ,hζ,⟨t.twisted s hs hζ rfl hr⟩⟩

include d hs hr in
theorem killed (hp : (Fintype.card B).Prime) (χ : G →* Rˣ) (n : ℕ)
    (x : GroupH (twistBy ρ χ) (n+1)) : (Fintype.card B : R) • x = 0 := by
  by_cases h : χ = 1
  · subst χ
    revert x
    rw [twist_trivial]
    exact (d.plain s hs hr).profile.killed (dvd_refl _) n
  obtain ⟨ζ,hζ,⟨l⟩⟩ := d.nontrivial s hs hr hp χ h
  exact l.profile.killed (Character.divides ζ s hs hζ) n x

end Ladder

end
end CommutingLifts.LieVertices.Higher
