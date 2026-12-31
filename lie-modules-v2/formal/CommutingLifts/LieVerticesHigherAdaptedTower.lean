module

public import CommutingLifts.LieVerticesHigherAdapt

/-!
# Existence of a tower adapted to an arbitrary character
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

variable [IsDomain R] (hp : (Fintype.card B).Prime) (s : B) (hs : Generates s)

include d hp hs in
theorem characterTower (χ : G →* Rˣ) (hn : χ ≠ 1) :
    ∃ ζ : B →* Rˣ, ζ s ≠ 1 ∧ Nonempty
      (Tower (Fintype.card B) 1 (Character.source ζ) (twistBy ρ χ) a) := by
  induction d with
  | line =>
    rw [Character.twist_source]
    exact ⟨χ,Character.generator_ne χ s hs hn,⟨.root⟩⟩
  | change t e h =>
    obtain ⟨ζ,hζ,⟨w⟩⟩ := h _ (pull_ne e.φ χ hn)
    exact ⟨ζ,hζ,⟨w.change (e.twist fun _ => rfl)⟩⟩
  | extend t e hi hc h =>
    obtain ⟨τ,ht,⟨b⟩⟩ := t.normalized hc hp χ hn
    obtain ⟨ζ,hζ,⟨w⟩⟩ := h τ ht
    exact ⟨ζ,hζ,⟨(w.extend (e.twist τ) s hs rfl hi).change b⟩⟩

end Ladder

end
end CommutingLifts.LieVertices.Higher
