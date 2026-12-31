module

public import CommutingLifts.LieVerticesSmallConjugate
public import CommutingLifts.LieVerticesSmallVertexPrime
public import CommutingLifts.LieVerticesSmallPieces

/-!
# Positive-rank rows and projective-free occurrences

Only the exhaustion of possible nontrivial p-vertices up to
conjugacy is needed here. Existence of a vertex, its p-group
property, transport, distinctness by order and exclusion of
projectives are all proved. The resulting equivalence concerns
actual occurrences, including repeats of isomorphic summands.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module Selected

namespace Representatives

variable {K G M ι τ : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (d : Parts K G M ι) (P : τ → Subgroup G)

local notation "A" => MonoidAlgebra K G

def Represents (Q : Subgroup G) : Prop :=
  ∃ (a : τ) (g : G), ∀ x : G, x ∈ Q ↔ g⁻¹ * x * g ∈ P a

def Covers (p : ℕ) : Prop :=
  ∀ (i : ι) (Q : Subgroup G), IsPGroup p Q → Q ≠ ⊥ →
    Vertex K Q (d.summand i) → Represents P Q

variable [FiniteDimensional K M]

/-- A sufficient input for exhaustion is exclusion of projectors
in the norm ideal at all other nontrivial p-subgroups. -/
theorem covers_of_vanishing (p : ℕ)
    (h : ∀ Q : Subgroup G, IsPGroup p Q → Q ≠ ⊥ → ¬Represents P Q →
      ∀ z : localRing Q (End K M), IsIdempotentElem z → InNorm z → z = 0) : Covers d P p := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  intro i Q hq hn hv
  by_contra hx
  have he := (d.vertex_iff Q i).mp hv
  exact he.nonzero (d.prim i).idem (h Q hq hn hx _ ((d.prim i).idem.map (localize Q)) he.in_norm)

theorem not_projective {Q : Subgroup G} (hn : Q ≠ ⊥) {i : ι}
    (hv : Vertex K Q (d.summand i)) : ¬Projective A (d.summand i) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  intro hp
  exact ((d.vertex_iff Q i).mp hv).nonzero (d.prim i).idem
    (killed_projective hn ((occurrence_trace d i).mpr hp))

variable (hn : ∀ a, P a ≠ ⊥)

def forget (x : Σ a, d.Occurs (P a)) : Nonprojects d :=
  ⟨x.2.val,not_projective d (hn x.1) x.2.property⟩

theorem forget_injective (hi : Function.Injective (fun a => Nat.card (P a))) :
    Function.Injective (forget d P hn) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  rintro ⟨a,⟨i,ha⟩⟩ ⟨b,⟨j,hb⟩⟩ h
  have he : i = j := congrArg Subtype.val h
  subst j
  have hab := hi (vertex_card_eq (d.prim i).idem
    ((d.vertex_iff _ i).mp ha) ((d.vertex_iff _ i).mp hb))
  subst b
  rfl

theorem forget_surjective (p : ℕ) [Fact p.Prime] [CharP K p] (hc : Covers d P p) :
    Function.Surjective (forget d P hn) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  rintro ⟨i,hi⟩
  obtain ⟨Q,hq⟩ := exists_vertex (d.prim i)
  have hne : Q ≠ ⊥ := by
    intro hz
    subst Q
    exact hi ((occurrence_trace d i).mp hq.1)
  obtain ⟨a,g,hg⟩ := hc i Q (vertex_p_group p (d.prim i).idem hq) hne
    ((d.vertex_iff Q i).mpr hq)
  exact ⟨⟨a,i,(d.vertex_iff _ i).mpr (vertex_conjugate g hg (d.prim i) hq)⟩,rfl⟩

def occurrences (p : ℕ) [Fact p.Prime] [CharP K p]
    (hi : Function.Injective (fun a => Nat.card (P a))) (hc : Covers d P p) :
    (Σ a, d.Occurs (P a)) ≃ Nonprojects d :=
  Equiv.ofBijective (forget d P hn)
    ⟨forget_injective d P hn hi,forget_surjective d P hn p hc⟩

end Representatives

end
end CommutingLifts.LieVertices.Small
