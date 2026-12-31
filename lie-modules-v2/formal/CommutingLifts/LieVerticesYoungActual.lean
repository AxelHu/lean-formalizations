module

public import CommutingLifts.LieVerticesYoungMarkedPiece
public import CommutingLifts.LieVerticesSmithAction
public import CommutingLifts.LieVerticesHigherFixed

/-!
# The actual Dynkin ideal over a field and its fixed space
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {D K : Type} [Field K] {n : ℕ}

abbrev vector (K : Type) [Field K] (n : ℕ) := Smith.ideal (Smith.element K n)

theorem vector_mem (u : GroupRing K n) : u ∈ vector K n ↔ u ∈ lie K n := by
  rw [vector,Smith.ideal,Smith.element,Smith.agrees]
  change u ∈ (Smith.right (omegaElement K n)).range ↔ _
  rw [Smith.right_image]
  rfl

def readVector (K : Type) [Field K] (n : ℕ) : vector K n →ₗ[K] W K (Letter n) :=
  (spell (standard n)).comp (vector K n).subtype

theorem readVector_inj (K : Type) [Field K] (n : ℕ) :
    Function.Injective (readVector K n) := spell_faithful.comp Subtype.val_injective

theorem readVector_action (g : Sn n) (u : vector K n) :
    readVector K n (Smith.lieRep K n g u) = Word.subst g (readVector K n u) :=
  Word.left (standard n) g u.val

theorem readVector_range (hn : 1 ≤ n) :
    LinearMap.range (readVector K n) = multilin K n := by
  rw [multilin,single_piece K (distinct n)]
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    let v : lie K n := ⟨u.val,(vector_mem u.val).mp u.property⟩
    exact read_induction (S := span K (comb K '' {w | w.Perm (standard n)})) hn
      (fun t ht => subset_span ⟨t,ht,rfl⟩) v
  refine span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := has_comb (K := K) hn v hv
  exact ⟨⟨x.val,(vector_mem _).mpr x.property⟩,hx⟩

abbrev invariants (K : Type) [Field K] (f : Letter n → D) :=
  Higher.fixedSub ((Smith.lieRep K n).comp (subgroup f).subtype)

theorem mem_invariants (f : Letter n → D) (u : vector K n) :
    u ∈ invariants K f ↔
      ∀ g ∈ subgroup f, Word.subst g (readVector K n u) = readVector K n u := by
  rw [invariants,Higher.fixed_mem]
  constructor
  · intro h g hg
    rw [← readVector_action]
    exact congrArg (readVector K n) (h ⟨g,hg⟩)
  intro h g
  apply readVector_inj
  exact (readVector_action g.val u).trans (h g.val g.property)

def readFixed (K : Type) [Field K] (f : Letter n → D) :
    invariants K f →ₗ[K] W K (Letter n) := (readVector K n).comp (invariants K f).subtype

theorem readFixed_inj (K : Type) [Field K] (f : Letter n → D) :
    Function.Injective (readFixed K f) := (readVector_inj K n).comp Subtype.val_injective

theorem same_image (K : Type) [Field K] (hn : 1 ≤ n) (f : Letter n → D) :
    LinearMap.range (readFixed K f) = LinearMap.range (markPiece K f) := by
  ext z
  rw [markPiece_range,← readVector_range hn]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨u.val,rfl⟩,(mem_invariants f _).mp u.property⟩
  rintro ⟨⟨u,rfl⟩,h⟩
  exact ⟨⟨u,(mem_invariants f _).mpr h⟩,rfl⟩

end
end CommutingLifts.LieVertices.Young
