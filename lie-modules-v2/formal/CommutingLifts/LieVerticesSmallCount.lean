module

public import CommutingLifts.LieVerticesSmallRows
public import CommutingLifts.LieVerticesSmallRepresentatives
public import CommutingLifts.LieVerticesSmallComplement

/-!
# The exceptional table from the vertex and row theorems

The two geometric inputs are stated separately. They are exhaustion
of nontrivial p-vertices by the chosen representatives, and a
comparison of the occurrences in each row with the projective
occurrences of the corresponding Lie ideal. Both are needed for
the classification of the projective-free part.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Selected Representatives

variable {p n d m : ℕ}

theorem table_of_rows (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d * m)
    (X : Fin d → Type) [∀ i, Fintype (X i)]
    (h : ∀ i, Row K (p^i.val * m) (X i)) :
    Fintype.card (Σ i, X i) = 1 ↔ table p n d m := by
  let a : Fin d := ⟨0,hd⟩
  have h₀ : Row K m (X a) := by simpa only [a,pow_zero,one_mul] using h a
  rw [sigma_one X a (h₀.top_present p hm hpm),h₀.one ((projective_iff K p hm).mpr hpm),
    label_table K p hd hm hpm hn]
  apply and_congr_right
  intro _
  constructor
  · intro ht i hi hi' hj
    let b : Fin d := ⟨i,hi'⟩
    have hb : b ≠ a := fun he => (Nat.ne_of_gt hi) (congrArg Fin.val he)
    exact ht b hb ((h b).present.mpr hj)
  · intro ht i hi hj
    have hpos : 1 ≤ i.val := by
      by_contra h'
      exact hi (Fin.ext (show i.val = 0 by omega))
    exact ht i.val hpos i.isLt ((h i).present.mp hj)

variable {K G M ι : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] (P : Fin d → Subgroup G)

omit [Fintype G] in
theorem orders (hp : p.Prime) (h : ∀ i, Nat.card (P i) = p^(d-i.val)) :
    (∀ i, P i ≠ ⊥) ∧ Function.Injective (fun i => Nat.card (P i)) := by
  have hpow := pow_right_strictMono₀ hp.one_lt
  constructor
  · intro i hi
    have hs : 1 < p^(d-i.val) := by
      simpa using hpow (show 0 < d-i.val by omega)
    rw [← h i,hi] at hs
    simp at hs
  · intro i j hij
    change Nat.card (P i) = Nat.card (P j) at hij
    rw [h,h] at hij
    have := hpow.injective hij
    exact Fin.ext (by omega)

theorem count_rows [FiniteDimensional K M] (D : Parts K G M ι)
    (p : ℕ) [Fact p.Prime] [CharP K p] (ho : ∀ i, Nat.card (P i) = p^(d-i.val))
    (hc : Covers D P p) :
    Fintype.card (Nonprojects D) = ∑ i, Fintype.card (D.Occurs (P i)) := by
  obtain ⟨hne,hi⟩ := orders P Fact.out ho
  rw [← Fintype.card_congr (occurrences D P hne p hi hc),Fintype.card_sigma]

theorem projective_free_table (D : Parts K (Sn n) (lie K n) ι)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d * m)
    (Q : Fin d → Subgroup (Sn n)) (ho : ∀ i, Nat.card (Q i) = p^(d-i.val))
    (hc : Covers D Q p) (hr : ∀ i, Row K (p^i.val * m) (D.Occurs (Q i))) :
    Indecomposable (GroupRing K n) (projectiveFreePart D) ↔ table p n d m := by
  let : FiniteDimensional K (GroupRing K n) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  obtain ⟨hne,hi⟩ := orders Q Fact.out ho
  rw [projectiveFreePart_iff,← Fintype.card_congr (occurrences D Q hne p hi hc)]
  exact table_of_rows K p hd hm hpm hn _ hr

end
end CommutingLifts.LieVertices.Small
