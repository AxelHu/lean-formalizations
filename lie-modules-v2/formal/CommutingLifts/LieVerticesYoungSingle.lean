module

public import CommutingLifts.LieVerticesYoungComparison

/-!
# A single color and the full symmetric group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Dynkin Finset Module Submodule
open scoped Classical TensorProduct

variable {K : Type} [Field K] {n p : ℕ}

def oneColor (n : ℕ) (_ : Letter n) := ()

theorem oneColor_subgroup (n : ℕ) : subgroup (oneColor n) = ⊤ := by
  ext
  exact iff_of_true (fun _ => rfl) (Subgroup.mem_top _)

theorem oneColor_fixed (K : Type) [Field K] (n : ℕ) :
    invariants K (oneColor n) = Higher.fixedSub (Smith.lieRep K n) := by
  ext u
  rw [invariants,Higher.fixed_mem,Higher.fixed_mem]
  exact ⟨fun h g => h ⟨g,fun _ => rfl⟩,fun h g => h g.val⟩

theorem oneColor_content (n : ℕ) :
    content (oneColor n) = n • ({()} : Multiset Unit) := by
  have he : (standard n).map (oneColor n) = List.replicate n () := by
    change (standard n).map (Function.const (Letter n) ()) = _
    rw [List.map_const,standard,length_initial]
  rw [content,he,← degree_single,degree_replicate]
  rfl

theorem full_rank (K : Type) [Field K] (hn : 1 ≤ n) :
    finrank K (Higher.fixedSub (Smith.lieRep K n)) =
      if X K () ^ n ∈ primitives K Unit then 1 else 0 := by
  have ht : ∀ b : Rest (), n < (newWeight singleWeight () b).card :=
    fun b => (b.1.property (Subsingleton.elim _ _)).elim
  have hc : Contributes K singleWeight () (content (oneColor n)) ↔
      X K () ^ n ∈ primitives K Unit := by
    rw [oneColor_content]
    constructor
    · rintro ⟨m,_,he,hp⟩
      have he' : m = n := copies_injective (single_positive Unit ()) he
      rwa [← he']
    exact fun h => ⟨n,hn,rfl,h⟩
  rw [← oneColor_fixed K n,invariant_rank K hn,
    rank_step K (single_positive Unit) (single_bounded Unit n) (content_card _).le (),
    piece_empty K ht (content_card _).le,finrank_bot,zero_add]
  simp only [hc]

theorem full_rational (hn : 1 ≤ n) :
    finrank ℚ (Higher.fixedSub (Smith.lieRep ℚ n)) = if n = 1 then 1 else 0 := by
  rw [full_rank ℚ hn]
  simp only [X_charZero () hn]

theorem full_modular (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    finrank (ZMod p) (Higher.fixedSub (Smith.lieRep (ZMod p) n)) =
      if ∃ j : ℕ, n = p^j then 1 else 0 := by
  rw [full_rank (ZMod p) hn]
  simp only [X_modular (p := p) () hn]

theorem single_witt (hn : 1 ≤ n) : witt (n • ({()} : Multiset Unit)) =
    if n = 1 then 1 else 0 := by
  rw [← oneColor_content,← rational_rank hn,oneColor_fixed,full_rational hn]

theorem full_excess (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    finrank (ZMod p) (Higher.fixedSub (Smith.lieRep (ZMod p) n)) -
      finrank ℚ (Higher.fixedSub (Smith.lieRep ℚ n)) =
      if ∃ j : ℕ, 0 < j ∧ n = p^j then 1 else 0 := by
  rw [full_modular p hn,full_rational hn]
  by_cases h : n = 1
  · have hp : Nat.Prime p := Fact.out
    have ht : ¬ ∃ j : ℕ, 0 < j ∧ n = p^j := by
      rintro ⟨j,hj,he⟩
      have h' := Nat.lt_pow_self (n := j) hp.one_lt
      omega
    rw [ite_eq_right ht,ite_eq_left h,ite_eq_left (show ∃ j : ℕ, n = p^j from ⟨0,by simp [h]⟩)]
  have he : (∃ j : ℕ, n = p^j) ↔ ∃ j : ℕ, 0 < j ∧ n = p^j := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,Nat.pos_of_ne_zero (fun hj' => h (by rwa [hj',pow_zero] at hj)),hj⟩
    rintro ⟨j,_,hj⟩
    exact ⟨j,hj⟩
  simp only [he,ite_eq_right h,tsub_zero]

end
end CommutingLifts.LieVertices.Young
