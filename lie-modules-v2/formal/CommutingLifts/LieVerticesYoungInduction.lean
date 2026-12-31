module

public import CommutingLifts.LieVerticesYoungDirect
public import CommutingLifts.LieVerticesYoungLieCompression

/-!
# Strong induction on bounded words and the empty alphabet case
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule
open scoped Classical TensorProduct

variable {A B D K : Type} [Field K] {w : A → Multiset D} {α β : Multiset D} {x : A} {N : ℕ}

theorem no_short_words (hw : ∀ a, N < (w a).card) {v : List A}
    (hv : (degree w v).card ≤ N) : v = [] := by
  cases v with
  | nil => rfl
  | cons a v =>
    have ha := hw a
    rw [degree_cons,Multiset.card_add] at hv
    omega

theorem piece_empty (K : Type) [Field K] (hw : ∀ a, N < (w a).card) (hα : α.card ≤ N) :
    piece K w α = ⊥ := by
  have hs : homogeneous K w α ≤ K ∙ (1 : W K A) := by
    refine span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    change degree w v = α at hv
    rw [no_short_words hw (v := v) (hv ▸ hα),nil_eq_one]
    exact mem_span_singleton_self _
  refine eq_bot_iff.mpr ?_
  rintro u ⟨hu,hp⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (hs hu)
  rw [scalar_primitive _ hp,zero_smul]
  exact zero_mem _

theorem piece_zero (K : Type) [Field K] (hw : Positive w) : piece K w 0 = ⊥ :=
  piece_empty K hw (by simp)

theorem elimination {D : Type} (N : ℕ)
    (motive : {T : Type} → (T → Multiset D) → Prop)
    (base : ∀ {T : Type} (w : T → Multiset D), Positive w → (bounded w N).Finite →
      (∀ a, N < (w a).card) → motive w)
    (step : ∀ {T : Type} (w : T → Multiset D), Positive w → (bounded w N).Finite →
      ∀ x, (w x).card ≤ N → motive (newWeight w x) → motive w)
    {A : Type} (w : A → Multiset D) (hw : Positive w) (hf : (bounded w N).Finite) :
    motive w := by
  generalize he : (bounded w N).ncard = k
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases h : ∀ a, N < (w a).card
    · exact base w hw hf h
    push Not at h
    obtain ⟨x,hx⟩ := h
    have hk := bounded_lt hf hx
    rw [he] at hk
    exact step w hw hf x hx (ih _ hk (newWeight w x) (hw.rest x) (bounded_rest x hf) rfl)

/-- If the degree rules out higher primitive powers, the ordinary combs suffice. -/
theorem piece_eq_ordinary (hw : Positive w) (hf : (bounded w N).Finite) (hα : α.card ≤ N)
    (hpow : ∀ (T : Type) (x : T) (m : ℕ) (β : Multiset D),
      0 < m → 0 < β.card → m • β = α → X K x ^ m ∈ primitives K T → m = 1) :
    piece K w α = ordinary K w α := by
  refine elimination N (fun {_} f => piece K f α = ordinary K f α) ?_ ?_ w hw hf
  · intro T f _ _ ht
    exact le_antisymm ((piece_empty K ht hα).le.trans bot_le) (ordinary_le _ _ _)
  intro T f hpos _ y _ ih
  refine le_antisymm ?_ (ordinary_le _ _ _)
  intro u hu
  rw [← prim_split y hu.2]
  apply add_mem
  · apply expand_ordinary
    rw [← ih]
    exact ⟨compress_degree hu.1,compress_prim hu.2⟩
  by_cases h : axis y u = 0
  · rw [h]; exact zero_mem _
  obtain ⟨m,hm,he,hp,r,hr⟩ := axis_witness hpos hu h
  have h1 := hpow T y m (f y) hm (hpos y) he hp
  rw [h1,one_smul] at he
  rw [hr,h1,pow_one,← he]
  exact smul_mem _ _ (X_ordinary f y)

end
end CommutingLifts.LieVertices.Young
