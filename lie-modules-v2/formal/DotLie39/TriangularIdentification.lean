import CommutingLifts.LieVerticesColumnLabel

/-!
# Triangular identification of checked simple-module labels

The row coverage is a finite combinatorial input. The actual labels and
Known witnesses are obtained from the checked Entry.Correct theorems.
No equality between an actual label's rows and a table row is assumed.
-/

namespace DotLie39

open CommutingLifts.LieVertices
open CommutingLifts.LieVertices.Packed
open CommutingLifts.LieVertices.Labels
open scoped Classical

/-- An injective map of a finite ordered index set taking each
index to its own suffix is the identity, by backwards induction. -/
theorem suffixInjection_eq {m : ℕ} (f : Fin m → Fin m)
    (hinj : Function.Injective f) (hsuffix : ∀ i, i ≤ f i) :
    ∀ i, f i = i := by
  have aux (r : ℕ) : ∀ i : Fin m, m - i.val = r → f i = i := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro i hi
      by_contra hn
      have hlt : i < f i := lt_of_le_of_ne (hsuffix i) (Ne.symm hn)
      have hsmall : m - (f i).val < r := by
        have hi' := i.isLt
        have hf' := (f i).isLt
        change i.val < (f i).val at hlt
        omega
      have he := ih _ hsmall (f i) rfl
      exact hn (hinj he)
  intro i
  exact aux _ i rfl

/-- Actual checked entries identify all actual labels, with no
row equality assumed. Distinctness is oriented by the order
of the table: earlier missing marker versus later active marker. -/
theorem triangularIdentification {K : Type} [Field K] {n p m : ℕ}
    [Fact p.Prime] [CharP K p] (entry : Fin m → Entry)
    (hcorrect : ∀ i, (entry i).Correct K n)
    (hcover : ∀ μ : Shapes n p, ∃ j, rows μ = (entry j).rows)
    (hsuffix : ∀ i j, possible n (entry i).profile (entry j).rows = true → i ≤ j)
    (hdistinct : ∀ i j, i < j → distinct (entry i) (entry j) = true) :
    ∃ e : Fin m ≃ Shapes n p, ∀ i,
      rows (e i) = (entry i).rows ∧ Known K (entry i) (e i) := by
  classical
  have hex (i : Fin m) : ∃ μ : Shapes n p, Known K (entry i) μ :=
    Entry.labels p (hcorrect i)
  choose f hf using hex
  choose g hg using fun i => hcover (f i)
  have hrow_ne (i j : Fin m) (hij : i ≠ j) : rows (f i) ≠ rows (f j) := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact Known.separate (hf i) (hf j) (hdistinct i j hlt)
    · exact Ne.symm (Known.separate (hf j) (hf i) (hdistinct j i hlt))
  have hginj : Function.Injective g := by
    intro i j h
    by_contra hn
    exact hrow_ne i j hn ((hg i).trans (by rw [h, ← hg j]))
  have hgsuffix (i : Fin m) : i ≤ g i := by
    apply hsuffix i (g i)
    rw [← hg i]
    exact (hf i).shape
  have hgid := suffixInjection_eq g hginj hgsuffix
  have hrows (i : Fin m) : rows (f i) = (entry i).rows := by
    simpa only [hgid i] using hg i
  have hfinj : Function.Injective f := by
    intro i j h
    by_contra hn
    exact hrow_ne i j hn (congrArg rows h)
  have hfsurj : Function.Surjective f := by
    intro μ
    obtain ⟨i,hi⟩ := hcover μ
    exact ⟨i, rows_injective ((hrows i).trans hi.symm)⟩
  let e := Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  exact ⟨e,fun i=>⟨hrows i,hf i⟩⟩

/-- Every actual shape has exactly one matching table row;
every such matching pair has its complete actual Known certificate. -/
theorem identification_unique {K : Type} [Field K] {n p m : ℕ}
    (entry : Fin m → Entry) (e : Fin m ≃ Shapes n p)
    (he : ∀ i, rows (e i) = (entry i).rows ∧ Known K (entry i) (e i)) :
    (∀ μ : Shapes n p, ∃! i : Fin m, rows μ = (entry i).rows) ∧
    (∀ i : Fin m, ∃! μ : Shapes n p, rows μ = (entry i).rows) ∧
    (∀ (i : Fin m) (μ : Shapes n p), rows μ = (entry i).rows → Known K (entry i) μ) := by
  refine ⟨?_,?_,?_⟩
  · intro μ
    refine ⟨e.symm μ,?_,?_⟩
    · simpa only [Equiv.apply_symm_apply] using (he (e.symm μ)).1
    · intro j hj
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact rows_injective ((he j).1.trans hj.symm)
  · intro i
    exact ⟨e i,(he i).1,fun μ h=>rows_injective (h.trans (he i).1.symm)⟩
  · intro i μ h
    have hμ : μ=e i := rows_injective (h.trans (he i).1.symm)
    rw [hμ]
    exact (he i).2


end DotLie39
