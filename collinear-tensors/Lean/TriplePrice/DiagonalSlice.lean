module
public import TriplePrice.TriangularRows

/-!
# Diagonalizing binary tables on a slice
The column isomorphism is the same for all weights and row families.
The row change is an automorphism of the free coefficient module, even
when some or all of the differences are zero divisors.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset
open scoped Classical

variable {R J : Type*} [CommRing R] {n k : ℕ} {D : Finset (Finset ℕ)}

theorem translate_rows (F : RightFamily n (↑D : Set (Finset ℕ))) (f : ℕ → J → R)
    (b : ℕ → R) :
    EquivalentRows R (fun X : ↥D => Rows.row f X.val)
      (fun X : ↥D => Rows.row (fun i j => f i j + b i) X.val) := by
  apply triangular_change _ _ (fun X => X.val.card)
  intro X
  rw [Rows.translate_row, ← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl X.val)),
    show X.val \ X.val = ∅ by simp, prod_empty, one_smul, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro L hL
  obtain ⟨hn,hp⟩ := mem_erase.mp hL
  have hs := mem_powerset.mp hp
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨L,F.down _ X.property L hs⟩,
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩),rfl⟩

def table (Y : J → Finset ℕ) (c : ℕ → R) (X : Finset ℕ) (j : J) :=
  ∏ i ∈ X ∩ Y j, c i

theorem finite_difference (F : RightFamily n (↑D : Set (Finset ℕ))) (Y : J → Finset ℕ)
    (c : ℕ → R) :
    EquivalentRows R (fun X : ↥D => table Y c X.val)
      (fun X : ↥D => wtRow Y (fun i => c i - 1) X.val) := by
  let f (i : ℕ) (j : J) := if i ∈ Y j then c i else 1
  have hl : Rows.row f = table Y c := by
    funext X j
    exact prod_ite_mem X (Y j) c
  have hr : Rows.row (fun i j => f i j + (-1)) = wtRow Y (fun i => c i - 1) := by
    funext X j
    simp only [Rows.row, wtRow, indRow, Pi.smul_apply, smul_eq_mul]
    by_cases hx : X ⊆ Y j
    · rw [ite_eq_left hx, mul_one]
      exact prod_congr rfl (fun i hi => by simp [f,hx hi,sub_eq_add_neg])
    · rw [ite_eq_right hx, mul_zero]
      obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hx
      exact prod_eq_zero hi (by simp [f,hj])
  have h := translate_rows F f (fun _ => -1)
  rwa [hr,hl] at h

theorem clear_rows (F : RightFamily n (↑D : Set (Finset ℕ))) (Y : J → Finset ℕ)
    (hy : ∀ j, Y j ⊆ range n) (hk : ∀ j, (Y j).card = k)
    (d : ℕ → R) (hd : ∀ i j, i < j → j < n → d j ∣ d i) :
    EquivalentRows R (fun X : ↥D => wtRow Y d X.val)
      (fun X : ↥D => if X.val ∈ standard n k then wtRow Y d X.val else 0) := by
  apply triangular_change _ _ (fun X => if X.val ∈ standard n k then 0 else 1)
  intro X
  by_cases hx : X.val ∈ standard n k
  · rw [ite_eq_left hx, ite_eq_left hx, sub_self]
    exact Submodule.zero_mem _
  rw [ite_eq_right hx, ite_eq_right hx, zero_sub]
  apply Submodule.neg_mem
  have hw : wtRow Y d X.val ∈ Submodule.span R (wtRow Y d '' retained ↑D n k) := by
    rw [← weighted_span F Y hy hk d hd]
    exact Submodule.subset_span ⟨X.val,X.property,rfl⟩
  refine Submodule.span_mono ?_ hw
  rintro _ ⟨Z,⟨hz,hs⟩,rfl⟩
  have hh := mem_standard.mpr ⟨F.bounded Z hz,hs⟩
  exact ⟨⟨Z,hz⟩,show (if Z ∈ standard n k then 0 else 1 : ℕ) < 1 from by simp [hh],rfl⟩

/-- An actual pair of invertible changes for the rectangular matrix.
The selected rows match the standard columns by equality of subsets. -/
theorem diagonalize [Nontrivial R] (h : k ≤ n)
    (F : RightFamily n (↑D : Set (Finset ℕ))) (c : ℕ → R)
    (hd : ∀ i j, i < j → j < n → c j - 1 ∣ c i - 1) :
    ∃ e : (↥D →₀ R) ≃ₗ[R] (↥D →₀ R), ∀ (X : ↥D) (T : Std n k),
      (sliceBasis R h).equivFun
        (Finsupp.linearCombination R (fun S : ↥D => table (read n k) c S.val)
         (e (Finsupp.single X 1))) T =
           if X.val = T.val then ∏ i ∈ X.val, (c i - 1) else 0 := by
  obtain ⟨e,he⟩ := (finite_difference F (read n k) c).trans
    (clear_rows F (read n k) col_sub col_card (fun i => c i - 1) hd)
  refine ⟨e,?_⟩
  intro X T
  rw [he, Finsupp.linearCombination_single, one_smul]
  by_cases hx : X.val ∈ standard n k
  · rw [ite_eq_left hx]
    let S : Std n k := ⟨X.val,hx⟩
    have hh : S = T ↔ X.val = T.val := ⟨fun hst => congrArg Subtype.val hst, fun eq => by apply Subtype.ext; exact eq⟩
    simpa only [hh] using diagonal_row h (fun i => c i - 1) S T
  · have hn : X.val ≠ T.val := fun e => hx (e.symm ▸ T.property)
    rw [ite_eq_right hx, map_zero, Pi.zero_apply, ite_eq_right hn]

end TriplePrice.Bier
