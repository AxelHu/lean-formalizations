module
public import TriplePrice.RowRelations

/-!
# Weighted inclusion rows on a slice
The exact standard rows generate, over any commutative ring and for
every choice of the slice columns (even with repetition).
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset

variable {R J : Type*} [CommRing R] {n k : ℕ} {D : Set (Finset ℕ)}

def ballot (X : Finset ℕ) : Prop := ∀ m : ℕ, 2 * (X ∩ range m).card ≤ m

theorem too_early (F : RightFamily n D) (Y : J → Finset ℕ) (M : Submodule R (J → R))
    (d : ℕ → R) (hd : ∀ i j, i < j → j < n → d j ∣ d i)
    (X : Finset ℕ) (hx : X ∈ D)
    (ih : ∀ Z ∈ D, budget n Z < budget n X → wtRow Y d Z ∈ M)
    (hy : ∀ j, Y j ⊆ range n) (hk : ∀ j, (Y j).card = k)
    (m : ℕ) (hbad : m < 2 * (X ∩ range m).card) :
    wtRow Y d X ∈ M := by
  let B := X ∩ range m
  let C := X \ range m
  let W := B ∪ ((range n \ range m) \ C)
  have hX := F.bounded X hx
  have hcb : C ∪ B = X := sdiff_union_inter X (range m)
  have hb : B ⊆ W := subset_union_left
  have hc : C ⊆ range n := sdiff_subset.trans hX
  have hw : W ⊆ range n := union_subset (inter_subset_left.trans hX)
    (sdiff_subset.trans sdiff_subset)
  have hdis : Disjoint C W := by
    apply disjoint_left.mpr
    intro i hi hiw
    rcases mem_union.mp hiw with him | him
    · exact (mem_sdiff.mp hi).2 (mem_inter.mp him).2
    · exact (mem_sdiff.mp him).2 hi
  have he : ∀ j, ((Y j \ C) \ W).card < B.card := by
    intro j
    have hs : ((Y j \ C) \ W) ⊆ range m \ B := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      refine mem_sdiff.mpr ⟨?_,fun h => h₂ (hb h)⟩
      by_contra h
      exact h₂ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy j h₃,h⟩,h₄⟩))
    apply lt_of_le_of_lt (card_le_card hs)
    rw [card_sdiff_of_subset (show B ⊆ range m from inter_subset_right), card_range]
    unfold B
    omega
  let b (L : Finset ℕ) :=
    (-1 : ℤ) ^ L.card * ((k - C.card - L.card).choose (B.card - L.card) : ℤ)
  have ht : b B = (-1 : ℤ) ^ B.card := by simp [b]
  have hr : ∀ j, ∑ L ∈ small W B.card, (if C ∪ L ⊆ Y j then b L else 0) = 0 :=
    fun j => slice C W (Y j) B.card k (hk j) hdis (he j)
  unfold wtRow
  refine Eq.mp (congrArg (fun Z => (∏ i ∈ X, d i) • indRow Y Z ∈ M) hcb)
    (eliminate Y M _ C B (small W B.card) b (small_mem.mpr ⟨hb,le_rfl⟩) ht hr ?_)
  intro L hL hne
  obtain ⟨hl,hlc⟩ := small_mem.mp hL
  have hdl := disjoint_of_subset_right hl hdis
  have hdb := disjoint_of_subset_right hb hdis
  apply earlier F Y M d hd X hx ih (C ∪ L) (union_subset hc (hl.trans hw))
  · rw [← hcb, card_union_of_disjoint hdl, card_union_of_disjoint hdb]
    exact Nat.add_le_add_left hlc _
  · intro eq
    rw [← hcb] at eq
    have hh := congrArg (fun Z => Z \ C) eq
    rw [union_sdiff_cancel_left hdl, union_sdiff_cancel_left hdb] at hh
    exact hne hh
  · intro i hi j hj
    obtain ⟨hix,hin⟩ := mem_sdiff.mp hi
    obtain ⟨hjz,hjn⟩ := mem_sdiff.mp hj
    have him : i ∈ range m := by
      by_contra h
      exact hin (mem_union_left _ (mem_sdiff.mpr ⟨hix,h⟩))
    have hjm : j ∉ range m := by
      intro h
      rcases mem_union.mp hjz with h' | h'
      · exact hjn (mem_sdiff.mp h').1
      rcases mem_union.mp (hl h') with h'' | h''
      · exact hjn (mem_inter.mp h'').1
      exact (mem_sdiff.mp (mem_sdiff.mp h'').1).2 h
    exact lt_of_lt_of_le (mem_range.mp him) (le_of_not_gt fun h => hjm (mem_range.mpr h))

def retained (D : Set (Finset ℕ)) (n k : ℕ) : Set (Finset ℕ) :=
  {X | X ∈ D ∧ X.card ≤ k ∧ X.card ≤ n-k ∧ ballot X}

theorem weighted_span (F : RightFamily n D) (Y : J → Finset ℕ)
    (hy : ∀ j, Y j ⊆ range n) (hk : ∀ j, (Y j).card = k)
    (d : ℕ → R) (hd : ∀ i j, i < j → j < n → d j ∣ d i) :
    Submodule.span R (wtRow Y d '' D) =
      Submodule.span R (wtRow Y d '' retained D n k) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono fun _ h => h.1))
  rintro _ ⟨X,hx,rfl⟩
  let M := Submodule.span R (wtRow Y d '' retained D n k)
  change wtRow Y d X ∈ M
  suffices h : ∀ b, ∀ Z ∈ D, budget n Z = b → wtRow Y d Z ∈ M from h _ X hx rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b hb =>
    intro Z hz he
    have ih : ∀ A ∈ D, budget n A < budget n Z → wtRow Y d A ∈ M :=
      fun A ha hl => hb _ (hl.trans_eq he) A ha rfl
    by_cases hc : Z.card ≤ k
    · by_cases hs : Z.card ≤ n-k
      · by_cases hu : ballot Z
        · exact Submodule.subset_span ⟨Z,⟨hz,hc,hs,hu⟩,rfl⟩
        · unfold ballot at hu
          obtain ⟨m,hm⟩ := not_forall.mp hu
          exact too_early F Y M d hd Z hz ih hy hk m (not_le.mp hm)
      · exact too_large F Y M d hd Z hz ih hy (fun j => by rw [hk]; omega)
    · have h0 : indRow (R := R) Y Z = 0 := by
        funext j
        have hn : ¬ Z ⊆ Y j := fun h => hc ((card_le_card h).trans_eq (hk j))
        exact ite_eq_right hn
      rw [wtRow, h0, smul_zero]
      exact M.zero_mem

theorem binary_span (F : RightFamily n D) (Y : J → Finset ℕ)
    (hy : ∀ j, Y j ⊆ range n) (hk : ∀ j, (Y j).card = k)
    (c : ℕ → R) (hd : ∀ i j, i < j → j < n → c j - 1 ∣ c i - 1) :
    Rows.generated (fun i j => if i ∈ Y j then c i else 1) D =
      Submodule.span R (wtRow Y (fun i => c i - 1) '' retained D n k) := by
  rw [Rows.binary_rows Y c D F.down, ← weighted_span F Y hy hk _ hd]
  have hr : Rows.inclusion Y c = wtRow Y (fun i => c i - 1) := by
    funext X j
    by_cases h : X ⊆ Y j <;> simp [Rows.inclusion, wtRow, indRow, h]
  rw [hr]

end TriplePrice.Bier
