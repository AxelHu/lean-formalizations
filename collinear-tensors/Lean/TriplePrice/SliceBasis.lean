module
public import TriplePrice.BallotCount
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The integral basis on a whole slice
Apply the generation theorem with all weights one. Before straightening,
the rows of degree k are all the coordinate vectors. Thus counting
the retained rows proves the basis theorem over a commutative ring.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset

abbrev columns (n k : ℕ) := (range n).powersetCard k
abbrev Col (n k : ℕ) := ↥(columns n k)
abbrev Std (n k : ℕ) := ↥(standard n k)
def read (n k : ℕ) (j : Col n k) : Finset ℕ := j.val

variable {R : Type*} [CommRing R] {n k : ℕ}

theorem full_family (n : ℕ) : RightFamily n {X | X ⊆ range n} where
  bounded _ h := h
  down _ h _ h' := h'.trans h
  move _ _ _ _ hj h :=
    insert_subset (mem_range.mpr hj) ((subset_insert _ _).trans h)

theorem col_sub (j : Col n k) : read n k j ⊆ range n :=
  (mem_powersetCard.mp j.property).1

theorem col_card (j : Col n k) : (read n k j).card = k :=
  (mem_powersetCard.mp j.property).2

theorem unit_row (x y : Col n k) :
    read n k x ⊆ read n k y ↔ x = y := by
  refine ⟨fun hs => ?_, by rintro rfl; exact Subset.refl _⟩
  exact Subtype.ext (eq_of_subset_of_card_le hs ((col_card y).trans (col_card x).symm).le)

theorem standard_span (R : Type*) [CommRing R] (n k : ℕ) :
    ⊤ ≤ Submodule.span R (Set.range fun S : Std n k =>
      indRow (R := R) (read n k) S.val) := by
  let d : ℕ → R := fun _ => 1
  have hw : wtRow (read n k) d = indRow (R := R) (read n k) := by
    funext X
    simp [wtRow, d]
  have hh := weighted_span (full_family n) (read n k) col_sub col_card d
    (fun _ _ _ _ => dvd_refl _)
  rw [hw] at hh
  have he : Set.range (fun S : Std n k => indRow (R := R) (read n k) S.val) =
      indRow (read n k) '' retained {X | X ⊆ range n} n k := by
    ext v
    constructor
    · rintro ⟨S,rfl⟩
      exact ⟨S.val,mem_standard.mp S.property,rfl⟩
    · rintro ⟨S,hS,rfl⟩
      exact ⟨⟨S,mem_standard.mpr hS⟩,rfl⟩
  rw [he, ← hh]
  intro v _
  have hv : (∑ j : Col n k, v j • indRow (R := R) (read n k) (read n k j)) = v := by
    funext t
    simp [Finset.sum_apply, indRow, unit_row]
  rw [← hv]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨read n k j,col_sub j,rfl⟩

variable [Nontrivial R]

theorem standard_size (R : Type*) [CommRing R] [Nontrivial R] (h : k ≤ n) :
    Fintype.card (Std n k) = Module.finrank R (Col n k → R) := by
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, standard_count n k h]
  exact (show (columns n k).card = n.choose k from by
    rw [columns, card_powersetCard, card_range]).symm

def sliceBasis (R : Type*) [CommRing R] [Nontrivial R] (h : k ≤ n) :
    Module.Basis (Std n k) R (Col n k → R) :=
  basisOfTopLeSpanOfCardEqFinrank _ (standard_span R n k) (standard_size R h)

theorem sliceBasis_row (h : k ≤ n) (S : Std n k) :
    sliceBasis R h S = indRow (read n k) S.val := by
  rw [sliceBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

theorem diagonal_row (h : k ≤ n) (d : ℕ → R) (S T : Std n k) :
    (sliceBasis R h).equivFun (wtRow (read n k) d S.val) T =
      if S = T then (∏ i ∈ S.val, d i) else 0 := by
  rw [wtRow, ← sliceBasis_row h S, map_smul, Pi.smul_apply,
    Module.Basis.equivFun_self, smul_eq_mul]
  split <;> simp

def axis (n k : ℕ) (d : ℕ → R) (S : Std n k) : Std n k → R :=
  fun T => if S = T then (∏ i ∈ S.val, d i) else 0

theorem diagonal_module (h : k ≤ n) {D : Set (Finset ℕ)} (F : RightFamily n D)
    (c : ℕ → R) (hd : ∀ i j, i < j → j < n → c j - 1 ∣ c i - 1) :
    Submodule.map (sliceBasis R h).equivFun.toLinearMap
      (Rows.generated (fun i j => if i ∈ read n k j then c i else 1) D) =
      Submodule.span R (axis n k (fun i => c i - 1) '' {S : Std n k | S.val ∈ D}) := by
  rw [binary_span F _ col_sub col_card c hd, Submodule.map_span, Set.image_image]
  congr 1
  ext v
  constructor
  · rintro ⟨X,⟨hx,hc,hs,hb⟩,rfl⟩
    let S : Std n k := ⟨X,mem_standard.mpr ⟨F.bounded X hx,hc,hs,hb⟩⟩
    refine ⟨S,hx,?_⟩
    funext T
    exact (diagonal_row h (fun i => c i - 1) S T).symm
  · rintro ⟨S,hS,rfl⟩
    exact ⟨S.val,⟨hS,(mem_standard.mp S.property).2⟩,
      funext fun T => diagonal_row h (fun i => c i - 1) S T⟩

end TriplePrice.Bier
