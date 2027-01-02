module
public import TriplePrice.RightMove

/-!
# Eliminating the distinguished row of a relation
The column set can be arbitrary. The incidence identity is proved over
the integers, then specialized to any commutative ring.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Bier
open Finset

variable {R J : Type*} [CommRing R] {n : ℕ} {D : Set (Finset ℕ)}

def indRow (Y : J → Finset ℕ) (X : Finset ℕ) : J → R :=
  fun j => if X ⊆ Y j then 1 else 0

def wtRow (Y : J → Finset ℕ) (d : ℕ → R) (X : Finset ℕ) : J → R :=
  (∏ i ∈ X, d i) • indRow Y X

theorem eliminate (Y : J → Finset ℕ) (M : Submodule R (J → R)) (z : R)
    (C B : Finset ℕ) (E : Finset (Finset ℕ)) (b : Finset ℕ → ℤ)
    (hb : B ∈ E) (ht : b B = (-1 : ℤ) ^ B.card)
    (hr : ∀ j, ∑ L ∈ E, (if C ∪ L ⊆ Y j then b L else 0) = 0)
    (ho : ∀ L ∈ E, L ≠ B → z • indRow Y (C ∪ L) ∈ M) :
    z • indRow Y (C ∪ B) ∈ M := by
  let f (L : Finset ℕ) : J → R := (b L : R) • z • indRow Y (C ∪ L)
  have hf : ∑ L ∈ E, f L = 0 := by
    funext j
    have hj := congrArg (fun x : ℤ => (x : R) * z) (hr j)
    simp only [Int.cast_sum, Int.cast_zero, zero_mul, Finset.sum_mul] at hj
    rw [Finset.sum_apply, Pi.zero_apply]
    refine Eq.trans (sum_congr rfl ?_) hj
    intro L _
    by_cases h : C ∪ L ⊆ Y j <;> simp [f, indRow, h]
  have hs : ∑ L ∈ E.erase B, f L ∈ M := by
    apply M.sum_mem
    intro L hL
    obtain ⟨hn,h⟩ := mem_erase.mp hL
    exact M.smul_mem _ (ho L h hn)
  have hp : f B ∈ M := by
    have h := M.sub_mem (show (∑ L ∈ E, f L) ∈ M by rw [hf]; exact M.zero_mem) hs
    rwa [← add_sum_erase _ _ hb, add_sub_cancel_right] at h
  have hu : IsUnit (b B : R) := by
    rw [ht, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact IsUnit.pow _ (IsUnit.neg isUnit_one)
  obtain ⟨u,hu⟩ := hu
  have hv := M.smul_mem (↑u⁻¹ : R) hp
  unfold f at hv
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at hv

theorem complement (X Y : Finset ℕ) (h : (X ∩ Y).Nonempty) :
    ∑ L ∈ X.powerset, (if ∅ ∪ L ⊆ Y then (-1 : ℤ) ^ L.card else 0) = 0 := by
  have he : X.powerset.filter (fun L => L ⊆ Y) = (X ∩ Y).powerset := by
    ext L
    rw [mem_filter, mem_powerset, mem_powerset]
    exact ⟨fun p => subset_inter p.1 p.2,
      fun hl => ⟨hl.trans inter_subset_left, hl.trans inter_subset_right⟩⟩
  simp only [empty_union]
  rw [← sum_filter, he]
  exact sum_powerset_neg_one_pow_card_of_nonempty h

theorem earlier (F : RightFamily n D) (Y : J → Finset ℕ) (M : Submodule R (J → R))
    (d : ℕ → R) (hd : ∀ i j, i < j → j < n → d j ∣ d i)
    (X : Finset ℕ) (hx : X ∈ D)
    (ih : ∀ Z ∈ D, budget n Z < budget n X → wtRow Y d Z ∈ M)
    (Z : Finset ℕ) (hz : Z ⊆ range n) (he : Z.card ≤ X.card) (hne : Z ≠ X)
    (hl : ∀ i ∈ X \ Z, ∀ j ∈ Z \ X, i < j) :
    (∏ i ∈ X, d i) • indRow Y Z ∈ M := by
  obtain ⟨hz',⟨r,hr⟩,hb⟩ := right_reduction F d hd X Z hx hz he hne hl
  rw [hr, mul_comm, ← smul_smul]
  exact M.smul_mem _ (ih Z hz' hb)

theorem too_large (F : RightFamily n D) (Y : J → Finset ℕ) (M : Submodule R (J → R))
    (d : ℕ → R) (hd : ∀ i j, i < j → j < n → d j ∣ d i)
    (X : Finset ℕ) (hx : X ∈ D)
    (ih : ∀ Z ∈ D, budget n Z < budget n X → wtRow Y d Z ∈ M)
    (hy : ∀ j, Y j ⊆ range n) (hlarge : ∀ j, n < X.card + (Y j).card) :
    wtRow Y d X ∈ M := by
  have h : ∀ j, (X ∩ Y j).Nonempty := by
    intro j
    apply not_disjoint_iff_nonempty_inter.mp
    intro h0
    have hc := card_le_card (union_subset (F.bounded _ hx) (hy j))
    rw [card_union_of_disjoint h0, card_range] at hc
    exact (not_le.mpr (hlarge j)) hc
  have ho : ∀ L ∈ X.powerset, L ≠ X → (∏ i ∈ X, d i) • indRow Y (∅ ∪ L) ∈ M := by
    intro L hL hn
    rw [empty_union]
    have hs := mem_powerset.mp hL
    apply earlier F Y M d hd X hx ih L (hs.trans (F.bounded _ hx)) (card_le_card hs) hn
    intro _ _ j hj
    exact False.elim ((mem_sdiff.mp hj).2 (hs (mem_sdiff.mp hj).1))
  simpa only [empty_union, wtRow] using eliminate Y M (∏ i ∈ X, d i) ∅ X X.powerset
    (fun L => (-1 : ℤ) ^ L.card) (mem_powerset.mpr (Subset.refl _)) rfl
    (fun j => complement X (Y j) (h j)) ho

end TriplePrice.Bier
