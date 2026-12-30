module
public import CommutingLifts.LieProportionsDistinct
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Collision counting and rank bounds, without a lower bound on the alphabet size
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module

abbrev Bad (A : Type) (n : ℕ) := {w : Fin n → A // ¬Function.Injective w}
abbrev Slots (n : ℕ) := Σ j : Fin n, ↥(Iio j)
abbrev Others {n : ℕ} (j : Fin n) := ↥(univ.erase j)

variable {A K : Type} [Field K] {n : ℕ}

theorem slots_card (n : ℕ) : Fintype.card (Slots n) = n.choose 2 := by
  unfold Slots
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Fin.card_Iio]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans
    ((sum_range_id n).trans (Nat.choose_two_right n).symm)

theorem others_card (j : Fin n) : Fintype.card (Others j) = n - 1 := by
  unfold Others
  rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem collision (w : Bad A n) : ∃ b : Slots n, w.val b.1 = w.val b.2.val := by
  have h := w.property
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨⟨j, i, mem_Iio.mpr h⟩, he.symm⟩
  · exact ⟨⟨i, j, mem_Iio.mpr h⟩, he⟩

variable [Fintype A]

/-- Delete the larger member of a chosen colliding pair. This gives an
injection into a disjoint union, including when the source is empty. -/
theorem bad_le (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (Bad A n) ≤ n.choose 2 * Fintype.card A ^ (n-1) := by
  choose b hb using fun w : Bad A n => collision w
  let f (w : Bad A n) : Σ s : Slots n, Others s.1 → A := ⟨b w, fun i => w.val i.val⟩
  have hf : Function.Injective f := by
    intro w v h
    have hs : b w = b v := congrArg Sigma.fst h
    have hv := hb v
    rw [← hs] at hv
    have hh : (fun i : Others (b w).1 => w.val i.val) = (fun i => v.val i.val) := by
      change Sigma.mk (b w) (fun i : Others (b w).1 => w.val i.val) =
        (⟨b v, fun i => v.val i.val⟩ : Σ s : Slots n, Others s.1 → A) at h
      rw [← hs] at h
      exact eq_of_heq (Sigma.mk.inj h).2
    have ht (k : Fin n) (hk : k ≠ (b w).1) : w.val k = v.val k :=
      congrFun hh ⟨k, mem_erase.mpr ⟨hk, mem_univ _⟩⟩
    apply Subtype.ext
    funext k
    by_cases hk : k = (b w).1
    · rw [hk, hb, hv]
      exact ht _ (mem_Iio.mp (b w).2.property).ne
    · exact ht k hk
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, others_card, sum_const, card_univ, smul_eq_mul, slots_card, le_refl]

def withCollisions (A : Type) [Fintype A] (a : Regular K n) :
    ((place A a).comp (assemble A)).range × (Bad A n →₀ K) →ₗ[K] Tensors K A n :=
  LinearMap.coprod ((place A a).comp (assemble A)).range.subtype
    (Finsupp.linearCombination K (fun w : Bad A n => place A a (basisWord K w.val)))

theorem range_le (A : Type) [Fintype A] (a : Regular K n) :
    (place A a).range ≤ (withCollisions A a).range := by
  rintro y ⟨x, rfl⟩
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single w r =>
    have h : Finsupp.single w r = r • basisWord K w := by
      rw [basisWord, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    apply Submodule.smul_mem
    by_cases hw : Function.Injective w
    · obtain ⟨S, g, rfl⟩ := list_covers hw
      let t : Supports A n → Regular K n := fun T => if T = S then MonoidAlgebra.of K _ g else 0
      have ht : assemble A t = basisWord K (listOf S ∘ g) := by
        rw [assemble_apply, sum_eq_single_of_mem S (mem_univ _)]
        · simp only [t, ite_true, sub_perm]
        · intro T _ hT
          rw [show t T = 0 from ite_eq_right hT, map_zero]
      refine ⟨(⟨_, LinearMap.mem_range_self ((place A a).comp (assemble A)) t⟩, 0), ?_⟩
      rw [withCollisions, LinearMap.coprod_apply, map_zero, add_zero]
      change place A a (assemble A t) = _
      rw [ht]
    · refine ⟨(0, Finsupp.single ⟨w,hw⟩ 1), ?_⟩
      rw [withCollisions, LinearMap.coprod_apply, map_zero, zero_add, Finsupp.linearCombination_single,
        one_smul]

theorem tensor_rank_bounds (A : Type) [Fintype A] (a : Regular K n) :
    let d := Fintype.card A
    d.choose n * labelledRank a ≤ tensorRank A a ∧
    tensorRank A a ≤ d.choose n * labelledRank a + n.choose 2 * d ^ (n-1) := by
  dsimp only [tensorRank]
  rw [← distinct_rank A a]
  refine ⟨Submodule.finrank_mono (LinearMap.range_comp_le_range _ _),
    (Submodule.finrank_mono (range_le A a)).trans ((LinearMap.finrank_range_le _).trans ?_)⟩
  have : Module.Free K ((place A a).comp (assemble A)).range :=
    Module.Free.of_divisionRing K ((place A a).comp (assemble A)).range
  rw [finrank_prod, finrank_finsupp_self]
  exact Nat.add_le_add_left (bad_le A n) _

end Place

end LieProportions

end
end CommutingLifts
