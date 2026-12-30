module
public import CommutingLifts.LieProportionsColumns

/-!
# The dimension of the natural summand cut out by separated columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module Split

variable {K A ι : Type} [Field K] {n : ℕ} [Fintype ι]
    {d b s : ι → Regular K n}

theorem place_zero (K A : Type) [Field K] (n : ℕ) : place A (0 : Regular K n) = 0 := by
  apply tensor_ext
  intro w
  rw [on_word, map_zero]
  rfl

theorem place_sum (A : Type) (v : ι → Regular K n) :
    place A (∑ i, v i) = ∑ i, place A (v i) := by
  apply tensor_ext
  intro w
  rw [on_word, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => (on_word _ _).symm

abbrev Pieces (A : Type) (d : ι → Regular K n) := (i : ι) → (place A (d i)).range

def combine (A : Type) (d b : ι → Regular K n) : Pieces A d →ₗ[K] Tensors K A n :=
  ∑ i, (place A (b i)).comp ((place A (d i)).range.subtype.comp (LinearMap.proj i))

theorem combine_apply (x : Pieces A d) :
    combine A d b x = ∑ i, place A (b i) (x i).val := by
  rw [combine, LinearMap.sum_apply]
  rfl

theorem extract_piece (h : Dual d b s) (hl : ∀ i, d i * b i = b i)
    (x : Pieces A d) (j : ι) :
    place A (s j) (combine A d b x) = (x j).val := by
  rw [combine_apply, map_sum, sum_eq_single_of_mem j (mem_univ _)]
  · have he := (place_mul A (b j) (s j)).symm.trans
      (congrArg (place A) ((h j j).trans (ite_eq_left rfl)))
    exact (DFunLike.congr_fun he (x j).val).trans
      ((fixed_range A (h.idem hl j)).mp (x j).property)
  · intro i _ hi
    have he := (place_mul A (b i) (s j)).symm.trans
      (congrArg (place A) ((h i j).trans (ite_eq_right hi)))
    rw [place_zero] at he
    exact DFunLike.congr_fun he (x i).val

theorem combine_injective (A : Type) (h : Dual d b s) (hl : ∀ i, d i * b i = b i) :
    Function.Injective (combine A d b) := by
  intro x y he
  funext i
  exact Subtype.ext (by rw [← extract_piece h hl x i, ← extract_piece h hl y i, he])

theorem combine_range (A : Type) (h : Dual d b s) (hl : ∀ i, d i * b i = b i) :
    (combine A d b).range = (place A (projector s b)).range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine ⟨combine A d b x, ?_⟩
    rw [combine_apply, map_sum]
    apply sum_congr rfl
    intro i _
    exact DFunLike.congr_fun ((place_mul A (b i) (projector s b)).symm.trans
      (congrArg (place A) (h.fixes hl i))) (x i).val
  · rintro _ ⟨x,rfl⟩
    let y : Pieces A d := fun i => ⟨_, LinearMap.mem_range_self (place A (d i)) (place A (s i) x)⟩
    refine ⟨y, ?_⟩
    rw [combine_apply, projector, place_sum, LinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    have he := (place_mul A (d i) (b i)).symm.trans (congrArg (place A) (hl i))
    rw [place_mul]
    exact DFunLike.congr_fun he (place A (s i) x)

theorem combine_rank (A : Type) [Fintype A] (h : Dual d b s) (hl : ∀ i, d i * b i = b i) :
    tensorRank A (projector s b) = ∑ i, tensorRank A (d i) := by
  unfold tensorRank
  rw [← combine_range A h hl, LinearMap.finrank_range_of_inj (combine_injective A h hl)]
  have : ∀ i, Module.Free K (place A (d i)).range := fun i =>
    Module.Free.of_divisionRing K (place A (d i)).range
  exact finrank_pi_fintype K

theorem constructed_le (A : Type) [Fintype A] {a e : Regular K n} (h : Cover a e)
    (hl : ∀ i, d i * b i = b i) (hm : ∀ i, b i ∈ principal a) (hr : Separates d b) :
    (∑ i, tensorRank A (d i)) ≤ tensorRank A e := by
  obtain ⟨s,hs⟩ := dual_exists hr
  obtain ⟨hi,hi'⟩ := hs.assembled hl hm
  rw [← combine_rank A hs hl]
  exact dominates A h hi' hi

end Place

end LieProportions

end
end CommutingLifts
