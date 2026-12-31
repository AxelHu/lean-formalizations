import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import PivotQueries
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi

/-! ### SharpLinear -/

/-! The rank law for any finite family of real columns. Adapted from the
earlier probe calculation in ColumnRanks. -/

noncomputable section
namespace SharpProbe.Columns
open Finset Submodule Module

variable {ι : Type} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
   (v : ι → V)

def space (S : Finset ι) := span ℝ (v '' (S : Set ι))
def rk (S : Finset ι) := finrank ℝ (space v S)

omit [FiniteDimensional ℝ V] in
theorem mono_space {S T : Finset ι} (h : S ⊆ T) : space v S ≤ space v T :=
  span_mono (Set.image_mono (Finset.coe_subset.mpr h))

theorem mono {S T : Finset ι} (h : S ⊆ T) : rk v S ≤ rk v T :=
  Submodule.finrank_mono (mono_space v h)

omit [FiniteDimensional ℝ V] in
theorem rank_bound (S : Finset ι) : rk v S ≤ S.card := by
  classical
  unfold rk space
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card (R := ℝ) _).trans card_image_le

variable [DecidableEq ι]

theorem rank_union (S T : Finset ι) : rk v (S ∪ T) ≤ rk v S + rk v T := by
  have eq : space v (S ∪ T) = space v S ⊔ space v T := by
    rw [space, coe_union, Set.image_union, span_union]; rfl
  unfold rk
  rw [eq, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

omit [FiniteDimensional ℝ V] in
theorem insert_space {S T : Finset ι} (e : space v S = space v T) (x : ι) :
    space v (insert x S) = space v (insert x T) := by
  unfold space at *
  rw [coe_insert, coe_insert, Set.image_insert_eq, Set.image_insert_eq,
    span_insert, span_insert, e]

theorem linear_rank : RankLaw (rk v) := by
  refine ⟨rank_bound v, fun _ _ h => mono v h, rank_union v, ?_⟩
  intro S T h he a
  have e := Submodule.eq_of_le_of_finrank_le (mono_space v h) (le_of_eq he.symm)
  unfold rk
  rw [insert_space v e a]

end SharpProbe.Columns
end

/-! ### SharpRows -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Simultaneous linear compression. Each new row reduces by one the
dimension that still needs to be separated in every nonzero subspace. -/

open Finset Submodule Module
variable {U V : Type} [AddCommGroup U] [Module ℝ U]

theorem avoid (T : Finset U) (ht : ∀ v ∈ T, v ≠ 0) :
    ∃ f : U →ₗ[ℝ] ℝ, ∀ v ∈ T, f v ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨f, hf⟩ := ih (fun v hv => ht v (mem_insert_of_mem hv))
    have ha : a ∉ (⊥ : Submodule ℝ U) := by simpa using ht a (mem_insert_self _ _)
    obtain ⟨g, hg, _⟩ := exists_le_ker_of_notMem ha
    letI : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
    obtain ⟨t, h⟩ := ((insert a T).image (fun v => -(f v) / g v)).exists_notMem
    refine ⟨f + t • g, ?_⟩
    intro v hv hzero
    change f v + t * g v = 0 at hzero
    by_cases hgv : g v = 0
    · rw [hgv, mul_zero, add_zero] at hzero
      rcases mem_insert.mp hv with rfl | hT
      · exact hg hgv
      · exact hf v hT hzero
    apply h
    exact mem_image.mpr ⟨v, hv, (div_eq_iff hgv).mpr (by linarith)⟩

variable [Fintype V]

theorem row (P : V → Submodule ℝ U) :
    ∃ f : U →ₗ[ℝ] ℝ, ∀ i, P i ≠ ⊥ → ¬ P i ≤ LinearMap.ker f := by
  let I := {i : V // P i ≠ ⊥}
  have aux (i : I) : ∃ v ∈ P i.val, v ≠ 0 := exists_mem_ne_zero_of_ne_bot i.property
  choose v hv hn using aux
  obtain ⟨f, hf⟩ := avoid (univ.image v) (by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact hn i)
  refine ⟨f, ?_⟩
  intro i hi h
  exact hf (v ⟨i, hi⟩) (mem_image_of_mem _ (mem_univ _)) (h (hv ⟨i, hi⟩))

variable [FiniteDimensional ℝ U]

theorem rows (k : ℕ) (P : V → Submodule ℝ U) (hp : ∀ i, finrank ℝ (P i) ≤ k) :
    ∃ f : Fin k → U →ₗ[ℝ] ℝ, ∀ i x, x ∈ P i → (∀ j, f j x = 0) → x = 0 := by
  induction k generalizing P with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro i x hx _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hp i))] at hx
    exact hx
  | succ k ih =>
    obtain ⟨g, hg⟩ := row P
    let Q := fun i => P i ⊓ LinearMap.ker g
    have hh (i : V) : finrank ℝ (Q i) ≤ k := by
      by_contra! hn
      have h₁ : finrank ℝ (P i) ≤ finrank ℝ (Q i) := (hp i).trans hn
      have h₂ : Q i = P i := eq_of_le_of_finrank_le inf_le_left h₁
      have ht : P i ≠ ⊥ := by
        intro he
        have hz := Submodule.finrank_eq_zero.mpr (h₂.trans he)
        omega
      exact hg i ht (h₂ ▸ (show Q i ≤ g.ker from inf_le_right))
    obtain ⟨f, hf⟩ := ih Q hh
    refine ⟨Fin.cons g f, ?_⟩
    intro i x hx he
    apply hf i x ⟨hx, ?_⟩
    · intro j
      simpa only [Fin.cons_succ] using he j.succ
    · exact LinearMap.mem_ker.mpr (by simpa only [Fin.cons_zero] using he 0)

theorem compress (k : ℕ) (P : V → Submodule ℝ U) (hp : ∀ i, finrank ℝ (P i) ≤ k) :
    ∃ L : U →ₗ[ℝ] (Fin k → ℝ), ∀ i, Set.InjOn L (P i) := by
  obtain ⟨f, h⟩ := rows k P hp
  refine ⟨LinearMap.pi f, ?_⟩
  intro i x hx y hy he
  apply sub_eq_zero.mp
  apply h i _ ((P i).sub_mem hx hy)
  intro j
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun he j)

end SharpProbe
end

/-! ### SharpIndependent -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The exceptional dependence is the sum of the directions in E.
A compression must preserve all the other small independent sets. -/

open Finset Module Submodule
variable {U V : Type} [AddCommGroup U] [Module ℝ U]

def Strong (v : V → U) (S : Finset V) : Prop :=
  LinearIndependent ℝ (fun i : S => v i.val)

theorem strong_free (v : V → U) (S : Finset V) :
    Strong v S ↔ Free (Columns.rk v) S := by
  unfold Strong Free Columns.rk Columns.space
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Set.image_eq_range]
  exact eq_comm

theorem strong_small {k : ℕ} {v : V → (Fin k → ℝ)} {S : Finset V}
    (h : Strong v S) : S.card ≤ k := by
  simpa only [Fintype.card_coe, finrank_pi, Fintype.card_fin] using
    LinearIndependent.fintype_card_le_finrank h

theorem sum_dependent {v : V → U} {E : Finset V} (he : E.Nonempty)
    (h : ∑ i ∈ E, v i = 0) : ¬ Strong v E := by
  intro hi
  obtain ⟨a, ha⟩ := he
  have hzero : ∑ i : E, (1 : ℝ) • v i.val = 0 := by
    simp only [one_smul]
    rw [← sum_subtype E (fun _ => Iff.rfl) v]
    exact h
  have hbad := Fintype.linearIndependent_iff.mp hi (fun _ => 1) hzero ⟨a, ha⟩
  exact one_ne_zero hbad

variable [Fintype V] [FiniteDimensional ℝ U]

theorem compress_strong (k : ℕ) (v : V → U) :
    ∃ L : U →ₗ[ℝ] (Fin k → ℝ), ∀ S : Finset V, S.card ≤ k → Strong v S → Strong (L ∘ v) S := by
  let I := {S : Finset V // S.card ≤ k}
  let P := fun S : I => Columns.space v S.val
  obtain ⟨L, hL⟩ := compress k P (fun S => (Columns.rank_bound v S.val).trans S.property)
  refine ⟨L, ?_⟩
  intro S hS h
  have hi : Set.InjOn L (Columns.space v S) := hL ⟨S, hS⟩
  unfold Columns.space at hi
  rw [Set.image_eq_range] at hi
  exact LinearIndependent.map_injOn h L hi

end SharpProbe
end

/-! ### SharpKernel -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Killing the sum over E leaves every set that does not contain
all of E independent, before the final linear compression. -/

open Finset Submodule
variable {V U : Type} [AddCommGroup U] [Module ℝ U] {v : V → U} {S E : Finset V}

theorem strong_of_independent (hv : LinearIndependent ℝ v) (S : Finset V) : Strong v S :=
  hv.comp _ (show Function.Injective (fun a : S => a.val) from Subtype.val_injective)

theorem sum_outside (hv : LinearIndependent ℝ v) (h : ¬ E ⊆ S) :
    ∑ a ∈ E, v a ∉ span ℝ (v '' (S : Set V)) := by
  obtain ⟨x, hx, hs⟩ := Finset.not_subset.mp h
  intro he
  let M := span ℝ (v '' ({x}ᶜ : Set V))
  have hw : (S : Set V) ⊆ {x}ᶜ := by
    intro a ha
    change a ≠ x
    rintro rfl
    exact hs ha
  have h₁ : ∑ a ∈ E, v a ∈ M := span_mono (Set.image_mono hw) he
  have h₂ : ∑ a ∈ E.erase x, v a ∈ M := by
    apply M.sum_mem
    intro i hi
    exact subset_span (Set.mem_image_of_mem v (mem_erase.mp hi).1)
  have h₃ := M.sub_mem h₁ h₂
  rw [← sum_erase_add E v hx, add_sub_cancel_left] at h₃
  exact hv.notMem_span x h₃

theorem projected (hv : LinearIndependent ℝ v) (h : ¬ E ⊆ S)
    (L : U →ₗ[ℝ] U) (φ : U → ℝ)
    (hL : ∀ x, L x = x - φ x • ∑ a ∈ E, v a) : Strong (L ∘ v) S := by
  have hi := strong_of_independent hv S
  apply LinearIndependent.map_injOn hi L
  let M := span ℝ (v '' (S : Set V))
  have hh : ∀ x ∈ M, L x = 0 → x = 0 := by
    intro x hx hz
    rw [hL, sub_eq_zero] at hz
    by_cases hp : φ x = 0
    · simpa [hp] using hz
    apply (sum_outside hv h).elim
    rw [hz] at hx
    have he := M.smul_mem (φ x)⁻¹ hx
    rw [inv_smul_smul₀ hp] at he
    exact he
  intro x hx y hy he
  apply sub_eq_zero.mp
  have hm : x - y ∈ M := by
    unfold M
    rw [Set.image_eq_range]
    exact Submodule.sub_mem _ hx hy
  exact hh (x - y) hm (by rw [map_sub, he, sub_self])

end SharpProbe
end
