import TSPivot
import Mathlib.Data.Finset.Card

noncomputable section
open Finset
namespace ThinSums

variable {𝕜 ι E V : Type*} [Field 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]

variable {A : ι → E →ₗ[𝕜] V} {σ : E →ₗ[𝕜] 𝕜} {u : E}
variable [DecidableEq ι]

lemma FullColumns.restrict (h : FullColumns A σ) (hu : σ u = 1) (s : Finset ι) :
    FullColumns (fun i : s => A i) σ := by
  intro p hp
  let t (i : ι) := if hi : i ∈ s then p ⟨i, hi⟩ else u
  have ht (i : ι) : σ (t i) = 1 := by
    unfold t
    split
    · apply hp
    · exact hu
  have hl := (h t ht).comp (fun i : s => i.val) Subtype.val_injective
  simpa [Function.comp_def, t] using hl

lemma FullColumns.pivot_on [Infinite 𝕜] (h : FullColumns A σ) (hu : σ u = 1)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ L : V →ₗ[𝕜] 𝕜, ∀ j ∈ s, ∀ x, L (A j x) = if j = i then σ x else 0 := by
  haveI : Nonempty ↥s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  obtain ⟨i, L, hi⟩ := first_pivot (h.restrict hu s)
  refine ⟨i.val, i.property, L, fun j hj x => ?_⟩
  simpa [Subtype.ext_iff] using hi ⟨j, hj⟩ x

/-- Each row reads the full normalized basis and is insensitive to horizontal
    variations in its own and later columns. The integer ranks give the order. -/
def RecoveryOn (A : ι → E →ₗ[𝕜] V) (σ : E →ₗ[𝕜] 𝕜) (u : E) (s : Finset ι)
    (r : ι → ℕ) (L : ι → V →ₗ[𝕜] 𝕜) : Prop :=
  (∀ i ∈ s, r i < s.card) ∧
  (∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j) ∧
  (∀ i ∈ s, ∀ j ∈ s, L i (A j u) = if j = i then 1 else 0) ∧
  (∀ i ∈ s, ∀ j ∈ s, r i ≤ r j → ∀ x, L i (A j x) = if j = i then σ x else 0)

theorem successive_recovery [Infinite 𝕜] (h : FullColumns A σ) (hu : σ u = 1)
    (s : Finset ι) : ∃ r L, RecoveryOn A σ u s r L := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, f, hf⟩ := h.pivot_on hu s hs
      obtain ⟨r, L, hr, hi, hv, ht⟩ := ih (s.erase a) (erase_ssubset ha)
      let r' (i : ι) := if i = a then 0 else r i + 1
      let L' (i : ι) := if i = a then f else L i - L i (A a u) • f
      have hm {i : ι} (hi : i ∈ s) (hn : i ≠ a) : i ∈ s.erase a :=
        mem_erase.mpr ⟨hn, hi⟩
      have away (i j : ι) (hn : i ≠ a) (hj : j ∈ s) (hjn : j ≠ a) (x : E) :
          L' i (A j x) = L i (A j x) := by
        simp [L', hn, hf j hj, hjn]
      refine ⟨r', L', ?_, ?_, ?_, ?_⟩
      · intro i hsi
        by_cases hn : i = a
        · simpa [r', hn] using card_pos.mpr hs
        have hri := hr i (hm hsi hn)
        rw [card_erase_of_mem ha] at hri
        simp only [r', if_neg hn]
        omega
      · intro i hsi j hsj he
        by_cases hn : i = a
        · by_cases hjn : j = a
          · exact hn.trans hjn.symm
          · simp [r', hn, hjn] at he
        by_cases hjn : j = a
        · simp [r', hn, hjn] at he
        apply hi i (hm hsi hn) j (hm hsj hjn)
        simpa [r', hn, hjn] using he
      · intro i hsi j hsj
        by_cases hn : i = a
        · simp [L', hn, hf j hsj, hu]
        by_cases hjn : j = a
        · subst j
          simp [L', hn, Ne.symm hn, hf a ha, hu]
        rw [away i j hn hsj hjn]
        exact hv i (hm hsi hn) j (hm hsj hjn)
      · intro i hsi j hsj hle x
        by_cases hn : i = a
        · simp [L', hn, hf j hsj]
        by_cases hjn : j = a
        · simp [r', hn, hjn] at hle
        rw [away i j hn hsj hjn]
        apply ht i (hm hsi hn) j (hm hsj hjn) _ x
        simpa [r', hn, hjn] using hle
    · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
      simp [RecoveryOn, not_nonempty_iff_eq_empty.mp hs]

end ThinSums
