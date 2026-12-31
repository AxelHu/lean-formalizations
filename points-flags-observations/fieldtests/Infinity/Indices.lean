import Infinity.Affine
import Mathlib.Order.Fin.Tuple

/-! # Exterior index sets with or without the homogeneous coordinate -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity
open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

section Factor

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}

def Irred (p : Measure A) (N : A → Square J) : Prop :=
  ∀ V : Submodule ℝ (J → ℝ), (∀ᵐ a ∂p, ∀ y ∈ V, N a *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤

/-- Irreducibility seen through a linear reading on an interval of
invariant subspaces. No dimension comparison or basis extension. -/
theorem Irred.between {M : A → Square K} {N : A → Square J}
    {L V U : Submodule ℝ (K → ℝ)} {q : (K → ℝ) →ₗ[ℝ] (J → ℝ)}
    (h : Irred p N) (hi : L ≤ V) (hu : V ≤ U)
    (hv : ∀ᵐ a ∂p, ∀ x ∈ V, M a *ᵥ x ∈ V)
    (hk : ∀ x ∈ U, q x = 0 → x ∈ L)
    (he : ∀ᵐ a ∂p, ∀ x ∈ U, q (M a *ᵥ x) = N a *ᵥ q x) :
    V = L ∨ V = U := by
  have ha : ∀ᵐ a ∂p, ∀ y ∈ V.map q, N a *ᵥ y ∈ V.map q := by
    filter_upwards [he,hv] with a e v
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨_,v _ hx,e x (hu hx)⟩
  rcases h _ ha with hb|ht
  · left
    refine le_antisymm ?_ hi
    intro x hx
    exact hk x (hu hx) ((Submodule.eq_bot_iff _).mp hb _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  right
  refine le_antisymm hu ?_
  intro x hx
  have hx' : q x ∈ V.map q := ht.symm ▸ Submodule.mem_top
  obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp hx'
  apply (V.sub_mem_iff_left hy).mp
  exact hi (hk _ (U.sub_mem hx (hu hy)) (by rw [map_sub,heq,sub_self]))

def restrictTo (f : J → K) : (K → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Factor

section Skip

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}

abbrev Slots (d n : ℕ) := Grade (Fin d) n

abbrev slot (s : Slots d n) := powersetCard.ofFinEmbEquiv.symm s

def skip (s : Slots d n) : Slots (d+1) n :=
  powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono
    (fun i => (slot s i).succ) (Fin.strictMono_succ.comp (slot s).strictMono))

theorem slot_skip (s : Slots d n) (i : Fin n) :
    slot (skip s) i = (slot s i).succ := by
  unfold slot skip
  rw [Equiv.symm_apply_apply]
  rfl

theorem skip_injective : Function.Injective (skip (d := d) (n := n)) := by
  intro s t h
  apply powersetCard.ofFinEmbEquiv.symm.injective
  apply RelEmbedding.ext
  intro i
  change slot s i = slot t i
  apply Fin.succ_injective
  rw [← slot_skip,← slot_skip,h]

theorem skip_ne (s : Slots d n) : 0 ∉ (skip s).val := by
  intro hs
  obtain ⟨j,hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (skip s) 0).mpr hs
  exact Fin.succ_ne_zero _ ((slot_skip s j).symm.trans hj)

theorem skipped (s : Slots (d+1) n) (h : 0 ∉ s.val) : s ∈ Set.range skip := by
  have h₀ (i : Fin n) : slot s i ≠ 0 := fun hh =>
    h ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s 0).mp ⟨i,hh⟩)
  let f := fun i : Fin n => (slot s i).pred (h₀ i)
  have hf : StrictMono f := fun _ _ e =>
    Fin.pred_lt_pred_iff.mpr ((slot s).strictMono e)
  let t : Slots d n := powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf)
  refine ⟨t,powersetCard.ofFinEmbEquiv.symm.injective ?_⟩
  apply RelEmbedding.ext
  intro i
  change slot (skip t) i = slot s i
  rw [slot_skip]
  have ht : slot t i = f i := by unfold slot t; rw [Equiv.symm_apply_apply]; rfl
  rw [ht]
  exact Fin.succ_pred _ _

end Skip

section First

open MeasureTheory

variable {A : Type*} [MeasurableSpace A] {p : Measure A}
  {J K : Type*} [Fintype J] [Fintype K] {d n : ℕ}

def withZero (s : Slots d n) : Fin (n+1) → Fin (d+1) :=
  Fin.cons 0 fun i => (slot s i).succ

theorem ordered (s : Slots d n) : StrictMono (withZero s) := by
  intro a b h
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact (lt_irrefl _ h).elim
  · simp [withZero]
  · exact (not_lt_of_ge (Fin.zero_le _) h).elim
  simpa [withZero] using (slot s).strictMono (Fin.succ_lt_succ_iff.mp h)

def includeZero (s : Slots d n) : Slots (d+1) (n+1) :=
  powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono (withZero s) (ordered s))

theorem slot_front (s : Slots d n) : slot (includeZero s) 0 = 0 := by
  unfold slot includeZero
  rw [Equiv.symm_apply_apply]
  change withZero s 0 = 0
  simp [withZero]

theorem slot_after (s : Slots d n) (i : Fin n) :
    slot (includeZero s) i.succ = (slot s i).succ := by
  unfold slot includeZero
  rw [Equiv.symm_apply_apply]
  change withZero s i.succ = (slot s i).succ
  simp [withZero]

theorem include_injective : Function.Injective (includeZero (d := d) (n := n)) := by
  intro s t h
  apply powersetCard.ofFinEmbEquiv.symm.injective
  apply RelEmbedding.ext
  intro i
  change slot s i = slot t i
  apply Fin.succ_injective
  rw [← slot_after,← slot_after,h]

theorem include_mem (s : Slots d n) : 0 ∈ (includeZero s).val :=
  (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ 0).mp ⟨0,slot_front s⟩

theorem included (s : Slots (d+1) (n+1)) (h : 0 ∈ s.val) : s ∈ Set.range includeZero := by
  obtain ⟨j,hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s 0).mpr h
  have h₁ : slot s 0 = 0 := Fin.le_zero_iff.mp
    (((slot s).monotone (Fin.zero_le j)).trans hj.le)
  have h₀ (i : Fin n) : slot s i.succ ≠ 0 :=
    (h₁.symm.trans_lt ((slot s).strictMono (Fin.succ_pos i))).ne'
  let f := fun i : Fin n => (slot s i.succ).pred (h₀ i)
  have hf : StrictMono f := fun _ _ e =>
    Fin.pred_lt_pred_iff.mpr ((slot s).strictMono (Fin.succ_lt_succ_iff.mpr e))
  let t : Slots d n := powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono f hf)
  refine ⟨t,powersetCard.ofFinEmbEquiv.symm.injective ?_⟩
  apply RelEmbedding.ext
  intro i
  change slot (includeZero t) i = slot s i
  cases i using Fin.cases with
  | zero => rw [slot_front,h₁]
  | succ i =>
    have ht : slot t i = f i := by unfold slot t; rw [Equiv.symm_apply_apply]; rfl
    rw [slot_after,ht]
    exact Fin.succ_pred _ _

end First

end LocalTest.Masked.Infinity
end
