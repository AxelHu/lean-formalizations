module
public import TriplePrice.ColumnExchange

/-!
# Adjacent weight minima on an augmented matrix

For a two-colour family of columns, every optimal frame of level k can
be extended to an optimal frame of level k+1 by a single exchange. A
maximal-overlap choice resolves ties without perturbing the valuation.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Finset Function
open scoped Classical

variable {K ι C : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def level (Z : C → ℕ) (f : ι → C) := ∑ i, Z (f i)

omit [DecidableEq ι] in
theorem missing {Z : C → ℕ} (hz : ∀ x, Z x ≤ 1) {f g : ι → C}
    (hf : Injective f) (hg : Injective g) (h : level Z f < level Z g) :
    ∃ i, Z (g i) = 1 ∧ g i ∉ Set.range f := by
  by_contra! ha
  have incl : (univ.image g).filter (fun x => Z x = 1) ⊆ univ.image f := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj⟩ := ha i hx'
    exact mem_image.mpr ⟨j, mem_univ _, hj⟩
  apply h.not_ge
  unfold level
  rw [← sum_image hg.injOn, ← sum_image hf.injOn]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (f := Z) fun _ _ _ => Nat.zero_le _)
  apply le_of_eq
  symm
  apply sum_subset (filter_subset ..)
  intro x hx hx'
  have hne : Z x ≠ 1 := fun e => hx' (mem_filter.mpr ⟨hx, e⟩)
  exact Nat.eq_zero_of_le_zero (by have := hz x; omega)

def Attains (w : Value K) (A : Matrix ι C K) (b : C → ℝ) (Z : C → ℕ)
    (k : ℕ) (v : ℝ) (f : ι → C) : Prop :=
  (frame A f).det ≠ 0 ∧ level Z f = k ∧ score w A b f = v

def Minimum (w : Value K) (A : Matrix ι C K) (b : C → ℝ) (Z : C → ℕ)
    (k : ℕ) (v : ℝ) : Prop :=
  (∃ f, Attains w A b Z k v f) ∧
    ∀ f, (frame A f).det ≠ 0 → level Z f = k → v ≤ score w A b f


theorem next_exchange [Fintype C] {w : Value K} {A : Matrix ι C K} {b : C → ℝ}
    {Z : C → ℕ} (hz : ∀ x, Z x ≤ 1) {k : ℕ} {v u : ℝ}
    (hv : Minimum w A b Z k v) (hu : Minimum w A b Z (k + 1) u)
    {f : ι → C} (hf : Attains w A b Z k v f) :
    ∃ (j : ι) (x : C), Z (f j) = 0 ∧ Z x = 1 ∧ Attains w A b Z (k + 1) u (update f j x) := by
  let hit := fun x : C => if x ∈ Set.range f then 1 else (0 : ℕ)
  let S := univ.filter (Attains w A b Z (k + 1) u)
  have hs : S.Nonempty := by
    obtain ⟨g, hg⟩ := hu.1
    exact ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  obtain ⟨g, hg, hmax⟩ := exists_max_image S (level hit) hs
  obtain ⟨hg₀, hg₁, hg₂⟩ := (mem_filter.mp hg).2
  obtain ⟨hf₀, hf₁, hf₂⟩ := hf
  obtain ⟨i, hi, hi'⟩ := missing hz (frame_injective hf₀) (frame_injective hg₀)
    (by rw [hf₁, hg₁]; exact Nat.lt_succ_self _)
  obtain ⟨j, hg', hf', hle⟩ := value_exchange w A g f hg₀ hf₀ i
  specialize hle b
  rw [hf₂, hg₂] at hle
  have Hf : level Z (update f j (g i)) + Z (f j) = level Z f + Z (g i) :=
    update_total f j (g i) Z
  have Hg : level Z (update g i (f j)) + Z (g i) = level Z g + Z (f j) :=
    update_total g i (f j) Z
  have hj := hz (f j)
  by_cases h : Z (f j) = 0
  · have he : level Z (update f j (g i)) = k + 1 := by omega
    have ht : level Z (update g i (f j)) = k := by omega
    refine ⟨j, g i, h, hi, hf', he, ?_⟩
    linarith only [hle, hu.2 _ hf' he, hv.2 _ hg' ht]
  · have he : level Z (update f j (g i)) = k := by omega
    have ht : level Z (update g i (f j)) = k + 1 := by omega
    have hu' : score w A b (update g i (f j)) = u := by
      linarith only [hle, hv.2 _ hf' he, hu.2 _ hg' ht]
    have hle' := hmax _ (mem_filter.mpr ⟨mem_univ _, hg', ht, hu'⟩)
    have hgain : level hit (update g i (f j)) + hit (g i) = level hit g + hit (f j) :=
      update_total g i (f j) hit
    have he₁ : hit (g i) = 0 := ite_eq_right hi'
    have he₂ : hit (f j) = 1 := ite_eq_left ⟨j, rfl⟩
    omega

end TriplePrice.Profile
