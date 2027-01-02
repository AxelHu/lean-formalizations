module
public import TriplePrice.ImageVolume
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


namespace Degree

def projection (D : Degree K X) (p : X →ₗ[K] W) (hp : Function.Surjective p) :
    Steps K W where
  atLevel u := (D.step u).map p
  anti := fun _ _ h => map_mono (D.antitone_step h)
  left u := by
    obtain ⟨v, hv, he⟩ := D.left u
    exact ⟨v, hv, by rw [he]⟩
  high := by
    obtain ⟨v, hv⟩ := D.extremes.1
    exact ⟨v, by rw [hv, Submodule.map_bot]⟩
  low := by
    obtain ⟨v, hv⟩ := D.extremes.2
    exact ⟨v, by rw [hv, Submodule.map_top, LinearMap.range_eq_top.mpr hp]⟩

def intersection (D : Degree K Y) (i : W →ₗ[K] Y) (hi : Function.Injective i) :
    Steps K W where
  atLevel u := (D.step u).comap i
  anti := fun _ _ h => comap_mono (D.antitone_step h)
  left u := by
    obtain ⟨v, hv, he⟩ := D.left u
    exact ⟨v, hv, by rw [he]⟩
  high := by
    obtain ⟨v, hv⟩ := D.extremes.1
    exact ⟨v, by rw [hv, comap_bot, LinearMap.ker_eq_bot.mpr hi]⟩
  low := by
    obtain ⟨v, hv⟩ := D.extremes.2
    exact ⟨v, by rw [hv, comap_top]⟩

end Degree

variable {J : Type*} (B : Basis J K W)

def axes (S : Finset J) := span K (B '' (S : Set J))

omit [FiniteDimensional K W] in
theorem axes_mono {S T : Finset J} (h : S ⊆ T) : axes B S ≤ axes B T :=
  span_mono (Set.image_mono (show (S : Set J) ⊆ T from h))

omit [FiniteDimensional K W] in
theorem size_axes (S : Finset J) : size (axes B S) = S.card := by
  let f := fun j : S => B j
  have hf : LinearIndependent K f := B.linearIndependent.comp _ Subtype.val_injective
  have h : Set.range f = B '' (S : Set J) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  unfold size axes
  rw [← h, finrank_span_eq_card hf, Fintype.card_coe]

omit [FiniteDimensional K W] in
theorem axes_iff (S : Finset J) (x : W) :
    x ∈ axes B S ↔ ∀ j, B.repr x j ≠ 0 → j ∈ S := by
  rw [axes, B.mem_span_image]
  exact ⟨fun h j hj => h (Finsupp.mem_support_iff.mpr hj),
    fun h j hj => h j (Finsupp.mem_support_iff.mp hj)⟩

variable [Fintype J]

def upper (a : J → ℝ) (u : ℝ) := univ.filter fun j => u ≤ a j
def strict (a : J → ℝ) (u : ℝ) := univ.filter fun j => u < a j

omit [FiniteDimensional K W] in
theorem step_axes {F : Steps K W} {a : J → ℝ} (hf : F.Splits B a) (u : ℝ) :
    F.atLevel u = axes B (upper a u) := by
  ext x
  simp only [hf u x, axes_iff, upper, mem_filter, mem_univ, true_and]

omit [FiniteDimensional K W] in
theorem strict_axes (D : Degree K Y) (i : W →ₗ[K] Y) (hi : Function.Injective i)
    {b : J → ℝ} (hf : (D.intersection i hi).Splits B b) (u : ℝ) :
    (D.above u).comap i = axes B (strict b u) := by
  obtain ⟨v, huv, hv⟩ : ∃ v > u, D.above u = D.step v :=
    ⟨_, (D.right_exists u).choose_spec.1, rfl⟩
  apply le_antisymm
  · intro x hx
    rw [hv] at hx
    exact (axes_iff B _ x).mpr fun j hj =>
      mem_filter.mpr ⟨mem_univ _, huv.trans_le ((hf v x).mp hx j hj)⟩
  apply span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  have h : u < b j := (mem_filter.mp hj).2
  change i (B j) ∈ D.above u
  rw [D.above_iff]
  refine ⟨b j, h, (hf _ _).mpr ?_⟩
  classical
  intro k hk
  by_cases e : j = k
  · exact le_of_eq (congrArg b e)
  · exact (hk (by simp [e])).elim

end TriplePrice.Flags
