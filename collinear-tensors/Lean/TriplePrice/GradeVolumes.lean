module
public import TriplePrice.ImageSteps
public import TriplePrice.CornerSums

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open Corner
open scoped Classical

variable {J : Type*} [Fintype J]

/-- An initial segment in decreasing lexicographic order of the two
labels. In particular it may not split a tie of both labels. -/
def Initial (a b : J → ℝ) (S : Finset J) :=
  ∀ j ∈ S, ∀ k, a j < a k ∨ (a j = a k ∧ b j ≤ b k) → k ∈ S

/-- Only the determinant degrees of initial subspaces in one ordering
are required from local orthogonalization. -/
def Volumes (D : Submodule K W → ℝ) (B : Basis J K W) (a b x : J → ℝ) :=
  ∀ S : Finset J, Initial a b S → D (axes B S) = ∑ j ∈ S, x j

theorem upper_initial (a b : J → ℝ) (u : ℝ) : Initial a b (upper a u) := by
  intro j hj k h
  simp only [upper, mem_filter, mem_univ, true_and] at hj ⊢
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem strict_initial (a b : J → ℝ) (u : ℝ) : Initial a b (strict a u) := by
  intro j hj k h
  simp only [strict, mem_filter, mem_univ, true_and] at hj ⊢
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem source_initial (a b : J → ℝ) (u t : ℝ) :
    Initial a b (upper a u \ fibre a b u t) := by
  intro j hj k h
  simp only [mem_sdiff, upper, fibre, mem_filter, mem_univ, true_and] at hj ⊢
  rcases h with h | ⟨h, hb⟩
  · exact ⟨by linarith [hj.1], fun hn => by linarith [hj.1, hn.1]⟩
  exact ⟨by linarith [hj.1], fun hn => hj.2 ⟨h.trans hn.1, hb.trans hn.2⟩⟩

theorem target_initial (a b : J → ℝ) (u t : ℝ) :
    Initial b a (strict b (-u) ∪ fibre (fun j => -b j) (fun j => -a j) u t) := by
  intro j hj k h
  simp only [mem_union, strict, fibre, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨hj, hj'⟩
  · left
    rcases h with h | ⟨h, _⟩ <;> linarith
  rcases h with h | ⟨h, ha⟩
  · left; linarith
  right
  constructor <;> linarith

variable {a b x : J → ℝ} {B : Basis J K W}

omit [FiniteDimensional K W] in
theorem source_volume (D : Degree K X) (p : X →ₗ[K] W) (hp : Function.Surjective p)
    (hf : (D.projection p hp).Splits B a) (hv : Volumes (D.quotient p) B a b x)
    (u t : ℝ) : ∑ j ∈ fibre a b u t, a j ≤ ∑ j ∈ fibre a b u t, x j := by
  let S := upper a u
  let L := fibre a b u t
  have hl : L ⊆ S := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1.ge⟩
  have he : (D.step u).map p = axes B S := step_axes B hf u
  have h := D.quotient_cut p hp u (axes B (S \ L)) (by
    rw [he]
    exact axes_mono B sdiff_subset)
  rw [he, size_axes, size_axes, hv _ (upper_initial a b u), hv _ (source_initial a b u t)] at h
  have hu : ∑ j ∈ L, a j = (L.card : ℝ) * u := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun _ hj => (mem_filter.mp hj).2.1)
  have hc : ((S \ L).card : ℝ) + L.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hl
  change ∑ j ∈ L, a j ≤ ∑ j ∈ L, x j
  change u * ((S.card : ℝ) - (S \ L).card) ≤ (∑ j ∈ S, x j) - ∑ j ∈ S \ L, x j at h
  rw [hu]
  linarith only [h, congrArg (fun z : ℝ => z * u) hc, sum_sdiff hl (f := x)]

omit [FiniteDimensional K W] in
theorem target_volume (D : Degree K Y) (i : W →ₗ[K] Y) (hi : Function.Injective i)
    (hg : (D.intersection i hi).Splits B b) (hv : Volumes (D.induced i) B b a x)
    (u t : ℝ) :
    ∑ j ∈ fibre (fun j => -b j) (fun j => -a j) u t, x j ≤
      ∑ j ∈ fibre (fun j => -b j) (fun j => -a j) u t, b j := by
  let S := strict b (-u)
  let L := fibre (fun j => -b j) (fun j => -a j) u t
  have hl : Disjoint S L := by
    apply disjoint_left.mpr
    intro j hj hj'
    have h₁ : -u < b j := (mem_filter.mp hj).2
    have h₂ : -b j = u := (mem_filter.mp hj').2.1
    linarith
  have he : (D.above (-u)).comap i = axes B S := strict_axes B D i hi hg _
  have h := D.induced_cut i hi (-u) (axes B (S ∪ L)) (by
    rw [he]
    exact axes_mono B subset_union_left)
  rw [he, size_axes, size_axes, hv _ (target_initial a b u t), hv _ (strict_initial b a _)] at h
  have hu : ∑ j ∈ L, b j = (L.card : ℝ) * (-u) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro j hj
    have hbj : -b j = u := (mem_filter.mp hj).2.1
    linarith only [hbj]
  change ∑ j ∈ L, x j ≤ ∑ j ∈ L, b j
  change (∑ j ∈ S ∪ L, x j) - ∑ j ∈ S, x j ≤ -u * (((S ∪ L).card : ℝ) - S.card) at h
  rw [sum_union hl, card_union_of_disjoint hl, Nat.cast_add] at h
  rw [hu]
  linarith only [h]

end TriplePrice.Flags
