import BlockPrice

/-!
The reduction from observations to rectangles. Analytic statements
enter as explicit hypotheses. The closure axiom here records what is
measurable, the removal hypothesis records the cost of ONE coordinate,
and the three subspace bounds are required only on ordinary closed
configurations whose subconfigurations already fill greedily.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι : Type*} [DecidableEq ι]

structure Family (ι : Type*) [DecidableEq ι] where
  roots : Finset ι
  w : ι → ℝ
  info : Finset ι → ℝ
  admissible : Finset ι → Prop
  closed : Finset ι → Prop
  ordinary : Finset ι → Prop
  top : admissible roots
  within : ∀ {D}, admissible D → D ⊆ roots
  positive : ∀ i ∈ roots, 0 < w i
  union : ∀ {A D}, admissible A → admissible D → admissible (A ∪ D)
  closed_adm : ∀ {A}, closed A → admissible A
  mono : ∀ {A D}, admissible A → admissible D → A ⊆ D → info A ≤ info D
  cap : ∀ {A}, admissible A → info A ≤ cost w A
  increment : ∀ {A D}, admissible A → admissible D → A ⊆ D →
    info D ≤ info A + cost w (D \ A)
  extend : ∀ {D}, admissible D → ∃ J, closed J ∧ D ⊆ J ∧ info J = info D
  known : ∀ {J A D}, closed J → admissible D → D ⊆ J → admissible A →
    info (D ∪ A) = info D → A ⊆ J
  nonzero : ∀ {P}, closed P → ordinary P → P.Nonempty → 0 < info P

namespace Family

variable (F : Family ι)

def Removable : Prop :=
  ∀ J, F.closed J → ¬F.ordinary J → ∃ i ∈ J, F.admissible (J.erase i) ∧
    F.info J = F.info (J.erase i) + F.w i

def Deficit (D : Finset ι) : Prop :=
  F.info D < min (F.info F.roots) (cost F.w D)

def MinimalCase (P : Finset ι) : Prop :=
  F.closed P ∧ F.ordinary P ∧ F.Deficit P

theorem erase_closed {J : Finset ι} {i : ι}
    (cl : F.closed J) (ij : i ∈ J) (adm : F.admissible (J.erase i))
    (paid : F.info J = F.info (J.erase i) + F.w i) :
    F.closed (J.erase i) := by
  obtain ⟨A, ac, sub, eq⟩ := F.extend adm
  have aj : A ⊆ J := F.known cl adm (erase_subset _ _) (F.closed_adm ac)
    (by rwa [union_eq_right.mpr sub])
  have notin : i ∉ A := by
    intro ia
    have eqset : A = J := by
      apply Subset.antisymm aj
      intro x hx
      by_cases xi : x = i
      · exact xi.symm ▸ ia
      exact sub (mem_erase.mpr ⟨xi,hx⟩)
    rw [eqset] at eq
    linarith only [eq, paid, F.positive i (F.within (F.closed_adm cl) ij)]
  have ae : A = J.erase i := by
    refine Subset.antisymm (fun x hx => mem_erase.mpr ⟨?_,aj hx⟩) sub
    exact fun eq => notin (eq ▸ hx)
  rwa [← ae]

/-- The difference between capacity and information is preserved under
each removal, even when a removed coordinate occurs early in weight order. -/
theorem descend (remove : F.Removable) {J : Finset ι} (cl : F.closed J) :
    ∃ P ⊆ J, F.closed P ∧ F.ordinary P ∧
      cost F.w J - F.info J = cost F.w P - F.info P := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases ordinary : F.ordinary J
    · exact ⟨J, Subset.rfl, cl, ordinary, rfl⟩
    obtain ⟨i, ij, adm, paid⟩ := remove J cl ordinary
    obtain ⟨P, sub, pc, po, delta⟩ := ih _ (erase_ssubset ij) (F.erase_closed cl ij adm paid)
    refine ⟨P, sub.trans (erase_subset _ _), pc, po, ?_⟩
    have eq : cost F.w (J.erase i) + F.w i = cost F.w J := sum_erase_add _ _ ij
    linarith only [delta, eq, paid]

theorem minimum (remove : F.Removable) {D : Finset ι} (ad : F.admissible D) :
    ∃ P, F.closed P ∧ F.ordinary P ∧ F.info (D ∪ P) = F.info D ∧
      F.info D = F.info P + cost F.w (D \ P) := by
  obtain ⟨J, cl, dj, eq⟩ := F.extend ad
  obtain ⟨P, pj, pc, po, delta⟩ := F.descend remove cl
  have ap := F.closed_adm pc
  have au := F.union ad ap
  have up := F.increment ap au subset_union_right
  have diff : (D ∪ P) \ P = D \ P := by
    ext i
    simp
    tauto
  rw [diff] at up
  have low := F.mono ad au subset_union_left
  have part : cost F.w (J \ P) + cost F.w P = cost F.w J := sum_sdiff pj
  have sub : D \ P ⊆ J \ P := sdiff_subset_sdiff dj (Subset.refl _)
  have less := cost_mono sub (w := F.w)
    (fun i hi => (F.positive i (F.within (F.closed_adm cl) (mem_sdiff.mp hi).1)).le)
  refine ⟨P, pc, po, ?_, ?_⟩ <;> linarith only [eq, delta, up, low, part, less]

theorem witness (remove : F.Removable) {D : Finset ι} (ad : F.admissible D)
    (bad : F.Deficit D) :
    ∃ P, F.MinimalCase P ∧ F.info (D ∪ P) = F.info D := by
  obtain ⟨P, pc, po, know, sum⟩ := F.minimum remove ad
  obtain ⟨less, loss⟩ := lt_min_iff.mp bad
  have ap := F.closed_adm pc
  have bound : cost F.w D ≤ cost F.w (D \ P) + cost F.w P := by
    have sub : D ⊆ D ∪ P := subset_union_left
    have part : cost F.w ((D ∪ P) \ P) + cost F.w P = cost F.w (D ∪ P) :=
      sum_sdiff subset_union_right
    have diff : (D ∪ P) \ P = D \ P := by
      ext i
      simp
      tauto
    rw [diff] at part
    rw [part]
    exact cost_mono sub (fun i hi => (F.positive i (F.within (F.union ad ap) hi)).le)
  have small := F.mono ap (F.union ad ap) subset_union_right
  exact ⟨P, ⟨pc, po, lt_min (by linarith) (by linarith)⟩, know⟩

end Family
end FlagRecovery.Price
