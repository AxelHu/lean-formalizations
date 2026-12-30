import ClosedCost

/-!
End of the finite reduction. The analytic input for a closed ordinary
flag is exactly the two entropy bounds and the inclusion of directions.
The acceptable prices only require a directed triangle inequality.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

abbrev Block := ℕ × ℕ

def Directed (d : Block → ℝ) : Prop :=
  (∀ i j : ℕ, j < i → 0 < d (i,j)) ∧
  (∀ i j k : ℕ, k < j → j < i → d (i,k) < d (i,j) + d (j,k))

def change (b : Block) (x t : ℝ) (ij : Block) : ℝ :=
  t * (if ij = b then x else 1)

theorem adjacent {b : Block} (neighbours : b.1 = b.2 + 1)
    {x t : ℝ} (xp : 0 < x) (tp : 0 < t) : Directed (change b x t) := by
  constructor
  · intro i j _
    unfold change
    split <;> positivity
  · intro i j k kj ji
    have ne : (i,k) ≠ b := by
      intro eq
      rw [← eq] at neighbours
      simp only at neighbours
      omega
    simp only [change, if_neg ne]
    by_cases ij : (i,j) = b
    · have jk : (j,k) ≠ b := by
        rw [← ij]
        exact fun h => (ne_of_lt ji) (congrArg Prod.fst h)
      simp only [if_pos ij, if_neg jk]
      linarith only [mul_pos tp xp]
    · simp only [if_neg ij]
      split <;> linarith only [tp, mul_pos tp xp]

variable {ι : Type*} [DecidableEq ι]
namespace Family
variable (F : Family ι)

def FilledBelow (P : Finset ι) : Prop :=
  ∀ A ⊆ P, F.admissible A → F.info A = min (F.info P) (cost F.w A)

/-- A proper nonempty ordinary flag has an adjacent rectangle with
two different weights. The map supplies the block pair of each root. -/
def HasPair (g : Finset ι → ι → Block) : Prop :=
  ∀ P, F.ordinary P → P.Nonempty → P ≠ F.roots →
    ∃ b : Block, b.1 = b.2 + 1 ∧ ∃ i ∈ P, ∃ j ∈ P,
      g P i = b ∧ g P j = b ∧ F.w i < F.w j

def Directions (g : Finset ι → ι → Block) : Prop :=
  ∀ P, F.MinimalCase P → F.FilledBelow P →
    ∀ d : Block → ℝ, Directed d →
    ∀ θ : ι → ℝ, (∀ i ∈ P, θ i = d (g P i)) →
      cost F.w (slow P F.w θ) ≤ F.info P →
      F.info P ≤ cost F.w (reached P F.w θ) →
      Bounds P (g P) F.w θ (F.info P)

theorem minimal (remove : F.Removable) {A : Finset ι} (adm : F.admissible A)
    (loss : F.Deficit A) : ∃ P, F.MinimalCase P ∧ F.FilledBelow P := by
  classical
  have existsCard : ∃ n : ℕ, ∃ P, F.MinimalCase P ∧ P.card = n := by
    obtain ⟨P, hp, _⟩ := F.witness remove adm loss
    exact ⟨P.card, P, hp, rfl⟩
  obtain ⟨P, mp, card⟩ := Nat.find_spec existsCard
  have ap := F.closed_adm mp.1
  refine ⟨P, mp, ?_⟩
  intro D dp ad
  apply le_antisymm (le_min (F.mono ad ap dp) (F.cap ad))
  by_contra! fail
  obtain ⟨lossP, lossD⟩ := lt_min_iff.mp fail
  have bad : F.Deficit D :=
    lt_min (lossP.trans_le (F.mono ap F.top (F.within ap))) lossD
  obtain ⟨Q, mq, know⟩ := F.witness remove ad bad
  have aq := F.closed_adm mq.1
  have qp := F.known mp.1 ad dp aq know
  have small : P.card ≤ Q.card :=
    card.trans_le (Nat.find_min' existsCard ⟨Q, mq, rfl⟩)
  have eq : Q = P := eq_of_subset_of_card_le qp small
  have le := F.mono aq (F.union ad aq) subset_union_right
  rw [know, eq] at le
  exact (not_le.mpr lossP) le

/-- All configurations use the common budget. There is no bound on the
number of roots or the multiplicities of their weights. -/
theorem all_costs (remove : F.Removable) {g : Finset ι → ι → Block}
    (posInfo : ∀ A, F.admissible A → 0 ≤ F.info A)
    (pairs : F.HasPair g) (directions : F.Directions g)
    {D : Finset ι} (ad : F.admissible D) :
    F.info D = min (F.info F.roots) (cost F.w D) := by
  apply le_antisymm (le_min (F.mono ad F.top (F.within ad)) (F.cap ad))
  by_contra! fail
  obtain ⟨P, hp, sub⟩ := F.minimal remove ad fail
  obtain ⟨pc, po, bad⟩ := hp
  obtain ⟨lt, loss⟩ := lt_min_iff.mp bad
  have ne : P.Nonempty := by
    by_contra e
    have eq := not_nonempty_iff_eq_empty.mp e
    exact (not_le.mpr loss) (by simpa [eq, cost] using posInfo P (F.closed_adm pc))
  have proper : P ≠ F.roots := by
    intro eq
    exact (ne_of_lt lt) (congrArg F.info eq)
  obtain ⟨b, nab, i, ip, j, jp, ib, jb, ij⟩ := pairs P po ne proper
  let R := P.filter fun a => g P a = b
  have ir : i ∈ R := mem_filter.mpr ⟨ip, ib⟩
  have jr : j ∈ R := mem_filter.mpr ⟨jp, jb⟩
  have cls : ∀ a ∈ P, a ∈ R ↔ g P a = b := by
    intro a pa
    simp [R, pa]
  apply (not_le.mpr loss)
  refine vary (filter_subset _ _) cls ir jr ij (fun a ha =>
    F.positive a (F.within (F.closed_adm pc) ha)) (F.nonzero pc po ne) ?_
  intro x xp t tp h1 h2
  apply directions P ⟨pc,po,bad⟩ sub (change b x t)
    (adjacent nab xp tp) _ _ h1 h2
  intro a ha
  simp [change, rate, ha]

end Family
end FlagRecovery.Price
