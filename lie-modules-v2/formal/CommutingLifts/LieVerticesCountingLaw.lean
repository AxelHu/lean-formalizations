module
public import CommutingLifts.LieVerticesCountingChain

/-!
# The full vertex law for every conjugacy-invariant event
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin MulAction

variable {G : Type} [Group G] [Fintype G] {P R U : Subgroup G}

omit [Fintype G] in
theorem Conjugate.move_eq (h : Conjugate P R) : ∃ g : G, move g P = R := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,?_⟩
  ext x
  rw [mem_move,hg x]

omit [Fintype G] in
theorem Conjugate.symm (h : Conjugate P R) : Conjugate R P := by
  obtain ⟨g,rfl⟩ := h.move_eq
  have e := move_conjugate g⁻¹ (move g P)
  rwa [← move_mul, inv_mul_cancel, move_one] at e

omit [Fintype G] in
theorem Conjugate.trans (h : Conjugate P R) (h' : Conjugate R U) : Conjugate P U := by
  obtain ⟨g,rfl⟩ := h.move_eq
  obtain ⟨k,rfl⟩ := h'.move_eq
  rw [← move_mul]
  exact move_conjugate _ _

theorem Conjugate.index (h : Conjugate P R) : R.index = P.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R))
  rw [R.index_mul_card,h.card,P.index_mul_card]

variable {ι : Type} [Fintype ι]

def eventDimension (p : ℕ) (Q : ι → Subgroup G) (F : Subgroup G → Prop) :=
  ∑ i, if F (Q i) then (Q i).index * size p (height p (Q i)) else 0

def Stable (F : Subgroup G → Prop) := ∀ ⦃P R⦄, Conjugate P R → (F P ↔ F R)

theorem dimension_sum {X : Type} [MulAction G X] {p : ℕ} {Q : ι → Subgroup G}
    (hs : ∀ i, Supported (Q i) X p) {F : Subgroup G → Prop} (hF : Stable F) :
    eventDimension p Q F =
      ∑ V ∈ (family p G X).filter F, weight Q V * size p (height p V) := by
  let f (V : Subgroup G) := if F V then size p (height p V) else 0
  refine Eq.trans ?_ (Eq.trans (sum_copies Q hs f) ?_)
  · apply sum_congr rfl
    intro i _
    have hc : Fintype.card (G ⧸ Q i) = (Q i).index := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    simp_rw [f, fun q : G ⧸ Q i => (coset_conjugate q).level p,
      fun q : G ⧸ Q i => (hF (coset_conjugate q)).symm]
    rw [sum_const,card_univ,smul_eq_mul,hc]
    split <;> simp
  · rw [sum_filter]
    apply sum_congr rfl
    intro V _
    simp only [f,mul_ite,mul_zero]

theorem class_dimension (p : ℕ) (Q : ι → Subgroup G) (R : Subgroup G) :
    eventDimension p Q (fun V => Conjugate V R) =
      multiplicity Q R * (R.index * size p (height p R)) := by
  rw [eventDimension,← sum_filter]
  have he (i : ι) (hi : i ∈ univ.filter (fun i => Conjugate (Q i) R)) :
      (Q i).index * size p (height p (Q i)) = R.index * size p (height p R) := by
    have ht := (mem_filter.mp hi).2
    rw [ht.index,ht.level p]
  rw [sum_congr rfl he,sum_const,smul_eq_mul,multiplicity,Fintype.card_subtype]

namespace Chain

variable {p n d : ℕ} [hp : Fact p.Prime] {T : Subgroup (Sn n)}
    (C : Chain p n d) {Q : ι → Subgroup T}

theorem event_card (hn : 1 ≤ n) {w : Subgroup T → ℕ}
    (h : Triangular p (Letter n) w (localSize p n)) (F : Subgroup T → Prop) :
    (univ.filter fun g => F (C.observed T g)).card =
      n * ∑ V ∈ (family p T (Letter n)).filter F, w V * size p (height p V) := by
  have hm : Set.MapsTo (C.observed T) ↑(univ.filter (fun g => F (C.observed T g)))
      ↑((family p T (Letter n)).filter F) := fun g hg =>
    mem_filter.mpr ⟨mem_family.mpr (C.admissible T g),(mem_filter.mp hg).2⟩
  rw [card_eq_sum_card_fiberwise hm,mul_sum]
  apply sum_congr rfl
  intro V hv
  obtain ⟨hV,hf⟩ := mem_filter.mp hv
  rw [← C.mass T hn (mem_family.mp hV) h]
  congr 1
  ext g
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun he => ⟨he.symm ▸ hf,he⟩⟩

/-- The image under a single uniform permutation has the dimension-weighted law. -/
theorem law (hn : 1 ≤ n) (h : Copies p (Letter n) Q (localSize p n))
    (hs : ∀ i, Supported (Q i) (Letter n) p) {F : Subgroup T → Prop} (hF : Stable F) :
    probability (univ.filter (fun g => F (C.observed T g))) =
      (eventDimension p Q F : ℚ) / (n-1).factorial := by
  apply probability_eq hn
  rw [C.event_card hn (h.triangular hs), dimension_sum hs hF]

theorem class_law (hn : 1 ≤ n) (h : Copies p (Letter n) Q (localSize p n))
    (hs : ∀ i, Supported (Q i) (Letter n) p) (R : Subgroup T) :
    probability (univ.filter (fun g => Conjugate (C.observed T g) R)) =
      ((multiplicity Q R * (R.index * size p (height p R)) : ℕ) : ℚ) / (n-1).factorial := by
  have hf : Stable (fun V => Conjugate V R) :=
    fun _ _ h => ⟨h.symm.trans, h.trans⟩
  rw [C.law hn h hs hf, class_dimension]

end Chain

end
end CommutingLifts.LieVertices.Counting
