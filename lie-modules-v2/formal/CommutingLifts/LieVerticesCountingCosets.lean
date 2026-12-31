module
public import CommutingLifts.LieVerticesCountingFamily
public import CommutingLifts.LieVerticesFixedPairs
public import CommutingLifts.LieVerticesSmallConjugate

/-!
# Fibres of the stabilizer map on cosets
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Actual MulAction

variable {G X : Type} [Group G] [MulAction G X] {V Q R : Subgroup G} {p : ℕ}

/-- Conjugacy with the convention that the target is gQg⁻¹. -/
def Conjugate (Q R : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, x ∈ R ↔ g⁻¹ * x * g ∈ Q

theorem Conjugate.card (h : Conjugate Q R) : Nat.card R = Nat.card Q := by
  obtain ⟨g,hg⟩ := h
  have e : R = Q.map (MulAut.conj g).toMonoidHom := by
    ext x
    rw [Subgroup.mem_map_equiv]
    exact hg x
  rw [e]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem Conjugate.level (h : Conjugate Q R) (p : ℕ) :
    height p R = height p Q := congrArg (Nat.log p) h.card

theorem Conjugate.supported (h : Conjugate Q R) (hQ : Supported Q X p) :
    Supported R X p := by
  obtain ⟨g,hg⟩ := h
  let f := MulAut.conj g⁻¹
  have hmem (x : G) (hx : x ∈ R) : f x ∈ Q := by
    simpa only [f, MulAut.conj_apply, inv_inv] using (hg x).mp hx
  have ht := supported_iff.mp hQ
  apply supported_iff.mpr
  constructor
  · intro x hx y hy
    apply f.injective
    rw [map_mul, map_mul]
    exact ht.abelian _ (hmem x hx) _ (hmem y hy)
  · intro x hx
    apply f.injective
    rw [map_pow, map_one]
    exact ht.exponent _ (hmem x hx)
  · intro x hx a ha
    apply f.injective
    rw [map_one]
    apply ht.free _ (hmem x hx) (g⁻¹ • a)
    change ((g⁻¹ * x * (g⁻¹)⁻¹) • (g⁻¹ • a)) = _
    rw [inv_inv, mul_smul, smul_inv_smul, mul_smul, ha]

theorem coset_conjugate (q : G ⧸ Q) : Conjugate Q (stabilizer G q) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g,fun x => ?_⟩
  rw [mem_stabilizer_iff, eq_comm]
  change (g : G ⧸ Q) = ((x * g : G) : G ⧸ Q) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

theorem fixed_iff (q : G ⧸ Q) :
    q ∈ fixedPoints V (G ⧸ Q) ↔ V ≤ stabilizer G q :=
  ⟨fun h x hx => mem_stabilizer_iff.mpr (h ⟨x,hx⟩),
    fun h x => mem_stabilizer_iff.mp (h x.property)⟩

theorem Conjugate.fixedEquiv (h : Conjugate Q R) :
    Nonempty ((fixedPoints R (G ⧸ Q)) ≃ FixedCosets R) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨e,he⟩ := Small.conjugate_cosets g hg
  have hm (x : G) (a : G ⧸ R) : e (x • a) = x • e a := by
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective a
    change e ((x * k : G) : G ⧸ R) = _
    rw [he, he, mul_assoc]
    rfl
  refine ⟨(e.subtypeEquiv (p := fun a => a ∈ fixedPoints R (G ⧸ R))
    (q := fun a => a ∈ fixedPoints R (G ⧸ Q)) ?_).symm⟩
  intro a
  rw [fixed_iff, fixed_iff]
  constructor
  · intro hr x hx
    rw [mem_stabilizer_iff, ← hm, mem_stabilizer_iff.mp (hr hx)]
  · intro hr x hx
    rw [mem_stabilizer_iff]
    apply e.injective
    rw [hm, mem_stabilizer_iff.mp (hr hx)]

variable [Fintype G]

theorem stabilizer_fibre (Q R : Subgroup G) :
    (univ.filter fun q : G ⧸ Q => stabilizer G q = R).card =
      if Conjugate Q R then Nat.card (Weyl R) else 0 := by
  split
  next h =>
    have hiff (q : G ⧸ Q) : stabilizer G q = R ↔ q ∈ fixedPoints R (G ⧸ Q) := by
      rw [fixed_iff]
      refine ⟨fun he => he.ge, fun hl => (Subgroup.eq_of_le_of_card_ge hl ?_).symm⟩
      exact ((coset_conjugate q).card.trans h.card.symm).le
    simp_rw [hiff]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    obtain ⟨e⟩ := h.fixedEquiv
    exact Nat.card_congr (e.trans (Actual.fixedEquiv R))
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro q hq
    exact h ((mem_filter.mp hq).2 ▸ coset_conjugate q)

end
end CommutingLifts.LieVertices.Counting
