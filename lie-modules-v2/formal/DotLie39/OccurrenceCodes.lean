import DotLie39.RankReadout
import CommutingLifts.LieVerticesSmallCount

/-!
# Isomorphism-class codes for actual projective-free summand occurrences

The class code is a surjective map whose equal fibres are precisely actual
module isomorphism, so cardinality of its codomain really counts classes.
Different positive vertex strata cannot have isomorphic summands: both
orders are intrinsic by the original trace criterion.
-/
namespace DotLie39

open CommutingLifts LieVertices Actual Dynkin Labels Packed
open Module
open scoped Classical

noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
variable (D : Parts K (Sn n) (lie K n) ι)
local notation "R" => GroupRing K n

structure OccurrenceCode (P : Subgroup (Sn n)) (m : ℕ) where
  classify : D.Occurs P → Fin m
  onto : Function.Surjective classify
  same : ∀ x y, classify x = classify y ↔ Nonempty (D.summand x.val ≃ₗ[R] D.summand y.val)

theorem isomorphic_vertex_order {P Q : Subgroup (Sn n)} {i j : ι}
    (hp : Vertex K P (D.summand i)) (hq : Vertex K Q (D.summand j))
    (h : Nonempty (D.summand i ≃ₗ[R] D.summand j)) : Nat.card P = Nat.card Q := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  have hP := (D.vertex_iff P i).mp hp
  have hQ := (D.vertex_iff Q j).mp hq
  obtain ⟨f⟩ := h
  have h₁ : Same (D.p i) (D.p j) :=
    ((D.summandRet i).projector_same (D.summandRet j)).mpr ⟨f⟩
  have h₂ : Same (D.p j) (D.p i) :=
    ((D.summandRet j).projector_same (D.summandRet i)).mpr ⟨f.symm⟩
  exact le_antisymm
    (Small.vertex_card_le (D.prim i).idem hP (Small.trace_same hQ.1 h₂ (D.prim i).idem))
    (Small.vertex_card_le (D.prim j).idem hQ (Small.trace_same hP.1 h₁ (D.prim j).idem))

/-- Empty or singleton actual stratum: every occurrence is its own class. -/
def code_small (P : Subgroup (Sn n)) (m : ℕ)
    (hc : Fintype.card (D.Occurs P) = m) (hm : m ≤ 1) : OccurrenceCode D P m := by
  let e : D.Occurs P ≃ Fin m := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin m).symm)
  let : Subsingleton (D.Occurs P) := Fintype.card_le_one_iff_subsingleton.mp (hc ▸ hm)
  refine ⟨e,e.surjective,fun x y=>⟨?_,?_⟩⟩
  · intro hx
    have hxy := e.injective hx
    subst y
    exact ⟨LinearEquiv.refl _ _⟩
  · intro _
    exact congrArg e (Subsingleton.elim x y)

variable {P : Subgroup (Sn n)} {t p : ℕ} [Fact p.Prime] [CharP K p]

/-- From a fully identified table, make the precisely supported class code
of the *actual* catalogue, including zero multiplicity rows. -/
def code_of_label_table (a : Catalogue.ListAt t P D) {l k : ℕ}
    (entry : Fin l → Entry) (e : Fin l ≃ Shapes t p)
    (h : ∀ i, Known K (entry i) (e i))
    (hc : Fintype.card {i : Fin l // 0 < (entry i).copies} = k) :
    OccurrenceCode D P k := by
  let f (x : D.Occurs P) : {i : Fin l // 0 < (entry i).copies} :=
    ⟨e.symm (name p a x),by
      have hpos := (support_eq_positive_count K a (name p a x)).mp ⟨x,rfl⟩
      rw [← (h (e.symm (name p a x))).mult, Equiv.apply_symm_apply]
      exact hpos⟩
  have hsurj : Function.Surjective f := by
    intro i
    have hp : 0 < count K (e i.val) := (h i.val).mult.symm ▸ i.property
    obtain ⟨x,hx⟩ := (support_eq_positive_count K a (e i.val)).mpr hp
    exact ⟨x,Subtype.ext (by simp [f,hx])⟩
  let E : {i : Fin l // 0 < (entry i).copies} ≃ Fin k :=
    Fintype.equivOfCardEq (hc.trans (Fintype.card_fin k).symm)
  refine ⟨E ∘ f,E.surjective.comp hsurj,?_⟩
  intro x y
  change E (f x) = E (f y) ↔ _
  rw [E.injective.eq_iff]
  constructor
  · intro he
    exact (same_name p a x y).mp (e.symm.injective (congrArg Subtype.val he))
  · intro he
    exact Subtype.ext (congrArg e.symm ((same_name p a x y).mpr he))

open Small.Selected Small.Representatives

structure GlobalCode (m : ℕ) where
  classify : Nonprojects D → Fin m
  onto : Function.Surjective classify
  same : ∀ x y, classify x = classify y ↔ Nonempty (D.summand x.val ≃ₗ[R] D.summand y.val)

/-- Assemble the actual nonprojective occurrence classes across disjoint
positive vertex orders. No isomorphism or count of the original summands
is pre-assumed. The only coverage input is the original Covers assertion. -/
def glue_occurrence_codes {b : ℕ} (Q : Fin b → Subgroup (Sn n))
    (hne : ∀ i, Q i ≠ ⊥) (hord : Function.Injective (fun i => Nat.card (Q i)))
    (hc : Covers D Q p) (m : Fin b → ℕ)
    (c : ∀ i, OccurrenceCode D (Q i) (m i)) :
    GlobalCode D (∑ i, m i) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let e := occurrences D Q hne p hord hc
  let f (x : Σ i, D.Occurs (Q i)) : Σ i, Fin (m i) := ⟨x.1,(c x.1).classify x.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨i,y⟩
    obtain ⟨x,hx⟩ := (c i).onto y
    exact ⟨⟨i,x⟩,congrArg (Sigma.mk i) hx⟩
  have hs (x y : Σ i, D.Occurs (Q i)) :
      f x = f y ↔ Nonempty (D.summand x.2.val ≃ₗ[R] D.summand y.2.val) := by
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    constructor
    · intro h
      have hij := congrArg Sigma.fst h
      change i = j at hij
      subst j
      exact ((c i).same x y).mp (eq_of_heq (Sigma.mk.inj h).2)
    · intro h
      have hij := hord (isomorphic_vertex_order D x.property y.property h)
      subst j
      exact congrArg (Sigma.mk i) (((c i).same x y).mpr h)
  let E : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma])
  refine ⟨E ∘ f ∘ e.symm, E.surjective.comp (hf.comp e.symm.surjective),?_⟩
  intro x y
  obtain ⟨X,rfl⟩ := e.surjective x
  obtain ⟨Y,rfl⟩ := e.surjective y
  change E (f (e.symm (e X))) = E (f (e.symm (e Y))) ↔ _
  simp only [Equiv.symm_apply_apply,E.injective.eq_iff]
  exact hs X Y

end
end DotLie39
