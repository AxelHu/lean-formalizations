module
public import CommutingLifts.LieProportionsSubstitution

/-!
# The blocks of tensors on distinct letters and their exact rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra Module

variable {K A : Type} [Field K] {n : ℕ} [Fintype A]

abbrev Supports (A : Type) [Fintype A] (n : ℕ) := ↥(univ.powersetCard n : Finset (Finset A))

theorem count_supports (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (Supports A n) = (Fintype.card A).choose n := by
  unfold Supports
  rw [Fintype.card_coe, card_powersetCard, card_univ]

def enumerate (S : Supports A n) : Fin n ≃ ↥S.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, (mem_powersetCard.mp S.property).2])

def listOf (S : Supports A n) (i : Fin n) : A := enumerate S i

theorem list_injective (S : Supports A n) : Function.Injective (listOf S) :=
  Subtype.val_injective.comp (enumerate S).injective

theorem list_letters (S : Supports A n) : letters (listOf S) = S.val := by
  ext a
  rw [letters, mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (enumerate S i).property
  · intro ha
    exact ⟨(enumerate S).symm ⟨a,ha⟩, mem_univ _, congrArg Subtype.val
      ((enumerate S).apply_symm_apply _)⟩

theorem list_covers {w : Fin n → A} (hw : Function.Injective w) :
    ∃ (S : Supports A n) (g : Perms n), w = listOf S ∘ g := by
  let S : Supports A n := ⟨letters w, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [letters, card_image_of_injective _ hw, card_univ, Fintype.card_fin]⟩⟩
  let e (i : Fin n) : ↥S.val := ⟨w i, mem_image_of_mem w (mem_univ i)⟩
  have he : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨fun _ _ h => hw (congrArg Subtype.val h), Fintype.card_congr (enumerate S)⟩
  refine ⟨S, (Equiv.ofBijective e he).trans (enumerate S).symm, ?_⟩
  exact funext fun i => (congrArg Subtype.val ((enumerate S).apply_symm_apply (e i))).symm

omit [Fintype A] in
theorem sub_support (w u : Fin n → A) (h : letters w ≠ letters u) (a : Regular K n) :
    substitute w a u = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have hn : w ∘ g ≠ u := fun he => h ((letters_perm w g).symm.trans (congrArg letters he))
    rw [sub_perm, basisWord, Finsupp.single_apply, ite_eq_right hn.symm]
  | add a b ha hb => rw [map_add, add_apply, ha, hb, add_zero]
  | smul r a ha => rw [map_smul, _root_.smul_apply, ha, smul_zero]

/-- The disjoint-support embedding of one copy of the regular module per
unordered set of n letters. -/
def assemble (A : Type) [Fintype A] :
    (Supports A n → Regular K n) →ₗ[K] Tensors K A n :=
  ∑ S, (substitute (listOf S)).comp (LinearMap.proj S)

theorem assemble_apply (r : Supports A n → Regular K n) :
    assemble A r = ∑ S, substitute (listOf S) (r S) :=
  LinearMap.sum_apply _ _ _

theorem assemble_at (r : Supports A n → Regular K n) (S : Supports A n) (g : Perms n) :
    assemble A r (listOf S ∘ g) = (r S).coeff g := by
  rw [assemble_apply, _root_.sum_apply, sum_eq_single_of_mem S (mem_univ _)]
  · have hi : Function.Injective (fun h : Perms n => listOf S ∘ h) :=
      fun _ _ he => Equiv.ext fun i => list_injective S (congrFun he i)
    exact Finsupp.mapDomain_apply_of_injective hi (r S).coeff g
  · intro T _ h
    apply sub_support
    rw [letters_perm, list_letters, list_letters]
    exact mt Subtype.ext h

theorem assemble_injective : Function.Injective (assemble A (K := K) (n := n)) := by
  intro a b h
  funext S
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  rw [← assemble_at, ← assemble_at, h]

theorem assemble_place (r : Supports A n → Regular K n) (a : Regular K n) :
    place A a (assemble A r) = assemble A (fun S => r S * a) := by
  rw [assemble_apply, map_sum, assemble_apply]
  exact sum_congr rfl fun S _ => sub_place _ _ _

/-- The image of every distinct-letter block is a copy of the labelled image. -/
def allDistinct (A : Type) [Fintype A] (a : Regular K n) :
    (Supports A n → (LinearMap.mulRight K a).range) →ₗ[K] Tensors K A n :=
  (assemble A).comp (LinearMap.pi fun S =>
    (LinearMap.mulRight K a).range.subtype.comp (LinearMap.proj S))

theorem distinct_image (A : Type) [Fintype A] (a : Regular K n) :
    ((place A a).comp (assemble A)).range = (allDistinct A a).range := by
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨fun S => (LinearMap.mulRight K a).rangeRestrict (r S), (assemble_place r a).symm⟩
  · rintro ⟨x, rfl⟩
    choose r hr using fun S => (x S).property
    refine ⟨r, ?_⟩
    rw [LinearMap.comp_apply, assemble_place]
    exact congrArg (assemble A) (funext hr)

theorem distinct_rank (A : Type) [Fintype A] (a : Regular K n) :
    finrank K ((place A a).comp (assemble A)).range =
    (Fintype.card A).choose n * labelledRank a := by
  have hi : Function.Injective (allDistinct A a) :=
    fun _ _ h => funext fun S => Subtype.ext (congrFun (assemble_injective h) S)
  let : FiniteDimensional K (Regular K n) := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  rw [distinct_image, LinearMap.finrank_range_of_inj hi, finrank_pi_fintype]
  simp only [sum_const, card_univ, smul_eq_mul, count_supports]
  rfl

end Place

end LieProportions

end
end CommutingLifts
