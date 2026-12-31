module
public import CommutingLifts.LieVerticesIdealNorm

/-!
# Pair permutations inside the actual Weyl group of a fixed-point-free involution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

variable {G : Type} [Group G] {P : Subgroup G}

abbrev Weyl (P : Subgroup G) := NormGroup P ⧸ P.subgroupOf (NormGroup P)

def toWeyl (P : Subgroup G) : NormGroup P →* Weyl P :=
  QuotientGroup.mk' (P.subgroupOf (NormGroup P))

variable [Fintype G]

/-- The indexing bijection for the norm, with the representatives used in transfer. -/
def fixedEquiv (P : Subgroup G) : FixedCosets P ≃ Weyl P :=
  Equiv.ofBijective (fun q => toWeyl P (normalRep q)) (by
    constructor
    · intro x y h
      have he : QuotientGroup.mk (s := P) (rep x.val) = QuotientGroup.mk (s := P) (rep y.val) :=
        QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h))
      exact Subtype.ext (by simpa only [rep_mk] using he)
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let x : FixedCosets P := ⟨g.val,
        Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mpr g.property⟩
      refine ⟨x, ?_⟩
      apply QuotientGroup.eq.mpr
      apply Subgroup.mem_subgroupOf.mpr
      exact QuotientGroup.eq.mp (rep_mk (g.val : G ⧸ P)))

open Dynkin Equiv

/-- A labelling by eight ordered pairs. All choices are conjugate. -/
def label : (Letter 8 × Bool) ≃ Letter 16 := Fintype.equivOfCardEq (by decide)

def flipBit : Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

def flip : Sn 16 := label.permCongr ((Equiv.refl _).prodCongr flipBit)

def blocks : Sn 8 →* Sn 16 where
  toFun g := label.permCongr (g.prodCongr (Equiv.refl _))
  map_one' := by apply Equiv.ext; intro x; rw [permCongr_apply]; exact label.apply_symm_apply x
  map_mul' g h := by
    apply Equiv.ext
    intro x
    rw [Perm.mul_apply, permCongr_apply, permCongr_apply, permCongr_apply,
      label.symm_apply_apply]
    rfl

theorem flip_label (i : Letter 8) (b : Bool) : flip (label (i,b)) = label (i,!b) := by
  rw [flip, permCongr_apply, label.symm_apply_apply]
  rfl

theorem blocks_label (g : Sn 8) (i : Letter 8) (b : Bool) :
    blocks g (label (i,b)) = label (g i,b) := by
  change label.permCongr _ _ = _
  rw [permCongr_apply, label.symm_apply_apply]
  rfl

theorem flip_free (x : Letter 16) : flip x ≠ x := by
  obtain ⟨⟨i,b⟩, rfl⟩ := label.surjective x
  rw [flip_label, Ne, label.injective.eq_iff]
  cases b <;> simp

theorem flip_square : flip * flip = 1 := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i,b⟩, rfl⟩ := label.surjective x
  rw [Perm.mul_apply, flip_label, flip_label, Bool.not_not]
  rfl

def pairs : Subgroup (Sn 16) where
  carrier := {g | g = 1 ∨ g = flip}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g h (rfl | rfl) (rfl | rfl) <;> simp [flip_square]
  inv_mem' := by
    rintro g (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right flip_square)

theorem pairs_ne_bot : pairs ≠ ⊥ := by
  intro h
  have hm : flip ∈ pairs := Or.inr rfl
  rw [h, Subgroup.mem_bot] at hm
  exact flip_free (label (⟨1, by decide⟩,false)) (by rw [hm]; rfl)

theorem blocks_normalize (g : Sn 8) : blocks g ∈ NormGroup pairs := by
  have hh : blocks g * flip = flip * blocks g := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i,b⟩, rfl⟩ := label.surjective x
    rw [Perm.mul_apply, Perm.mul_apply, flip_label, blocks_label, blocks_label, flip_label]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  change x = 1 ∨ x = flip ↔ _ = 1 ∨ _ = flip
  have hc (y : Sn 16) : blocks g * x * (blocks g)⁻¹ = y ↔ blocks g * x = y * blocks g :=
    mul_inv_eq_iff_eq_mul
  have h1 : 1 * blocks g = blocks g * 1 := by rw [one_mul, mul_one]
  rw [hc, hc, ← hh, h1, mul_right_inj, mul_right_inj]

def inclusion : Sn 8 →* Weyl pairs :=
  (toWeyl pairs).comp (blocks.codRestrict (NormGroup pairs) blocks_normalize)

theorem inclusion_injective : Function.Injective inclusion := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have h : blocks g = 1 ∨ blocks g = flip :=
    Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hg)
  apply Equiv.ext
  intro i
  have h' := blocks_label g i false
  rcases h with h | h
  · rw [h, Perm.one_apply] at h'
    exact (congrArg Prod.fst (label.injective h')).symm
  · rw [h, flip_label] at h'
    exact (congrArg Prod.fst (label.injective h')).symm

end Actual

end LieVertices

end
end CommutingLifts
