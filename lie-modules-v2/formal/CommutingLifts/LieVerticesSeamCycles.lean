module
public import CommutingLifts.LieVerticesSeamDifferential

/-!
# The two boundary ideals for concatenation of flag cochains
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

variable {D : Type} [PartialOrder D] {l m r : D} {K : Type} [Field K]

namespace Cut

variable [Fintype D]

omit [Fintype D] in
theorem flip_flip (f : Chain l r → K) : flip (flip f) = f := by
  ext x
  simp [flip,parity,← mul_assoc,← mul_pow]

theorem flip_d (f : Chain l r → K) : d K l r (flip f) = -flip (d K l r f) := by
  ext x
  simp only [Pi.neg_apply,flip,apply_d,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hn : incidence K x.val y.val = 0
  · simp [hn]
  have hp := ((incidence_ne K).mp hn).card
  have ht := card_pos.mpr (show y.val.Nonempty from ⟨l,y.property.first⟩)
  have he : parity K x = -parity K y := by
    unfold parity
    rw [show x.val.card-1 = y.val.card-1 + 1 by omega,pow_succ,mul_neg_one]
  rw [he]
  ring

omit [Fintype D] in
@[simp] theorem stitch_zero (f : Chain l m → K) : stitch f (0 : Chain m r → K) = 0 := by
  ext
  simp [stitch]

omit [Fintype D] in
@[simp] theorem zero_stitch (g : Chain m r → K) : stitch (0 : Chain l m → K) g = 0 := by
  ext
  simp [stitch]

def productMap : (Chain l m → K) →ₗ[K] (Chain m r → K) →ₗ[K] (Chain l r → K) where
  toFun f := {
    toFun := stitch f
    map_add' g h := by
      ext x
      by_cases e : m ∈ x.val <;> simp [stitch,e,mul_add]
    map_smul' a g := by
      ext x
      by_cases e : m ∈ x.val <;> simp [stitch,e,mul_left_comm] }
  map_add' f h := by
    ext g x
    by_cases e : m ∈ x.val <;> simp [stitch,e,add_mul]
  map_smul' a f := by
    ext g x
    by_cases e : m ∈ x.val <;> simp [stitch,e,mul_assoc]

theorem closed (f : Z K l m) (g : Z K m r) : d K l r (stitch f.val g.val) = 0 := by
  rw [leibniz,LinearMap.mem_ker.mp f.property,LinearMap.mem_ker.mp g.property]
  simp

theorem left_boundary (f : Chain l m → K) (g : Z K m r) :
    stitch (d K l m f) g.val ∈ LinearMap.range (d K l r) := by
  refine ⟨stitch f g.val,?_⟩
  rw [leibniz,LinearMap.mem_ker.mp g.property,stitch_zero,add_zero]

theorem right_boundary (f : Z K l m) (g : Chain m r → K) :
    stitch f.val (d K m r g) ∈ LinearMap.range (d K l r) := by
  refine ⟨stitch (flip f.val) g,?_⟩
  have he : flip (0 : Chain l m → K) = 0 := by ext; simp [flip]
  rw [leibniz,flip_flip,flip_d,LinearMap.mem_ker.mp f.property,he,neg_zero,zero_stitch,zero_add]

def sectionH (K : Type) [Field K] (l r : D) : Retraction (d K l r) :=
  (Retraction.exists_retraction (lin_sq (square K l r))).some

abbrev q {l r : D} (K : Type) [Field K] := (boundaries (d K l r)).mkQ

theorem zero_π (x : Chain l r → K) (hx : x ∈ LinearMap.range (d K l r)) :
    (sectionH K l r).π x = 0 := by
  have he : x ∈ Z K l r := by
    obtain ⟨v,rfl⟩ := hx
    change (d K l r * d K l r) v = 0
    rw [(sectionH K l r).sq]
    rfl
  let z : Z K l r := ⟨x,he⟩
  exact ((sectionH K l r).descends z).trans ((Retraction.kernel_mk _).mpr hx)
end Cut
end Flags

end LieVertices

end
end CommutingLifts
