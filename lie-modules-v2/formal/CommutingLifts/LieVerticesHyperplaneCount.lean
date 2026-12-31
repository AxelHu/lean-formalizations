module
public import Mathlib.FieldTheory.Finiteness
public import CommutingLifts.LieVerticesFlatEquation
public import CommutingLifts.LieVerticesCellCount

/-!
# Counting the complements of a point by normalized equations without choosing a basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

namespace Hyperplane
variable {A : AffineSubspace R V} {x : V} (hx : x ∈ A)


theorem unique : Function.Injective (make hx) := by
  intro f g he
  have h : locus x f.val = locus x g.val := congrArg Subtype.val he
  have hk : LinearMap.ker (f.val - g.val) = ⊤ := by
    apply generated f.property
    intro v hv
    have e := (test x f.val v).mpr hv
    rw [h,test] at e
    rw [LinearMap.mem_ker,LinearMap.sub_apply,hv,e,sub_self]
  exact Subtype.ext (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hk))

theorem disjoint (y : Complement ⊥ ({x} : AffineSubspace R V) A) : x ∉ y.val := by
  intro hh
  have : x ∈ y.val ⊓ ({x} : AffineSubspace R V) := ⟨hh,AffineSubspace.mem_singleton x⟩
  rw [y.property.2] at this
  exact notMem_bot R V x this

variable [FiniteDimensional R V]

theorem less (y : Complement ⊥ ({x} : AffineSubspace R V) A) :
    level y.val + 1 = level A :=
  (increment y.val (disjoint y)).trans (congrArg level y.property.1)

theorem onto (h : 1 < level A) : Function.Surjective (make hx) := by
  intro y
  have hy : y.val ≠ ⊥ := by
    intro e
    have k := less (x := x) (A := A) y
    rw [e,empty] at k
    omega
  obtain ⟨b,hb⟩ := y.val.nonempty_iff_ne_bot.mpr hy
  let π := y.val.direction.mkQ
  have hz : π (b-x) ≠ 0 := by
    intro he
    have he' : b-x ∈ y.val.direction := by rwa [← Submodule.ker_mkQ y.val.direction,
      LinearMap.mem_ker]
    apply disjoint y
    apply (vsub_right_mem_direction_iff_mem hb x).mp
    simpa using y.val.direction.neg_mem he'
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one R hz
  let f : Form A := (l.comp π).comp A.direction.subtype
  have le : y.val ≤ A := le_sup_left.trans_eq y.property.1
  have ht : ∀ u, ∀ hu : u ∈ y.val, f ⟨u-x,vsub_mem_direction (le hu) hx⟩ = 1 := by
    intro u hu
    have he : π (u-x) = π (b-x) := by
      rw [← sub_eq_zero,← map_sub,sub_sub_sub_cancel_right]
      apply LinearMap.mem_ker.mp
      change u-b ∈ y.val.direction.mkQ.ker
      rw [Submodule.ker_mkQ]
      exact vsub_mem_direction hu hb
    change l (π (u-x)) = 1
    rw [he,hl]
  have ne : f ≠ 0 := by
    intro z
    have := ht b hb
    rw [z] at this
    exact zero_ne_one this
  refine ⟨⟨f,ne⟩,(Ranked.anti level increasing (less (x := x) (A := A)) y _ ?_).symm⟩
  intro u hu
  exact mem.mpr ⟨⟨u-x,vsub_mem_direction (le hu) hx⟩,ht u hu,by change x+(u-x) = u; abel⟩

open scoped Flags.Complement

include hx in
theorem count [Fintype R] [Finite V] (h : 1 < level A) :
    Fintype.card (Complement ⊥ ({x} : AffineSubspace R V) A) =
      Fintype.card R ^ finrank R A.direction - 1 := by
  let : Finite (Form A) := Finite.of_injective (fun f : Form A => (f : A.direction → R))
    (fun _ _ h => LinearMap.ext fun y => congrFun h y)
  let : Fintype (Form A) := Fintype.ofFinite _
  have one : Fintype.card {f : Form A // f = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0,rfl⟩,fun y => Subtype.ext y.property⟩
  rw [← Fintype.card_congr (Equiv.ofBijective (make hx) ⟨unique hx,onto hx h⟩),
    Fintype.card_subtype_compl (fun f => f = 0),one,Module.card_eq_pow_finrank (K := R)]
  simp only [Form,Subspace.dual_finrank_eq]

end Hyperplane
end Flags.Flat

end LieVertices

end
end CommutingLifts
