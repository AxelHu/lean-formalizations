module
public import CommutingLifts.LieVerticesPureNorm

/-!
# A regular basis in the actual local representation of the Lie module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin MulAction Equiv
namespace Flags.Partition.Normal
open scoped Symmetry TensorProduct
open _root_.CommutingLifts.LieVertices.Small
section
private abbrev standardFinite (X : Type) [Fintype X] : Fintype (Perm X) := inferInstance
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

open scoped TensorProduct
variable [Fintype X] [fG : Fintype (Perm X)] (K : Type) [Field K] [Fact p.Prime] [CharP K p]
    (grp : IsPGroup p P) (a : X) (s : Supported P X p)

include a in
theorem flexible :
    ∃ e : Bundle K P X ≃ₗ[K] localSpace K P X,
      ∀ (g : Weyl P) (y : Sections P X) (x : OrbitCoh K P X) (v : Building K P),
        rhoLocal K grp X g (e (Pi.single y (x ⊗ₜ[K] v))) =
          e (Pi.single (onSections P g y) ((lowerAction K P X (onSlots P g) x)
            ⊗ₜ[K] (upperAction K P (linear s g) v))) := by
  have eq : fG = standardFinite X := Subsingleton.elim _ _
  subst fG
  unfold standardFinite
  exact weylModel K grp a s
end

variable {n p : ℕ} {P : Subgroup (Sn n)} [Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

open _root_.CommutingLifts.LieVertices.Regular
local notation "X" => Letter n
local notation "J" => Index P (Letter n)
local notation "Z" => OrbitCoh K P (Letter n)
local notation "W" => Building K P
local notation "Y" => Representation.asModule (localRep K grp)

def coordinates (a : X) : Bundle K P X ≃ₗ[K] Y :=
  (Classical.choose (flexible K grp a s)).trans (localRep K grp).asModuleEquiv.symm

theorem lower_dimension (hn : 1 ≤ n) :
    finrank K Z = (Nat.card J - 1).factorial := by
  let x : X := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  rw [Nat.card_eq_fintype_card]
  exact Path.dimension K (label P x)

variable (S : Sylow p (MulAut P)) (B : Grid P (Letter n))

theorem pin_action (a : X) (g : Weyl P) (j : Sections P X) (w : W) (z : Z) :
    act K (Weyl P) Y g (pin (coordinates grp s K a) j w z) =
    pin (coordinates grp s K a) (onSections P g j)
      (upperAction K P (linear s g) w) (lowerAction K P X (onSlots P g) z) := by
  rw [pin_apply,pin_apply,coordinates,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    act_apply,← Representation.asModuleEquiv_symm_map_rho]
  exact congrArg (localRep K grp).asModuleEquiv.symm
    (Classical.choose_spec (flexible K grp a s) g j z w)

abbrev restriction := (act K (Weyl P) Y).comp (unipotent s S).subtype

theorem kernel_moves (a : X) (u : unipotent s S) (j : Sections P X) (w : W) :
    ∃ k v, ∀ z, restriction grp s K S u (pin (coordinates grp s K a) j w z) =
      pin (coordinates grp s K a) k v z := by
  refine ⟨onSections P u.val j,upperAction K P (linear s u.val) w,?_⟩
  intro z
  change act K (Weyl P) Y u.val _ = _
  rw [pin_action, (inside_mem s _ _).mp u.property |>.1, map_one]
  rfl

include B in
theorem reaches (a : X) (j : Sections P X) :
    ∃ u, ∀ w z, restriction grp s K S u (pin (coordinates grp s K a) (Grid.slice B) w z) =
      pin (coordinates grp s K a) j w z := by
  obtain ⟨g,hg,h₁,h₂⟩ := Grid.realizes s B a j 1 1
  refine ⟨⟨g,(inside_mem s S.toSubgroup g).mpr ⟨h₂,by rw [h₁];exact S.toSubgroup.one_mem⟩⟩,?_⟩
  intro w z
  change act K (Weyl P) Y g _ = _
  rw [pin_action,hg,h₁,h₂,map_one,map_one]
  rfl

variable [Fintype (Weyl P)]

theorem active_slot (hn : 1 ≤ n) (a : X) :
    ∃ w, Function.Injective
      (total (restriction grp s K S) (pin (coordinates grp s K a) (Grid.slice B) w)) := by
  let : Finite (Sections P X) := Nat.finite_of_card_ne_zero
    (by rw [section_card s hn];exact pow_ne_zero _ (ne_of_gt Nat.card_pos))
  apply slot_norm _ _ _ (kernel_moves grp s K S a) (reaches grp s K S B a)
  obtain ⟨x,hx⟩ := active_kernel grp s K hn (unipotent s S)
    (inside_slots s _) (unipotent_p grp s S hn)
  let e := (localRep K grp).asModuleEquiv
  refine ⟨e.symm x,fun h => hx (e.symm.injective ?_)⟩
  rw [map_sum,map_zero]
  refine Eq.trans (sum_congr rfl fun g _ => ?_) h
  exact Representation.asModuleEquiv_symm_map_rho (localRep K grp) g.val x

theorem regular_basis (hn : 1 ≤ n) (a : X) :
    ∃ w, Function.Bijective
      (expansion (restriction grp s K S) (pin (coordinates grp s K a) (Grid.slice B) w)) := by
  obtain ⟨w,hw⟩ := active_slot grp s K S B hn a
  let : FiniteDimensional K (localRep K grp).asModule :=
    Module.Finite.of_injective (localRep K grp).asModuleEquiv.toLinearMap
      (localRep K grp).asModuleEquiv.injective
  refine ⟨w,expansion_bijective _ _ (unipotent_p grp s S hn) hw ?_⟩
  rw [lower_dimension K hn]
  exact unipotent_bound grp s S K hn

end Flags.Partition.Normal

end LieVertices

end
end CommutingLifts
