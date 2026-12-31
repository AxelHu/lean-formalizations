module
public import CommutingLifts.LieVerticesRelativeIntervalShort
public import CommutingLifts.LieVerticesRelativeFixedAction

/-!
# The least-rank deletion and the modular endpoint in the underlying direction space
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


abbrev shorter (A : Type) [AddCommGroup A] [Module R A] (U : Submodule (ZMod p) V) :=
  truncated R A (⊤ : Space (ZMod p) V) (toDual U)

def shortFactor (A : Type) [AddCommGroup A] [Module R A] (U : Submodule (ZMod p) V) :
    (standard (ZMod p) V).shortDirections R A (direction p U) ≃ₗ[R]
      shorter p R A U :=
  (interval (snd_onto p) (snd_axis p)).readShort R A (D := toDual U)
    (congrArg toDual (snd_direction p U))

abbrev secondMoves (U : Submodule (ZMod p) V) :=
  (standard (ZMod p) V).action (into_plane p U) (into_plane p U)

def secondNorm (U : Submodule (ZMod p) V) :=
  letI := Fintype.ofFinite (direction p U)
  (secondMoves p U).norm R R

def secondQuotient (hp : (p : R) = 0) (U : Submodule (ZMod p) V) :
    Subquotient (A := ↥(relative R (direction p U))) ((secondMoves p U).fixed R R)
      (LinearMap.range (secondNorm p R U)) ≃ₗ[R] shorter p R R U :=
  letI := Fintype.ofFinite (direction p U)
  ((standard (ZMod p) V).secondQuotient R (by rw [ZMod.card,hp]) (into_plane p U)).trans
    (shortFactor p R R U)

abbrev ordinary (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :=
  truncated R R (⊤ : Space (ZMod p) V) ⊥

def readOrdinary (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    (standard (ZMod p) V).linearBuilding R ≃ₗ[R] ordinary p R V :=
  (interval (snd_onto p) (snd_axis p)).readShort R R (D := ⊥)
    (interval (snd_onto p) (snd_axis p)).low

theorem all_fixed (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    fixed p R (⊤ : Submodule (ZMod p) V) =
      (standard (ZMod p) V).invariants R (U := (standard (ZMod p) V).plane) le_rfl := by
  ext x
  rw [fixed_iff,Origin.invariants,Translations.fixed_iff]
  constructor
  · intro hx w
    obtain ⟨v,rfl⟩ := (parameter p V).surjective w
    exact hx ⟨v,trivial⟩
  · intro hx v
    exact hx (parameter p V v.val)

def modularFull (hp : (p : R) = 0) (ha : 0 < finrank (ZMod p) V) :
    fixed p R (⊤ : Submodule (ZMod p) V) ≃ₗ[R] ordinary p R V :=
  letI := Fintype.ofFinite (standard (ZMod p) V).plane
  (LinearEquiv.ofEq _ _ (all_fixed p R V)).trans
    (((standard (ZMod p) V).fullModular R (by rw [ZMod.card,hp])
      (by rwa [← (parameter p V).finrank_eq])).trans (readOrdinary p R V))

theorem all_integral (ha : 0 < finrank (ZMod p) V) :
    fixed p ℤ (⊤ : Submodule (ZMod p) V) = ⊥ := by
  rw [all_fixed]
  let := Fintype.ofFinite (standard (ZMod p) V).plane
  exact (standard (ZMod p) V).full_integral (by rwa [← (parameter p V).finrank_eq])

theorem all_norm (ha : 0 < finrank (ZMod p) V) :
    norm p R (⊤ : Submodule (ZMod p) V) = 0 := by
  rw [← LinearMap.range_eq_bot,eq_bot_iff]
  intro f hf
  let U := (⊤ : Submodule (ZMod p) V)
  let w : LinearMap.range (norm p R U) := ⟨f,hf⟩
  suffices w = 0 from congrArg Subtype.val this
  apply (normFactors p R U).injective
  rw [map_zero]
  generalize (normFactors p R U) w = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have hb : b = 0 := cone_vanish (E := (⊤ : Space (ZMod p) V)) (by rw [dim_top]; exact ha) b
    rw [hb,TensorProduct.tmul_zero]
  | add u v hu hv => rw [hu,hv,add_zero]

end Affine

end
end CommutingLifts.LieVertices.Relative
