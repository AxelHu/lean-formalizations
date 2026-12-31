module
public import CommutingLifts.LieVerticesRelativeModel
public import CommutingLifts.LieVerticesSmithExtension

/-!
# The integral lattice is finite free and gives a Smith extension over every field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]


open Submodule

def coordinates (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Frame (⊤ : Space (ZMod p) (ZMod p × V)) (toDual (standard (ZMod p) V).plane) :=
  Classical.choice (Frame.exists_frame le_top)

scoped instance finite (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] : Module.Finite R (M p R V) :=
  Module.Finite.equiv ((coordinates p V).coords R R).symm

scoped instance free (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] : Module.Free R (M p R V) :=
  Module.Free.of_equiv ((coordinates p V).coords R R).symm

def reduce (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] : M p ℤ V →ₗ[ℤ] M p R V :=
  AddMonoidHom.toIntLinearMap
    { toFun := (standard (ZMod p) V).reduceAffine (1 : R)
      map_zero' := Subtype.ext (funext fun _ => zero_smul ℤ (1 : R))
      map_add' := fun _ _ => Subtype.ext (funext fun _ => add_smul _ _ (1 : R)) }

theorem reduce_at (f : M p ℤ V) (a : List (Space (ZMod p) (ZMod p × V))) :
    (reduce p R V f).val a = (f.val a : R) := by
  change f.val a • (1 : R) = _
  rw [zsmul_eq_mul,mul_one]

theorem reduce_action (s : Flags.Flat.Shift G V) (g : G) (f : M p ℤ V) :
    rep p R s g (reduce p R V f) = reduce p R V (rep p ℤ s g f) := rfl

theorem spans (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    ⊤ ≤ span R (Set.range (reduce p R V)) := by
  intro f _
  let T := span R (Set.range (reduce p R V))
  have hf : Cycle (⊤ : Space (ZMod p) (ZMod p × V)) (toDual (standard (ZMod p) V).plane) f.val :=
    f.property
  let Φ := fun u => ∃ g : M p R V, g ∈ T ∧ g.val = u
  have ha (r : R) (v : M p ℤ V) : Φ (fun a => v.val a • r) := by
    refine ⟨r • reduce p R V v,T.smul_mem _ (subset_span ⟨v,rfl⟩),?_⟩
    funext a
    change r * (reduce p R V v).val a = v.val a • r
    rw [reduce_at,zsmul_eq_mul,mul_comm]
  have hb : ∀ g k, Φ g → Φ k → Φ (g+k) := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨g+k,T.add_mem hg hk,rfl⟩
  obtain ⟨g,hg,he⟩ := Translations.by_integral_cycles le_top hf Φ ha hb
  exact (show g = f from Subtype.ext he) ▸ hg

theorem extension (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (V : Type)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Smith.Extension K (reduce p K V) :=
  ⟨spans p K V,(frame_rank ℤ (coordinates p V)).trans (frame_rank K (coordinates p V)).symm⟩

end Affine

end
end CommutingLifts.LieVertices.Relative
