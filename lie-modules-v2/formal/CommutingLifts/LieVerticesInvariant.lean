module
public import CommutingLifts.LieVerticesFrattini

/-!
# Set partitions, invariant partitions and the orbit join by a single translation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags
namespace Partition

variable {G X : Type} [Group G] [MulAction G X]

def translate (g : G) : Setoid X ≃o Setoid X where
  toFun := Setoid.comap (g⁻¹ • ·)
  invFun := Setoid.comap (g • ·)
  left_inv r := Setoid.ext fun x y => by
    change r (g⁻¹ • g • x) (g⁻¹ • g • y) ↔ _
    simp
  right_inv r := Setoid.ext fun x y => by
    change r (g • g⁻¹ • x) (g • g⁻¹ • y) ↔ _
    simp
  map_rel_iff' := by
    intro r s
    constructor
    · intro h x y e
      have he : r (g⁻¹ • g • x) (g⁻¹ • g • y) := by simpa using e
      have ht : s (g⁻¹ • g • x) (g⁻¹ • g • y) := h (x := g • x) (y := g • y) he
      simpa using ht
    · exact fun h _ _ e => h e

scoped instance action : Symmetry G (Setoid X) where
  relabel := translate
  identity r := Setoid.ext fun x y => by
    change r ((1 : G)⁻¹ • x) ((1 : G)⁻¹ • y) ↔ _
    simp
  product g h r := Setoid.ext fun x y => by
    change r ((g*h)⁻¹ • x) ((g*h)⁻¹ • y) ↔ r (h⁻¹ • g⁻¹ • x) (h⁻¹ • g⁻¹ • y)
    simp only [mul_inv_rev,mul_smul]

open scoped Symmetry

abbrev Inv (P : Subgroup G) (X : Type) [MulAction G X] := ↥(Symmetry.stable P (Setoid X))

variable {P : Subgroup G}

theorem move (s : Inv P X) (g : P) {i j : X} (h : s.val i j) : s.val (g • i) (g • j) := by
  have ht := s.property g⁻¹
  change Setoid.comap (fun x => (g.val⁻¹)⁻¹ • x) s.val = s.val at ht
  rw [inv_inv] at ht
  exact (Setoid.ext_iff.mp ht i j).mpr h

def pack (s : Setoid X) (h : ∀ (g : P) i j, s i j → s (g • i) (g • j)) :
    Inv P X :=
  ⟨s,fun g => Setoid.ext fun i j => by
    change s (g⁻¹ • i) (g⁻¹ • j) ↔ s i j
    exact ⟨fun hi => by simpa using h g _ _ hi,h g⁻¹ i j⟩⟩

def orbitPart (P : Subgroup G) (X : Type) [MulAction G X] : Inv P X :=
  pack (orbitRel P X) fun g _ _ h => by
    obtain ⟨u,rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g*u*g⁻¹, by simp [mul_smul]⟩)

theorem adjacent (g : P) (i : X) : (orbitPart P X).val (g • i) i :=
  orbitRel_apply.mpr (mem_orbit _ _)

def spread (s : Inv P X) : Inv P X :=
  pack ⟨fun i j => ∃ g : P, s.val (g • i) j,by
    constructor
    · exact fun i => ⟨1,by simp⟩
    · rintro i j ⟨g,hg⟩
      exact ⟨g⁻¹,by simpa using move s g⁻¹ (s.val.symm hg)⟩
    · rintro i j k ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨h*g,by rw [mul_smul]; exact s.val.trans (move s h hg) hh⟩⟩
    (by
      rintro g i j ⟨u,hu⟩
      exact ⟨g*u*g⁻¹,by simpa [mul_smul] using move s g hu⟩)

theorem joined (s : Inv P X) : s ⊔ orbitPart P X = spread s := by
  apply le_antisymm
  · apply sup_le
    · exact fun _ _ h => ⟨1,by simpa using h⟩
    · intro i j h
      obtain ⟨g,rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      exact ⟨g⁻¹,by simp⟩
  · let t := s ⊔ orbitPart P X
    rintro i j ⟨g,hg⟩
    exact t.val.trans (t.val.symm ((show orbitPart P X ≤ t from le_sup_right) (adjacent g i)))
      ((show s ≤ t from le_sup_left) hg)

end Partition
end Flags

end LieVertices

end
end CommutingLifts
