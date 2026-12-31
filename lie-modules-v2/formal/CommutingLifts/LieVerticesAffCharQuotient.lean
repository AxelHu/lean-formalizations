module
public import CommutingLifts.LieVerticesAffCharSpectrum
public import CommutingLifts.LieVerticesTranslationKernel

/-!
# The character kernel and the regular quotient translation space
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Module
open scoped Flags.Flat.Shift

variable {G V R : Type} [Group G] [AddCommGroup V] [CommRing R] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (χ : G →* Rˣ)

abbrev hyperplane (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] : Submodule (ZMod p) V :=
  s.span (ZMod p) χ.ker

def restricted : Flags.Flat.Shift χ.ker (hyperplane s χ p) where
  move k := ⟨s.move k.val,s.part (ZMod p) χ.ker k⟩
  add k l := Subtype.ext (s.add k.val l.val)

include hs in
theorem restricted_regular : Function.Bijective (restricted (p := p) s χ).move := by
  constructor
  · exact fun _ _ he => Subtype.ext (hs.1 (congrArg Subtype.val he))
  intro v
  obtain ⟨x,hx⟩ := hs.2 v.val
  have hmem : x ∈ χ.ker :=
    (s.contains_iff χ.ker (p := p) hs.1 x).mp (hx.symm ▸ v.property)
  exact ⟨⟨x,hmem⟩,Subtype.ext hx⟩

def quotientShift : Flags.Flat.Shift (G ⧸ χ.ker) (V ⧸ hyperplane s χ p) :=
  let f : G →* Multiplicative (V ⧸ hyperplane s χ p) :=
    { toFun := fun x => Multiplicative.ofAdd ((hyperplane s χ p).mkQ (s.move x))
      map_one' := by simp [s.one]
      map_mul' := fun x y => by rw [s.add,map_add]; rfl }
  have h : χ.ker ≤ f.ker := by
    intro x hx
    change (hyperplane s χ p).mkQ (s.move x) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact s.part (ZMod p) χ.ker ⟨x,hx⟩
  let b := QuotientGroup.lift _ f h
  ⟨fun c => (b c).toAdd,fun c e => by rw [map_mul]; rfl⟩

theorem shift_mk (g : G) :
    (quotientShift (p := p) s χ).move (g : G ⧸ χ.ker) = (hyperplane s χ p).mkQ (s.move g) :=
  rfl

include hs in
theorem quotient_regular : Function.Bijective (quotientShift (p := p) s χ).move := by
  let q := quotientShift (p := p) s χ
  constructor
  · intro x y he
    have hz : q.move (x*y⁻¹) = 0 := by
      rw [q.add,q.inv,add_neg_eq_zero]
      exact he
    apply mul_inv_eq_one.mp
    generalize x*y⁻¹ = w at *
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [← s.contains_iff χ.ker (p := p) hs.1,← Submodule.ker_mkQ (s.span (ZMod p) χ.ker)]
    exact hz
  · intro v
    obtain ⟨x,rfl⟩ := (hyperplane s χ p).mkQ_surjective v
    obtain ⟨g,rfl⟩ := hs.2 x
    exact ⟨(g : G ⧸ χ.ker),rfl⟩

end
end CommutingLifts.LieVertices.AffChar
