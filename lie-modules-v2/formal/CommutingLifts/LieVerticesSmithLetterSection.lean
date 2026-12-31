module

public import CommutingLifts.LieVerticesSmithAnchor

/-!
# An integral section at each letter

Restriction of support to one first letter provides an explicit
right inverse of multiplication on the Dynkin image. Verify the
identity over the rationals and reflect it back to the lattice.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Word CommutingLifts.LieVertices.Small Dynkin Submodule

variable {n : ℕ} (a : Letter n)

def selectLetter : End ℤ (A ℤ (Sn n)) :=
  keep (fun g : Sn n => ((standard n).map g).head? = some a)

theorem selectLetter_of (g : Sn n) :
    selectLetter a (of ℤ _ g) =
      if ((standard n).map g).head? = some a then of ℤ _ g else 0 := by
  unfold selectLetter
  rw [keep_of]
  congr 1

theorem coeffMap_injective : Function.Injective (coeffMap ℚ (Sn n)) := by
  intro x y h
  ext g
  have hg := congrArg (fun z : A ℚ (Sn n) => z.coeff g) h
  simp only [coeffMap,coeff_mapRingHom,Int.coe_castRingHom] at hg
  exact Int.cast_injective hg

theorem read_select (x : A ℤ (Sn n)) :
    spell (standard n) (coeffMap ℚ (Sn n) (selectLetter a x)) =
      firstPart a (spell (standard n) (coeffMap ℚ (Sn n) x)) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have he : coeffMap ℚ (Sn n) (of ℤ _ g) = of ℚ _ g := by
      rw [of_apply,of_apply,coeffMap,mapRingHom_single,map_one]
    rw [selectLetter_of,he,spell_atom,firstPart_word]
    split
    · rw [he,spell_atom]
    rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add,map_add]
  | smul r x hx => rw [map_zsmul,map_zsmul,map_zsmul,hx,map_zsmul,map_zsmul,map_zsmul]

theorem selected_inverse (hn : 1 ≤ n) (x : integralLie n) :
    selectLetter a x.val * element ℤ n = x.val := by
  obtain ⟨y,hy⟩ := x.property
  have hy' : y * element ℤ n = x.val := hy
  let u : lie ℚ n := ⟨coeffMap ℚ _ x.val,mem_span_singleton.mpr
    ⟨coeffMap ℚ _ y,by
      change coeffMap ℚ _ y * omegaElement ℚ n = coeffMap ℚ _ x.val
      rw [← hy',map_mul,cast_element]⟩⟩
  have ha : readLie ℚ n u ∈ anchor ℚ a (standard n) := by
    apply read_induction hn _ u
    intro v hv
    exact move (straighten (hv.mem_iff.mpr (complete a))) hv
  apply coeffMap_injective
  apply spell_faithful
  rw [map_mul,cast_element,bracket_spell hn,read_select]
  exact bracket_firstPart (distinct n) ha

end
end CommutingLifts.LieVertices.Smith
