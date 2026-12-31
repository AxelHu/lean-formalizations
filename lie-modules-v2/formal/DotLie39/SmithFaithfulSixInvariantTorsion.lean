import DotLie39.SmithFaithfulSixCyclotomic

/-! Pair the actual 2- and 3-primary columns by the finite CRT.
The resulting direct product is the invariant-factor torsion group,
without relying on a particular algorithm's choice of diagonal bases. -/
namespace DotLie39.SmithFaithfulSix
open CommutingLifts LieVertices NumberField
open scoped Classical

noncomputable section

def residueSixCRT : ZMod 6 ≃ₗ[ℤ] ZMod 2 × ZMod 3 :=
  (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv.toIntLinearEquiv

/-- Split the original finite coordinate set into consecutive blocks.
The generic lemma avoids unfolding any concrete ZMod module instance. -/
def splitFinZ (U : Type) [AddCommGroup U] (m n : ℕ) :
    (Fin (m+n) → U) ≃ₗ[ℤ] (Fin m → U) × (Fin n → U) where
  toFun a := (fun i => a (Fin.castAdd n i),fun j => a (Fin.natAdd m j))
  invFun a i := Fin.addCases a.1 a.2 i
  left_inv a := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  right_inv a := Prod.ext (by funext i; simp) (by funext j; simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairFunctionsZ (I U V : Type) [AddCommGroup U] [AddCommGroup V] :
    ((I → U) × (I → V)) ≃ₗ[ℤ] (I → U × V) where
  toFun a i := (a.1 i,a.2 i)
  invFun a := (fun i => (a i).1,fun i => (a i).2)
  left_inv a := by cases a; rfl
  right_inv a := by funext i; exact Prod.eta _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Four unpaired factors of order 2 and two genuinely paired factors
of order 6. All maps are actual integer-linear equivalences. -/
def invariantTorsionSix :
    ((Fin 6 → ZMod 2) × (Fin 2 → ZMod 3)) ≃ₗ[ℤ]
      ((Fin 4 → ZMod 2) × (Fin 2 → ZMod 6)) :=
  let e1 := (splitFinZ (ZMod 2) 4 2).prodCongr (LinearEquiv.refl ℤ (Fin 2 → ZMod 3))
  let e2 := LinearEquiv.prodAssoc ℤ (Fin 4 → ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 3)
  let e3 := (pairFunctionsZ (Fin 2) (ZMod 2) (ZMod 3)).trans
    (LinearEquiv.piCongrRight (fun _ => residueSixCRT.symm))
  e1.trans (e2.trans ((LinearEquiv.refl ℤ (Fin 4 → ZMod 2)).prodCongr e3))

variable (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]

theorem faithful_cyclotomic_invariant_torsion :
    Nonempty (Submodule.torsion (𝓞 F) ((Normalized → 𝓞 F) ⧸ (faithfulOperator F).range)
      ≃ₗ[ℤ] (Fin 4 → ZMod 2) × (Fin 2 → ZMod 6)) := by
  obtain ⟨e⟩ := faithful_cyclotomic_torsion F
  exact ⟨e.trans invariantTorsionSix⟩

end
end DotLie39.SmithFaithfulSix
