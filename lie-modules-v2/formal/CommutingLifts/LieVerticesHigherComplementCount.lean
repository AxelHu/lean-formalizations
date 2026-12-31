module

public import CommutingLifts.LieVerticesHigherGraphs

/-!
# Counting the possible complements under a split line extension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

def dualProd : ((G × B) →* B) ≃ ((G →* B) × (B →* B)) where
  toFun f := (f.comp (MonoidHom.inl G B),f.comp (MonoidHom.inr G B))
  invFun x := x.1.coprod x.2
  left_inv := by
    intro f
    apply MonoidHom.ext
    rintro ⟨g,b⟩
    change f (g,1) * f (1,b) = f (g,b)
    rw [← map_mul]
    simp
  right_inv := by
    rintro ⟨f,g⟩
    refine Prod.ext (MonoidHom.ext fun x => ?_) (MonoidHom.ext fun y => ?_)
    · change f x * g 1 = f x
      rw [map_one,mul_one]
    change f 1 * g y = g y
    rw [map_one,one_mul]

def dualMove {H : Type} [Group H] (φ : G ≃* H) : (H →* B) ≃ (G →* B) where
  toFun f := f.comp φ.toMonoidHom
  invFun g := g.comp φ.symm.toMonoidHom
  left_inv f := MonoidHom.ext fun x => congrArg f (φ.apply_symm_apply x)
  right_inv g := MonoidHom.ext fun x => congrArg g (φ.symm_apply_apply x)

def dualLine (s : B) (hs : Generates s) : (B →* B) ≃ B :=
  Equiv.ofBijective (fun f : B →* B => f s) (by
    constructor
    · intro f g h
      apply MonoidHom.ext
      intro x
      obtain ⟨n,rfl⟩ := hs x
      exact (map_pow f s n).trans ((congrArg (· ^ n) h).trans (map_pow g s n).symm)
    intro x
    obtain ⟨n,rfl⟩ := hs x
    exact ⟨powMonoidHom n,rfl⟩)

end Line

end
end CommutingLifts.LieVertices.Higher
