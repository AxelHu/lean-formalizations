module
public import CommutingLifts.LieVerticesCountingBlocks

/-!
# Free homomorphisms with a prescribed action on the blocks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

abbrev Maps (E G X : Type) [Group E] [Group G] [MulAction G X] :=
  {f : E →* G // ∀ (u : E) (x : X), f u • x = x → u = 1}

variable {E C G X : Type} [Group E] [Group C] [Group G] [MulAction G X]

theorem maps_finite (E G X : Type) [Group E] [Group G] [MulAction G X]
    [Finite E] [Finite G] : Finite (Maps E G X) :=
  Finite.of_injective (fun f : Maps E G X => (f.val : E → G))
    (fun _ _ h => Subtype.ext (MonoidHom.ext (congrFun h)))

namespace Blocks

def project (w : Maps E (Blocks C G) (C × X)) : E →* C :=
  (shiftHom C G).comp w.val

abbrev Fibre (G X : Type) [Group G] [MulAction G X] (t : E →* C) :=
  {w : Maps E (Blocks C G) (C × X) // project w = t}

variable {t : E →* C}

def coeff (w : Fibre G X t) (u : E) (i : C) := (w.val.val u).base i

theorem shift_eq (w : Fibre G X t) (u : E) : (w.val.val u).shift = t u :=
  DFunLike.congr_fun w.property u

theorem coeff_one (w : Fibre G X t) (i : C) : coeff w 1 i = 1 := by
  rw [coeff,map_one]
  rfl

theorem coeff_mul (w : Fibre G X t) (u v : E) (i : C) :
    coeff w (u*v) i = coeff w u (t v * i) * coeff w v i := by
  rw [← shift_eq w v,coeff,map_mul]
  rfl

theorem coeff_free (w : Fibre G X t) (u : E) (hu : t u = 1) (i : C) (x : X)
    (h : coeff w u i • x = x) : u = 1 := by
  apply w.val.property u (i,x)
  rw [act,shift_eq,hu,one_mul]
  exact Prod.ext rfl h

theorem fibre_ext {w z : Fibre G X t} (h : ∀ u i, coeff w u i = coeff z u i) : w = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  exact Blocks.ext ((shift_eq w u).trans (shift_eq z u).symm) (funext (h u))

def assemble (t : E →* C) (a : E → C → G)
    (hm : ∀ u v i, a (u*v) i = a u (t v * i) * a v i)
    (hf : ∀ u, t u = 1 → ∀ i (x : X), a u i • x = x → u = 1) :
    Fibre G X t := by
  let f : E →* Blocks C G := MonoidHom.mk' (fun u => ⟨t u,a u⟩)
    (fun u v => Blocks.ext (map_mul t u v) (funext (hm u v)))
  refine ⟨⟨f,?_⟩,MonoidHom.ext (fun _ => rfl)⟩
  rintro u ⟨i,x⟩ h
  have ht : t u * i = i := congrArg Prod.fst h
  exact hf u (mul_right_cancel (ht.trans (one_mul _).symm)) i x (congrArg Prod.snd h)

/-- Fixed blocks give independent actions on their fibres. -/
def trivialEquiv (E C G X : Type) [Group E] [Group C] [Group G] [MulAction G X] :
    (C → Maps E G X) ≃ Fibre G X (1 : E →* C) where
  toFun a := assemble 1 (fun u i => (a i).val u)
    (fun u v i => by simp [map_mul]) (fun u _ i => (a i).property u)
  invFun w i := ⟨MonoidHom.mk' (fun u => coeff w u i) (fun u v => by
    simpa using coeff_mul w u v i),fun u => coeff_free w u rfl i⟩
  left_inv _ := rfl
  right_inv _ := fibre_ext (fun _ _ => rfl)

end Blocks

end
end CommutingLifts.LieVertices.Counting
