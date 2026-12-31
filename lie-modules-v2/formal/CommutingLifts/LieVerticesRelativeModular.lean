module
public import CommutingLifts.LieVerticesRelativeImage

/-!
# In characteristic p the last panel disappears on fixed rows
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P} {G : Type} [AddCommGroup G]

namespace Translations

variable [Fintype G] {p : ℕ} {m : Translations G E D}
    {A : Type} [AddCommGroup A] {f : List P → A}

variable [Fintype P] {R : Type} [CommRing R] [Module R A]

def Fibres.fixedModular (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (hz : ∀ v : A, p • v = 0) :
    m.fixed R A ≃ₗ[R] partialTop R A H (D ⊓ H) where
  toFun f := ⟨portion H f.val.val,h.slice_interior hd (mem_top.mp f.val.property)⟩
  invFun w := ⟨⟨m.spread H w.val,L.inflate h hd w.property (fun _ => hz _)⟩,m.spread_constant _ _⟩
  left_inv f := Subtype.ext (Subtype.ext (L.up_down (mem_top.mp f.val.property).support f.property))
  right_inv w := Subtype.ext (L.down_up h hd (show Interior H (D ⊓ H) w.val from w.property).support)
  map_add' f g := by
    apply Subtype.ext
    funext a
    change portion H (f.val.val + g.val.val) a = portion H f.val.val a + portion H g.val.val a
    simp only [portion,Pi.add_apply]
    split <;> simp
  map_smul' r f := by
    apply Subtype.ext
    funext a
    change portion H (r • f.val.val) a = r • portion H f.val.val a
    simp only [portion,Pi.smul_apply]
    split <;> simp

theorem Fibres.modular_image (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (hz : ∀ v : A, p • v = 0) (f : m.fixed R A) :
    f.val ∈ LinearMap.range (m.norm R A) ↔
      Cycle H (D ⊓ H) (L.fixedModular h hd R A hz f).val := by
  rw [L.image_iff h hd hp f.val]
  exact and_iff_right f.property

theorem Fibres.image_submodule (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (hz : ∀ v : A, p • v = 0) (R : Type) [CommRing R] [Module R A] :
    (LinearMap.range (m.norm R A)).comap (m.fixed R A).subtype =
      (top R A H (D ⊓ H)).comap
        ((partialTop R A H (D ⊓ H)).subtype.comp (L.fixedModular h hd R A hz).toLinearMap) := by
  ext f
  exact L.modular_image h hd hp hz f

end Translations

end
end CommutingLifts.LieVertices.Relative
