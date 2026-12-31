module
public import CommutingLifts.LieVerticesRelativeBaseChange

/-!
# The norm image as an integral cycle lattice, naturally in coefficients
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

theorem norm_embed (h : Cut E H) (hd : Side E H D) (m : Translations G E D)
    (v : top R A H (D ⊓ H)) :
    (m.norm R A (embed R A h hd v)).val = m.spread H v.val :=
  funext fun a => m.norm_apply _ a

theorem Fibres.image_iff (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (v : top R A E D) :
    v ∈ LinearMap.range (m.norm R A) ↔
      m.Constant v.val ∧ Cycle H (D ⊓ H) (portion H v.val) := by
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨m.norm_constant f,?_⟩
    have he : (m.norm R A f).val = m.rawNorm f.val := funext (m.norm_apply f)
    rw [he]
    exact L.norm_cycle h hd hp (mem_top.mp f.property)
  · rintro ⟨hc,hf⟩
    let w : top R A H (D ⊓ H) := ⟨_,hf⟩
    exact ⟨embed R A h hd w,Subtype.ext ((norm_embed h hd m w).trans
      (L.up_down (mem_top.mp v.property).support hc))⟩

theorem Fibres.norm_eq_fixed (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (hreg : ∀ x : A, p • x = 0 → x = 0) (R : Type) [CommRing R] [Module R A] :
    LinearMap.range (m.norm R A) = m.fixed R A := by
  ext v
  rw [L.image_iff h hd hp v]
  exact ⟨And.left,fun hv =>
    ⟨hv,L.fixed_cycle h hd (mem_top.mp v.property) hv hreg⟩⟩

def Fibres.imageEquiv (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    LinearMap.range (m.norm R A) ≃ₗ[R] top R A H (D ⊓ H) where
  toFun f := ⟨portion H f.val.val,((L.image_iff h hd hp f.val).mp f.property).2⟩
  invFun w := ⟨m.norm R A (embed R A h hd w), _,rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    exact (norm_embed h hd m (⟨_,((L.image_iff h hd hp f.val).mp f.property).2⟩ :
      top R A H (D ⊓ H))).trans (L.up_down (mem_top.mp f.val.property).support
      ((L.image_iff h hd hp f.val).mp f.property).1)
  right_inv w := by
    apply Subtype.ext
    change portion H (m.norm R A (embed R A h hd w)).val = w.val
    rw [norm_embed,L.down_up h hd (mem_top.mp w.property).support]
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

theorem Fibres.image_eval (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (v : LinearMap.range (m.norm R A)) (ha : Inside H a) :
    (L.imageEquiv h hd hp R A v).val a = v.val.val a :=
  ite_eq_left ha

end Translations

end
end CommutingLifts.LieVertices.Relative
