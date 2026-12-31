module

public import CommutingLifts.LieVerticesAffineRegularBlocks

/-!
# Natural transport between different affine and ordinary intervals
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

structure Move (P : Type) [Lattice P] [OrderBot P] [Geometry P] where
  e : P ≃o P
  rank (x : P) : dim (e x) = dim x

namespace Move

variable (m : Move P) {E' H' Y' : P}

def inv : Move P where
  e := m.e.symm
  rank x := by rw [← m.rank (m.e.symm x),m.e.apply_symm_apply]

omit [Fintype P] in
theorem walk (hE : m.e E = E') (hY : m.e Y = Y')
    (x : P) (a : List P) :
    Walk E' Y' (m.e x) (a.map m.e) ↔ Walk E Y x a := by
  subst E' Y'
  induction a generalizing x with
  | nil => rfl
  | cons y a ih =>
    rw [List.map_cons,walk_cons,walk_cons,ih]
    have hm : m.e y ⊓ m.e Y = ⊥ ↔ y ⊓ Y = ⊥ := by
      rw [← map_inf,← m.e.injective.eq_iff (a := y ⊓ Y) (b := ⊥),map_bot]
    exact and_congr_left' ⟨fun h => ⟨m.e.le_iff_le.mp h.le,
      by simpa only [m.rank] using h.dim_eq,m.e.le_iff_le.mp h.high,hm.mp h.good⟩,
      fun h => ⟨m.e.le_iff_le.mpr h.le,by rw [m.rank,m.rank,h.dim_eq],
        m.e.le_iff_le.mpr h.high,hm.mpr h.good⟩⟩

omit [Fintype P] in
theorem chamber (hE : m.e E = E') (hY : m.e Y = Y')
    (a : List P) :
    Chamber E' Y' (a.map m.e) ↔ Chamber E Y a := by
  have h := m.walk hE hY ⊥ a
  rw [map_bot] at h
  subst E' Y'
  exact ⟨fun c => ⟨h.mp c.walk,by simpa only [m.rank,List.length_map] using c.length⟩,
    fun c => ⟨h.mpr c.walk,by rw [m.rank,List.length_map,c.length,m.rank]⟩⟩

omit [Fintype P] in
theorem inside (hH : m.e H = H') (a : List P) :
    Relative.Inside H' (a.map m.e) ↔ Relative.Inside H a := by
  subst H'
  refine ⟨fun h x hx => m.e.le_iff_le.mp (h _ (List.mem_map_of_mem hx)),?_⟩
  intro h x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact m.e.le_iff_le.mpr (h v hv)

theorem cycle (hE : m.e E = E') (hY : m.e Y = Y') (hf : Cycle E' Y' f) :
    Cycle E Y (fun a => f (a.map m.e)) where
  support := fun a hn => (m.chamber hE hY a).mp (hf.support hn)
  panel a b := by
    simp only [List.map_append,List.map_cons]
    exact (Equiv.sum_comp m.e.toEquiv (fun x => f (a.map m.e ++ x :: b.map m.e))).trans
      (hf.panel _ _)

theorem interior (hH : m.e H = H') (hf : Interior H' ⊥ f) :
    Interior H ⊥ (fun a => f (a.map m.e)) where
  support := fun a hn => (m.chamber hH (map_bot _) a).mp (hf.support hn)
  panel a v b := by
    simp only [List.map_append,List.map_cons]
    exact (Equiv.sum_comp m.e.toEquiv
      (fun x => f (a.map m.e ++ x :: m.e v :: b.map m.e))).trans (hf.panel _ _ _)

variable (R : Type) [CommRing R]

def pull (hE : m.e E = E') (hY : m.e Y = Y') :
    St R E' Y' ≃ₗ[R] St R E Y where
  toFun f := ⟨fun a => f.val (a.map m.e),m.cycle hE hY (mem_top.mp f.property)⟩
  invFun f := ⟨fun a => f.val (a.map m.e.symm),
    m.inv.cycle (m.e.symm_apply_eq.mpr hE.symm) (m.e.symm_apply_eq.mpr hY.symm)
      (mem_top.mp f.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.e.symm).map m.e) = f.val a
    simp [Function.comp_def]
  right_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.e).map m.e.symm) = f.val a
    simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readB (hH : m.e H = H') : B R H' ≃ₗ[R] B R H where
  toFun f := ⟨fun a => f.val (a.map m.e),m.interior hH f.property⟩
  invFun f := ⟨fun a => f.val (a.map m.e.symm),
    m.inv.interior (m.e.symm_apply_eq.mpr hH.symm) f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.e.symm).map m.e) = f.val a
    simp [Function.comp_def]
  right_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.e).map m.e.symm) = f.val a
    simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def transport (hE : m.e E = E') (hH : m.e H = H') (hY : m.e Y = Y') :
    Hom R E' H' Y' ≃ₗ[R] Hom R E H Y :=
  LinearEquiv.arrowCongr (m.readB R hH) (m.pull R hE hY)

end Move

end
end CommutingLifts.LieVertices.AffineRegular
