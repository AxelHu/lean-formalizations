module
public import CommutingLifts.LieVerticesRelativeExact

/-!
# Transport by interval symmetries
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

structure Motion (E Y : P) where
  perm : P ≃o P
  preserve (x : P) : dim (perm x) = dim x
  high : perm E = E
  base : perm Y = Y

namespace Motion

variable (m : Motion E Y)

def inverse : Motion E Y where
  perm := m.perm.symm
  preserve x := by rw [← m.preserve (m.perm.symm x),m.perm.apply_symm_apply]
  high := m.perm.symm_apply_eq.mpr m.high.symm
  base := m.perm.symm_apply_eq.mpr m.base.symm

theorem step : Step E Y (m.perm x) (m.perm y) ↔ Step E Y x y := by
  have h₁ : m.perm y ≤ E ↔ y ≤ E := by
    simpa only [m.high] using m.perm.le_iff_le (x := y) (y := E)
  have h₂ : m.perm y ⊓ Y = ⊥ ↔ y ⊓ Y = ⊥ := by
    simpa only [map_inf,m.base,map_bot] using m.perm.injective.eq_iff
      (a := y ⊓ Y) (b := ⊥)
  constructor
  · intro h
    exact ⟨m.perm.le_iff_le.mp h.le,by simpa only [m.preserve] using h.dim_eq,
      h₁.mp h.high,h₂.mp h.good⟩
  · intro h
    exact ⟨m.perm.le_iff_le.mpr h.le,by rw [m.preserve,m.preserve,h.dim_eq],
      h₁.mpr h.high,h₂.mpr h.good⟩

theorem walk (x : P) (a : List P) :
    Walk E Y (m.perm x) (a.map m.perm) ↔ Walk E Y x a := by
  induction a generalizing x with
  | nil => rfl
  | cons y a ih => rw [List.map_cons,walk_cons,walk_cons,m.step,ih]

theorem chamber (a : List P) : Chamber E Y (a.map m.perm) ↔ Chamber E Y a := by
  have hw := m.walk ⊥ a
  rw [map_bot] at hw
  exact ⟨fun h => ⟨hw.mp h.walk,by simpa using h.length⟩,
    fun h => ⟨hw.mpr h.walk,by simpa using h.length⟩⟩

theorem finish_map (x : P) (a : List P) :
    finish (m.perm x) (a.map m.perm) = m.perm (finish x a) := by
  induction a generalizing x with
  | nil => rfl
  | cons y a ih => exact ih y

theorem raise_map (x : P) (a : List P) :
    (raiseBy x a).map m.perm = raiseBy (m.perm x) (a.map m.perm) := by
  simp only [raiseBy,List.map_map,Function.comp_def,map_sup]

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}

theorem pull_cycle (hf : Cycle E Y f) : Cycle E Y (fun a => f (a.map m.perm)) := by
  constructor
  · exact fun a h => (m.chamber a).mp (hf.support h)
  · intro a b
    simp only [List.map_append,List.map_cons]
    exact (Equiv.sum_comp m.perm.toEquiv (fun z => f (a.map m.perm ++ z :: b.map m.perm))).trans
      (hf.panel _ _)

def pull (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    top R A E Y ≃ₗ[R] top R A E Y where
  toFun f := ⟨fun a => f.val (a.map m.perm),m.pull_cycle (mem_top.mp f.property)⟩
  invFun f := ⟨fun a => f.val (a.map m.perm.symm),m.inverse.pull_cycle (mem_top.mp f.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.perm.symm).map m.perm) = f.val a
    simp [Function.comp_def]
  right_inv f := by
    apply Subtype.ext
    funext a
    change f.val ((a.map m.perm).map m.perm.symm) = f.val a
    simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Motion

end
end CommutingLifts.LieVertices.Relative
