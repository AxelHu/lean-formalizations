module
public import CommutingLifts.LieVerticesRelativeLine

/-!
# The lattice of top cycles and the section maps
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

def top (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] (E Y : P) :
    Submodule R (List P → A) where
  carrier := {f | Cycle E Y f}
  zero_mem' := ⟨fun _ hn => (hn rfl).elim,fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro s hn
      by_cases h : f s = 0
      · exact hg.support (show g s ≠ 0 by simpa [h] using hn)
      exact hf.support h
    · intro a b
      simp only [Pi.add_apply,sum_add_distrib,hf.panel,hg.panel,add_zero]
  smul_mem' := by
    intro r f hf
    constructor
    · intro s hn
      exact hf.support (show f s ≠ 0 from fun he => hn (by simp [he]))
    · intro a b
      simp only [Pi.smul_apply,← smul_sum,hf.panel,smul_zero]

abbrev St (R : Type) [CommRing R] (E Y : P) := top R R E Y

abbrev Sections (E H : P) := {l : P // Point E H l}

omit [Fintype P] in
theorem Cut.has_point (h : Cut E H) : Nonempty (Sections E H) := by
  have hne : ¬ E ≤ H := fun he => by
    have := dim_le he
    have := h.gap
    omega
  obtain ⟨l,hl,hd,hn⟩ := Geometry.atom hne
  exact ⟨⟨l,⟨hl,hn⟩,hd⟩⟩

theorem mem_top {f : List P → A} : f ∈ top R A E Y ↔ Cycle E Y f := Iff.rfl

def restrictLine (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (hy : Y ≤ H) :
    top R A E Y →ₗ[R] (Sections E H → top R A H Y) where
  toFun f l := ⟨read E H Y f.val l.val,(h.read_kernel hy (mem_top.mp f.property)).cycles l.val⟩
  map_add' f g := by
    funext l
    apply Subtype.ext
    funext b
    change read E H Y (f.val + g.val) l.val b =
      read E H Y f.val l.val b + read E H Y g.val l.val b
    simp only [read,front,load,Pi.add_apply]
    split <;> simp
  map_smul' r f := by
    funext l
    apply Subtype.ext
    funext b
    change read E H Y (r • f.val) l.val b = r • read E H Y f.val l.val b
    simp only [read,front,load,Pi.smul_apply]
    split <;> simp

def augment (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (Y E H : P) :
    (Sections E H → top R A H Y) →ₗ[R] top R A H Y where
  toFun g := ∑ l, g l
  map_add' f g := by simp [sum_add_distrib]
  map_smul' r f := by simp [smul_sum]

def extendRows (g : Sections E H → top R A H Y) (x : P) : List P → A :=
  if h : Point E H x then (g ⟨x,h⟩).val else 0

theorem restrict_formula (h : Cut E H) (hy : Y ≤ H) (f : top R A E Y)
    (l : Sections E H) (hb : Inside H b) :
    (restrictLine R A h hy f l).val b = f.val (l.val :: raiseBy l.val b) :=
  h.read_point hy (mem_top.mp f.property).support l.property hb

theorem extend_restrict (h : Cut E H) (hy : Y ≤ H) (f : top R A E Y) :
    extendRows (restrictLine R A h hy f) = read E H Y f.val := by
  funext x b
  rw [extendRows]
  split
  · rfl
  next hn =>
    by_contra he
    exact hn ((h.read_kernel hy (mem_top.mp f.property)).rows (Ne.symm he)).1

end
end CommutingLifts.LieVertices.Relative
