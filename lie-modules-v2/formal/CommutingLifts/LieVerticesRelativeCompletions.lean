module
public import CommutingLifts.LieVerticesRelativeFlagFace
public import CommutingLifts.LieVerticesRelativeJoinAction

/-!
# Every represented summand of a boundary row fills the same gap
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D]

open Flags

namespace FlagView

variable (d : FlagView E Y D)

theorem remove (ht : Chamber E Y t) {s : Full D} (h : Adds s.val (d.pack t)) :
    ∃ (a : List P) (x : P) (b : List P), t = a ++ x :: b ∧ s.val = d.pack (a++b) := by
  obtain ⟨i,hi,he⟩ := h
  have hm : i ∈ d.pack t := he ▸ mem_insert_self _ _
  rcases d.packaged.mp hm with rfl | rfl | ⟨x,hx,rfl⟩
  · exact (hi s.property.first).elim
  · exact (hi s.property.last).elim
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨a,x,b,rfl,?_⟩
  have hh := congrArg (fun t => Finset.erase t (d.tag x)) he
  rw [← d.add_tag] at hh
  exact (erase_insert hi).symm.trans (hh.trans (erase_insert (d.missing ht)))

theorem complete (hc : Chamber E Y (a ++ x :: b)) (ht : Chamber E Y t)
    (h : d.pack (a++b) ⊆ d.pack t) : ∃ y, t = a ++ y :: b := by
  apply hc.insert_at ht
  intro z hz
  have hh : z ∈ a ++ x :: b := by
    rw [List.mem_append] at hz
    exact List.mem_append.mpr (hz.imp_right (List.mem_cons_of_mem _))
  apply (d.mem_tag ht (hc.vertex hh)).mp
  exact h (d.packaged.mpr (Or.inr (Or.inr ⟨z,hz,rfl⟩)))

variable [Fintype P] {K : Type} [Field K]

def write (K : Type) [Field K] : St K E Y →ₗ[K] (Full D → K) where
  toFun f s :=
    if h : ∃ t, Chamber E Y t ∧ d.pack t = s.val then f.val h.choose else 0
  map_add' f g := by
    funext s
    rw [Pi.add_apply]
    split
    · rfl
    · simp
  map_smul' r f := by
    funext s
    rw [Pi.smul_apply]
    split
    · rfl
    · simp

theorem write_at (f : St K E Y) (ha : Chamber E Y a) (s : Full D) (he : d.pack a = s.val) :
    d.write K f s = f.val a := by
  have h : ∃ t, Chamber E Y t ∧ d.pack t = s.val := ⟨a,ha,he⟩
  change (if h : ∃ t, Chamber E Y t ∧ d.pack t = s.val then f.val h.choose else 0) = _
  rw [dite_eq_left h,d.pack_injective h.choose_spec.1 ha (h.choose_spec.2.trans he.symm)]

theorem write_support {f : St K E Y} {s : Full D} (hn : d.write K f s ≠ 0) :
    ∃ t, Chamber E Y t ∧ d.pack t = s.val := by
  by_contra hh
  exact hn (dite_eq_right hh)

theorem write_injective (K : Type) [Field K] : Function.Injective (d.write K) := by
  intro f g he
  apply top_ext
  intro s hs
  rw [← d.write_at f hs ⟨_,d.valid hs⟩ rfl,he,d.write_at g hs _ rfl]

end FlagView

end
end CommutingLifts.LieVertices.Relative
