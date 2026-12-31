module
public import CommutingLifts.LieVerticesRelativeMotion

/-!
# Equivariance of the short exact sequence under the stabilizer
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

theorem Chamber.inside (ha : Chamber E Y a) : Inside E a :=
  fun _ hz => (ha.walk.bounds hz).2.trans (ha.walk.end_le bot_le)

namespace Motion

variable (m : Motion E Y) (hm : m.perm H = H)

def lower (hm : m.perm H = H) : Motion H Y :=
  ⟨m.perm,m.preserve,hm,m.base⟩

def upper (hm : m.perm H = H) : Motion E H :=
  ⟨m.perm,m.preserve,m.high,hm⟩

theorem point_iff (x : P) (hm : m.perm H = H) : Point E H (m.perm x) ↔ Point E H x := by
  have hh : m.perm x ≤ H ↔ x ≤ H := by
    simpa only [hm] using m.perm.le_iff_le (x := x) (y := H)
  have he : m.perm x ≤ E ↔ x ≤ E := by
    simpa only [m.high] using m.perm.le_iff_le (x := x) (y := E)
  simp only [Point,Side,m.preserve,he,hh]

def onSections (hm : m.perm H = H) : Equiv.Perm (Sections E H) :=
  m.perm.toEquiv.subtypeEquiv (fun x => (m.point_iff x hm).symm)

variable [Fintype P] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem restrict_natural (hm : m.perm H = H) (h : Cut E H) (hy : Y ≤ H)
    (f : top R A E Y) (l : Sections E H) :
    restrictLine R A h hy (m.pull R A f) l =
      (m.lower hm).pull R A (restrictLine R A h hy f (m.onSections hm l)) := by
  apply Subtype.ext
  funext s
  by_cases hs : Chamber H Y s
  · rw [restrict_formula h hy _ _ hs.inside]
    change f.val ((l.val :: raiseBy l.val s).map m.perm) =
      (restrictLine R A h hy f (m.onSections hm l)).val (s.map m.perm)
    have hi : Inside H (s.map m.perm) := (((m.lower hm).chamber s).mpr hs).inside
    rw [restrict_formula h hy _ _ hi,List.map_cons,m.raise_map]
    rfl
  · have hz (z : top R A H Y) : z.val s = 0 :=
      Classical.byContradiction fun hn => hs ((mem_top.mp z.property).support hn)
    rw [hz,hz]

theorem augment_natural (hm : m.perm H = H) (g : Sections E H → top R A H Y) :
    augment R A Y E H (fun l => (m.lower hm).pull R A (g (m.onSections hm l))) =
      (m.lower hm).pull R A (augment R A Y E H g) := by
  change (∑ l, (m.lower hm).pull R A (g (m.onSections hm l))) =
    (m.lower hm).pull R A (∑ l, g l)
  rw [← map_sum,Equiv.sum_comp]

end Motion

end
end CommutingLifts.LieVertices.Relative
