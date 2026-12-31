module

public import CommutingLifts.LieVerticesAffineRegularMove

/-!
# Naturality of a simultaneous affine and ordinary block
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

namespace Move

variable (m : Move P) (R : Type) [CommRing R] {E' H' Y' z' : P}

omit [Fintype P] in
theorem map_next (hH : m.e H = H') (hY : m.e Y = Y') (hx : m.e x = y) :
    m.e (next H Y x) = next H' Y' y := by
  rw [next,next,map_inf,map_sup,hH,hY,hx]

omit [Fintype P] in
theorem raise (hx : m.e x = y) (a : List P) :
    (raiseBy x a).map m.e = raiseBy y (a.map m.e) := by
  simp only [raiseBy,List.map_map,Function.comp_def,map_sup,hx]

theorem row_pull (hE : m.e E = E') (hH : m.e H = H') (hY : m.e Y = Y')
    (h : Cut E H) (hy : Point E H Y) (h' : Cut E' H') (hy' : Point E' H' Y')
    (r : Row E H Y) (r' : Row E' H' Y') (hr : m.e r.val = r'.val)
    (f : St R E' Y') :
    row R h hy r (m.pull R hE hY f) =
      m.pull R hH (m.map_next hH hY hr) (row R h' hy' r' f) := by
  apply Subtype.ext
  funext a
  change shortRead E H (fun s => f.val (s.map m.e)) r.val a =
    shortRead E' H' f.val r'.val (a.map m.e)
  simp only [shortRead,r.property.1,r'.property.1,true_and,m.inside hH,
    List.map_cons,m.raise hr,hr]

theorem col_pull (hH : m.e H = H') (c : Col H z) (d : Col H' z')
    (hc : m.e c.val = d.val) (v : B R H') :
    col R c (m.readB R hH v) = m.readB R hc (col R d v) := by
  apply Subtype.ext
  funext a
  change rear c.val (fun s => v.val ((s ++ [H]).map m.e)) a =
    rear d.val (fun s => v.val (s ++ [H'])) (a.map m.e)
  simp only [rear,m.inside hc,List.map_append,List.map_cons,List.map_nil,hH]

omit [Fintype P] in
theorem column (hH : m.e H = H') (hz : m.e z = z') (c : Col H z) :
    Cut H' (m.e c.val) ∧ ¬z' ≤ m.e c.val := by
  subst H' z'
  exact ⟨⟨m.e.le_iff_le.mpr c.property.1.le,by rw [m.rank,m.rank,c.property.1.gap]⟩,
    fun he => c.property.2 (m.e.le_iff_le.mp he)⟩

theorem insert_pull (hH : m.e H = H') (hz : m.e z = z')
    (ha : dim z = 1) (he : z ≤ H) (ha' : dim z' = 1) (he' : z' ≤ H')
    (c : Col H z) (d : Col H' z') (hc : m.e c.val = d.val) (v : B R d.val) :
    m.readB R hH (insertCol R ha' he' d v) =
      insertCol R ha he c (m.readB R hc v) := by
  apply (cols R ha he).injective
  funext t
  change col R t _ = col R t _
  by_cases ht : t = c
  · subst t
    rw [m.col_pull R hH c d hc,col_insert,col_insert]
  let t' : Col H' z' := ⟨_,m.column hH hz t⟩
  have ht' : t' ≠ d := fun heq =>
    ht (Subtype.ext (m.e.injective ((congrArg Subtype.val heq).trans hc.symm)))
  rw [m.col_pull R hH t t' rfl,col_insert_ne R _ _ _ t' ht',map_zero,
    col_insert_ne R _ _ _ t ht]

theorem block_pull (hE : m.e E = E') (hH : m.e H = H') (hY : m.e Y = Y')
    (h : Cut E H) (hy : Point E H Y) (h' : Cut E' H') (hy' : Point E' H' Y')
    (i : Pair E H Y) (j : Pair E' H' Y') (hr : m.e i.1.val = j.1.val)
    (hc : m.e i.2.val = j.2.val) (T : Hom R E' H' Y') :
    block R h hy i (m.transport R hE hH hY T) =
      m.transport R hH hc (m.map_next hH hY hr) (block R h' hy' j T) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (m.readB R hc).surjective w
  let ii := insertCol R (next_atom h hy i.1) inf_le_right i.2
  let jj := insertCol R (next_atom h' hy' j.1) inf_le_right j.2
  have hi : m.readB R hH (jj v) = ii (m.readB R hc v) :=
    m.insert_pull R hH (m.map_next hH hY hr) _ _ _ _ i.2 j.2 hc v
  change row R h hy i.1 (m.pull R hE hY
    (T ((m.readB R hH).symm (ii (m.readB R hc v))))) =
    m.pull R hH (m.map_next hH hY hr) (row R h' hy' j.1 (T (jj ((m.readB R hc).symm (m.readB R hc v)))))
  rw [← hi,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact m.row_pull R hE hH hY h hy h' hy' i.1 j.1 hr _

end Move

end
end CommutingLifts.LieVertices.AffineRegular
