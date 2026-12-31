module

public import CommutingLifts.LieVerticesAffineRegularSuspend

/-!
# Simultaneous blocks for the two complementary decompositions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

abbrev Pair (E H Y : P) :=
  Σ r : Row E H Y, Col H (next H Y r.val)

abbrev Hom (R : Type) [CommRing R] (E H Y : P) :=
  B R H →ₗ[R] St R E Y

abbrev Block (R : Type) [CommRing R] (i : Pair E H Y) :=
  Hom R H i.2.val (next H Y i.1.val)

variable (R : Type) [CommRing R]

/-- Insert into a single column of the decomposition determined by z. -/
def insertCol (hz : dim z = 1) (he : z ≤ H) (c : Col H z) :
    B R c.val →ₗ[R] B R H :=
  (cols R hz he).symm.toLinearMap.comp (LinearMap.single R (fun t : Col H z => ↥(B R t.val)) c)

theorem col_insert (hz : dim z = 1) (he : z ≤ H) (c : Col H z) (w : B R c.val) :
    col R c (insertCol R hz he c w) = w := by
  have ha := congrFun ((cols R hz he).apply_symm_apply (Pi.single c w)) c
  exact ha.trans (Pi.single_eq_same _ _)

theorem col_insert_ne (hz : dim z = 1) (he : z ≤ H) (c d : Col H z)
    (hd : d ≠ c) (w : B R c.val) : col R d (insertCol R hz he c w) = 0 := by
  have ha := congrFun ((cols R hz he).apply_symm_apply (Pi.single c w)) d
  exact ha.trans (Pi.single_eq_of_ne hd _)

theorem sum_insert (hz : dim z = 1) (he : z ≤ H) (w : B R H) :
    (∑ c : Col H z, insertCol R hz he c (col R c w)) = w := by
  apply (cols R hz he).injective
  funext d
  change col R d _ = col R d w
  rw [map_sum,sum_eq_single d]
  · exact col_insert _ _ _ _ _
  · intro c _ hc
    exact col_insert_ne _ _ _ _ _ (Ne.symm hc) _
  · simp

def block (h : Cut E H) (hy : Point E H Y) (i : Pair E H Y) :
    Hom R E H Y →ₗ[R] Block R i where
  toFun T := (row R h hy i.1).comp
    (T.comp (insertCol R (next_atom h hy i.1) inf_le_right i.2))
  map_add' _ _ := LinearMap.ext (fun _ => map_add (row R h hy i.1) _ _)
  map_smul' a _ := LinearMap.ext (fun _ => map_smul (row R h hy i.1) a _)

def paste (h : Cut E H) (hy : Point E H Y) (hd : 0 < dim H)
    (S : ∀ i : Pair E H Y, Block R i) : Hom R E H Y :=
  (rows R h hy hd).symm.toLinearMap.comp (LinearMap.pi fun r =>
    ∑ c : Col H (next H Y r.val), (S ⟨r,c⟩).comp (col R c))

theorem row_paste (h : Cut E H) (hy : Point E H Y) (hd : 0 < dim H)
    (S : ∀ i : Pair E H Y, Block R i) (r : Row E H Y) (w : B R H) :
    row R h hy r (paste R h hy hd S w) =
      ∑ c : Col H (next H Y r.val), S ⟨r,c⟩ (col R c w) := by
  let f : ∀ t : Row E H Y, B R H →ₗ[R] St R H (next H Y t.val) := fun t =>
    ∑ c : Col H (next H Y t.val), (S ⟨t,c⟩).comp (col R c)
  refine (congrFun ((rows R h hy hd).apply_symm_apply ((LinearMap.pi f) w)) r).trans ?_
  change f r w = _
  rw [show f r = ∑ c : Col H (next H Y r.val), (S ⟨r,c⟩).comp (col R c) from rfl]
  let ev : (B R H →ₗ[R] St R H (next H Y r.val)) →ₗ[R] St R H (next H Y r.val) :=
    ⟨⟨(· w),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact map_sum ev (fun c : Col H (next H Y r.val) => (S ⟨r,c⟩).comp (col R c)) univ

/-- The second decomposition depends on the first row. No common basis of
the ordinary building is chosen. -/
def blocks (h : Cut E H) (hy : Point E H Y) (hd : 0 < dim H) :
    Hom R E H Y ≃ₗ[R] ∀ i : Pair E H Y, Block R i where
  toFun T i := block R h hy i T
  invFun := paste R h hy hd
  map_add' x y := funext fun i => map_add (block R h hy i) x y
  map_smul' a T := funext fun i => map_smul (block R h hy i) a T
  left_inv T := by
    apply LinearMap.ext
    intro w
    apply (rows R h hy hd).injective
    funext r
    refine (row_paste _ _ _ _ _ _ _).trans ?_
    let A := (row R h hy r).comp T
    have he := congrArg A (sum_insert R (next_atom h hy r) inf_le_right w)
    rw [map_sum] at he
    exact he
  right_inv S := by
    funext i
    obtain ⟨r,c⟩ := i
    apply LinearMap.ext
    intro w
    refine (row_paste R h hy hd S r (insertCol R (next_atom h hy r) inf_le_right c w)).trans ?_
    rw [sum_eq_single c]
    · exact congrArg (S ⟨r,c⟩) (col_insert R (next_atom h hy r) inf_le_right c w)
    · intro d _ hd'
      exact (congrArg (S ⟨r,d⟩) (col_insert_ne R (next_atom h hy r) inf_le_right c d hd' w)).trans
        (map_zero _)
    · simp

end
end CommutingLifts.LieVertices.AffineRegular
