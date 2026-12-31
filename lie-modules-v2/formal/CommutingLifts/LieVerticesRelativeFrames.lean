module
public import CommutingLifts.LieVerticesRelativeOmission
public import CommutingLifts.LieVerticesRelativeJoinAction

/-!
# A choice of chamber coordinates valid over all coefficient rings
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

structure Frame (E Y : P) where
  Index : Type
  finite : Fintype Index
  flag : Index → List P
  actual (i : Index) : Chamber E Y (flag i)
  basis (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    Function.Bijective (fun f : top R A E Y => fun i => f.val (flag i))

attribute [instance] Frame.finite

namespace Frame

def coords (d : Frame E Y) (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :
    top R A E Y ≃ₗ[R] (d.Index → A) :=
  LinearEquiv.ofBijective
    { toFun := fun f i => f.val (d.flag i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (d.basis R A)

theorem coords_apply (d : Frame E Y) (f : top R A E Y) (i : d.Index) :
    d.coords R A f i = f.val (d.flag i) := rfl

def emptyFrame (E : P) : Frame E E where
  Index := Unit
  finite := inferInstance
  flag _ := []
  actual _ := ⟨by trivial,by simp⟩
  basis R A _ _ _ := by
    constructor
    · intro f g he
      exact (emptyEquiv R A E).symm.injective (congrFun he ())
    · intro g
      exact ⟨emptyEquiv R A E (g ()),funext fun i => by cases i; rfl⟩

def step (h : Cut E H) (hy : Y ≤ H) (o : Sections E H) (d : Frame H Y) : Frame E Y where
  Index := {i : Sections E H // i ≠ o} × d.Index
  finite := inferInstance
  flag z := z.1.val.val :: raiseBy z.1.val.val (d.flag z.2)
  actual z := h.lift_chamber hy (a := []) (b := d.flag z.2)
    z.1.val.property.rise (d.actual z.2)
  basis R A _ _ _ := by
    constructor
    · intro f g he
      apply restrict_injective R A h hy
      have hf : ∑ l, restrictLine R A h hy f l = 0 := augment_restrict h hy f
      have hg : ∑ l, restrictLine R A h hy g l = 0 := augment_restrict h hy g
      apply omit_ext o hf hg
      intro l
      apply (d.basis R A).injective
      funext i
      change (restrictLine R A h hy f l.val).val (d.flag i) =
        (restrictLine R A h hy g l.val).val (d.flag i)
      rw [restrict_formula h hy f _ (d.actual i).inside,
        restrict_formula h hy g _ (d.actual i).inside]
      exact congrFun he (l,i)
    · intro g
      let w (l : {i : Sections E H // i ≠ o}) := (d.coords R A).symm (fun i => g (l,i))
      obtain ⟨f,hf⟩ := (recursion R A h hy (fill o w)).mp (fill_sum o w)
      refine ⟨f,?_⟩
      funext ⟨l,i⟩
      change f.val (l.val.val :: raiseBy l.val.val (d.flag i)) = g (l,i)
      rw [← restrict_formula h hy f l.val (d.actual i).inside,hf,fill_at]
      exact congrFun ((d.coords R A).apply_symm_apply (fun i => g (l,i))) i

theorem exists_frame (hy : Y ≤ E) : Nonempty (Frame E Y) := by
  generalize hd : dim E - dim Y = d
  induction d generalizing E with
  | zero =>
    have he := dim_eq hy (by omega)
    subst E
    exact ⟨emptyFrame Y⟩
  | succ d ih =>
    have ht : Y < E := lt_of_le_of_ne hy (by rintro rfl; omega)
    obtain ⟨H,h,hY⟩ := cut_above ht
    obtain ⟨b⟩ := ih hY (by have := h.gap; omega)
    obtain ⟨o⟩ := h.has_point
    exact ⟨step h hY o b⟩

end Frame

end
end CommutingLifts.LieVertices.Relative
