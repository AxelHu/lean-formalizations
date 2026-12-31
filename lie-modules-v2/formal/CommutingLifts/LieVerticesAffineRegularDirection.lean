module

public import CommutingLifts.LieVerticesAffineRegularTensor
public import CommutingLifts.LieVerticesRelativeDescend
public import CommutingLifts.LieVerticesRelativeIntervalShort

/-!
# Ordinary chambers in the direction space
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

namespace Direction

variable {P Q : Type} [Lattice P] [OrderBot P] [Geometry P]
    [Lattice Q] [BoundedOrder Q] [Geometry Q] {H : P}
    (c : Interval H Q) [Fintype P] [Fintype Q] {R : Type} [CommRing R]

theorem from_chamber {f : List P → R} (hf : Interior H ⊥ f) :
    Interior ⊤ ⊥ (fun s => f (s.map c.up)) where
  support := fun _ hn => (c.chamber c.low).mp (hf.support hn)
  panel a v b := by
    have h := c.panel hf.support a (v::b)
    rw [List.map_cons] at h
    exact h.trans (hf.panel _ _ _)

theorem to_chamber {f : List Q → R} (hf : Interior ⊤ ⊥ f) :
    Interior H ⊥ (c.push f) := by
  have hs : OnFlags H ⊥ (c.push f) := by
    intro a hn
    have ha : Relative.Inside H a :=
      Classical.byContradiction (fun he => hn (ite_eq_right he))
    rw [Interval.push,ite_eq_left ha] at hn
    have hh := (c.chamber c.low).mpr (hf.support hn)
    rwa [c.up_down ha] at hh
  refine ⟨hs,?_⟩
  intro a v b
  by_cases hz : ∀ t, c.push f (a ++ t :: v :: b) = 0
  · exact sum_eq_zero fun t _ => hz t
  obtain ⟨t,ht⟩ := not_forall.mp hz
  obtain ⟨ha,hb⟩ := inside_append.mp (hs ht).inside
  have he := c.panel hs (a.map c.down) ((v::b).map c.down)
  simp_rw [c.push_apply] at he
  rw [c.up_down ha,c.up_down (inside_cons.mp hb).2,List.map_cons,hf.panel] at he
  exact he.symm

variable (R : Type) [CommRing R]

def read : B R H ≃ₗ[R] B R (⊤ : Q) where
  toFun f := ⟨fun s => f.val (s.map c.up),from_chamber c f.property⟩
  invFun g := ⟨c.push g.val,to_chamber c g.property⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    change c.push (fun s => f.val (s.map c.up)) a = f.val a
    by_cases hi : Relative.Inside H a
    · rw [Interval.push,ite_eq_left hi,c.up_down hi]
    rw [Interval.push,ite_eq_right hi]
    exact Classical.byContradiction fun hn =>
      hi (((show Interior H ⊥ f.val from f.property).support (Ne.symm hn)).inside)
  right_inv g := Subtype.ext (funext (c.push_apply g.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Direction

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

def relabel [FiniteDimensional K V] (g : V ≃ₗ[K] V) : Move (Space K V) where
  e := (Submodule.orderIsoMapComap g).dual
  rank := Primal.dim_map g

theorem image_at [FiniteDimensional K V] (g : V ≃ₗ[K] V) (u : Space K V) (v : V) :
    v ∈ ofDual ((relabel g).e u) ↔ g.symm v ∈ ofDual u := by
  change v ∈ (ofDual u).map g.toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    change g.symm (g w) ∈ ofDual u
    rwa [g.symm_apply_apply]
  · intro h
    exact ⟨g.symm v,h,g.apply_symm_apply v⟩

theorem relabel_up [FiniteDimensional K V] [FiniteDimensional K W]
    {q : W →ₗ[K] V} (h : Function.Surjective q) (g : V ≃ₗ[K] V) (f : W ≃ₗ[K] W)
    (he : ∀ x, q (f x) = g (q x)) (u : Space K V) :
    (relabel f).e ((interval h rfl).up u) = (interval h rfl).up ((relabel g).e u) := by
  apply ofDual.injective
  ext x
  rw [image_at]
  change q (f.symm x) ∈ ofDual u ↔ q x ∈ ofDual ((relabel g).e u)
  rw [image_at,show q (f.symm x) = g.symm (q x) from
    g.toEquiv.eq_symm_apply.mpr ((he _).symm.trans (congrArg q (f.apply_symm_apply x)))]

end
end CommutingLifts.LieVertices.AffineRegular
