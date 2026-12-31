module

public import CommutingLifts.LieVerticesNormChangeAction

/-!
# Induced maps into the invariant space and the norm image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R S G T A X : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Group T]
    [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X]
    [Module S X] [IsScalarTower R S X]
    {ρ : Representation R G A} {τ : Representation S G X}
    (φ : G →* T) (c : A →ₗ[R] X) (hm : ∀ g x, c (ρ g x) = τ g (c x))

def fixedMap : invariants ρ φ →ₗ[R] invariants τ φ where
  toFun x := ⟨c x.val,by
    intro k
    change τ k.val (c x.val) = c x.val
    rw [← hm]
    exact congrArg c (x.property k)⟩
  map_add' x y := Subtype.ext (map_add c x.val y.val)
  map_smul' r x := Subtype.ext (map_smul c r x.val)

@[simp] theorem fixedMap_apply (x : invariants ρ φ) :
    (fixedMap φ c hm x).val = c x.val := rfl

theorem fixedMap_move (hφ : Function.Surjective φ) (t : T) (x : invariants ρ φ) :
    fixedMap φ c hm (deflate ρ φ hφ t x) = deflate τ φ hφ t (fixedMap φ c hm x) := by
  obtain ⟨g,rfl⟩ := hφ t
  apply Subtype.ext
  rw [fixedMap_apply,deflate_move,deflate_move,fixedMap_apply,hm]

variable [Fintype G]

omit [Algebra R S] [IsScalarTower R S X] in
include hm in
theorem norm_commute (x : A) :
    c ((Norms.sub ρ φ.ker).norm x) = (Norms.sub τ φ.ker).norm (c x) := by
  rw [norm_apply,norm_apply,map_sum]
  exact sum_congr rfl (fun k _ => hm k.val x)

def normMap (h : invariants ρ φ ≤ normSpace ρ φ) :
    invariants ρ φ →ₗ[R] normSpace τ φ where
  toFun x := ⟨c x.val,by
    obtain ⟨y,hy⟩ := h x.property
    exact ⟨c y,(norm_commute φ c hm y).symm.trans (congrArg c hy)⟩⟩
  map_add' x y := Subtype.ext (map_add c x.val y.val)
  map_smul' r x := Subtype.ext (map_smul c r x.val)

variable (h : invariants ρ φ ≤ normSpace ρ φ)

@[simp] theorem normMap_apply (x : invariants ρ φ) :
    (normMap φ c hm h x).val = c x.val := rfl

theorem normMap_move (hφ : Function.Surjective φ) (t : T) (x : invariants ρ φ) :
    normMap φ c hm h (deflate ρ φ hφ t x) =
      normDeflate τ φ hφ t (normMap φ c hm h x) := by
  obtain ⟨g,rfl⟩ := hφ t
  apply Subtype.ext
  rw [normMap_apply,deflate_move,normDeflate_move,normMap_apply,hm]

theorem normMap_inclusion (x : invariants ρ φ) :
    normInclusion τ φ (normMap φ c hm h x) = fixedMap φ c hm x := rfl

end
end CommutingLifts.LieVertices.NormChange
