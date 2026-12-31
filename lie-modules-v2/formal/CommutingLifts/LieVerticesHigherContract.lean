module

public import CommutingLifts.LieVerticesHigherCoordinates

/-!
# Contracting normalized cochains on coinduced coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def Retracts (ρ : Rep R G A) : Prop :=
  ∃ f : (G → A) →ₗ[R] A, Equivariant (coind R G A) ρ f ∧ Function.LeftInverse f (insert ρ)

def evaluate (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A] :
    (G → G → A) →ₗ[R] (G → A) where
  toFun y g := y g 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coind_retracts (R G A : Type) [CommRing R] [Group G] [AddCommGroup A] [Module R A] :
    Retracts (coind R G A) :=
  ⟨evaluate R G A,fun _ _ => rfl,fun y => funext fun g => congrArg y (one_mul g)⟩

variable (ρ : Rep R G A)

theorem shift_section (h : Retracts ρ) :
    ∃ s : (Off G → A) →ₗ[R] (G → A),
      Equivariant (shift ρ) (coind R G A) s ∧ Function.LeftInverse (erase ρ) s := by
  obtain ⟨t,ht,hi⟩ := h
  let q := LinearMap.id - (insert ρ).comp t
  have hm (x : G → A) : q (extend R (erase ρ x)) = q x := by
    rw [eq_sub_iff_add_eq.mpr (reconstruct ρ x),map_sub]
    have : q (insert ρ (x 1)) = 0 := by
      change insert ρ (x 1) - insert ρ (t (insert ρ (x 1))) = 0
      rw [hi,sub_self]
    rw [this,sub_zero]
  refine ⟨q.comp (extend R),?_,?_⟩
  · intro g x
    change q (extend R (erase ρ (coind R G A g (extend R x)))) =
      coind R G A g (q (extend R x))
    rw [hm]
    change coind R G A g (extend R x) - insert ρ (t (coind R G A g (extend R x))) =
      coind R G A g (extend R x - insert ρ (t (extend R x)))
    rw [ht,insert_move,map_sub]
  intro x
  change erase ρ (extend R x - insert ρ (t (extend R x))) = x
  rw [map_sub,erase_insert,erase_extend,sub_zero]

theorem shift_retracts (h : Retracts ρ) : Retracts (shift ρ) := by
  obtain ⟨s,hs,hi⟩ := shift_section ρ h
  obtain ⟨f,hf,hf'⟩ := coind_retracts R G A
  refine ⟨(erase ρ).comp (f.comp (post s)),?_,?_⟩
  · intro g x
    exact (congrArg (erase ρ) (hf g (post s x))).trans (erase_equivariant ρ g _)
  intro x
  have he : post s (insert (shift ρ) x) = insert (coind R G A) (s x) :=
    funext fun g => hs g x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,hf',hi]

theorem delta_onto (h : Retracts ρ) {x : Off G → A} (hx : Fixed (shift ρ) x) :
    ∃ y : A, delta ρ y = x := by
  obtain ⟨s,hs,hi⟩ := shift_section ρ h
  have hf : Fixed (coind R G A) (s x) :=
    fun g => (hs g x).symm.trans (congrArg s (hx g))
  exact ⟨s x 1,(congrArg (erase ρ) (fixed_coind.mp hf).symm).trans (hi x)⟩

namespace Standard

theorem exact_positive (h : Retracts ρ) (n : ℕ) (x : ix G (n+2) → A)
    (hx : diff R G (n+2) ρ x = 0) : ∃ y, diff R G (n+1) ρ y = x := by
  induction n generalizing A with
  | zero =>
    have he : diff R G 1 (shift ρ) (nest R x) = 0 :=
      funext fun t => funext fun u => congrFun hx (t,u)
    obtain ⟨y,hy⟩ := delta_onto ρ h ((first _ _).mp he)
    refine ⟨fun _ => y,?_⟩
    funext p
    obtain ⟨⟨⟩,t⟩ := p
    exact congrFun hy t
  | succ n ih =>
    have he : diff R G (n+2) (shift ρ) (nest R x) = 0 :=
      funext fun t => funext fun u => congrFun hx (t,u)
    obtain ⟨y,hy⟩ := ih (shift ρ) (shift_retracts ρ h) _ he
    exact ⟨flat R y,congrArg (flat R) hy⟩

theorem resolves (R G : Type) [CommRing R] [Group G] : (model R G).Resolves :=
  fun A _ _ => exact_positive _ (coind_retracts R G A)

end Standard

end
end CommutingLifts.LieVertices.Higher
