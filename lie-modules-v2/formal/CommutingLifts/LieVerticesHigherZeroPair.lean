module

public import CommutingLifts.LieVerticesHigherReduction

/-!
# In residue characteristic the scalar pair splits into both rows
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def zeroPair (D : Adjacent R) : (D.scalar 0).fibre.H ≃ₗ[R] D.high.H × D.low.H := by
  let l := (LinearEquiv.refl R D.M).prodCongr (LinearEquiv.neg R (M := D.L))
  let m := LinearEquiv.refl R (D.N × D.M)
  let r := (LinearEquiv.refl R D.P).prodCongr (LinearEquiv.neg R (M := D.N))
  refine (windowIso (X := (D.scalar 0).fibre) (Y := D.high.prod D.low)
    l m r ?_ ?_).trans (Window.prodIso _ _)
  · intro x
    change (D.b x.1,(0 : R) • x.1 - D.a x.2) = (D.b x.1,D.a (-x.2))
    rw [zero_smul,zero_sub,map_neg]
  intro x
  change (D.c x.1,-((0 : R) • x.1 - D.b x.2)) = (D.c x.1,D.b x.2)
  rw [zero_smul,zero_sub,neg_neg]

theorem regular_rows (C : Model R G) (p : R) (ρ : Rep R G A) (h : IsSMulRegular A p)
    (x : Tensor.Tot C 1 A) (hx : Tensor.diff C (Tensor.scalar ρ p) 1 true x = 0) : x = 0 := by
  have he := ((Tensor.start C (Tensor.scalar ρ p) true x).mp hx).2
  have hz : Tensor.front x C.pt = 0 := h (he.trans (smul_zero p).symm)
  apply Tensor.split
  · rw [map_zero,← C.base_const (Tensor.front x),hz]
    rfl
  exact (Tensor.empty _).trans (Tensor.empty _).symm

def zeroOdd (C : Model R G) (p : R) (ρ : Rep R G A) (h : IsSMulRegular A p) :
    (Tensor.window C (Tensor.scalar ρ p) 0 true).H ≃ₗ[R] (Empty → R) := by
  apply (Tensor.window C (Tensor.scalar ρ p) 0 true).compare 0
  · intro x
    exact ⟨0,funext fun i => nomatch i⟩
  intro x
  exact ⟨fun _ => ⟨0,(map_zero _).trans (regular_rows C p ρ h x.val x.property).symm⟩,
    fun _ => rfl⟩

def fieldOdd (C : Model R G) (ρ : Rep R G A) :
    (Tensor.window C (Tensor.scalar ρ 0) 0 true).H ≃ₗ[R] C.H ρ 0 := by
  let X := Tensor.window C (Tensor.scalar ρ 0) 0 true
  refine X.byMap (C.window ρ 0) Tensor.front ?_ ?_ ?_
  · intro x hx
    exact congrArg Tensor.front hx
  · intro x hx
    refine ⟨Tensor.head x,0,?_,?_⟩
    · exact (Tensor.start C (Tensor.scalar ρ 0) true _).mpr
        ⟨(C.start ρ x).mp hx,zero_smul _ _⟩
    rw [map_zero,add_zero]
    rfl
  intro x _
  constructor
  · rintro ⟨z,hz⟩
    change C.d ρ 0 z = Tensor.front x at hz
    rw [C.vacuous z,map_zero] at hz
    exact ⟨0,(map_zero _).trans (Tensor.split ((map_zero _).trans hz)
      ((Tensor.empty _).trans (Tensor.empty _).symm))⟩
  rintro ⟨z,rfl⟩
  exact ⟨0,(map_zero _).trans (map_zero _).symm⟩

end
end CommutingLifts.LieVertices.Higher
