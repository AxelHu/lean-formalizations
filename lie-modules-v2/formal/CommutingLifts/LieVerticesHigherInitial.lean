module

public import CommutingLifts.LieVerticesHigherConnect

/-!
# Comparing the first two degrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

variable (ρ : Rep R G A)

def test : A →ₗ[R] (G → A) := insert ρ - diag R G

theorem test_zero (x : A) : test ρ x = 0 ↔ Fixed ρ x := by
  rw [test,LinearMap.sub_apply,sub_eq_zero]
  exact ⟨fun h g => congrFun h g,fun h => funext h⟩

abbrev fixedWindow : Window R :=
  ⟨box R A,box R A,box R (G → A),0,test ρ,fun _ => map_zero _⟩

abbrev oneWindow : Window R :=
  ⟨box R A,box R (Off G → A),box R (G → Off G → A),delta ρ,test (shift ρ),
    fun x => (test_zero _ _).mpr (delta_fixed ρ x)⟩

namespace Model

variable (C : Model R G)

def degreeZero : (fixedWindow ρ).H ≃ₗ[R] C.H ρ 0 := by
  refine (fixedWindow ρ).byMap (C.window ρ 0) (diag R (C.idx 1)) ?_ ?_ ?_
  · exact fun x hx => (C.start ρ _).mpr ((test_zero ρ x).mp hx)
  · intro y hy
    refine ⟨y C.pt,0,(test_zero ρ _).mpr ((C.start ρ y).mp hy),?_⟩
    rw [map_zero,add_zero]
    exact C.base_const y
  intro x _
  constructor
  · rintro ⟨y,hy⟩
    change C.d ρ 0 y = diag R (C.idx 1) x at hy
    rw [C.vacuous y,map_zero] at hy
    exact ⟨0,congrFun hy C.pt⟩
  rintro ⟨y,rfl⟩
  exact ⟨0,(map_zero _).trans (map_zero _).symm⟩

def degreeOne (h : C.Resolves) : (oneWindow ρ).H ≃ₗ[R] C.H ρ 1 := by
  let k := diag (A := Off G → A) R (C.idx 1)
  refine (oneWindow ρ).byMap (C.window ρ 1) ((C.connect 0).comp k) ?_ ?_ ?_
  · intro x hx
    exact C.connect_closed ρ ((C.start _ (k x)).mpr ((test_zero (shift ρ) x).mp hx))
  · intro y hy
    obtain ⟨x,z,hx,hz⟩ := C.connect_onto ρ h (n := 0) (u := y) hy
    refine ⟨x C.pt,z,(test_zero (shift ρ) (x C.pt)).mpr ((C.start _ x).mp hx),?_⟩
    change C.connect 0 (k (x C.pt)) + C.d ρ 1 z = y
    rw [show k (x C.pt) = x from C.base_const x]
    exact hz
  intro x hx
  have hx' : C.d (shift ρ) 1 (k x) = 0 :=
    (C.start _ _).mpr ((test_zero _ _).mp hx)
  refine (C.connect_exact ρ hx').trans ?_
  constructor
  · rintro ⟨y,hy,he⟩
    have hf := fixed_coind.mp ((C.start _ _).mp hy)
    exact ⟨y C.pt 1,(congrArg (erase ρ) hf.symm).trans (congrFun he C.pt)⟩
  rintro ⟨z,rfl⟩
  exact ⟨fun _ => diag R G z,(C.start _ _).mpr (fun _ => rfl),rfl⟩

end Model

end
end CommutingLifts.LieVertices.Higher
