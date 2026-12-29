import SLPerfect
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A central coordinate may be arbitrarily correlated with the matrix.
The commutator calculation separates out the whole derived group.
We work with real logarithms on the split central torus. -/
noncomputable section
open Set Matrix
open scoped commutatorElement
namespace Critical.Shuffle

variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem Regular.prod {X I : Type*} {a : X → I → ℝ}
    (s : Finset n) (f : n → X → ℝ) (h : ∀ i, Regular a (f i)) :
    Regular a (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (c := a) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i) ih

theorem regular_inverse (i j : n) :
    Regular entries (fun x : SLg n => x⁻¹ i j) := by
  simp only [SpecialLinearGroup.coe_inv,adjugate_apply,det_apply']
  apply Regular.sum
  intro σ
  apply Regular.mul (.const _)
  apply Regular.prod
  intro k
  by_cases h : σ k = j
  · simp only [h,updateRow_self]
    exact .const _
  · simp only [updateRow_ne h]
    exact .coord (σ k,k)

theorem regular_mult {X I : Type*} {a : X → I → ℝ}
    {f g : X → SLg n} (hf : ∀ i j, Regular a (fun x => f x i j))
    (hg : ∀ i j, Regular a (fun x => g x i j)) (i j : n) :
    Regular a (fun x => (f x * g x) i j) := by
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  exact Regular.sum _ _ (fun k => .mul (hf i k) (hg k j))

theorem comm_reg (y : SLg n) (i j : n) :
    Regular entries (fun x : SLg n => ⁅x,y⁆ i j) := by
  simp only [commutatorElement_def]
  apply regular_mult (g := fun _ => y⁻¹) _ (fun _ _ => .const _)
  apply regular_mult (g := fun x => x⁻¹) _ regular_inverse
  exact regular_mult (a := entries) (f := id) (g := fun _ => y) (fun u v => .coord (u,v))
    (fun _ _ => .const _)

/-- A Zariski closed subgroup of SL × R (central coordinate written
additively). Only slices in SL are needed for the derived subgroup. -/
structure Lift (n : Type*) [Fintype n] [DecidableEq n] where
  has : SLg n → ℝ → Prop
  one : has 1 0
  inv : ∀ {x a}, has x a → has x⁻¹ (-a)
  mul : ∀ {x y a b}, has x a → has y b → has (x*y) (a+b)
  closed : ∀ x ∈ Zcl entries {g | has g 0}, has x 0

theorem Lift.derived (H : Lift n) {s : Set (SLg n)} (dense : DenseIn entries s)
    (proj : ∀ x ∈ s, ∃ a, H.has x a) (x : SLg n) : H.has x 0 := by
  let N : Subgroup (SLg n) := {
    carrier := {g | H.has g 0}
    one_mem' := H.one
    inv_mem' := fun {_} h => by simpa using H.inv h
    mul_mem' := fun {_ _} a b => by simpa using H.mul a b }
  have comm (u v : SLg n) (hu : u ∈ s) (hv : v ∈ s) : ⁅u,v⁆ ∈ N := by
    obtain ⟨a,ha⟩ := proj _ hu
    obtain ⟨b,hb⟩ := proj _ hv
    have t := H.mul (H.mul (H.mul ha hb) (H.inv ha)) (H.inv hb)
    rw [show a+b+ -a+ -b = 0 by ring] at t
    exact t
  have lift (v u : SLg n) (h : ∀ g ∈ s, ⁅g,v⁆ ∈ N) : ⁅u,v⁆ ∈ N := by
    apply H.closed
    exact extend (fun g => ⁅g,v⁆) (fun i => comm_reg v i.1 i.2)
      (fun a ha => subset_Zcl _ _ (h a ha)) u (dense u)
  have all : commutator (SLg n) ≤ N := by
    rw [commutator_eq_closure,Subgroup.closure_le]
    rintro _ ⟨u,v,rfl⟩
    apply lift
    intro g hg
    rw [← commutatorElement_inv]
    apply N.inv_mem
    exact lift g v (fun a ha => comm a g ha hg)
  letI := sl_perfect n
  exact all (Group.IsPerfect.mem_commutator (g := x))

end Critical.Shuffle
