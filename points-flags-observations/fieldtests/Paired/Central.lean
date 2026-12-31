import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-
MIT License

Copyright (c) 2026 AxelHu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- ShuffleDensity.lean -/
/-! Algebraic density for pairs of reorderings. The only topology used
is vanishing of polynomials in the chosen coordinates. -/
noncomputable section
open Set
open scoped commutatorElement
namespace Critical.Shuffle

variable {X Y I J G : Type*}

/-- Coordinate polynomials, including their restrictions to subvarieties. -/
inductive Regular (c : X → I → ℝ) : (X → ℝ) → Prop
  | const (a : ℝ) : Regular c (fun _ => a)
  | coord (i : I) : Regular c (fun x => c x i)
  | add {f g} : Regular c f → Regular c g → Regular c (fun x => f x + g x)
  | mul {f g} : Regular c f → Regular c g → Regular c (fun x => f x * g x)

def Zcl (c : X → I → ℝ) (s : Set X) : Set X :=
  {x | ∀ p, Regular c p → (∀ a ∈ s, p a = 0) → p x = 0}

def DenseIn (c : X → I → ℝ) (s : Set X) := ∀ x, x ∈ Zcl c s

def pair (c : X → I → ℝ) (x : X × X) (i : I ⊕ I) :=
  Sum.elim (c x.1) (c x.2) i

variable {c : X → I → ℝ} {d : Y → J → ℝ}

theorem subset_Zcl (c : X → I → ℝ) (s : Set X) : s ⊆ Zcl c s :=
  fun x hx _ _ vanish => vanish x hx

theorem Regular.pull {f : Y → ℝ} (hf : Regular d f) (g : X → Y)
    (h : ∀ j, Regular c (fun x => d (g x) j)) :
    Regular c (fun x => f (g x)) := by
  induction hf with
  | const a => exact .const a
  | coord j => exact h j
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem extend {s : Set X} {r : Set Y} (f : X → Y)
    (reg : ∀ j, Regular c (fun x => d (f x) j))
    (incl : ∀ x ∈ s, f x ∈ Zcl d r) :
    ∀ x ∈ Zcl c s, f x ∈ Zcl d r := by
  intro x hx p hp vanish
  exact hx _ (hp.pull f reg) (fun a ha => incl a ha p hp vanish)

variable [Group G] {a : G → I → ℝ}

/-- Regularity of translations suffices. -/
structure Translates (a : G → I → ℝ) : Prop where
  left : ∀ b i, Regular a (fun x => a (b*x) i)
  right : ∀ b i, Regular a (fun x => a (x*b) i)

theorem Translates.prod (r : Translates a) : Translates (pair a) := by
  constructor
  · rintro b (i|i)
    · exact (r.left b.1 i).pull Prod.fst (fun k => Regular.coord (Sum.inl k))
    · exact (r.left b.2 i).pull Prod.snd (fun k => Regular.coord (Sum.inr k))
  · rintro b (i|i)
    · exact (r.right b.1 i).pull Prod.fst (fun k => Regular.coord (Sum.inl k))
    · exact (r.right b.2 i).pull Prod.snd (fun k => Regular.coord (Sum.inr k))

theorem mul_Zcl (reg : Translates a) (s : Submonoid G)
    {x y : G} (hx : x ∈ Zcl a s) (hy : y ∈ Zcl a s) : x*y ∈ Zcl a s := by
  refine extend (fun t => t*y) (reg.right y) ?_ x hx
  intro u hu
  refine extend (fun t => u*t) (reg.left u) ?_ y hy
  exact fun v hv => subset_Zcl a s (s.mul_mem hu hv)

/-- If the coupled semigroup contains the diagonal and a block exchange
over a dense set, it is dense in the full product for a perfect group. -/
theorem pair_dense [Group.IsPerfect G] (reg : Translates a)
    {s : Set G} (dense : DenseIn a s) (h : Submonoid (G × G))
    (diag : ∀ u ∈ s, (u,u) ∈ h)
    (swap : ∀ u ∈ s, ∀ v ∈ s, (u*v,v*u) ∈ h) : DenseIn (pair a) h := by
  let Z := Zcl (pair a) h
  have mult : ∀ {x y : G × G}, x ∈ Z → y ∈ Z → x*y ∈ Z := mul_Zcl reg.prod h
  have diagonal (u : G) : (u,u) ∈ Z := by
    refine extend (fun w => (w,w)) ?_ (fun x hx => subset_Zcl _ _ (diag x hx)) u (dense u)
    rintro (i|i) <;> exact .coord i
  have exchange (u v : G) : (u*v,v*u) ∈ Z := by
    refine extend (fun w => (w*v,v*w)) ?_ ?_ u (dense u)
    · rintro (i|i)
      · exact reg.right v i
      · exact reg.left v i
    intro x hx
    refine extend (fun w => (x*w,w*x)) ?_ ?_ v (dense v)
    · rintro (i|i)
      · exact reg.left x i
      · exact reg.right x i
    exact fun y hy => subset_Zcl _ _ (swap x hx y hy)
  have comm (u v : G) : (⁅u,v⁆, (1:G)) ∈ Z := by
    have step := mult (exchange u v) (diagonal (v*u)⁻¹)
    rw [Prod.mk_mul_mk,mul_inv_cancel] at step
    simpa only [mul_inv_rev,commutatorElement_def,mul_assoc] using step
  let N : Subgroup G := {
    carrier := {x | (x,(1:G)) ∈ Z ∧ (x⁻¹,(1:G)) ∈ Z}
    one_mem' := by simpa using (diagonal 1)
    mul_mem' := by
      intro x y hx hy
      exact ⟨by simpa using mult hx.1 hy.1,by simpa using mult hy.2 hx.2⟩
    inv_mem' := by
      intro x hx
      exact ⟨hx.2,by simpa using hx.1⟩ }
  have all : commutator G ≤ N := by
    rw [commutator_eq_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨u,v,rfl⟩
    exact ⟨comm u v,by rw [commutatorElement_inv]; exact comm v u⟩
  rintro ⟨x,y⟩
  have hx : x*y⁻¹ ∈ N := all Group.IsPerfect.mem_commutator
  simpa using mult hx.1 (diagonal y)

end Critical.Shuffle
end

/- SpecialPairs.lean -/
/-! Density for the actual real special linear group. -/
noncomputable section
open Set Matrix
open scoped commutatorElement
namespace Critical.Shuffle

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev SLg (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix.SpecialLinearGroup n ℝ

def entries (x : SLg n) (p : n × n) := x p.1 p.2

omit [Fintype n] in
theorem Regular.sum {X I : Type*} {a : X → I → ℝ}
    (s : Finset n) (f : n → X → ℝ) (h : ∀ i, Regular a (f i)) :
    Regular a (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (c := a) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i) ih

theorem sl_translates : Translates (entries (n := n)) := by
  constructor
  · rintro b ⟨i,j⟩
    change Regular entries (fun x : SLg n => ∑ k, b i k * x k j)
    exact Regular.sum (a := entries (n := n)) Finset.univ (fun k (x : SLg n) => b i k * x k j)
      (fun k => .mul (.const _) (.coord (k,j)))
  · rintro b ⟨i,j⟩
    change Regular entries (fun x : SLg n => ∑ k, x i k * b k j)
    exact Regular.sum (a := entries (n := n)) Finset.univ (fun k (x : SLg n) => x i k * b k j)
      (fun k => .mul (.coord (i,k)) (.const _))

def pivot (i j : n) (a : ℝ) (k : n) :=
  if k = i then a else if k = j then a⁻¹ else 1

theorem pivot_det (i j : n) (h : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    (diagonal (pivot i j a)).det = 1 := by
  have eq : pivot i j a = fun k => (if k = i then a else 1) *
      (if k = j then a⁻¹ else 1) := by
    funext k
    by_cases e : k = i
    · simp [e,pivot,h]
    · simp [e,pivot]
  rw [det_diagonal,eq,Finset.prod_mul_distrib]
  simp [ha]

def shear (i j : n) (h : i ≠ j) (a : ℝ) : SLg n :=
  ⟨transvection i j a,det_transvection_of_ne i j h a⟩

theorem scale_shear (i j : n) (h : i ≠ j) (y : ℝ) :
    diagonal (pivot i j 2) * transvection i j y =
    transvection i j (4*y) * diagonal (pivot i j 2) := by
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases u : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := u
    simp [pivot,h,h.symm,transvection]
    ring
  · have e : ¬(i = a ∧ j = b) := fun v => u ⟨v.1.symm, v.2.symm⟩
    simp only [transvection, Matrix.add_apply, Matrix.single_apply, e, if_false,
      add_zero, one_apply]
    by_cases w : a = b
    · subst b
      simp
    · simp [w]

theorem shear_mem (i j : n) (h : i ≠ j) (x : ℝ) :
    shear i j h x ∈ commutator (SLg n) := by
  let d : SLg n := ⟨diagonal (pivot i j 2),pivot_det i j h (by norm_num)⟩
  let t := shear i j h (x/3)
  have e : d*t = shear i j h x * t * d := by
    apply Subtype.ext
    change diagonal (pivot i j 2) * transvection i j (x/3) =
      transvection i j x * transvection i j (x/3) * diagonal (pivot i j 2)
    rw [transvection_mul_transvection_same i j h,scale_shear i j h]
    rw [show 4*(x/3) = x+x/3 by ring]
  have r : ⁅d,t⁆ = shear i j h x := by
    rw [commutatorElement_def,e,mul_inv_cancel_right,mul_inv_cancel_right]
  rw [← r,commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

set_option linter.unusedSimpArgs false in
theorem pivot_shears (i j : n) (h : i ≠ j) {x : ℝ} (hx : x ≠ 0) :
    diagonal (pivot i j x) =
    transvection i j (x-1) * (transvection j i 1 *
      (transvection i j (x⁻¹-1) * transvection j i (-x))) := by
  rw [← Matrix.mul_one (transvection j i (-x))]
  ext a b
  rcases eq_or_ne a i with rfl | hi
  · simp only [transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ h, transvection_mul_apply_of_ne _ _ _ _ h.symm,
      diagonal_apply, pivot, one_apply, if_true, eq_self_iff_true]
    split_ifs <;> grind
  rcases eq_or_ne a j with rfl | hj
  · simp only [transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ h, transvection_mul_apply_of_ne _ _ _ _ h.symm,
      diagonal_apply, pivot, one_apply, if_true, eq_self_iff_true]
    split_ifs <;> grind
  simp only [transvection_mul_apply_of_ne _ _ _ _ hi,transvection_mul_apply_of_ne _ _ _ _ hj,
    diagonal_apply, pivot, one_apply, if_neg hi, if_neg hj]
end Critical.Shuffle
end

/- SLPerfect.lean -/
/-! Elementary matrices generate the derived group of the real SL.
No restriction on the parity of the dimension is needed. -/
noncomputable section
open Set Matrix
namespace Critical.Shuffle
variable {n : Type*} [Fintype n] [DecidableEq n]

def InDerived (A : Matrix n n ℝ) :=
  ∃ g : SLg n, g ∈ commutator (SLg n) ∧ g.val = A

theorem InDerived.one : InDerived (1 : Matrix n n ℝ) := ⟨1,Subgroup.one_mem _,rfl⟩

theorem InDerived.mul {A B : Matrix n n ℝ} (a : InDerived A) (b : InDerived B) :
    InDerived (A*B) := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨h,hh,rfl⟩ := b
  exact ⟨g*h,Subgroup.mul_mem _ hg hh,rfl⟩

theorem InDerived.det {A : Matrix n n ℝ} (a : InDerived A) : A.det = 1 := by
  obtain ⟨g,_,rfl⟩ := a
  exact g.property

theorem elementary {i j : n} (h : i ≠ j) (x : ℝ) :
    InDerived (transvection i j x) := ⟨_,shear_mem i j h x,rfl⟩

theorem pair_scale {i j : n} (h : i ≠ j) {x : ℝ} (hx : x ≠ 0) :
    InDerived (diagonal (pivot i j x)) := by
  rw [pivot_shears i j h hx]
  exact (elementary h _).mul ((elementary h.symm _).mul
    ((elementary h _).mul (elementary h.symm _)))

theorem elementary_list (L : List (TransvectionStruct n ℝ)) :
    InDerived (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => exact .one
  | cons t l ih => exact (elementary t.hij t.c).mul ih

theorem product_of_diagonals (f : n → n → ℝ) (s : Finset n)
    (h : ∀ i ∈ s, InDerived (diagonal (f i))) :
    InDerived (diagonal (fun k => ∏ i ∈ s, f i k)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (InDerived.one (n := n))
  | @insert i s hi ih =>
    have p := (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [diagonal_mul_diagonal] at p
    simpa only [Finset.prod_insert hi,Pi.mul_def] using p

theorem determinant_one (f : n → ℝ) (det : (diagonal f).det = 1) :
    InDerived (diagonal f) := by
  rw [det_diagonal] at det
  cases isEmpty_or_nonempty n with
  | inl h => simpa only [Subsingleton.elim (diagonal f) (1 : Matrix n n ℝ)] using
      (InDerived.one (n := n))
  | inr h =>
    obtain ⟨j⟩ := h
    have nonzero (i : n) : f i ≠ 0 := by
      intro e
      exact one_ne_zero (det.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) e))
    let s := Finset.univ.erase j
    have eq : f = fun k => ∏ i ∈ s, pivot i j (f i) k := by
      funext k
      by_cases hk : k = j
      · subst k
        have inv : (∏ i ∈ s, pivot i j (f i) j) = (∏ i ∈ s, f i)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          apply Finset.prod_congr rfl
          intro i hi
          have hij := (Finset.mem_erase.mp hi).1
          simp [pivot,hij.symm]
        rw [inv]
        apply eq_inv_of_mul_eq_one_left
        exact (Finset.mul_prod_erase _ f (Finset.mem_univ j)).trans det
      · rw [Finset.prod_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)]
        · simp [pivot]
        · intro i _ ne
          simp [pivot,hk,ne.symm]
    rw [eq]
    exact product_of_diagonals (fun i => pivot i j (f i)) s
      fun i hi => pair_scale (Finset.mem_erase.mp hi).1 (nonzero i)

theorem sl_perfect (n : Type*) [Fintype n] [DecidableEq n] :
    Group.IsPerfect (SLg n) := by
  apply Group.IsPerfect.mk
  apply top_unique
  intro g _
  obtain ⟨L,R,f,eq⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hd := g.property
  rw [eq,det_mul,det_mul,(elementary_list L).det,(elementary_list R).det,one_mul,mul_one] at hd
  have ig : InDerived g.val := by
    rw [eq]
    exact ((elementary_list L).mul (determinant_one f hd)).mul (elementary_list R)
  obtain ⟨q,hq,eqg⟩ := ig
  exact (Subtype.ext eqg : q = g) ▸ hq

/-- The exchanged block pairs fill SL × SL in the real Zariski topology. -/
theorem shuffled_SL {s : Set (SLg n)} (dense : DenseIn entries s)
    (h : Submonoid (SLg n × SLg n))
    (diag : ∀ u ∈ s, (u,u) ∈ h)
    (swap : ∀ u ∈ s, ∀ v ∈ s, (u*v,v*u) ∈ h) :
    DenseIn (pair (entries (n := n))) (h : Set (SLg n × SLg n)) := by
  letI := sl_perfect n
  exact pair_dense sl_translates dense h diag swap

end Critical.Shuffle
end

/- CentralLift.lean -/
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
end
