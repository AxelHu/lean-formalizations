import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Group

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
