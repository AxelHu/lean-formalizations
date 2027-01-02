module
public import PrefixChoice.OneFactor
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Unrestricted integral multipliers, bounded evaluation sites

Correctness is tested on every product of affine forms. By expanding
into monomials this is equivalent to exactness on every multiaffine
polynomial. Row counts include repetitions and zero coefficients.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset

variable {I R : Type} [Fintype I] [Fintype R]

def Correct (c : R → ℤ) (p : R → I → ℤ) (D : ℤ) : Prop :=
  ∀ v e : I → ℤ,
    ∑ r, c r * ∏ i, (v i + p r i * e i) = D * ∏ i, e i

def HasRule (I : Type) [Fintype I] (D : ℤ) (n : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (c : R → ℤ) (p : R → I → ℤ),
    Fintype.card R = n ∧ (∀ r i, -1 ≤ p r i ∧ p r i ≤ 2) ∧ Correct c p D

variable {J : Type} [Fintype J] {n m : ℕ} {D E : ℤ}

theorem HasRule.relabel (A : HasRule I D n) (h : Fintype.card I = Fintype.card J) :
    HasRule J D n := by
  obtain ⟨R,hR,c,p,hc,hp,he⟩ := A
  let f := Fintype.equivOfCardEq h
  refine ⟨R,hR,c,fun r j => p r (f.symm j),hc,fun r j => hp r _,fun v e => ?_⟩
  have h₁ (r : R) : ∏ j, (v j + p r (f.symm j) * e j) =
      ∏ i, (v (f i) + p r i * e (f i)) :=
    Fintype.prod_equiv f.symm _ _ fun j => by simp
  have h₂ : (∏ j, e j) = ∏ i, e (f i) :=
    Fintype.prod_equiv f.symm _ _ fun j => by simp
  simp_rw [h₁,h₂]
  exact he (fun i => v (f i)) (fun i => e (f i))

theorem HasRule.combine (A : HasRule I D n) (B : HasRule I E m) (a b : ℤ) :
    HasRule I (a * D + b * E) (n + m) := by
  obtain ⟨R,hR,c,p,hc,hp,he⟩ := A
  obtain ⟨S,hS,d,q,hd,hq,hf⟩ := B
  refine ⟨R ⊕ S,inferInstance,Sum.elim (fun r => a*c r) (fun r => b*d r),
    Sum.elim p q,?_,?_,?_⟩
  · rw [Fintype.card_sum,hc,hd]
  · rintro (r | r)
    · exact hp r
    exact hq r
  intro v e
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
  rw [he v e,hf v e]
  ring

theorem HasRule.tensor (A : HasRule I D n) (B : HasRule J E m) :
    HasRule (I ⊕ J) (D * E) (n * m) := by
  obtain ⟨R,hR,c,p,hc,hp,he⟩ := A
  obtain ⟨S,hS,d,q,hd,hq,hf⟩ := B
  refine ⟨R × S,inferInstance,fun z => c z.1 * d z.2,
    fun z => Sum.elim (p z.1) (q z.2),?_,?_,?_⟩
  · rw [Fintype.card_prod,hc,hd]
  · rintro z (i | j)
    · exact hp _ _
    exact hq _ _
  intro v e
  have h := congrArg₂ (· * ·) (he (v ∘ Sum.inl) (e ∘ Sum.inl))
    (hf (v ∘ Sum.inr) (e ∘ Sum.inr))
  rw [Fintype.sum_mul_sum] at h
  rw [Fintype.sum_prod_type,Fintype.prod_sum_type e]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [Fintype.prod_sum_type]
    simp only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
    ring
  simp only [Function.comp_apply]
  ring

end PrefixChoice.Stencil
