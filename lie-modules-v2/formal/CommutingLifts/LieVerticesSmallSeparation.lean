module

public import CommutingLifts.LieVerticesProjective
public import CommutingLifts.LieVerticesRetracts

/-!
# Detecting a proper summand by two representations

If g w has a nonzero eigenvalue in one representation and g
annihilates a representation on which w acts nontrivially, the
Fitting idempotent can be taken in the smaller left ideal A(g w).
It gives a nontrivial decomposition of A w. Neither representation
has to be irreducible. No radical or multiplicity theorem is used.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Submodule Actual

section

variable {A K B V : Type} [Ring A] [Field K] [Algebra K A] [Ring B]
    [AddCommGroup V] [Module K V]

theorem entry_split [StablePowers A] (ρ : A →ₐ[K] Module.End K V) (ψ : A →+* B)
    {w g : A} {x : V} {c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (he : ρ (g * w) x = c • x) (hg : ψ g = 0) (hw : ψ w ≠ 0) :
    Decomposable A (span A {w} : Submodule A A) := by
  obtain ⟨e,he',hi,hne⟩ := idempotent_of_entry ρ (g := 1) (w := g * w) hx hc
    (by rw [one_mul]; exact he)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he'
  change a * (g * w) = e at ha
  have hψ : ψ e = 0 := by rw [← ha,map_mul,map_mul,hg,zero_mul,mul_zero]
  let I : Submodule A A := span A {w}
  have hmem : e ∈ I := mem_span_singleton.mpr ⟨a * g, (mul_assoc a g w).trans ha⟩
  let p : Module.End A I := (LinearMap.mulRight A e).domRestrict I |>.codRestrict I
    (fun b => I.smul_mem b.val hmem)
  refine split_iff.mpr ⟨p,?_,?_,?_⟩
  · apply LinearMap.ext
    intro b
    apply Subtype.ext
    change b.val * e * e = b.val * e
    rw [mul_assoc,hi.eq]
  · intro h
    exact hne (hi.eq.symm.trans (congrArg Subtype.val
      (DFunLike.congr_fun h (⟨e,hmem⟩ : I))))
  · intro h
    have hp : w * e = w := congrArg Subtype.val
      (DFunLike.congr_fun h (⟨w,mem_span_singleton_self w⟩ : I))
    apply hw
    calc
      ψ w = ψ (w * e) := congrArg ψ hp.symm
      _ = 0 := by rw [map_mul,hψ,mul_zero]

end

variable (K : Type) [Field K] {n : ℕ}

abbrev atom (i : ℕ) : ℕ →₀ K := Finsupp.single i 1

private theorem away {m i : ℕ} (hi : m + 1 < i) :
    word turn (m+1) (atom K (i+1)) = 0 := by
  unfold atom
  rw [word_succ, show turn (m+2) (i+1) = i+1 by unfold turn; split_ifs <;> omega,sub_self]

private theorem first (m : ℕ) :
    word turn (m+1) (atom K 1) = atom K 1 - atom K 2 := by
  induction m with
  | zero => rw [atom,word_succ]; rfl
  | succ m ih =>
    rw [atom,word_succ,show turn (m+1+2) 1 = m+1+2 by rfl]
    exact (congrArg₂ (· - ·) ih (away K (m := m) (i := m+2) (by omega))).trans
      (sub_zero _)

theorem omega_first (hn : 2 ≤ n) :
    pointRep K n (omegaElement K n) (atom K 1) = atom K 1 - atom K 2 := by
  rw [omega_point K (by omega),show n-1 = n-2+1 by omega]
  exact first K _

theorem point_nonzero (hn : 2 ≤ n) : pointRep K n (omegaElement K n) ≠ 0 := by
  intro h
  have h₁ := omega_first K hn
  rw [h,LinearMap.zero_apply] at h₁
  have h₂ := DFunLike.congr_fun h₁ 1
  simp [atom] at h₂

end
end CommutingLifts.LieVertices.Small
