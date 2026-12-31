module

public import CommutingLifts.LieVerticesSmallSign
public import CommutingLifts.LieVerticesSmallCyclic
public import CommutingLifts.LieVerticesSmallProjective

/-!
# The first three Lie ideals

At degree three, the generator is killed by 1 + (1 2), whereas
its translate by (1 3) is not. The test takes place entirely in
the group algebra and on the point representation. Together with
dimension two it proves indecomposability even in characteristic
three, where simplicity would be false.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

variable (K : Type) [Field K] {n : ℕ}

def generator (n : ℕ) : lie K n :=
  ⟨omegaElement K n, Submodule.mem_span_singleton_self _⟩

theorem generates (v : lie K n) : ∃ a : GroupRing K n, a • generator K n = v := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp v.property
  exact ⟨a,Subtype.ext ha⟩

theorem first_two (hn : 1 ≤ n) (ht : n ≤ 2) :
    Indecomposable (GroupRing K n) (lie K n) := by
  let : FiniteDimensional K (GroupRing K n) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : Nontrivial (lie K n) := nontrivial_lie K hn
  refine cyclic_indecomposable (generates K) (⊤ : Submodule K (lie K n))
    ?_ (fun _ => Submodule.mem_top)
  rw [finrank_top,dimension K hn]
  rcases show n = 1 ∨ n = 2 by omega with rfl | rfl <;> decide

private theorem cycle_two : cycle 3 2 = letterSwap 3 1 2 := by
  have h : cycle 3 1 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have eq := cycle_apply (n := 3) (j := 1) (by decide) x.val
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.property] at eq
    rw [eq,Equiv.Perm.one_apply]
    unfold turn
    split_ifs <;> omega
  exact (cycle_succ (n := 3) (j := 1) (by decide) (by decide)).trans
    (by rw [h,mul_one])

abbrev testThree : GroupRing K 3 := 1 + monomial K (letterSwap 3 1 2)

abbrev moveThree : GroupRing K 3 := monomial K (letterSwap 3 1 3)

theorem test_generator : testThree K • generator K 3 = 0 := by
  have hs : letterSwap 3 1 2 * letterSwap 3 1 2 = 1 := by
    rw [letterSwap,dite_eq_left (by decide)]
    simp
  have he : monomial K (letterSwap 3 1 2) * monomial K (letterSwap 3 1 2) = 1 := by
    rw [monomial,← map_mul,hs,map_one]
  apply Subtype.ext
  change testThree K * omegaElement K 3 = 0
  rw [omegaElement,show 3-1 = 1+1 by rfl,omegaAux,omegaAux,omegaAux,one_mul,cycle_two,
    ← mul_assoc,testThree,add_mul,one_mul,
    mul_sub (monomial K (letterSwap 3 1 2)),mul_one,he]
  rw [show (1 : GroupRing K 3) - monomial K (letterSwap 3 1 2) +
      (monomial K (letterSwap 3 1 2) - 1) = 0 by abel,zero_mul]

theorem test_translate : testThree K • (moveThree K • generator K 3) ≠ 0 := by
  intro h
  have hz : testThree K * (moveThree K * omegaElement K 3) = 0 :=
    congrArg Subtype.val h
  have h₁ : pointRep K 3 (testThree K * (moveThree K * omegaElement K 3)) (atom K 1) = 0 :=
    by rw [hz,map_zero,LinearMap.zero_apply]
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,omega_first K (by decide)] at h₁
  have hg := point_swap K (n := 3) (a := 1) (b := 3) (by decide) (by decide)
  have ht := point_swap K (n := 3) (a := 1) (b := 2) (by decide) (by decide)
  simp only [moveThree,testThree,map_add,map_one,LinearMap.add_apply,one_apply_eq_self,
    map_sub,atom,hg,ht] at h₁
  have hc := DFunLike.congr_fun h₁ 1
  simp [Equiv.swap_apply_def] at hc

theorem third : Indecomposable (GroupRing K 3) (lie K 3) := by
  let : FiniteDimensional K (GroupRing K 3) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : Nontrivial (lie K 3) := nontrivial_lie K (by decide)
  exact cyclic_two K (by rw [dimension K (by decide)]; rfl) (generates K)
    (testThree K) (test_generator K) _ (test_translate K)

theorem tiny (hn : 1 ≤ n) (ht : n ≤ 3) :
    Indecomposable (GroupRing K n) (lie K n) := by
  rcases show n ≤ 2 ∨ n = 3 by omega with h | rfl
  · exact first_two K hn h
  · exact third K

end
end CommutingLifts.LieVertices.Small
