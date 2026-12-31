module
public import CommutingLifts.LieVerticesFirstJump

/-!
# Extending the finite primary coordinates to the literal direct sum over all primes.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Higher
namespace LieLattice

def finite_support {I J : Type} [Fintype J] (b : J ↪ I) (M : I → Type)
    [∀ i, AddCommGroup (M i)] (h : ∀ i, i ∉ Set.range b → Subsingleton (M i)) :
    DirectSum I M ≃ₗ[ℤ] ((j : J) → M (b j)) := by
  let f : DirectSum I M →ₗ[ℤ] ((j : J) → M (b j)) :=
    LinearMap.pi fun j => DirectSum.component ℤ I M (b j)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    apply DirectSum.ext_component ℤ
    intro i
    by_cases hi : i ∈ Set.range b
    · obtain ⟨j,rfl⟩ := hi
      exact congrFun he j
    exact (h i hi).elim _ _
  · intro y
    refine ⟨∑ j, DirectSum.lof ℤ I M (b j) (y j),?_⟩
    funext i
    change DirectSum.component ℤ I M (b i) _ = _
    rw [map_sum,sum_eq_single i]
    · rw [DirectSum.component.of,dite_eq_left rfl]
    · intro j _ hj
      rw [DirectSum.component.of,dite_eq_right (b.injective.ne hj)]
    · exact fun ht => (ht (mem_univ i)).elim

def among (n : ℕ) : Primary.Index n ↪ Nat.Primes where
  toFun q := ⟨q.val,Primary.prime n q⟩
  inj' _ _ h := Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)

abbrev SumAt (r : ℕ → ℕ) :=
  DirectSum Nat.Primes (fun q => Fin (r q.val) → ZMod q.val)

def to_primes {n : ℕ} (hn : n ≠ 0) (r : ℕ → ℕ)
    (h : ∀ p, Nat.Prime p → ¬p ∣ n → r p = 0) :
    SumAt r ≃ₗ[ℤ] ((p : Primary.Index n) → Fin (r p.val) → ZMod p.val) := by
  refine finite_support (among n) (fun q => Fin (r q.val) → ZMod q.val) ?_
  intro q hq
  have hd : ¬q.val ∣ n := fun e =>
    hq ⟨⟨q.val,Nat.mem_primeFactors.mpr ⟨q.property,e,hn⟩⟩,rfl⟩
  rw [h q.val q.property hd]
  infer_instance

end LieLattice

end LieVertices

end
end CommutingLifts
