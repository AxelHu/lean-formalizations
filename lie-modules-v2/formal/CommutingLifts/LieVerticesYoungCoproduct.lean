module

public import CommutingLifts.LieVerticesYoungWords
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The unshuffle coproduct and its primitive subspace
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A B K : Type} [CommRing K]

abbrev Square (K A : Type) [CommRing K] := W K A ⊗[K] W K A

def delta : W K A →ₐ[K] Square K A :=
  insertLetters (fun a => X K a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X K a)

def linearPart : W K A →ₗ[K] Square K A :=
  Algebra.TensorProduct.includeLeft.toLinearMap +
    Algebra.TensorProduct.includeRight.toLinearMap

theorem linearPart_apply (u : W K A) :
    linearPart u = u ⊗ₜ[K] 1 + 1 ⊗ₜ[K] u := rfl

def primitives (K A : Type) [CommRing K] : Submodule K (W K A) :=
  LinearMap.ker ((delta (K := K) (A := A)).toLinearMap - linearPart)

theorem prim_iff (u : W K A) :
    u ∈ primitives K A ↔ delta u = u ⊗ₜ[K] 1 + 1 ⊗ₜ[K] u :=
  by rw [primitives,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]; rfl

theorem prim_X (a : A) : X K a ∈ primitives K A := by
  rw [prim_iff,delta,insert_X]

theorem delta_X (a : A) : delta (X K a) = X K a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] X K a :=
  (prim_iff _).mp (prim_X _)

theorem prim_bracket {u v : W K A} (hu : u ∈ primitives K A) (hv : v ∈ primitives K A) :
    bracket u v ∈ primitives K A := by
  rw [prim_iff, bracket, map_sub, map_mul, map_mul, (prim_iff _).mp hu, (prim_iff _).mp hv]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem prim_comb (v : List A) : comb K v ∈ primitives K A := by
  induction v using List.reverseRecOn with
  | nil => exact zero_mem _
  | append_singleton v a ih =>
    by_cases h : v = []
    · subst v; exact prim_X a
    rw [comb_concat h]
    exact prim_bracket ih (prim_X a)

theorem delta_natural (f : W K A →ₐ[K] W K B) (hf : ∀ a, f (X K a) ∈ primitives K B)
    (u : W K A) : delta (f u) = Algebra.TensorProduct.map f f (delta u) := by
  induction u using on_cons with
  | one => simp only [map_one]
  | cons a u ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih, (prim_iff _).mp (hf a), delta_X,
      map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
  | add _ _ hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | smul _ _ hu => rw [map_smul, map_smul, map_smul, map_smul, hu]

theorem prim_map (f : W K A →ₐ[K] W K B) (hf : ∀ a, f (X K a) ∈ primitives K B)
    {u : W K A} (hu : u ∈ primitives K A) : f u ∈ primitives K B := by
  rw [prim_iff,delta_natural f hf,(prim_iff _).mp hu,map_add,
    Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one]

theorem prim_reflect (f : W K A →ₐ[K] W K B) (hf : ∀ a, f (X K a) ∈ primitives K B)
    (g : W K B →ₗ[K] W K A) (hg : ∀ u, g (f u) = u)
    {u : W K A} (hu : f u ∈ primitives K B) : u ∈ primitives K A := by
  have h₁ : g 1 = 1 := by simpa only [map_one] using hg 1
  have he (z : Square K A) : TensorProduct.map g g (Algebra.TensorProduct.map f f z) = z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | tmul x y => rw [Algebra.TensorProduct.map_tmul,TensorProduct.map_tmul,hg,hg]
  rw [prim_iff,← he (delta u),← delta_natural f hf,(prim_iff _).mp hu,map_add,
    TensorProduct.map_tmul,TensorProduct.map_tmul,hg,h₁]

end
end CommutingLifts.LieVertices.Young
