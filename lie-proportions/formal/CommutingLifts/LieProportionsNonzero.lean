module
public import CommutingLifts.LieProportionsDynkin

/-!
# Two by two endomorphisms witness a nonzero Lie power in every positive degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module

variable (K : Type) [Field K]

def off : Module.End K (K × K) := (LinearMap.inl K K K).comp (LinearMap.snd K K K)
def diag : Module.End K (K × K) := (LinearMap.inr K K K).comp (LinearMap.snd K K K)

theorem off_bracket : off K * diag K - diag K * off K = off K := by
  have h₁ : off K * diag K = off K := by rfl
  have h₂ : diag K * off K = 0 := by
    exact LinearMap.ext fun _ => rfl
  rw [h₁,h₂,sub_zero]

theorem off_nonzero : off K ≠ 0 := by
  intro h
  have he := congrArg Prod.fst (LinearMap.congr_fun h (0,1))
  exact one_ne_zero (α := K) he

variable {A : Type}

def evaluate (s : A → Module.End K (K × K)) :
    Words K A →ₐ[K] Module.End K (K × K) :=
  MonoidAlgebra.lift K _ _ (FreeMonoid.lift s)

theorem eval_letter (s : A → Module.End K (K × K)) (a : A) :
    evaluate K s (put (fun _ : Fin 1 => a) (1 : Regular K 1)) = s a := by
  rw [put_one,monomial,evaluate,MonoidAlgebra.lift_of,FreeMonoid.lift_ofList]
  simp [List.ofFn_succ]

theorem witness (s : A → Module.End K (K × K)) (a b : A) (ha : s a = off K)
    (hb : s b = diag K) (n : ℕ) :
    ∃ x ∈ lie K A (n+1), evaluate K s x = off K := by
  induction n with
  | zero => exact ⟨_,lie_one K (fun _ => a), (eval_letter K s a).trans ha⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    exact ⟨_, append_letter (fun _ => b) hx, by
      rw [map_sub,map_mul,map_mul,he,eval_letter,hb,off_bracket]⟩

theorem lie_positive [Fintype A] {a b : A} (hab : a ≠ b) {n : ℕ} (hn : n ≠ 0) :
    0 < finrank K (lie K A n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨x,hx,he⟩ := witness K (fun i => if i = a then off K else diag K) a b
    (ite_eq_left rfl) (ite_eq_right (Ne.symm hab)) j
  have : Module.Finite K (lie K A (j+1)) := finite_space A (dyn K _)
  rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  intro h
  rw [h,Submodule.mem_bot] at hx
  rw [hx,map_zero] at he
  exact off_nonzero K he.symm

theorem lie_pos (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    0 < finrank K (lie K (Fin (m+2)) n) :=
  lie_positive K (a := ⟨0,by omega⟩) (b := ⟨1,by omega⟩)
    (fun he => Nat.zero_ne_one (congrArg Fin.val he)) hn

end Place

end LieProportions

end
end CommutingLifts
