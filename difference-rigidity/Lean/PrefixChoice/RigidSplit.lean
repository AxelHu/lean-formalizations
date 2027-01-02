module
public import PrefixChoice.RigidConnect

/-!
# From two polynomial factors to coordinate edges
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

variable {A B : Type} {T : Channel ι 𝕜}

/-- Two polynomial factors with their label classes. The two
diagonal normalizations need not separately be one. -/
structure Split (T : Channel ι 𝕜) (A B : Type) where
  l : ι → A
  r : ι → B
  f : A → A → 𝕜[X]
  g : B → B → 𝕜[X]
  product : ∀ x z, T.K x z = f (l x) (l z) * g (r x) (r z)
  vanish_l : ∀ a b, a ≠ b → eval 1 (f a b) = 0
  vanish_r : ∀ a b, a ≠ b → eval 1 (g a b) = 0

namespace Split

variable (P : Split T A B) {x y z : ι}

theorem normal (x : ι) :
    eval 1 (P.f (P.l x) (P.l x)) * eval 1 (P.g (P.r x) (P.r x)) = 1 := by
  rw [← eval_mul,← P.product,T.diag,ite_eq_left rfl]

theorem identify (hl : P.l x = P.l y) (hr : P.r x = P.r y) : x = y := by
  by_contra h
  have he := T.diag x y
  rw [P.product,hl,hr,eval_mul,P.normal,ite_eq_right h] at he
  exact one_ne_zero he

theorem first (x z : ι) : T.rate x z =
    eval 1 (derivative (P.f (P.l x) (P.l z))) * eval 1 (P.g (P.r x) (P.r z)) +
    eval 1 (P.f (P.l x) (P.l z)) * eval 1 (derivative (P.g (P.r x) (P.r z))) := by
  rw [Channel.rate,P.product,derivative_mul,eval_add,eval_mul,eval_mul]

theorem skew (hl : P.l x ≠ P.l z) (hr : P.r x ≠ P.r z) : T.rate x z = 0 := by
  rw [P.first,P.vanish_r _ _ hr,P.vanish_l _ _ hl,mul_zero,zero_mul,add_zero]

theorem one_axis (P : Split T A B) (h : T.Edge x y) :
    P.l x = P.l y ∨ P.r x = P.r y := by
  exact or_iff_not_imp_left.mpr fun hl => by_contra fun hr => h (P.skew hl hr)

theorem second (hl : P.l x ≠ P.l z) (hr : P.r x ≠ P.r z) :
    eval 1 (derivative (derivative (T.K x z))) =
      2 * (eval 1 (derivative (P.f (P.l x) (P.l z))) *
           eval 1 (derivative (P.g (P.r x) (P.r z)))) := by
  rw [P.product,derivative_mul,map_add,derivative_mul,derivative_mul,
    eval_add,eval_add,eval_add,eval_mul,eval_mul,eval_mul,
    P.vanish_l _ _ hl,P.vanish_r _ _ hr,zero_mul,mul_zero,add_zero,zero_add,two_mul]


end Split

end PrefixChoice.Rigid
