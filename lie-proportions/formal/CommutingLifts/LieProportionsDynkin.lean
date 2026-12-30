module
public import CommutingLifts.LieProportionsCoefficientsProjection
public import Mathlib.Tactic.Abel

/-!
# Ordinary Lie powers as left-normed brackets and their actual labelled ideals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open MonoidAlgebra Split

variable {K L A : Type} [Field K] [Field L] {m n : ℕ}

def dyn (K : Type) [Field K] : (n : ℕ) → Regular K n
  | 0 => 0
  | 1 => 1
  | n+2 => alt (m := n+1) (n := 1) (dyn K (n+1)) (1 : Regular K 1)

theorem dyn_change (φ : K →+* L) (n : ℕ) : mapRingHom _ φ (dyn K n) = dyn L n := by
  induction n with
  | zero => rw [dyn,dyn,map_zero]
  | succ n ih =>
    cases n with
    | zero => rw [dyn,dyn,map_one]
    | succ j => rw [dyn.eq_3,dyn.eq_3,map_alt,map_one,ih]

/-- Ordinary left-normed Lie powers in word coordinates. -/
def lie (K A : Type) [Field K] (n : ℕ) := space A (dyn K n)

theorem lie_zero (K A : Type) [Field K] : lie K A 0 = ⊥ := by
  rw [lie,space,dyn,place_zero,LinearMap.comp_zero,LinearMap.range_zero]

theorem lie_one (K : Type) [Field K] (u : Fin 1 → A) :
    put u (1 : Regular K 1) ∈ lie K A 1 := word_in_space _ _

theorem lie_succ (w : Fin (n+2) → A) :
    ∃ u : Fin (n+1) → A, ∃ v : Fin 1 → A,
      put w (dyn K (n+2)) = put u (dyn K (n+1)) * put v (1 : Regular K 1) -
        put v (1 : Regular K 1) * put u (dyn K (n+1)) := by
  refine ⟨fun i => w (Fin.castAdd 1 i),fun i => w (Fin.natAdd (n+1) i), ?_⟩
  rw [dyn, ← put_alt, Fin.append_castAdd_natAdd]

theorem append_letter (v : Fin 1 → A) {x : Words K A} (hx : x ∈ lie K A m) :
    x * put v (1 : Regular K 1) - put v (1 : Regular K 1) * x ∈ lie K A (m+1) := by
  cases m with
  | zero =>
    rw [lie_zero,Submodule.mem_bot] at hx
    rw [hx,zero_mul,mul_zero,sub_zero]
    exact Submodule.zero_mem _
  | succ m =>
    let y := put v (1 : Regular K 1)
    let T := (lie K A (m+2)).comap (LinearMap.mulRight K y - LinearMap.mulLeft K y)
    suffices h : space A (dyn K (m+1)) ≤ T from h hx
    apply space_induction
    intro u
    change put u (dyn K (m+1)) * put v (1 : Regular K 1) - put v (1 : Regular K 1) * put u (dyn K (m+1)) ∈ lie K A (m+2)
    rw [← put_alt,lie,dyn]
    exact word_in_space _ _

theorem lie_bracket {x y : Words K A} (hx : x ∈ lie K A m) (hy : y ∈ lie K A n) :
    x*y - y*x ∈ lie K A (m+n) := by
  induction n generalizing x y m with
  | zero =>
    rw [lie_zero, Submodule.mem_bot] at hy
    rw [hy,mul_zero,zero_mul,sub_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    let T := (lie K A (m+(n+1))).comap (LinearMap.mulLeft K x - LinearMap.mulRight K x)
    suffices h : space A (dyn K (n+1)) ≤ T from h hy
    apply space_induction
    intro w
    change x * put w (dyn K (n+1)) - put w (dyn K (n+1)) * x ∈ lie K A (m+(n+1))
    cases n with
    | zero => exact append_letter w hx
    | succ n =>
      obtain ⟨u,v,hw⟩ := lie_succ (K := K) w
      let t := put u (dyn K (n+1))
      let z := put v (1 : Regular K 1)
      have ht : t ∈ lie K A (n+1) := word_in_space _ _
      have ha := append_letter v (ih hx ht)
      have hb := ih (append_letter v hx) ht
      rw [Nat.succ_add] at hb
      rw [hw]
      have hj : x * (t*z-z*t) - (t*z-z*t)*x =
          (x*t-t*x)*z-z*(x*t-t*x) - ((x*z-z*x)*t-t*(x*z-z*x)) := by
        simp only [sub_mul,mul_sub,mul_assoc]
        abel
      rw [hj]
      exact Submodule.sub_mem _ ha hb

theorem alt_lie {a : Regular K m} {b : Regular K n}
    (ha : a ∈ principal (dyn K m)) (hb : b ∈ principal (dyn K n)) :
    alt a b ∈ principal (dyn K (m+n)) := by
  rw [membership]
  let u : Fin m → Fin (m+n) := Fin.castAdd n
  let v : Fin n → Fin (m+n) := Fin.natAdd m
  have he : (id : Fin (m+n) → Fin (m+n)) = Fin.append u v :=
    (Fin.append_castAdd_natAdd (f := id)).symm
  rw [he,put_alt]
  exact lie_bracket (space_le ha (word_in_space a u)) (space_le hb (word_in_space b v))

end Place

end LieProportions

end
end CommutingLifts
