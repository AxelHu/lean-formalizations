module
public import TriplePrice.GridTerms

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}


namespace Expansion
variable {v : Level K} {X Y : I → Fin p} {r s h t : ℝ} {f g : I → K}


theorem swap (hf : Expansion v X Y r s h f) : Expansion v Y X s r h f := by
  induction hf with
  | zero => exact zero
  | atom i j _ _ a ha =>
    rw [mul_right_comm]
    exact term j i a (v.mono ha (by linarith))
  | sub _ _ ih ih' => exact ih.sub ih'

theorem times_digit (hf : Expansion v X Y r s h f) (hr : 0 ≤ r) :
    Expansion v X Y r s (h-r) (digit X * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | atom i j hi hj a ha =>
    have h₁ := term (X := X) (Y := Y) (i+1) j a
      (v.mono ha (show h-r + (↑(i+1) : ℝ)*r + j*s ≤ h+i*r+j*s by
        rw [Nat.cast_succ];linarith))
    have h₂ := ((atom (X := X) (Y := Y) i j hi hj a ha).scale (v.natural i)).lower
      (show h-r ≤ 0+h by linarith)
    convert h₁.add h₂ using 1
    rw [fall_step]
    change _ = _ + (i : I → K) * _
    ring
  | sub _ _ ih ih' =>
    rw [mul_sub]
    exact ih.sub ih'

theorem translate (hf : Expansion v X Y r s h f) (hr : 0 ≤ r) (n : ℕ) :
    Expansion v X Y r s (h-r) (f*(digit X-(n : I → K))) := by
  rw [mul_sub,mul_comm f (digit X),mul_comm f]
  exact (hf.times_digit hr).sub ((hf.scale (v.natural n)).lower (by linarith))

theorem times_fall (hf : Expansion v X Y r s h f) (hr : 0 ≤ r) (n : ℕ) :
    Expansion v X Y r s (h-n*r) (f * fall X n) := by
  induction n with
  | zero => simpa [fall_zero] using hf
  | succ n ih =>
    rw [fall_step,← mul_assoc]
    exact (ih.translate hr n).lower (by rw [Nat.cast_succ];linarith)

theorem mul (hf : Expansion v X Y r s h f) (hg : Expansion v X Y r s t g)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Expansion v X Y r s (h+t) (f*g) := by
  induction hf with
  | zero => rw [zero_mul];exact zero
  | atom i j _ _ a ha =>
    have hh := ((((hg.scale ha).times_fall hr i).swap).times_fall hs j).swap
    rw [mul_right_comm _ _ g, mul_right_comm (fun _ => a)]
    exact hh.lower (by linarith)
  | sub _ _ ih ih' =>
    rw [sub_mul]
    exact ih.sub ih'

theorem constant {a : K} (ha : v.ok a h) : Expansion v X Y r s h (fun _ => a) := by
  have ht := term (X := X) (Y := Y) 0 0 a
    (v.mono ha (show h+(0:ℕ)*r+(0:ℕ)*s ≤ h by simp))
  rw [fall_zero,fall_zero,mul_one,mul_one] at ht
  exact ht

end Expansion

def grid (v : Level K) (X Y : I → Fin p) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Level (I → K) where
  ok f h := Expansion v X Y r s h f
  zero _ := .zero
  one := Expansion.constant v.one
  mono hf ht := hf.lower ht
  sub hf hg := hf.sub hg
  mul hf hg := hf.mul hg hr hs

end TriplePrice.Charged
