module
public import CommutingLifts.LieVerticesAdjacentLift
public import CommutingLifts.LieVerticesSmallPrimes

/-!
# Checked adjacent generators and their group algebra action
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

open Dynkin Equiv

theorem ext {M : Type} [Monoid M] {n : ℕ} (f g : Sn n →* M)
    (h : ∀ i, 1 ≤ i → i < n → f (simple n i) = g (simple n i)) : f = g := by
  suffices hw : ∀ z, Word (pair n (fun _ => (1 : M))) n z → f z.1 = g z.1 by
    ext x
    obtain ⟨a,hx⟩ := exists_word (fun _ => (1 : M)) x
    exact hw _ hx
  intro z hz
  induction hz with
  | nil => simp
  | @cons i x hi hin _ ih =>
    change f (simple n i * x.1) = g (simple n i * x.1)
    rw [map_mul, map_mul, h i hi hin, ih]

theorem initial {n : ℕ} (hn : 1 ≤ n) : cycle n 1 = 1 := by
  apply Perm.ofSubtype_injective
  ext x
  rw [cycle_apply ⟨le_rfl, hn⟩, map_one, Perm.one_apply]
  unfold turn
  split_ifs <;> omega

theorem step {j n : ℕ} (hj : 1 ≤ j) (hn : j < n) :
    cycle n (j+1) = simple n j * cycle n j := by
  apply Perm.ofSubtype_injective
  ext x
  rw [cycle_apply ⟨by omega, hn⟩, map_mul, Perm.mul_apply,
    cycle_apply ⟨hj, by omega⟩, simple_val hj hn, swap_apply_def]
  unfold turn
  split_ifs <;> omega

end Adjacent

namespace Packed

open Dynkin Adjacent

variable {α K : Type} [Field K] {d n : ℕ} {o : Ops α} {g : ℕ → α}

def each (n : ℕ) (f : ℕ → Bool) := (List.range (n-1)).all (fun i => f (i+1))

theorem each_at {f : ℕ → Bool} (h : each n f = true) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    f i = true := by
  cases i with
  | zero => omega
  | succ i => exact List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def coxeter [DecidableEq α] (o : Ops α) (d n : ℕ) (g : ℕ → α) : Bool :=
  let mul := o.mul d
  each n (fun i => decide (mul (g i) (g i) = o.one d)) &&
  each n (fun i => each n (fun j => if i+1 < j then
    decide (mul (g i) (g j) = mul (g j) (g i)) else true)) &&
  each (n-1) (fun i => decide (mul (mul (g (i+1)) (g i)) (g (i+1)) =
    mul (mul (g i) (g (i+1))) (g i)))

variable [DecidableEq α] (r : Realizes K o d) (h : coxeter o d n g = true)

include h in
theorem realizes_relations : Relations (fun i => r.read (g i)) n := by
  simp only [coxeter, Bool.and_eq_true] at h
  obtain ⟨⟨hi,ha⟩,hb⟩ := h
  constructor
  · intro i h1 hn
    have e := congrArg r.read (of_decide_eq_true (each_at hi h1 hn))
    rwa [r.mul, r.one] at e
  · intro i j h1 hij hjn
    have v := each_at (each_at ha h1 (show i < n by omega)) (show 1 ≤ j by omega) hjn
    rw [ite_eq_left hij] at v
    have e := congrArg r.read (of_decide_eq_true v)
    rwa [r.mul, r.mul] at e
  · intro i h1 hn
    have e := congrArg r.read (of_decide_eq_true (each_at hb h1 (show i < n-1 by omega)))
    rwa [r.mul, r.mul, r.mul, r.mul] at e

def algebra : GroupRing K n →ₐ[K] Mat K d :=
  MonoidAlgebra.lift K _ _ (realizes_relations r h).lift

theorem generator {i : ℕ} (h1 : 1 ≤ i) (hn : i < n) :
    algebra r h (monomial K (simple n i)) = r.read (g i) := by
  rw [algebra, monomial, MonoidAlgebra.lift_of]
  exact (realizes_relations r h).lift_simple h1 hn

end Packed

end LieVertices

end
end CommutingLifts
