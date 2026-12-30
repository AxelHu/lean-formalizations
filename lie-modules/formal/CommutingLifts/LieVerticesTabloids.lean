module
public import CommutingLifts.LieVerticesPairedWords
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A Dynkin product on actual unordered pairs over an arbitrary ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Dynkin

variable {R : Type*} [Ring R] {X : Type*}

/-- The product (1 - turn 2) ... (1 - turn (m+1)), acting on the left. -/
def word (c : ℕ → X → X) : ℕ → ((X →₀ R) →+ (X →₀ R))
  | 0 => AddMonoidHom.id _
  | m+1 => word c m - (word c m).comp (Finsupp.mapDomain.addMonoidHom (c (m+2)))

theorem word_succ (c : ℕ → X → X) (m : ℕ) (x : X) (a : R) :
    word c (m+1) (Finsupp.single x a) =
    word c m (Finsupp.single x a) - word c m (Finsupp.single (c (m+2) x) a) := by
  rw [word, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

abbrev rowTurn (j : ℕ) : Sym2 ℕ → Sym2 ℕ := Sym2.map (turn j)
abbrev Pairs (R : Type*) [Ring R] := Sym2 ℕ →₀ R

def edge (R : Type*) [Ring R] (i j : ℕ) : Pairs R := Finsupp.single s(i,j) 1

def columnPairs (R : Type*) [Ring R] (a b c d : ℕ) : Pairs R :=
  edge R a b - edge R a d - edge R c b + edge R c d

def readPairs (R : Type*) [Ring R] (a b c d : ℕ) : Pairs R →+ R :=
  FunLike.evalAddMonoidHom (Pairs R) s(a,b) - FunLike.evalAddMonoidHom (Pairs R) s(a,d) -
    FunLike.evalAddMonoidHom (Pairs R) s(c,b) + FunLike.evalAddMonoidHom (Pairs R) s(c,d)

theorem basis_value (R : Type*) [Ring R] (a b i j : ℕ) :
    FunLike.evalAddMonoidHom (Pairs R) s(a,b) (edge R i j) = (hit a b i j : R) := by
  change Finsupp.single s(i,j) (1 : R) s(a,b) = _
  by_cases h : s(i,j) = s(a,b)
  · simp only [Finsupp.single_apply, hit, ite_eq_left h.symm, ite_eq_left (Sym2.eq_iff.mp h),
      Int.cast_one]
  · simp only [Finsupp.single_apply, hit, ite_eq_right (Ne.symm h),
      ite_eq_right (mt Sym2.eq_iff.mpr h), Int.cast_zero]

theorem test_value (R : Type*) [Ring R] (i j : ℕ) :
    readPairs R 1 5 4 3 (edge R i j) = (test i j : R) := by
  simp only [readPairs, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, basis_value, test,
    Int.cast_sub, Int.cast_add]

theorem pair_value (R : Type*) [Ring R] (m i j : ℕ) :
    readPairs R 1 5 4 3 (word rowTurn m (edge R i j)) = (pair m i j : R) := by
  induction m generalizing i j with
  | zero => exact test_value R i j
  | succ m ih =>
    have hword : word rowTurn (m+1) (edge R i j) =
        word rowTurn m (edge R i j) -
        word rowTurn m (edge R (turn (m+2) i) (turn (m+2) j)) :=
      word_succ rowTurn m s(i,j) 1
    rw [hword, map_sub, ih, ih, pair, Int.cast_sub]

def entry (R : Type*) [Ring R] (n b : ℕ) : R :=
  readPairs R 1 5 4 3 (word rowTurn (n-1) (columnPairs R 1 2 3 b))

theorem entry_eq (R : Type*) [Ring R] (n b : ℕ) :
    entry R n b = (rectangle (n-1) b : R) := by
  simp only [entry, columnPairs, map_add, map_sub, pair_value, rectangle, Int.cast_add, Int.cast_sub]

theorem tabloid_linear (R : Type*) [Ring R] (n : ℕ) (hn : 5 ≤ n) :
    entry R n 4 = (n : R) - 2 := by
  rw [entry_eq, linear_pair n hn]
  simp

theorem tabloid_unit (R : Type*) [Ring R] (n : ℕ) (hn : 8 ≤ n) :
    entry R n 8 = 1 := by
  rw [entry_eq, unit_pair n hn]
  simp

def hookTest (R : Type*) [Ring R] : (ℕ →₀ R) →+ R :=
  FunLike.evalAddMonoidHom (ℕ →₀ R) 1 - FunLike.evalAddMonoidHom (ℕ →₀ R) 4

def hookEntry (R : Type*) [Ring R] (n : ℕ) : R :=
  hookTest R (word turn (n-1) (Finsupp.single 1 1 - Finsupp.single 3 1))

def hookCoefficient : ℕ → ℕ → ℤ
  | 0, i => (if i = 1 then 1 else 0) - (if i = 4 then 1 else 0)
  | m+1, i => hookCoefficient m i - hookCoefficient m (turn (m+2) i)

theorem hook_value (R : Type*) [Ring R] (m i : ℕ) :
    hookTest R (word turn m (Finsupp.single i 1)) = (hookCoefficient m i : R) := by
  induction m generalizing i with
  | zero =>
    change Finsupp.single i (1 : R) 1 - Finsupp.single i (1 : R) 4 = _
    simp [Finsupp.single_apply, hookCoefficient, eq_comm]
  | succ m ih =>
    rw [word_succ, map_sub, ih, ih, hookCoefficient, Int.cast_sub]

theorem hook_six (R : Type*) [Ring R] : hookEntry R 6 = -9 := by
  rw [hookEntry, map_sub, map_sub, hook_value, hook_value, ← Int.cast_sub,
    show hookCoefficient (6-1) 1 - hookCoefficient (6-1) 3 = -9 by decide]
  simp

theorem prime_multiple (n p : ℕ) (hn : 5 ≤ n) (hp : p.Prime) (hd : p ∣ n) :
    (∃ b, 4 ≤ b ∧ b ≤ n ∧ entry (ZMod p) n b ≠ 0) ∨
    (n = 6 ∧ p = 2 ∧ hookEntry (ZMod p) n ≠ 0) := by
  by_cases h2 : p = 2
  · subst p
    by_cases h8 : 8 ≤ n
    · left
      exact ⟨8, by decide, h8, by rw [tabloid_unit _ n h8]; decide⟩
    · have h6 : n = 6 := by omega
      subst n
      exact Or.inr ⟨rfl, rfl, by rw [hook_six]; decide⟩
  · left
    refine ⟨4, le_rfl, by omega, ?_⟩
    rw [tabloid_linear _ n hn, (ZMod.natCast_eq_zero_iff n p).mpr hd]
    have hne : ¬p ∣ 2 := fun h => h2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp h)
    have hne' := mt (ZMod.natCast_eq_zero_iff 2 p).mp hne
    simpa using hne'

end Dynkin

end LieVertices

end
end CommutingLifts
