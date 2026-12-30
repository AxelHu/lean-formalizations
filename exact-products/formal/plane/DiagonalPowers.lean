import PolynomialClosure
import Mathlib.Data.Nat.Factorization.Basic

/-! ### PhasePrimes -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Multiplicative independence of the two *ratios* of diagonal entries.
We use only primes two and 101. -/

theorem factors {m n r s : ℕ} (h : (5:ℕ)^m * 75^n * (6^r * 101^s) =
      5^r * 75^s * (6^m * 101^n)) : m = r ∧ n = s := by
  have e := congrArg Nat.factorization h
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at e
  simp only [Nat.factorization_pow] at e
  have two := DFunLike.congr_fun e 2
  have more := DFunLike.congr_fun e 101
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at two more
  have h6 : (6:ℕ).factorization 2 = 1 := by
    rw [show 6 = (2:ℕ)*3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 3), add_zero]
  simp only [h6, Nat.factorization_eq_zero_of_not_dvd (show ¬ (2:ℕ) ∣ 5 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2:ℕ) ∣ 75 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2:ℕ) ∣ 101 by decide)] at two
  simp only [Nat.Prime.factorization_self (by decide : Nat.Prime 101),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (101:ℕ) ∣ 5 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (101:ℕ) ∣ 75 by decide),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (101:ℕ) ∣ 6 by decide)] at more
  constructor <;> omega

theorem ratios {m n r s : ℕ} (h : (5/6:ℝ)^m * (75/101:ℝ)^n =
     (5/6:ℝ)^r * (75/101:ℝ)^s) : m = r ∧ n = s := by
  rw [div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity)] at h
  apply factors
  exact_mod_cast h

end PlaneWord
end

/-! ### PhaseChar -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Monomial separation on the determinant-one diagonal torus. -/

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ

def eval (w : Triple) (u : Fin 3 → ℝ) := u 0 ^ w.a * u 1 ^ w.b * u 2 ^ w.c

def diag (s : ℝ) : Fin 3 → ℝ := ![s, s * (5/6), s * (75/101)]

theorem coords (s : ℝ) : diag s 0 = s ∧ diag s 1 = s*(5/6) ∧
    diag s 2 = s*(75/101) := ⟨rfl, rfl, rfl⟩

theorem cube_clear (s : ℝ) (hs : s^3 * ((5/6:ℝ) * (75/101)) = 1)
    (w : Triple) (r : ℕ) :
    eval w (diag s) ^ 3 * ((5/6:ℝ)*(75/101)) ^ (w.a+w.b+w.c+r) =
    (5/6:ℝ) ^ (3*w.b+r) * (75/101:ℝ) ^ (3*w.c+r) := by
  let u : ℝ := 5 / 6
  let v : ℝ := 75 / 101
  let m := w.a + w.b + w.c
  have h : eval w (diag s) = s^m * u^w.b * v^w.c := by
    rw [eval, (coords s).1, (coords s).2.1, (coords s).2.2]
    dsimp only [u, v, m]
    rw [pow_add, pow_add, mul_pow, mul_pow]
    ring
  change eval w (diag s)^3 * (u*v)^(m+r) = u^(3*w.b+r) * v^(3*w.c+r)
  have e : (s^m)^3 * (u*v)^m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, show s^3 * (u*v) = 1 from hs, one_pow]
  rw [h, pow_add (u*v), mul_pow _ _ 3, mul_pow _ _ 3, pow_add u, pow_add v, Nat.mul_comm 3 w.b,
    Nat.mul_comm 3 w.c, pow_mul u, pow_mul v, mul_pow u v r]
  calc
    _ = ((s^m)^3*(u*v)^m) * ((u^w.b)^3 * u^r * ((v^w.c)^3 * v^r)) := by ring
    _ = _ := by rw [e, one_mul]

theorem equal_shift (u : Fin 3 → ℝ) (hu : (Matrix.diagonal u).det = 1)
    {x y : Triple} (h : x.a + y.b = y.a + x.b)
    (k : x.a + y.c = y.a + x.c) (l : y.a ≤ x.a) : eval x u = eval y u := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three] at hu
  let n := x.a - y.a
  have a : x.a = y.a + n := by dsimp [n]; omega
  have b : x.b = y.b + n := by dsimp [n]; omega
  have c : x.c = y.c + n := by dsimp [n]; omega
  have ht : u 0^n * u 1^n * u 2^n = 1 := by
    rw [← mul_pow, ← mul_pow, hu, one_pow]
  rw [eval, eval, a, b, c, pow_add, pow_add, pow_add,
    ← mul_one (u 0 ^ y.a * u 1 ^ y.b * u 2 ^ y.c), ← ht]
  ring

theorem distinguish {s : ℝ} (hs : (Matrix.diagonal (diag s)).det = 1)
    (u : Fin 3 → ℝ) (hu : (Matrix.diagonal u).det = 1) (x y : Triple)
    (h : eval x (diag s) = eval y (diag s)) : eval x u = eval y u := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three,
    (coords s).1, (coords s).2.1, (coords s).2.2] at hs
  have hs' : s^3 * ((5/6:ℝ) * (75/101)) = 1 := by linarith
  have b := cube_clear s hs' y (x.a+x.b+x.c)
  have hl : x.a+x.b+x.c+(y.a+y.b+y.c) = y.a+y.b+y.c+(x.a+x.b+x.c) := by omega
  have ht := cube_clear s hs' x (y.a+y.b+y.c)
  rw [h, hl] at ht
  obtain ⟨h₁,h₂⟩ := ratios (ht.symm.trans b)
  rcases le_total y.a x.a with hl' | hl'
  · exact equal_shift u hu (by omega) (by omega) hl'
  exact (equal_shift u hu (x := y) (y := x) (by omega) (by omega) hl').symm

end PlaneWord
end

/-! ### PhaseTorus -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Restrict a polynomial to the diagonal, then test it on the
normalized powers of the first concrete letter. -/

theorem expansion {f : M → ℝ} (hf : EntryPoly f) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (w : ι → Triple),
      ∀ u : Fin 3 → ℝ, f (Matrix.diagonal u) = ∑ i, a i * eval (w i) u := by
  induction hf with
  | const c =>
    refine ⟨Unit, inferInstance, fun _ => c, fun _ => ⟨0,0,0⟩, ?_⟩
    simp [eval]
  | proj i j =>
    by_cases he : i = j
    · subst j
      refine ⟨Unit, inferInstance, fun _ => 1,
        fun _ => ⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0,
          if i = 2 then 1 else 0⟩, ?_⟩
      fin_cases i <;> simp [eval, Fin.ext_iff]
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ => ⟨0,0,0⟩,
      by simp [he]⟩
  | add _ _ h k =>
    obtain ⟨ι, ti, a, v, h⟩ := h
    obtain ⟨κ, tk, b, w, k⟩ := k
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim v w, ?_⟩
    intro u
    dsimp only
    rw [h, k, Fintype.sum_sum_type]
    rfl
  | mul _ _ h k =>
    obtain ⟨ι, ti, a, v, h⟩ := h
    obtain ⟨κ, tk, b, w, k⟩ := k
    refine ⟨ι × κ, inferInstance, fun z => a z.1 * b z.2, fun z =>
      ⟨(v z.1).a + (w z.2).a, (v z.1).b + (w z.2).b, (v z.1).c + (w z.2).c⟩, ?_⟩
    intro u
    dsimp only
    rw [h, k, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [eval, pow_add]
    ring

theorem eval_pow (u : Fin 3 → ℝ) (w : Triple) (n : ℕ) :
    eval w (u^n) = (eval w u)^n := by
  simp only [eval, Pi.pow_apply, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n w.a, Nat.mul_comm n w.b, Nat.mul_comm n w.c]

theorem torus {S : Set M} {s : ℝ} (hs : (Matrix.diagonal (diag s)).det = 1)
    (hp : ∀ n : ℕ, Hull S (Matrix.diagonal (diag s) ^ n))
    (u : Fin 3 → ℝ) (hu : (Matrix.diagonal u).det = 1) :
    Hull S (Matrix.diagonal u) := by
  intro f hf hz
  obtain ⟨ι, t, a, w, h⟩ := expansion hf
  rw [h]
  apply transfer (r := fun i => eval (w i) (diag s))
    (fun i j => distinguish hs u hu (w i) (w j))
  intro n
  have e := hp n _ hf hz
  rw [Matrix.diagonal_pow, h] at e
  simpa only [eval_pow] using e

end PlaneWord
end
