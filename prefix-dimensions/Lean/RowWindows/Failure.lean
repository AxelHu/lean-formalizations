module
public import RowWindows.Critical

/-!
# Failure at some finite observation depth

Any field, arbitrary observation columns and leaf decoder. A common
coprime factor in the source arities and an at-most-linear cumulative
ratio suffice. The time of failure does not depend on the matrices.
-/

@[expose] public section
namespace RowWindows.Compare.Critical

variable {a : ℕ → ℕ} {b : ℕ}

theorem exponent_room (C k : ℕ) :
    C * (3 * 2^k) < 2^(k+(C+2)) := by
  rw [pow_add 2 k, pow_add 2 C]
  have hl : C < 2^C := Nat.lt_two_pow_self
  have ht : C * 3 < 2^C * 2^2 := by omega
  rw [← Nat.mul_assoc, Nat.mul_comm _ (2^k)]
  exact Nat.mul_lt_mul_of_pos_left ht (by positivity)

theorem exponent_fits (C k : ℕ) (h : C+4 ≤ k) : k+(C+2) ≤ 2^k := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  rw [hj]
  clear hj
  induction j with
  | zero =>
    have hh : C+2 < 2^(C+2) := Nat.lt_two_pow_self
    rw [Nat.add_zero,show C+4 = C+2+2 by omega,pow_add 2 (C+2) 2]
    omega
  | succ j ih =>
    rw [← Nat.add_assoc (C+4) j,pow_succ 2]
    omega

variable (B : Critical a b)

theorem dyadic_loss (hp : ∀ n, 0 < count a b n) (k : ℕ) (hk : B.C + 4 ≤ k) :
    1 ≤ (B.density (2^k) - B.density (2^(k+1))) *
      (↑(2 * (B.C*b*3)) * (↑(k+(B.C+2)):ℚ)) := by
  rw [pow_succ',Nat.cast_add]
  have hl := exponent_fits B.C k hk
  have hh := double_charge (B.C*b*3) (by omega : 0 < k+(B.C+2)) hl B.density_anti
    (by
      intro i hi he
      have ht : i + (k+(B.C+2)) + 1 ≤ 3 * 2^k := by
        have h : 0 < 2^k := by positivity
        omega
      have tt := B.charge ht (hp _) (exponent_room B.C k)
      rw [Nat.cast_mul 3,← mul_assoc (↑(B.C*b):ℚ), ← Nat.cast_mul] at tt
      exact tt)
  rw [Nat.cast_add k] at hh
  exact hh

include B in
theorem failure : ∃ n, count a b n = 0 := by
  by_contra! h
  let start := B.C + 4
  let E := fun j => B.density (2^(start+j))
  have hp : ∀ n, 0 < count a b n := fun n => Nat.pos_of_ne_zero (h n)
  refine harmonic_impossible (E := E) (start+(B.C+2)) (2 * (B.C*b*3))
    (by omega) (fun n => B.density_nonneg _) ?_ ?_
  · exact (B.density_anti (Nat.zero_le _)).trans_eq B.density_start
  · intro n
    have hd := B.dyadic_loss hp (start+n) (by unfold start; omega)
    rw [show start+n+(B.C+2) = n+(start+(B.C+2)) by omega,Nat.cast_add n] at hd
    exact hd

theorem count_stays_zero {n : ℕ} (hw : count a b n = 0) {m : ℕ} (hn : n ≤ m) :
    count a b m = 0 := by
  induction m, hn using Nat.le_induction with
  | base => exact hw
  | succ j _ ih => rw [recurrence,ih,zero_mul,Nat.zero_div]

/-- One finite cutoff works simultaneously for all fields. -/
theorem no_full_prefix {S T : Levels} (hb : T.arity = fun _ => b)
    (hc : 0 < Fintype.card (T.vertex 0))
    (he : Fintype.card (S.vertex 0) = Fintype.card (T.vertex 0))
    (h : Critical S.arity b) :
    ∃ n, ∀ m ≥ n, ∀ (K : Type) [Field K] (F : Observations S T K)
        (D : T.vertex m → S.vertex m → K), ¬ Converts m F D := by
  obtain ⟨n,hn⟩ := h.failure
  refine ⟨n,?_⟩
  intro m hm K inst F D hr
  have ht := hr.necessary (C := 1) hc (by rw [one_mul,he])
  rw [hb] at ht
  exact (Nat.ne_of_gt ht) (count_stays_zero hn hm)

end RowWindows.Compare.Critical
