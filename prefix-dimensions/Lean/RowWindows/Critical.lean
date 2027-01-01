module
public import RowWindows.Harmonic
public import RowWindows.Allocation
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The borderline logarithmic register

The at-most-linear comparison is on the ratio of total level sizes.
The proof uses the actual repeated integer parts, without an input on
how often they incur a loss.
-/

@[expose] public section
namespace RowWindows.Compare

/-- The source has arity a(i), the target has a fixed arity b.
The exact cumulative ratio starts at 1. -/
structure Critical (a : ℕ → ℕ) (b : ℕ) where
  q : ℕ
  qbig : 2 ≤ q
  bpos : 0 < b
  coprime : q.Coprime b
  factor : ∀ i, q ∣ a i
  ratio : ℕ → ℚ
  pos : ∀ i, 0 < ratio i
  initial : ratio 0 = 1
  next : ∀ i, ratio (i+1) * b = ratio i * a i
  C : ℕ
  bound : ∀ i, ratio i ≤ (C : ℚ) * (i+1 : ℕ)

namespace Critical
variable {a : ℕ → ℕ} {b : ℕ}

def count (a : ℕ → ℕ) (b i : ℕ) := width a (fun _ => b) 1 i

theorem recurrence (a : ℕ → ℕ) (b i : ℕ) :
    count a b (i+1) = count a b i * a i / b := rfl

variable (B : Critical a b)

def density (i : ℕ) : ℚ := count a b i / B.ratio i

theorem density_start : B.density 0 = 1 := by
  rw [density,B.initial,div_one]
  rfl

theorem density_nonneg (i : ℕ) : 0 ≤ B.density i :=
  div_nonneg (Nat.cast_nonneg _) (B.pos i).le

theorem difference (i : ℕ) :
    (B.density i - B.density (i+1)) * (B.ratio (i+1) * b) =
      ↑((count a b i * a i) % b) := by
  have h₁ := B.pos i
  have h₂ := B.pos (i+1)
  have eq : B.density i * (B.ratio (i+1) * b) = (count a b i : ℚ) * a i := by
    rw [B.next,density]
    field_simp
  rw [sub_mul,eq,density,← mul_assoc,div_mul_cancel₀ _ h₂.ne',recurrence]
  rw [← Nat.cast_mul,← Nat.cast_mul, mul_comm (count a b i * a i / b)]
  have he := Nat.div_add_mod (count a b i * a i) b
  exact sub_eq_iff_eq_add.mpr (by rw [← Nat.cast_add,add_comm,he])

theorem density_anti : Antitone B.density := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hg := mul_pos (B.pos (i+1)) (Nat.cast_pos (α := ℚ) |>.mpr B.bpos)
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (by rw [B.difference]; positivity) hg

theorem count_bound (i : ℕ) : count a b i ≤ B.C * (i+1) := by
  have hh := B.density_anti (Nat.zero_le i)
  rw [density_start,density,div_le_iff₀ (B.pos _),one_mul] at hh
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_mul]
  exact hh.trans (B.bound i)

theorem lossless (i L : ℕ) (he : B.density i = B.density (i+L)) :
    B.q^L ∣ count a b (i+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have le := B.density_anti (show i+L ≤ i+(L+1) by omega)
    have ge := B.density_anti (show i ≤ i+L by omega)
    have eq := le.antisymm (ge.trans_eq he)
    have h := B.difference (i+L)
    rw [← Nat.add_assoc] at eq ⊢
    rw [eq,sub_self,zero_mul] at h
    have hf : (count a b (i+L) * a (i+L)) % b = 0 := by exact_mod_cast h.symm
    have heq := Nat.div_add_mod (count a b (i+L) * a (i+L)) b
    rw [hf,add_zero,← recurrence] at heq
    apply (B.coprime.pow_left (L+1)).dvd_of_dvd_mul_left
    rw [heq,pow_succ]
    exact Nat.mul_dvd_mul (ih (he.trans eq)) (B.factor _)

theorem charge {i L N : ℕ} (hn : i+L+1 ≤ N)
    (hpos : 0 < count a b (i+L)) (hpow : B.C * N < 2^L) :
    1 ≤ (B.density i - B.density (i+L)) * ((B.C*b : ℕ) * (N:ℚ)) := by
  have hlt : B.density (i+L) < B.density i := by
    refine lt_of_le_of_ne (B.density_anti (by omega)) ?_
    intro he
    have hq := Nat.le_of_dvd hpos (B.lossless i L he.symm)
    have hle := Nat.pow_le_pow_left B.qbig L
    exact (hpow.trans_le (hle.trans (hq.trans (B.count_bound _)))).not_ge
      (Nat.mul_le_mul_left _ hn)
  have hx : ∃ j, i ≤ j ∧ j < i+L ∧ B.density (j+1) < B.density j := by
    by_contra! h
    have bad : ∀ k ≤ L, B.density i ≤ B.density (i+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (h (i+k) (by omega) (by omega))
    exact hlt.not_ge (bad L le_rfl)
  obtain ⟨j,hj,hk,hl⟩ := hx
  have hg := mul_pos (B.pos (j+1)) ((Nat.cast_pos (α := ℚ)).mpr B.bpos)
  have hpr := mul_pos (sub_pos.mpr hl) hg
  rw [B.difference] at hpr
  have hp := (Nat.cast_pos.mp hpr)
  have hc : (1:ℚ) ≤ (B.density j - B.density (j+1)) * (B.ratio (j+1) * b) := by
    rw [B.difference]
    exact_mod_cast hp
  have hd : B.density j - B.density (j+1) ≤ B.density i - B.density (i+L) :=
    sub_le_sub (B.density_anti hj) (B.density_anti hk)
  have hr : B.ratio (j+1)*b ≤ (↑(B.C*b):ℚ)*N := by
    rw [Nat.cast_mul,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (B.bound _).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
  exact hc.trans (mul_le_mul hd hr hg.le (by linarith))

end Critical
end RowWindows.Compare
