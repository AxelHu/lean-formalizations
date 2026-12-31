import MahlerCurves.Shift

/-! A nonzero two-by-two polynomial minor gives independent sets of
degree shifts in every sufficiently long coefficient space. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

variable {k N : ℕ}

def minor (u : Plane n) (v : Plane m) :=
  Acol n u * Bcol m v - Bcol n u * Acol m v

def coeffRow (c : Fin k → ℝ) := col k (WithLp.toLp 2 c)

theorem coeffRow_zero {c : Fin k → ℝ} (h : coeffRow c = 0) (i : Fin k) : c i = 0 := by
  have he := col_coeff (WithLp.toLp 2 c : Column k) i
  change (coeffRow c).coeff _ = c i at he
  rw [h,coeff_zero] at he
  exact he.symm

def translateSum (N : ℕ) (v : Plane n) (c : Fin k → ℝ) :=
  ∑ i : Fin k, c i • shift n N i v

theorem col_times (c : Fin k → ℝ) (p : ℝ[X]) :
    (∑ i : Fin k, c i • (X ^ i.val * p)) = coeffRow c * p := by
  rw [coeffRow,col_formula,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.smul_eq_C_mul,← mul_assoc,C_mul_X_pow_eq_monomial]

theorem first_times (v : Plane n) (c : Fin k → ℝ) (h : n + k ≤ N) :
    Acol N (translateSum N v c) = coeffRow c * Acol n v := by
  rw [translateSum,map_sum,← col_times]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,shift_first _ (by omega)]

theorem second_times (v : Plane n) (c : Fin k → ℝ) (h : n + k ≤ N) :
    Bcol N (translateSum N v c) = coeffRow c * Bcol n v := by
  rw [translateSum,map_sum,← col_times]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,shift_second _ (by omega)]

theorem independent_translates {u : Plane n} {v : Plane m}
    (hd : minor u v ≠ 0) (hn : n+k ≤ N) (hm : m+k ≤ N) :
    LinearIndependent ℝ (Sum.elim
      (fun i : Fin k => shift n N i u)
      (fun i : Fin k => shift m N i v)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let x := c ∘ Sum.inl
  let y := c ∘ Sum.inr
  rw [Fintype.sum_sum_type] at hc
  change translateSum N u x + translateSum N v y = 0 at hc
  have ha := congrArg (Acol N) hc
  have hb := congrArg (Bcol N) hc
  rw [map_add,map_zero,first_times u x hn,first_times v y hm] at ha
  rw [map_add,map_zero,second_times u x hn,second_times v y hm] at hb
  cases i with
  | inl i =>
    have he : coeffRow x * minor u v = 0 := by
      calc
        _ = (coeffRow x * Acol n u + coeffRow y * Acol m v) * Bcol m v -
            (coeffRow x * Bcol n u + coeffRow y * Bcol m v) * Acol m v := by
              unfold minor
              ring
        _ = 0 := by rw [ha,hb]; ring
    exact coeffRow_zero ((mul_eq_zero.mp he).resolve_right hd) i
  | inr i =>
    have he : coeffRow y * minor u v = 0 := by
      calc
        _ = (coeffRow x * Bcol n u + coeffRow y * Bcol m v) * Acol n u -
            (coeffRow x * Acol n u + coeffRow y * Acol m v) * Bcol n u := by
              unfold minor
              ring
        _ = 0 := by rw [ha,hb]; ring
    exact coeffRow_zero ((mul_eq_zero.mp he).resolve_right hd) i

theorem translate_rank {u : Plane n} {v : Plane m}
    (hd : minor u v ≠ 0) (hn : n+k ≤ N) (hm : m+k ≤ N)
    (L : Submodule ℤ (Plane N)) [DiscreteTopology L]
    (hu : ∀ j : Fin k, shift n N j u ∈ hull L)
    (hv : ∀ j : Fin k, shift m N j v ∈ hull L) : k+k ≤ rk L := by
  let w := Sum.elim (fun i : Fin k => shift n N i u) (fun i : Fin k => shift m N i v)
  have hs : span ℝ (Set.range w) ≤ hull L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact hu i
    | inr i => exact hv i
  have hi : LinearIndependent ℝ w := independent_translates hd hn hm
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_sum,
    Fintype.card_fin] at hi
  rw [← hull_rank,hi]
  exact Submodule.finrank_mono hs

end MahlerCurves
