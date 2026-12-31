import PathRates
import FirstPassage

/-! The actual Lipschitz constant of an affine product in the sup norm
is the operator norm of its linear part. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Tree Filter MeasureTheory Topology

def bounds (w : Path) := {b : ℝ | ∀ x y, dist (word w x) (word w y) ≤ b*dist x y}

def op (w : Path) := sInf (bounds w)

theorem first_unit : dist first 0 = 1 := by
  apply le_antisymm
  · rw [dist_pi_le_iff']
    intro i
    fin_cases i <;> norm_num [first,Real.dist_eq]
  · have t := (coord first 0 0).2
    simpa [first] using t

theorem bound_lower (w : Path) (b : ℝ) (h : b ∈ bounds w) : size w ≤ b := by
  have e := ((coord (word w first) (word w 0) 0).2).trans (h first 0)
  rwa [first_unit,mul_one] at e

theorem available (w : Path) : 3*size w ∈ bounds w := diameter w

theorem op_comp (w : Path) : size w ≤ op w ∧ op w ≤ 3*size w :=
  ⟨le_csInf ⟨_,available w⟩ (bound_lower w),
    csInf_le ⟨_,fun _ h => bound_lower w _ h⟩ (available w)⟩

theorem actual (w : Path) : IsLeast (bounds w) (op w) := by
  refine ⟨?_,fun _ h => csInf_le ⟨_,fun _ b => bound_lower w _ b⟩ h⟩
  intro x y
  rcases eq_or_ne x y with e|ne
  · simp [e]
  have p := dist_pos.mpr ne
  apply (div_le_iff₀ p).mp
  exact le_csInf ⟨_,available w⟩ fun _ h => (div_le_iff₀ p).mpr (h x y)

theorem compare_logs (w : Path) :
    log (size w) ≤ log (op w) ∧ log (op w) ≤ log (size w) + log 3 := by
  have a := op_comp w
  have b := size_pos w
  refine ⟨log_le_log b a.1,?_⟩
  rw [← log_mul b.ne' (by norm_num)]
  exact log_le_log (b.trans_le a.1) (a.2.trans_eq (mul_comm _ _))

theorem op_limit {w : ℕ → Path} {a : ℝ}
    (l : tends (fun v => log (size v)) w a) : tends (fun v => log (op v)) w a := by
  have b : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold tends at *
  have u := l.add b
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · exact fun n => div_le_div_of_nonneg_right (compare_logs _).1 (Nat.cast_nonneg n)
  intro n
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (compare_logs _).2 (Nat.cast_nonneg n)

variable {K : Set Point} {p : ℝ}

def EqualRates (K : Set Point) (μ : Measure Point) (p : ℝ) :=
  ∀ᵐ x ∂μ, (∃ w, Reads K x w) ∧ ∀ w, Reads K x w →
    tends (fun v => log (μ.real (cyl K v))) w (-ent p) ∧
    tends (fun v => log (op v)) w (-ent p)

theorem almost_sure (k : Attractor K) (c : Centered p) :
    EqualRates K (source k c.1) p := by
  have incl : ∀ᵐ x ∂source k c.1, x ∈ K := by
    rw [ae_iff]
    exact measure_mono_null (Set.compl_subset_compl.mpr (carrier_sub k p)) (carrier_full k c)
  filter_upwards [incl,rates k c] with x hx b
  refine ⟨has_address k hx,?_⟩
  intro w r
  obtain ⟨l,d⟩ := b w r
  simp only [source_mass]
  exact ⟨l,op_limit d⟩

end Critical.Cantor.Walk
