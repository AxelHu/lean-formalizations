import MahlerCurves.Minor
import MahlerCurves.Degree

/-! Simultaneous arithmetic rank rigidity. Compare all optimizers
at all strict subthresholds. A third, larger strict subthreshold
keeps every shift of any given pair inside its real span. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

theorem rank_impossible {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hcm : c < M) (l : ℕ)
    (h : ∀ j : ℕ, ∃ d r : ℕ, j ≤ d ∧ j ≤ r ∧ r ≤ 2*(j+l) ∧ (M^2)^d ≤ c^r) :
    False := by
  have hM' : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hc' : 1 ≤ c := by
    by_contra! hlt
    obtain ⟨d,r,_,hr,_,hd⟩ := h 1
    have hu := pow_lt_pow_left₀ hlt hc.le (by omega : r ≠ 0)
    rw [one_pow] at hu
    exact (hd.trans_lt hu).not_ge (one_le_pow₀ hM')
  have hh : 1 < M^2/c^2 := (one_lt_div (by positivity)).mpr
    (pow_lt_pow_left₀ hcm hc.le (by decide))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((c^2)^l) hh
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm,← pow_add,← pow_mul c] at hj
  obtain ⟨d,r,hd,_,hr,hu⟩ := h j
  exact hj.not_ge (((pow_le_pow_right₀ hM' hd).trans hu).trans (pow_le_pow_right₀ hc' hr))

/-- A row in an optimum at any positive price strictly below M.
The price is the squared metric scale. -/
def Retained (M a t : ℝ) (v : Plane n) :=
  ∃ b : ℝ, 0 < b ∧ b < M ∧ ∃ V, Optimal (kernel n a t) b V ∧ v ∈ V

variable {a t : ℝ} {p : ℤ[X]} {u : Plane n} {v : Plane m}

theorem Common.rigid (hp : Common a p) (hu : Retained (measure p) a t u)
    (hv : Retained (measure p) a t v) : minor u v = 0 := by
  by_contra hd
  obtain ⟨b,hb,hb',U,hU,hu'⟩ := hu
  obtain ⟨b',hb₁,hb₁',V,hV,hv'⟩ := hv
  obtain ⟨c,hh,hc⟩ := exists_between (max_lt hb' hb₁')
  obtain ⟨hbc,hb'c⟩ := max_lt_iff.mp hh
  have hc₀ := hb.trans hbc
  apply rank_impossible (measure_one hp.nonzero) hc₀ hc (2*(n+m))
  intro j
  let k := j+n+m
  let N := k+n+m
  have hn : n+k ≤ N := by unfold N; omega
  have hm : m+k ≤ N := by unfold N; omega
  have hi := kernel_integral N a t
  obtain ⟨L,hL⟩ := hi.optimum hc₀
  letI := (hi.down hL.sub).discrete
  have h₁ : ∀ i : Fin k, shift n N i u ∈ hull L := by
    intro i
    have he : n+i.val ≤ N := by omega
    exact hU.transport (kernel_integral _ _ _) hL hi hb hbc _ (shift_norm he)
      (fun _ hx => shift_mem (hU.sub hx) he) u hu'
  have h₂ : ∀ i : Fin k, shift m N i v ∈ hull L := by
    intro i
    have he : m+i.val ≤ N := by omega
    exact hV.transport (kernel_integral _ _ _) hL hi hb₁ hb'c _ (shift_norm he)
      (fun _ hx => shift_mem (hV.sub hx) he) v hv'
  have hl := translate_rank hd hn hm L h₁ h₂
  have hr := plane_rank L
  obtain ⟨d,e,he,h₃,h₄,_⟩ := hp.pair_split hL.sub
  refine ⟨d,rk L,?_,?_,?_,h₄.trans hL.upper⟩ <;> unfold N k at * <;> omega

theorem Common.regular_row (hp : Common a p) (hu : Retained (measure p) a t u)
    (hn : u ≠ 0) :
    ∃ w : Plane n, Retained (measure p) a t w ∧ (Bcol n w).eval a ≠ 0 := by
  obtain ⟨b,hb,hb',U,hU,hx⟩ := hu
  by_contra! hf
  have hh : ∀ w ∈ U, (Bcol n w).eval a = 0 :=
    fun w hw => hf w ⟨b,hb,hb',U,hU,hw⟩
  letI := ((kernel_integral _ _ _).down hU.sub).discrete
  obtain ⟨_,_,_,_,_,h₁⟩ := hp.pair_split hU.sub
  have he := (h₁ hh).trans hU.upper
  have h₂ := measure_one hp.nonzero
  have ht : b < measure p ^ 2 := hb'.trans_le (by nlinarith)
  have hne : rk U ≠ 0 := by
    intro h
    have hm : hull U = ⊥ := Submodule.finrank_eq_zero.mp ((hull_rank U).trans h)
    have hz : u ∈ hull U := subset_span hx
    rw [hm, Submodule.mem_bot] at hz
    exact hn hz
  exact he.not_gt (pow_lt_pow_left₀ ht hb.le hne)

end MahlerCurves
