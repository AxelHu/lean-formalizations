import JetGap

/-! In a basis with simple positive diagonal rates, a linear subspace
meeting a forward orbit infinitely often contains each coordinate
component of the starting vector. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Quad Fibre Jets

abbrev Plane := Submodule ℝ Point

variable {a b c : ℝ} {U : Plane}

theorem dominant (u v w : Point) (pa : 0 < a) (hb : |b| < a) (hc : |c| < a) :
    Tendsto (fun n : ℕ => (a^n)⁻¹ • (a^n • u + b^n • v + c^n • w)) atTop (𝓝 u) := by
  have small {x : ℝ} (h : |x| < a) : Tendsto (fun n : ℕ => (x/a)^n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div,abs_of_pos pa,div_lt_iff₀ pa,one_mul]
    exact h
  have q := ((tendsto_const_nhds (x := u)).add
    ((small hb).smul (tendsto_const_nhds (x := v)))).add
    ((small hc).smul (tendsto_const_nhds (x := w)))
  have e (n : ℕ) : (a^n)⁻¹ • (a^n • u + b^n • v + c^n • w) =
      u + (b/a)^n • v + (c/a)^n • w := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ (pow_pos pa n).ne',
      one_smul,div_pow,div_pow,div_eq_inv_mul,div_eq_inv_mul]
  simp_rw [e]
  simpa using q

theorem head_mem (u v w : Point) (pa : 0 < a) (hb : |b| < a) (hc : |c| < a)
    (h : ∃ᶠ n : ℕ in atTop, a^n • u + b^n • v + c^n • w ∈ U) : u ∈ U := by
  refine U.closed_of_finiteDimensional.mem_of_frequently_of_tendsto ?_
    (dominant u v w pa hb hc)
  exact h.mono fun _ hn => U.smul_mem _ hn

theorem components (u v w : Point) (ba : b < a) (cb : c < b) (pc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, a^n • u + b^n • v + c^n • w ∈ U) :
    u ∈ U ∧ v ∈ U ∧ w ∈ U := by
  have pb := pc.trans cb
  have x := head_mem u v w (pb.trans ba) ((abs_of_pos pb).trans_lt ba)
    ((abs_of_pos pc).trans_lt (cb.trans ba)) h
  have r : ∃ᶠ n : ℕ in atTop, b^n • v + c^n • w ∈ U := by
    refine h.mono fun n hn => ?_
    have e := U.sub_mem hn (U.smul_mem (a^n) x)
    rwa [add_assoc,add_sub_cancel_left] at e
  have y := head_mem v w 0 pb ((abs_of_pos pc).trans_lt cb)
    ((abs_of_pos pc).trans_lt cb) (U := U) (by simpa using r)
  obtain ⟨n,hn⟩ := r.exists
  have e := U.sub_mem hn (U.smul_mem (b^n) y)
  rw [add_sub_cancel_left] at e
  refine ⟨x,y,?_⟩
  simpa only [inv_smul_smul₀ (pow_pos pc n).ne'] using U.smul_mem (c^n)⁻¹ e

theorem by_axes (x : Point) (n : ℕ) :
    diag a b c n x = a^n • (x 0 • ex) + b^n • (x 1 • ey) + c^n • (x 2 • ez) := by
  rw [expand (diag a b c n x)]
  simp [diag,smul_smul]

theorem orbit (x : Point) (ba : b < a) (cb : c < b) (pc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, diag a b c n x ∈ U) :
    (x 0 ≠ 0 → ex ∈ U) ∧ (x 1 ≠ 0 → ey ∈ U) ∧ (x 2 ≠ 0 → ez ∈ U) := by
  simp_rw [by_axes] at h
  obtain ⟨e,f,g⟩ := components _ _ _ ba cb pc h
  have unsmul {r : ℝ} {v : Point} (p : r • v ∈ U) (hr : r ≠ 0) : v ∈ U := by
    simpa only [inv_smul_smul₀ hr] using U.smul_mem r⁻¹ p
  exact ⟨unsmul e,unsmul f,unsmul g⟩

theorem axes_top (hx : ex ∈ U) (hy : ey ∈ U) (hz : ez ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  rw [expand x]
  exact U.add_mem (U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy)) (U.smul_mem _ hz)

end Critical.Cantor.Projection
end
