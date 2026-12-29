import ReadingLinear

/-! A three-rate test which remains valid at multiplicative resonances.
The first-order rates must all dominate the quadratic remainder. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b c d C : ℝ}

theorem peel (u v w : F) (pa : 0 < a) (hb : |b| < a) (hc : |c| < a) (hd : |d| < a)
    (bound : ∀ n : ℕ, ‖a^n • u + b^n • v + c^n • w‖ ≤ C * d^n) : u = 0 := by
  have small {x : ℝ} (h : |x| < a) : Tendsto (fun n : ℕ => (x/a)^n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_div,abs_of_pos pa,div_lt_iff₀ pa,one_mul]
    exact h
  have lim : Tendsto (fun n : ℕ => ‖u+(b/a)^n • v+(c/a)^n • w‖) atTop (𝓝 ‖u‖) := by
    have q := ((tendsto_const_nhds (x := u)).add
      ((small hb).smul (tendsto_const_nhds (x := v)))).add
      ((small hc).smul (tendsto_const_nhds (x := w)))
    simpa using q.norm
  have top : Tendsto (fun n : ℕ => C * (d/a)^n) atTop (𝓝 0) := by
    simpa using (small hd).const_mul C
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto' lim top ?_
  intro n
  have pos := pow_pos pa n
  apply (mul_le_mul_iff_right₀ pos).mp
  have eq : a^n • (u+(b/a)^n • v+(c/a)^n • w) = a^n • u + b^n • v + c^n • w := by
    rw [smul_add,smul_add,smul_smul,smul_smul,div_pow,div_pow,
      mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  have h := bound n
  rw [← eq,norm_smul,Real.norm_of_nonneg pos.le] at h
  exact h.trans_eq (by rw [div_pow]; field_simp)

/-- No independence over the integers of the logarithms is required. -/
theorem three_rates (u v w : F) (ba : b < a) (cb : c < b) (dc : d < c) (pd : 0 ≤ d)
    (bound : ∀ n : ℕ, ‖a^n • u + b^n • v + c^n • w‖ ≤ C * d^n) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have pc := pd.trans_lt dc
  have pb := pc.trans cb
  have pa := pb.trans ba
  have ad := abs_of_nonneg pd
  have ac := abs_of_pos pc
  have ab := abs_of_pos pb
  have x := peel u v w pa (ab.trans_lt ba) (ac.trans_lt (cb.trans ba))
    (ad.trans_lt (dc.trans (cb.trans ba))) bound
  have y := peel v w (0 : F) pb (ac.trans_lt cb) (ac.trans_lt cb)
    (ad.trans_lt (dc.trans cb)) (C := C) (fun n => by simpa [x] using bound n)
  have z := peel w (0 : F) 0 pc (ad.trans_lt dc) (ad.trans_lt dc) (ad.trans_lt dc)
    (C := C) (fun n => by simpa [x,y] using bound n)
  exact ⟨x,y,z⟩

def diag (a b c : ℝ) (n : ℕ) (z : Point) : Point :=
  ![a^n*z 0,b^n*z 1,c^n*z 2]

def ex : Point := ![1,0,0]
def ey : Point := ![0,1,0]
def ez : Point := ![0,0,1]

theorem expand (z : Point) : z = z 0 • ex + z 1 • ey + z 2 • ez := by
  ext i
  fin_cases i <;> simp [ex,ey,ez]

theorem linear_test {D : Point →L[ℝ] F} {z : Point}
    (nz : ∀ i, z i ≠ 0) (ba : b < a) (cb : c < b) (dc : d < c) (pd : 0 ≤ d)
    (bound : ∀ n : ℕ, ‖D (diag a b c n z)‖ ≤ C * d^n) : D = 0 := by
  obtain ⟨x,y,t⟩ := three_rates (z 0 • D ex) (z 1 • D ey) (z 2 • D ez) ba cb dc pd
    (C := C) (fun n => by
      have h := bound n
      rw [expand (diag a b c n z)] at h
      simpa [diag,map_add,map_smul,smul_smul] using h)
  have xx := (smul_eq_zero.mp x).resolve_left (nz 0)
  have yy := (smul_eq_zero.mp y).resolve_left (nz 1)
  have tt := (smul_eq_zero.mp t).resolve_left (nz 2)
  ext v
  rw [expand v,map_add,map_add,map_smul,map_smul,map_smul,xx,yy,tt]
  simp

end Critical.Cantor.Jets
end
