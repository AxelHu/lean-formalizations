import BoundaryBlocks

/-! Uniform power estimates for the actual frontier in the real line. -/

noncomputable section
namespace Critical.Cantor.Tree
open MeasureTheory Quad Metric Filter Topology

variable {K : Set Point} {g : Point → ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]
variable {N : ℕ} {a d R : ℝ}

theorem exponent {q b : ℝ} (q₀ : 0 < q) (q₁ : q < 1) (b₀ : 0 < b) (b₁ : b < 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, ε ≤ b^n ∧ q^n ≤ q⁻¹ * ε^β := by
  let β := Real.log q / Real.log b
  have p : 0 < β := div_pos_of_neg_of_neg (Real.log_neg q₀ q₁) (Real.log_neg b₀ b₁)
  have e : b ^ β = q := by
    rw [Real.rpow_def_of_pos b₀]
    have h := (Real.log_neg b₀ b₁).ne
    unfold β
    rw [mul_div_cancel₀ _ h,Real.exp_log q₀]
  refine ⟨β,p,?_⟩
  intro ε ep eu
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one ep eu b₀ b₁
  refine ⟨n,hi,?_⟩
  have v := Real.rpow_le_rpow (pow_nonneg b₀.le _) lo.le p.le
  rw [← Real.rpow_natCast_mul b₀.le,mul_comm,Real.rpow_mul_natCast b₀.le,e,pow_succ'] at v
  exact (le_inv_mul_iff₀ q₀).mpr v

theorem power {q b β : ℝ} (s : 0 < R)
    (geo : ∀ n : ℕ, μ.real (band K g (b^n*R)) ≤ q^n)
    (schedule : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, ε ≤ b^n ∧ q^n ≤ q⁻¹ * ε^β) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ.real (band K g (ε*R)) ≤ q⁻¹ * ε^β := by
  intro ε p h
  obtain ⟨n,hi,lo⟩ := schedule ε p h
  refine le_trans (measureReal_mono ?_) ((geo n).trans lo)
  rintro x ⟨y,hy,e⟩
  exact ⟨y,hy,e.trans (mul_le_mul_of_nonneg_right hi s.le)⟩

theorem inside_ae {q b : ℝ} (k : Attractor K) (src : Balanced K μ a)
    (s : 0 < R) (q₀ : 0 < q) (q₁ : q < 1) (b₀ : 0 < b)
    (geo : ∀ n : ℕ, μ.real (band K g (b^n*R)) ≤ q^n) :
    ∀ᵐ x ∂μ, g x ∈ _root_.interior (g '' K) := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply (cover k src _).trans
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one q₀.le q₁) (Eventually.of_forall ?_)
  intro n
  refine le_trans (measureReal_mono ?_) (geo n)
  rintro x ⟨hx,h⟩
  exact ⟨g x,⟨subset_closure ⟨x,hx,rfl⟩,h⟩,by rw [sub_self,abs_zero]; positivity⟩

def Estimate (K : Set Point) (μ : Measure Point) (g : Point → ℝ) (C β : ℝ) :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    μ.real (band K g (ε * diam (g '' K))) ≤ C * ε^β) ∧
  (∀ᵐ x ∂μ, g x ∈ _root_.interior (g '' K))

theorem common (k : Attractor K) (step : 0 < N) (pd : 0 < d) (du : d < 1)
    (ap : 0 < a) (au : a < 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ μ : Measure Point, IsProbabilityMeasure μ → Balanced K μ a →
      ∀ g : Point → ℝ, Continuous g → 0 < diam (g '' K) → Family K g N d →
        Estimate K μ g C β := by
  have q₀ := sub_pos.mpr (pow_lt_one₀ ap.le au step.ne')
  have q₁ : 1 - a^N < 1 := sub_lt_self _ (pow_pos ap _)
  have b₀ := pow_pos pd (N+1)
  have b₁ := pow_lt_one₀ pd.le du (Nat.succ_ne_zero N)
  obtain ⟨β,pβ,m⟩ := exponent q₀ q₁ b₀ b₁
  refine ⟨(1-a^N)⁻¹,β,by positivity,pβ,?_⟩
  intro ν prob src f cf large fam
  have z := geometric k fam pd du step large (width_of_diam k cf le_rfl) src ap au
  exact ⟨power large z m,inside_ae k src large q₀ q₁ b₀ z⟩

theorem rep_diam (k : Attractor K) (h : Rep g) (nc : ∃ x y, g x ≠ g y) :
    0 < diam (g '' K) := by
  have c := h.continuous
  apply Metric.diam_pos _ (k.compact.image c).isBounded
  obtain ⟨p,t,rfl⟩ := h
  have nz : p ≠ 0 := by
    rintro rfl
    obtain ⟨x,y,e⟩ := nc
    simp [eval] at e
  obtain ⟨m,d,pd,u⟩ := all_coeff k false
  have pos := mul_pos pd (norm_pos_iff.mpr nz)
  have b := panel k (u _ nz) pos t
  obtain ⟨x,hx,y,hy,e⟩ := buffer_child k (half_pos pos) b
  refine ⟨_,⟨_,k.in_left hx,rfl⟩,_,⟨_,k.in_left hy,rfl⟩,?_⟩
  exact sub_ne_zero.mp (abs_pos.mp ((half_pos pos).trans_le e))

theorem distance_diam (k : Attractor K) (z : Point) :
    0 < diam (distance z '' K) := by
  obtain ⟨u,v,_,lt,b⟩ := every_centre k z
  exact Metric.diam_pos
    ⟨u,b (Set.left_mem_Icc.mpr lt.le),v,b (Set.right_mem_Icc.mpr lt.le),lt.ne⟩
    (k.compact.image (distance_continuous z)).isBounded

theorem boundary (k : Attractor K) (ap : 0 < a) (au : a < 1) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧
      ∀ μ : Measure Point, IsProbabilityMeasure μ → Balanced K μ a →
        (∀ g : Point → ℝ, Rep g → (∃ x y, g x ≠ g y) → Estimate K μ g C β) ∧
        ∀ z : Point, Estimate K μ (distance z) C β := by
  obtain ⟨n,d,step,p,u,poly,distances⟩ := families k
  obtain ⟨C,β,pc,pb,use⟩ := common k step p u ap au
  refine ⟨C,β,pc,pb,?_⟩
  intro ν prob src
  exact ⟨fun f rep nc => use ν prob src _ rep.continuous (rep_diam k rep nc) (poly _ rep),
    fun z => use ν prob src _ (distance_continuous z) (distance_diam k z) (distances z)⟩

end Critical.Cantor.Tree
