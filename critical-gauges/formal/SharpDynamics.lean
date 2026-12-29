import SharpFamilies

/-!
## Projective identities for products of arbitrary length

Signs of the unit representatives may change between consecutive times.
All statements are invariant under these choices. Corrected single-step
identities telescope on every interval.
-/

noncomputable section
open Filter Topology InnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : ℕ → V →L[ℝ] V} {x : ℕ → V} {f : ℕ → V →L[ℝ] ℝ}

/-- Real chronological product on the half-open index interval. -/
def block (P : ℕ → V →L[ℝ] V) (i m : ℕ) := prodOp P (List.range' i m)

theorem block_zero (P : ℕ → V →L[ℝ] V) (i : ℕ) : block P i 0 = 1 := rfl

theorem block_succ (P : ℕ → V →L[ℝ] V) (i m : ℕ) :
    block P i (m+1) = P (i+m) * block P i m := by
  rw [block,← List.range'_append_1]
  exact snoc P (List.range' i m) (i+m)

theorem forward (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1)) (i m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ block P i m (x i) = c • x (i+m) := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp [block_zero]⟩
  | succ m ih =>
    obtain ⟨c,hc,e⟩ := ih
    obtain ⟨d,hd,s⟩ := h (i+m)
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [block_succ, ContinuousLinearMap.mul_apply, e, map_smul, s, smul_smul, Nat.add_assoc]

theorem backward (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ (f (i+1)).comp (P i) = c • f i)
    (i m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ (f (i+m)).comp (block P i m) = c • f i := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by ext; simp [block_zero]⟩
  | succ m ih =>
    obtain ⟨c,hc,e⟩ := ih
    obtain ⟨d,hd,s⟩ := h (i+m)
    refine ⟨d*c,mul_ne_zero hd hc,?_⟩
    rw [block_succ]
    change ((f (i+m+1)).comp (P (i+m))).comp (block P i m) = _
    rw [s, ContinuousLinearMap.smul_comp, e, smul_smul]

theorem backward_pair (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ (f (i+1)).comp (P i) = c • f i)
    (un : ∀ i, ‖f i‖ = 1) (i m : ℕ) (y : V) :
    |f i y| * ‖(f (i+m)).comp (block P i m)‖ = |f (i+m) (block P i m y)| := by
  obtain ⟨c,_,e⟩ := backward h i m
  rw [← ContinuousLinearMap.comp_apply, e, norm_smul, un,
    Real.norm_eq_abs, ContinuousLinearMap.smul_apply, smul_eq_mul,
    abs_mul, mul_one, mul_comm]

theorem block_nonzero (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1))
    (un : ∀ i, ‖x i‖ = 1) (i m : ℕ) :
    0 < ‖block P i m (x i)‖ := by
  obtain ⟨c,hc,e⟩ := forward h i m
  rw [e,norm_smul,un,mul_one]
  exact norm_pos_iff.mpr hc

theorem cocycle_succ (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1))
    (un : ∀ i, ‖x i‖ = 1) (i m : ℕ) :
    Real.log ‖block P i (m+1) (x i)‖ =
      Real.log ‖block P i m (x i)‖ + Real.log ‖P (i+m) (x (i+m))‖ := by
  obtain ⟨c,hc,e⟩ := forward h i m
  have nz : 0 < ‖P (i+m) (x (i+m))‖ := by
    obtain ⟨d,hd,eq⟩ := h (i+m)
    rw [eq,norm_smul,un,mul_one]
    exact norm_pos_iff.mpr hd
  rw [block_succ, ContinuousLinearMap.mul_apply, e, map_smul, norm_smul,
    norm_smul, un, mul_one, Real.log_mul (norm_ne_zero_iff.mpr hc) nz.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ℕ → E} {z : E} {r a : ℝ} {ψ : ℕ → ℝ}

/-- The projective centering identity at each time. Its probabilistic
interpretation is that the specified correction makes a martingale. -/
def Centered (P : ℕ → V →L[ℝ] V) (x : ℕ → V) (ψ : ℕ → ℝ)
    (r a : ℝ) (S : ℕ → E) (z : E) :=
  ∀ i, r * (a + ⟪S (i+1) - S i,z⟫_ℝ) =
    Real.log ‖P i (x i)‖ + ψ (i+1) - ψ i

theorem telescope (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1))
    (un : ∀ i, ‖x i‖ = 1) (one : Centered P x ψ r a S z) (i m : ℕ) :
    r * (m * a + ⟪S (i+m) - S i,z⟫_ℝ) =
      Real.log ‖block P i m (x i)‖ + ψ (i+m) - ψ i := by
  induction m with
  | zero => simp [block_zero,un]
  | succ m ih =>
    have step := one (i+m)
    rw [cocycle_succ h un, Nat.cast_succ, ← Nat.add_assoc]
    rw [inner_sub_left] at ih step ⊢
    linarith only [ih,step]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {T : ℕ → D →L[ℝ] D}

/-- No probabilistic input is required for the lower comparison. -/
theorem endpoint_bound {C K : ℝ} (pr : 0 < r)
    (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1))
    (un : ∀ i, ‖x i‖ = 1) (one : Centered P x ψ r a S z)
    (init : S 0 = 0) (bounded : ∀ i, |ψ i| ≤ K)
    (cmp : ∀ i m, |cost P i m - r * cost T i m| ≤ C) (n : ℕ) :
    n * a + ⟪S n,z⟫_ℝ ≤ cost T 0 n + (C+2*K)/r := by
  have b := telescope h un one 0 n
  rw [init,zero_add,sub_zero] at b
  have norm : Real.log ‖block P 0 n (x 0)‖ ≤ cost P 0 n := by
    have op := (block P 0 n).le_opNorm (x 0)
    rw [un,mul_one] at op
    exact Real.log_le_log (block_nonzero h un 0 n) op
  rw [← sub_le_iff_le_add', le_div_iff₀ pr]
  linarith only [b, norm, (abs_le.mp (bounded 0)).1, (abs_le.mp (bounded n)).2,
    (abs_le.mp (cmp 0 n)).2]

/-- A projective loss estimate, a uniform bounded correction and the
proximal representation comparison imply the diagonal estimates. -/
theorem block_diagonal {C K : ℝ} (inj : ∀ i, Function.Injective (T i))
    (pr : 0 < r) (h : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i (x i) = c • x (i+1))
    (un : ∀ i, ‖x i‖ = 1) (one : Centered P x ψ r a S z)
    (init : S 0 = 0) (bounded : ∀ i, |ψ i| ≤ K)
    (cmp : ∀ i m, |cost P i m - r * cost T i m| ≤ C)
    (sub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j,
      cost P i j - Real.log ‖block P i j (x i)‖ ≤ ε * Real.sqrt n) :
    Diagonal S T a z where
  injective := inj
  lower := ⟨_,endpoint_bound pr h un one init bounded cmp⟩
  upper ε he := by
    have lim := sqrt_small.add ((tendsto_const_nhds (x := C+2*K)).div_atTop scale_top)
    rw [add_zero] at lim
    filter_upwards [lim.eventually_lt_const (mul_pos pr he), scale_pos, sub 1 one_pos]
      with n small pos low
    intro i m hm
    rw [← add_div] at small
    apply le_of_mul_le_mul_left _ pr
    linarith only [(div_lt_iff₀ pos).mp small, telescope h un one i m,
      low i (by omega) m, (abs_le.mp (bounded i)).2,
      (abs_le.mp (bounded (i+m))).1, (abs_le.mp (cmp i m)).1]

end FlagRecovery.Barrier.Passage.Sharp
end
