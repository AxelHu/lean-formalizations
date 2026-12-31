import MahlerCurves.Basis

/-! Discreteness and the arithmetic well-order for intrinsic covolumes. -/

noncomputable section
namespace MahlerCurves
open Module Submodule
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {L K : Submodule ℤ E}

/-- A hypothesis on the Euclidean pairing, without a chosen coordinate basis. -/
def IntPairing (K : Submodule ℤ E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ z : ℤ, ⟪x,y⟫ = (z : ℝ)

omit [FiniteDimensional ℝ E] in
theorem IntPairing.down (h : IntPairing K) (i : L ≤ K) :
    IntPairing L := fun x hx y hy => h x (i hx) y (i hy)

theorem pos_int_one {x : ℝ} (hx : 0 < x) (hz : ∃ i : ℤ, x = (i : ℝ)) :
    (1 : ℝ) ≤ x := by
  obtain ⟨i,rfl⟩ := hz
  have hi : (0 : ℤ) < i := by exact_mod_cast hx
  exact_mod_cast (show (1 : ℤ) ≤ i by omega)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem discrete_of_norm {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ K, x ≠ 0 → d ≤ ‖x‖^2) : DiscreteTopology K := by
  apply discreteTopology_of_isOpen_singleton_zero
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨Real.sqrt d,Real.sqrt_pos.mpr hd,?_⟩
  intro y hy
  change dist (y : E) (0 : E) < _ at hy
  rw [dist_zero_right] at hy
  by_contra hh
  have hu := h y y.2 (fun he => hh (Subtype.ext he))
  have hl := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt hd.le] at hl
  exact hu.not_gt hl

omit [FiniteDimensional ℝ E] in
theorem IntPairing.discrete (h : IntPairing K) : DiscreteTopology K := by
  apply discrete_of_norm (d := 1) one_pos
  intro x hx hn
  apply pos_int_one (pow_pos (norm_pos_iff.mpr hn) _)
  rw [← real_inner_self_eq_norm_sq]
  exact h _ hx _ hx

omit [FiniteDimensional ℝ E] in
theorem IntPairing.integer {ι : Type*} [Fintype ι] (h : IntPairing K)
    (v : ι → E) (hv : ∀ i, v i ∈ K) :
    ∃ z : ℤ, sqVol v = (z : ℝ) := by
  classical
  choose A hA using fun i j => h _ (hv i) _ (hv j)
  let T := Matrix.of A
  have he : Matrix.gram ℝ v = (Int.castRingHom ℝ).mapMatrix T := by
    ext i j
    exact hA i j
  exact ⟨T.det,by rw [sqVol_eq,he,← RingHom.map_det]; rfl⟩

theorem IntPairing.disc_nat (h : IntPairing K) : ∃ z : ℕ, disc K = (z : ℝ) := by
  letI := h.discrete
  let b := Module.finBasis ℤ K
  obtain ⟨z,hz⟩ := h.integer (rows b) (rows_mem b)
  rw [← disc_eq b] at hz
  have hp := (disc_pos K).le
  rw [hz] at hp
  have hi : (0 : ℤ) ≤ z := by exact_mod_cast hp
  exact ⟨z.toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hi]⟩

theorem IntPairing.one_le (h : IntPairing K) : 1 ≤ disc K := by
  letI := h.discrete
  apply pos_int_one (disc_pos K)
  rw [disc_eq (Module.finBasis ℤ K)]
  exact h.integer _ (rows_mem _)

theorem disc_bot : disc (⊥ : Submodule ℤ E) = 1 := by
  let v : Fin 0 → E := fun _ => 0
  have hh := (disc_frame (L := ⊥) v (by simp [v]) (by exact linearIndependent_empty_type)).1
  rw [hh,sqVol_eq]
  exact Matrix.det_isEmpty

end MahlerCurves
