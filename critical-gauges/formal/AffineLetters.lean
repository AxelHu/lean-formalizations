import AffineAddress

/-! Cylinder order, finite-prefix measurability and negative-rate decay. -/
noncomputable section
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage
open MeasureTheory Filter Topology
namespace Critical.Selected
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → E →L[ℝ] E) (b : I → E)

def slopes (n : ℕ) (x : Fin n → I) := Passage.cylinder D (List.ofFn x)

theorem slopes_inj (inj : ∀ i, Function.Injective (D i))
    (n : ℕ) (x : Fin n → I) : Function.Injective (slopes D n x) := by
  rw [slopes,cylinder_reverse]
  exact prod_inj inj _

theorem fixed_point_prefix {x y : ℕ → I} {n : ℕ} (eq : ∀ i < n, x i = y i) :
    walkPoint D b n x = walkPoint D b n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change D (x 0) (walkPoint D b n (fun i => x (i+1))) + b (x 0) =
      D (y 0) (walkPoint D b n (fun i => y (i+1))) + b (y 0)
    rw [eq 0 (by omega),ih (x := fun i => x (i+1)) (y := fun i => y (i+1))
      (fun i hi => eq _ (by omega))]

def offsets (i : I) (n : ℕ) (w : Fin n → I) := walkPoint D b n (pad i n w)

theorem offset_eq (i : I) (x : ℕ → I) (n : ℕ) :
    offsets D b i n (fun j => x j) = walkPoint D b n x :=
  fixed_point_prefix D b fun _ h => by simp [pad,h]

variable [MeasurableSpace I] {p : Measure I} [IsProbabilityMeasure p]

theorem slopes_measurable [MeasurableSpace (E →L[ℝ] E)]
    [MeasurableMul₂ (E →L[ℝ] E)] (md : Measurable D) (n : ℕ) :
    Measurable (slopes D n) := by
  induction n with
  | zero =>
    have eq : slopes D 0 = fun _ => 1 := by ext; simp [slopes,Passage.cylinder]
    rw [eq]
    exact measurable_const
  | succ n ih =>
    have eq : slopes D (n+1) = fun x => D (x 0) * slopes D n (fun i => x i.succ) := by
      funext x
      simp only [slopes,Passage.cylinder,List.ofFn_succ,List.map_cons,List.prod_cons]
    rw [eq]
    exact (md.comp (measurable_pi_apply _)).mul
      (ih.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _))

theorem negative_decay [Nontrivial E] (inj : ∀ i, Function.Injective (D i))
    {rate₀ : ℝ} (neg : rate₀ < 0)
    (rate : ∀ᵐ x ∂stream p, Tendsto
      (fun n : ℕ => Real.log ‖Passage.cylinder D (readWord x n)‖ / n) atTop (𝓝 rate₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ x ∂stream p, ∀ᶠ n : ℕ in atTop,
      ‖Passage.cylinder D (readWord x n)‖ ≤ Real.exp (n * (-2*ε)) := by
  refine ⟨-rate₀/4,by linarith,?_⟩
  filter_upwards [rate] with x hx
  filter_upwards [hx.eventually_lt_const (show rate₀ < -2 * (-rate₀/4) by linarith),
    eventually_gt_atTop 0] with n hn pn
  have le := (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp hn
  have pos : 0 < ‖Passage.cylinder D (readWord x n)‖ :=
    norm_pos_iff.mpr (inj_nonzero (slopes_inj D inj n (fun i => x i)))
  exact (Real.log_le_iff_le_exp pos).mp (by rw [mul_comm (n : ℝ)]; exact le.le)

end Critical.Selected
