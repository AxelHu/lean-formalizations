import AffineFrame

/-! An affine action is covered using a single fixed family of balls.
No measurability of its singular frames is needed. -/
noncomputable section
open MeasureTheory Measure Set Module
namespace Critical.Selected

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

def affineGeometry (rank : finrank ℝ E = d) (pos : 0 < d)
    (D : ∀ n : ℕ, (Fin n → M × A) → E →L[ℝ] E)
    (inj : ∀ n w, Function.Injective (D n w))
    (offset : ∀ n : ℕ, (Fin n → M × A) → E)
    (X : (ℕ → M × A) → E) (mx : Measurable X)
    (fixed : ∀ᵐ t ∂stream p, ∀ n, X t =
      D n (fun i => t i) (X (fun i => t (n+i))) + offset n (fun i => t i)) :
    Geometry p Unit (fun n y => affineSides (d := d) (D n (pastOf n pack y)))
      (fun m a => X (pack (m,a))) where
  output m := mx.comp ((packed p).measurable.comp measurable_prodMk_left)
  frame _ _ := ()
  adapted _ := measurable_const
  stable _ _ _ _ := rfl
  G k := {z | ‖X z.2‖ ≤ (k:ℝ)+1}
  measurable k := measurableSet_le (mx.comp measurable_snd).norm measurable_const
  nested := by
    intro i j le z hx
    change ‖X z.2‖ ≤ (i:ℝ)+1 at hx
    change ‖X z.2‖ ≤ (j:ℝ)+1
    exact hx.trans (add_le_add (Nat.cast_le.mpr le) le_rfl)
  opened k t := by
    change IsOpen {_u : Unit | ‖X t‖ ≤ (k:ℝ)+1}
    by_cases h : ‖X t‖ ≤ (k:ℝ)+1 <;> simp [h]
  cell _ := by
    apply ae_of_all
    intro t
    obtain ⟨k,h⟩ := exists_nat_ge ‖X t‖
    exact ⟨k,h.trans (le_add_of_nonneg_right zero_le_one)⟩
  valid := {y | ∀ n, X (pack y) =
    D n (pastOf n pack y) (X (restOf n pack y)) + offset n (pastOf n pack y)}
  full := (packed p).quasiMeasurePreserving.ae fixed
  K k := (k:ℝ)+1
  L _ := d
  hK _ := by positivity
  hL _ := by positivity
  image m k n y := by
    apply affine_frame _ (inj n _) rank (offset n (pastOf n pack (m,y)))
    rintro _ ⟨a,⟨pre,valid,small⟩,rfl⟩
    have eq : pastOf n pack (m,a) = pastOf n pack (m,y) := by
      funext i
      exact Prod.ext rfl (congrFun pre i)
    refine ⟨X (restOf n pack (m,a)),small,?_⟩
    rw [← eq]
    exact (valid n).symm

end Critical.Selected
