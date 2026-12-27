module
public import FractionalOrbit.RealRounding
public import FractionalOrbit.PackingInfinite

@[expose] public section


open Module
open scoped BigOperators
namespace DotExplore.Packing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The original t-intersection packing theorem for real weights, not only
rational weights. A strictly violated bound has a rational lower witness. -/
theorem fractional_intersecting_real (U : ι → Submodule K V)
    [∀ i, FiniteDimensional K (U i)] (r t : ℕ)
    (ht : 0 < t) (htr : t ≤ r) (hrU : ∀ i, finrank K (U i) = r)
    (hinter : ∀ i j, t ≤ finrank K (U i ⊓ U j : Submodule K V))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ A : Submodule K V, FiniteDimensional K A →
      ∑ i, x i*(profile U A i : ℝ) ≤ (finrank K A : ℝ)) :
    ∑ i, x i ≤ ((r : ℝ)-1)/(t : ℝ) + 1/(r : ℝ) := by
  by_contra! hn
  obtain ⟨y,hy,hyx,hylt⟩ := rational_lower_sum (fun _ => 1) x
    (fun _ => zero_le_one) hx _ (by simpa using hn)
  have hfy (A : Submodule K V) (hfin : FiniteDimensional K A) :
      rowValue y (profile U A) ≤ (finrank K A : ℚ) := by
    have hle : (∑ i, (y i : ℝ)*(profile U A i : ℝ)) ≤
        ∑ i, x i*(profile U A i : ℝ) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hyx i) (by positivity))
    have hh := hle.trans (hf A hfin)
    unfold rowValue
    exact_mod_cast hh
  have hBound := fractional_intersecting_infinite U r t ht htr hrU hinter y hy hfy
  have hBoundR : ∑ i, (y i : ℝ) ≤ ((r : ℝ)-1)/(t : ℝ)+1/(r : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hBound
    push_cast at hc
    exact hc
  exact (not_le_of_gt (by simpa using hylt)) hBoundR

end DotExplore.Packing

end
