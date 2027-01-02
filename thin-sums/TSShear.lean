import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FunProp

noncomputable section
open MeasureTheory Function
namespace ThinSums

/-- At index i the increment only depends on strictly earlier inputs. -/
def TriangularShift {n : ℕ} (S : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (x y : Fin n → ℝ) (i : Fin n), (∀ j, j < i → x j = y j) →
    S x i - x i = S y i - y i

/-- No continuity of the graph parameterization is required. -/
theorem TriangularShift.preserving {n : ℕ} {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : TriangularShift S) (hm : Measurable S) :
    MeasurePreserving S volume volume := by
  induction n with
  | zero =>
    have hs : S = id := by
      funext x i
      exact Fin.elim0 i
    rw [hs]
    exact MeasurePreserving.id _
  | succ n ih =>
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hleft (x : Fin (n + 1) → ℝ) : (e x).1 = x 0 := rfl
    have hright (x : Fin (n + 1) → ℝ) (i : Fin n) : (e x).2 i = x i.succ := by
      change x ((0 : Fin (n + 1)).succAbove i) = _
      rw [Fin.zero_succAbove]
    have hi (a : ℝ) (x : Fin n → ℝ) : e.symm (a,x) 0 = a := by
      rw [← hleft (e.symm (a,x)), MeasurableEquiv.apply_symm_apply]
    have hi' (a : ℝ) (x : Fin n → ℝ) (i : Fin n) : e.symm (a,x) i.succ = x i := by
      rw [← hright (e.symm (a,x)) i, MeasurableEquiv.apply_symm_apply]
    let F := fun (a : ℝ) (x : Fin n → ℝ) => (e (S (e.symm (a,x)))).2
    have hF : Measurable (uncurry F) :=
      (e.measurable.comp (hm.comp e.symm.measurable)).snd
    have hrec (a : ℝ) : TriangularShift (F a) := by
      intro x y i heq
      change (e (S (e.symm (a,x)))).2 i - x i =
        (e (S (e.symm (a,y)))).2 i - y i
      rw [hright, hright]
      have hh := h (e.symm (a,x)) (e.symm (a,y)) i.succ (by
        intro j
        cases j using Fin.cases with
        | zero => intro _; rw [hi, hi]
        | succ j =>
          intro hj
          rw [hi', hi']
          exact heq j (Fin.succ_lt_succ_iff.mp hj))
      rwa [hi', hi'] at hh
    let b := S 0 0
    have hfirst (x : Fin (n + 1) → ℝ) : S x 0 = x 0 + b := by
      have hh := h x 0 0 (by intro j hj; exact (Fin.not_lt_zero j hj).elim)
      rw [Pi.zero_apply, sub_zero] at hh
      rw [add_comm (x 0) b]
      exact sub_eq_iff_eq_add.mp hh
    have hp : MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => (z.1 + b, F z.1 z.2))
        volume volume :=
      (measurePreserving_add_right volume b).skew_product (g := F) hF
        (ae_of_all _ (fun a => (ih (hrec a) (hF.comp measurable_prodMk_left)).map_eq))
    have hf := (he.symm e).comp (hp.comp he)
    convert hf using 1
    funext x
    apply e.injective
    simp only [comp_apply, MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · exact hfirst x
    · simp [F]

end ThinSums
