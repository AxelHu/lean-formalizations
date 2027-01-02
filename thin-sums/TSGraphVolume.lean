import TSShear
import TSLast

noncomputable section
open MeasureTheory Finset
namespace ThinSums

variable {ι : Type} [Fintype ι]

/-- A measurable map adding a function of earlier variables, in any
    ranking of a finite index type, preserves product Lebesgue measure. -/
theorem ordered_shift {r : ι → ℕ} (hr : ∀ i, r i < Fintype.card ι)
    (hi : Function.Injective r) {S : (ι → ℝ) → ι → ℝ} (hm : Measurable S)
    (h : ∀ x y : ι → ℝ, ∀ i, (∀ j, r j < r i → x j = y j) →
      S x i - x i = S y i - y i) :
    MeasurePreserving S volume volume := by
  let a : ι → Fin (Fintype.card ι) := fun i => ⟨r i, hr i⟩
  have hb : Function.Bijective a :=
    (Fintype.bijective_iff_injective_and_card a).mpr ⟨
      fun _ _ h => hi (congrArg Fin.val h), (Fintype.card_fin _).symm⟩
  let e := Equiv.ofBijective a hb
  let p : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hp : MeasurePreserving p volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ep (x : ι → ℝ) (i : ι) : p x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  have ei (x : Fin (Fintype.card ι) → ℝ) (i : ι) : p.symm x i = x (e i) := by
    rw [← ep (p.symm x) i, MeasurableEquiv.apply_symm_apply]
  have ht : TriangularShift (p ∘ S ∘ p.symm) := by
    intro x y b hxy
    obtain ⟨i, rfl⟩ := e.surjective b
    have hh := h (p.symm x) (p.symm y) i (by
      intro j hj
      rw [ei, ei]
      exact hxy (e j) hj)
    simp only [Function.comp_apply, ep]
    rwa [ei, ei] at hh
  have hf := ht.preserving (p.measurable.comp (hm.comp p.symm.measurable))
  convert (hp.symm p).comp (hf.comp hp) using 1
  funext x
  simp

/- The graph parametrizations and the output rows are free to be merely
    Borel after composition. The only input on the graph is the sum identity. -/
variable {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
variable [DecidableEq ι] {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ}
variable {u : E} {r : ι → ℕ} {L : ι → V →ₗ[ℝ] ℝ}

def graphRead (A : ι → E →ₗ[ℝ] V) (L : ι → V →ₗ[ℝ] ℝ) (X : ι → ℝ → E)
    (t : ι → ℝ) (i : ι) := L i (∑ j, A j (X j (t j)))

theorem RecoveryOn.graph_volume (h : RecoveryOn A σ u univ r L) (X : ι → ℝ → E)
    (hs : ∀ i t, σ (X i t) = t)
    (hm : ∀ i j, Measurable (fun t => L i (A j (X j t)))) :
    MeasurePreserving (graphRead A L X) volume volume := by
  have hf : Measurable (graphRead A L X) := by
    apply measurable_pi_lambda
    intro i
    simp only [graphRead, map_sum]
    exact Finset.measurable_sum univ fun j _ => (hm i j).comp (measurable_pi_apply j)
  apply ordered_shift (r := r) (fun i => h.1 i (mem_univ i))
    (fun i j => h.2.1 i (mem_univ i) j (mem_univ j)) hf
  intro x y i hxy
  have eval (t : ι → ℝ) :
      graphRead A L X t i - t i = ∑ j ∈ univ.erase i, L i (A j (X j (t j))) := by
    unfold graphRead
    rw [map_sum, ← add_sum_erase _ _ (mem_univ i)]
    rw [h.2.2.2 i (mem_univ i) i (mem_univ i) le_rfl]
    simp [hs]
  rw [eval, eval]
  apply sum_congr rfl
  intro j hj
  by_cases hji : r j < r i
  · rw [hxy j hji]
  have hle := le_of_not_gt hji
  simp only [h.2.2.2 i (mem_univ i) j (mem_univ j) hle, if_neg (mem_erase.mp hj).1]

end ThinSums
