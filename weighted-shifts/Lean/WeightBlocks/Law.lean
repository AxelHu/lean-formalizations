module
public import WeightBlocks.Assembly

/-!
# A single probability that passes every homogeneous box test
-/
@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {I C F : Type*} [Fintype I] [Fintype F] [Fintype C] [DecidableEq C]
variable {p : F → ℝ} {a : I → F → ℝ} {g h T : I → ℝ} {N : ℕ}

def Schedule.draws (S : Schedule C p a g T N) (x : C → F) : (Fin N → F) → ℝ :=
  if hx : x ∈ S.accepted then kernel p a g x (S.fit x hx) else fun _ => 0

def Schedule.output (S : Schedule C p a g T N) : (Fin N → F) → ℝ :=
  blend S.accepted (mass p) S.draws

theorem Schedule.output_law [Nonempty I] (S : Schedule C p a g T N)
    (P : ∀ i, Price p (a i) (h i) (g i)) :
    Law S.output := by
  obtain ⟨j⟩ := ‹Nonempty I›
  refine blend_law (mass_nonneg (P j).p_nonneg) (lt_of_lt_of_le (by norm_num) S.prob) ?_
  intro x hx
  simp only [draws, dite_eq_left hx]
  exact kernel_law P x _

theorem Schedule.test (S : Schedule C p a g T N)
    (P : ∀ i, Price p (a i) (h i) (g i))
    (j : I) (v : Fin N → F → ℝ) (hv : ∀ i, Test p (a j) (v i))
    (choices : Finset (Finset C)) (hc : ∀ x ∈ S.accepted, S.kept x ∈ choices) :
    ∑ z, S.output z * ∏ i, v i (z i) ≤ 2 * choices.card * exp (-T j) := by
  have hh (b : Finset C) (i : C) (hi : i ∈ b) : Test p (a j) (read v b i) := by
    by_cases hu : b.card ≤ N
    · have hr : read v b i = v (firstSlot hu ⟨i,hi⟩) :=
        funext fun z => read_slot v hu ⟨i,hi⟩ z
      rw [hr]
      exact hv _
    · have hr : read v b i = fun _ => 0 := by funext z; simp [read,hu]
      rw [hr]
      exact ⟨fun _ => le_rfl, fun _ => zero_le_one, by simp⟩
  have hb := adaptive_payment (V:=read v) (d:=fun x => S.extras x j)
    (P j).p_nonneg (P j).p_sum (fun b _ i hi => (hh b i hi).pos)
    (fun b _ i hi => (hh b i hi).ok) hc (fun x hx => S.hit x hx j)
  unfold output
  rw [blend_test, div_le_iff₀ (lt_of_lt_of_le (by norm_num) S.prob)]
  refine le_trans (le_trans (sum_le_sum (s:=S.accepted) ?_) hb) ?_
  · intro x hx
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg (P j).p_nonneg x)
    simp only [draws, dite_eq_left hx]
    exact kernel_bound P j (S.fit x hx) x v hv
  · have h₀ : 0 ≤ 2 * (choices.card:ℝ) * exp (-T j) := by positivity
    linarith only [mul_le_mul_of_nonneg_left S.prob h₀]

end
end WeightBlocks.Pool
