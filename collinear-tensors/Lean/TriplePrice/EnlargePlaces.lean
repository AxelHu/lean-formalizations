module
public import TriplePrice.BlockFromFlags

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


variable {K T : Type*} [Field K] [Fintype T] {γ : A → Γ}

/-- Vectors in the real degree space have already been normalized by b.n.
Use unnormalized prices and log norms when testing one block. The admissible
finite sets can depend on that block. -/
def Tested (K : Type*) [Field K] (D : ℝ) (H : Block γ → ℝ) (P : V → Scale → Block γ → ℝ)
    (σ : T → ℝ) (q : T → A → ℝ) (w : V → ℝ) :=
  ∀ b : Block γ, ∃ F : Finset V, ∀ S : Finset V, F ⊆ S → ∀ t : V → Scale,
    Inputs K D (b.n * H b) (fun v : S => b.n * P v (t v) b) (fun v : S => t v)
      (fun τ => b.n * arch (q τ) b) (fun v : S => w v) σ

theorem ordinary {D : ℝ} {H : Block γ → ℝ} {P : V → Scale → Block γ → ℝ}
    {σ : T → ℝ} {q : T → A → ℝ} {w : V → ℝ} {m : V → A → ℝ} {bad : Finset V}
    (hD : 0 < D) (hw : ∀ v, 0 < w v) (hσ : ∀ τ, 0 ≤ σ τ) (hσ₁ : ∑ τ, σ τ = 1)
    (hz : ∀ v ∉ bad, ∀ a, m v a = 0)
    (hp : ∀ v (t : Scale) b, P v t b ≤ H b + t.val * blockContent (m v) b)
    (ht : Tested K D H P σ q w) :
    Ordinary D H P σ q w m bad := by
  classical
  intro b S hs t
  obtain ⟨F,hF⟩ := ht b
  let S' := F ∪ S
  have hsub : S ⊆ S' := subset_union_right
  have htop := compare_block hD (fun v : S' => (hw v).le) hσ hσ₁
    (hF S' subset_union_left t)

  have hn : (0 : ℝ) < b.n := by exact_mod_cast b.pos
  let d := fun v => w v / (t v).val * (H b - P v (t v) b)
  have hleft : ∑ v : S', w v / (t v).val * ((b.n : ℝ) * H b - b.n * P v (t v) b) =
      b.n * ∑ v ∈ S', d v := by
    rw [← sum_coe_sort S' d, mul_sum]
    apply sum_congr rfl
    intro v _
    unfold d
    ring
  have hright : ∑ τ, σ τ * ((b.n : ℝ) * arch (q τ) b) - b.n * H b / (2*D) =
      b.n * (height σ q b - H b / (2*D)) := by
    rw [height, mul_sub, mul_sum, ← mul_div_assoc]
    exact congrArg (fun z => z - b.n * H b / (2*D))
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hm : ∑ v ∈ S', d v ≤ height σ q b - H b / (2*D) := by
    apply le_of_mul_le_mul_left _ hn
    rw [← hleft, ← hright]
    exact htop
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
    mul_nonneg (hw v).le (div_nonneg (sub_nonneg.mpr (hp v (t v) b)) (t v).property.le))) ?_
  have hf : finiteHeight bad w m b = finiteHeight S' w m b := by
    unfold finiteHeight
    exact sum_subset (hs.trans hsub) fun v _ hv => by rw [empty_content _ (hz v hv), mul_zero]
  have hi (v) : w v * penalty H P m t b v = d v + w v * blockContent (m v) b := by
    unfold d
    rw [penalty, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (t v).property.ne',
      add_mul, div_mul_cancel₀ _ (t v).property.ne']
    ring
  rw [hf, finiteHeight]
  simp only [hi,sum_add_distrib]
  linarith only [hm]

end TriplePrice.Mean
