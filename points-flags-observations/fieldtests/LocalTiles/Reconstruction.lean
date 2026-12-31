import LocalTiles.Single

/-! # Reconstructing the enlarged section from a scalar -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Refine

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

lemma Missing.restrict (h : Missing I A) (hi : ∀ p q, J p q → I p q) :
    Missing J A := ⟨h.1,fun ⦃_ _⦄ hij hJ ↦ h.2 hij (hi _ _ hJ)⟩

theorem same_refinement (ha : Admissible J) (hb : Admissible (add J i j))
    (hj : j < i) (hm : ¬J i j) (hx : CutRecovery.Lower X)
    (hy : CutRecovery.Lower Y) :
    project (add J i j) X.val = project (add J i j) Y.val ↔
      project J X.val = project J Y.val ∧
      project (add J i j) X.val i j = project (add J i j) Y.val i j := by
  constructor
  · intro h
    have h₀ := (same_coset hb hx hy).mp h
    exact ⟨(same_coset ha hx hy).mpr (h₀.restrict fun _ _ h' ↦ Or.inl h'),by rw [h]⟩
  rintro ⟨h,he⟩
  have h₀ := (same_coset ha hx hy).mp h
  have h₁ := character ha hb hj hm hx h₀
  rw [mul_inv_cancel_left,he] at h₁
  have h₂ : (X⁻¹ * Y).val i j = 0 := by linarith only [h₁]
  refine (same_coset hb hx hy).mpr ⟨h₀.1,?_⟩
  intro p q hpq hr
  rcases hr with h'|⟨rfl,rfl⟩
  · exact h₀.2 hpq h'
  exact h₂

lemma Missing.turn (s : Block d) (h : Missing J X.val) :
    Missing J (Triangles.turn s X).val := by
  refine ⟨up_lower (turn_lower _ (is_lower h.1)),?_⟩
  intro i j hij hj
  rw [turn_entry,h.2 hij hj,mul_zero]

lemma Chosen.turn (s : Block d) (h : Chosen J X.val) :
    Chosen J (Triangles.turn s X).val := by
  refine ⟨up_lower (turn_lower _ (is_lower h.1)),?_⟩
  intro i j hij hj
  rw [turn_entry,h.2 hij hj,mul_zero]

theorem scales (J : Pattern d) (hx : CutRecovery.Lower X)
    (s : Block d) (i j : Fin d) :
    project J (turn s X).val i j = root s i j * project J X.val i j := by
  have hh := missing J hx
  obtain ⟨V,hv⟩ := unit_lower hh.1
  have h₀ : Missing J V.val := hv.symm ▸ hh
  have h₁ : Chosen J (X * V).val := by rw [Units.val_mul,hv]; exact chosen J hx
  have h₂ := h₁.turn s
  rw [turn_times,Units.val_mul] at h₂
  have ht := unique_correction (turn_lower s hx) (h₀.turn s) h₂
  rw [project,ht,← Units.val_mul,← turn_times,turn_entry,Units.val_mul,hv]
  rfl

end Refine

section Inverse

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

open Matrix

lemma chosen_id (h : Chosen J A) : project J A = A := by
  obtain ⟨X,rfl⟩ := unit_lower h.1
  have he := unique_correction (is_lower h.1) (missing_one J)
    (show Chosen J (X.val * 1) by rw [Matrix.mul_one]; exact h)
  rw [project,he,Matrix.mul_one]

def step (h : j < i) (z : ℝ) : Frame d where
  val := transvection i j z
  inv := transvection i j (-z)
  val_inv := by rw [transvection_mul_transvection_same i j h.ne',add_neg_cancel,transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same i j h.ne',neg_add_cancel,transvection_zero]

lemma step_is_missing (h : j < i) (hm : ¬J i j) (z : ℝ) :
    Missing J (step h z).val := by
  have hp := FlagTiles.below h z
  have hn := FlagTiles.below h (-z)
  have hl : CutRecovery.Lower (step h z) := ⟨hp.1,hn.1,hp.2,hn.2⟩
  refine ⟨up_lower hl,?_⟩
  intro p q hpq hJ
  change transvection i j z p q = 0
  rw [transvection,Matrix.add_apply,Matrix.one_apply_ne hpq.ne',Matrix.single_apply_of_ne,zero_add]
  rintro ⟨rfl,rfl⟩
  exact hm hJ

lemma step_at (h : j < i) (z : ℝ) : (step h z).val i j = z := by
  change transvection i j z i j = z
  rw [transvection,Matrix.add_apply,Matrix.one_apply_ne h.ne',Matrix.single_apply_same,zero_add]

def refineMatrix (J : Pattern d) (i j : Fin d) (T : Mat d) (z : ℝ) :=
  project (add J i j) (T * transvection i j z)

/-- A polynomial reconstruction formula from the old section and
one scalar, valid on the entire affine chart. -/
theorem scalar_inverse (ha : Admissible J) (hb : Admissible (add J i j))
    (hj : j < i) (hm : ¬J i j) (hx : CutRecovery.Lower X) :
    project (add J i j) X.val = refineMatrix J i j
      (project J X.val) (project (add J i j) X.val i j) := by
  let z := project (add J i j) X.val i j
  let V := step hj z
  have hv : Missing J V.val := step_is_missing hj hm z
  have h := chosen J hx
  obtain ⟨Y,hy⟩ := unit_lower h.1
  have hy' : Chosen J Y.val := by rw [hy]; exact h
  have yl := is_lower hy'.1
  have hz : Chosen (add J i j) Y.val :=
    ⟨hy'.1,fun ⦃_ _⦄ hl hm' ↦ hy'.2 hl (fun hu ↦ hm' (Or.inl hu))⟩
  have he : project (add J i j) X.val = project (add J i j) (Y*V).val := by
    apply (same_refinement ha hb hj hm hx (lower_mul yl (is_lower hv.1))).mpr
    constructor
    · rw [invariant ha yl hv,chosen_id hy',hy]
    rw [character ha hb hj hm yl hv,chosen_id hz,hy'.2 hj hm,zero_add]
    exact (step_at hj z).symm
  rw [Units.val_mul,hy] at he
  exact he

end Inverse

end LocalTiles
end
