import LocalTiles.Pattern

/-! # Cosets in the lower unitriangular group -/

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

section Selected

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

lemma up_mul (ha : up d A = 1) (hb : up d B = 1) : up d (A*B) = 1 := by
  obtain ⟨X,rfl⟩ := unit_lower ha
  obtain ⟨Y,rfl⟩ := unit_lower hb
  exact up_lower (lower_mul (is_lower (X := X) ha) (is_lower (X := Y) hb))

lemma entry_eq (h : j < i) (hJ : ¬J i j) (A T : Mat d) :
    adjust J A T i j = T i j - (A*T) i j := by
  rw [adjust,Matrix.sub_apply,Matrix.one_apply_ne h.ne',blind_at,if_pos ⟨h,hJ⟩,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]
  ring

theorem chosen (J : Pattern d) (hx : CutRecovery.Lower X) : Chosen J (project J X.val) := by
  refine ⟨up_mul (up_lower hx) (missing J hx).1,?_⟩
  intro i j hj hJ
  have he := entry_eq hj hJ X.val (correction J X.val)
  rw [fixed J hx] at he
  exact (sub_eq_self.mp he.symm)

lemma agrees (h : up d A = 1) (i j : Fin d) (hij : i ≤ j) :
    A i j = (1 : Mat d) i j := by
  have h' := congrArg (fun M : Mat d ↦ M i j) h
  simpa only [up_at,if_pos hij] using h'

lemma forced (h : Missing J T) (hs : Chosen J (A*T)) : adjust J A T = T := by
  ext i j
  rcases lt_or_ge j i with ij|ij
  · by_cases hj : J i j
    · rw [adjust,Matrix.sub_apply,blind_at,if_neg (fun he ↦ he.2 hj),
        sub_zero,Matrix.one_apply_ne ij.ne',h.2 ij hj]
    rw [entry_eq ij hj,hs.2 ij hj,sub_zero]
  exact (agrees (adjust_missing J A T).1 i j ij).trans (agrees h.1 i j ij).symm

theorem unique_correction (hx : CutRecovery.Lower X)
    (h : Missing J T) (hs : Chosen J (X.val*T)) : correction J X.val = T :=
  fixed_unique hx (forced h hs)

lemma both_one (h : Missing J A) (hs : Chosen J A) : A = 1 := by
  ext i j
  rcases le_or_gt i j with he|he
  · exact agrees h.1 _ _ he
  rw [Matrix.one_apply_ne he.ne']
  by_cases hj : J i j
  · exact h.2 he hj
  exact hs.2 he hj

end Selected

section Subgroup

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

lemma missing_one (J : Pattern d) : Missing J 1 := by
  refine ⟨up_lower (X := (1 : Frame d)) ?_,fun _ _ hj _ ↦ Matrix.one_apply_ne hj.ne'⟩
  constructor <;> simp [Matrix.one_apply] <;> exact fun _ _ hij ↦ hij.ne

lemma Missing.mul (ha : Admissible J) (hx : Missing J A) (hy : Missing J B) :
    Missing J (A*B) := by
  refine ⟨up_mul hx.1 hy.1,?_⟩
  intro i j hj hJ
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  rcases lt_trichotomy k i with hi|hi|hi
  · rcases lt_trichotomy k j with hk|hk|hk
    · rw [(below hy.1).1 _ _ hk,mul_zero]
    · subst k
      rw [hx.2 hj hJ,zero_mul]
    by_cases hm : J i k
    · rw [hx.2 hi hm,zero_mul]
    have hn : J k j := by
      by_contra h
      exact ha hi hk hm h hJ
    rw [hy.2 hk hn,mul_zero]
  · subst k
    rw [hy.2 hj hJ,mul_zero]
  rw [(below hx.1).1 _ _ hi,zero_mul]

lemma project_identity (ha : Admissible J) (hx : Missing J X.val) :
    project J X.val = 1 :=
  both_one (Missing.mul ha hx (missing J (is_lower hx.1))) (chosen J (is_lower hx.1))

/-- Product closure and the existence of the right correction already
give closure under inversion. -/
lemma Missing.inv (ha : Admissible J) (hx : Missing J X.val) : Missing J X.inv := by
  have he := project_identity ha hx
  unfold project at he
  have h₀ : X.inv = correction J X.val := by
    calc
      X.inv = X.inv * (X.val * correction J X.val) := by rw [he,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,X.inv_val,Matrix.one_mul]
  rw [h₀]
  exact missing J (is_lower hx.1)

end Subgroup

section Cosets

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

lemma translate (ha : Admissible J) (hx : CutRecovery.Lower X) (hy : Missing J Y.val) :
    correction J X.val = Y.val * correction J (X*Y).val := by
  have h := lower_mul hx (is_lower hy.1)
  refine unique_correction hx (Missing.mul ha hy (missing J h)) ?_
  rw [← Matrix.mul_assoc,← Units.val_mul]
  exact chosen J h

theorem invariant (ha : Admissible J) (hx : CutRecovery.Lower X) (hy : Missing J Y.val) :
    project J (X*Y).val = project J X.val := by
  unfold project
  rw [translate ha hx hy,← Matrix.mul_assoc,Units.val_mul]

lemma factorization (ha : Admissible J) (hx : CutRecovery.Lower X) :
    ∃ U : Frame d, Missing J U.val ∧ X.val = project J X.val * U.val := by
  have h := missing J hx
  obtain ⟨T,ht⟩ := unit_lower h.1
  have hb : Missing J T.val := by rw [ht]; exact h
  exact ⟨T⁻¹,Missing.inv ha hb,by
    rw [project,← ht,Matrix.mul_assoc]
    change X.val = X.val * (T.val * T.inv)
    rw [T.val_inv,Matrix.mul_one]⟩

theorem representative (ha : Admissible J) (hx : CutRecovery.Lower X) :
    ∃! A : Mat d, Chosen J A ∧ ∃ U : Frame d, Missing J U.val ∧ X.val = A * U.val := by
  refine ⟨project J X.val,⟨chosen J hx,factorization ha hx⟩,?_⟩
  rintro A ⟨hs,U,hu,he⟩
  have hu' := Missing.inv ha hu
  have hi : X.val * U.inv = A := by rw [he,Matrix.mul_assoc,U.val_inv,Matrix.mul_one]
  have hp : Chosen J (X.val * U.inv) := by rw [hi]; exact hs
  rw [project,unique_correction hx hu' hp,hi]

theorem same_coset (ha : Admissible J) (hx : CutRecovery.Lower X)
    (hy : CutRecovery.Lower Y) :
    project J X.val = project J Y.val ↔ Missing J (X⁻¹ * Y).val := by
  constructor
  · intro he
    obtain ⟨U,hu,hu'⟩ := factorization ha hx
    obtain ⟨V,hv,hv'⟩ := factorization ha hy
    have hh : project J X.val = X.val * U.inv := by
      conv_rhs => lhs; rw [hu']
      rw [Matrix.mul_assoc,U.val_inv,Matrix.mul_one]
    rw [← he,hh] at hv'
    rw [Units.val_mul,hv',← Matrix.mul_assoc,← Matrix.mul_assoc]
    change Missing J (X.inv * X.val * U.inv * V.val)
    rw [X.inv_val, Matrix.one_mul]
    exact Missing.mul ha (Missing.inv ha hu) hv
  intro h
  simpa only [mul_inv_cancel_left] using (invariant ha hx h).symm

end Cosets

end LocalTiles
end
