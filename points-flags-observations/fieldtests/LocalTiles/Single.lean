import LocalTiles.Representatives

/-! # When does one added position define a character? -/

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

section Single

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

/-- Add the one coordinate at (i,j) to the observed positions. -/
def add (J : Pattern d) (i j : Fin d) : Pattern d :=
  fun p q ↦ J p q ∨ (p = i ∧ q = j)

lemma agree_before (hx : CutRecovery.Lower X)
    (h : ∀ p < i, ∀ q, I p q ↔ J p q)
    (n : ℕ) (p q : Fin d) (hp : p < i) :
    sweep I X.val n p q = sweep J X.val n p q := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,adjust,adjust,Matrix.sub_apply,Matrix.sub_apply,blind_at,blind_at,
      h p hp q,above_equal hx (fun k hk ↦ ih k (hk.trans hp))]

lemma before (J : Pattern d) (i j : Fin d) (hx : CutRecovery.Lower X)
    (p q : Fin d) (hp : p < i) :
    correction (add J i j) X.val p q = correction J X.val p q := by
  exact agree_before hx (fun k hk _ ↦ by simp [add,hk.ne]) d p q hp

/-- The newly exposed coordinate is the negative of the old
right correction, regardless of the other coordinates chosen. -/
theorem added (hx : CutRecovery.Lower X) (hj : j < i) (hJ : ¬J i j) :
    project (add J i j) X.val i j = -correction J X.val i j := by
  have he := above_equal (i := i) (j := j) hx (fun p hp ↦ before J i j hx p j hp)
  have hu := (missing (add J i j) hx).2 hj (Or.inr ⟨rfl,rfl⟩)
  have hz := (chosen J hx).2 hj hJ
  rw [project] at hz ⊢
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,hz,hu] at he
  linarith only [he]

end Single

section Character

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

theorem at_new (ha : Admissible (add J i j)) (hj : j < i)
    (hA : Missing J A) (hB : Missing J B) :
    (A*B) i j = A i j + B i j := by
  have he (k : Fin d) (hi : k ≠ i) (hk : k ≠ j) : A i k * B k j = 0 := by
    rcases lt_or_gt_of_ne hi with h|h
    · rcases lt_or_gt_of_ne hk with h'|h'
      · rw [(below hB.1).1 _ _ h',mul_zero]
      by_cases hm : J i k
      · rw [hA.2 h hm,zero_mul]
      have hn : J k j := by
        by_contra hq
        exact ha h h' (by simp [add,hm,hk]) (by simp [add,hq,hi]) (Or.inr ⟨rfl,rfl⟩)
      rw [hB.2 h' hn,mul_zero]
    rw [(below hA.1).1 _ _ h,zero_mul]
  rw [Matrix.mul_apply,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hj.ne,mem_univ j⟩),
    sum_eq_zero (fun k hk ↦ he k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1),
    (below hA.1).2,(below hB.1).2,zero_add,mul_one,one_mul]

/-- The character relation for the revealed coordinate. -/
theorem character (ha : Admissible J) (hb : Admissible (add J i j))
    (hj : j < i) (hm : ¬J i j) (hx : CutRecovery.Lower X) (hy : Missing J Y.val) :
    project (add J i j) (X*Y).val i j = project (add J i j) X.val i j + Y.val i j := by
  have h := lower_mul hx (is_lower hy.1)
  rw [added h hj hm,added hx hj hm,translate ha hx hy,at_new hb hj hy (missing J h)]
  ring

end Character

section Obstruction

open ChartMove
open Finset
variable {d : ℕ} {A B T V W : Mat d} {X Y Z U : Frame d}
    {i j k : Fin d} {n : ℕ}

variable {J I : Pattern d}

open Matrix

lemma hidden_shear (hj : j < i) (hJ : ¬J i j) : Missing J (shear hj 1).val := by
  refine ⟨up_lower (integral_shear hj 1).lower,?_⟩
  intro p q h h'
  change transvection i j ((1:ℤ):ℝ) p q = (0:ℝ)
  rw [transvection,Matrix.add_apply,Matrix.one_apply_ne h.ne',Matrix.single_apply_of_ne,zero_add]
  rintro ⟨rfl,rfl⟩
  exact hJ h'

lemma shear_entry (hi : k < i) (hj : j < k) :
    ((shear hi 1)*(shear hj 1)).val i j ≠
      (shear hi 1).val i j + (shear hj 1).val i j := by
  let Y := shear hj 1
  have ht : ((shear hi 1)*Y).val i j = Y.val i j + ((1:ℤ):ℝ) * Y.val k j :=
    transvection_mul_apply_same _ _ _ _ _
  have hu : (shear hi 1).val i j = 0 := by
    change transvection i k ((1:ℤ):ℝ) i j = 0
    rw [transvection,Matrix.add_apply,Matrix.one_apply_ne (hj.trans hi).ne',
      Matrix.single_apply_of_ne,zero_add]
    exact fun h ↦ hj.ne h.2.symm
  have hv : Y.val k j = 1 := by
    change transvection k j ((1:ℤ):ℝ) k j = 1
    rw [transvection,Matrix.add_apply,Matrix.one_apply_ne hj.ne',Matrix.single_apply_same]
    norm_num
  change ((shear hi 1)*Y).val i j ≠ (shear hi 1).val i j + Y.val i j
  rw [ht,hu,hv]
  norm_num

/-- An arbitrary function satisfying this translation rule forces
admissibility. No measurability or regularity enters the converse. -/
theorem forced_add (ha : Admissible J) (f : Frame d → ℝ)
    (hf : ∀ X Y : Frame d, CutRecovery.Lower X → Missing J Y.val →
      f (X*Y) = f X + Y.val i j) :
    Admissible (add J i j) := by
  have ho : CutRecovery.Lower (1 : Frame d) := is_lower (missing_one J).1
  have hp (Z : Frame d) (hz : Missing J Z.val) :
      f Z = f 1 + Z.val i j := by simpa only [one_mul] using hf 1 Z ho hz
  intro p k q hk hq hu hv h
  have h₁ : ¬J p k := fun a ↦ hu (Or.inl a)
  have h₂ : ¬J k q := fun a ↦ hv (Or.inl a)
  rcases h with h|⟨rfl,rfl⟩
  · exact ha hk hq h₁ h₂ h
  let X := shear hk 1
  let Y := shear hq 1
  have hx : Missing J X.val := hidden_shear hk h₁
  have hy : Missing J Y.val := hidden_shear hq h₂
  apply shear_entry hk hq
  have ht := hf X Y (is_lower hx.1) hy
  rw [hp _ (Missing.mul ha hx hy),hp _ hx,add_assoc] at ht
  exact add_left_cancel ht

theorem character_iff (ha : Admissible J) (hj : j < i) (hm : ¬J i j) :
    (∃ f : Frame d → ℝ, ∀ X Y : Frame d, CutRecovery.Lower X → Missing J Y.val →
      f (X*Y) = f X + Y.val i j) ↔ Admissible (add J i j) := by
  constructor
  · rintro ⟨f,hf⟩
    exact forced_add ha f hf
  exact fun hb ↦ ⟨fun X ↦ project (add J i j) X.val i j,fun _ _ hx hy ↦
    character ha hb hj hm hx hy⟩

end Obstruction

end LocalTiles
end
