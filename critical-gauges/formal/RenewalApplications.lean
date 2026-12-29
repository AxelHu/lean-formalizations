import RenewalReturnLaw
import RenewalCollisions

/-! Exact criterion for a separator with arbitrary collisions inside
the induced alphabet. The loss estimates concern lists of actual
transformations, rather than lists of their original spellings. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

variable {A X Y : Type*}

theorem bijective_branch (f : A → X → X) (bij : ∀ i, Function.Bijective (f i))
    (u : List A) : Function.Bijective (branch f u) := by
  induction u with
  | nil => exact Function.bijective_id
  | cons i u ih => exact (bij i).comp ih

/-- For the ordinary alphabet the separator is the map B itself.
One can take b to be the identity and c to be B. -/
theorem bijective_run (f : A → X → X) (B : X → X) (bij : ∀ i, Function.Bijective (f i))
    (sep : Function.Bijective B) (u : List A) : Function.Bijective (run f id B u) :=
  (bijective_branch f bij u).comp sep

/-- A separator by itself is a valid return. In this specialization
the complete-return hypothesis is equivalent to invertibility of
all original letters, including B. -/
theorem bijective_run_iff (f : A → X → X) (B : X → X) :
    (∀ u, Function.Bijective (run f id B u)) ↔
      (∀ i, Function.Bijective (f i)) ∧ Function.Bijective B := by
  refine ⟨fun h => ?_,fun h => bijective_run f B h.1 h.2⟩
  have e : Function.Bijective B := h []
  refine ⟨fun i => ?_,e⟩
  have k : Function.Bijective (f i ∘ B) := h [i]
  constructor
  · intro x y a
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact congrArg B (k.injective a)
  intro x
  obtain ⟨u,hu⟩ := k.surjective x
  exact ⟨B u,hu⟩

theorem Merged.injective_actions {g : A → X → X} (bij : ∀ i, Function.Bijective (g i))
    (s : Merged g) : Function.Injective s.act := by
  obtain ⟨i,h⟩ := s.realized
  exact h ▸ (bij i).injective

namespace Blocks

variable [Finite A] (d : Blocks A) (f : A → X → X) (b : X → Y) (c : Y → X)

/-- Exact condition for attaining the entropy of the merged return
letter per unit of original time. -/
theorem raw_eq_iff (bij : ∀ u, Function.Bijective (run f b c u)) :
    rateBits d.raw (alphabet f b c) = d.chance * letterH (d.returns f b c) ↔
      FreeAtLengths (Merged.act (f := run f b c)) := by
  rw [d.raw_identity f b c bij,mul_right_inj' d.chance_pos.ne']
  exact free_rate_iff (d.return_finite f b c) (d.return_positive f b c)
    (Merged.injective_actions bij)

/-- The explicit charge is positive, and is paid once per return,
even when the witnessing relation has many letters. -/
theorem raw_loss (bij : ∀ u, Function.Bijective (run f b c u))
    {u v : List (Merged (run f b c))}
    (len : u.length = v.length) (eq : branch Merged.act u = branch Merged.act v)
    (ne : u ≠ v) :
    let L := d.returns f b c
    let δ := charge (probability L u) (probability L v)
    0 < δ ∧ rateBits d.raw (alphabet f b c) ≤ d.chance * (letterH L - δ) := by
  let L := d.returns f b c
  have pos := d.return_positive f b c
  refine ⟨charge_pos (probability_pos L pos u) (probability_pos L pos v),?_⟩
  rw [d.raw_identity f b c bij]
  apply mul_le_mul_of_nonneg_left _ d.chance_pos.le
  exact le_sub_comm.mp (collision_loss (d.return_finite f b c) pos
    (Merged.injective_actions bij) len eq ne)

/-- A quantitative estimate before taking limits. In a sample
of n successive returns, overlapping windows count as well. -/
theorem return_window (bij : ∀ u, Function.Bijective (run f b c u))
    {u v : List (Merged (run f b c))}
    (len : u.length = v.length) (eq : branch Merged.act u = branch Merged.act v)
    (ne : u ≠ v) (n : ℕ) :
    let L := d.returns f b c
    let δ := charge (probability L u) (probability L v)
    ((n+1-u.length : ℕ) : ℝ) * δ ≤ n * letterH L - positionBits L Merged.act n :=
  collision_window (d.return_finite f b c) (d.return_positive f b c)
    (Merged.injective_actions bij) len eq ne n

/-- Grouping any fixed positive number of successive return maps
cannot remove an existing discrepancy. -/
theorem raw_regroup (bij : ∀ u, Function.Bijective (run f b c u))
    {k : ℕ} (hk : 1 ≤ k) :
    let L := d.returns f b c
    d.chance * letterH L - rateBits d.raw (alphabet f b c) ≤
      d.chance * positionBits L Merged.act k - k * rateBits d.raw (alphabet f b c) := by
  have h := every_loss (d.return_finite f b c) (Merged.distinct _)
    (Merged.injective_actions bij) hk
  dsimp only
  rw [d.raw_identity f b c bij,← mul_sub,mul_left_comm (k:ℝ),← mul_sub]
  exact mul_le_mul_of_nonneg_left h d.chance_pos.le

/-- A single formulation for a finite alphabet of invertible maps
with an invertible separator. Both rates are actual limits. -/
theorem separator (B : X → X) (bij : ∀ i, Function.Bijective (f i))
    (sep : Function.Bijective B) :
    let L := d.returns f id B
    let g := alphabet f id B
    let h := rateBits d.raw g
    let r := rateBits L Merged.act
    FiniteLetters L ∧
    Tendsto (fun n => positionBits d.raw g n / n) atTop (𝓝 h) ∧
    Tendsto (fun j => positionBits L Merged.act j / j) atTop (𝓝 r) ∧
    h = d.chance * r ∧
    h ≤ d.chance * letterH L ∧
    (h = d.chance * letterH L ↔ FreeAtLengths (Merged.act (f := run f id B))) ∧
    ∀ u v : List (Merged (run f id B)), u.length = v.length →
      branch Merged.act u = branch Merged.act v → u ≠ v →
      let δ := charge (probability L u) (probability L v)
      0 < δ ∧ h ≤ d.chance * (letterH L - δ) := by
  have a := bijective_run f B bij sep
  exact ⟨d.return_finite f id B,rate_limit d.raw_finite _,d.return_limit f id B,
    d.raw_identity f id B a,d.raw_le f id B a,d.raw_eq_iff f id B a,
    fun _ _ => d.raw_loss f id B a⟩

end Blocks
end Renewal
end
