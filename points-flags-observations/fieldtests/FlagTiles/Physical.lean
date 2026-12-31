import FlagTiles.Frames
import FlagTiles.Counts

/-! # Joint action of a triangular word and chart change -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Scales

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

def stack (r t : Block d) : Block d := fun i ↦ unitEntry (r i) * unitEntry (t i)

lemma stack_at (r t : Block d) (i : Fin d) :
    unitEntry (stack r t i) = unitEntry (r i) * unitEntry (t i) := by
  have h : stack r t i ≠ 0 := mul_ne_zero (nz _) (nz _)
  exact if_neg h

theorem root_stack (r t : Block d) (i j : Fin d) :
    root (stack r t) i j = root r i j * root t i j := by
  rw [root,stack_at,stack_at,mul_inv_rev,root,root]
  ring

lemma turn_stack (r t : Block d) (X : Frame d) :
    turn r (turn t X) = turn (stack r t) X := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  change (turn r (turn t X)).val i j = (turn (stack r t) X).val i j
  rw [turn_entry,turn_entry,turn_entry,root_stack,mul_assoc]

lemma scale_stack (r t : Block d) (X : Frame d) :
    scale t (scale r X) = scale (stack r t) X := by
  conv_rhs => rw [← turn_scale r X,← turn_scale t (scale r X),turn_stack,scale_turn]

lemma change_widths (hx : CutRecovery.Lower X) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hg : Gap s t H) (hb : Bound (scale s X) C) : Bound (scale t X) (1+H*C) := by
  have h := squeeze hg (scale_lower s hx) hb hh hc
  rw [turn_scale] at h
  exact h.bound

end Scales

section Through

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}
variable {g F G : Frame d}

def Carries (K : Frame d) (r : Block d) (g X F : Frame d) (C : ℝ) :=
  ∃ U : Frame d, Join X K U r ∧ Overlap g F U C

lemma Carries.initial (h : Carries K r g X F C) : CutRecovery.Lower X :=
  h.elim fun _ h' ↦ output_lower h'.1

lemma Carries.localChart (h : Carries K r g X F C) : CutRecovery.Lower F :=
  h.elim fun _ h' ↦ h'.2.first

lemma alignment (hx : Join X K U r) (hy : Join Y K V r) (t : Block d) :
    scale t (U⁻¹ * V) = scale (stack r t) (X⁻¹ * Y) := by
  rw [relative hx hy,scale_stack]

theorem to_output (hx : Carries K r g X F C) (hy : Carries K r g Y G C)
    (h : mesh t F = mesh t G) (hg : Gap (stack r t) s H) (hs : Shrinks t)
    (hc : 0 ≤ C) (hh : 0 ≤ H) :
    Bound ((scale s X)⁻¹ * scale s Y) (1+H*(factor d C * diameter d)) := by
  have hl := lower_mul (lower_inv hx.initial) hy.initial
  obtain ⟨U,hu,ha⟩ := hx
  obtain ⟨V,hv,hb⟩ := hy
  have hd := same (scale_lower t ha.first) (scale_lower t hb.first) h
  rw [scale_relative] at hd ⊢
  have hf := overlap hs ha hb hc (diameter_nn d) hd
  rw [alignment hu hv] at hf
  exact change_widths hl (mul_nonneg (factor_nn _ _) (diameter_nn _)) hh hg hf

theorem from_output (hx : Carries K r g X F C) (hy : Carries K r g Y G C)
    (h : mesh s X = mesh s Y) (hg : Gap s (stack r t) H) (hs : Shrinks t)
    (hc : 0 ≤ C) (hh : 0 ≤ H) :
    Bound ((scale t F)⁻¹ * scale t G) (factor d C * (1+H*diameter d)) := by
  have he := (changes hx.initial hy.initial h hg hh).bound
  obtain ⟨U,hu,ha⟩ := hx
  obtain ⟨V,hv,hb⟩ := hy
  rw [scale_relative,← alignment hu hv] at he
  rw [scale_relative]
  exact overlap hs ha.reverse hb.reverse hc
    (add_nonneg zero_le_one (mul_nonneg hh (diameter_nn _))) he

end Through

end FlagTiles
end
