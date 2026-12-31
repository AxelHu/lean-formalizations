import ChartMove.Shift

/-! # Uniform error at two physical endpoints in anisotropic coordinates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace ChartMove
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles
open scoped Matrix.Norms.Elementwise

section Normalized

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s : Block d} {U V : Frame d}

lemma scaled_close (hs : Shrinks s) (hu : Typical.Upper P.val)
    (hp : Close P ε) : Close (scale s P) ε := by
  have he := (norm_nonneg _).trans hp.val
  refine ⟨(near_iff he).mpr (upper_near hs hu ((near_iff he).mp hp.val)),?_⟩
  change ‖((scale s P)⁻¹).val - 1‖ ≤ ε
  rw [show (scale s P)⁻¹ = scale s P⁻¹ by simp [FlagTiles.scale,mul_assoc]]
  exact (near_iff he).mpr (upper_near hs (upper_inv hu) ((near_iff he).mp hp.swap.val))

lemma both_sides (h : ‖A - 1‖ ≤ ε) (h' : ‖B - 1‖ ≤ ε)
    (hc : ‖C‖ ≤ c) (he : ε ≤ 1) :
    ‖A * C * B - C‖ ≤ ((2*(d:ℝ)^2+d)*c)*ε := by
  have he' : 0 ≤ ε := (norm_nonneg _).trans h
  have hc' : 0 ≤ c := (norm_nonneg _).trans hc
  have hb : ‖B‖ ≤ 2 := by
    have hh := (norm_sub_norm_le B 1).trans h'
    linarith only [hh,one_bound d,he]
  have e : A * C * B - C = (A-1)*C*B + C*(B-1) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  rw [e]
  have ha : ‖(A-1)*C*B‖ ≤ (d:ℝ)^2*ε*c*2 := by
    exact (triple _ _ _).trans (by gcongr)
  have hb' : ‖C*(B-1)‖ ≤ (d:ℝ)*c*ε :=
    (product _ _).trans (by gcongr)
  exact (norm_add_le _ _).trans ((add_le_add ha hb').trans_eq (by ring))

theorem normalized (hs : Shrinks s) (hx : Split (g*X) U P)
    (hy : Split (g*Y) V Q) (hp : Close P ε) (hq : Close Q ε)
    (hc : ‖(scale s (X⁻¹*Y)).val‖ ≤ c) (he : ε ≤ 1) :
    ‖(scale s (U⁻¹*V)).val - (scale s (X⁻¹*Y)).val‖ ≤ ((2*(d:ℝ)^2+d)*c)*ε := by
  rw [change_scaled s hx.product hy.product]
  exact both_sides (scaled_close hs hx.upper hp).val
    (scaled_close hs (upper_inv hy.upper) hq.swap).val hc he

end Normalized

section Freeze

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset
variable {s : Block d} {U V : Frame d}

theorem freeze (hs : Shrinks s) (hx : CutRecovery.Lower X) (hy : CutRecovery.Lower Y)
    (bx : Balanced X b) (by' : Balanced Y b) (hg : Close g δ)
    (he : (d:ℝ)*(FlagTiles.factor d b*δ) ≤ 1/2)
    (h : ‖(scale s (X⁻¹*Y)).val‖ ≤ c) :
    ∃ U V P Q, Split (g*X) U P ∧ Split (g*Y) V Q ∧
      ‖(scale s (U⁻¹*V)).val - (scale s (X⁻¹*Y)).val‖ ≤
        ((2*(d:ℝ)^2+d)*c) * (2*d*(FlagTiles.factor d b*δ)) := by
  have ht : (d:ℝ)*(FlagTiles.factor d b*δ) < 1 := by linarith
  obtain ⟨U,P,ha,hp,_⟩ := change_exists hx bx hg ht
  obtain ⟨V,Q,hb,hq,_⟩ := change_exists hy by' hg ht
  have hr := radius_small (mul_nonneg (factor_nn d b) ((norm_nonneg _).trans hg.val)) he
  have hc := (norm_nonneg _).trans h
  exact ⟨U,V,P,Q,ha,hb,(normalized hs ha hb hp hq h hr.2).trans
    (mul_le_mul_of_nonneg_left hr.1 (by positivity))⟩

/-- Any preassigned chart representatives must be the ones in the
existence theorem, since each factorization is unique. -/
theorem freeze_fixed (hs : Shrinks s) (hx : CutRecovery.Lower X) (hy : CutRecovery.Lower Y)
    (bx : Balanced X b) (by' : Balanced Y b) (hg : Close g δ)
    (he : (d:ℝ)*(FlagTiles.factor d b*δ) ≤ 1/2)
    (h : ‖(scale s (X⁻¹*Y)).val‖ ≤ c) (hu : Split (g*X) U P) (hv : Split (g*Y) V Q) :
    ‖(scale s (U⁻¹*V)).val - (scale s (X⁻¹*Y)).val‖ ≤
        ((2*(d:ℝ)^2+d)*c) * (2*d*(FlagTiles.factor d b*δ)) := by
  obtain ⟨U',V',P',Q',ha,hb,hc⟩ := freeze hs hx hy bx by' hg he h
  rw [(hu.unique_factors ha).1,(hv.unique_factors hb).1]
  exact hc

end Freeze

end ChartMove
end
