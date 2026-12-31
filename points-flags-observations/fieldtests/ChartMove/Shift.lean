import ChartMove.Bounds

/-! # A small change of coordinate frame -/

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

section Relative

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

structure Balanced (X : Frame d) (c : ℝ) : Prop where
  val : ‖X.val‖ ≤ c
  inv : ‖X.inv‖ ≤ c

structure Close (X : Frame d) (ε : ℝ) : Prop where
  val : ‖X.val-1‖ ≤ ε
  inv : ‖X.inv-1‖ ≤ ε

lemma Balanced.swap (h : Balanced X c) : Balanced X⁻¹ c := ⟨h.inv,h.val⟩

lemma Close.swap (h : Close X ε) : Close X⁻¹ ε := ⟨h.inv,h.val⟩

lemma Close.bound (h : Close X ε) : Balanced X (1+ε) := by
  have aux (A : Mat d) (ha : ‖A-1‖ ≤ ε) : ‖A‖ ≤ 1+ε := calc
    ‖A‖ = ‖1+(A-1)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (one_bound _) ha)
  exact ⟨aux _ h.val,aux _ h.inv⟩

lemma Close.cap (h : Close P ε) (hu : Typical.Upper P.val) : Cap P (1+ε) := by
  have he : 0 ≤ 1+ε := add_nonneg zero_le_one ((norm_nonneg _).trans h.val)
  exact ⟨hu,upper_inv hu,(small_iff he).mp h.bound.val,(small_iff he).mp h.bound.inv⟩

lemma conjugate (hx : Balanced X c) (hg : ‖g.val-1‖ ≤ δ) :
    ‖(X⁻¹ * g * X).val - 1‖ ≤ factor d c * δ := by
  have hc := (norm_nonneg _).trans hx.val
  have he : 0 ≤ δ := (norm_nonneg _).trans hg
  have e : (X⁻¹ * g * X).val - 1 = X.inv * (g.val-1) * X.val := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,X.inv_val]
    rfl
  rw [e]
  refine (triple _ _ _).trans (le_trans ?_ (le_of_eq
    (show (d:ℝ)^2*c*δ*c = factor d c * δ by unfold FlagTiles.factor;ring)))
  gcongr
  · exact hx.inv
  · exact hx.val

lemma relative (hx : Balanced X c) (hg : Close g δ) :
    Close (X⁻¹*g*X) (factor d c * δ) := by
  refine ⟨conjugate hx hg.val,?_⟩
  change ‖((X⁻¹*g*X)⁻¹).val-1‖ ≤ _
  rw [show (X⁻¹*g*X)⁻¹ = X⁻¹*g⁻¹*X by simp [mul_assoc]]
  exact conjugate hx hg.swap.val

end Relative

section Shift

variable {d : ℕ} {X Y P Q g W Z : Frame d} {A B C : Mat d}
    {a b c δ ε : ℝ} {i j k : Fin d}

open Finset

theorem Split.control (h : Split W Z P) (hw : Close W ε) (he : (d:ℝ)*ε < 1) :
    Close P (radius d ε) ∧ Close Z (radius d ε) := by
  have h₁ := h.forward hw.val he
  have h₂ := h.backward hw.inv he
  exact ⟨⟨h₂.1,h₁.1⟩,h₁.2,h₂.2⟩

lemma shifted (hx : CutRecovery.Lower X) (h : Split (X⁻¹*g*X) Z P) :
    Split (g*X) (X*Z) P := by
  refine ⟨lower_mul hx h.lower,h.upper,?_⟩
  rw [mul_assoc,← h.product,← mul_assoc,mul_inv_cancel_left]

theorem move (hx : CutRecovery.Lower X) (hw : Close (X⁻¹*g*X) ε)
    (he : (d:ℝ)*ε < 1) :
    ∃ Y P, Split (g*X) Y P ∧ Close P (radius d ε) ∧ Close (X⁻¹*Y) (radius d ε) := by
  have ht : (d:ℝ)*‖(X⁻¹*g*X).val-1‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw.val (Nat.cast_nonneg _)) he
  obtain ⟨Z,P,hs⟩ := near_split ht
  obtain ⟨hp,hz⟩ := hs.control hw he
  exact ⟨X*Z,P,shifted hx hs,hp,by rw [inv_mul_cancel_left];exact hz⟩

theorem change_exists (hx : CutRecovery.Lower X) (hb : Balanced X c) (hg : Close g δ)
    (he : (d:ℝ)*(FlagTiles.factor d c*δ) < 1) :
    ∃ Y P, Split (g*X) Y P ∧ Close P (radius d (FlagTiles.factor d c*δ)) ∧
      Close (X⁻¹*Y) (radius d (FlagTiles.factor d c*δ)) :=
  move hx (relative hb hg) he

theorem change_bound (hx : CutRecovery.Lower X) (hb : Balanced X c) (hg : Close g δ)
    (he : (d:ℝ)*(FlagTiles.factor d c*δ) < 1)
    (hs : Split (g*X) Y P) :
    Close P (radius d (FlagTiles.factor d c*δ)) ∧
      Close (X⁻¹*Y) (radius d (FlagTiles.factor d c*δ)) := by
  obtain ⟨L,U,hl,ha⟩ := change_exists hx hb hg he
  obtain ⟨rfl,rfl⟩ := hs.unique_factors hl
  exact ha

end Shift

end ChartMove
end
