import WordComponents.Refinement

/-! Uniform observations on finite sets. -/

noncomputable section
namespace WordComponents
open Real Finset MahlerCurves
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω] {p : Ω → ℝ}

def fair (_i : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

def info (X : Ω → α) := entropy fair X

theorem fair_pos (i : Ω) : 0 < fair i := by
  haveI : Nonempty Ω := ⟨i⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem fair_law [Nonempty Ω] : Law (fair (Ω := Ω)) := by
  refine ⟨fun i => (fair_pos i).le,?_⟩
  have hh : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp [fair,hh]

theorem info_nonneg [Nonempty Ω] (X : Ω → α) : 0 ≤ info X :=
  fair_law.entropy_nonneg _

theorem info_mono [Nonempty Ω] {X : Ω → α} {Y : Ω → β}
    (h : ∀ i j, Y i = Y j → X i = X j) : info X ≤ info Y :=
  fair_law.entropy_mono h

theorem info_equal [Nonempty Ω] {X : Ω → α} {Y : Ω → β}
    (h : ∀ i j, X i = X j ↔ Y i = Y j) : info X = info Y :=
  le_antisymm (info_mono fun i j => (h i j).mpr) (info_mono fun i j => (h i j).mp)

theorem info_pull [Fintype β] (e : Ω ≃ β) (X : β → α) : info (X ∘ e) = info X := by
  have hh : (fair (Ω := β)) ∘ e = fair := by
    ext i
    simp only [Function.comp_apply,fair,Fintype.card_congr e]
  unfold info
  rw [← entropy_pull fair X e,hh]

theorem info_both [Fintype β] [Nonempty Ω] [Nonempty β] (X : Ω → α) (Y : β → γ) :
    info (both X Y) = info X + info Y := by
  have hh : (fair (Ω := Ω × β)) = fun z => fair z.1 * fair z.2 := by
    ext z
    simp [fair,Fintype.card_prod,mul_comm]
  unfold info
  rw [hh]
  exact entropy_both fair_law fair_law X Y

theorem fair_single (i : Ω) : mass fair id i = fair i := by
  unfold mass
  have h : cell univ id i = {i} := by ext; simp
  rw [h, sum_singleton]

theorem full_info (S : Type*) [Fintype S] [Nonempty S] :
    info (id : S → S) = log (Fintype.card S) := by
  have hz : (Fintype.card S:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [info,entropy,id_eq,fair_single,fair,log_inv,neg_neg,sum_const,card_univ,
    nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hz,
    one_mul]

theorem info_sub [Nonempty Ω] (X : Ω → α) (Y : Ω → β) :
    info (join X Y) ≤ info X + info Y := by
  have hh := monotone_reveal fair_law fair_pos (fun _ => ()) X Y
    (by intros; rfl) (by intros; rfl)
  change info (join X Y) - info X ≤ info Y - info (fun _ : Ω => ()) at hh
  linarith [info_nonneg (fun _ : Ω => ())]

end WordComponents
