import FieldTrials.Register

/-! # The physical cell and the moving absolute cell -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Switching

variable {d n : ℕ} {H η σ τ χ ε β : ℝ}

def fixedCharge (d n : ℕ) := log n + LocalTiles.firstCost d

lemma reverse_rate (d : ℕ) (h : 0 ≤ H) :
    absCost d (exp H) 2 ≤ LocalTiles.firstCost d + 2*(d:ℝ)^2*H := by
  let R := FlagTiles.factor d 1*(1+2*FlagTiles.diameter d)
  have hr : 0 ≤ R := mul_nonneg (factor_nn _ _) (add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (diameter_nn _)))
  have he : 1 ≤ exp (2*H) := one_le_exp (by positivity)
  have hf : FlagTiles.factor d (exp H) = FlagTiles.factor d 1 * exp (2*H) := by
    unfold FlagTiles.factor
    rw [two_mul H,exp_add]
    ring
  have hh : 1+2*(FlagTiles.factor d (exp H)*FlagTiles.diameter d) ≤ (1+R)*exp (2*H) := by
    rw [hf]
    unfold R
    linarith only [he,mul_nonneg (factor_nn d 1) (exp_pos (2*H)).le]
  have hp := FlagTiles.inflation_nn d
  have hy : absCost d (exp H) 2 ≤ FlagTiles.price d ((1+R)*exp (2*H)) := by
    unfold absCost FlagTiles.price
    have hz := FlagTiles.factor_nn d (exp H)
    have hd := FlagTiles.diameter_nn d
    gcongr
  refine (hy.trans (FlagTiles.price_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hr) he))).trans_eq ?_
  rw [log_mul (by positivity) (exp_ne_zero _),log_exp]
  unfold LocalTiles.firstCost R
  ring

lemma conversion_rates (n : ℕ) (hn : 0 < n)
    (h : LocalTiles.Margin d η σ τ χ ε) (hβ : 0 < β) :
    ∀ᶠ N in atTop,
      localCost d n (exp (η*Angular.block β N)) 2 ≤ ε*Angular.block β N ∧
      absCost d (exp (η*Angular.block β N)) 2 ≤ ε*Angular.block β N := by
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hf : 0 < ε-2*(d:ℝ)^2*η := by
    linarith only [h.cost,mul_nonneg (sq_nonneg (d:ℝ)) h.pos.le]
  filter_upwards [FlagWindows.free hβ (fixedCharge d n) hf] with N hN
  have ht := mul_nonneg h.pos.le (Nat.cast_nonneg (α := ℝ) (Angular.block β N))
  unfold fixedCharge at hN
  constructor
  · linarith only [LocalTiles.local_rate d n ht,hN]
  linarith only [reverse_rate d ht,hlog,hN]

end Switching

section Panels

variable {d k i j n : ℕ} {Ω Y A J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace J]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {X : Ω → Frame d} {x : Ω}
    {P : Plans d Y A} {e : Block d} {ρ σ τ η χ β D C ε : ℝ}

variable {U : Charts d Ω Y A J} {y : Ω} {H : ℝ} {w : Block d}

variable [Fintype J] [MeasurableSingletonClass J] [Nonempty J]
    {E : Set Ω} {L : Read d k} {m : ℝ}

variable {K : ℕ → ℕ}
    {Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)}

variable {u q t l : ℕ} {b : ℕ → Block d} {z : ℕ}

def physical (V : Ω → Value d k J) := fun x ↦ (V x).2.1

def details (V : Ω → Value d k J) := fun x ↦ ((V x).1,(V x).2.2)

omit [Fintype J] [Nonempty J] [MeasurableSingletonClass J] [MeasurableSpace J] in
lemma drop (p : Measure Ω) (V : Ω → Value d k J) (x : Ω) :
    extra p (physical V) V x = extra p (physical V) (details V) x := by
  have hh : {y | pair (physical V) V y = pair (physical V) V x} =
      {y | pair (physical V) (details V) y = pair (physical V) (details V) x} := by
    ext y
    simp only [mem_setOf_eq,pair,physical,details,Prod.ext_iff]
    tauto
  unfold extra loss Angular.cell
  rw [hh]

def toll (d b : ℕ) (H : ℝ) := max (localCost d b (exp H) 2) (absCost d (exp H) 2)

omit [MeasurableSingletonClass J] in
lemma two_lists (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (i : ℕ) (s w : Block d) (H : ℝ) (ht : Shrinks (relative_width s w)) :
    let B' := preciseAt X P v a T E C H w i
    let f := report X s
    let g := LocalTiles.address (U.number i) (U.frame i) (relative_width s w)
    let c := toll d (Fintype.card J) H
    MeshCounts.On B' (past v a T i) f g c ∧ MeshCounts.On B' (past v a T i) g f c := by
  let B' := preciseAt X P v a T E C H w i
  have ha : ∀ x ∈ B', LocalTiles.Aligned (widths P v a T x i) s w 2 := by
    intro x hx
    rw [← show LocalTiles.shortWidth (widths P v a T x i) = w from hx.2]
    exact LocalTiles.aligned _ _
  have hd := FlagTiles.conversion (B := B') (s := s)
    (fun _ hx ↦ retained hc h hx) (fun x hx ↦ (ha x hx).1)
    (fun x hx ↦ (ha x hx).2) ht (exp_pos _).le (by norm_num)
  exact ⟨LocalTiles.enlarge hd.1 (le_max_left _ _),LocalTiles.enlarge hd.2 (le_max_right _ _)⟩

omit [MeasurableSingletonClass J] in
lemma converted (hc : 0 ≤ C) (h : ∀ x ∈ E, Regular U X P v a T C x)
    (η σ τ χ ε β : ℝ) (L : Read d k) (n : ℕ) (R : Data d) :
    let E' := event X P v a T E C η σ τ χ ε β L n R (J := J)
    let f := report X R.coarse
    let g := physical (labelAt U X P v a T L n R)
    let c := toll d (Fintype.card J) (η*Angular.block β n)
    MeshCounts.On E' (past v a T R.i) f g c ∧ MeshCounts.On E' (past v a T R.i) g f c := by
  dsimp only
  unfold event
  split
  · rename_i hR
    exact two_lists hc h R.i R.coarse R.first _ fun i j hij ↦
      (hR.2.1.anchor i j hij).trans hR.1.shrink
  constructor <;> intro y b <;> exact ⟨∅,by simpa using
    (exp_pos (toll d (Fintype.card J) (η*Angular.block β n))).le,by simp⟩

end Panels

end FieldTrials
end
