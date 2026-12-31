import FlagWindows.Decay

/-! # Freezing two times and two resolutions -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Menus

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

abbrev Double (d n : ℕ) := FlagTrials.Index d (n^2) × FlagTrials.Index d (n^2)

def count (d n : ℕ) := Fintype.card (Double d n)

lemma poly (d n : ℕ) : count d n + 1 ≤ (n+2)^(4*(3*d+1)) := by
  have hp : (n^2+2)^(3*d+1) ≤ ((n+2)^2)^(3*d+1) :=
    Nat.pow_le_pow_left (by nlinarith [Nat.zero_le n]) _
  have ht := (amount_poly d (n^2)).trans hp
  rw [count,Fintype.card_prod]
  change amount d (n^2) * amount d (n^2) + 1 ≤ _
  have he : (n+2)^(4*(3*d+1)) = (((n+2)^2)^(3*d+1))^2 := by
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  rw [he]
  exact le_trans (by nlinarith : amount d (n^2) * amount d (n^2) + 1 ≤
    (amount d (n^2)+1)^2) (Nat.pow_le_pow_left ht _)

def code (i : FlagTrials.Index d n) : Powers d := fun j ↦ (i.2 j).val

def index (hi : i ≤ n) {z : Powers d} (hz : short n z) : FlagTrials.Index d n :=
  (⟨i,Nat.lt_succ_of_le hi⟩,fun j ↦ ⟨z j,Finset.mem_Icc.mpr (abs_le.mp (hz j))⟩)

def enumerate (d n : ℕ) : Fin (count d n) ≃ Double d n := (Fintype.equivFin _).symm

def tests (d n : ℕ) := priceAt n (count d n)

/-- Integer times and exponent vectors are all fixed before sampling. -/
theorem simultaneously (μ : Measure Ω)
    (P : ℕ → ℕ → ℕ → Powers d → Powers d → ℝ → Ω → Prop)
    (h : ∀ n i k z z' t, μ {x | ¬P n i k z z' t x} ≤ 4 * mass (-t)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i ≤ n^2, ∀ k ≤ n^2, ∀ z z',
      short (n^2) z → short (n^2) z' → P n i k z z' (tests d n) x := by
  let use {n} (r : Double d n) := P n r.1.1.val r.2.1.val (code r.1) (code r.2)
  have hh := MeshCounts.together (N := count d) μ
    (fun n j ↦ use (enumerate d n j)) (fun n _ t ↦ h n _ _ _ _ t)
  filter_upwards [hh] with x hx
  filter_upwards [hx] with n hn i hi k hk z z' hz hz'
  let r : Double d n := (index hi hz,index hk hz')
  have ha := hn ((enumerate d n).symm r)
  rw [Equiv.apply_symm_apply] at ha
  exact ha

end Menus

section Centers

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

def bits (s : Block d) := centered (levels s)
def cellAt (F : Ω → Frame d) (s : Block d) := report F (dyadic s)

omit [MeasurableSpace Ω] in
lemma same_cell (F : Ω → Frame d) (s : Block d) :
    report F (power (bits s)) = cellAt F s := center_report (levels s) F

lemma same_width (s : Block d) (i j : Fin d) :
    root (power (bits s)) i j = root (dyadic s) i j := center_root (levels s) i j

lemma bits_up (s : Block d) : Gap s (power (bits s)) 2 := by
  intro i j h
  rw [same_width]
  exact (rounding (dyadic_round s)).1 i j h

lemma enough (z : Powers d) : ∀ᶠ n : ℕ in atTop, short (n^2) z := by
  unfold short
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (z i).natAbs] with n hn
  have he : (z i).natAbs ≤ n^2^2 :=
    hn.trans (Nat.le_self_pow (by decide : 2^2 ≠ 0) n)
  rw [show n^2^2 = (n^2)^2 by ring] at he
  have h₀ := Int.ofNat_le.mpr he
  simpa only [Int.natCast_natAbs,Nat.cast_pow] using h₀

lemma eventually_short (hw : approach w e) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ n^2, short (n^2) (bits (w t)) := by
  have hs := short_center (z := fun t ↦ levels (w t)) (rounded_approach hw)
  obtain ⟨b,hb⟩ := eventually_atTop.1 hs
  have he : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Iio b, short (n^2) (bits (w t)) :=
    (eventually_all_finite (Set.finite_Iio b)).mpr (fun _ _ ↦ enough _)
  filter_upwards [he] with n hn t ht
  rcases lt_or_ge t b with h|h
  · exact hn t h
  intro i
  exact (hb t h i).trans (by exact_mod_cast (Nat.pow_le_pow_left ht 2))

lemma early_enough (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ C*n → t ≤ n^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn t ht
  exact_mod_cast ht.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq
    (sq _).symm)

end Centers

end FlagWindows
end
