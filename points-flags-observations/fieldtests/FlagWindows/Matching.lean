import FlagWindows.Transfer

/-! # Predicting all intermediate absolute meshes -/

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

section Triples

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

abbrev TestTriple (d n : ℕ) := Double d n × FlagTrials.Index d (n^2)

def triples (d n : ℕ) := Fintype.card (TestTriple d n)

def lookup (d n : ℕ) : Fin (triples d n) ≃ TestTriple d n := (Fintype.equivFin _).symm

lemma triple_poly (d n : ℕ) : triples d n + 1 ≤ (n+2)^(6*(3*d+1)) := by
  rw [triples, Fintype.card_prod]
  change count d n * amount d (n^2) + 1 ≤ _
  have hp : (n^2+2)^(3*d+1) ≤ ((n+2)^2)^(3*d+1) :=
    Nat.pow_le_pow_left (by nlinarith [Nat.zero_le n]) _
  have ht := (amount_poly d (n^2)).trans hp
  have he : (n+2)^(6*(3*d+1)) = (n+2)^(4*(3*d+1))*((n+2)^2)^(3*d+1) := by
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  rw [he]
  exact le_trans (by nlinarith : count d n * amount d (n^2) + 1 ≤
    (count d n+1)*(amount d (n^2)+1)) (Nat.mul_le_mul (poly d n) ht)

def sample (hF : BorelFrame F) (r : TestTriple d n) :
    Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) (FlagTiles.Label d) where
  start := min r.1.1.1.val r.1.2.1.val
  stop := r.1.2.1.val
  le := min_le_right _ _
  coarse := report F (power (code r.1.1))
  fine := report F (power (code r.1.2))
  report := report F (power (code r.2))
  base_m := report_m hF _
  fine_m := report_m hF _
  label_m := report_m hF _

def panel (hF : BorelFrame F) : Schedule d Ω (FlagTiles.Label d) (triples d) :=
  fun n i ↦ sample hF (lookup d n i)

end Triples

section Bills

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

def budget (r : TestTriple d n) (c : ℝ) := ∃ H : ℝ,
  Gap (power (code r.1.2)) (power (code r.2)) (4*exp H) ∧ conversion d H ≤ c

def offers (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (hF : BorelFrame F)
    {B : Set Ω} (hm : MeasurableSet B) (hl : ∀ x ∈ B, CutRecovery.Lower (F x))
    (β : ℝ) : Lists v a T (panel hF) β where
  keep l n i := if budget (lookup d n i) (accuracy l * Angular.block β n) then B else ∅
  measurable l n i := by split <;> simp [hm]
  short l n i := by
    intro y r
    split
    · rename_i h
      obtain ⟨H,hg,hc⟩ := h
      obtain ⟨s,hs,hu⟩ := conditional_mesh (past v a T ((panel hF) n i).start) hl
        hg (by positivity) y r.2
      refine ⟨s,hs.trans (exp_le_exp.mpr hc),fun x hx h ↦ hu x hx ?_⟩
      exact congrArg Prod.snd h
    · exact ⟨∅,by simpa using (exp_pos (accuracy l * Angular.block β n)).le,by simp⟩

lemma paid (d : ℕ) (hβ : 0 < β) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      conversion d (η * Angular.block β n) ≤ c * Angular.block β n := by
  let η := c/2 / ((d:ℝ)^2+1)
  have he : 0 < η := by positivity
  have hh : (d:ℝ)^2 * η ≤ c/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨η,he,?_⟩
  filter_upwards [free hβ (extraBase d) (by positivity : 0 < c/2)] with n hn
  refine (extra_price d (by positivity)).trans ?_
  linarith only [hn,mul_le_mul_of_nonneg_right hh
    (Nat.cast_nonneg (α := ℝ) (Angular.block β n))]

end Bills

section Matching

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {D β C h : ℝ} {f : Ω → ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A]

abbrev ChainOfMeshes (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] :=
  Run Ω (FlagTiles.Label d) (FlagTiles.Label d)

variable {J : ℕ → ChainOfMeshes d Ω} {K : ℕ → ℕ}

def Earlier (J : ℕ → ChainOfMeshes d Ω) (K : ℕ → ℕ) (F : Ω → Frame d)
    (w : ℕ → Block d) :=
  ∀ᶠ n in atTop, ∀ j < K n, ∃ k ≤ (J n).time (j+(J n).lag), (J n).read j = cells F w k

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma equal_probe {z z' : Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) (FlagTiles.Label d)}
    (h₁ : z.start = z'.start) (h₂ : z.stop = z'.stop)
    (h₃ : z.coarse = z'.coarse) (h₄ : z.fine = z'.fine) (h₅ : z.report = z'.report) :
    z = z' := by
  cases z
  cases z'
  simp only at h₁ h₂ h₃ h₄ h₅
  subst_vars
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma fits (hF : BorelFrame F)
    (z : Probe Ω (FlagTiles.Label d) (FlagTiles.Label d) (FlagTiles.Label d))
    (hz : ∀ t ≤ n^2, short (n^2) (bits (w t))) (hc : z.stop ≤ n^2) (hu : u ≤ n^2)
    (hk : k ≤ u) (h₀ : z.coarse = cells F w z.stop)
    (h₁ : z.fine = cells F w u) (h₂ : z.report = cells F w k)
    (hρ : 0 ≤ ρ) (he : envelope w ρ H u) (h : conversion d H ≤ c) :
    ∃ i, z = panel hF n i ∧ budget (lookup d n i) c := by
  let r : TestTriple d n :=
    ((index (z.le.trans hc) (hz _ hc),index hc (hz _ hu)), index hu (hz _ (hk.trans hu)))
  refine ⟨(lookup d n).symm r,?_⟩
  rw [panel,Equiv.apply_symm_apply]
  refine ⟨equal_probe ?_ rfl ?_ ?_ ?_,H,?_,h⟩
  · exact (min_eq_left z.le).symm
  · exact h₀.trans (same_cell F _).symm
  · exact h₁.trans (same_cell F _).symm
  · exact h₂.trans (same_cell F _).symm
  change Gap (power (bits (w u))) (power (bits (w k))) _
  intro i j hj
  rw [same_width,same_width]
  exact to_coarse he hρ hk i j hj

end Matching

end FlagWindows
end
