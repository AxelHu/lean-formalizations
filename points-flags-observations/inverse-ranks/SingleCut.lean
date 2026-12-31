import PivotQueries
import SharpProbes

/-! ### SharpScaled -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! A change of the gain cap gives a second estimate from the same
finite data. At cap zero no division is needed. -/

open Finset
variable {V : Type} [DecidableEq V] {r : Table V}
variable {E P : Finset V} {c : Costs V} {q : V → ℝ} {A B t : ℝ}

theorem cap_envelope (h : Best r q E P) (hr : RankLaw r)
    (hi : ∀ a ∈ E, q a ≤ t) (ho : ∀ a ∉ E, t ≤ q a)
    (U : Finset V) (hu : Free r U) : gain q t U ≤ gain q t P := by
  have h₁ : (∑ a ∈ U \ (U ∩ E), (t - q a)) ≤ 0 := by
    refine sum_nonpos ?_
    intro a ha
    obtain ⟨hu', he⟩ := mem_sdiff.mp ha
    exact sub_nonpos.mpr (ho a fun h' => he (mem_inter.mpr ⟨hu', h'⟩))
  rw [sum_sdiff_eq_sub (inter_subset_left (s₁ := U) (s₂ := E))] at h₁
  exact (sub_nonpos.mp h₁).trans (h.win t hi _ inter_subset_right
    (hr.subset inter_subset_left hu))

theorem Allowance.rescale (z : Allowance) (A B : ℝ) (ht : 0 < t) :
    t * z.spend (A/t) (B/t) = z.spend A B := by
  unfold Allowance.spend
  field_simp

omit [DecidableEq V] in
theorem cap_balance (c : Costs V) (U : Finset V) (A B t : ℝ) :
    (c.total U).spend A B + gain (c.quote A B) t U = t * U.card := by
  rw [gain_change _ _ 1]
  linarith [balance c U A B]

omit [DecidableEq V] in
theorem cap_rescale (c : Costs V) (U : Finset V) (A B : ℝ) (ht : 0 < t) :
    t * gain (c.quote (A/t) (B/t)) 1 U = gain (c.quote A B) t U := by
  have ht' := congrArg (fun x => t * x) (balance c U (A/t) (B/t))
  dsimp at ht'
  rw [mul_add, Allowance.rescale _ _ _ ht] at ht'
  linarith [cap_balance c U A B t]

theorem scaled_offer (hr : RankLaw r) (ha : 0 ≤ A) (hb : A ≤ B) (ht : 0 ≤ t)
    (hi : ∀ a ∈ E, c.quote A B a ≤ t) (ho : ∀ a ∉ E, t ≤ c.quote A B a)
    (h : Best r (c.quote A B) E P) (z : Allowance) :
    t * value c (Free r) z ≤ z.spend A B + gain (c.quote A B) t P := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    rw [zero_mul]
    have hz : 0 ≤ z.spend A B :=
      add_nonneg (mul_nonneg ha z.left) (mul_nonneg (ha.trans hb) z.right)
    exact add_nonneg hz (sum_nonneg (fun a ha' => sub_nonneg.mpr (hi a (h.sub ha'))))
  rw [mul_comm, ← le_div_iff₀ hp]
  have h₀ : Free r ∅ := Nat.eq_zero_of_le_zero (hr.bound _)
  refine offer_upper c z h₀ ⟨A/t, B/t, div_nonneg ha hp.le, div_le_div_of_nonneg_right hb hp.le, ?_⟩
  intro U hu
  rw [le_div_iff₀ hp, mul_comm, mul_add, Allowance.rescale _ _ _ hp, cap_rescale _ _ _ _ hp]
  exact add_le_add_right (cap_envelope h hr hi ho U hu) _

theorem ranked_prefix (q : V → ℝ) (hr : RankLaw r) (E : Finset V) :
    ∃ P, Best r q E P := by
  have hd : Removable (fun _ => True) q := by
    intro U _ hu
    obtain ⟨x, hx, hm⟩ := exists_max_image U q hu
    exact ⟨x, hx, hm, trivial⟩
  obtain ⟨f, _, hf⟩ := plan hd (E := E) trivial
  exact ⟨_, hf r hr⟩

end SharpProbe
end

/-! ### SharpSingle -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Estimating just one rank without data for any other cut.
Use the same subset budgets at both caps. -/

open Finset
variable {V : Type} [DecidableEq V] {r : Table V}
variable {E P : Finset V} {c : Costs V} {A B t δ ε : ℝ}

def peak (c : Costs V) (E : Finset V) (A B t : ℝ) (data : Allowance → ℝ) :=
  E.powerset.sup' ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    (fun S => t * data (c.total S) - (c.total S).spend A B)

def Accurate (c : Costs V) (E : Finset V) (r : Table V) (data : Allowance → ℝ) (ε : ℝ) : Prop :=
  ∀ S ⊆ E, |data (c.total S) - value c (Free r) (c.total S)| ≤ ε

variable [Fintype V] {data : Allowance → ℝ}

theorem peak_bound (hr : RankLaw r) (ha : 0 ≤ A) (hb : A ≤ B) (ht : 0 ≤ t)
    (hi : ∀ a ∈ E, c.quote A B a ≤ t) (ho : ∀ a ∉ E, t ≤ c.quote A B a)
    (h : Best r (c.quote A B) E P) (hd : Accurate c E r data ε) :
    |peak c E A B t data - gain (c.quote A B) t P| ≤ t * ε := by
  apply abs_le.mpr
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left
      (accepted c (I := Free r) (S := P) h.free) ht
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hd P h.sub)).1 ht
    have h₃ : t * data (c.total P) - (c.total P).spend A B ≤ peak c E A B t data :=
      le_sup' (fun S => t * data (c.total S) - (c.total S).spend A B)
        (mem_powerset.mpr h.sub)
    linarith [cap_balance c P A B t]
  · rw [sub_le_iff_le_add]
    refine sup'_le _ _ ?_
    intro U hu
    have h₁ := scaled_offer hr ha hb ht hi ho h (c.total U)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hd U (mem_powerset.mp hu))).2 ht
    linarith

def estimate (c : Costs V) (E : Finset V) (A B δ : ℝ) (data : Allowance → ℝ) :=
  peak c E A B 1 data - peak c E A B (1 - δ) data

theorem estimate_rank (hr : RankLaw r) (ha : 0 ≤ A) (hb : A ≤ B)
    (hl : 0 ≤ δ) (hu : δ ≤ 1) (hs : Separates (c.quote A B) E δ)
    (hd : Accurate c E r data ε) :
    |estimate c E A B δ data - δ * r E| ≤ (2 - δ) * ε := by
  obtain ⟨P, hp⟩ := ranked_prefix (c.quote A B) hr E
  have ht : 1 - δ ≤ 1 := by linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp (peak_bound hr ha hb (show (0 : ℝ) ≤ 1 by norm_num)
    (fun a h => (hs.1 a h).trans ht) hs.2 hp hd)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (peak_bound hr ha hb (sub_nonneg.mpr hu) hs.1
    (fun a h => ht.trans (hs.2 a h)) hp hd)
  unfold estimate
  rw [hp.full]
  have h₅ := gain_change (c.quote A B) 1 (1 - δ) P
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def Fits (δ x : ℝ) (k : ℕ) := |x - δ * k| < δ / 2

theorem Fits.unique {x : ℝ} {k l : ℕ} (hp : 0 < δ) (hk : Fits δ x k) (hl : Fits δ x l) :
    k = l := by
  have h (i j : ℕ) (hi : Fits δ x i) (hj : Fits δ x j) : i ≤ j := by
    by_contra! he
    have hm : (j : ℝ) + 1 ≤ i := by exact_mod_cast he
    linarith [(abs_lt.mp hi).1, (abs_lt.mp hj).2, mul_le_mul_of_nonneg_left hm hp.le]
  exact le_antisymm (h _ _ hk hl) (h _ _ hl hk)

theorem solo (hr : RankLaw r) (ha : 0 ≤ A) (hb : A ≤ B) (hp : 0 < δ) (hu : δ ≤ 1)
    (hs : Separates (c.quote A B) E δ) (hd : Accurate c E r data ε)
    (ht : 2 * (2 - δ) * ε < δ) (k : ℕ) :
    Fits δ (estimate c E A B δ data) k ↔ k = r E := by
  have hf : Fits δ (estimate c E A B δ data) (r E) :=
    (estimate_rank hr ha hb hp.le hu hs hd).trans_lt (by linarith)
  exact ⟨fun h => Fits.unique hp h hf, fun h => h.symm ▸ hf⟩

end SharpProbe
end

/-! ### SharpUnknown -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The unknown map is analytic on the whole cell. The experiment
uses only the sums of the columns belonging to one specified cut. -/

open Finset
open scoped Matrix.Norms.Operator
variable {d k : ℕ} {s : Spectrum d} {E : Finset (Col d)} {δ A B ε : ℝ}

theorem estimate_observed (F : Mat d → Fin k → ℝ) (data : Allowance → ℝ)
    (hf : ∀ Y ∈ cell d, AnalyticAt ℝ F Y)
    (ha : 0 ≤ A) (hb : A ≤ B) (hp : 0 < δ) (hu : δ ≤ 1)
    (hs : Separates (s.cost.quote A B) E δ)
    (hd : ∀ S ⊆ E, |data (s.cost.total S) - observed s F (s.cost.total S)| ≤ ε)
    (ht : 2 * (2 - δ) * ε < δ) (n : ℕ) :
    Fits δ (estimate s.cost E A B δ data) n ↔ n = genericRank F E := by
  obtain ⟨hr, he⟩ := generic_law hf
  apply solo hr ha hb hp hu hs _ ht n
  unfold Accurate
  rw [he]
  exact hd

theorem read_single (ha : 0 ≤ A) (hb : A ≤ B) (hp : 0 < δ) (hu : δ ≤ 1)
    (hs : Separates (s.cost.quote A B) E δ)
    (ht : 2 * (2 - δ) * ε < δ) : Readable {s} E ε := by
  intro k l F G hf hg hd
  choose data hdata using hd s (Set.mem_singleton _)
  have hF := estimate_observed F data hf ha hb hp hu hs
    (fun U _ => (hdata _).1) ht
  have hG := estimate_observed G data hg ha hb hp hu hs
    (fun U _ => (hdata _).2) ht
  exact (hG _).mp ((hF _).mpr rfl)

end SharpProbe
end
