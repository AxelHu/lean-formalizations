import AnalyticDirections
import GenericColumns

/-! ### SharpIdentification -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Identifiability from the nominal two-price values on the full
matrix chart. The criterion includes equality at the threshold and
permits unrelated Euclidean targets. -/

open scoped Matrix.Norms.Operator

variable {d k l : ℕ} {E : Finset (Col d)} {ε : ℝ}

def compatible (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ)
    (s : Spectrum d) (z : Allowance) (ε : ℝ) : Prop :=
  ∃ y, |y - observed s F z| ≤ ε ∧ |y - observed s G z| ≤ ε

def Identifiable (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    (∀ Y ∈ cell d, AnalyticAt ℝ F Y) → (∀ Y ∈ cell d, AnalyticAt ℝ G Y) →
    (∀ s z, compatible F G s z ε) → genericRank F E = genericRank G E

theorem rank_agreement {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}
    (hf : ∀ Y ∈ cell d, AnalyticAt ℝ F Y) (hg : ∀ Y ∈ cell d, AnalyticAt ℝ G Y)
    (h : genericRank F E = genericRank G E) :
    chartFamily direction (cell d) F E ↔ chartFamily direction (cell d) G E := by
  rw [← (generic_law hf).2, ← (generic_law hg).2, Free, Free, h]

theorem finite_recovery (hd : 2 ≤ d) (he : 0 ≤ ε) (hb : ε < gap d / 2) :
    ∃ C : Finset (Col d) → Spectrum d,
      ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
      (∀ Y ∈ cell d, AnalyticAt ℝ F Y) → (∀ Y ∈ cell d, AnalyticAt ℝ G Y) →
      (∀ T, Accessible T → T.Nonempty → ∀ S ⊆ T, S.Nonempty →
        compatible F G (C T) ((C T).cost.total S) ε) →
      ∀ E, Accessible E → genericRank F E = genericRank G E := by
  obtain ⟨C, h⟩ := recover hd he hb
  refine ⟨C, ?_⟩
  intro k l F G hf hg data T ht
  obtain ⟨i, _, J, hJ, rfl⟩ := represent ht
  obtain ⟨hr, hr'⟩ := generic_law hf
  obtain ⟨hs, hs'⟩ := generic_law hg
  refine h _ _ hr hs ?_ i J hJ
  intro T hT hn S hS he'
  unfold Spectrum.prediction
  rw [hr', hs']
  exact data T hT hn S hS he'

theorem identifiable (hd : 2 ≤ d) (he : 0 ≤ ε) (hb : ε < gap d / 2) :
    Identifiable E ε ↔ Accessible E := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨F, G, ha, hf, hg, hh⟩ := invisible hn
    have h₁ := fun Y (_ : Y ∈ cell d) => (ha Y).1
    have h₂ := fun Y (_ : Y ∈ cell d) => (ha Y).2
    have hw := h F G h₁ h₂ (fun s z =>
      ⟨observed s F z, by rw [sub_self, abs_zero]; exact he,
        by rw [hh s z, sub_self, abs_zero]; exact he⟩)
    exact hg ((rank_agreement h₁ h₂ hw).mp hf)
  · intro h k l F G hf hg hh
    obtain ⟨C, hc⟩ := finite_recovery hd he hb
    exact hc F G hf hg (fun _ _ _ _ _ _ => hh _ _) E h

theorem Obscured.fails {t : ℝ} (h : Obscured E t) (ht : t ≤ ε) : ¬ Identifiable E ε := by
  rintro hi
  obtain ⟨F, G, ha, hf, hg, _, hw⟩ := h
  have h₁ := fun Y (_ : Y ∈ cell d) => (ha Y).1
  have h₂ := fun Y (_ : Y ∈ cell d) => (ha Y).2
  apply hg
  apply (rank_agreement h₁ h₂ _).mp hf
  refine hi F G h₁ h₂ ?_
  intro s z
  obtain ⟨y, hy, hy'⟩ := hw s z
  exact ⟨y, hy.trans ht, hy'.trans ht⟩

theorem exact_threshold (hd : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E : Finset (Col d), Accessible E → Identifiable E ε) ↔ ε < gap d / 2 := by
  constructor
  · intro h
    exact lt_of_not_ge fun ht => (sharp hd).fails ht (h _ (hard_legal d))
  exact fun hb _ h => (identifiable hd he hb).mpr h

end SharpProbe
end

/-! ### SharpRestricted -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Any prescribed menu of spectra. The restriction here concerns
spectra only, with the nonnegative budgets still free. -/

open scoped Matrix.Norms.Operator
open Finset

variable {d : ℕ} {E : Finset (Col d)} {ε : ℝ} {pool : Set (Spectrum d)}

def Readable (pool : Set (Spectrum d)) (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    (∀ Y ∈ cell d, AnalyticAt ℝ F Y) → (∀ Y ∈ cell d, AnalyticAt ℝ G Y) →
    (∀ s ∈ pool, ∀ z, compatible F G s z ε) → genericRank F E = genericRank G E

def Distinguishes (pool : Set (Spectrum d)) (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∃ s ∈ pool, ∃ A B δ, 0 ≤ A ∧ A ≤ B ∧ 2 * ε < δ ∧ Separates (s.cost.quote A B) E δ

theorem full_menu : Readable Set.univ E ε ↔ Identifiable E ε := by
  simp [Readable, Identifiable]

theorem necessary (he : 0 ≤ ε) (hn : E.Nonempty)
    (hr : Readable pool E ε) : Distinguishes pool E ε := by
  by_contra h
  have hl (s : Spectrum d) (hs : s ∈ pool) : Limit s.cost E (2 * ε) := by
    intro a b t ha hb ht
    exact le_of_not_gt fun h₁ => h ⟨s, hs, a, b, t, ha, hb, h₁, ht⟩
  obtain ⟨F, G, hf, hg⟩ := analytic_pair hn
  have hF := fun Y (_ : Y ∈ cell d) => hf.analytic Y
  have hG := fun Y (_ : Y ∈ cell d) => hg.analytic Y
  have hd : ∀ s ∈ pool, ∀ z, compatible F G s z ε := by
    intro s hs z
    obtain ⟨y, h₁, h₂⟩ := (hl s hs).midpoint (by positivity) hn z
    unfold compatible observed
    rw [hf.on_chart (one_mem _), hg.on_chart (one_mem _)]
    exact ⟨y, by linarith, by linarith⟩
  have hu := rank_agreement hF hG (hr F G hF hG hd)
  rw [hf.on_chart (one_mem _), hg.on_chart (one_mem _)] at hu
  exact (hu.mp le_rfl).2 rfl

theorem sufficient_step (he : 0 ≤ ε) (hn : E.Nonempty)
    (h : Distinguishes pool E ε)
    (hknown : ∀ T ⊂ E, Accessible T → Readable pool T ε) : Readable pool E ε := by
  obtain ⟨s, hs, a, b, t, ha, hb, ht, hcut⟩ := h
  have hp : 0 < t := by linarith
  obtain ⟨f, hf, hg⟩ := s.test hp (positive_cut s ha hb hp hcut) hn ha hb hcut
  intro k l F G hF hG data
  have hx := hf (genericRank F) (genericRank G)
    (fun T hT hu => hknown T hT hu F G hF hG data)
  obtain ⟨h₁, h₁'⟩ := generic_law hF
  obtain ⟨h₂, h₂'⟩ := generic_law hG
  obtain ⟨y, hy, hy'⟩ := data s hs (s.cost.total (f (genericRank F)))
  have hu := (hg _ h₁).2.2
  have hv := (hg _ h₂).2.2
  rw [h₁'] at hu
  rw [h₂', ← hx] at hv
  have hlt : ε < t / 2 := by linarith
  exact (hu y (hy.trans_lt hlt)).symm.trans (hv y (hy'.trans_lt hlt))

end SharpProbe
end

/-! ### SharpFamilies -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The exact criterion for a downward closed part of the rank table. -/

open Finset
variable {d : ℕ} {E : Finset (Col d)} {ε : ℝ} {pool : Set (Spectrum d)}
  {D : Finset (Col d) → Prop}

def ClosedUnderCuts (D : Finset (Col d) → Prop) : Prop :=
  ∀ E, D E → ∀ T ⊂ E, Accessible T → D T

theorem criterion (he : 0 ≤ ε) (hd : ClosedUnderCuts D) :
    (∀ E, D E → Readable pool E ε) ↔
      ∀ E, D E → E.Nonempty → Distinguishes pool E ε := by
  constructor
  · exact fun Eall E hE hn => necessary he hn (Eall E hE)
  intro h E hE
  induction E using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · intro k l F G hF hG _
      have a := (generic_law hF).1.bound ∅
      have b := (generic_law hG).1.bound ∅
      exact (Nat.eq_zero_of_le_zero a).trans (Nat.eq_zero_of_le_zero b).symm
    exact sufficient_step he hn (h S hE hn)
      (fun T ht ha => ih T ht (hd S hE T ht ha))

theorem test_difference (he : 0 ≤ ε) (hn : E.Nonempty) :
    Distinguishes pool E ε ↔
      ∃ s ∈ pool, 2 * ε < value s.cost (Uniform E) (s.cost.total E) -
                          value s.cost (Missing E) (s.cost.total E) := by
  constructor
  · rintro ⟨s, hs, a, b, t, ha, hb, ht, hh⟩
    exact ⟨s, hs, ht.trans_le (isolate hn ha hb (by linarith) hh)⟩
  rintro ⟨s, hs, h⟩
  by_contra bad
  have hl : Limit s.cost E (2 * ε) := by
    intro a b t ha hb hh
    exact le_of_not_gt fun ht => bad ⟨s, hs, a, b, t, ha, hb, ht, hh⟩
  exact h.not_ge ((individual hn (by positivity)).mp hl)

def OnlyFlags (E : Finset (Col d)) : Prop :=
  Accessible E ∧ ∀ a : Fin d, Sum.inl a ∉ E

theorem flags_closed (d : ℕ) : ClosedUnderCuts (OnlyFlags (d := d)) :=
  fun _ h _ ht ha => ⟨ha, fun a him => h.2 a (ht.1 him)⟩

theorem flag_representation (h : OnlyFlags E) :
    ∃ J, Ideal d J ∧ E = columns d 0 J := by
  obtain ⟨i, hi, J, hj, rfl⟩ := represent h.1
  by_cases he : i = 0
  · exact ⟨J, hj, by rw [he]⟩
  let a : Fin d := ⟨0, by omega⟩
  exact (h.2 a (point_mem.mpr (show 0 < i by omega))).elim

theorem flag_test {J : Family} (hd : 2 ≤ d) (hj : Ideal d J)
    (hb : ε < flagGap d / 2) : Distinguishes Set.univ (columns d 0 J) ε := by
  let δ := ε + flagGap d / 2
  obtain ⟨p, hp, hm, hf⟩ := flag_spectrum (ε := δ) hd hj (by unfold δ; linarith)
  let s : Spectrum d :=
    ⟨fun a => p a + 1, fun a => by linarith [hp a], fun _ _ h => by linarith [hm h]⟩
  refine ⟨s, Set.mem_univ _, 1, 1, δ, zero_le_one, le_rfl, by unfold δ; linarith, ?_⟩
  apply (charges_iff _ _).mpr
  constructor
  · intro a
    simp only [Nat.not_lt_zero, false_implies, Nat.zero_le, true_implies, one_mul, true_and]
    exact le_add_of_nonneg_left (hp a).le
  · simpa only [one_mul] using hf.shift 1

theorem exact_flag_threshold (hd : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E : Finset (Col d), OnlyFlags E → Identifiable E ε) ↔ ε < flagGap d / 2 := by
  constructor
  · intro h
    have hf : OnlyFlags (hardFlag d) :=
      ⟨hard_flag_legal _, fun a h' => Nat.not_lt_zero a.val (point_mem.mp h')⟩
    exact lt_of_not_ge fun ht => (sharp_flag hd).fails ht (h _ hf)
  intro hb
  have h₁ : ∀ S : Finset (Col d), OnlyFlags S → Readable Set.univ S ε := by
    apply (criterion he (flags_closed d)).mpr
    intro S hs _
    obtain ⟨J, hj, rfl⟩ := flag_representation hs
    exact flag_test hd hj hb
  exact fun _ ha => full_menu.mp (h₁ _ ha)

end SharpProbe
end

/-! ### SharpQueries -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! One spectrum can distinguish only a chain of flag ideals from
their uniform comparisons. At a fixed cardinality the uniform answers
are common to all of them, including along an adaptive transcript. -/

open Finset
variable {d : ℕ} {E T : Finset (Col d)} {s : Spectrum d}

def Detects (s : Spectrum d) (E : Finset (Col d)) : Prop :=
  ∃ z, value s.cost (Uniform E) z ≠ value s.cost (Missing E) z

theorem detect_cut (he : E.Nonempty) (h : Detects s E) :
    ∃ A B δ, 0 ≤ A ∧ A ≤ B ∧ 0 < δ ∧ Separates (s.cost.quote A B) E δ := by
  by_contra hn
  have hl : Limit s.cost E 0 := by
    intro a b t ha hb ht
    exact le_of_not_gt fun hp => hn ⟨a, b, t, ha, hb, hp, ht⟩
  obtain ⟨z, hz⟩ := h
  obtain ⟨h₁, h₂⟩ := hl.between le_rfl he z
  exact hz (le_antisymm (by simpa using h₂) h₁)

theorem only_flag_order (he : OnlyFlags E) (h : Detects s E) {x y : Col d}
    (hx : x ∈ E) (hy : y ∉ E) (hy' : ∀ a : Fin d, y ≠ Sum.inl a) :
    s.cost.second x < s.cost.second y := by
  obtain ⟨A, B, δ, ha, hb, hp, hs⟩ := detect_cut ⟨x, hx⟩ h
  have h₁ := hs.1 _ hx
  have h₂ := hs.2 _ hy
  rcases x with a | x
  · exact (he.2 a hx).elim
  rcases y with a | y
  · exact (hy' a rfl).elim
  have hx' : s.cost.first (Sum.inr x) = 0 := rfl
  have hy'' : s.cost.first (Sum.inr y) = 0 := rfl
  unfold Costs.quote at h₁ h₂
  rw [hx'] at h₁
  rw [hy''] at h₂
  by_contra! hbad
  linarith [mul_le_mul_of_nonneg_left hbad (ha.trans hb)]

theorem chain (he : OnlyFlags E) (ht : OnlyFlags T) (h : Detects s E) (g : Detects s T) :
    E ⊆ T ∨ T ⊆ E := by
  by_contra! bad
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp bad.1
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp bad.2
  have hxy := only_flag_order he h hx hy' (fun a ha => ht.2 a (ha ▸ hy))
  exact hxy.not_ge (only_flag_order ht g hy hx' (fun a ha => he.2 a (ha ▸ hx))).le

theorem many_spectra (K : Finset (Finset (Col d))) (pool : Finset (Spectrum d))
    (hf : ∀ E ∈ K, OnlyFlags E)
    (ha : ∀ E ∈ K, ∀ T ∈ K, E ⊆ T → E = T)
    (h : ∀ E ∈ K, ∃ s ∈ pool, Detects s E) : K.card ≤ pool.card := by
  have aux (e : K) : ∃ w : pool, Detects w.val e.val := by
    obtain ⟨w, hw, hw'⟩ := h _ e.property
    exact ⟨⟨w, hw⟩, hw'⟩
  choose f hg using aux
  apply card_le_card_of_injective (f := f)
  intro e t he
  have h₁ := hg e
  rw [he] at h₁
  rcases chain (hf _ e.property) (hf _ t.property) h₁ (hg t) with hsub | hsub
  · exact Subtype.ext (ha _ e.property _ t.property hsub)
  · exact Subtype.ext (ha _ t.property _ e.property hsub).symm

theorem common_answer (h : E.card = T.card) (s : Spectrum d) (z : Allowance) :
    value s.cost (Uniform E) z = value s.cost (Uniform T) z := by
  have hu : Uniform E = Uniform T := by
    funext S
    simp only [Uniform, h]
  rw [hu]

end SharpProbe
end
