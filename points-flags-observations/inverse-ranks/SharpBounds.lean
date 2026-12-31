import PivotQueries
import PriceGeometry

/-! ### SharpDefect -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! An exceptional basis. We compare the price infima for the uniform
family and the family obtained by excluding exactly one full set. -/

open Finset
variable {V : Type} [DecidableEq V]

def Uniform (E U : Finset V) : Prop := U.card ≤ E.card

def Missing (E U : Finset V) : Prop := U.card ≤ E.card ∧ U ≠ E

omit [DecidableEq V] in
theorem empty_survives {E : Finset V} (he : E.Nonempty) : Missing E ∅ := by
  exact ⟨Nat.zero_le _, (Finset.nonempty_iff_ne_empty.mp he).symm⟩

theorem remove_ok {E : Finset V} {x : V} (hx : x ∈ E) : Missing E (E.erase x) :=
  ⟨card_erase_le, (Finset.ssubset_iff_subset_ne.mp (erase_ssubset hx)).2⟩

theorem replace_ok {E : Finset V} {x y : V} (hx : x ∈ E) (hy : y ∉ E) :
    Missing E (insert y (E.erase x)) := by
  constructor
  · have hn : y ∉ E.erase x := fun h => hy (erase_subset _ _ h)
    rw [card_insert_of_notMem hn, card_erase_of_mem hx]
    have hp := card_pos.mpr (show E.Nonempty from ⟨x, hx⟩)
    omega
  · intro he
    apply hy
    rw [← he]
    exact mem_insert_self _ _

omit [DecidableEq V] in
theorem Costs.nonneg (c : Costs V) {A B : ℝ} (ha : 0 ≤ A) (hb : A ≤ B) (x : V) :
    0 ≤ c.quote A B x :=
  add_nonneg (mul_nonneg ha (c.left x)) (mul_nonneg (ha.trans hb) (c.right x))

omit [DecidableEq V] in
theorem Costs.rescale (c : Costs V) (A B t : ℝ) (x : V) :
    c.quote (A / t) (B / t) x = c.quote A B x / t := by
  unfold Costs.quote
  ring

theorem loss_bounds {E : Finset V} {q : V → ℝ} {v : ℝ}
    (h : ∀ U, Missing E U → gain q 1 U ≤ v) {x : V} (hx : x ∈ E) :
    gain q 1 E - v ≤ 1 - q x ∧
    ∀ y ∉ E, gain q 1 E - v ≤ q y - q x := by
  have he : gain q 1 (E.erase x) + (1 - q x) = gain q 1 E :=
    sum_erase_add E _ hx
  have ht := h _ (remove_ok hx)
  refine ⟨by linarith, ?_⟩
  intro y hy
  have hu := h _ (replace_ok hx hy)
  have hn : y ∉ E.erase x := fun h' => hy (erase_subset _ _ h')
  unfold gain at he hu
  rw [sum_insert hn] at hu
  unfold gain
  linarith

end SharpProbe
end

/-! ### SharpLimit -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Rescaling a price witness turns a local loss into an actual
separating cut. This gives a uniform upper bound for every budget. -/

open Finset
variable {V : Type} [DecidableEq V] {E : Finset V} {c : Costs V} {δ A B : ℝ}

def Limit (c : Costs V) (E : Finset V) (δ : ℝ) : Prop :=
  ∀ a b t, 0 ≤ a → a ≤ b → Separates (c.quote a b) E t → t ≤ δ

theorem rescale_loss (he : E.Nonempty) (ha : 0 ≤ A) (hb : A ≤ B) {v : ℝ}
    (h : ∀ U, Missing E U → gain (c.quote A B) 1 U ≤ v)
    (hd : 0 < δ) (hs : δ ≤ gain (c.quote A B) 1 E - v) :
    ∃ a b, 0 ≤ a ∧ a ≤ b ∧ Separates (c.quote a b) E δ := by
  obtain ⟨x, hx, hm⟩ := exists_max_image E (c.quote A B) he
  let t := c.quote A B x + δ
  have hp : 0 < t := add_pos_of_nonneg_of_pos (c.nonneg ha hb _) hd
  obtain ⟨hi, ho⟩ := loss_bounds h hx
  have hu : t ≤ 1 := by unfold t; linarith
  refine ⟨A / t, B / t, div_nonneg ha hp.le, div_le_div_of_nonneg_right hb hp.le, ?_, ?_⟩
  · intro y hy
    rw [Costs.rescale, div_le_iff₀ hp]
    have hm' : c.quote A B y ≤ t - δ := by unfold t; linarith [hm y hy]
    nlinarith
  · intro y hy
    rw [Costs.rescale, le_div_iff₀ hp, one_mul]
    unfold t
    linarith [ho y hy]

theorem Limit.envelope (hL : Limit c E δ) (hd : 0 ≤ δ) (he : E.Nonempty)
    (ha : 0 ≤ A) (hb : A ≤ B) {v : ℝ}
    (h : ∀ U, Missing E U → gain (c.quote A B) 1 U ≤ v) :
    gain (c.quote A B) 1 E ≤ v + δ := by
  by_contra! hlt
  have hp : 0 < gain (c.quote A B) 1 E - v := by linarith
  obtain ⟨a, b, h₁, h₂, h₃⟩ := rescale_loss he ha hb h hp le_rfl
  linarith [hL a b _ h₁ h₂ h₃]

variable [Fintype V]

theorem Limit.between (hL : Limit c E δ) (hd : 0 ≤ δ) (he : E.Nonempty) (z : Allowance) :
    value c (Missing E) z ≤ value c (Uniform E) z ∧
      value c (Uniform E) z ≤ value c (Missing E) z + δ := by
  constructor
  · apply offer_lower
    rintro u ⟨a, b, ha, hb, h⟩
    exact offer_upper c z (empty_survives he) ⟨a, b, ha, hb, fun S hS => h S hS.1⟩
  rw [← sub_le_iff_le_add]
  apply offer_lower
  rintro u ⟨a, b, ha, hb, h⟩
  rw [sub_le_iff_le_add]
  have h₀ : Uniform E ∅ := Nat.zero_le _
  refine offer_upper c z h₀ ⟨a, b, ha, hb, ?_⟩
  intro S hS
  by_cases hs : S = E
  · subst S
    have hu := hL.envelope hd he ha hb (v := u - z.spend a b)
      (fun T ht => by linarith [h T ht])
    linarith
  · exact (h S ⟨hS, hs⟩).trans (le_add_of_nonneg_right hd)

theorem Limit.midpoint (hL : Limit c E δ) (hd : 0 ≤ δ) (he : E.Nonempty) (z : Allowance) :
    ∃ y, |y - value c (Missing E) z| ≤ δ / 2 ∧
         |y - value c (Uniform E) z| ≤ δ / 2 := by
  obtain ⟨h₁, h₂⟩ := hL.between hd he z
  refine ⟨(value c (Uniform E) z + value c (Missing E) z) / 2, ?_, ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

end SharpProbe
end

/-! ### SharpIndividual -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! For a specified nonempty cut the exact obstruction can be read
at a single budget, the sum of all the weights in that cut. -/

open Finset

variable {V : Type} [DecidableEq V] {E U : Finset V} {q : V → ℝ} {δ : ℝ}

theorem missing_gain (hd : 0 ≤ δ) (hs : Separates q E δ) (hu : Missing E U) :
    gain q 1 U ≤ gain q 1 E - δ := by
  have he : ¬ E ⊆ U := fun h => hu.2 (eq_of_subset_of_card_le h hu.1).symm
  obtain ⟨a, ha, hn⟩ := Finset.not_subset.mp he
  have hsub : U ∩ E ⊆ E.erase a := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨fun h => hn (h ▸ h₁), h₂⟩
  have hw : gain q 1 (U ∩ E) ≤ gain q 1 (E.erase a) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro b hb _
    linarith [hs.1 b (mem_erase.mp hb).2]
  have hg : gain q 1 (E.erase a) + (1 - q a) = gain q 1 E :=
    sum_erase_add E _ ha
  linarith [hs.1 a ha, restrict_gain hs U]

variable [Fintype V] {c : Costs V}

theorem isolate (he : E.Nonempty) {A B : ℝ} (ha : 0 ≤ A) (hb : A ≤ B)
    (hd : 0 ≤ δ) (hs : Separates (c.quote A B) E δ) :
    δ ≤ value c (Uniform E) (c.total E) - value c (Missing E) (c.total E) := by
  have h₀ := empty_survives he
  have h₁ := accepted c (I := Uniform E) (S := E) le_rfl
  have h₂ : value c (Missing E) (c.total E) ≤ (E.card : ℝ) - δ := by
    refine offer_upper _ _ h₀ ⟨A, B, ha, hb, ?_⟩
    intro U hu
    linarith [missing_gain hd hs hu, balance c E A B]
  linarith

theorem individual (he : E.Nonempty) (hd : 0 ≤ δ) :
    Limit c E δ ↔ value c (Uniform E) (c.total E) - value c (Missing E) (c.total E) ≤ δ := by
  constructor
  · intro h
    linarith [(h.between hd he (c.total E)).2]
  intro h a b t ha hb hs
  rcases le_total t 0 with ht | ht
  · exact ht.trans hd
  exact (isolate he ha hb ht hs).trans h

theorem optimal_budget (c : Costs V) (he : E.Nonempty) (z : Allowance) :
    value c (Uniform E) z - value c (Missing E) z ≤
      value c (Uniform E) (c.total E) - value c (Missing E) (c.total E) := by
  have h₀ : 0 ≤ value c (Uniform E) (c.total E) - value c (Missing E) (c.total E) := by
    rw [sub_nonneg]
    apply offer_lower
    rintro u ⟨a, b, ha, hb, h⟩
    exact offer_upper _ _ (empty_survives he) ⟨a, b, ha, hb, fun U hU => h U hU.1⟩
  have h := ((individual he h₀).mpr le_rfl).between h₀ he z
  linarith [h.2]

end SharpProbe
end

/-! ### SharpThreshold -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Universal lower bounds in the two-price observation model. -/

variable {d : ℕ}

def hard (d : ℕ) := columns d (d - 1) (corner d)
def hardFlag (d : ℕ) := columns d 0 (hardBand d)

theorem hard_legal (d : ℕ) : Accessible (hard d) := columns_legal (corner_ideal d) _

theorem hard_flag_legal (d : ℕ) : Accessible (hardFlag d) := columns_legal (band_ideal d _) _

theorem hard_nonempty (hd : 2 ≤ d) : (hard d).Nonempty := by
  let o : Fin d := ⟨0, by omega⟩
  exact ⟨Sum.inl o, point_mem.mpr (show 0 < d - 1 by omega)⟩

theorem hard_flag_nonempty (hd : 2 ≤ d) : (hardFlag d).Nonempty := by
  let x : Root d := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩
  refine ⟨Sum.inr x, flag_mem.mpr ?_⟩
  change 1 ≤ 0 + max 1 ((d - 1) / 2)
  omega

theorem all_spectra (hd : 2 ≤ d) (s : Spectrum d) : Limit s.cost (hard d) (gap d) := by
  intro a b t ha hb h
  obtain ⟨hp, hf⟩ := (charges_iff _ _).mp h
  exact mixed_limit hd (fun u => (s.pos u).le) s.inc.monotone ha hb hp hf

theorem all_flag_spectra (hd : 2 ≤ d) (s : Spectrum d) :
    Limit s.cost (hardFlag d) (flagGap d) := by
  intro a b t ha hb h
  obtain ⟨_, hf⟩ := (charges_iff _ _).mp h
  exact flag_limit hd (fun _ _ h' => mul_le_mul_of_nonneg_left
    (s.inc.monotone h') (ha.trans hb)) hf

def Ambiguous (c : Costs (Col d)) (E : Finset (Col d)) (z : Allowance) (ε : ℝ) : Prop :=
  ∃ y, |y - value c (Missing E) z| ≤ ε ∧ |y - value c (Uniform E) z| ≤ ε

theorem threshold (hd : 2 ≤ d) (s : Spectrum d) (z : Allowance) :
    Ambiguous s.cost (hard d) z (gap d / 2) :=
  (all_spectra hd s).midpoint (available hd).pos.le (hard_nonempty hd) z

theorem flag_threshold (hd : 2 ≤ d) (s : Spectrum d) (z : Allowance) :
    Ambiguous s.cost (hardFlag d) z (flagGap d / 2) :=
  (all_flag_spectra hd s).midpoint (by unfold flagGap; positivity) (hard_flag_nonempty hd) z

end SharpProbe
end
