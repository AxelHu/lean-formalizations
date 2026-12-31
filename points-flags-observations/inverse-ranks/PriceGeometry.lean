import OrderedPrices
import PivotQueries
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! ### SharpPositions -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Point columns and interval columns. Indices run from 0 to d - 1.
Membership of a flag position depends only on its two endpoints. -/

open Finset

abbrev Root (d : ℕ) := {x : Fin d × Fin d // x.1 < x.2}
abbrev Col (d : ℕ) := Fin d ⊕ Root d

variable {d : ℕ}

def lo (x : Root d) : Fin d := x.val.1
def hi (x : Root d) : Fin d := x.val.2

theorem ordered (x : Root d) : lo x < hi x := x.property

def columns (d i : ℕ) (J : Family) : Finset (Col d) :=
  univ.filter (Sum.elim (fun a : Fin d => a.val < i)
    (fun x : Root d => J (lo x).val (hi x).val))

theorem point_mem {i : ℕ} {J : Family} {a : Fin d} :
    Sum.inl a ∈ columns d i J ↔ a.val < i := by
  simp [columns]

theorem flag_mem {i : ℕ} {J : Family} {x : Root d} :
    Sum.inr x ∈ columns d i J ↔ J (lo x).val (hi x).val := by
  simp [columns]

structure Accessible (T : Finset (Col d)) : Prop where
  point : ∀ ⦃a b : Fin d⦄, a ≤ b → Sum.inl b ∈ T → Sum.inl a ∈ T
  flag : ∀ ⦃x y : Root d⦄, lo y ≤ lo x → hi x ≤ hi y → Sum.inr y ∈ T → Sum.inr x ∈ T

theorem columns_legal {J : Family} (hJ : Ideal d J) (i : ℕ) : Accessible (columns d i J) := by
  constructor
  · intro a b hab h
    exact point_mem.mpr (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hab) (point_mem.mp h))
  · intro x y hu hv hy
    exact flag_mem.mpr (hJ hu (ordered x) hv (hi y).isLt (flag_mem.mp hy))

def family (T : Finset (Col d)) : Family := fun a b =>
  ∃ x : Root d, Sum.inr x ∈ T ∧ (lo x).val = a ∧ (hi x).val = b

variable {T : Finset (Col d)}

theorem family_ideal (ht : Accessible T) : Ideal d (family T) := by
  rintro a b k h ha hk hh hb ⟨y, hy, rfl, rfl⟩
  let x : Root d := ⟨(⟨k, by omega⟩, ⟨h, by omega⟩), hk⟩
  exact ⟨x, ht.flag (x := x) ha hh hy, rfl, rfl⟩

theorem length_of_points (ht : Accessible T) :
    ∃ i ≤ d, ∀ a : Fin d, Sum.inl a ∈ T ↔ a.val < i := by
  let S := univ.filter fun a : Fin d => Sum.inl a ∈ T
  by_cases he : S.Nonempty
  · obtain ⟨b, hb, hmax⟩ := exists_max_image S Fin.val he
    refine ⟨b.val + 1, b.isLt, ?_⟩
    intro a
    exact ⟨fun ha => Nat.lt_succ_of_le (hmax a (mem_filter.mpr ⟨mem_univ _, ha⟩)),
      fun ha => ht.point (Nat.le_of_lt_succ ha) (mem_filter.mp hb).2⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    intro a
    exact ⟨fun ha => (he ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩).elim,
      fun ha => (Nat.not_lt_zero _ ha).elim⟩

theorem represent (ht : Accessible T) :
    ∃ i ≤ d, ∃ J, Ideal d J ∧ T = columns d i J := by
  obtain ⟨i, hi', he⟩ := length_of_points ht
  refine ⟨i, hi', family T, family_ideal ht, ?_⟩
  ext (a | x)
  · exact (he a).trans point_mem.symm
  · rw [flag_mem]
    constructor
    · exact fun hx => ⟨x, hx, rfl, rfl⟩
    · rintro ⟨y, hy, hu, hv⟩
      exact ht.flag (le_of_eq (Fin.ext hu)) (le_of_eq (Fin.ext hv.symm)) hy

end SharpProbe
end

/-! ### SharpWeights -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Charges ordered within the point and flag columns. -/

open Finset
variable {d i : ℕ} {J : Family} {c : Fin d → ℝ} {A B δ : ℝ}

def weights (c : Fin d → ℝ) (hn : ∀ a, 0 ≤ c a) (hm : Monotone c) : Costs (Col d) where
  first := Sum.elim c (fun _ => 0)
  second := Sum.elim (fun _ => 0) (fun x => c (hi x) - c (lo x))
  left := by
    rintro (a | x)
    · exact hn a
    · exact le_rfl
  right := by
    rintro (a | x)
    · exact le_rfl
    · exact sub_nonneg.mpr (hm (ordered x).le)

variable (hn : ∀ a, 0 ≤ c a) (hm : Monotone c)

theorem price_point (a : Fin d) :
    (weights c hn hm).quote A B (Sum.inl a) = A * c a := by
  simp [Costs.quote, weights]

theorem price_flag (x : Root d) :
    (weights c hn hm).quote A B (Sum.inr x) = B * c (hi x) - B * c (lo x) := by
  simp [Costs.quote, weights, mul_sub]

theorem charges_iff :
    Separates ((weights c hn hm).quote A B) (columns d i J) δ ↔
      PointCut i c A δ ∧ FlagCut J (fun a => B * c a) δ := by
  constructor
  · intro h
    constructor
    · intro a
      constructor
      · intro ha
        rw [← price_point (B := B) hn hm]
        exact h.1 _ (point_mem.mpr ha)
      · intro ha
        rw [← price_point (B := B) hn hm]
        exact h.2 _ (mt point_mem.mp (not_lt.mpr ha))
    intro a b hab
    let x : Root d := ⟨(a, b), hab⟩
    change (J a.val b.val → B * c (hi x) - B * c (lo x) ≤ 1 - δ) ∧
      (¬J a.val b.val → 1 ≤ B * c (hi x) - B * c (lo x))
    rw [← price_flag (A := A) hn hm]
    exact ⟨fun hj => h.1 _ (flag_mem.mpr hj), fun hj => h.2 _ (mt flag_mem.mp hj)⟩
  · rintro ⟨hp, hf⟩
    constructor
    · rintro (a | x) h
      · rw [price_point]
        exact (hp a).1 (point_mem.mp h)
      · rw [price_flag]
        exact (hf (ordered x)).1 (flag_mem.mp h)
    · rintro (a | x) h
      · rw [price_point]
        exact (hp a).2 (le_of_not_gt (mt point_mem.mpr h))
      · rw [price_flag]
        exact (hf (ordered x)).2 (mt flag_mem.mpr h)

theorem last_with_ties {V : Type} (q w : V → ℝ) {S : Finset V} (hs : S.Nonempty) :
    ∃ x ∈ S, (∀ a ∈ S, q a ≤ q x) ∧ (∀ a ∈ S, q x ≤ q a → w a ≤ w x) := by
  obtain ⟨y, hy, hmax⟩ := exists_max_image S q hs
  let T := S.filter fun a => q y ≤ q a
  have ht : T.Nonempty := ⟨y, mem_filter.mpr ⟨hy, le_rfl⟩⟩
  obtain ⟨x, hx, hw⟩ := exists_max_image T w ht
  obtain ⟨hsx, he⟩ := mem_filter.mp hx
  exact ⟨x, hsx, fun a ha => (hmax a ha).trans he,
    fun a ha h => hw a (mem_filter.mpr ⟨ha, he.trans h⟩)⟩

end SharpProbe
end

/-! ### SharpOrdered -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Ties may be resolved by the original weights, even at zero prices. -/

open Finset
variable {d : ℕ} {c : Fin d → ℝ} {A B : ℝ}

theorem deletions (hn : ∀ a, 0 ≤ c a) (hm : StrictMono c) (ha : 0 ≤ A) (hb : A ≤ B) :
    Removable Accessible ((weights c hn hm.monotone).quote A B) := by
  intro S hs he
  let w := weights c hn hm.monotone
  obtain ⟨x, hx, hmax, hlast⟩ := last_with_ties (w.quote A B) (w.quote 1 1) he
  refine ⟨x, hx, hmax, ?_, ?_⟩
  · intro a b hab h
    obtain ⟨hne, hs'⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨?_, hs.point hab hs'⟩
    rintro rfl
    have he : a < b := lt_of_le_of_ne hab (fun h => hne (by rw [h]))
    have hq := hlast _ hs'
    unfold w at hq
    rw [price_point, price_point, price_point, price_point, one_mul, one_mul] at hq
    exact (hm he).not_ge (hq (mul_le_mul_of_nonneg_left (hm he).le ha))
  intro a b hu hv h
  obtain ⟨hne, hs'⟩ := mem_erase.mp h
  refine mem_erase.mpr ⟨?_, hs.flag hu hv hs'⟩
  rintro rfl
  have hq := hlast _ hs'
  unfold w at hq
  rw [price_flag, price_flag, price_flag, price_flag] at hq
  have hh := hq (sub_le_sub (mul_le_mul_of_nonneg_left (hm.monotone hv) (ha.trans hb))
    (mul_le_mul_of_nonneg_left (hm.monotone hu) (ha.trans hb)))
  have h₁ := hm.monotone hu
  have h₂ := hm.monotone hv
  apply hne
  congr 1
  exact Subtype.ext (Prod.ext (hm.injective (by change c (lo b) = c (lo a); linarith))
    (hm.injective (by change c (hi b) = c (hi a); linarith)))

structure Spectrum (d : ℕ) where
  exponent : Fin d → ℝ
  pos : ∀ a, 0 < exponent a
  inc : StrictMono exponent

def Spectrum.cost (s : Spectrum d) :=
  weights s.exponent (fun a => (s.pos a).le) s.inc.monotone

theorem Spectrum.remove (s : Spectrum d) (ha : 0 ≤ A) (hb : A ≤ B) :
    Removable Accessible (s.cost.quote A B) := deletions _ s.inc ha hb

theorem Spectrum.test {δ : ℝ} (s : Spectrum d) {E : Finset (Col d)}
    (hδ : 0 < δ) (h : Accessible E) (he : E.Nonempty) (ha : 0 ≤ A) (hb : A ≤ B)
    (hs : Separates (s.cost.quote A B) E δ) :
    ∃ f, Question Accessible E s.cost δ f :=
  one_question hδ h he ha hb hs (s.remove ha hb)

theorem probe {E : Finset (Col d)} {δ : ℝ} (hd : 2 ≤ d)
    (h : Accessible E) (he : E.Nonempty) (hδ : 0 < δ) (hu : δ < gap d) :
    ∃ s : Spectrum d, ∃ f, Question Accessible E s.cost δ f := by
  obtain ⟨i, _, J, hJ, rfl⟩ := represent h
  obtain ⟨p, A, hp, hm, ha, h₁, h₂⟩ := mixed_spectrum hd hJ i hu
  let s : Spectrum d := ⟨p, hp, hm⟩
  refine ⟨s, s.test hδ h he ha.1 ha.2 ?_⟩
  apply (charges_iff _ _).mpr
  exact ⟨h₁, by simpa only [one_mul] using h₂⟩

end SharpProbe
end

/-! ### SharpRecovery -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The nominal probe theorem. Actual systems may perturb both
values by amounts included in the stated absolute error. -/

open Finset

variable {d : ℕ} {E : Finset (Col d)} {δ ε : ℝ}

def Spectrum.prediction (s : Spectrum d) (r : Table (Col d)) (S : Finset (Col d)) :=
  value s.cost (Free r) (s.cost.total S)

theorem flag_probe {J : Family} (hd : 2 ≤ d) (hJ : Ideal d J)
    (he : (columns d 0 J).Nonempty) (hδ : 0 < δ) (hu : δ < flagGap d) :
    ∃ s : Spectrum d, ∃ f, Question Accessible (columns d 0 J) s.cost δ f := by
  obtain ⟨p, hp, hm, hf⟩ := flag_spectrum hd hJ hu
  let s : Spectrum d :=
    ⟨fun a => p a + 1, fun a => by linarith [hp a], fun _ _ h => by linarith [hm h]⟩
  refine ⟨s, s.test (A := 1) (B := 1) hδ (columns_legal hJ 0) he zero_le_one le_rfl ?_⟩
  apply (charges_iff _ _).mpr
  constructor
  · intro a
    simp only [Nat.not_lt_zero, false_implies, Nat.zero_le, true_implies, one_mul, true_and]
    exact le_add_of_nonneg_left (hp a).le
  · simpa only [one_mul] using hf.shift 1

theorem menu (hd : 2 ≤ d) (hδ : 0 < δ) (hu : δ < gap d) :
    ∃ C : Finset (Col d) → Spectrum d, ∀ E, Accessible E → E.Nonempty →
      ∃ f, Question Accessible E (C E).cost δ f := by
  have aux (T : Finset (Col d)) :
      ∃ s : Spectrum d, Accessible T → T.Nonempty → ∃ f, Question Accessible T s.cost δ f := by
    by_cases h : Accessible T ∧ T.Nonempty
    · obtain ⟨s, hf⟩ := probe hd h.1 h.2 hδ hu
      exact ⟨s, fun _ _ => hf⟩
    let base : Spectrum d := ⟨fun a => a.val + (1 : ℝ), fun _ => by positivity, by
      intro a b hab
      exact add_lt_add_left (Nat.cast_lt.mpr hab) 1⟩
    exact ⟨base, fun ht he => (h ⟨ht, he⟩).elim⟩
  exact Classical.axiomOfChoice aux

theorem recover (hd : 2 ≤ d) (he : 0 ≤ ε) (hb : ε < gap d / 2) :
    ∃ C : Finset (Col d) → Spectrum d,
      ∀ r r', RankLaw r → RankLaw r' →
      (∀ T, Accessible T → T.Nonempty → ∀ S ⊆ T, S.Nonempty →
        ∃ y, |y - (C T).prediction r S| ≤ ε ∧ |y - (C T).prediction r' S| ≤ ε) →
      ∀ i J, Ideal d J → r (columns d i J) = r' (columns d i J) := by
  let δ := ε + gap d / 2
  obtain ⟨C, hC⟩ := menu (δ := δ) hd (by unfold δ; linarith) (by unfold δ; linarith)
  refine ⟨C, ?_⟩
  intro r r' hr hr' hdata i J hJ
  refine indistinguishable (C := fun T => (C T).cost) hC hr hr' ?_ (columns_legal hJ i)
  intro T hT ht S hS hs
  obtain ⟨y, hy, hy'⟩ := hdata T hT ht S hS hs
  have hlt : ε < δ / 2 := by unfold δ; linarith
  exact ⟨y, hy.trans_lt hlt, hy'.trans_lt hlt⟩

end SharpProbe
end
