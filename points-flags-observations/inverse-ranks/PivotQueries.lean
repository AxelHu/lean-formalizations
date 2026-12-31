import WalkPotentials
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean

/-! ### SharpGain -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! A deletion proof of the greedy rule. The induction compares gains
at every cap above the largest charge of a prefix. No distinctness of
charges or advance knowledge of the rank is required. -/

open Finset

variable {V : Type} [DecidableEq V]

abbrev Table (V : Type) := Finset V → ℕ

structure RankLaw (r : Table V) : Prop where
  bound : ∀ S, r S ≤ S.card
  mono : Monotone r
  subadd : ∀ S T, r (S ∪ T) ≤ r S + r T
  lift : ∀ ⦃S T⦄, S ⊆ T → r S = r T → ∀ a, r (insert a S) = r (insert a T)

def gain (q : V → ℝ) (z : ℝ) (U : Finset V) := ∑ i ∈ U, (z - q i)

variable {q : V → ℝ} {r : Table V} {E T P U : Finset V} {x : V}

theorem RankLaw.subset (hr : RankLaw r) (h : U ⊆ E) (hf : r E = E.card) :
    r U = U.card := by
  have ha := hr.subadd (E \ U) U
  rw [sdiff_union_of_subset h, hf] at ha
  have hb := hr.bound (E \ U)
  rw [card_sdiff_of_subset h] at hb
  have hc := card_le_card h
  have hd := hr.bound U
  omega

theorem RankLaw.step (hr : RankLaw r) (hx : x ∈ E) : r E ≤ r (E.erase x) + 1 := by
  have ha := hr.subadd {x} (E.erase x)
  rw [singleton_union, insert_erase hx] at ha
  have hb := hr.bound {x}
  rw [card_singleton] at hb
  omega

omit [DecidableEq V] in
theorem gain_change (q : V → ℝ) (z t : ℝ) (P : Finset V) :
    gain q z P = gain q t P + P.card * (z - t) := by
  simp only [gain, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem gain_erase (q : V → ℝ) (x : V) (U : Finset V) :
    gain q (q x) (U.erase x) = gain q (q x) U := by
  by_cases hx : x ∈ U
  · simpa [gain] using sum_erase_add U (fun i => q x - q i) hx
  rw [erase_eq_of_notMem hx]

structure Best (r : Table V) (q : V → ℝ) (E P : Finset V) : Prop where
  sub : P ⊆ E
  free : r P = P.card
  full : r E = P.card
  win : ∀ z, (∀ a ∈ E, q a ≤ z) → ∀ U ⊆ E, r U = U.card → gain q z U ≤ gain q z P

theorem Best.next (hr : RankLaw r) (hx : x ∈ E) (hmax : ∀ a ∈ E, q a ≤ q x)
    (h : Best r q (E.erase x) P) :
    Best r q E (if r E = r (E.erase x) then P else insert x P) := by
  let G := if r E = r (E.erase x) then P else insert x P
  have hp := h.sub.trans (erase_subset x E)
  have hn : x ∉ P := fun hx' => notMem_erase _ _ (h.sub hx')
  have aux : G ⊆ E ∧ r G = G.card ∧ r E = G.card ∧ gain q (q x) G = gain q (q x) P := by
    unfold G
    split
    · next he => exact ⟨hp, h.free, he.trans h.full, rfl⟩
    next he =>
      have hl := hr.lift h.sub (h.free.trans h.full.symm) x
      rw [insert_erase hx] at hl
      have hm := hr.mono (erase_subset x E)
      have ht := hr.step hx
      have hf := h.full
      rw [card_insert_of_notMem hn]
      refine ⟨insert_subset hx hp, by omega, by omega, ?_⟩
      unfold gain
      rw [sum_insert hn, sub_self, zero_add]
  obtain ⟨hg, hg', hnum, he⟩ := aux
  refine ⟨hg, hg', hnum, ?_⟩
  intro z hz U hu hf
  have hl := h.win (q x) (fun a ha => hmax a (erase_subset x E ha))
    (U.erase x) (erase_subset_erase x hu) (hr.subset (erase_subset x U) hf)
  rw [gain_erase, ← he] at hl
  have hcard : U.card ≤ G.card := by rw [← hf, ← hnum]; exact hr.mono hu
  rw [gain_change q z (q x) U, gain_change q z (q x) G]
  exact add_le_add hl (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (sub_nonneg.mpr (hz _ hx)))

end SharpProbe
end

/-! ### SharpPlan -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! A budget can be chosen using only accessible ranks. The family D
need not contain every subset, only a suitable deletion at each step. -/

open Finset

variable {V : Type} [DecidableEq V] {D : Finset V → Prop}
variable {q : V → ℝ} {E : Finset V}

def Removable (D : Finset V → Prop) (q : V → ℝ) : Prop :=
  ∀ S, D S → S.Nonempty → ∃ x ∈ S, (∀ a ∈ S, q a ≤ q x) ∧ D (S.erase x)

def Reads (D : Finset V → Prop) (E : Finset V) (f : Table V → Finset V) : Prop :=
  ∀ r r', (∀ T ⊆ E, D T → r T = r' T) → f r = f r'

theorem plan (hd : Removable D q) (hE : D E) :
    ∃ f : Table V → Finset V, Reads D E f ∧ ∀ r, RankLaw r → Best r q E (f r) := by
  induction E using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ => ∅, fun _ _ _ => rfl, ?_⟩
      intro r hr
      have he : r ∅ = (∅ : Finset V).card := Nat.eq_zero_of_le_zero (hr.bound _)
      refine ⟨Subset.rfl, he, he, ?_⟩
      intro z _ U hu _
      have := Finset.subset_empty.mp hu
      subst U
      exact le_rfl
    obtain ⟨x, hx, hm, ht⟩ := hd _ hE hs
    obtain ⟨f, hf, hg⟩ := ih _ (erase_ssubset hx) ht
    let g := fun r : Table V => if r S = r (S.erase x) then f r else insert x (f r)
    refine ⟨g, ?_, fun r hr => Best.next hr hx hm (hg r hr)⟩
    intro r r' h
    have he := hf r r' (fun T hT => h T (hT.trans (erase_subset _ _)))
    unfold g
    rw [he, h S Subset.rfl hE, h _ (erase_subset _ _) ht]

def ReadsPrior (D : Finset V → Prop) (E : Finset V) (f : Table V → Finset V) : Prop :=
  ∀ r r', (∀ T ⊂ E, D T → r T = r' T) → f r = f r'

theorem try_last (hd : Removable D q) (hE : D E) (hn : E.Nonempty) :
    ∃ x ∈ E, ∃ f : Table V → Finset V, (∀ a ∈ E, q a ≤ q x) ∧
      D (E.erase x) ∧ ReadsPrior D E f ∧ ∀ r, RankLaw r → Best r q (E.erase x) (f r) := by
  obtain ⟨x, hx, hm, ht⟩ := hd _ hE hn
  obtain ⟨f, hf, hg⟩ := plan hd ht
  refine ⟨x, hx, f, hm, ht, ?_, hg⟩
  intro r r' h
  exact hf r r' (fun T hT => h T (Finset.ssubset_of_subset_of_ssubset hT (erase_ssubset hx)))

end SharpProbe
end

/-! ### SharpValue -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The actual two-price infimum. No primal duality assumption is used.
The predicate I specifies the independent sets. -/

open Finset

structure Costs (V : Type) where
  first : V → ℝ
  second : V → ℝ
  left : ∀ a, 0 ≤ first a
  right : ∀ a, 0 ≤ second a

structure Allowance where
  point : ℝ
  flag : ℝ
  left : 0 ≤ point
  right : 0 ≤ flag

variable {V : Type} (c : Costs V) (I : Finset V → Prop) (z : Allowance)

def Costs.total (S : Finset V) : Allowance :=
  ⟨∑ i ∈ S, c.first i, ∑ i ∈ S, c.second i,
    sum_nonneg fun i _ => c.left i, sum_nonneg fun i _ => c.right i⟩

def Costs.quote (A B : ℝ) (a : V) := A * c.first a + B * c.second a

def Allowance.spend (A B : ℝ) := A * z.point + B * z.flag

def offers : Set ℝ := {u | ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧
    ∀ S, I S → z.spend A B + gain (c.quote A B) 1 S ≤ u}

def value := sInf (offers c I z)

theorem balance (S : Finset V) (A B : ℝ) :
    (c.total S).spend A B + gain (c.quote A B) 1 S = S.card := by
  simp only [Allowance.spend, Costs.total, gain, Costs.quote, sum_sub_distrib,
    sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
  ring

variable {I} [Fintype V]

theorem all_finite : (offers c I z).Nonempty := by
  refine ⟨Fintype.card V, 0, 0, le_rfl, le_rfl, ?_⟩
  intro S _
  simpa [gain, Costs.quote, Allowance.spend] using
    (Nat.cast_le (α := ℝ)).mpr (card_le_univ S)

omit [Fintype V] in
theorem charge_bounded (hI : I ∅) : BddBelow (offers c I z) := by
  refine ⟨0, ?_⟩
  rintro u ⟨A, B, ha, hb, h⟩
  have hf := h ∅ hI
  simp only [gain, sum_empty, add_zero, Allowance.spend] at hf
  exact (add_nonneg (mul_nonneg ha z.left) (mul_nonneg (ha.trans hb) z.right)).trans hf

omit [Fintype V] in
theorem offer_upper (hI : I ∅) {u : ℝ} (hu : u ∈ offers c I z) :
    value c I z ≤ u := csInf_le (charge_bounded c z hI) hu

theorem offer_lower {u : ℝ} (h : ∀ t ∈ offers c I z, u ≤ t) :
    u ≤ value c I z := le_csInf (all_finite c z) h

theorem accepted {S : Finset V} (hs : I S) :
    (S.card : ℝ) ≤ value c I (c.total S) := by
  apply offer_lower
  rintro t ⟨A, B, _, _, h⟩
  rw [← balance c S A B]
  exact h _ hs

end SharpProbe
end

/-! ### SharpPivot -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Test a single new rank. Spend for the last column even when it
would be dependent. In that case the optimum loses at least the gap. -/

open Finset

variable {V : Type} [DecidableEq V] {r : Table V} {q : V → ℝ}
variable {E P U : Finset V} {c : Costs V} {x : V} {A B δ : ℝ}

def Free (r : Table V) (U : Finset V) := r U = U.card

def Separates (q : V → ℝ) (E : Finset V) (δ : ℝ) : Prop :=
  (∀ a ∈ E, q a ≤ 1 - δ) ∧ (∀ a ∉ E, 1 ≤ q a)

theorem restrict_gain (hs : Separates q E δ) (U : Finset V) :
    gain q 1 U ≤ gain q 1 (U ∩ E) := by
  have h : (∑ a ∈ U \ (U ∩ E), (1 - q a)) ≤ 0 := by
    refine sum_nonpos ?_
    intro a ha
    obtain ⟨hu, he⟩ := mem_sdiff.mp ha
    exact sub_nonpos.mpr (hs.2 a (fun h => he (mem_inter.mpr ⟨hu, h⟩)))
  rw [sum_sdiff_eq_sub (inter_subset_left (s₁ := U) (s₂ := E))] at h
  exact sub_nonpos.mp h

theorem Best.envelope (h : Best r q E P) (hr : RankLaw r)
    (hδ : 0 ≤ δ) (hs : Separates q E δ) (hu : Free r U) :
    gain q 1 U ≤ gain q 1 P := by
  have hw : ∀ a ∈ E, q a ≤ 1 := fun a ha => (hs.1 a ha).trans (by linarith)
  exact (restrict_gain hs U).trans (h.win 1 hw _ inter_subset_right
    (hr.subset inter_subset_left hu))

theorem pivot_cap (hr : RankLaw r) (hδ : 0 ≤ δ) (ha : 0 ≤ A) (hb : A ≤ B)
    (hs : Separates (c.quote A B) E δ) (h : Best r (c.quote A B) E P)
    (z : Allowance) :
    value c (Free r) z ≤ z.spend A B + gain (c.quote A B) 1 P := by
  have h₀ : Free r ∅ := Nat.eq_zero_of_le_zero (hr.bound _)
  refine offer_upper c z h₀ ⟨A, B, ha, hb, ?_⟩
  intro U hU
  exact add_le_add_right (h.envelope hr hδ hs hU) _

variable [Fintype V]

theorem two_cases (hr : RankLaw r) (hδ : 0 ≤ δ) (ha : 0 ≤ A) (hb : A ≤ B)
    (hs : Separates (c.quote A B) E δ) (hx : x ∈ E)
    (hm : ∀ a ∈ E, c.quote A B a ≤ c.quote A B x)
    (h : Best r (c.quote A B) (E.erase x) P) :
    let S := insert x P
    let v := value c (Free r) (c.total S)
    (r E = P.card ∧ v ≤ (S.card : ℝ) - δ) ∨
      (r E = S.card ∧ v = S.card ∧ S.card = P.card + 1) := by
  have he := h.next hr hx hm
  have hn : x ∉ P := fun hp => notMem_erase _ _ (h.sub hp)
  have hbal := balance c (insert x P) A B
  by_cases hj : r E = r (E.erase x)
  · rw [if_pos hj] at he
    refine Or.inl ⟨he.full, ?_⟩
    have hu := pivot_cap hr hδ ha hb hs he (c.total (insert x P))
    unfold gain at hbal hu
    rw [sum_insert hn] at hbal
    linarith [hs.1 x hx]
  · rw [if_neg hj] at he
    have hu := pivot_cap hr hδ ha hb hs he (c.total (insert x P))
    have hl := accepted c (I := Free r) (S := insert x P) he.free
    rw [hbal] at hu
    exact Or.inr ⟨he.full, le_antisymm hu hl, card_insert_of_notMem hn⟩

end SharpProbe
end

/-! ### SharpDecode -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! The algorithm asks one question at each nonempty accessible set.
Its next budget is independent of all still unknown ranks. -/

open Finset

variable {V : Type} [DecidableEq V] [Fintype V]
variable {E P : Finset V} {c : Costs V} {D : Finset V → Prop} {A B δ : ℝ}

def decode (S : Finset V) (δ y : ℝ) : ℕ :=
  if y < (S.card : ℝ) - δ / 2 then S.card - 1 else S.card

def Question (D : Finset V → Prop) (E : Finset V) (c : Costs V)
    (δ : ℝ) (f : Table V → Finset V) : Prop :=
  ReadsPrior D E f ∧ ∀ r, RankLaw r →
    f r ⊆ E ∧ (f r).Nonempty ∧
    ∀ y : ℝ, |y - value c (Free r) (c.total (f r))| < δ / 2 →
      decode (f r) δ y = r E

theorem one_question (hδ : 0 < δ) (hE : D E) (hn : E.Nonempty)
    (ha : 0 ≤ A) (hb : A ≤ B)
    (hs : Separates (c.quote A B) E δ)
    (hd : Removable D (c.quote A B)) :
    ∃ f, Question D E c δ f := by
  obtain ⟨x, hx, f, hm, _, hprior, hg⟩ := try_last hd hE hn
  refine ⟨fun r => insert x (f r), ?_, ?_⟩
  · intro r r' h
    exact congrArg (insert x) (hprior r r' h)
  intro r hr
  have h := hg r hr
  refine ⟨insert_subset hx (h.sub.trans (erase_subset _ _)), insert_nonempty _ _, ?_⟩
  intro y hy
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  have ho : x ∉ f r := fun h' => notMem_erase _ _ (h.sub h')
  unfold decode
  rcases two_cases hr hδ.le ha hb hs hx hm h with ⟨he, ht⟩ | ⟨he, ht, _⟩
  · rw [if_pos (by linarith), he, card_insert_of_notMem ho]
    omega
  · rw [if_neg (by linarith), he]

omit [Fintype V] in
theorem indistinguishable {C : Finset V → Costs V} {r r' : Table V}
    (h : ∀ T, D T → T.Nonempty → ∃ f, Question D T (C T) δ f)
    (hr : RankLaw r) (hr' : RankLaw r')
    (data : ∀ T, D T → T.Nonempty → ∀ S ⊆ T, S.Nonempty →
      ∃ y, |y - value (C T) (Free r) ((C T).total S)| < δ / 2 ∧
           |y - value (C T) (Free r') ((C T).total S)| < δ / 2)
    (hE : D E) : r E = r' E := by
  induction E using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact (Nat.eq_zero_of_le_zero (hr.bound _)).trans
        (Nat.eq_zero_of_le_zero (hr'.bound _)).symm
    obtain ⟨f, hf, hg⟩ := h T hE hn
    have he := hf r r' ih
    obtain ⟨hsub, hne, hv⟩ := hg r hr
    obtain ⟨y, hy, hy'⟩ := data T hE hn _ hsub hne
    have hw := (hg r' hr').2.2
    rw [← he] at hw
    exact (hv y hy).symm.trans (hw y hy')

end SharpProbe
end

/-! ### SharpComparison -/

noncomputable section

open scoped Classical

namespace SharpProbe

/-! Exact directed discrepancy between any two menus, at a fixed
spectrum. Some budget of an independent set on the first side
attains the largest directed difference. -/

open Finset
variable {V : Type} [Fintype V] {c : Costs V} {I J : Finset V → Prop} {δ : ℝ}

theorem compare_all (hI : I ∅) (hJ : J ∅)
    (h : ∀ U, I U → (U.card : ℝ) - value c J (c.total U) ≤ δ) (z : Allowance) :
    value c I z - value c J z ≤ δ := by
  rw [sub_le_comm]
  apply offer_lower
  rintro u ⟨A, B, ha, hb, hh⟩
  rw [sub_le_iff_le_add]
  refine offer_upper c z hI ⟨A, B, ha, hb, ?_⟩
  intro U hu
  have h₁ : value c J (c.total U) ≤ (c.total U).spend A B + (u - z.spend A B) := by
    refine offer_upper _ _ hJ ⟨A, B, ha, hb, ?_⟩
    intro W hw
    linarith [hh W hw]
  linarith [h U hu, balance c U A B]

theorem finite_comparison (hI : I ∅) (hJ : J ∅) :
    (∀ z, value c I z - value c J z ≤ δ) ↔
      ∀ U, I U → (U.card : ℝ) - value c J (c.total U) ≤ δ := by
  refine ⟨fun h U hu => ?_, fun h => compare_all hI hJ h⟩
  linarith [h (c.total U), accepted c hu]

theorem largest_difference (c : Costs V) (hI : I ∅) (hJ : J ∅) :
    ∃ U, I U ∧ value c I (c.total U) = U.card ∧
      ∀ z, value c I z - value c J z ≤
        value c I (c.total U) - value c J (c.total U) := by
  let K := univ.filter I
  have he : K.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, hI⟩⟩
  obtain ⟨U, hu, hmax⟩ := exists_max_image K
    (fun S => (S.card : ℝ) - value c J (c.total S)) he
  have ht := (mem_filter.mp hu).2
  have hp := accepted c ht
  have h := compare_all hI hJ (δ := (U.card : ℝ) - value c J (c.total U))
    (fun S hs => hmax S (mem_filter.mpr ⟨mem_univ _, hs⟩))
  have heq : value c I (c.total U) = U.card := by linarith [h (c.total U)]
  exact ⟨U, ht, heq, by rw [heq]; exact h⟩

end SharpProbe
end
