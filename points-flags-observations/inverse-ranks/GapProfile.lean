import ProfileNecessity
import IntegerAndPositive
import NegativeCapacity
import TightHeights
import WindowCapacity
import SharpProbes

/-! ### ProfileClassify -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Exact spectrum of optimal cut margins in each finite dimension. -/

variable {d : ℕ} {δ : ℝ}

theorem sufficient (hd : 2 ≤ d) (h : Listed d δ) : Occurs d δ := by
  obtain ⟨hp, hu, hs⟩ := h
  rcases hs with ⟨b, hb, hd', he⟩ | ⟨b, m, hm, h₁, h₂, h₃, he⟩ |
    ⟨b, t, k, _, ht, hc, hk, ha, he⟩
  · exact integer_cases hd hp hb hd' he
  · exact positive_example hd hm h₁ h₂ h₃ hp hu he
  exact negative_example hd hk ha ht hc he

theorem classification (hd : 2 ≤ d) : Occurs d δ ↔ Listed d δ := by
  constructor
  · rintro ⟨i, _, J, hJ, rfl⟩
    exact necessary hd hJ i
  exact sufficient hd

end GapProfile
end

/-! ### ProfileUnique -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A short descent rules out rational collisions. If X = 1/δ and
nX is integral for n positive, then n(X-k) is a smaller positive
integer whose product with X is again integral. -/

def Quadratic (δ : ℝ) (b c : ℤ) := 1 - b*δ + c*δ^2 = 0

variable {δ : ℝ} {k : ℕ} {b c e f : ℤ}

theorem UnitWindow.descend (h : UnitWindow δ k) (hq : Quadratic δ b c)
    (n : ℕ) (hn : 0 < n) (p : ℤ) (he : δ*p = (n:ℝ)) : False := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hl : (k:ℝ)*n < p := by
      apply lt_of_mul_lt_mul_left _ h.pos.le
      linarith [mul_lt_mul_of_pos_right h.before hn']
    have hu : (p:ℝ) < ((k:ℝ)+1)*n := by
      apply lt_of_mul_lt_mul_left _ h.pos.le
      linarith [mul_lt_mul_of_pos_right h.after hn']
    have ha : (k:ℤ)*n < p := by exact_mod_cast hl
    have hb : p < ((k:ℤ)+1)*n := by exact_mod_cast hu
    rw [add_mul, one_mul] at hb
    let r := (p-(k:ℤ)*n).toNat
    have hr : 0 < r := by unfold r; omega
    have hr' : r < n := by unfold r; omega
    have hh : (r:ℝ) = (p:ℝ) - k*n := by
      exact_mod_cast (show (r:ℤ) = p-k*n by unfold r; omega)
    apply ih r hr' hr ((b-k)*p - c*n)
    rw [hh, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
    unfold Quadratic at hq
    linarith [congrArg (fun x : ℝ => x * p) hq,
      congrArg (fun x : ℝ => x * c * δ) he, congrArg (fun x : ℝ => x * k) he]

theorem UnitWindow.unrelated (h : UnitWindow δ k) (hq : Quadratic δ b c)
    {p q : ℤ} (he : δ*p = (q:ℝ)) : q = 0 ∧ p = 0 := by
  have aux (a t : ℤ) (hp : 0 < t) (ha : δ*a = (t:ℝ)) : False := by
    apply h.descend hq t.toNat (by omega) a
    rw [ha]
    exact_mod_cast (show t = (t.toNat:ℤ) by omega)
  have hz : q = 0 := by
    rcases lt_trichotomy q 0 with h₁ | h₁ | h₁
    · exact (aux (-p) (-q) (by omega) (by rw [Int.cast_neg, Int.cast_neg]; linarith)).elim
    · exact h₁
    exact (aux p q h₁ he).elim
  rw [hz, Int.cast_zero] at he
  exact ⟨hz, by exact_mod_cast (mul_eq_zero.mp he).resolve_left h.pos.ne'⟩

theorem UnitWindow.unique (h : UnitWindow δ k) (hq : Quadratic δ b c)
    (hr : Quadratic δ e f) : b = e ∧ c = f := by
  have hh : δ*((c-f:ℤ):ℝ) = ((b-e:ℤ):ℝ) := by
    apply mul_left_cancel₀ h.pos.ne'
    unfold Quadratic at hq hr
    rw [Int.cast_sub, Int.cast_sub]
    linarith
  obtain ⟨h₁, h₂⟩ := h.unrelated hq hh
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

theorem UnitWindow.nonintegral (h : UnitWindow δ k) {m : ℕ} (he : δ*m = 1) : False := by
  rcases le_or_gt m k with hm | hm
  · linarith [discount_order h.pos.le hm, h.before]
  have hh := discount_order h.pos.le (show k+1 ≤ m from hm)
  rw [Nat.cast_add, Nat.cast_one] at hh
  linarith [h.after]

end GapProfile
end

/-! ### ProfileFirst -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Parameters of an irrational reciprocal are unique. Hence the
lower bounds on the dimension are absolute, even if a different cut
or a different presentation of the same number is allowed. -/

variable {d k j b t : ℕ} {δ : ℝ}

theorem positive_window (hp : 0 < δ) (hu : δ ≤ 1) (ht : 0 < t) (hb : t+2 ≤ b)
    (he : 1-b*δ+t*δ^2 = 0) : UnitWindow δ (b-1) := by
  have h₁ : (t:ℝ)+2 ≤ b := by exact_mod_cast hb
  have h₂ : (0:ℝ) < t := by exact_mod_cast ht
  have h₃ : δ < 1 := hu.lt_of_ne fun h => by rw [h] at he; linarith
  have h₄ : 0 < 1-δ*t := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hu)
    linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  constructor
  · exact hp
  · exact h₃
  · rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [mul_pos hp h₄]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith [mul_pos h₂ (sq_pos_of_pos hp)]

theorem UnitWindow.same (h : UnitWindow δ k) (h' : UnitWindow δ j) : k = j := by
  have hle {a l : ℕ} (ha : UnitWindow δ a) (hl : UnitWindow δ l) : a ≤ l := by
    by_contra! hlt
    have h₁ := discount_order ha.pos.le (show l+1 ≤ a from hlt)
    rw [Nat.cast_add, Nat.cast_one] at h₁
    linarith [ha.before, hl.after]
  exact le_antisymm (hle h h') (hle h' h)

theorem integer_dimensions (hd : 2 ≤ d) (hp : 0 < δ) (hb : 0 < b)
    (he : δ*b = 1) :
    Occurs d δ ↔ b < d ∨ d = 2 ∧ b = 2 := by
  refine ⟨?_, fun h => integer_cases hd hp hb h he⟩
  intro h
  obtain ⟨_, hu, hs⟩ := (classification hd).mp h
  rcases hs with ⟨l, _, hl, hg⟩ | ⟨l, m, hm, h₁, _, _, hg⟩ |
      ⟨_, _, _, _, _, _, hw, _, _⟩
  · have hh : (b:ℝ) = l := mul_left_cancel₀ hp.ne' (he.trans hg.symm)
    rwa [show b = l by exact_mod_cast hh]
  · exact False.elim ((positive_window hp hu hm h₁ hg).nonintegral he)
  exact False.elim (hw.nonintegral he)

theorem positive_dimensions (hd : 2 ≤ d) (hp : 0 < δ) (hu : δ ≤ 1)
    (ht : 0 < t) (hb : t+2 ≤ b) (he : 1-b*δ+t*δ^2 = 0) :
    Occurs d δ ↔ max b (2*t) ≤ d := by
  refine ⟨?_, fun h => positive_example hd ht hb (max_le_iff.mp h).1
    (max_le_iff.mp h).2 hp hu he⟩
  intro h
  have hw := positive_window hp hu ht hb he
  have hq : Quadratic δ b t := by simpa [Quadratic] using he
  obtain ⟨_, _, hs⟩ := (classification hd).mp h
  rcases hs with ⟨_, _, _, hg⟩ | ⟨l, m, _, _, hl, hm, hg⟩ |
      ⟨l, m, _, _, _, _, _, _, hg⟩
  · exact False.elim (hw.nonintegral hg)
  · have hr : Quadratic δ l m := by simpa [Quadratic] using hg
    obtain ⟨h₁, h₂⟩ := hw.unique hq hr
    exact max_le (by omega) (by omega)
  have hr : Quadratic δ l (-(m:ℤ)) := by simpa [Quadratic, sub_eq_add_neg] using hg
  have := (hw.unique hq hr).2
  omega

theorem negative_dimensions (hd : 2 ≤ d) (hw : UnitWindow δ k)
    (ht : 0 < t) (he : 1-b*δ-t*δ^2 = 0) :
    Occurs d δ ↔ Capacity b k t ∧ b+2*t+1 ≤ d := by
  refine ⟨?_, fun h => negative_example hd hw h.1 ht h.2 he⟩
  intro h
  have hq : Quadratic δ b (-(t:ℤ)) := by simpa [Quadratic, sub_eq_add_neg] using he
  obtain ⟨_, _, hs⟩ := (classification hd).mp h
  rcases hs with ⟨_, _, _, hg⟩ | ⟨l, m, _, _, _, _, hg⟩ |
      ⟨l, m, j, _, _, hc, hj, ha, hg⟩
  · exact False.elim (hw.nonintegral hg)
  · have hr : Quadratic δ l m := by simpa [Quadratic] using hg
    have := (hw.unique hq hr).2
    omega
  have hr : Quadratic δ l (-(m:ℤ)) := by simpa [Quadratic, sub_eq_add_neg] using hg
  obtain ⟨h₁, h₂⟩ := hw.unique hq hr
  rw [show b = l by omega, show t = m by omega, hw.same hj]
  exact ⟨ha, hc⟩

end GapProfile
end

/-! ### ProfilePrior -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Exact noise threshold for one rank when the smaller accessible
ranks are supplied. This is a statement about the actual analytic
witnesses and all budgets of the two-price dimension formula. -/

open scoped Matrix.Norms.Operator
open Finset

variable {d i : ℕ} {J : Family} {E : Finset (Col d)} {ε : ℝ}

def GivenSubcuts (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    (∀ Y ∈ cell d, AnalyticAt ℝ F Y) → (∀ Y ∈ cell d, AnalyticAt ℝ G Y) →
    (∀ T ⊂ E, Accessible T → genericRank F T = genericRank G T) →
    (∀ s z, compatible F G s z ε) → genericRank F E = genericRank G E

theorem prior_suffices (hn : E.Nonempty) (he : 0 ≤ ε)
    (h : Distinguishes Set.univ E ε) : GivenSubcuts E ε := by
  obtain ⟨s, _, a, b, t, ha, hb, ht, hcut⟩ := h
  have hp : 0 < t := by linarith
  obtain ⟨f, hf, hg⟩ := s.test hp (positive_cut s ha hb hp hcut) hn ha hb hcut
  intro k l F G hF hG hknown data
  have hx := hf (genericRank F) (genericRank G) hknown
  obtain ⟨h₁, h₁'⟩ := generic_law hF
  obtain ⟨h₂, h₂'⟩ := generic_law hG
  obtain ⟨y, hy, hy'⟩ := data s (s.cost.total (f (genericRank F)))
  have hu := (hg _ h₁).2.2
  have hv := (hg _ h₂).2.2
  rw [h₁'] at hu
  rw [h₂', ← hx] at hv
  have hlt : ε < t / 2 := by linarith
  exact (hu y (hy.trans_lt hlt)).symm.trans (hv y (hy'.trans_lt hlt))

theorem prior_necessary (hn : E.Nonempty) (he : 0 ≤ ε)
    (hr : GivenSubcuts E ε) : Distinguishes Set.univ E ε := by
  by_contra h
  have hl (s : Spectrum d) : Limit s.cost E (2 * ε) := by
    intro a b t ha hb hh
    exact le_of_not_gt fun ht => h ⟨s, Set.mem_univ _, a, b, t, ha, hb, ht, hh⟩
  obtain ⟨F, G, ha, hF, hG, heq, hdata⟩ := hide hn (by positivity) hl
  have h₁ := fun Y (_ : Y ∈ cell d) => (ha Y).1
  have h₂ := fun Y (_ : Y ∈ cell d) => (ha Y).2
  apply hG
  apply (rank_agreement h₁ h₂ _).mp hF
  apply hr F G h₁ h₂
  · intro T hT _
    unfold genericRank height
    have hx : T.powerset.filter (chartFamily direction (cell d) F) =
        T.powerset.filter (chartFamily direction (cell d) G) := by
      apply filter_congr
      intro U hu
      apply heq
      rintro rfl
      exact hT.2 (mem_powerset.mp hu)
    rw [hx]
  intro s z
  simpa [compatible] using hdata s z

theorem distinguishes_iff (hd : 2 ≤ d) (hJ : Ideal d J)
    (hn : (columns d i J).Nonempty) (he : 0 ≤ ε) :
    Distinguishes Set.univ (columns d i J) ε ↔ 2*ε < bestGap d i J := by
  constructor
  · rintro ⟨s, _, A, B, t, ha, hb, ht, hs⟩
    obtain ⟨x, hx⟩ := hn
    have hu : t ≤ 1 := by linarith [hs.1 _ hx, s.cost.nonneg ha hb x]
    obtain ⟨t', hl, hh⟩ := exists_between ht
    have h' : t' ∈ Menu d i J :=
      ⟨by linarith, hh.trans_le hu, s, A, B, ha, hb,
        fun a h => by linarith [hs.1 a h], hs.2⟩
    exact hl.trans_le (less_best h')
  intro h
  obtain ⟨_, ⟨_, _, s, A, B, ha, hb, hs⟩, ht⟩ :=
    exists_lt_of_lt_csSup (s := Menu d i J) ⟨0, zero_item hd hJ i⟩ h
  exact ⟨s, Set.mem_univ _, A, B, _, ha, hb, ht, hs⟩

theorem sharp_noise (hd : 2 ≤ d) (hJ : Ideal d J)
    (hn : (columns d i J).Nonempty) (he : 0 ≤ ε) :
    GivenSubcuts (columns d i J) ε ↔ 2*ε < bestGap d i J :=
  (Iff.intro (prior_necessary hn he) (prior_suffices hn he)).trans
    (distinguishes_iff hd hJ hn he)

end GapProfile
end

/-! ### ProfileNoise -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Each number, including the maximal one, is the noise threshold
of a nonempty cut. The two-dimensional exception is kept in Listed. -/

variable {d i : ℕ} {J : Family} {δ r : ℝ}

def NoiseThreshold (d : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ E : Finset (Col d), Accessible E ∧ E.Nonempty ∧
    ∀ ε : ℝ, 0 ≤ ε → (GivenSubcuts E ε ↔ ε < r)

theorem empty_optimum (hd : 2 ≤ d) (hJ : Ideal d J)
    (he : columns d i J = ∅) : bestGap d i J = 1 := by
  let p : Fin d → ℝ := fun a => a.val + (1:ℝ)
  have hm : Monotone p := by
    intro a b hab
    exact add_le_add_left (by exact_mod_cast (show a.val ≤ b.val from hab)) _
  have hl : Layout i J p 1 1 := by
    refine ⟨hm, fun a => by unfold p; positivity, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · intro a
      constructor
      · intro h
        have h₁ : Sum.inl a ∈ columns d i J := point_mem.mpr h
        simp [he] at h₁
      intro _
      simp [p]
    intro a b hab
    constructor
    · intro h
      let x : Root d := ⟨(a, b), hab⟩
      have hx : Sum.inr x ∈ columns d i J := flag_mem.mpr h
      simp [he] at hx
    intro _
    have hh : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from hab)
    unfold p
    linarith
  exact le_antisymm (best_bounds hd hJ i).2 (lower_layout hd hJ le_rfl hl)

theorem nonempty_cut (hd : 2 ≤ d) (h : Occurs d δ) :
    ∃ i, ∃ J, Ideal d J ∧ (columns d i J).Nonempty ∧ bestGap d i J = δ := by
  obtain ⟨i, _, J, hJ, rfl⟩ := h
  rcases (columns d i J).eq_empty_or_nonempty with he | hn
  · let K : Family := fun _ _ => True
    have hK : Ideal d K := fun {_ _ _ _} _ _ _ _ _ => trivial
    have hl : Layout d K (fun _ : Fin d => 0) 0 1 := by
      refine ⟨monotone_const, fun _ => le_rfl, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · intro a
        simp [a.isLt, not_le.mpr a.isLt]
      intro _ _ _
      simp [K]
    let a : Fin d := ⟨0, by omega⟩
    rw [empty_optimum hd hJ he]
    exact ⟨d, K, hK, ⟨Sum.inl a, point_mem.mpr a.isLt⟩,
      le_antisymm (best_bounds hd hK d).2 (lower_layout hd hK le_rfl hl)⟩
  exact ⟨i, J, hJ, hn, rfl⟩

theorem noise_spectrum (hd : 2 ≤ d) : NoiseThreshold d r ↔ Listed d (2*r) := by
  constructor
  · rintro ⟨hp, E, hc, hn, hh⟩
    obtain ⟨i, _, J, hJ, rfl⟩ := represent hc
    have hu : bestGap d i J ≤ 2*r := le_of_not_gt fun hg =>
      lt_irrefl _ ((hh r hp.le).mp ((sharp_noise hd hJ hn hp.le).mpr hg))
    have h₀ : 0 ≤ bestGap d i J / 2 := by linarith [less_best (zero_item hd hJ i)]
    have hl : 2*r ≤ bestGap d i J := by
      by_contra! ht
      have he : GivenSubcuts (columns d i J) (bestGap d i J / 2) :=
        (hh _ h₀).mpr (by linarith)
      linarith [(sharp_noise hd hJ hn h₀).mp he]
    rw [← le_antisymm hu hl]
    exact necessary hd hJ i
  intro h
  obtain ⟨i, J, hJ, hn, he⟩ := nonempty_cut hd (sufficient hd h)
  refine ⟨by linarith [h.1], columns d i J, columns_legal hJ i, hn, ?_⟩
  intro ε hε
  rw [sharp_noise hd hJ hn hε, he]
  constructor <;> intro h' <;> linarith

end GapProfile
end
