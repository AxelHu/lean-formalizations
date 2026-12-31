import OptimalCuts
import WindowCapacity

/-! ### ProfileHeights -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! An index bound on the drop to the least vertex. The path to the
next vertex occupies a long list. Its cost at discount one gives a lower
bound valid even for vertices suppressed from its word. -/

variable {d : ℕ} {J : Family} {δ : ℝ} {p : Fin d → ℝ}
variable {x y z o : Fin d} {w : Word} {S : Set ℝ}

theorem unit_fees (J : Family) (h : δ ≤ 1) (l : List (Fin d)) (y : Fin d) :
    run (tax J 1) l y ≤ run (tax J δ) l y := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    rw [run, run]
    apply add_le_add _ ih
    unfold tax
    split_ifs <;> linarith

theorem unit_alternative (J : Family) (l : List (Fin d)) (y : Fin d) :
    run (tax J 1) l y ≤ 0 ∨ (d:ℝ)+2-l.length ≤ run (tax J 1) l y := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    rw [run, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases ih with ih | ih
    · have he : tax J 1 a (l.headD y) ≤ 0 ∨ tax J 1 a (l.headD y) = d+1 := by
        unfold tax
        split_ifs <;> norm_num
      rcases he with he | he
      · left; linarith
      right; linarith [walk_lower J (δ := 1) le_rfl l y]
    right; linarith [initial_cost J (δ := 1) le_rfl a (l.headD y)]

theorem lower_on_path {l : List (Fin d)} (hp : Feasible (tax J δ) p)
    (hu : δ ≤ 1) (hy : p y = run (tax J δ) l y) (ht : p y ≤ 1)
    (hn : l.Nodup) (hz : z ∈ y :: l) :
    run (tax J 1) l y ≤ p z := by
  rcases List.mem_cons.mp hz with rfl | hz
  · exact (unit_fees J hu l _).trans hy.ge
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hz
  have hl : (a ++ z :: b).length ≤ d := by simpa using hn.length_le_card
  rw [List.length_append] at hl
  have hh : (a.length:ℝ) + (z :: b).length ≤ d := by exact_mod_cast hl
  have hg := hp.travel (z :: b) y
  rw [List.headD_cons] at hg
  rw [run_cat, List.headD_cons] at hy ⊢
  rcases unit_alternative J (z :: b) y with he | he
  · linarith [unit_fees J hu a z]
  linarith [walk_lower J hu a z, unit_fees J hu (z :: b) y]

theorem Route.cannot_skip {u v a b : ℝ} (h : Route δ S u v w)
    (hu : δ ≤ 1) (hn : NextValue S a b) (ha : b ≤ u) (hb : v ≤ a) :
    b - a ≤ 1 := by
  induction w generalizing u with
  | nil =>
    have he := h.finish
    simp [total, net, forward] at he
    linarith
  | cons e l ih =>
    rcases hn _ h.rest.start with h₁ | h₁
    · have hc : -1 ≤ step δ e := by cases e <;> simp [step]; linarith
      linarith
    exact ih h.rest h₁

theorem consecutive (hm : Monotone p) (he : x.val+1 = y.val) :
    NextValue (Set.range p) (p x) (p y) := by
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a x with h | h
  · exact Or.inl (hm h)
  exact Or.inr (hm (by change y.val ≤ a.val; change x.val < a.val at h; omega))

theorem to_bottom (hm : Monotone p) (ho : o.val = 0)
    (h : Route δ (Set.range p) (p x) (p o) w) (hu : δ ≤ 1)
    (hz : z ≤ x) : p z ≤ p o + z.val := by
  suffices hh : ∀ (n : ℕ) (a : Fin d), a.val = n → a ≤ x → p a ≤ p o + a.val from
    hh z.val z rfl hz
  intro n
  induction n with
  | zero =>
    intro a ha _
    rw [show a = o by ext; omega, ho]
    simp
  | succ n ih =>
    intro a ha hx
    let b : Fin d := ⟨n, by omega⟩
    have hb : b.val + 1 = a.val := ha.symm
    have hl : b ≤ a := by change b.val ≤ a.val; omega
    have he := h.cannot_skip hu (consecutive hm hb) (hm hx)
      (hm (by change o.val ≤ b.val; omega))
    have hm' := ih b rfl (hl.trans hx)
    rw [← hb, Nat.cast_add, Nat.cast_one]
    linarith

theorem reach_bound {l : List (Fin d)} {m : ℕ}
    (hp : Feasible (tax J δ) p) (hu : δ ≤ 1) (ho : o.val = 0) (hx : p x = 0)
    (h : Route δ (Set.range p) (p x) (p o) w)
    (hy : p y = run (tax J δ) l y) (ht : p y ≤ 1)
    (hn : l.Nodup) (he : y ∉ l) (hl : 2*m ≤ l.length+1)
    (hf : run (tax J 1) l y = 1 - m) (hm : 0 < m) :
    1 + m - p o ≤ (d:ℝ) := by
  obtain ⟨z, hz, hz'⟩ := early hn he
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (z.val:ℝ) + 2*m ≤ d := by exact_mod_cast (show z.val + 2*m ≤ d by omega)
  have hp' := (ordered_potential hp).1
  rcases le_total z x with hzx | hzx
  · linarith [lower_on_path hp hu hy ht hn hz, to_bottom hp' ho h hu hzx]
  have hzx' : (x.val:ℝ) ≤ z.val := by exact_mod_cast (show x.val ≤ z.val from hzx)
  linarith [to_bottom hp' ho h hu le_rfl]

end GapProfile
end

/-! ### ProfileEndpoints -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! At a nonintegral inverse optimum the first word has net one,
and the second ends at the least height. Keep both length bounds. -/

variable {d i m : ℕ} {J : Family} {δ : ℝ} {p : Fin d → ℝ}
variable {o x y : Fin d} {S : Set ℝ} {w : Word}

structure Endpoints (d : ℕ) (δ : ℝ) (S : Set ℝ) (m : ℕ) (w : Word) : Prop where
  pos : 0 < m
  fits : 2*m ≤ d
  lower : δ < 1-δ*m
  next : NextValue S 0 (1-δ*m)
  path : Descent δ S w
  size : w.length < d
  reach : 1 + m - total δ w ≤ d
  price : δ * (-total δ w) = (1-δ)*(1-δ*m)

theorem Active.sharp (ha : Active d i J δ) (hs : Tests d i J δ)
    (hp : 0 < δ) (hu : δ < 1) :
    ∃ o x y : Fin d, Cross i J o x y ∧
      ∃ p : Fin d → ℝ, p x = 0 ∧ Feasible (tax J δ) p ∧
      (∀ z, Tight (tax J δ) p x z) ∧ δ ≤ p y ∧
      (δ = p y ∨ δ * (-p o) = (1-δ)*p y) := by
  obtain ⟨o, x, y, hc, l, hl, r, hr, he⟩ := ha
  obtain ⟨p, hx, hf, ht⟩ := potential hs.cycles x
  obtain ⟨a, ha, _, hA⟩ := ht y
  obtain ⟨b, hb, _, hB⟩ := ht o
  have h₁ := hf.travel l y
  have h₂ := hf.travel r o
  rw [hl.2, hx, zero_add] at h₁
  rw [hr.2, hx, zero_add] at h₂
  obtain ⟨h₃, h₄⟩ := hs.joint hc a ha b hb
  rw [← hA] at h₃ h₄
  rw [← hB] at h₄
  refine ⟨o, x, y, hc, p, hx, hf, ht, h₃, ?_⟩
  rcases he with he | he
  · left; linarith
  right
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_left h₂ hp.le]

theorem endpoints_of_active (ha : Active d i J δ) (hs : Tests d i J δ)
    (hp : 0 < δ) (hu : δ < 1) (hn : ¬ Reciprocal d δ) :
    ∃ S m w, Endpoints d δ S m w := by
  obtain ⟨o, x, y, hc, p, hx, hf, ht, hy, he⟩ := ha.sharp hs hp hu
  obtain ⟨hm, hF⟩ := ordered_potential hf
  have hS := spread_range hm hF hu.le
  have hN := consecutive hm (hc.1.before.trans hc.1.after.symm)
  have ho (z : Fin d) : p o ≤ p z := by
    apply hm
    change o.val ≤ z.val
    rw [hc.1.first]
    exact Nat.zero_le _
  have hY := (hF hc.1.order).1 hc.2
  obtain ⟨l, hl, hly, hL⟩ := ht y
  obtain ⟨r, hr, hro, hR⟩ := ht o
  have h₁ : l.length + 1 ≤ d := by
    simpa using (List.nodup_cons.mpr ⟨hly, hl.1⟩).length_le_card
  have h₂ : r.length + 1 ≤ d := by
    simpa using (List.nodup_cons.mpr ⟨hro, hr.1⟩).length_le_card
  obtain ⟨v, hv, hv', ha⟩ :=
    short_route hf hu.le hl (by linarith) (by linarith)
  obtain ⟨w, hw, hw', _⟩ :=
    short_route hf hu.le hr (by linarith) (by linarith [ho x])
  have hk := (single_turn hv hp hS (by linarith) hN).resolve_right
    (fun h => hn (h.more (by omega)))
  let m := forward v
  have hvL : 2*m = v.length+1 := by unfold m; unfold net at hk; omega
  have hm' : 0 < m := by omega
  have hV (t : ℝ) : run (tax J t) l y = 1-t*m := by rw [ha, total, hk, Int.cast_one]
  have hU : p y = 1-δ*m := hL.trans (hV δ)
  have hD : δ < p y := hy.lt_of_ne fun h =>
    hn ⟨m+1, by omega, by rw [Nat.cast_add, Nat.cast_one]; linarith⟩
  have hT : total δ w = p o := by simpa [hx] using hw.finish
  have hB := reach_bound hf hu.le hc.1.first hx hw hL (by linarith)
    hl.1 hly (m := m) (by omega) (by simpa using hV 1) hm'
  have hP := he.resolve_left hD.ne
  rw [hx, hU] at hN
  refine ⟨Set.range p, m, w, hm', by omega, by linarith, hN, ?_,
    by omega, by rwa [hT], by rwa [hT, ← hU]⟩
  refine ⟨hS, by rwa [hT, ← hx], ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hT.le.trans (ho z)

end GapProfile
end

/-! ### ProfileWindow -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The strict integer window records the floor of the inverse
without division. The two-dimensional endpoint needs separate care. -/

variable {d i k m : ℕ} {J : Family} {δ : ℝ}

theorem above_integer (hd : 3 ≤ d) (he : gap d ≤ δ) : 1 < δ*d := by
  have h := (available (show 2 ≤ d by omega)).pos
  have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)
  nlinarith [root hd, sq_pos_of_pos h]

theorem make_window (hd : 2 ≤ d) (he : gap d ≤ δ)
    (hu : δ < 1) (hn : ¬ Reciprocal d δ) : ∃ k, UnitWindow δ k := by
  have hp := (available hd).pos.trans_le he
  have hh : 1 ≤ δ*d := by
    rcases hd.eq_or_lt with h | h
    · subst d
      norm_num [gap] at he ⊢
      linarith
    exact (above_integer h he).le
  let S := (Finset.range d).filter (fun n : ℕ => δ * (n:ℝ) < 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  let k := S.max' hS
  have hk : k ∈ S := Finset.max'_mem _ _
  obtain ⟨hk', hk''⟩ := Finset.mem_filter.mp hk
  have hkd := Finset.mem_range.mp hk'
  refine ⟨k, hp, hu, hk'', ?_⟩
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_one]
  by_contra! h
  have h' := h.lt_of_ne fun h₁ => hn ⟨k+1, by omega, h₁⟩
  have hlt : k+1 < d := by
    by_contra! hle
    apply not_lt_of_ge hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hp.le) h'
  have ha : k+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h'⟩
  exact (Nat.lt_irrefl k) (Finset.le_max' S _ ha)

theorem UnitWindow.inside (h : UnitWindow δ k) (hu : δ < 1-δ*m) : m < k := by
  by_contra! ht
  linarith [h.after, mul_le_mul_of_nonneg_left
    (show (k:ℝ) ≤ m by exact_mod_cast ht) h.pos.le]

end GapProfile
end

/-! ### ProfileNecessary -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The parameter ranges involve integers only. The inequalities on δ
choose the prescribed root, and the strict integer window excludes
square discriminants from the last class. -/

def Listed (d : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ (
    (∃ b : ℕ, 0 < b ∧ (b < d ∨ d = 2 ∧ b = 2) ∧ δ*b = 1) ∨
    (∃ b c : ℕ, 0 < c ∧ c+2 ≤ b ∧ b ≤ d ∧ 2*c ≤ d ∧
      1 - b*δ + c*δ^2 = 0) ∨
    (∃ b h k : ℕ, 3 ≤ b ∧ 0 < h ∧ b+2*h+1 ≤ d ∧
      UnitWindow δ k ∧ Capacity b k h ∧ 1 - b*δ - h*δ^2 = 0))

variable {d i b m k : ℕ} {J : Family} {δ : ℝ} {S : Set ℝ} {w : Word}

theorem Endpoints.quadratic (h : Endpoints d δ S m w)
    (hb : (b:ℤ) = 1 + m - net w) :
    1 - b*δ + ((m:ℝ) - forward w)*δ^2 = 0 := by
  have h' : (b:ℝ) = 1 + m - net w := by exact_mod_cast hb
  have ht := h.price
  unfold total at ht
  rw [h']
  linarith

theorem Endpoints.classify (h : Endpoints d δ S m w) (hk : UnitWindow δ k)
    (hn : ¬ Reciprocal d δ) : Listed d δ := by
  have hp := hk.pos
  refine ⟨hp, hk.small.le, Or.inr ?_⟩
  rcases le_or_gt (forward w) m with he | he
  · left
    let b := 1+m+w.length-2*forward w
    have hw : forward w ≤ w.length := List.count_le_length
    have hb : (b:ℤ) = 1 + m - net w := by unfold b net; omega
    have hb' : (b:ℝ) = 1 + m - net w := by exact_mod_cast hb
    have hd : b ≤ d := by
      have hh := h.reach
      unfold total at hh
      have hh' : (b:ℝ) ≤ d := by
        linarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (forward w))]
      exact_mod_cast hh'
    have hc := h.quadratic hb
    have h₁ : forward w < m := he.lt_of_ne fun he' => by
      rw [he'] at hc
      exact hn ⟨b, hd, by linarith⟩
    let c := m - forward w
    have h₂ : (c:ℝ) = m - (forward w:ℝ) := Nat.cast_sub he
    rw [← h₂] at hc
    have h₃ : m+2 ≤ b := by
      have h₄ : (m:ℝ) + 1 < b := by
        apply lt_of_mul_lt_mul_left _ hp.le
        linarith [h.lower, mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sq_nonneg δ)]
      have h₅ : m+1 < b := by exact_mod_cast h₄
      omega
    exact ⟨b, c, by unfold c; omega, by unfold c; omega, hd,
      by have := h.fits; unfold c; omega, hc⟩
  right
  let t := forward w - m
  have ht : forward w = m + t := by unfold t; omega
  have ht' : 0 < t := by omega
  obtain ⟨b, hb, ha, hl⟩ :=
    h.path.room hk h.next (hk.inside h.lower) h.pos ht
  have he := h.quadratic hb
  rw [ht, Nat.cast_add] at he
  exact ⟨b, t, k, ha.bound ht', ht', by have := h.size; have := h.pos; omega,
    hk, ha, by linarith⟩

theorem necessary (hd : 2 ≤ d) (hJ : Ideal d J) (i : ℕ) :
    Listed d (bestGap d i J) := by
  let δ := bestGap d i J
  obtain ⟨hl, hu⟩ := best_bounds hd hJ i
  have hp := (available hd).pos.trans_le hl
  by_cases hn : Reciprocal d δ
  · obtain ⟨b, hb, he⟩ := hn
    have hb' : 0 < b := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
    refine ⟨hp, hu, Or.inl ⟨b, hb', ?_, he⟩⟩
    rcases hb.eq_or_lt with rfl | ht
    · rcases hd.eq_or_lt with h | h
      · exact Or.inr ⟨h.symm, h.symm⟩
      exact False.elim ((above_integer h hl).ne' he)
    exact Or.inl ht
  have h' : δ < 1 := hu.lt_of_ne fun h => hn ⟨1, by omega, by simp [δ, h]⟩
  obtain ⟨k, hk⟩ := make_window hd hl h' hn
  obtain ⟨_, _, _, h⟩ := endpoints_of_active (active_boundary hd hJ rfl h' hn)
    (optimal_tests hd hJ i) hp h' hn
  exact h.classify hk hn

end GapProfile
end
