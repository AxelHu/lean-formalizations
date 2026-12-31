import TightHeights
import WindowCapacity

/-! ### ProfilePair -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A group with r turns visits two consecutive integer layers.
A turn first drops a unit and then recovers 1-δ. The final unit
drop puts the endpoint at the minimum. -/

variable {δ a : ℝ} {r k : ℕ} {P Q : ℝ → Prop} {x y : ℝ}

theorem Trail.weaken (h : Trail δ P r x y) (g : ∀ v, P v → Q v) :
    Trail δ Q r x y := by
  obtain ⟨S, hc, hl, hs⟩ := h
  exact ⟨S, hc, hl, fun v hv => g v (hs v hv)⟩

def GroupSite (δ a : ℝ) (r : ℕ) (v : ℝ) :=
  Layer δ a r v ∧ a-1-δ*r ≤ v ∧ v ≤ a

theorem turns (hp : 0 < δ) (a : ℝ) (r : ℕ) :
    Trail δ (GroupSite δ a r) (r*2+1) a (a-1-δ*r) := by
  let v := fun j : ℕ => a-δ*j
  let w := fun j : ℕ => a-1-δ*j
  have h₁ (j : ℕ) (hj : j ≤ r) : GroupSite δ a r (v j) := by
    have h := discount_order hp.le hj
    have he := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) j)
    exact ⟨⟨0, j, hj, by simp [v]⟩, by unfold v; linarith, by unfold v; linarith⟩
  have h₂ (j : ℕ) (hj : j ≤ r) : GroupSite δ a r (w j) := by
    have h := discount_order hp.le hj
    have he := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) j)
    exact ⟨⟨-1, j, hj, by simp [w, sub_eq_add_neg]⟩,
      by unfold w; linarith, by unfold w; linarith⟩
  have hs (j : ℕ) (hj : j < r) : Trail δ (GroupSite δ a r) 2 (v j) (v (j+1)) := by
    have ht := Trail.edge (δ := δ) (h₁ j hj.le) (h₂ j hj.le) (Or.inr (by unfold v w; ring))
    exact ht.join (Trail.edge (h₂ j hj.le) (h₁ (j+1) hj) (Or.inl (by
      unfold v w
      rw [Nat.cast_add, Nat.cast_one]
      ring)))
  have hh := Trail.repeat v (h₁ 0 (by omega)) hs
  rw [show v 0 = a by simp [v]] at hh
  exact hh.join (Trail.edge (h₁ r le_rfl) (h₂ r le_rfl) (Or.inr (by unfold v; ring)))

theorem UnitWindow.fits (h : UnitWindow δ k) (hr : r < k) : δ*r ≤ 1-δ := by
  have hh := discount_order h.pos.le (show r+1 ≤ k from hr)
  rw [Nat.cast_add, Nat.cast_one] at hh
  linarith [h.before]

theorem Layer.one_more (h : Layer δ (-δ) r x) : Layer δ 0 (r+1) x := by
  obtain ⟨n, j, hj, rfl⟩ := h
  exact ⟨n, j+1, by omega, by rw [Nat.cast_add, Nat.cast_one]; ring⟩

end GapProfile
end

/-! ### ProfileEntry -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The first two steps are shared with the path to the sole
positive height. Odd parity puts more turns in this first group. -/

def Entry (δ z : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset ℝ, S.card ≤ n+1 ∧ Spread δ (S : Set ℝ) ∧
    NextValue (S : Set ℝ) 0 (1-δ) ∧ (∀ a ∈ S, z ≤ a) ∧
    Link δ S 0 (1-δ) ∧ Link δ S 0 z

variable {δ z : ℝ} {k n r m : ℕ}

def InitialSite (δ z : ℝ) (m : ℕ) (x : ℝ) :=
  Layer δ 0 m x ∧ z ≤ x ∧ (x ≤ 0 ∨ 1-δ ≤ x)

theorem begin_entry (h : UnitWindow δ k) (hp : 0 < m) (hm : m < k) (hz : z ≤ -δ)
    (ht : Trail δ (InitialSite δ z m) n (-δ) z) : Entry δ z (2+n) := by
  let P := InitialSite δ z m
  have h₁ := h.pos
  have h₂ := h.small
  have ha : P 0 := ⟨⟨0, 0, by omega, by simp⟩, by linarith, Or.inl le_rfl⟩
  have hb : P (1-δ) := ⟨⟨1, 1, hp, by simp⟩, by linarith, Or.inr le_rfl⟩
  have hc : P (-δ) := ⟨⟨0, 1, hp, by simp⟩, hz, Or.inl (by linarith)⟩
  have hA := Trail.edge (δ := δ) ha hb (Or.inl (sub_zero _))
  have hB := Trail.edge (δ := δ) hb hc (Or.inr (by ring))
  obtain ⟨S, hS, hu, hd, hs⟩ := hA.fork (Trail.still hb) (hB.join ht)
  refine ⟨S, by omega, ?_, fun a hv => (hs a hv).2.2,
    fun a hv => (hs a hv).2.1, hu, hd⟩
  exact fun a ha b hb => (hs a ha).1.safe (hs b hb).1 h.pos.le (h.fits hm)

theorem short_entry (h : UnitWindow δ k) (hk : 1 < k) : Entry δ (-δ) 2 := by
  have he : InitialSite δ (-δ) 1 (-δ) :=
    ⟨⟨0, 1, le_rfl, by simp⟩, le_rfl, Or.inl (neg_nonpos.mpr h.pos.le)⟩
  exact begin_entry h (by omega) hk le_rfl (Trail.still he)

theorem long_entry (h : UnitWindow δ k) (hr : r+1 < k) :
    Entry δ (-δ-1-δ*r) (2+(r*2+1)) := by
  have ht := turns h.pos (-δ) r
  have hz : -δ-1-δ*r ≤ -δ := by
    linarith [mul_nonneg h.pos.le (Nat.cast_nonneg (α := ℝ) r)]
  refine begin_entry h (by omega) hr hz (ht.weaken ?_)
  intro v hv
  exact ⟨hv.1.one_more, hv.2.1, Or.inl (by linarith [hv.2.2, h.pos])⟩

end GapProfile
end

/-! ### ProfileGroups -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A further group can be attached just below the existing minimum.
Between groups every comparison is at distance at least one. -/

variable {δ z : ℝ} {k n r q t : ℕ}

theorem Entry.extend (he : Entry δ z n) (h : UnitWindow δ k) (hr : r < k) :
    Entry δ (z-2-δ*r) (n+2+2*r) := by
  obtain ⟨S, hS, hs, hn, hz, hu, hd⟩ := he
  obtain ⟨T, hT, hl, ht⟩ := turns h.pos (z-1) r
  have h₁ : S ⊆ S ∪ T := Finset.subset_union_left
  have h₂ : T ⊆ S ∪ T := Finset.subset_union_right
  have h₃ : z ≤ 0 := hz 0 hu.start
  have h₄ : z-2-δ*r ≤ z := by linarith [mul_nonneg h.pos.le (Nat.cast_nonneg (α := ℝ) r)]
  have h₅ : z-2-δ*r = z-1-1-δ*r := by ring
  have h₆ : Link δ (S ∪ T) z (z-1) :=
    Link.edge (h₁ hd.stop) (h₂ hl.start) (Or.inr (by ring))
  have h₇ := ((hd.more h₁).join h₆).join (hl.more h₂)
  refine ⟨S ∪ T, by have := Finset.card_union_le S T; omega,
    ?_, ?_, ?_, hu.more h₁, by rwa [h₅]⟩
  · intro a ha b hb
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb
    · exact hs a ha b hb
    · exact Or.inl (by linarith [hz a ha, (ht b hb).2.2, h.small])
    · exact Or.inr (by linarith [hz b hb, (ht a ha).2.2])
    exact (ht a ha).1.safe (ht b hb).1 h.pos.le (h.fits hr)
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hn _ ha
    exact Or.inl (by linarith [(ht a ha).2.2])
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact h₄.trans (hz a ha)
  exact h₅.le.trans (ht a ha).2.1

theorem Entry.groups (he : Entry δ z n) (h : UnitWindow δ k) (hs : t ≤ q*(k-1)) :
    Entry δ (z-2*q-δ*t) (n+2*q+2*t) := by
  induction q generalizing t with
  | zero =>
    simp at hs
    simpa [hs] using he
  | succ q ih =>
    rw [Nat.succ_mul] at hs
    let r := min t (k-1)
    have hr : r < k := by have := h.lower; unfold r; omega
    have ht : t-r ≤ q*(k-1) := by unfold r; omega
    have hg := (ih ht).extend h hr
    rw [show n+2*q+2*(t-r)+2+2*r = n+2*(q+1)+2*t by unfold r; omega] at hg
    have hw : z-2*(q:ℝ)-δ*((t-r:ℕ):ℝ)-2-δ*r =
        z-2*((q+1:ℕ):ℝ)-δ*t := by
      rw [Nat.cast_sub (show r ≤ t from min_le_left _ _), Nat.cast_add, Nat.cast_one]
      ring
    rwa [hw] at hg

end GapProfile
end

/-! ### ProfileNegative -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The two parities use exactly the capacity in the list.
There are b+2h+1 slots including the initial vertex. -/

variable {δ : ℝ} {k d b t : ℕ}

theorem two_slots (ha : Capacity b k t) (ht : 0 < t) : 1 < k := by
  by_contra! hh
  unfold Capacity at ha
  rw [Nat.sub_eq_zero_of_le hh, mul_zero] at ha
  omega

theorem pack_groups (h : UnitWindow δ k) (ha : Capacity b k t) (ht : 0 < t) :
    Entry δ (2-(b:ℝ)-δ*(t+1:ℝ)) (b+2*t) := by
  have hb := ha.bound ht
  have hk := two_slots ha ht
  let q := b/2-1
  unfold Capacity at ha
  by_cases he : b%2 = 0
  · have hh : t ≤ q*(k-1) := by
      rw [show (b-1)/2 = q by unfold q; omega, he, add_zero] at ha
      exact ha
    have hg := (short_entry h hk).groups h hh
    have hb' : b = 2*q+2 := by unfold q; omega
    have h₁ : (b:ℝ) = 2*q+2 := by exact_mod_cast hb'
    rw [show 2+2*q+2*t = b+2*t by omega,
      show -δ-2*q-δ*t = 2-(b:ℝ)-δ*(t+1:ℝ) by rw [h₁]; ring] at hg
    exact hg
  rw [show (b-1)/2 = q+1 by unfold q; omega, Nat.succ_mul] at ha
  let r := min t (k-2)
  have hr : r+1 < k := by unfold r; omega
  have ht' : t-r ≤ q*(k-1) := by unfold r; omega
  have hg := (long_entry h hr).groups h ht'
  have hb' : b = 2*q+3 := by unfold q; omega
  have h₁ : (b:ℝ) = 2*q+3 := by exact_mod_cast hb'
  have h₂ : -δ-1-δ*r-2*q-δ*((t-r:ℕ):ℝ) = 2-(b:ℝ)-δ*(t+1:ℝ) := by
    rw [Nat.cast_sub (show r ≤ t from min_le_left _ _), h₁]
    ring
  rw [h₂, show 2+(r*2+1)+2*q+2*(t-r) = b+2*t by unfold r; omega] at hg
  exact hg

theorem negative_example (hd : 2 ≤ d) (h : UnitWindow δ k) (ha : Capacity b k t)
    (ht : 0 < t) (hc : b+2*t+1 ≤ d) (he : 1-b*δ-t*δ^2 = 0) :
    Occurs d δ := by
  have hk := two_slots ha ht
  obtain ⟨S, hn, hs, hN, hz, hu, hl⟩ := pack_groups h ha ht
  have hw : Witness d δ S (1-δ) (2-(b:ℝ)-δ*(t+1:ℝ)) :=
    ⟨hn.trans hc, hs, hN, hz, hu, hl, by simpa using h.fits hk, by linarith⟩
  exact hw.realize hd h.pos h.small

end GapProfile
end
