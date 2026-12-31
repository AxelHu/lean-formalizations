import ClippedSegments

/-! ### ProfileSlide -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Every window of length 2k on a tight descent has at least
two more backward than forward edges. This applies at all starting
indices, including windows meeting a chosen endpoint. -/

def bal (w : Word) (i : ℕ) := net (w.take i)

variable {δ y : ℝ} {S : Set ℝ} {k i m : ℕ} {w : Word}

structure UnitWindow (δ : ℝ) (k : ℕ) : Prop where
  pos : 0 < δ
  small : δ < 1
  before : δ * k < 1
  after : 1 < δ * (k + 1 : ℝ)

structure Descent (δ : ℝ) (S : Set ℝ) (w : Word) : Prop where
  away : Spread δ S
  visits : Route δ S 0 (total δ w) w
  least : ∀ x ∈ S, total δ w ≤ x

theorem bal_formula (hi : i ≤ w.length) :
    bal w i = 2*(forward (w.take i) : ℤ) - i := by
  rw [bal, net, List.length_take_of_le hi]

@[simp] theorem initial_bal (w : Word) : bal w 0 = 0 := by simp [bal, net, forward]
@[simp] theorem final_bal (w : Word) : bal w w.length = net w := by simp [bal]

theorem change_bal (hi : i < w.length) :
    bal w (i+1) = bal w i + 1 ∨ bal w (i+1) = bal w i - 1 := by
  unfold bal
  rw [List.take_succ_eq_append_getElem hi, net_append]
  cases w[i] <;> simp [net, forward]
  omega

theorem UnitWindow.positive {n f : ℤ} (h : UnitWindow δ k)
    (hn : 0 < n) (hf : 2*f ≤ 2*(k : ℤ) + n) : δ * f < n := by
  have hb : f ≤ k + n - 1 := by omega
  have hh : (f : ℝ) ≤ k + (n : ℝ) - 1 := by exact_mod_cast hb
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [h.before, mul_le_mul_of_nonneg_left hh h.pos.le, h.small]

theorem Descent.point (h : Descent δ S w) (i : ℕ) : total δ (w.take i) ∈ S := by
  simpa using h.visits.segment i

theorem Descent.last (h : Descent δ S w) (hb : UnitWindow δ k)
    (hs : i ≤ w.length) (hl : w.length ≤ i + 2*k) : net w ≤ bal w i := by
  by_contra! hn
  have ht := hb.positive (sub_pos.mpr hn)
    (f := forward w - (forward (w.take i) : ℤ)) (by
      rw [bal_formula hs, net]
      omega)
  push_cast at ht
  have hm := h.least _ (h.point i)
  unfold total at hm
  unfold bal at ht
  linarith

theorem Descent.avoid (h : Descent δ S w) (hb : UnitWindow δ k)
    (hi : i + 2*k ≤ w.length) : bal w (i+2*k) ≠ bal w i := by
  intro he
  have hn : forward (w.take (i+2*k)) = forward (w.take i) + k := by
    rw [bal_formula hi, bal_formula (show i ≤ w.length by omega)] at he
    omega
  have ha := h.away _ (h.point (i+2*k)) _ (h.point i)
  unfold Safe total at ha
  unfold bal at he
  rw [he, hn, Nat.cast_add] at ha
  rcases ha with ha | ha <;> linarith [hb.before, hb.after]

theorem Descent.slide (h : Descent δ S w) (hb : UnitWindow δ k)
    (hi : i + 2*k ≤ w.length) : bal w (i+2*k) ≤ bal w i - 2 := by
  suffices bal w (i+2*k) < bal w i by
    rw [bal_formula hi, bal_formula (show i ≤ w.length by omega)] at this ⊢
    omega
  apply lt_of_le_of_ne _ (h.avoid hb hi)
  have hr (j : ℕ) (hj : j + 2*k ≤ w.length) (hpos : bal w j < bal w (j+2*k)) :
      False := by
    have hg : ∀ t, j+t+2*k ≤ w.length → bal w (j+t) < bal w (j+t+2*k) := by
      intro t
      induction t with
      | zero => exact fun _ => hpos
      | succ t ih =>
        intro ht
        have ha := ih (by omega)
        have hgap : bal w (j+t) + 2 ≤ bal w (j+t+2*k) := by
          rw [bal_formula (show j+t ≤ w.length by omega),
            bal_formula (show j+t+2*k ≤ w.length by omega)] at ha ⊢
          omega
        have hn := h.avoid hb ht
        have h₁ := change_bal (w := w) (i := j+t) (by omega)
        have h₂ := change_bal (w := w) (i := j+t+2*k) (by omega)
        rw [show j+t.succ+2*k = j+t+2*k+1 by omega, show j+t.succ = j+t+1 by omega] at hn ⊢
        omega
    have h₁ := hg (w.length-(j+2*k)) (by omega)
    rw [show j+(w.length-(j+2*k))+2*k = w.length by omega, final_bal] at h₁
    exact not_lt_of_ge (h.last hb (by omega) (by omega)) h₁
  exact le_of_not_gt (hr i hi)

end GapProfile
end

/-! ### ProfileFill -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! The endpoint condition gives control of every suffix. The first
2m+1 steps, whenever they exist, necessarily have negative balance.
This avoids a separate argument for both pieces of a split remainder. -/

variable {δ : ℝ} {S : Set ℝ} {k i m q : ℕ} {w : Word}

theorem UnitWindow.lower (h : UnitWindow δ k) : 0 < k := by
  by_contra! hn
  have hw := h.after
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hw
  linarith [h.small]

theorem Descent.suffix (h : Descent δ S w) (hb : UnitWindow δ k)
    (hi : i ≤ w.length) : net w ≤ bal w i := by
  generalize he : w.length - i = t
  induction t using Nat.strong_induction_on generalizing i with
  | h t ih =>
    by_cases hu : w.length ≤ i + 2*k
    · exact h.last hb hi hu
    have hk := hb.lower
    exact (ih (w.length - (i+2*k)) (by omega) (i := i+2*k) (by omega) rfl).trans
      (le_trans (h.slide hb (by omega)) (by omega))

theorem Descent.tile (h : Descent δ S w) (hb : UnitWindow δ k)
    (hi : i + 2*q*k ≤ w.length) :
    net w ≤ bal w i - 2*(q : ℤ) := by
  induction q generalizing i with
  | zero => simpa using h.suffix hb (show i ≤ w.length by omega)
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_mul] at hi
    have hh := ih (i := i+2*k) (by omega)
    have ht := h.slide hb (i := i) (by omega)
    omega

theorem Descent.skip_one (h : Descent δ S w) (hb : UnitWindow δ k)
    (hn : NextValue S 0 (1-δ*m)) (hi : 2*m < i) (hl : i < 2*k)
    (hi' : i ≤ w.length) : bal w i ≠ 1 := by
  intro he
  have hu : m < forward (w.take i) ∧ forward (w.take i) ≤ k := by
    rw [bal_formula hi'] at he
    omega
  have h₁ : (m : ℝ) < forward (w.take i) := by exact_mod_cast hu.1
  have h₂ : (forward (w.take i) : ℝ) ≤ k := by exact_mod_cast hu.2
  have h₃ := hn _ (h.point i)
  unfold bal at he
  unfold total at h₃
  rw [he, Int.cast_one] at h₃
  rcases h₃ with h₃ | h₃
  · linarith [hb.before, mul_le_mul_of_nonneg_left h₂ hb.pos.le]
  linarith [mul_lt_mul_of_pos_left h₁ hb.pos]

theorem Descent.early (h : Descent δ S w) (hb : UnitWindow δ k)
    (hn : NextValue S 0 (1-δ*m)) (hm : m < k)
    (hi : 2*m+1 ≤ w.length) : bal w (2*m+1) < 0 := by
  by_contra! ha
  have hp : 0 < bal w (2*m+1) := by
    rw [bal_formula hi] at ha ⊢
    omega
  let a := min (2*k) w.length
  have hall : ∀ j, 2*m+1+j ≤ a → 0 < bal w (2*m+1+j) := by
    intro j
    induction j with
    | zero => exact fun _ => hp
    | succ j ih =>
      intro ht
      have h₁ := ih (by omega)
      have h₂ := change_bal (w := w) (i := 2*m+1+j) (by omega)
      have h₃ := h.skip_one hb hn (i := 2*m+1+j) (by omega) (by omega) (by omega)
      rw [← Nat.add_assoc]
      omega
  have ha' := hall (a-(2*m+1)) (by omega)
  rw [Nat.add_sub_of_le (show 2*m+1 ≤ a by omega)] at ha'
  by_cases hle : 2*k ≤ w.length
  · have ht := h.slide hb (i := 0) (by omega)
    rw [zero_add, initial_bal] at ht
    rw [show a = 2*k from min_eq_left hle] at ha'
    omega
  rw [show a = w.length from min_eq_right (by omega), final_bal] at ha'
  have ht := h.suffix hb (Nat.zero_le _)
  rw [initial_bal] at ht
  omega

theorem Descent.odd (h : Descent δ S w) (hb : UnitWindow δ k)
    (he : net w = 1 - 2*(q : ℤ)) :
    forward w + q ≤ q*k := by
  have hr : w.length < 2*q*k := by
    by_contra! hc
    have ht := h.tile hb (i := 0) (q := q) (by omega)
    rw [initial_bal] at ht
    omega
  rw [Nat.mul_assoc] at hr
  unfold net at he
  omega

theorem Descent.even (h : Descent δ S w) (hb : UnitWindow δ k)
    (hn : NextValue S 0 (1-δ*m)) (hm : m < k)
    (he : net w = -(2*(q : ℤ))) :
    forward w + q ≤ q*k + m := by
  have hr : w.length < 2*m+1+2*q*k := by
    by_contra! hc
    have ht := h.tile hb hc
    have hp := h.early hb hn hm (by omega)
    omega
  rw [Nat.mul_assoc 2 q k] at hr
  unfold net at he
  omega

end GapProfile
end

/-! ### ProfileCapacity -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Exact integer capacity at a negative constant term. -/

def Capacity (b k h : ℕ) : Prop := h + b % 2 ≤ ((b-1)/2) * (k-1)

variable {δ : ℝ} {S : Set ℝ} {k m b h D : ℕ} {w : Word}

theorem Capacity.bound (hcap : Capacity b k h) (hp : 0 < h) : 3 ≤ b := by
  by_contra! hf
  unfold Capacity at hcap
  rw [show (b-1)/2 = 0 by omega, zero_mul] at hcap
  omega

theorem Descent.capacity (hd : Descent δ S w) (hb : UnitWindow δ k)
    (hn : NextValue S 0 (1-δ*m)) (hm : m < k) (hp : 0 < m)
    (he : net w = -(D : ℤ)) (hj : b = 1 + m + D)
    (hf : forward w = m+h) : Capacity b k h := by
  have hk (q : ℕ) : q*(k-1) + q = q*k := by
    conv => rhs; rw [show k = k-1+1 by omega, Nat.mul_succ]
  unfold Capacity
  by_cases hos : D % 2 = 0
  · let q := D / 2
    have hu := hd.even hb hn hm (q := q) (by omega)
    have hh : h ≤ q * (k-1) := by have := hk q; omega
    by_cases ha : b % 2 = 0
    · rw [ha, add_zero]
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))
    apply le_trans _ (Nat.mul_le_mul_right (k-1)
      (show q+1 ≤ (b-1)/2 by omega))
    rw [Nat.succ_mul]
    omega
  let q := D / 2 + 1
  have hu := hd.odd hb (q := q) (by omega)
  apply le_trans _ (Nat.mul_le_mul_right (k-1)
    (show q ≤ (b-1)/2 by omega))
  have := hk q
  omega

theorem Descent.room (hd : Descent δ S w) (hb : UnitWindow δ k)
    (hn : NextValue S 0 (1-δ*m)) (hm : m < k) (hp : 0 < m)
    (hf : forward w = m+h) :
    ∃ b : ℕ, (b:ℤ) = 1 + m - net w ∧ Capacity b k h ∧
      w.length = b + 2*h + m - 1 := by
  have he := hd.suffix hb (Nat.zero_le _)
  rw [initial_bal] at he
  let D := (-net w).toNat
  have hn' : net w = -(D : ℤ) := by unfold D; omega
  refine ⟨1+m+D, by omega, hd.capacity hb hn hm hp hn' rfl hf, ?_⟩
  unfold net at hn'
  omega

end GapProfile
end
