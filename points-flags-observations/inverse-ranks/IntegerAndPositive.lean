import TightHeights

/-! ### ProfileInteger -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! For integer b ≥ 2 take one upward step and then b-1
downward steps. The upward step is shared by the two paths. -/

variable {b d : ℕ} {δ : ℝ}

theorem integer_example (hd : b < d) (hb : 2 ≤ b)
    (hp : 0 < δ) (he : δ*b = 1) : Occurs d δ := by
  have h₁ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hw : δ ≤ 1-δ := by linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  let z := 1-δ-((b-1:ℕ):ℝ)
  let P := FloorLayer δ 1 z
  have hz : z ≤ 0 := by unfold z; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have h₀ : P 0 := ⟨⟨0, 0, by omega, by simp⟩, hz⟩
  have hu : P (1-δ) := ⟨⟨1, 1, le_rfl, by simp⟩, by linarith⟩
  have hA : Trail δ P 1 0 (1-δ) := Trail.edge h₀ hu (Or.inl (sub_zero _))
  let v := fun j : ℕ => 1-δ-(j:ℝ)
  have hB : Trail δ P (b-1) (1-δ) z := by
    have hg (j : ℕ) (hj : j ≤ b-1) : P (v j) := by
      refine ⟨⟨1-(j:ℤ), 1, le_rfl, ?_⟩, ?_⟩
      · simp [v]; ring
      exact sub_le_sub_left (by exact_mod_cast hj) _
    have h := Trail.line (δ := δ) v hg (fun j _ => Or.inr (by simp [v]))
    simpa [v, z] using h
  obtain ⟨S, hc, hx, hy, hs⟩ := hA.fork (Trail.still hu) hB
  have hW := layer_witness (d := d) (m := 1) hp (by simpa using hw) (by omega : S.card ≤ d)
    (by simpa using hx) hy hs (by
      unfold z
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith)
  exact hW.realize (by omega) hp (by linarith)

theorem integer_cases (hd : 2 ≤ d) (hp : 0 < δ) (hb : 0 < b)
    (hs : b < d ∨ d = 2 ∧ b = 2) (he : δ*b = 1) : Occurs d δ := by
  rcases hs with hs | ⟨rfl, rfl⟩
  · rcases (show 1 ≤ b from hb).eq_or_lt with h | h
    · subst b
      simp only [Nat.cast_one, mul_one] at he
      rw [he]
      exact full_occurs hd
    exact integer_example hs h hp he
  have hg : δ = gap 2 := by norm_num [gap] at he ⊢; linarith
  rw [hg]
  exact corner_occurs hd

end GapProfile
end

/-! ### ProfileFork -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Positive constant term. A common downward run of t steps is
followed on the first branch by t upward steps, short turns, and
a final upward step. The second branch only goes down. -/

variable {δ : ℝ} {m L t n : ℕ}

abbrev deck (δ : ℝ) (m L : ℕ) := FloorLayer δ m (-(L:ℝ))

theorem go_down (ht : t ≤ n) (hn : n ≤ L) :
    Trail δ (deck δ m L) (n-t) (-(t:ℝ)) (-(n:ℝ)) := by
  let v := fun j : ℕ => -((t+j:ℕ):ℝ)
  have hv (j : ℕ) (hj : j ≤ n-t) : deck δ m L (v j) := by
    refine ⟨⟨-((t+j:ℕ):ℤ), 0, by omega, by simp [v]⟩, ?_⟩
    exact neg_le_neg (by exact_mod_cast (show t+j ≤ L by omega))
  have hg := Trail.line (δ := δ) v hv (fun j _ => Or.inr (by
    dsimp [v]
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    ring))
  rw [show v (n-t) = -(n:ℝ) by dsimp [v]; rw [Nat.add_sub_of_le ht]] at hg
  exact hg

theorem come_back (ht : t ≤ L) (hn : t ≤ m) (hu : δ ≤ 1) :
    Trail δ (deck δ m L) t (-(t:ℝ)) (-δ*t) := by
  let v := fun j : ℕ => -(t:ℝ)+j-δ*j
  have hv (j : ℕ) (hj : j ≤ t) : deck δ m L (v j) := by
    refine ⟨⟨-(t:ℤ)+j, j, by omega, by simp [v]⟩, ?_⟩
    have he : (t:ℝ) ≤ L := by exact_mod_cast ht
    dsimp [v]
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)]
  have hg := Trail.line (δ := δ) v hv (fun j _ => Or.inl (by
    dsimp [v]
    rw [Nat.cast_add, Nat.cast_one]
    ring))
  simpa [v] using hg

theorem slot_lower (hl : 0 < L) (hp : 0 < δ) (hw : δ ≤ 1-δ*m) (ht : t ≤ m) :
    deck δ m L (-δ*t) := by
  refine ⟨⟨0, t, ht, by simp⟩, ?_⟩
  have hh : (1:ℝ) ≤ L := by exact_mod_cast hl
  linarith [discount_order hp.le ht]

theorem slot_upper (hl : 0 < L) (hp : 0 < δ) (hw : δ ≤ 1-δ*m) (ht : t ≤ m) :
    deck δ m L (1-δ*t) := by
  refine ⟨⟨1, t, ht, by simp⟩, ?_⟩
  have h := (slot_lower hl hp hw ht).2
  linarith

theorem finish_up (hl : 0 < L) (hp : 0 < δ) (hw : δ ≤ 1-δ*m) (ht : t < m) :
    Trail δ (deck δ m L) ((m-1-t)*2+1) (-δ*t) (1-δ*m) := by
  let v := fun j : ℕ => -δ*((t+j:ℕ):ℝ)
  have hv (j : ℕ) (hj : j < m-1-t) :
      Trail δ (deck δ m L) 2 (v j) (v (j+1)) := by
    let a := 1-δ*((t+(j+1):ℕ):ℝ)
    have hu : deck δ m L a := slot_upper hl hp hw (by omega)
    have h₁ : deck δ m L (v j) := slot_lower hl hp hw (by omega)
    have h₂ : deck δ m L (v (j+1)) := slot_lower hl hp hw (by omega)
    exact (Trail.edge (δ := δ) h₁ hu (Or.inl (by
      dsimp [v, a]
      rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      ring))).join (Trail.edge hu h₂ (Or.inr (by dsimp [v, a]; ring)))
  have hr := Trail.repeat v (by simpa [v] using slot_lower hl hp hw ht.le) hv
  have he : v (m-1-t) = -δ*((m-1:ℕ):ℝ) := by
    dsimp [v]
    rw [show t+(m-1-t) = m-1 by omega]
  rw [he, show v 0 = -δ*t by simp [v]] at hr
  exact hr.join (Trail.edge (slot_lower hl hp hw (by omega)) (slot_upper hl hp hw le_rfl)
    (Or.inl (by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)))

end GapProfile
end

/-! ### ProfilePositive -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! A sharp upper bound on the number of positions at a
positive constant term. Only max(b,2m) slots are needed. -/

variable {m b L d : ℕ} {δ : ℝ}

theorem fork_example (hd : 2 ≤ d) (hm : 0 < m) (hl : 0 < L)
    (hc : 1+m+L ≤ d) (hu : 2*m ≤ d) (hp : 0 < δ) (hs : δ < 1)
    (hw : δ ≤ 1-δ*m) (he : δ*L = (1-δ)*(1-δ*m)) : Occurs d δ := by
  let t := min L (m-1)
  have h₁ : t ≤ L := min_le_left _ _
  have h₂ : t < m := by unfold t; omega
  have hT : Trail δ (deck δ m L) t 0 (-(t:ℝ)) := by
    simpa using (go_down (m := m) (δ := δ) (Nat.zero_le t) h₁)
  have hA := (come_back h₁ h₂.le hs.le).join (finish_up hl hp hw h₂)
  have hB := go_down (m := m) (δ := δ) h₁ le_rfl
  obtain ⟨S, hS, hP, hQ, hY⟩ := hT.fork hA hB
  have hsd : S.card ≤ d := by unfold t at hS; omega
  exact (layer_witness hp hw hsd hP hQ hY (by simpa using he)).realize hd hp hs

theorem positive_example (hd : 2 ≤ d) (hm : 0 < m) (hl : m+2 ≤ b)
    (hb : b ≤ d) (hu : 2*m ≤ d) (hp : 0 < δ) (hs : δ ≤ 1)
    (he : 1-b*δ+m*δ^2 = 0) : Occurs d δ := by
  let L := b-(1+m)
  have hL : 0 < L := by unfold L; omega
  have hR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : δ*L = (1-δ)*(1-δ*m) := by
    have h₀ : (L:ℝ) = b-(1+(m:ℝ)) := by
      unfold L
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [h₀]
    linarith
  have h₂ : δ < 1 := hs.lt_of_ne fun h => by
    rw [h] at h₁
    linarith
  have h₃ : δ ≤ 1-δ*m := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left hR hp.le,
      mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hs), sq_pos_of_pos hp]
  exact fork_example hd hm hL (by unfold L; omega) hu hp h₂ h₃ h₁

end GapProfile
end
