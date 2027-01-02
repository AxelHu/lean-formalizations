module
public import PrefixChoice.Factor

/-!
# An explicit factorial divisor for every integral approximation

For a matching deficit k, one may take s to be the smallest integer
with #X ≤ 2^s k. A nonzero multiplier must contain a power of a
factorial whenever the available delay is large compared with s.
-/

@[expose] public section
namespace PrefixChoice.Delay

variable {X Y R B C U V : Type*} [Fintype X] [Fintype Y] [Fintype R]
  [Fintype B] [Fintype C] [DecidableEq Y] {D : ℤ}
  {n : ℕ} {source : ℕ → X → U} {target : ℕ → Y → V}
  {w : X → Fin n → Bool → B × C → ℤ} {g : Y → Fin n → Bool → B × C}

theorem factorial_or_matching (clock : Clock source target w g)
    (Crt : Certificate D R w g) (x s k : ℕ)
    (hk : 0 < k) (hm : Fintype.card X ≤ 2^s * k) :
    (x.factorial : ℤ)^s ∣ D ∨
    ∃ u : Finset Y, ∃ f : ↥u ↪ X, Reads source target (56*(s*x)+2) u f ∧
      Fintype.card Y < Fintype.card R + u.card + k := by
  by_cases hd : (x.factorial : ℤ)^s ∣ D
  · exact Or.inl hd
  right
  obtain ⟨p,v,c,hp,hc,rfl,hv⟩ := missing_place hd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hb,he⟩ := factorial_times hp hv
  obtain ⟨u,f,hf,hu⟩ := prime_delay (v := v) hc clock Crt m (t := 1/2)
    (by norm_num) (by norm_num)
  have := budget_lt hk hm hb hu
  rw [he] at hf
  exact ⟨u,f,hf,by omega⟩

theorem factorial_divides (clock : Clock source target w g)
    (Crt : Certificate D R w g) (x s k : ℕ)
    (hk : 0 < k) (hm : Fintype.card X ≤ 2^s * k)
    (hgap : ∀ (u : Finset Y) (f : ↥u ↪ X),
      Reads source target (56*(s*x)+2) u f →
      Fintype.card R + u.card + k ≤ Fintype.card Y) : (x.factorial : ℤ)^s ∣ D := by
  rcases factorial_or_matching clock Crt x s k hk hm with h | ⟨u,f,hf,hu⟩
  · exact h
  · exact ((hgap u f hf).not_gt hu).elim

end PrefixChoice.Delay
