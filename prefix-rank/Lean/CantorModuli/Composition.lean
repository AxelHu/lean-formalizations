module
public import CantorModuli.BandCost

/-!
# Composing any number of certified bands

The only inputs at this interface are the numerical clock conditions
and a square budget. No lower bound for a survivor probability, any
individual charge count, or a realized path is required as input.
-/

@[expose] public section
namespace CantorModuli

def finish : List Rule → ℚ → ℚ
  | [], a => a
  | d::rs, a => finish rs (d.unit a)

theorem Clock.Scale.finish {d : Clock} {a : ℕ → ℚ} (s : d.Scale a) (n : ℕ) :
    CantorModuli.finish (d.rules n) (a 0) = a n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    rw [Clock.rules,CantorModuli.finish,s.update]
    simpa [Nat.add_comm 1] using ih (s.tail 1)

variable {D a u v : ℚ} {x : ℕ} {p t : List Rule}

theorem Spend.mono (h : Spend D p a x v) (le : u ≤ v) : Spend D p a x u := by
  induction p generalizing x u v a with
  | nil => exact h.imp_right (fun j => j.imp_right (le.trans ·))
  | cons d _ ih =>
    rcases h with high | zero | rest
    · exact .inl high
    · exact .inr (.inl zero)
    exact .inr (.inr fun i hi => ih (rest i hi) (sub_le_sub le le_rfl))

theorem spend_free (p : List Rule) (h : v ≤ 0) (D a : ℚ) (x : ℕ) :
    Spend D p a x v := by
  induction p generalizing x v a with
  | nil => exact .inr (.inr h)
  | cons _ _ ih => exact .inr (.inr (fun _ _ => ih ((sub_le_self _ (sq_nonneg _)).trans h) _ _))

theorem Spend.append (h : Spend D p a x v)
    (ht : ∀ y, Spend D t (finish p a) y u) :
    Spend D (p++t) a x (v+u) := by
  induction p generalizing x a v with
  | nil =>
    rcases h with high | zero | hv
    · cases t <;> exact .inl high
    · cases t <;> exact .inr (.inl zero)
    exact (ht x).mono (by linarith only [hv])
  | cons d p ih =>
    rcases h with high | zero | rest
    · exact .inl high
    · exact .inr (.inl zero)
    refine .inr (.inr fun i hi => ?_)
    rw [add_sub_right_comm]
    exact ih (rest i hi) ht

inductive Certified (D : ℚ) : List Rule → ℚ → ℚ → Prop where
  | band {d : Clock} {w : ℕ → ℚ} {n : ℕ} {v : ℚ}
      (scale : d.Scale w) (data : d.Band w n D v) :
      Certified D (d.rules n) (w 0) v
  | skip (p : List Rule) (a : ℚ) : Certified D p a 0
  | append {p t : List Rule} {a u v : ℚ}
      (head : Certified D p a v) (tail : Certified D t (finish p a) u) :
      Certified D (p++t) a (v+u)
  | lower {p : List Rule} {a u v : ℚ}
      (source : Certified D p a v) (le : u ≤ v) : Certified D p a u

theorem Certified.spend (h : Certified D p a v) (x : ℕ) : Spend D p a x v := by
  induction h generalizing x with
  | band scale data => exact data.spend scale x
  | skip => exact spend_free _ le_rfl _ _ _
  | append _ _ ih it => exact (ih x).append it
  | lower _ le ih => exact (ih x).mono le

/-- Exact optimality and both finite estimates. D is on the square-root
scale. Taking v comparable to D² gives a two-sided order bound. -/
theorem sharp_coverage {k : ℕ} (h : Certified D p 1 v)
    (hd : 0 < D) (hv : v ≤ D^2) (hk : (k:ℚ) ≤ 2*D)
    (he : 2*energy p 1 ≤ D^2) :
    ∃ y : ℚ, IsGreatest {z | Attains occupied p k z} y ∧
      (k:ℚ) ≤ 4*D*y ∧ v*y + (k:ℚ)^2 ≤ 3*D*k := by
  refine ⟨_,optimal_coverage p k,?_,?_⟩
  · simpa using survival_lower p one_pos hd k (by simpa using hk) he
  · simpa using upper_aux p one_pos hd k (by simpa using hk) hv he (h.spend k)

end CantorModuli
