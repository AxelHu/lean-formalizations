module
public import CantorModuli.Averages

/-!
# One generation, including the realizing split

The same table of token counts can be evaluated against all later
optimal continuation values.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

variable {T : Forest} {p q : ℕ → ℕ} {i n : ℕ} {d : Rule}

inductive Table (p q : ℕ → ℕ) : ℕ → ℕ → List Rule → Prop where
  | done (i : ℕ) : Table p q i i []
  | step {i n : ℕ} {d : Rule} {ds : List Rule} (a : d.src = p i) (b : d.dst = q i)
      (tail : Table p q (i+1) n ds) : Table p q i n (d::ds)

theorem Table.order {ds : List Rule} (h : Table p q i n ds) : i ≤ n := by
  induction h with
  | done => exact le_rfl
  | step _ _ _ ih => omega

namespace Regular
variable (r : Regular T q)

noncomputable def divide (d : Rule) (f : T.vertex i → ℕ) (v : T.vertex (i+1)) : ℕ :=
  let pair := (r.step i).symm v
  d.split (f pair.1) pair.2

theorem divide_sum {V : Type*} [AddCommMonoid V] (d : Rule) (hb : d.dst = q i)
    (f : T.vertex i → ℕ) (u : T.vertex i) (h : ℕ → V) :
    ∑ w ∈ T.below u, h (r.divide d f w) =
      ∑ j ∈ range d.dst, h (d.split (f u) j) := by
  rw [r.branch,hb,← Fin.sum_univ_eq_sum_range]
  simp [divide]

theorem divide_tokens (d : Rule) (hb : d.dst = q i)
    (f : T.vertex i → ℕ) (u : T.vertex i) :
    ∑ w ∈ T.below u, r.divide d f w = d.src * f u :=
  (r.divide_sum d hb f u (fun x => x)).trans (d.sum_split _)

theorem divide_value (d : Rule) (hb : d.dst = q i)
    (f : T.vertex i → ℕ) (ds : List Rule) :
    ∑ w, best occupied ds (r.divide d f w) =
      (q i:ℚ) * ∑ u, best occupied (d::ds) (f u) := by
  rw [r.generation,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [r.divide_sum d hb f u (best occupied ds),d.full, hb]

include r
theorem local_upper (hb : d.dst = q i) (f : T.vertex (i+1) → ℕ)
    (u : T.vertex i) {x : ℕ} (hs : ∑ w ∈ T.below u, f w ≤ d.src*x)
    (ds : List Rule) :
    ∑ w ∈ T.below u, best occupied ds (f w) ≤
      (q i:ℚ) * best occupied (d::ds) x := by
  let v (j : ℕ) := if h : j < q i then f (r.step i (u,⟨j,h⟩)) else 0
  have hsum : ∑ j ∈ range d.dst, v j ≤ d.src*x := by
    rw [r.branch] at hs
    rw [hb,← Fin.sum_univ_eq_sum_range]
    simpa [v] using hs
  have h := d.weak ds hsum
  rw [r.branch]
  rw [hb,← Fin.sum_univ_eq_sum_range] at h
  simpa [v] using h

theorem level_upper {c : T.Charges} (h : T.Budget p n c) (hi : i < n)
    (ha : d.src = p i) (hb : d.dst = q i) (ds : List Rule) :
    ∑ w, best occupied ds (c (i+1) w) ≤
      (q i:ℚ) * ∑ u, best occupied (d::ds) (c i u) := by
  rw [r.generation,mul_sum]
  apply sum_le_sum
  intro u _
  exact r.local_upper hb _ u (ha.symm ▸ h i hi u) ds

end Regular
end CantorModuli.Tree
