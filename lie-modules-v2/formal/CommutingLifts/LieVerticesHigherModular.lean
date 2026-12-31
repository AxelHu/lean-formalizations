module

public import CommutingLifts.LieVerticesHigherDimension

/-!
# All-degree dimension series in characteristic p
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open Tensor Profile PowerSeries

variable {k G A : Type} [Field k] [Group G] [AddCommGroup A] [Module k A]

theorem base_mod [Subsingleton G] (ρ : Rep k G k) (p : ℕ) : gen (dim ρ) = P p 0 := by
  rw [P_zero]
  apply PowerSeries.ext
  intro n
  rw [read,coeff_one,dim]
  cases n with
  | zero => simp [(trivialZero ρ).finrank_eq,Module.finrank_self]
  | succ n =>
    rw [(acyclicIso ρ (acyclic_trivial ρ) n).finrank_eq,Module.finrank_zero_of_subsingleton]
    simp

variable [Finite G] [Module.Finite k A] {ρ : Rep k G A}
    {B I L : Type} [CommGroup B] [Fintype B] [Fintype I] [AddCommGroup L]
    [Module k L] {χ : Option I → G →* B} {κ : Rep k (G × B) L}
    (e : Line.Sequence χ ρ κ) (s : B) (hs : Generates s)
    (hp : (Fintype.card B : k) = 0)

include e hs hp in
theorem dim_step : dim κ = advance (Fintype.card I+1) 0 (dim ρ) := by
  funext n
  let := finite_slot ρ n
  let := finite ρ n
  rw [dim,(e.derivedMod s hs hp n).finrank_eq,Module.finrank_prod,dim_slot,
    Module.finrank_pi_fintype]
  simp [sum_const,card_univ,advance,carry,dim]

include e hs hp in
theorem mod_step {p a : ℕ} (hi : Fintype.card I + 1 = p^a)
    (h : gen (dim ρ) = P p a) : gen (dim κ) = P p (a+1) := by
  rw [dim_step e s hs hp,advance_zero,h,hi,← P_step]

end Series

end
end CommutingLifts.LieVertices.Higher
