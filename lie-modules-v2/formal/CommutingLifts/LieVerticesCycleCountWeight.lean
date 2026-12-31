module

public import CommutingLifts.LieVerticesCycleCountLength
public import CommutingLifts.LieVerticesHigherMonomial

/-!
# The return coefficient of an orbit of basis lines
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {τ : Representation R (Sn n) M} (b : Monomial τ X)

/-- The coefficient of the first positive return, before scalar extension. -/
def weight (o : Orbit n X) : Rˣ := b.c (Cyc ^ len o) o.out

theorem weight_apply (o : Orbit n X) (x : X) (hx : orbitOf n x = o) :
    b.c (Cyc ^ len o) x = weight b o := by
  obtain ⟨i,rfl⟩ := orbit_eq.mp (hx.trans (orbit_out _).symm)
  apply mul_right_cancel (b := b.c (Cyc^i) o.out)
  rw [← b.c_mul,← pow_add,add_comm,pow_add,b.c_mul,returns,mul_comm,weight]

theorem weight_at (x : X) :
    weight b (orbitOf n x) = b.c (Cyc ^ period Cyc x) x := by
  rw [← weight_apply b _ x rfl,len_at]

theorem coeff_product (x : X) (i : ℕ) :
    b.c (Cyc^i) x = ∏ j ∈ range i, b.c Cyc (Cyc^j • x) := by
  induction i with
  | zero => simp [b.c_one]
  | succ i ih => rw [pow_succ',b.c_mul,ih,prod_range_succ,mul_comm]

theorem weight_product (x : X) : weight b (orbitOf n x) =
    ∏ j ∈ range (period Cyc x), b.c Cyc (Cyc^j • x) := by
  rw [weight_at,coeff_product]

theorem return_action (o : Orbit n X) (x : X) (hx : orbitOf n x = o) :
    τ (Cyc ^ len o) (b.basis x) = (weight b o : R) • b.basis x := by
  rw [b.move,weight_apply b o x hx,← hx,len_at,pow_period_smul]

theorem weight_power (o : Orbit n X) (i : ℕ) :
    b.c (Cyc ^ (len o * i)) o.out = (weight b o)^i := by
  induction i with
  | zero => simp [b.c_one]
  | succ i ih =>
    rw [Nat.mul_succ,pow_add,b.c_mul,returns,ih,pow_succ,weight]

theorem weight_order (hn : 1 ≤ n) (o : Orbit n X) : (weight b o)^mult o = 1 := by
  rw [← weight_power,len_mul hn,Kly.full_period hn,b.c_one]

end
end CommutingLifts.LieVertices.CycleCount
