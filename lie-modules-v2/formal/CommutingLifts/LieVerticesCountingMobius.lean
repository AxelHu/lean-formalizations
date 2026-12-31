module
public import CommutingLifts.LieVerticesCountingSlice

/-!
# The source coefficients and the actual number of hyperplanes
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {V E : Subgroup G} {p : ℕ} [hp : Fact p.Prime]

def beta (p j : ℕ) : ℤ := ∏ i ∈ range (j-1), (1 - (p : ℤ) ^ (i+1))

theorem beta_one (p : ℕ) : beta p 1 = 1 := by simp [beta]

theorem beta_step (p : ℕ) {j : ℕ} (hj : 0 < j) :
    beta p (j+1) + (p : ℤ)^j * beta p j = beta p j := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [beta, Nat.add_sub_cancel, prod_range_succ]
    ring

theorem proper_self (p : ℕ) (X : Type) [MulAction G X] (V : Subgroup G) :
    proper p X V V = ∅ := by
  apply eq_empty_of_forall_notMem
  intro Q hQ
  have h := (mem_filter.mp hQ).2
  exact h.2.not_ge h.1

/-- The source identity on each actual subgroup interval [V,E). -/
theorem mobius (hE : Supported E X p) (hv : V ≤ E) :
    (∑ Q ∈ proper p X V E, beta p (height p E - height p Q)) =
      ((height p E - height p V : ℕ) : ℤ) := by
  generalize hd : height p E - height p V = d
  induction d generalizing E with
  | zero =>
    have he := hv.eq_or_lt.resolve_right (fun h => by have := height_lt hE h; omega)
    subst V
    rw [proper_self, sum_empty, Nat.cast_zero]
  | succ d ih =>
    have hlt : V < E := lt_of_le_of_ne hv (by rintro rfl; omega)
    obtain ⟨H,hvH,hh,he⟩ := exists_hyperplane hE hlt
    have hH := supported_down hE hh.le
    have hstep := ih hH hvH (by omega)
    rw [sum_cut hE hh hvH he, beta_one]
    have hsum := sum_congr (s₁ := proper p X V H) rfl (fun R hR =>
      beta_step p (Nat.sub_pos_of_lt (height_lt hH ((mem_proper hH).mp hR).2)))
    rw [hsum, hstep, Nat.cast_succ, add_comm]

def hyperplanes (p : ℕ) (X : Type) [MulAction G X] (V E : Subgroup G) :=
  (proper p X V E).filter (fun Q : Subgroup G => height p E - height p Q = 1)

theorem hyperplane_step {H : Subgroup G} (hE : Supported E X p) (hh : H < E)
    (hv : V ≤ H) (he : height p E = height p H + 1) :
    (hyperplanes p X V E).card = 1 + p * (hyperplanes p X V H).card := by
  let f : ℕ → ℤ := fun j => if j = 1 then 1 else 0
  have hcount (Q : Subgroup G) :
      (∑ R ∈ proper p X V Q, f (height p Q - height p R)) =
        ((hyperplanes p X V Q).card : ℤ) := by
    rw [hyperplanes, ← sum_boole]
  have hH := supported_down hE hh.le
  have hpart (R : Subgroup G) (hR : R ∈ proper p X V H) :
      f (height p H - height p R + 1) +
        (p : ℤ) ^ (height p H - height p R) * f (height p H - height p R) =
        p * f (height p H - height p R) := by
    have hj := Nat.sub_pos_of_lt (height_lt hH ((mem_proper hH).mp hR).2)
    have hn : height p H - height p R + 1 ≠ 1 := by omega
    simp only [f, ite_eq_right hn, zero_add]
    split
    next h => rw [h, pow_one]
    next => simp
  have h := sum_cut hE hh hv he f
  rw [hcount E, sum_congr rfl hpart, ← mul_sum, hcount H,
    show f 1 = 1 by simp [f]] at h
  exact_mod_cast h

theorem hyperplane_count (hE : Supported E X p) (hv : V ≤ E) :
    (hyperplanes p X V E).card * (p-1) = p ^ (height p E - height p V) - 1 := by
  generalize hd : height p E - height p V = d
  induction d generalizing E with
  | zero =>
    have he := hv.eq_or_lt.resolve_right (fun h => by have := height_lt hE h; omega)
    subst V
    simp [hyperplanes, proper_self]
  | succ d ih =>
    have hlt : V < E := lt_of_le_of_ne hv (by rintro rfl; omega)
    obtain ⟨H,hvH,hh,he⟩ := exists_hyperplane hE hlt
    have hstep := ih (supported_down hE hh.le) hvH (by omega)
    rw [hyperplane_step hE hh hvH he, add_mul, one_mul, mul_assoc, hstep,
      Nat.mul_sub, mul_one, pow_succ']
    have hp' := hp.out.pos
    have : p ≤ p * p^d := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
    omega

end
end CommutingLifts.LieVertices.Counting
