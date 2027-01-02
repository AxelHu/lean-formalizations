module
public import TriplePrice.NewtonDifference

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


def batch (z : R) (g : ℕ) (u : ℕ → R) (Y D : R) :=
  (∏ i ∈ range g, (Y - D*z^i)) * ∏ i ∈ range (g-1), u (i+1)

def tailUnit (z : R) (g k : ℕ) (u : ℕ → R) (S D : R) :=
  z^k * ∏ i ∈ range (g-1), (z^k*S-D*z^((k+(i+1))%g))*u (i+1)

theorem batch_eq (z S D : R) {g k : ℕ} (hk : k < g) (u : ℕ → R) :
    batch z g u (z^k*S) D = (S-D)*tailUnit z g k u S D := by
  cases g with
  | zero => omega
  | succ n =>
    rw [batch, cyclic_prod hk, prod_range_succ']
    unfold tailUnit
    simp only [Nat.add_zero,Nat.mod_eq_of_lt hk,Nat.succ_sub_one]
    rw [prod_mul_distrib]
    ring

theorem batch_join (z Y : R) (g n : ℕ) (u : ℕ → R) :
    newton z (n*g) Y * (∏ i ∈ range (g-1), u (i+1))^n =
      ∏ j ∈ range n, batch z g u Y ((z^g)^j) := by
  induction n with
  | zero => simp [newton]
  | succ n ih =>
    rw [prod_range_succ,← ih,Nat.succ_mul,pow_succ]
    unfold newton
    rw [prod_range_add]
    have he : (∏ i ∈ range g, (Y-z^(n*g+i))) * (∏ i ∈ range (g-1), u (i+1)) =
        batch z g u Y ((z^g)^n) := by
      unfold batch
      simp only [pow_add,← pow_mul,Nat.mul_comm n g]
    rw [← he]
    ring

variable (H : Level R) {z S D : R} {g k : ℕ} {β δ t : ℝ}

theorem tail_factor (hk : k < g) {i : ℕ} (hi : i < g)
    (hz : H.ok z 0) (he : H.ok (z^g-1) β) (u : ℕ → R)
    (h : (1-z^i)*u i = 1 ∧ H.ok (u i) (-δ))
    (hs : H.ok (S-1) t) (hd : H.ok (D-1) t) (ht : t ≤ β) :
    H.ok ((z^k*S-D*z^((k+i)%g))*u i - z^k) (t-δ) := by
  let j := (k+i)%g
  have h₁ := H.times (H.power_zero hz k) hs (show t ≤ 0+t by simp)
  have h₂ := H.times hd (H.power_zero hz j) (show t ≤ t+0 by simp)
  have h₃ := H.mono (wrap_cost H hk hi hz he) ht
  have heq : (z^k*S-D*z^j)*u i - z^k =
      (z^k*(S-1) - (D-1)*z^j + (z^k*z^i-z^j))*u i := by
    calc
      _ = (z^k*S-D*z^j)*u i - z^k*((1-z^i)*u i) := by rw [h.1,mul_one]
      _ = _ := by ring
  rw [heq]
  exact H.mul (H.add (H.sub h₁ h₂) h₃) h.2


/-- Bounds that do not require an odd length. -/
structure BlockRoots (H : Level R) (z : R) (g : ℕ) (u : ℕ → R) (β δ : ℝ) : Prop where
  base : H.ok z 0
  level : H.ok (z^g-1) β
  factors : ∀ i, 0 < i → i < g → (1-z^i)*u i = 1 ∧ H.ok (u i) (-δ)

theorem RootData.block {u : ℕ → R} (h : RootData H z g u β δ) :
    BlockRoots H z g u β δ := ⟨h.base,h.level,h.factors⟩

theorem tail_level (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (hd : H.ok (D-1) t) (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ) :
    H.ok (tailUnit z g k u S D - 1) (t-δ) := by
  let f := fun i => (z^k*S-D*z^((k+(i+1))%g))*u (i+1)
  let q := range (g-1)
  have h₀ : 0 ≤ t-δ := sub_nonneg.mpr ht'
  have hz := H.power_zero hr.base k
  have hh : H.ok ((∏ i ∈ q, f i) - ∏ _i ∈ q, z^k) (t-δ) := by
    apply H.prod_diff h₀ _ (fun _ _ => hz)
    intro i hi
    have hi' := mem_range.mp hi
    exact tail_factor H hk (by omega : i+1 < g) hr.base hr.level u
      (hr.factors (i+1) (by omega) (by omega)) hs hd ht
  have hl := H.times hz hh (show t-δ ≤ 0+(t-δ) by simp)
  rw [mul_sub,prod_const,← pow_succ',show q.card + 1 = g by unfold q; rw [card_range];omega,
    ← pow_mul,Nat.mul_comm,pow_mul] at hl
  have h₁ := H.near_pow h₀ (H.mono hr.level (by linarith : t-δ ≤ β)) k
  have h₂ := H.add hl h₁
  rw [sub_add_sub_cancel] at h₂
  exact h₂

end TriplePrice.Charged
