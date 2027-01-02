module
public import TriplePrice.BinaryVector

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]

variable (H : Level R) {z X α μ ρ v : R} {g k K : ℕ} {c : ℝ}
variable {u u' : ℕ → R}

variable {J : Type*} [Fintype J] {e e' : ℕ} {a b c' : ℝ}

def bitVal (i : Bool) : ℕ := if i then 1 else 0

/-- Two columns of the corrected input, including the multiplier from
the opposite short character. Any contribution at the borderline comes
from the first column and is independent of that character. -/
theorem bit_row (he : 4 ≤ e) (he' : 4 ≤ e')
    (ha : Ratios 2 e e' c c' a b) (hab : b ≤ a)
    (hk : k < g)
    (hr : BlockRoots H z g u (1/2) (1/4))
    (hr' : BlockRoots H (z^2) g u' 1 (1/2))
    (hx : H.ok (X-1) c) (hxx : X^2=1) (hc : 1/4 < c)
    (s t t' l h : ℕ) (hv : v*((z^g)^2-1) = 1)
    (L : Layers J) (hL : L.cap ≤ 1/4)
    (hz : ∀ i < K, H.ok (z^k-z^i) (L.cost i k))
    (hρ : H.ok ρ (-L.total K)) (hα : H.ok α (-min c (1/2)))
    (hμ : H.ok μ (if c ≤ 1/2 then -1 else -(1/2+c)))
    (τ σ : R) (hτ : H.ok τ (-(1-c'))) (hσ : H.ok σ (-c')) :
    let η := z^g
    let Q := η^s * X
    let V := bitVector z g K l h u u' c ρ α μ v
    let T := V (z^k*Q) 1
    let Z := fun d => (η^2)^(t+bitVal d)
    let R₀ := fun d => V (z^k*(Q*η^(t+bitVal d))) (Z d)
    let S := fun d => (1-Z d)*τ
    let M := fun d => η^(t'*bitVal d)
    let E := fun d => R₀ d*M d - T
    let F := fun d => R₀ d*M d*S d - T*S d
    let ε := bitGain c
    0 < c' ∧ c' ≤ ε ∧
    (ε = c' → c' = 1/4 ∧ (1-c')*b ≤ (1-c)*a) ∧
    H.ok (E false) ε ∧ H.ok ((E true-E false)*σ) (ε-c') ∧
    H.ok (F false) (ε+c') ∧ H.ok ((F true-F false)*σ) ε ∧
    H.ok (((E true-E false)-(R₀ true-R₀ false))*σ) (1/2-c') := by
  intro η Q V T Z R₀ S M E F ε
  obtain ⟨h₁,_,h₃⟩ := ha.binary he he' hab hc
  have hε : c' ≤ ε := h₁
  have hCa : c ≤ 1 := by linarith [ha.lt,binary_levels.1]
  have hrow (d) : H.Close ε T (R₀ d) :=
    bit_vector H hk hr hr' hx hxx hc hCa s (t+bitVal d) l h hv L hL hz hρ hα hμ
  have hS (d) : H.ok (S d) c' := by
    have hZ : H.ok (η^2-1) 1 := by
      have heq : (z^2)^g=η^2 := by unfold η; rw [← pow_mul,Nat.mul_comm,pow_mul]
      rw [← heq]
      exact hr'.level
    have hh : H.ok (Z d-1) 1 := H.near_pow zero_le_one hZ _
    unfold S
    rw [← neg_sub]
    exact H.times (H.neg hh) hτ (by linarith)
  have hM (d) : H.ok (M d-1) (1/2) := H.near_pow (by norm_num) hr.level _
  have hE := bit_columns H hrow hS (fun i => H.mono (hM i)
    (min_le_of_left_le (by norm_num : (1:ℝ)/4 ≤ 1/2))) ha.hc' hε σ hσ
  refine ⟨ha.hc',hε,fun heq => h₃ heq.symm,hE.1,hE.2.1,hE.2.2.1,hE.2.2.2,?_⟩
  have hchange (d) : H.ok (R₀ d*M d-R₀ d) (1/2) := by
    rw [← mul_sub_one]
    exact H.times (hrow d).2.1 (hM d) (by simp)
  have heq : (E true-E false)-(R₀ true-R₀ false) =
      (R₀ true*M true-R₀ true)-(R₀ false*M false-R₀ false) := by unfold E; ring
  rw [heq]
  exact H.mul (H.sub (hchange true) (hchange false)) hσ

end TriplePrice.Charged
