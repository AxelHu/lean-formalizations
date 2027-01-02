import JBCut
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Finset Filter Topology
namespace JetBases

/-- The degree-one estimates of a continuous linear operator in the
explicit Whitney seminorms. No use is made of additivity. -/
def Controlled (R : Sites) (P : Jet → Jet) : Prop :=
  ∀ m, ∃ u C, 0 ≤ C ∧ ∀ F, Whitney R F → ∀ M,
    BoundedAt R F u M → BoundedAt R (P F) m (C*M)

def PreservesValues (R : Sites) (P : Jet → Jet) : Prop :=
  ∀ F, Whitney R F → ∀ i, F.site i 0 = (P F).site i 0

def FiniteInput (R : Sites) (P : Jet → Jet) (b : ℕ) : Prop :=
  ∀ F G, Whitney R F → Whitney R G →
    (∀ k ≤ b, F.origin k = G.origin k) →
    (∀ i k, k ≤ b → F.site i k = G.site i k) → P F = P G

variable (R : Sites) {P : Jet → Jet}

lemma Controlled.maps (h : Controlled R P) {F : Jet} (hw : Whitney R F) :
    Whitney R (P F) := by
  intro m
  obtain ⟨u,C,_,hb⟩ := h m
  obtain ⟨M,hm⟩ := hw u
  exact ⟨C*M, hb F hw M hm⟩

lemma jet_difference {F G : Jet} (he : F.origin = G.origin)
    {M N : ℝ} {k s : ℕ} (hk : k ≤ s) (hf : BoundedAt R F s M)
    (hg : BoundedAt R G s N) (j : ℕ) :
    |F.site j k| ≤ |G.site j k| + (M+N) * R.r j^(s-k) := by
  have ht := hf.2.2 s le_rfl k hk j
  rw [he] at ht
  have hu := hg.2.2 s le_rfl k hk j
  have hx := (abs_sub_le (F.site j k) (trunc G.origin (R.r j) s k) (G.site j k))
  rw [abs_sub_comm (trunc G.origin (R.r j) s k) (G.site j k)] at hx
  rw [add_mul]
  linarith [abs_sub_abs_le_abs_sub (F.site j k) (G.site j k)]

lemma force_at_probe (hp : Controlled R P) (he : PreservesValues R P) (p s : ℕ)
    (hs : p ≤ s) : ∃ D : ℝ, 0 ≤ D ∧ ∀ A j : ℕ,
    |(polyJet R (probe R A p j)).site j p| ≤
      |(P (polyJet R (probe R A p j))).site j p| + D * R.r j ^ (s-p) := by
  obtain ⟨v,C,hC,hb⟩ := hp s
  refine ⟨3 * 4^s + C * (3 * 4^v), by positivity, ?_⟩
  intro A j
  have hw := poly_whitney R (envelope_probe R A p j)
  have ho := origin_forced R hw (hp.maps R hw) (he _ hw)
  exact jet_difference R ho hs (poly_bound R (envelope_probe R A p j) s)
    (hb _ hw _ (poly_bound R (envelope_probe R A p j) v)) j

theorem no_finite_input {b : ℕ} (hp : Controlled R P) (he : PreservesValues R P)
    (hi : FiniteInput R P b) : False := by
  let p := b+1
  obtain ⟨u,C,hC,hb⟩ := hp p
  let A := 2*u+2*p+1
  let L := A+2*p
  have hu : u < A := by unfold A; omega
  have ha : 2*(A-u) = L+1 := by unfold L A; omega
  obtain ⟨D,hD,hd⟩ := force_at_probe R hp he p (L+1+p) (by omega)
  have hbnd (j : ℕ) : 1 ≤ (C*(3*4^A)+D) * R.r j := by
    let F := polyJet R (probe R A p j)
    have hw : Whitney R F := poly_whitney R (envelope_probe R A p j)
    have hdw := drop_whitney R hw j
    have hsame : P (dropSites F j) = P F :=
      hi _ _ hdw hw (fun _ _ => rfl) (drop_equal R A b j)
    have ht := (hb _ hdw _ (drop_small R A p j u hu)).point R le_rfl j
    rw [hsame, R.next, ← pow_mul, ha] at ht
    have hy := (probe_peak R A p j).trans (hd A j)
    rw [Nat.add_sub_cancel] at hy
    have hr : R.r j^L ≤ (C*(3*4^A)+D)*R.r j * R.r j^L := by
      calc
        _ ≤ |(P F).site j p| + D * R.r j ^ (L+1) := hy
        _ ≤ C * (3 * 4^A * R.r j ^ (L+1)) + D * R.r j ^ (L+1) :=
          add_le_add_left ht _
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos (R.pos j) L)
  have hzero : Tendsto (fun j => (C*(3*4^A)+D)*R.r j) atTop (𝓝 0) := by
    simpa using R.zero.const_mul (C*(3*4^A)+D)
  exact (not_le.mpr zero_lt_one) (le_of_tendsto_of_tendsto
    tendsto_const_nhds hzero (Eventually.of_forall hbnd))


/-- In zero-based indexing these are exp(-2), exp(-4), exp(-8), ... . -/
def exponentialSites : Sites where
  r j := Real.exp (-(2:ℝ)^(j+1))
  pos _ := Real.exp_pos _
  small j := by
    rw [Real.exp_neg, inv_eq_one_div]
    have h : (2:ℝ) ≤ 2^(j+1) := le_self_pow₀ (by norm_num) (by omega)
    have h' : (6:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact one_div_le_one_div_of_le (by norm_num) (h'.trans (Real.exp_le_exp.mpr h))
  next j := by rw [sq, ← Real.exp_add, pow_succ (2:ℝ) (j+1)]; congr 1; ring

theorem no_value_lift_exp (b : ℕ) :
    ¬ ∃ P : Jet → Jet, Controlled exponentialSites P ∧
      PreservesValues exponentialSites P ∧ FiniteInput exponentialSites P b := by
  rintro ⟨P, hp, he, hi⟩
  exact no_finite_input exponentialSites hp he hi


end JetBases
