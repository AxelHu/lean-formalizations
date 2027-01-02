module
public import TriplePrice.BlockEnvelope
public import TriplePrice.SeparateScales
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


/-- Positive scales only. -/
abbrev Scale := {a : ℝ // 0 < a}

local instance : Nonempty Scale := ⟨⟨1, zero_lt_one⟩⟩

def loss (d H : B → ℝ) (P : V → Scale → B → ℝ) (c : V → ℝ) (i : V) (a : Scale) :=
  (profile d H + a.val * c i - profile d (P i a)) / a.val

theorem loss_nonneg (hd : Approaches d) {H e : B → ℝ}
    (hH : Bounded H) (P : V → Scale → B → ℝ) (c : V → ℝ) (i : V) (a : Scale)
    (hp : Bounded (P i a)) (he : Above d e (c i))
    (h : ∀ b, P i a b ≤ H b + a.val * e b) :
    0 ≤ loss d H P c i a :=
  div_nonneg (sub_nonneg.mpr
    ((((profile_upper hH d).add (he.scale a.property.le)).mono h).profile_le hd hp)) a.property.le

/-- The positive coefficient trick avoids selecting a common maximizing
sequence. Each finite-place profile is an upper bound for the same d, and
no selection is made on any of the individual finite-place objectives. -/
theorem simultaneous (hd : Approaches d) {H A : B → ℝ}
    (hH : Bounded H) (hA : Above d A x)
    (F : V → B → ℝ) (hF : ∀ i, Bounded (F i))
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset V)
    (k : ℝ) (hk : 0 < k)
    (h : ∀ b, ∑ i ∈ S, w i * (H b - F i b) ≤ A b - k * H b) :
    ∑ i ∈ S, w i * (profile d H - profile d (F i)) ≤ x - k * profile d H := by
  have hs : Above d (fun b => ∑ i ∈ S, w i * F i b)
      (∑ i ∈ S, w i * profile d (F i)) :=
    Above.sum _ (fun i b => w i * F i b) _ fun i _ =>
      (profile_upper (hF i) d).scale (hw i)
  let a := k + ∑ i ∈ S, w i
  have ha : 0 < a := add_pos_of_pos_of_nonneg hk (sum_nonneg fun i _ => hw i)
  have hm (b : B) : a * H b ≤ A b + ∑ i ∈ S, w i * F i b := by
    have ht := h b
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at ht
    unfold a
    linarith only [ht]
  have h₁ := ((hA.add hs).mono hm).unscale hd hH ha
  unfold a at h₁
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith only [h₁]

theorem loss_sum (d H : B → ℝ) (P : V → Scale → B → ℝ) (c w : V → ℝ)
    (S : Finset V) (t : V → Scale) :
    ∑ i ∈ S, w i * loss d H P c i (t i) =
      (∑ i ∈ S, w i / (t i).val * (profile d H - profile d (P i (t i)))) +
        ∑ i ∈ S, w i * c i := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hn := (t i).property.ne'
  rw [loss, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hn]
  rw [add_mul, div_mul_cancel₀ _ hn]
  ring

/-- The half-correction transfer with the local content
terms already cancelled at block level. S can be enlarged beyond the
exceptional places of the original tensor. -/
theorem transfer (hd : Approaches d) {H A : B → ℝ}
    (hH : Bounded H) (hA : Above d A x)
    (P : V → Scale → B → ℝ) (hp : ∀ i a, Bounded (P i a))
    (w c : V → ℝ) (hw : ∀ i, 0 < w i) (bad : Finset V)
    (hc : ∀ i ∉ bad, c i = 0)
    (hg : ∀ i a, 0 ≤ loss d H P c i a)
    (k : ℝ) (hk : 0 < k)
    (h : ∀ S : Finset V, bad ⊆ S → ∀ t : V → Scale, ∀ b,
      ∑ i ∈ S, w i / (t i).val * (H b - P i (t i) b) ≤ A b - k * H b) :
    (∀ i, BddAbove (Set.range (loss d H P c i))) ∧
    Summable (fun i => w i * sSup (Set.range (loss d H P c i))) ∧
    0 ≤ (∑' i, w i * sSup (Set.range (loss d H P c i))) ∧
    (∑' i, w i * sSup (Set.range (loss d H P c i))) ≤
      x + (∑ i ∈ bad, w i * c i) - k * profile d H := by
  apply separate w hw (loss d H P c) hg bad
  intro S hS t
  have hs := simultaneous hd hH hA (fun i => P i (t i)) (fun i => hp i (t i))
    (fun i => w i / (t i).val) (fun i => (div_pos (hw i) (t i).property).le)
    S k hk (h S hS t)
  have he : ∑ i ∈ bad, w i * c i = ∑ i ∈ S, w i * c i :=
    sum_subset hS fun i _ hi => by rw [hc i hi, mul_zero]
  rw [loss_sum, he]
  linarith only [hs]

end TriplePrice.Mean
