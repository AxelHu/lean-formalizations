import ChannelEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! ### ReadScore -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! Scores on a finite experiment. Each address has its own likelihood
ratio. Conditioning it on a cell gives the ratio on that cell. -/

open Real

variable {α β : Type*} [Fintype α] [Fintype β]

namespace Law

def row (q : Law α) (g : α → ℝ) (θ : ℝ) :=
  q.avg fun i => exp (θ * g i)

def tilt (q : Law α) (g : α → ℝ) (i : α) (θ : ℝ) :=
  exp (θ * g i) / q.row g θ

lemma exp_step (a : ℝ) : HasDerivAt (fun θ => exp (θ * a)) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp

lemma avg_step (q : Law α) (z : α → ℝ → ℝ) (x : α → ℝ)
    (h : ∀ i, HasDerivAt (z i) (x i) 0) :
    HasDerivAt (fun θ => q.avg (fun i => z i θ)) (q.avg x) 0 := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i θ => q.p i * z i θ)
    (A' := fun i => q.p i * x i) fun i _ => (h i).const_mul (q.p i)

lemma row_zero (q : Law α) (g : α → ℝ) : q.row g 0 = 1 := by
  simp only [row, zero_mul, exp_zero, q.const]

lemma tilt_zero (q : Law α) (g : α → ℝ) (i : α) : q.tilt g i 0 = 1 := by
  simp [tilt, q.row_zero]

lemma tilt_step (q : Law α) (g : α → ℝ) (h : q.avg g = 0) (i : α) :
    HasDerivAt (q.tilt g i) (g i) 0 := by
  have hr : HasDerivAt (q.row g) (q.avg g) 0 :=
    q.avg_step (fun j θ => exp (θ * g j)) g (fun j => exp_step (g j))
  rw [h] at hr
  have hc := (exp_step (g i)).div hr (by rw [q.row_zero]; norm_num)
  rw [q.row_zero] at hc
  simpa only [mul_one, mul_zero, sub_zero, one_pow, div_one] using hc

lemma posterior_score (q : Law α) (z : α → ℝ → ℝ) (x : α → ℝ)
    (hz : ∀ i, z i 0 = 1) (h : ∀ i, HasDerivAt (z i) (x i) 0) :
    HasDerivAt (fun θ => log (q.avg (fun i => z i θ))) (q.avg x) 0 := by
  have hc : q.avg (fun i => z i 0) = 1 := by simp only [hz, q.const]
  have hd := (q.avg_step z x h).log (by simpa only [hc] using (one_ne_zero : (1:ℝ) ≠ 0))
  simpa only [hc, div_one] using hd

end Law

namespace Channel

def fisher (c : Channel α β) (z : α → ℝ → ℝ) :=
  c.out.avg fun y => (deriv (fun θ => log ((c.post y).avg (fun i => z i θ))) 0) ^ 2

theorem fisher_score (c : Channel α β) (z : α → ℝ → ℝ) (x : α → ℝ)
    (hz : ∀ i, z i 0 = 1) (h : ∀ i, HasDerivAt (z i) (x i) 0) :
    c.fisher z = c.info x := by
  have hd := fun y => ((c.post y).posterior_score z x hz h).deriv
  unfold fisher info
  simp_rw [hd]

end Channel

end CriticalReadout
end

/-! ### ReadPath -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! A finite word can use a different row and tangent at every site.
The derivatives add even when the tangents depend on the prefix. -/

variable {α : Type*} [Fintype α]

def ratio (n : ℕ) (q : ℕ → Law α) (g : ℕ → α → ℝ) (ω : ℕ → α) (θ : ℝ) :=
  ∏ i ∈ Finset.range n, (q i).tilt (g i) (ω i) θ

lemma ratio_zero (n : ℕ) (q : ℕ → Law α) (g : ℕ → α → ℝ) (ω : ℕ → α) :
    ratio n q g ω 0 = 1 := by
  simp only [ratio, Law.tilt_zero, Finset.prod_const_one]

lemma ratio_deriv (n : ℕ) (q : ℕ → Law α) (g : ℕ → α → ℝ) (ω : ℕ → α)
    (h : ∀ i, (q i).avg (g i) = 0) :
    HasDerivAt (ratio n q g ω) (∑ i ∈ Finset.range n, g i (ω i)) 0 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have eq : ratio (n+1) q g ω = fun θ =>
        ratio n q g ω θ * (q n).tilt (g n) (ω n) θ := by
      funext θ
      rw [ratio, Finset.prod_range_succ]
      rfl
    have hstep := ih.fun_mul ((q n).tilt_step (g n) (h n) (ω n))
    rw [ratio_zero, Law.tilt_zero, mul_one, one_mul] at hstep
    rw [eq, Finset.sum_range_succ]
    exact hstep

variable {Ω β : Type*} [Fintype Ω] [Fintype β]

theorem word_information (n : ℕ) (q : Ω → ℕ → Law α) (g : Ω → ℕ → α → ℝ)
    (words : Ω → ℕ → α) (c : Channel Ω β) (h : ∀ a i, (q a i).avg (g a i) = 0) :
    c.fisher (fun a => ratio n (q a) (g a) (words a)) =
      c.info (fun a => ∑ i ∈ Finset.range n, g a i (words a i)) :=
  c.fisher_score _ _ (fun a => ratio_zero n (q a) (g a) (words a))
    (fun a => ratio_deriv n (q a) (g a) (words a) (h a))

end CriticalReadout
end
