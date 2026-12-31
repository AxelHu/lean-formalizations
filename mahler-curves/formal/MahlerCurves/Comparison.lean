import MahlerCurves.LatticeInput
import MahlerCurves.Primitive
import MahlerCurves.Rate

/-! Exact endpoints, change of law and arbitrary additional finite records.
The selected region depends only on the parameter point. -/

noncomputable section
namespace MahlerCurves
open Real Filter
open scoped Topology Polynomial
variable {n : ℕ} {a t b : ℝ}

open scoped Classical
variable {s : Region} {Ω α : Type*} [Fintype Ω] {p q : Ω → ℝ}

def errorTerm (a : ℝ) :=
  if IsAlgebraic ℚ a then cost (measure (primitive a)) else 0

theorem end_bound {r k : ℝ}
    (h : ∀ P : ℤ[X], Common a P → ∀ b : ℝ, 0 < b → b < measure P →
      r ≤ k + (n:ℝ) * cost b) :
    r ≤ k + (n:ℝ) * errorTerm a := by
  unfold errorTerm
  split_ifs with ha
  · let M := measure (primitive a)
    have hp := (primitive_spec ha).1
    have hm : 0 < M := zero_lt_one.trans_le (measure_one hp.nonzero)
    have hh : Tendsto cost (𝓝[<] M) (𝓝 (cost M)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (cost_continuous hm)
    apply ge_of_tendsto ((hh.const_mul (n:ℝ)).const_add k)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm),self_mem_nhdsWithin]
      with x hx hxr
    exact h _ hp x hx hxr
  · apply ge_of_tendsto ((cost_limit.const_mul (n:ℝ)).const_add k)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    obtain ⟨P,hP,hxP⟩ := exists_larger (a := a) (b := x) (fun h => ha h.1)
    exact h P hP x hx hxP

theorem Lift.comparison (h : Lift a t s) (hi : LatticeInput) (w : Ω → Word n) (D : Ω → α)
    (hp : Law p) (hq : Law q) (hac : ∀ i, 0 < p i → 0 < q i)
    {m : Plane n} (hm : Laplace q (code ∘ w) m) :
    0 ≤ gap w D p a t s ∧ gap w D p a t s ≤ KL p q + (n:ℝ) * errorTerm a :=
  ⟨h.gap_nn hp w D, end_bound fun _ hP _ hb hlt =>
    h.finite hP hb hlt w D hp hq hac hm (hi.ceiling hb)⟩

theorem Lift.records (h : Lift a t s) (hi : LatticeInput)
    (w : Ω → Word n) (D : Ω → α) (hp : Law p) {r : Fin n → Fin 3 → ℝ}
    (hr : ∀ i, Law (r i)) (hw : ∀ u, mass p w u = prodLaw r u) :
    0 ≤ gap w D p a t s ∧ gap w D p a t s ≤ (n:ℝ) * errorTerm a := by
  have hm : Laplace p (code ∘ w) (meanCode r) := by
    intro v
    refine le_trans (le_of_eq ?_) (laplace_words hr v)
    rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) w]
    apply Finset.sum_congr rfl
    intro u _
    rw [← hw,mass,Finset.sum_mul]
    apply Finset.sum_congr (by ext j; simp)
    intro i hi
    rw [Function.comp_apply,(in_cell.mp hi).2]
  simpa only [KL,sub_self,mul_zero,Finset.sum_const_zero,zero_add] using
    h.comparison hi w D hp hp (fun _ h => h) hm

theorem join_const (p : Ω → ℝ) (X : Ω → α) :
    entropy p (join X (fun _ => ())) = entropy p X := by
  have he (i j : Ω) : join X (fun _ => ()) i = join X (fun _ => ()) j ↔ X i = X j := by
    simp [join]
  simp only [entropy,mass_sum,he]

theorem mass_id (p : Ω → ℝ) (i : Ω) : mass p id i = p i := by
  rw [mass]
  apply (Finset.sum_eq_single i ?_ ?_).trans rfl
  · intro j hj hne
    exact (hne (in_cell.mp hj).2).elim
  · intro hi
    exact (hi (in_cell.mpr ⟨Finset.mem_univ i,rfl⟩)).elim

theorem Lift.product (h : Lift a t s) (hi : LatticeInput)
    {r : Fin n → Fin 3 → ℝ} (hr : ∀ i, Law (r i)) :
    0 ≤ entropy (prodLaw r) (reading s) - entropy (prodLaw r) (readAt a t) ∧
    entropy (prodLaw r) (reading s) - entropy (prodLaw r) (readAt a t) ≤
      (n:ℝ) * errorTerm a := by
  simpa only [gap,Function.comp_id,join_const] using
    h.records hi id (fun _ => ()) (prod_law hr) hr (mass_id (prodLaw r))

end MahlerCurves
