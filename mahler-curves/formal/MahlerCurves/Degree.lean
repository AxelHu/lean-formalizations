import MahlerCurves.Pivot
import MahlerCurves.Factor

/-! Scalar and two-column lower bounds, including every sublattice.
Here P can be the primitive minimal polynomial at the parameter. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

variable {a t : ℝ} {p : ℤ[X]}

theorem Common.column (hp : Common a p) (L : Submodule ℤ (Column n))
    (h : ∀ x ∈ L, x ∈ integral _ ∧ (col n x).eval a = 0) :
    (measure p ^ 2) ^ rk L ≤ disc L := by
  induction hr : rk L using Nat.strong_induction_on generalizing L with
  | h s ih =>
    by_cases he : L = ⊥
    · subst L
      rw [← hr,disc_bot,rk,finrank_bot,pow_zero]
    have hl : L ≤ integral _ := fun x hx => (h x hx).1
    obtain ⟨i,hi⟩ := top_index he
    obtain ⟨x,hx,hn,hdisc,hd⟩ := hi.step hl
    let T := low (entry i) L
    have ht : ∀ z ∈ T, z ∈ integral _ ∧ (col n z).eval a = 0 :=
      fun z hz => h z (low_le _ _ hz)
    have hlt : rk T < s := by rw [← hr,hd]; exact Nat.lt_succ_self _
    have hu := ih (rk T) hlt T ht rfl
    have hv : measure p ^ 2 ≤ ‖out T x‖^2 := by
      have hm := out_sub T x
      have hj := hp.span_dvd ht _ hm
      have hn' : (col n x).coeff (i : ℕ) ≠ 0 := by rwa [col_coeff]
      have hz := (hi.lower _ hm).trans_le (le_degree_of_ne_zero hn')
      simpa using hp.residual (h x hx).1 (h x hx).2 hj hz
    rw [← hr, hd,pow_succ,hdisc]
    exact mul_le_mul hu hv (sq_nonneg _) (le_trans (by positivity) hu)

theorem Common.first_axis (hp : Common a p) {L : Submodule ℤ (Plane n)}
    (hL : L ≤ kernel n a t) (hs : ∀ v ∈ L, sndC n v = 0) :
    (measure p ^ 2) ^ rk L ≤ disc L := by
  letI := ((kernel_integral _ _ _).down hL).discrete
  have hint : ∀ x ∈ high (fstC n) L, x ∈ integral _ ∧ (col n x).eval a = 0 := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (high_mem _ _ _).mp hx
    obtain ⟨hi,he⟩ := kernel_mem.mp (hL hv)
    refine ⟨((pair_int _).mp hi).1,?_⟩
    change (col n (fstC n v)).eval a + (col n (sndC n v)).eval a * t = 0 at he
    simpa [hs v hv] using he
  have hl : low (fstC n) L = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨hi,hv'⟩ := (low_mem _ _ _).mp hv
    rw [Submodule.mem_bot]
    exact AB_zero (by simp [Acol,hv']) (by simp [Bcol,hs v hi])
  have hint' : high (fstC n) L ≤ integral _ := fun x hx => (hint x hx).1
  letI := ((integral_form _).down hint').discrete
  obtain ⟨hd,hr⟩ := disc_contract (fstC n) L fst_norm
  rw [hl,disc_bot, one_mul] at hd
  rw [hr,hl,show rk (⊥ : Submodule ℤ (Plane n)) = 0 from finrank_bot ℤ _,zero_add]
  exact (hp.column _ hint).trans hd

theorem Common.pair_split (hp : Common a p) {L : Submodule ℤ (Plane n)}
    (hL : L ≤ kernel n a t) :
    ∃ d e : ℕ, d + e = rk L ∧ e ≤ n ∧
      (measure p ^ 2) ^ d ≤ disc L ∧
      ((∀ x ∈ L, (Bcol n x).eval a = 0) → (measure p ^ 2) ^ rk L ≤ disc L) := by
  letI := ((kernel_integral _ _ _).down hL).discrete
  have hl : high (sndC n) L ≤ integral _ := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (high_mem _ _ _).mp hx
    exact ((pair_int v).mp (kernel_mem.mp (hL hv)).1).2
  have hi := (integral_form _).down hl
  letI := hi.discrete
  obtain ⟨hd,hr⟩ := disc_contract (sndC n) L snd_norm
  have hu := hp.first_axis ((low_le (sndC n) L).trans hL)
    (fun x hx => ((low_mem _ _ x).mp hx).2)
  refine ⟨_,_,hr.symm,column_rank _,?_,?_⟩
  · exact (le_mul_of_one_le_right (by positivity) hi.one_le).trans
      ((mul_le_mul_of_nonneg_right hu (disc_pos _).le).trans hd)
  · intro h
    have hv := hp.column (high (sndC n) L) (by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := (high_mem _ _ _).mp hx
      exact ⟨hl hx,h v hv⟩)
    rw [hr,pow_add]
    exact (mul_le_mul hu hv (by positivity) (disc_pos _).le).trans hd

end MahlerCurves
