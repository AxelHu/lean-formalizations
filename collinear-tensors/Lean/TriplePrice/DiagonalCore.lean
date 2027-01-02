module
public import TriplePrice.SplitPivot

/-!
# Rectangular diagonal cores exist over arbitrary valuation rings

The diagonal need not be sorted. This suffices for all hinge sums and prices,
and even the zero matrix has a presentation (with empty index type).
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Descent

open Matrix Fintype IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
variable {m n : Type} [Fintype m] [Fintype n]

structure Presentation (M : Matrix m n R) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  z : I → R
  core : Core M z

attribute [instance] Presentation.fin Presentation.dec

omit [IsDomain R] [ValuationRing R] in
theorem empty_presentation : Nonempty (Presentation (0 : Matrix m n R)) := by
  classical
  refine ⟨⟨Empty, Empty.elim, ?_⟩⟩
  exact ⟨fun i => i.elim, ⟨0, 0, by simp⟩, ⟨0, 0, by ext i; exact i.elim⟩⟩

theorem exists_presentation (M : Matrix m n R) : Nonempty (Presentation M) := by
  classical
  induction hk : card m using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hz : M = 0
    · rw [hz]
      exact empty_presentation
    have hex : ∃ i j, M i j ≠ 0 := by
      by_contra! h
      exact hz (Matrix.ext h)
    obtain ⟨i', j', hn⟩ := hex
    obtain ⟨⟨i, j⟩, _, hw⟩ := least_factor (fun e : m × n => M e.1 e.2)
      Finset.univ ⟨(i', j'), Finset.mem_univ _⟩
    have hp : M i j ≠ 0 := by
      intro h
      have hd : M i j ∣ M i' j' := hw (i', j') (Finset.mem_univ _)
      exact hn (zero_dvd_iff.mp (h ▸ hd))
    have hc (a : m) : ∃ x, M a j = x * M i j := by
      obtain ⟨x, hx⟩ := hw (a, j) (Finset.mem_univ _)
      exact ⟨x, (show M a j = M i j * x from hx).trans (mul_comm ..)⟩
    choose l hl using hc
    choose r hr using fun t : n =>
      (show M i j ∣ M i t from hw (i, t) (Finset.mem_univ _))
    have hi : l i = 1 := mul_right_cancel₀ hp ((hl i).symm.trans (one_mul _).symm)
    obtain ⟨fu, gu⟩ := pivot_rows M i l hi
    obtain ⟨fv, gv⟩ := pivot_cols M i j l r hl hr
    have hlt : card {a // a ≠ i} < k := by
      rw [← hk]
      exact card_subtype_lt (x := i) (not_not.mpr rfl)
    obtain ⟨D⟩ := ih _ hlt (residual M i l) rfl
    refine ⟨⟨Unit ⊕ D.I,
      Sum.elim (fun _ => M i j) D.z, ?_⟩⟩
    have hf : Through (residual M i l) (diagonal D.z) := D.core.forward
    have hg : Through (diagonal D.z) (residual M i l) := D.core.reverse
    constructor
    · rintro (_ | a)
      · exact hp
      exact D.core.nz a
    · rw [← head_diag]
      exact (fu.trans fv).trans (hf.head _)
    · rw [← head_diag]
      exact (hg.head _).trans (gv.trans gu)

/-- Choose once for all objectives. -/
def presentation (M : Matrix m n R) := Classical.choice (exists_presentation M)

def values (w : Cost R) (M : Matrix m n R) : (presentation M).I → ℝ :=
  w.val ∘ (presentation M).z

theorem cap_iff_energy (w : Cost R) (M : Matrix m n R) (c b : ℝ) :
    Cap w M c b ↔ energy (values w M) c ≤ b :=
  (presentation M).core.cap_iff

end TriplePrice.Descent
