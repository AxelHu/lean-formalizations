module
public import PrefixChoice.RigidAtoms

/-!
# Recovering the joint hidden language law from replicated visible tapes
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Trial


variable {A S Ω I W : Type} [Fintype A] [Fintype W] [Fintype Ω] [Fintype I]

/-- A schedule can be chosen for each tuple of positive tests.
Here S can include the unobserved connected component. `reports`
is an identity between finite lists of *visible* probabilities. -/
structure ScheduleEvidence (m n : ℕ) (p : Ω → ℚ) (state : I → Ω → S)
    (answers : I → Ω → Finset W) (want : I → Finset W) where
  plan : I → Schedule A S m n
  tests : ∀ i x, works (plan i) (state i x) ↔ want i ⊆ answers i x
  reports : productLaw p (fun i x => prob (plan i) (state i x))

/-- Auxiliary paths may depend on the entire tuple of requested
word intersections. The conclusion concerns all positive and
negative answers at a common hidden root. -/
theorem root_law (p : Ω → ℚ) (state : I → Ω → S)
    (answers : I → Ω → Finset W)
    (h : ∀ want, ∃ m n, Nonempty
      (ScheduleEvidence (A := A) m n p state answers want)) :
    productLaw p (fun i x t => atom (answers i x) t) := by
  apply complete_law
  intro want
  obtain ⟨m,n,⟨E⟩⟩ := h want
  have he : ∀ i x, success (E.plan i) (state i x) =
      containsAll (answers i x) (want i) := by
    intro i x
    simp only [success,E.tests,containsAll]
  simpa only [he] using independent p E.plan state E.reports

theorem score (p : Ω → ℚ) (state : I → Ω → S) (answers : I → Ω → Finset W)
    (h : ∀ want, ∃ m n, Nonempty
      (ScheduleEvidence (A := A) m n p state answers want))
    (L : I → Finset W → ℚ) :
    ∑ x, p x * ∏ i, L i (answers i x) =
      ∏ i, ∑ x, p x * L i (answers i x) := by
  have he (s : Finset W) (i : I) : ∑ u, atom s u * L i u = L i s := by
    simp [atom,ite_mul]
  simpa only [he] using integrate_products p
    (fun i x t => atom (answers i x) t) (root_law p state answers h) L

end Trial

end PrefixChoice.Rigid
