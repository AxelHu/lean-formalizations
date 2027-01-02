module
public import TriplePrice.DiagonalCore
public import TriplePrice.ExponentialTests
public import TriplePrice.JointThreshold

/-!
# Joint attainment over arbitrary valuation rings

This is an integral version of the joint descent lemma. It includes the
finite residue field degree bound and compares exponential sums without
integration. Both lists are obtained from the actual contraction matrices.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open IsLocalRing Fintype

universe v u
variable {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
variable {σ U A V B : Type} [Finite σ] [DecidableEq U] [DecidableEq A]
variable [Fintype V] [Fintype B] [Fintype U] [Fintype A]
variable [Nonempty V] [Nonempty B] [Nonempty U] [Nonempty A]
variable {d : ℕ}

theorem Chain.joint_attainment (p : Chain R σ U A V B d) :
    let r := min (card (V × B)) (card (U × A))
    let f := width (ResidueField R) (r * (r * d))
    ∃ x : σ → Matrix (Fin f) (Fin f) R, ∀ {S : Type v} [CommRing S] [IsDomain S]
      [ValuationRing S] (w : Cost R) (w' : Cost S) (h : R →+* S)
      (_ : ∀ a, h a ≠ 0 → w'.val (h a) = w.val a) (y : σ → S),
      let z := values w (p.amplify x)
      let z' := values w' (p.contract h y)
      (∀ c : ℝ, f * energy z' c ≤ energy z c) ∧
      (∀ β : ℝ, 0 < β → f * phi z' β ≤ phi z β) := by
  let r := min (card (V × B)) (card (U × A))
  let f := width (ResidueField R) (r * (r * d))
  have hf : 0 < f := width_pos _ _
  obtain ⟨x, hx⟩ := Chain.all_thresholds.{v, u} p
  refine ⟨x, ?_⟩
  intro S _ _ _ w w' h hv y
  let z := values w (p.amplify x)
  let z' := values w' (p.contract h y)
  have he (c : ℝ) : f * energy z' c ≤ energy z c := by
    have hc : Cap w' (p.contract h y) c (energy z c / f) :=
      hx w w' h hv y c (energy z c) ((cap_iff_energy ..).mpr le_rfl)
    rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hf)]
    exact (cap_iff_energy ..).mp hc
  exact ⟨he, fun _ hβ => compare_phi _ _ hβ he⟩

end TriplePrice.Descent
