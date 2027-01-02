module
public import TriplePrice.ClearChain

/-!
# One field contraction for every threshold and every positive slope

The ring homomorphisms live in a commutative square of valuation rings
and fraction fields. Only the entries of the auxiliary matrices must be
integral. The physical matrices have arbitrary field coefficients.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open IsLocalRing Fintype

universe v l
variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {σ U A V B : Type} [Finite σ] [DecidableEq U] [DecidableEq A]
variable [Fintype V] [Fintype B] [Fintype U] [Fintype A]
variable [Nonempty V] [Nonempty B] [Nonempty U] [Nonempty A]
variable {d : ℕ}

theorem Chain.joint_field (p : Chain K σ U A V B d) :
    let r := min (card (V × B)) (card (U × A))
    let f := width (ResidueField R) (r * (r * d))
    ∃ x : σ → Matrix (Fin f) (Fin f) R, ∀ {S : Type v} [CommRing S] [IsDomain S]
      [ValuationRing S] {L : Type l} [Field L] [Algebra S L] [IsFractionRing S L]
      (w : Cost R) (w' : Cost S) (h : R →+* S) (g : K →+* L)
      (_ : (algebraMap S L).comp h = g.comp (algebraMap R K))
      (_ : ∀ a, h a ≠ 0 → w'.val (h a) = w.val a) (y : σ → S),
      let z := fieldValues w (p.amplify (fun i => (x i).map (algebraMap R K)))
      let z' := fieldValues w' (p.contract g (fun i => algebraMap S L (y i)))
      (∀ c : ℝ, f * energy z' c ≤ energy z c) ∧
      (∀ β : ℝ, 0 < β → f * phi z' β ≤ phi z β) := by
  let r := min (card (V × B)) (card (U × A))
  let f := width (ResidueField R) (r * (r * d))
  obtain ⟨q, a, ha, hx, hy⟩ := Chain.clear.{l} R p
  obtain ⟨x, hu⟩ := Chain.joint_attainment.{v} q
  refine ⟨x, ?_⟩
  intro S _ _ _ L _ _ _ w w' h g hg hw y
  let M := p.amplify (fun i => (x i).map (algebraMap R K))
  let N := p.contract g (fun i => algebraMap S L (y i))
  have hs : algebraMap S L (h a) = g (algebraMap R K a) := DFunLike.congr_fun hg a
  have hn : h a ≠ 0 := by
    intro he
    rw [he, map_zero] at hs
    exact ha (IsFractionRing.injective R K (g.injective (by rw [map_zero, map_zero, hs])))
  let P : Model R M := ⟨a, ha, q.amplify x, hx x⟩
  let Q : Model S N := ⟨h a, hn, q.contract h y, by rw [q.contract_map, hg, hy, hs]⟩
  have he (c : ℝ) : f * energy (fieldValues w' N) c ≤ energy (fieldValues w M) c := by
    rw [Q.evaluate, P.evaluate]
    change f * energy _ (c + w'.val (h a)) ≤ energy _ (c + w.val a)
    rw [hw a hn]
    exact (hu w w' h hw y).1 _
  exact ⟨he, fun _ hβ => compare_phi _ _ hβ he⟩

end TriplePrice.Descent
