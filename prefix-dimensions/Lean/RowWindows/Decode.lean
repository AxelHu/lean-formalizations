module
public import RowWindows.Wire

/-!
# Following the local bijections

The composite permutation is defined recursively using the very same
bijection at each parent for every choice of finer output digits.
An active leaf is a genuine leaf, not an arbitrary codeword.
-/

@[expose] public section
noncomputable section
namespace RowWindows.Routing

def Digits (b : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Fin (b h) × Digits b h

def Leaves : {h : ℕ} → Tree h → Type
  | _, .tip => Unit
  | _, .node k f => Σ i : Fin k, Leaves (f i)

variable {b : ℕ → ℕ} {s : ℕ}

def Wire.Chosen : {h : ℕ} → {t : Tree h} → {r : ℕ} → Wire b s t r → Type
  | _, _, _, .tip a _ => Fin a
  | _, _, _, .step _ _ sub _ => Σ i, (sub i).Chosen

def Wire.inclusion : {h : ℕ} → {t : Tree h} → {r : ℕ} →
    (w : Wire b s t r) → (w.Chosen ↪ Leaves t)
  | _, _, _, .tip a ha =>
      ⟨fun _ => (), by
        intro i j _
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega⟩
  | _, _, _, .step _ _ sub _ =>
      Function.Embedding.sigmaMap (Function.Embedding.refl _) (fun i => (sub i).inclusion)

def Wire.decode : {h : ℕ} → {t : Tree h} → {r : ℕ} →
    (w : Wire b s t r) → w.Chosen × Fin s ≃ Fin r × Digits b h
  | _, _, _, .tip a _ => by
      change Fin a × Fin s ≃ Fin (s*a) × Unit
      apply Fintype.equivOfCardEq
      simp [Nat.mul_comm]
  | h+1, .node k _, _, .step _ a sub atParent =>
      (Equiv.sigmaProdDistrib (fun i => (sub i).Chosen) (Fin s)).trans <|
      (Equiv.sigmaCongrRight fun i => (sub i).decode).trans <|
      (Equiv.sigmaProdDistrib (fun i : Fin k => Fin (a i)) (Digits b h)).symm.trans <|
      (Equiv.prodCongr (atParent.trans (Equiv.prodComm _ _)) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)

/-- The mixed-cut test produces actual leaf indices and an exact permutation
of the selected leaf/state pairs onto the state/digit pairs. -/
theorem finite_routing {h : ℕ} (t : Tree h) (hb : 0 < slots b h)
    (hc : ∀ n, Cut b t n → slots b h ≤ n) :
    ∃ s > 0, ∃ w : Wire b s t s,
      Function.Injective w.inclusion ∧ Function.Bijective w.decode := by
  obtain ⟨s,hs,⟨w⟩⟩ := (exact_criterion hb t).mp hc
  exact ⟨s,hs,w,w.inclusion.injective,w.decode.bijective⟩

end RowWindows.Routing
end
