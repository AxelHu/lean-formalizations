module
public import TriplePrice.MinorContent
public import TriplePrice.ResidueOpen

/-!
# Simultaneous attainment of all determinantal bounds

Choose one winning minor at each positive size. The block substitution is
fixed before the comparison ring, comparison point, and energy threshold.
Only a divisibility in the original valuation ring is needed.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open MvPolynomial IsLocalRing Finset

variable {R m n : Type*} [CommRing R] {σ : Type}

theorem det_degree {k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial σ R)) (d : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ k * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro g _
  refine (totalDegree_mul _ _).trans ?_
  have hz (z : ℤ) : (z : MvPolynomial σ R).totalDegree = 0 := by
    rw [← map_intCast (C : R →+* MvPolynomial σ R), totalDegree_C]
  rw [hz, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => h (g i) i)

variable {f : ℕ}

def block (ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R)
    (M : Matrix m n (MvPolynomial σ R)) : Matrix (m × Fin f) (n × Fin f) R :=
  Matrix.comp _ _ _ _ _ (M.map ρ)

theorem block_minor (ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R)
    (M : Matrix m n (MvPolynomial σ R)) {k : ℕ} (u : Fin k → m) (v : Fin k → n) :
    ((block ρ M).submatrix (Prod.map u id) (Prod.map v id)).det =
      (ρ (M.submatrix u v).det).det :=
  (Matrix.det_det (M.submatrix u v) ρ.toRingHom).symm

theorem block_factor (ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R)
    (a : R) (q : MvPolynomial σ R) (hq : IsUnit (ρ q).det) :
    (ρ (C a * q)).det ∣ a ^ f := by
  rw [C_mul', map_smul, Matrix.det_smul, Fintype.card_fin]
  simpa using mul_dvd_mul (dvd_refl (a ^ f)) (isUnit_iff_dvd_one.mp hq)

variable [IsDomain R] [ValuationRing R] [Finite σ]

/-- The cost of avoiding the bad locus is governed by the sum of the family
degree bounds, not by the number of members in those families. -/
theorem joint_choice {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (p : (i : ι) → J i → MvPolynomial σ R) (D : ι → ℕ)
    (hd : ∀ i j, (p i j).totalDegree ≤ D i) (N : ℕ) (hN : ∑ i, D i ≤ N) :
    let f := width (ResidueField R) N
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R,
      ∀ i, ∃ j a, (ρ (p i j)).det ∣ a ^ f ∧ ∀ t, C a ∣ p i t := by
  choose j a q he hn ht ha using fun i => primitive_winner (p i)
  have hq : ∑ i, (q i).totalDegree ≤ N :=
    le_trans (sum_le_sum fun i _ => (ht i).le.trans (hd i (j i))) hN
  obtain ⟨ρ, hρ⟩ := simultaneous_units q hn N hq
  refine ⟨ρ, fun i => ⟨j i, a i, ?_, ha i⟩⟩
  rw [he i]
  exact block_factor ρ _ _ (hρ i)

/-- In particular this handles a rank-deficient specialization, and the case
where all polynomial minors of a given size vanish. No threshold is an input. -/
theorem joint_minors [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (M : Matrix m n (MvPolynomial σ R)) (d r : ℕ)
    (hd : ∀ i j, (M i j).totalDegree ≤ d) :
    let f := width (ResidueField R) (r * (r * d))
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R,
      ∀ k : Fin r, ∃ (u : Fin (k.val + 1) → m) (v : Fin (k.val + 1) → n) (a : R),
        ((block ρ M).submatrix (Prod.map u id) (Prod.map v id)).det ∣ a ^ f ∧
        ∀ (s : Fin (k.val + 1) → m) (t : Fin (k.val + 1) → n),
          C a ∣ (M.submatrix s t).det := by
  let J := fun k : Fin r => (Fin (k.val + 1) → m) × (Fin (k.val + 1) → n)
  let p := fun (k : Fin r) (i : J k) => (M.submatrix i.1 i.2).det
  have h : ∀ k i, (p k i).totalDegree ≤ r * d := by
    intro k i
    exact (det_degree _ d (fun x y => hd (i.1 x) (i.2 y))).trans
      (Nat.mul_le_mul_right d k.isLt)
  obtain ⟨ρ, hρ⟩ := joint_choice p (fun _ => r * d) h (r * (r * d)) (by simp)
  refine ⟨ρ, fun k => ?_⟩
  obtain ⟨⟨u, v⟩, a, ha, ht⟩ := hρ k
  exact ⟨u, v, a, by rw [block_minor]; exact ha, fun s t => ht (s, t)⟩

end TriplePrice.Descent
