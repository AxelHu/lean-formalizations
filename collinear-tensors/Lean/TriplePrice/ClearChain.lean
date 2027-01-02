module
public import TriplePrice.FractionEnergy

/-!
# Simultaneous clearing on a whole path

The same denominator works on both sides, at every matrix size, and for
all scalars subsequently substituted in comparison fields.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Descent

universe v
variable {R K : Type*} {σ U A V B : Type} {d : ℕ}
variable [DecidableEq U] [DecidableEq A]

theorem Chain.contract_map [CommRing R] {S T : Type*} [CommRing S] [CommRing T]
    (p : Chain R σ U A V B d) (h : R →+* S) (g : S →+* T) (y : σ → S) :
    (p.contract h y).map g = p.contract (g.comp h) (fun i => g (y i)) := by
  induction p with
  | start => rw [contract, contract, Matrix.map_one g (map_zero g) (map_one g)]
  | step p F z ih =>
    rw [contract, contract, Matrix.map_mul, ih]
    congr 1
    ext i j
    simp

variable (R) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem Chain.clear [hv : Fintype V] (p : Chain K σ U A V B d) :
    ∃ (q : Chain R σ U A V B d) (a : R), a ≠ 0 ∧
      (∀ {f : ℕ} (x : σ → Matrix (Fin f) (Fin f) R),
        (q.amplify x).map (algebraMap R K) =
          algebraMap R K a • p.amplify (fun i => (x i).map (algebraMap R K))) ∧
      ∀ {T : Type v} [CommRing T] (g : K →+* T) (y : σ → T),
        q.contract (g.comp (algebraMap R K)) y =
          g (algebraMap R K a) • p.contract g y := by
  revert hv
  induction p with
  | start =>
    intro _
    refine ⟨.start, 1, one_ne_zero, ?_, ?_⟩
    · intro f x
      rw [amplify, amplify, Matrix.map_one (algebraMap R K) (map_zero _) (map_one _),
        map_one, one_smul]
    · intro T _ g y
      rw [contract, contract, map_one, map_one, one_smul]
  | @step V B W D Y d _ _ _ p F z ih =>
    intro _
    obtain ⟨q, a, ha, h₁, h₂⟩ := ih
    obtain ⟨b, hb, t, ht⟩ := finite_clear R (fun e : Y × W × V => F e.1 e.2.1 e.2.2)
    let G : Y → Matrix W V R := fun y => Matrix.of fun i j => t (y, i, j)
    have he (y i j) : algebraMap R K (G y i j) = algebraMap R K b * F y i j :=
      ht (y, i, j)
    refine ⟨.step q G z, a * b, mul_ne_zero ha hb, ?_, ?_⟩
    · intro f x
      rw [amplify, amplify, Matrix.map_mul, h₁, Matrix.mul_smul, map_mul, mul_smul,
        ← Matrix.smul_mul (algebraMap R K b)]
      congr 2
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
        map_sum, map_mul, he, Finset.mul_sum, mul_assoc]
    · intro T _ g y
      rw [contract, contract, h₂, Matrix.mul_smul, map_mul, map_mul, mul_smul,
        ← Matrix.smul_mul (g (algebraMap R K b))]
      congr 2
      ext i j
      simp only [Matrix.smul_apply, RingHom.comp_apply, Matrix.of_apply, smul_eq_mul,
        he, map_mul, Finset.mul_sum, mul_assoc]

end TriplePrice.Descent
