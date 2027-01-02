module
public import TriplePrice.OrbitFrame

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] {w : Value K} {P Q C X Y : Matrix I I K}

def Whole (w : Value K) {J L : Type*} (M : Matrix J L K) :=
  ∀ i j, M i j ∈ integers w

omit [DecidableEq I] in
theorem Whole.mul {J L : Type*} {U : Matrix J I K} {V : Matrix I L K}
    (h : Whole w U) (g : Whole w V) : Whole w (U*V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (integers w).sum_mem fun a _ => (integers w).mul_mem (h i a) (g a j)

theorem Whole.sum {J L B : Type*} [Fintype B] {T : B → Matrix J L K}
    (h : ∀ b, Whole w (T b)) : Whole w (∑ b, T b) := by
  intro i j
  rw [Matrix.sum_apply]
  exact (integers w).sum_mem fun b _ => h b i j

theorem Whole.adj (h : Whole w X) : Whole w X.adjugate := by
  let M : Matrix I I (integers w) := Matrix.of fun i j => ⟨_,h i j⟩
  let φ := (integers w).subtype
  have he : φ.mapMatrix M = X := rfl
  rw [← he,← φ.map_adjugate]
  exact fun i j => (M.adjugate i j).property

theorem Whole.reflect (h : Whole w X) (hu : X.det ≠ 0) (h₀ : w.v X.det = 0)
    (hy : Whole w (X*Y)) : Whole w Y := by
  have hb := h.adj.mul hy
  rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at hb
  intro i j hn
  have he : X.det * Y i j ∈ integers w := hb i j
  have hf := he (mul_ne_zero hu hn)
  rwa [w.mul hu hn,h₀,zero_add] at hf

/-- The reference map is the sum of all the individually tested arrows. -/
structure Witness [Fintype A] (w : Value K) (M : A → Matrix I I K)
    (P Q : Matrix I I K) : Prop where
  src : P.det ≠ 0
  dst : Q.det ≠ 0
  entries : ∀ a, Whole w (Q⁻¹ * M a * P)
  unit : (Q⁻¹ * (∑ a, M a) * P).det ≠ 0
  value : w.v (Q⁻¹ * (∑ a, M a) * P).det = 0

variable [Fintype A] {M : A → Matrix I I K}

/-- No separate integrality condition on the sum is needed. -/
theorem Witness.stable (h : Witness w M P Q) (D : A → Matrix I I K)
    (hd : ∀ i, (∑ a, M a)*D i = M i) : Stable w D P := by
  have hu : Whole w (Q⁻¹*(∑ a, M a)*P) := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact Whole.sum h.entries
  refine ⟨h.src,?_⟩
  intro i
  apply Whole.reflect hu h.unit h.value
  have he : P*(P⁻¹*D i*P) = D i*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv P (isUnit_iff_ne_zero.mpr h.src),
      Matrix.one_mul]
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (D i),hd]
  exact h.entries i

end TriplePrice.Profile.Orbit
