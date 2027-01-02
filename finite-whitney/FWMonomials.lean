import FWDeterminant
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
open Matrix Finset
namespace FiniteWhitney
/-- One index for each commutative monomial of degree at most n. -/
abbrev Words (d n : ℕ) := (j : Fin (n+1)) × Sym (Fin d) j.val

theorem words_card (d n : ℕ) :
    Fintype.card (Words d n) = (d+n).choose n := by
  unfold Words
  rw [Fintype.card_sigma]
  simp_rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  have h (k : ℕ) : ∑ i ∈ range (k+1), d.multichoose i = (d+1).multichoose k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]
  rw [h, Nat.multichoose_eq, Nat.add_right_comm d 1 n, Nat.add_sub_cancel]

variable {d n l : ℕ}

/-- The square root of the number of permutations is the tensor normalisation. -/
def monomial (x : Fin d → ℝ) (m : Sym (Fin d) l) : ℝ :=
  Real.sqrt (m.val.countPerms : ℝ) * (m.val.map x).prod

def features (n : ℕ) (x : Fin d → ℝ) (m : Words d n) : ℝ :=
  monomial x m.2

theorem monomial_dot (x y : Fin d → ℝ) (l : ℕ) :
    ∑ m : Sym (Fin d) l, monomial x m * monomial y m = (x ⬝ᵥ y)^l := by
  have he : (univ : Finset (Fin d)).sym l = univ := by
    ext
    simp
  unfold dotProduct
  rw [Finset.sum_pow, he]
  apply sum_congr rfl
  intro m _
  rw [Multiset.prod_map_mul, monomial, monomial, mul_mul_mul_comm, ← sq, Real.sq_sqrt]
  positivity

theorem feature_dot (x y : Fin d → ℝ) (n : ℕ) :
    features n x ⬝ᵥ features n y = ∑ k ∈ range (n+1), (x ⬝ᵥ y)^k := by
  unfold dotProduct features
  rw [Fintype.sum_sigma]
  simp_rw [monomial_dot]
  exact Fin.sum_univ_eq_sum_range (fun k => (x ⬝ᵥ y)^k) (n+1)

/-- The inclusion of low degrees into a larger polynomial space. -/
def liftWord (d : ℕ) (hle : n ≤ l) (w : Words d n) : Words d l :=
  ⟨w.1.castLE (Nat.succ_le_succ hle), w.2⟩

lemma liftWord_inj (hle : n ≤ l) : Function.Injective (liftWord d hle) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  obtain rfl : i = j := Fin.castLE_injective (Nat.succ_le_succ hle) (congrArg Sigma.fst he)
  have h : a = b := eq_of_heq (Sigma.mk.inj he).2
  rw [h]

def inclusion (d : ℕ) (hle : n ≤ l) : Matrix (Words d l) (Words d n) ℝ :=
  Matrix.of fun i j => (Pi.single (liftWord d hle j) (1:ℝ) : Words d l → ℝ) i

theorem inclusion_orthogonal (hle : n ≤ l) :
    (inclusion d hle)ᵀ * inclusion d hle = 1 := by
  ext i j
  rw [mul_apply']
  change (Pi.single (liftWord d hle i) (1:ℝ)) ⬝ᵥ Pi.single (liftWord d hle j) (1:ℝ) = _
  rw [single_dotProduct, one_mul, Matrix.one_apply]
  simp [Pi.single_apply, (liftWord_inj hle).eq_iff]

end FiniteWhitney
