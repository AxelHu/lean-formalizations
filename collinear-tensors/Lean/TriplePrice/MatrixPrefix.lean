module
public import TriplePrice.StrictSplitting
public import TriplePrice.SortedDiagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


open Profile LinearMap
variable {I J L : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype L]

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem filtered_matrix {F : Steps K X} {G : Steps K Y} {p : X →ₗ[K] Y}
    {B : Basis I K X} {C : Basis L K Y} {a : I → ℝ} {b : L → ℝ}
    (hB : F.Splits B a) (hC : G.Splits C b) (hp : Carries F G p) :
    Filtered (zeroValue K) (toMatrix B C p) b a 0 := by
  intro i j hn
  rw [toMatrix_apply] at hn
  have h := (hC (a j) _).mp (hp _ _ (axis_mem hB j)) i hn
  simpa [zeroValue] using h

variable {n : ℕ}

omit [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y] in
theorem transport {B : Basis I K X} {C : Basis J K W} {A : Basis L K Y}
    {D : Steps K X} {F G : Steps K W} {E : Steps K Y}
    {a b : J → ℝ} {x : I → ℝ} {y : L → ℝ}
    (hx : D.Splits B x) (hy : E.Splits A y) (ha : F.Splits C a) (hb : G.Splits C b)
    {p : X →ₗ[K] W} {i : W →ₗ[K] Y}
    (hp : Carries D F p) (hi : Carries G E i) {k : ℕ} {q : ℝ}
    (h : Lower (zeroValue K) (1 : Matrix J J K) b a k q) :
    Lower (zeroValue K) (toMatrix B A (i.comp p)) y x k q := by
  have ht := (h.left (filtered_matrix hb hy hi)).right (filtered_matrix hx ha hp)
  rw [LinearMap.toMatrix_comp B C A]
  simpa only [Matrix.mul_one, mul_zero, sub_zero] using ht

omit [FiniteDimensional K W] in
theorem matrix_prefix [DecidableEq L] (D : Degree K X) (E : Degree K Y)
    (p : X →ₗ[K] W) (hp : Function.Surjective p) (i : W →ₗ[K] Y) (hi : Function.Injective i)
    {B : Basis I K X} {C : Basis (Fin n) K W} {A : Basis L K Y}
    {a b : Fin n → ℝ} {x : I → ℝ} {y : L → ℝ}
    (hx : D.steps.Splits B x) (hy : E.steps.Splits A y)
    (ha : (D.projection p hp).Splits C a) (hb : (E.intersection i hi).Splits C b)
    (hm : Monotone (fun j => b j - a j)) (k : Fin n) (q : ℝ) :
    Lower (zeroValue K) (toMatrix B A (i.comp p)) y x (k.val+1) q ↔
      q ≤ Pin.initialSum (fun j => b j - a j) k := by
  rw [← identity_prefix (K := K) a b hm]
  constructor
  · intro h
    obtain ⟨s, hs, hsf⟩ := section_of_quotient D p hp ha
    obtain ⟨r, hr, hrf⟩ := retraction_of_subspace E i hi
    have h₀ := (h.left (filtered_matrix hy hb hrf)).right (filtered_matrix ha hx hsf)
    have he : toMatrix A C r * toMatrix B A (i.comp p) * toMatrix C B s = 1 := by
      rw [← LinearMap.toMatrix_comp B A C, ← LinearMap.toMatrix_comp C B C,
        ← LinearMap.comp_assoc, hr, LinearMap.id_comp, hs, toMatrix_id]
    simpa only [he, mul_zero, sub_zero] using h₀
  exact transport hx hy ha hb (p := p) (i := i)
    (fun _ z hz => ⟨z,hz,rfl⟩) (fun _ _ h => h)

end TriplePrice.Flags
