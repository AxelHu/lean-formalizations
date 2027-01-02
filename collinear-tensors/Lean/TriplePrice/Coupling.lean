module
public import TriplePrice.PivotRank
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Coupling separate subspace laws along arrows

Write a uniform finite law as a list, allowing repetitions. Reordering
the target list can be chosen separately for each arrow. A maximizer
of the intersection score, with ties broken by dimension, respects
every such arrow simultaneously.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Coupling

open Module Finset
open scoped Classical

variable {k V W I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Fintype I]

def dim (A : Submodule k V) : ℕ := finrank k A

theorem dim_le (A : Submodule k V) : dim A ≤ finrank k V := A.finrank_le

theorem dim_mono {A B : Submodule k V} (h : A ≤ B) : dim A ≤ dim B :=
  Submodule.finrank_mono h

/-- The total number of dimensions shared with the sample. -/
def overlap (X : I → Submodule k V) (A : Submodule k V) : ℕ := ∑ i, dim (A ⊓ X i)

theorem overlap_le (X : I → Submodule k V) (A : Submodule k V) :
    overlap X A ≤ Fintype.card I * dim A := by
  calc
    overlap X A ≤ ∑ _ : I, dim A := sum_le_sum fun _ _ => dim_mono inf_le_left
    _ = _ := by simp

def score (X : I → Submodule k V) (m j : ℕ) (A : Submodule k V) : ℤ :=
  (m : ℤ) * overlap X A - (j : ℤ) * dim A

structure Best (X : I → Submodule k V) (m j : ℕ) (A : Submodule k V) : Prop where
  optimal : ∀ B, score X m j B ≤ score X m j A
  maximal : ∀ B, score X m j B = score X m j A → dim B ≤ dim A

theorem best_exists (X : I → Submodule k V) (m j : ℕ) : ∃ A, Best X m j A := by
  let P := fun z : ℤ => ∃ A, score X m j A = z
  have hp : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨(m : ℤ) * (Fintype.card I * finrank k V), ?_⟩
    rintro z ⟨A,rfl⟩
    unfold score
    refine (sub_le_self _ (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))).trans ?_
    apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact_mod_cast (overlap_le X A).trans (Nat.mul_le_mul_left _ (dim_le A))
  obtain ⟨z,⟨A,hA⟩,hz⟩ := Int.exists_greatest_of_bdd hp ⟨_, ⊤, rfl⟩
  let Q := fun n => ∃ B, score X m j B = z ∧ dim B = n
  obtain ⟨B,hB,hB'⟩ := Nat.findGreatest_spec (P := Q) (dim_le A) ⟨A,hA,rfl⟩
  refine ⟨B, fun C => ?_, fun C hC => ?_⟩
  · rw [hB]
    exact hz _ ⟨C,rfl⟩
  · rw [hB']
    exact Nat.le_findGreatest (P := Q) (dim_le C) ⟨C,hC.trans hB,rfl⟩

def selected (X : I → Submodule k V) (m j : ℕ) : Submodule k V :=
  (best_exists X m j).choose

theorem selected_best (X : I → Submodule k V) (m j : ℕ) :
    Best X m j (selected X m j) := (best_exists X m j).choose_spec

/-- Transfer a subspace through an arrow up to the part already in B. -/
theorem dimension_exchange (f : V →ₗ[k] W) (A : Submodule k V) (B : Submodule k W) :
    dim A + dim B = dim (A ⊓ B.comap f) + dim (B ⊔ A.map f) := by
  have hr := rank_split A f
  have hr' := rank_split (A ⊓ B.comap f) f
  have hm := Submodule.finrank_sup_add_finrank_inf_eq B (A.map f)
  have hk : (A ⊓ B.comap f) ⊓ f.ker = A ⊓ f.ker := by
    rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap (p := B))]
  rw [hk, ← Submodule.map_inf_eq_map_inf_comap, inf_comm (A.map f)] at hr'
  unfold dim
  omega

theorem intersection_exchange (f : V →ₗ[k] W)
    (A X : Submodule k V) (B Y : Submodule k W) (h : X.map f ≤ Y) :
    dim (A ⊓ X) + dim (B ⊓ Y) ≤
      dim ((A ⊓ B.comap f) ⊓ X) + dim ((B ⊔ A.map f) ⊓ Y) := by
  have he := dimension_exchange f (A ⊓ X) (B ⊓ Y)
  have h1 : (A ⊓ X) ⊓ (B ⊓ Y).comap f ≤ (A ⊓ B.comap f) ⊓ X :=
    fun _ hu => ⟨⟨hu.1.1,hu.2.1⟩,hu.1.2⟩
  have h2 : (B ⊓ Y) ⊔ (A ⊓ X).map f ≤ (B ⊔ A.map f) ⊓ Y := by
    refine sup_le (inf_le_inf le_sup_left le_rfl) (le_inf ?_ ?_)
    · exact (Submodule.map_mono inf_le_left).trans le_sup_right
    · exact (Submodule.map_mono inf_le_right).trans h
  exact he.le.trans (Nat.add_le_add (dim_mono h1) (dim_mono h2))

/-- Each arrow may supply its own permutation. The selected subspaces
in the conclusion only depend on their respective samples and m,j. -/
theorem selected_map
    {X : I → Submodule k V} {Y : I → Submodule k W} (f : V →ₗ[k] W)
    (e : Equiv.Perm I) (h : ∀ i, (X i).map f ≤ Y (e i)) (m j : ℕ) :
    (selected X m j).map f ≤ selected Y m j := by
  let A := selected X m j
  let B := selected Y m j
  let A' := A ⊓ B.comap f
  let B' := B ⊔ A.map f
  have h1 : overlap X A + overlap Y B ≤ overlap X A' + overlap Y B' := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      intersection_exchange f A (X i) B (Y (e i)) (h i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp e (fun i => dim (B ⊓ Y i)),
      Equiv.sum_comp e (fun i => dim (B' ⊓ Y i))] at hsum
    exact hsum
  have h2 : dim A + dim B = dim A' + dim B' := dimension_exchange f A B
  have h3 : score X m j A + score Y m j B ≤ score X m j A' + score Y m j B' := by
    have hr : (overlap X A : ℤ) + overlap Y B ≤ (overlap X A' : ℤ) + overlap Y B' := by
      exact_mod_cast h1
    have hd : (dim A : ℤ) + dim B = (dim A' : ℤ) + dim B' := by exact_mod_cast h2
    unfold score
    rw [sub_add_sub_comm, sub_add_sub_comm, ← mul_add, ← mul_add, ← mul_add, ← mul_add, hd]
    exact Int.sub_le_sub (Int.mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg m)) le_rfl
  have h4 : score X m j A' ≤ score X m j A := (selected_best X m j).optimal A'
  have h5 : score Y m j B' ≤ score Y m j B := (selected_best Y m j).optimal B'
  have hd : dim B' ≤ dim B := (selected_best Y m j).maximal B' (by change _ = score Y m j B; omega)
  exact (show A.map f ≤ B' from le_sup_right).trans
    (Submodule.eq_of_le_of_finrank_le (show B ≤ B' from le_sup_left) hd).ge

end TriplePrice.Coupling
