module
public import CantorModuli.Weighted

/-!
# Integer costs for arbitrary finite prefix trees

One parent is specified for each vertex. No level-homogeneity of the
target or the source is part of the obstruction.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

structure Forest where
  vertex : ℕ → Type
  finite : ∀ n, Fintype (vertex n)
  parent : ∀ i, vertex (i+1) → vertex i

attribute [instance] Forest.finite

variable {K : Type*} [Field K]
namespace Forest
variable (X : Forest)

noncomputable def below {i : ℕ} (v : X.vertex i) : Finset (X.vertex (i+1)) :=
  univ.filter (fun w => X.parent i w = v)

noncomputable def children {i : ℕ} (s : Finset (X.vertex i)) :=
  univ.filter (fun v => X.parent i v ∈ s)

theorem children_sum {i : ℕ} (s : Finset (X.vertex i))
    (f : X.vertex (i+1) → ℕ) :
    ∑ v ∈ X.children s, f v = ∑ u ∈ s, ∑ v ∈ X.below u, f v := by
  have h : ∀ v ∈ X.children s, X.parent i v ∈ s := fun _ hv => (mem_filter.mp hv).2
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro u hu
  congr 1
  ext v
  simp [children,below]
  rintro rfl
  exact hu

abbrev Covectors (K : Type*) := ∀ i, X.vertex (i+1) → K

def evaluate (x : X.Covectors K) : ∀ i, X.vertex i → K
  | 0 => fun _ => 1
  | i+1 => fun v => evaluate x i (X.parent i v) * x i v

noncomputable def active (x : X.Covectors K) (i : ℕ) :=
  univ.filter (fun v => X.evaluate x i v ≠ 0)

theorem active_zero (x : X.Covectors K) :
    X.active x 0 = univ := by simp [active,evaluate]

theorem active_succ (x : X.Covectors K) (i : ℕ) :
    X.active x (i+1) = (X.children (X.active x i)).filter (fun v => x i v ≠ 0) := by
  ext v
  simp [active,children,evaluate]

theorem active_congr {x y : X.Covectors K} (i : ℕ) (h : ∀ j < i, x j = y j) :
    X.active x i = X.active y i := by
  induction i with
  | zero => rw [active_zero,active_zero]
  | succ i ih =>
    rw [active_succ,active_succ,ih (by intro j hj; exact h j (by omega)),h i (by omega)]

abbrev Charges := ∀ i, X.vertex i → ℕ

/-- Numerators and denominators need not be reduced. The strict
inequality is exactly the lower inequality defining the ceiling. -/
structure Prices (p q : ℕ → ℕ) (n : ℕ) (c : X.Charges) : Prop where
  pos : ∀ i ≤ n, ∀ v, 0 < c i v
  leaf : ∀ v, c n v = 1
  upper : ∀ i < n, ∀ u, q i * (∑ v ∈ X.below u, c (i+1) v) ≤ p i * c i u
  lower : ∀ i < n, ∀ u, p i * (c i u-1) < q i * (∑ v ∈ X.below u, c (i+1) v)

variable {X} {n : ℕ} {p q : ℕ → ℕ} {c : X.Charges}

theorem Prices.upper_total (h : X.Prices p q n c)
    {i : ℕ} (hi : i < n) (s : Finset (X.vertex i)) :
    q i * (∑ v ∈ X.children s, c (i+1) v) ≤ p i * (∑ u ∈ s, c i u) := by
  rw [children_sum, mul_sum, mul_sum]
  exact sum_le_sum fun u _ => h.upper i hi u

theorem Prices.lower_total (h : X.Prices p q n c)
    {i : ℕ} (hi : i < n) {s : Finset (X.vertex i)} (hs : s.Nonempty) :
    p i * (∑ u ∈ s, (c i u-1)) < q i * (∑ v ∈ X.children s, c (i+1) v) := by
  rw [children_sum, mul_sum, mul_sum]
  exact sum_lt_sum_of_nonempty hs fun u _ => h.lower i hi u

end Forest

abbrev Maps (S T : Forest) (K : Type*) [Field K] :=
  ∀ i, S.vertex (i+1) → (T.vertex (i+1) → K) →ₗ[K] K

def pull {S T : Forest} (F : Maps S T K) (x : T.Covectors K) :
    S.Covectors K := fun i v => F i v (x i)

def Converts {S T : Forest} (n : ℕ) (F : Maps S T K)
    (D : T.vertex n → S.vertex n → K) : Prop :=
  ∀ (x : T.Covectors K) (v : T.vertex n),
    T.evaluate x n v = ∑ w, D v w * S.evaluate (pull F x) n w

end CantorModuli.Tree
