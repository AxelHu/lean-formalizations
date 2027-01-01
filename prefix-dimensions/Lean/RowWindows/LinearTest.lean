module
public import RowWindows.Hyperplane
public import Mathlib.Data.Fintype.Prod

/-!
# Prefix evaluation and sharp rounding

Levels are arbitrary finite types. The fibre condition only prescribes
the numbers of children. We evaluate a prefix tensor against covectors
at every observation and retain its leaf at the final leg.
-/

@[expose] public section
namespace RowWindows.Compare

open scoped Classical
open Finset

variable {K A B : Type*} [Field K]

theorem filter_card (s : Finset A) (p : A → Prop) [DecidablePred p] :
    #{i : s | p i} = #(s.filter p) := by
  let e : (↥s) ↪ A := ⟨fun i => i.val,Subtype.val_injective⟩
  have eq : (univ.filter (fun i : s => p i)).map e = s.filter p := by
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨j,hj,h⟩ => h ▸ ⟨j.prop,hj⟩,
      fun h => ⟨⟨i,h.1⟩,h.2,rfl⟩⟩
  rw [← eq,card_map]

theorem test_active (s : Finset A) (t : Finset B) (ht : t.Nonempty)
    (f : A → (B → K) →ₗ[K] K) :
    ∃ x : B → K, (t.filter fun j => x j ≠ 0).Nonempty ∧
        #(s.filter fun i => f i x ≠ 0) ≤ (#s / #t) * #(t.filter fun j => x j ≠ 0) := by
  let : Nonempty ↥t := ht.to_subtype
  let ext : (↥t → K) →ₗ[K] (B → K) :=
    { toFun := fun v j => if h : j ∈ t then v ⟨j,h⟩ else 0
      map_add' := by intro v w; ext i; by_cases h : i ∈ t <;> simp [h]
      map_smul' := by intro c v; ext i; by_cases h : i ∈ t <;> simp [h] }
  obtain ⟨v,hv,hs⟩ := floor_test (fun i : s => (f i).comp ext)
  have ht' : ∀ i : t, v i = ext v i := by
    intro i
    simp [ext,i.prop]
  refine ⟨ext v,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,mem_filter.mpr ⟨i.prop,by rw [← ht']; exact hi⟩⟩
  · have he : #{i : t | v i ≠ 0} = #(t.filter fun j => (ext v) j ≠ 0) := by
      rw [← filter_card t]
      congr 1
      exact filter_congr fun i _ => by rw [← ht']
    rw [Fintype.card_coe,Fintype.card_coe,he] at hs
    rw [← filter_card s]
    exact hs

structure Levels where
  vertex : ℕ → Type
  finite : ∀ n, Fintype (vertex n)
  arity : ℕ → ℕ
  positive : ∀ n, 0 < arity n
  child : ∀ n, vertex n × Fin (arity n) ≃ vertex (n+1)

attribute [instance] Levels.finite

namespace Levels
variable (X : Levels)

def parent (i : ℕ) (v : X.vertex (i+1)) : X.vertex i := ((X.child i).symm v).1

noncomputable def children {i : ℕ} (s : Finset (X.vertex i)) :=
  univ.filter (fun v => X.parent i v ∈ s)

theorem card_children {i : ℕ} (s : Finset (X.vertex i)) :
    #(X.children s) = #s * X.arity i := by
  have eq : X.children s = (s ×ˢ univ).map (X.child i).toEmbedding := by
    ext x
    simp only [children,mem_filter,mem_univ,true_and,mem_map,mem_product,and_true]
    constructor
    · intro h
      exact ⟨(X.child i).symm x,h,(X.child i).apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [parent] using hy
  rw [eq,card_map,card_product,card_univ,Fintype.card_fin]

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

end Levels
end RowWindows.Compare
