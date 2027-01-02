module
public import CantorModuli.Pruned

/-!
# A field-independent test for a rank budget

Recompute the integer ceiling price on each ancestral subtree. This
is a finite criterion; efficiency of the search is not asserted.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset
variable {K : Type*} [Field K] {n : ℕ}

namespace Forest
variable (T : Forest) (s : Finset (T.vertex n))

def embed (i : ℕ) (v : (T.pruned s).vertex i) : T.vertex i := v.val

theorem embed_mem (v : (T.pruned s).vertex n) : T.embed s n v ∈ s :=
  by
    have hh : T.embed s n v ∈ T.above s n := v.property
    rwa [T.top_level s] at hh

noncomputable def restrict (i : ℕ) :
    (T.vertex i → K) →ₗ[K] ((T.pruned s).vertex i → K) where
  toFun f v := f (T.embed s i v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_pad (i : ℕ) (f : (T.pruned s).vertex i → K) :
    T.restrict s i (pad K (T.above s i) f) = f := by
  funext v
  change pad K (T.above s i) f v.val = _
  simp [pad,v.property]
  rfl

theorem observe (x : T.Covectors K) (i : ℕ) (v : (T.pruned s).vertex i) :
    (T.pruned s).evaluate (fun j => T.restrict s (j+1) (x j)) i v =
      T.evaluate x i (T.embed s i v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Forest.evaluate,ih]
    rfl

end Forest

variable {S T : Forest} {i : ℕ} {s : Finset (T.vertex (i+1))}

theorem Hits.convert {F : Maps S T K} {D : T.vertex (i+1) → S.vertex (i+1) → K}
    (h : Hits s F D) :
    ∃ (G : Maps S (T.pruned s) K)
        (E : (T.pruned s).vertex (i+1) → S.vertex (i+1) → K), Converts (i+1) G E := by
  let G : Maps S (T.pruned s) K :=
    fun j v => (F j v).comp (pad K (T.above s (j+1)))
  refine ⟨G,fun v => D (T.embed s (i+1) v),?_⟩
  intro x v
  let y : T.Covectors K := fun j => pad K (T.above s (j+1)) (x j)
  have he : (fun j => T.restrict s (j+1) (y j)) = x :=
    funext fun j => T.restrict_pad s (j+1) (x j)
  have hz := T.observe s y (i+1) v
  rw [he, h _ (T.embed_mem s v) y] at hz
  exact hz

theorem Converts.hits {G : Maps S (T.pruned s) K}
    {E : (T.pruned s).vertex (i+1) → S.vertex (i+1) → K} (h : Converts (i+1) G E) :
    ∃ (F : Maps S T K) (D : T.vertex (i+1) → S.vertex (i+1) → K), Hits s F D := by
  let F : Maps S T K := fun j v => (G j v).comp (T.restrict s (j+1))
  let D (v : T.vertex (i+1)) :=
    if hv : v ∈ T.above s (i+1) then E (⟨v,hv⟩ : ↥(T.above s (i+1))) else 0
  refine ⟨F,D,?_⟩
  intro v hv x
  have hh : v ∈ T.above s (i+1) := by rwa [T.top_level]
  let u : (T.pruned s).vertex (i+1) := (⟨v,hh⟩ : ↥(T.above s (i+1)))
  have he := h (fun j => T.restrict s (j+1) (x j)) u
  rw [T.observe s x (i+1) u] at he
  simp only [D,dite_eq_left hh]
  exact he

/-- A fully discrete criterion. The target needs only one root.
The depth is positive, so the final observation carries leaf labels. -/
theorem rank_budget (K : Type*) [Field K] {p : ℕ → ℕ} (g : Regular S p)
    (ht : Fintype.card (T.vertex 0) = 1) (i r : ℕ) :
    (∃ (F : Maps S T K) (D : T.vertex (i+1) → S.vertex (i+1) → K),
      loss F D ≤ r) ↔
    ∃ s : Finset (T.vertex (i+1)), Fintype.card (T.vertex (i+1)) ≤ s.card + r ∧
      (T.pruned s).quote p (fun _ => 1) (i+1) ≤ Fintype.card (S.vertex 0) := by
  constructor
  · rintro ⟨F,D,h⟩
    obtain ⟨a,G,E,hit,hsize⟩ := extract F D
    refine ⟨a,by omega,?_⟩
    rcases a.eq_empty_or_nonempty with ha | ha
    · subst a
      have he : T.above (∅ : Finset (T.vertex (i+1))) 0 = ∅ := by
        suffices ∀ j ≤ i+1, T.above (∅ : Finset (T.vertex (i+1))) j = ∅ from
          this 0 (by omega)
        intro j hj
        induction hj using Nat.decreasingInduction with
        | self => rw [T.top_level]
        | of_succ _ h' ih => rw [T.above_step _ h',ih,image_empty]
      let _ : IsEmpty ((T.pruned (∅ : Finset (T.vertex (i+1)))).vertex 0) := by
        exact ⟨fun u => by
          change ↥(T.above (∅ : Finset (T.vertex (i+1))) 0) at u
          rw [he] at u
          exact notMem_empty _ u.property⟩
      simp [Forest.quote]
    exact (conversion_cost K g (T.pruned_live a) (T.pruned_one a ht ha)).mp hit.convert
  rintro ⟨a,ha,hc⟩
  obtain ⟨G,E,h⟩ := make_tensor K g
    ((T.pruned a).bill_prices p _ g.pos (fun _ => Nat.one_pos) (T.pruned_live a)) hc
  obtain ⟨F,D,hD⟩ := h.hits
  refine ⟨F,D,?_⟩
  have hb := hD.card_le
  omega

end CantorModuli.Tree
