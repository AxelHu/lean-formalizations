module
public import PrefixChoice.Two

/-!
# Linear error versus integral row assignments for two levels

The converse uses disjoint sets of actual leaves. The criterion has no
field parameter, no uniformity hypothesis, and applies to every budget.
-/

@[expose] public section
namespace PrefixChoice

open scoped Classical
open Finset Module Function
open CantorModuli.Tree

variable {S T : Forest} {K : Type*} [Field K]
variable {F : Maps S T K} {D : T.vertex 2 → S.vertex 2 → K}

theorem Bins.route (h : Bins S T) :
    ∃ (f : S.vertex 1 → Option (T.vertex 1)) (p : T.vertex 2 ↪ S.vertex 2),
      ∀ v, f (S.parent 1 (p v)) = some (T.parent 1 v) := by
  obtain ⟨f,hf⟩ := h
  let src (j : T.vertex 1) := S.children (univ.filter fun i => f i = some j)
  have em (j : T.vertex 1) : Nonempty (↥(T.below j) ↪ ↥(src j)) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    have ht := hf j (mem_univ _)
    rw [count_sizes] at ht
    exact ht
  let q := fun j => Classical.choice (em j)
  have hin (v : T.vertex 2) : v ∈ T.below (T.parent 1 v) := by simp [Forest.below]
  let p := fun v : T.vertex 2 => (q (T.parent 1 v) ⟨v,hin v⟩).val
  have hp (v) : f (S.parent 1 (p v)) = some (T.parent 1 v) := by
    simpa only [src,Forest.children,mem_filter,mem_univ,true_and] using!
      (q (T.parent 1 v) ⟨v,hin v⟩).property
  have hi : Injective p := by
    intro v w he
    have ha : T.parent 1 v = T.parent 1 w := by
      apply Option.some.inj
      rw [← hp,he,hp]
    have hv : v ∈ T.below (T.parent 1 w) := by rw [← ha]; exact hin v
    have eq : q (T.parent 1 w) ⟨v,hv⟩ = q (T.parent 1 w) ⟨w,hin w⟩ := by
      apply Subtype.ext
      change _ = p w
      rw [← he]
      have shift (u : T.vertex 1) (e : u = T.parent 1 v) (mem : v ∈ T.below u) :
          (q u ⟨v,mem⟩).val = p v := by
        subst u
        rfl
      exact shift _ ha.symm hv
    exact congrArg Subtype.val ((q _).injective eq)
  exact ⟨f,⟨p,hi⟩,hp⟩

theorem Bins.to_tensor (K : Type*) [Field K] (h : Bins S T) :
    ∃ (F : Maps S T K) (D : T.vertex 2 → S.vertex 2 → K), Converts 2 F D := by
  obtain ⟨f,p,hp⟩ := h.route
  let first (u : S.vertex 1) : (T.vertex 1 → K) →ₗ[K] K :=
    (f u).elim 0 LinearMap.proj
  let last : S.vertex 2 → (T.vertex 2 → K) →ₗ[K] K :=
    Function.extend p LinearMap.proj (fun _ => 0)
  let G : Maps S T K := update (update 0 0 first) 1 last
  refine ⟨G,fun v u => if u = p v then 1 else 0,?_⟩
  intro x v
  have e : G 0 = first := by simp [G]
  have l : G 1 = last := by simp [G]
  simp [ite_mul, Forest.evaluate,pull,e,l,first,hp,last,p.injective.extend_apply]

theorem two_exact (K : Type*) [Field K] (ht : T.Live 2) :
    (∃ (F : Maps S T K) (D : T.vertex 2 → S.vertex 2 → K), Converts 2 F D)
      ↔ Bins S T := by
  constructor
  · rintro ⟨_,_,h⟩
    exact to_bins h ht
  exact Bins.to_tensor K

theorem two_loss (S T : Forest) (K : Type*) [Field K] (r : ℕ) :
    (∃ (F : Maps S T K) (D : T.vertex 2 → S.vertex 2 → K), loss F D ≤ r) ↔
    ∃ s : Finset (T.vertex 2), Fintype.card (T.vertex (1+1)) ≤ s.card + r ∧
      Bins S (T.pruned s) := by
  constructor
  · rintro ⟨F,D,h⟩
    obtain ⟨a,G,E,hit,hsize⟩ := extract F D
    exact ⟨a,by omega,(two_exact K (T.pruned_live a)).mp hit.convert⟩
  rintro ⟨a,ha,hc⟩
  obtain ⟨G,E,h⟩ := hc.to_tensor K
  obtain ⟨F,D,hD⟩ := h.hits
  refine ⟨F,D,?_⟩
  have hb := hD.card_le
  omega

end PrefixChoice
