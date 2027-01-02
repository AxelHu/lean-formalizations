module
public import CantorModuli.Slots

/-!
# Converting the entire tensor, with an arbitrary target forest
-/

@[expose] public section
namespace CantorModuli.Tree

open scoped Classical
open Finset Function
variable {S T : Forest} {p : ℕ → ℕ} {n : ℕ} {b : T.Charges} {K : Type*} [Field K]

theorem Forest.evaluate_congr (X : Forest) {x y : X.Covectors K}
    {i : ℕ} (h : ∀ j < i, x j = y j) (v : X.vertex i) :
    X.evaluate x i v = X.evaluate y i v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Forest.evaluate, ih (fun j hj => h j (by omega)),h i (by omega)]

theorem make_maps (K : Type*) [Field K] (g : Regular S p)
    (h : T.Prices p (fun _ => 1) n b)
    (hc : (∑ v, b 0 v) ≤ Fintype.card (S.vertex 0)) (i : ℕ) (hi : i ≤ n) :
    ∃ (f : Tickets T b i ↪ S.vertex i) (F : Maps S T K),
      ∀ (x : T.Covectors K) (w : Tickets T b i),
        S.evaluate (pull F x) i (f w) = T.evaluate x i w.1 := by
  induction i with
  | zero =>
    have ht : Nonempty (Tickets T b 0 ↪ S.vertex 0) := by
      apply Embedding.nonempty_of_card_le
      simp only [Tickets,Fintype.card_sigma,Fintype.card_fin]
      exact hc
    obtain ⟨f⟩ := ht
    exact ⟨f,0,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨f,F,hf⟩ := ih (by omega)
    let a := advance g h hi f
    let u : S.vertex (i+1) → (T.vertex (i+1) → K) →ₗ[K] K :=
      Function.extend a (fun w => LinearMap.proj w.1) (fun _ => 0)
    let G : Maps S T K := Function.update F i u
    refine ⟨a,G,?_⟩
    intro x w
    obtain ⟨j,hj⟩ := above g h hi f w
    have same : ∀ k < i, pull G x k = pull F x k := by
      intro k hk
      funext z
      simp only [pull,G,Function.update_of_ne hk.ne]
    have read : pull G x i (a w) = x i w.1 := by
      simp only [pull,G,Function.update_self,u,a.injective.extend_apply]
      rfl
    simp only [Forest.evaluate,read]
    rw [S.evaluate_congr same,show S.parent i (a w) = _ from hj]
    exact congrArg (fun k => k * x i w.1) (hf x ⟨_,j⟩)

theorem make_tensor (K : Type*) [Field K] (g : Regular S p)
    (h : T.Prices p (fun _ => 1) n b)
    (hc : (∑ v, b 0 v) ≤ Fintype.card (S.vertex 0)) :
    ∃ (F : Maps S T K) (D : T.vertex n → S.vertex n → K), Converts n F D := by
  obtain ⟨f,F,hf⟩ := make_maps K g h hc n le_rfl
  let t (v : T.vertex n) : Tickets T b n := ⟨v,⟨0,h.pos _ le_rfl v⟩⟩
  refine ⟨F,fun v u => if u = f (t v) then 1 else 0,?_⟩
  intro x v
  simpa [ite_mul,t] using (hf x (t v)).symm

/-- The target may have arbitrary branching. On a homogeneous source,
the price test is both necessary and sufficient. -/
theorem linear_iff (K : Type*) [Field K] (g : Regular S p)
    (h : T.Prices p (fun _ => 1) n b) (ht : Fintype.card (T.vertex 0) = 1) :
    (∃ (F : Maps S T K) (D : T.vertex n → S.vertex n → K), Converts n F D)
      ↔ (∑ v, b 0 v) ≤ Fintype.card (S.vertex 0) := by
  constructor
  · rintro ⟨F,D,he⟩
    simpa using he.monotone (g.unit_price n) h ht
  exact make_tensor K g h

end CantorModuli.Tree
