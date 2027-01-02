module
public import CantorModuli.Price
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

/-!
# Realizing a rounded budget on every irregular target

Every slot attached to a target vertex is placed at a different source
vertex. At a transition the children of each parent are distributed
among all the slots of that parent.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Function Finset

structure Regular (S : Forest) (p : ℕ → ℕ) where
  pos : ∀ i, 0 < p i
  step : ∀ i, S.vertex i × Fin (p i) ≃ S.vertex (i+1)
  proj : ∀ i x, S.parent i (step i x) = x.1

variable {S T : Forest} {p : ℕ → ℕ} {n : ℕ}

theorem Regular.size (g : Regular S p) {i : ℕ} (u : S.vertex i) :
    #(S.below u) = p i := by
  let f (j : Fin (p i)) := g.step i (u,j)
  have hi : Injective f := fun _ _ h => congrArg Prod.snd ((g.step i).injective h)
  have he : S.below u = univ.image f := by
    ext v
    rw [Forest.below,mem_filter,mem_image]
    constructor
    · rintro ⟨_,hv⟩
      obtain ⟨⟨w,j⟩,rfl⟩ := (g.step i).surjective v
      rw [g.proj] at hv
      change w = u at hv
      exact ⟨j,mem_univ _,by rw [hv]⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨mem_univ _,g.proj _ _⟩
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem Regular.unit_price (g : Regular S p) (n : ℕ) :
    S.Prices p (fun _ => 1) n (fun _ _ => 1) where
  pos _ _ _ := by decide
  leaf _ := rfl
  upper _ _ u := by simp [g.size u]
  lower i _ u := by simpa [g.size u] using g.pos i

abbrev Tickets (T : Forest) (b : T.Charges) (i : ℕ) :=
  Σ v : T.vertex i, Fin (b i v)

def home (T : Forest) (b : T.Charges) (i : ℕ) (w : Tickets T b (i+1)) : T.vertex i :=
  T.parent i w.1

variable {b : T.Charges} {i : ℕ}

theorem ticket_card (b : T.Charges) (u : T.vertex i) :
    Fintype.card {w : Tickets T b (i+1) // home T b i w = u} = ∑ v ∈ T.below u, b (i+1) v := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  unfold Forest.below
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases h : T.parent i v = u <;> simp [home,h]

noncomputable def seat (h : T.Prices p (fun _ => 1) n b)
    (hi : i < n) (u : T.vertex i) :
    {w : Tickets T b (i+1) // home T b i w = u} ↪ (Fin (b i u) × Fin (p i)) := by
  apply Classical.choice
  apply Embedding.nonempty_of_card_le
  rw [ticket_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simpa [mul_comm] using h.upper i hi u

noncomputable def advance (g : Regular S p) (h : T.Prices p (fun _ => 1) n b)
    (hi : i < n) (f : Tickets T b i ↪ S.vertex i) :
    Tickets T b (i+1) ↪ S.vertex (i+1) :=
  let first := (Equiv.sigmaFiberEquiv (home T b i)).symm.toEmbedding
  let next := Embedding.sigmaMap (β' := fun v : T.vertex i => Fin (b i v) × Fin (p i))
    (Embedding.refl (T.vertex i)) (seat h hi)
  let group := (Equiv.sigmaProdDistrib (fun v => Fin (b i v)) (Fin (p i))).symm.toEmbedding
  let place := f.prodMap (Embedding.refl (Fin (p i)))
  first.trans (next.trans (group.trans (place.trans (g.step i).toEmbedding)))

theorem above (g : Regular S p) (h : T.Prices p (fun _ => 1) n b)
    (hi : i < n) (f : Tickets T b i ↪ S.vertex i)
    (w : Tickets T b (i+1)) :
    ∃ j : Fin (b i (T.parent i w.1)), S.parent i (advance g h hi f w) =
      f ⟨T.parent i w.1,j⟩ := by
  let e := seat h hi (home T b i w) ⟨w,rfl⟩
  exact ⟨e.1,g.proj i (f ⟨home T b i w,e.1⟩,e.2)⟩

end CantorModuli.Tree
