module
public import WeightBlocks.Reserve
public import Mathlib.Tactic.Choose

/-!
# Two constructions of a joint sampling schedule
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {I C F : Type*} [Fintype I] [Fintype C] [Fintype F] [DecidableEq C]

structure Schedule (C : Type*) [Fintype C] [DecidableEq C] (p : F → ℝ)
    (a : I → F → ℝ) (g T : I → ℝ) (N : ℕ) where
  accepted : Finset (C → F)
  kept : (C → F) → Finset C
  extras : (C → F) → I → ℕ
  prob : 1/2 ≤ ∑ x ∈ accepted, mass p x
  fit : ∀ x ∈ accepted, (kept x).card + (∑ j, extras x j) ≤ N
  hit : ∀ x ∈ accepted, ∀ j,
    T j ≤ (∑ i ∈ kept x, a j (x i)) + extras x j * g j

variable [Nonempty I] {a : I → F → ℝ} {p : F → ℝ} {h g y : I → ℝ}
variable {ε D α : ℝ} {N : ℕ}

theorem joint_schedule (C : Type*) [Fintype C] [DecidableEq C]
    (d : ∀ j, Price p (a j) (h j) (g j)) (ha : 0 ≤ α) (hb : α ≤ 1)
    (he : 0 ≤ ε) (hd : 0 < D)
    (hy : ∀ j, 0 ≤ y j)
    (ht : ∀ j, demand (Fintype.card C) α ε (h j) ≤ y j * g j)
    (hres : (∑ j, y j * bound (Fintype.card C) (h j) (g j) ε) ≤ D/2)
    (hcost : Fintype.card C * α + D + (Fintype.card I : ℝ) ≤ N + 1) :
    Nonempty (Schedule C p a g (fun j => demand (Fintype.card C) α ε (h j)) N) := by
  obtain ⟨G,hG,hpay⟩ := good_event C d he hy hd hres
  let s (x : C → F) (j : I) := slot (a j) (h j) ε (y j) x
  have hp (x : C → F) : ∃ U : Finset C, ∃ r : I → ℕ, x ∈ G →
      U.card + (∑ j, r j) ≤ N ∧ ∀ j, demand (Fintype.card C) α ε (h j) ≤
        (∑ i ∈ U, a j (x i)) + r j * g j := by
    by_cases hx : x ∈ G
    · have hbudget : (∑ _ : C, α) + (∑ j, s x j) + (Fintype.card I : ℝ) ≤ N+1 := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        have hh : ∑ j, s x j ≤ D := hpay x hx
        linarith only [hh,hcost]
      obtain ⟨U,r,hr,hu⟩ := choose_slots (fun i j => a j (x i)) g
        (fun i j => (d j).a_nonneg _) (fun j => by linarith only [(d j).h_high,(d j).ge])
        (fun _ : C => α) (s x) (fun _ => ⟨ha,hb⟩)
        (fun j => slot_nonneg (hy j) x) hbudget
      exact ⟨U,r,fun _ => ⟨hr,fun j => (reaches (d j) ha (ht j) x).trans (hu j)⟩⟩
    exact ⟨∅,fun _ => 0,fun hx' => False.elim (hx hx')⟩
  choose U r hr using hp
  exact ⟨⟨G,U,r,hG,fun x hx => (hr x hx).1,fun x hx => (hr x hx).2⟩⟩

theorem direct_schedule (C : Type*) [Fintype C] [DecidableEq C]
    (d : ∀ j, Price p (a j) (h j) (g j)) (he : 0 ≤ ε) (hd : 0 < D)
    (r : I → ℕ)
    (ht : ∀ j, demand (Fintype.card C) 1 ε (h j) ≤ r j * g j)
    (hres : (∑ j, r j * bound (Fintype.card C) (h j) (g j) ε) ≤ D/2)
    (hcost : (Fintype.card C:ℝ) + D ≤ N) :
    ∃ S : Schedule C p a g (fun j => demand (Fintype.card C) 1 ε (h j)) N,
      ∀ x, S.kept x = univ := by
  obtain ⟨G,hG,hpay⟩ := good_event C (y:=fun j => (r j:ℝ)) d he
    (fun j => Nat.cast_nonneg _) hd hres
  let z (x : C → F) (j : I) := if x ∈ lower C (a j) (h j) ε then r j else 0
  have hze (x : C → F) (j : I) : (z x j : ℝ) = slot (a j) (h j) ε (r j) x := by
    simp only [z, slot, apply_ite Nat.cast, Nat.cast_zero]
  refine ⟨⟨G,fun _ => univ,z,hG,?_,?_⟩,fun _ => rfl⟩
  · intro x hx
    have h₁ : ((∑ j, z x j : ℕ):ℝ) ≤ D := by
      simp only [Nat.cast_sum,hze]
      exact hpay x hx
    rw [card_univ]
    exact_mod_cast (show (Fintype.card C:ℝ)+((∑ j, z x j : ℕ):ℝ) ≤ (N:ℝ)
      by linarith only [hcost,h₁])
  · intro x _ j
    rw [hze]
    simpa only [one_mul] using reaches (d j) zero_le_one (ht j) x

end
end WeightBlocks.Pool
