module
public import PrefixChoice.PaneHistory

/-!
# The same tree at every depth, with uniform residue estimates
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


namespace History
variable {P : ℕ → ℕ → Prop} (F : History H K P) {a b k u : ℕ}

theorem coarser (hs : F.time k ≤ j) (he : seg j (F.path a) = seg j (F.path b)) :
    a%2^k = b%2^k := by
  apply (F.law k).unique _ (mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))))
    _ (mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  intro i hi
  rw [← F.reads _ hi,← F.reads _ hi]
  exact congrFun he ⟨i,hi.trans_le hs⟩

theorem finer (hu : j ≤ F.time k) (he : a%2^k = b%2^k) :
    seg j (F.path a) = seg j (F.path b) := by
  rw [F.represents _ hu,F.represents _ hu,he]

theorem layer_size (hs : F.time k ≤ j) (hu : j ≤ F.time (k+1)) :
    2^k ≤ #(F.layer j) ∧ #(F.layer j) ≤ 2^(k+1) := by
  constructor
  · rw [← card_range (2^k)]
    apply card_le_card_of_injOn (seg j ∘ F.path)
    · exact fun x _ => (F.layer_iff _).mpr ⟨x,rfl⟩
    intro x hx y hy he
    have hv := F.coarser (a := x) (b := y) hs he
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at hv
  rw [F.layer_eq hu]
  exact card_image_le.trans (card_range _).le

theorem full (k : ℕ) : #(F.layer (F.time k)) = 2^k := by
  rw [F.layer_eq le_rfl]
  have hx := (F.law k).actual.2
  rwa [nodes,image_image,card_range] at hx

theorem interval (hj : 1 ≤ j) :
    ∃ k, 2^k ≤ #(F.layer j) ∧ #(F.layer j) ≤ 2^(k+1) ∧
      (∀ u, P j u → j+u ≤ u*2^(k+1)) ∧
      ∀ a b, (a%2^(k+1) = b%2^(k+1) → seg j (F.path a) = seg j (F.path b)) ∧
        (seg j (F.path a) = seg j (F.path b) → a%2^k = b%2^k) := by
  obtain ⟨k,hs,hu⟩ := F.crossing hj
  obtain ⟨he,hf⟩ := F.layer_size hs.le hu
  refine ⟨k,he,hf,?_,fun _ _ => ⟨F.finer hu,F.coarser hs.le⟩⟩
  intro u hP
  have h1 := F.lower k
  have h2 := F.step k j (by omega) u hP
  have h3 := F.cost (k := k) (by omega) hP
  rw [pow_succ,← Nat.mul_assoc]
  omega

theorem efficient (hj : 1 ≤ j) (hP : P j u) : j + u ≤ 2*u*#(F.layer j) := by
  obtain ⟨k,hk,_,hs,_⟩ := F.interval hj
  have he := hs _ hP
  rw [pow_succ,Nat.mul_comm _ 2,← Nat.mul_assoc,Nat.mul_comm u 2] at he
  exact he.trans (Nat.mul_le_mul_left _ hk)

end History

end PrefixChoice.Window.Game
