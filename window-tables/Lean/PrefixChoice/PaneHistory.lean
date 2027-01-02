module
public import PrefixChoice.PaneLineage

/-!
# Coherence of the infinitely continued code
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


namespace History
variable {P : ℕ → ℕ → Prop} (F : History H K P) {a k l u : ℕ}

theorem inc : StrictMono F.time := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))) (F.wait k)

theorem lower (k : ℕ) : 2^k ≤ F.time k+1 := by
  induction k with
  | zero => rw [pow_zero]; omega
  | succ k ih =>
    have hm : F.time k + 2^k ≤ F.time (k+1) := F.wait k
    rw [pow_succ]
    omega

theorem cost (hk : 2^k ≤ j+1) (hu : P j u) : F.time k + u ≤ u * 2^k := by
  induction k with
  | zero => rw [F.zero,zero_add,pow_zero,mul_one]
  | succ k ih =>
    rw [pow_succ] at hk ⊢
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have h1 := ih (by omega)
    have h2 := F.step k j (by omega) u hu
    rw [← Nat.mul_assoc]
    omega

theorem crossing (hj : 1 ≤ j) : ∃ k, F.time k < j ∧ j ≤ F.time (k+1) := by
  have he : ∃ k, j ≤ F.time k := ⟨j,F.inc.id_le _⟩
  let a := Nat.find he
  have hp : j ≤ F.time a := Nat.find_spec he
  have ha : 0 < a := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,F.zero] at hp
    omega
  have hl : F.time (a-1) < j := lt_of_not_ge (Nat.find_min he (show a-1 < a by omega))
  exact ⟨a-1,hl,by rwa [Nat.sub_add_cancel ha]⟩

theorem keeps (a : ℕ) (hi : i < F.time k) (hl : k ≤ l) :
    F.rows l (a%2^l) i = F.rows k (a%2^k) i := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [F.same _ _ _ (hi.trans_le (F.inc.monotone hl)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ l))]
    exact ih

/-- Integer residues suffice to represent every finite node. -/
def path (a i : ℕ) := F.rows (i+1) (a%2^(i+1)) i

theorem reads (a : ℕ) (hi : i < F.time k) :
    F.path a i = F.rows k (a%2^k) i := by
  have ht : i < F.time (i+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (F.inc.id_le _)
  unfold path
  rcases le_total k (i+1) with h|h
  · exact F.keeps a hi h
  exact (F.keeps a ht h).symm

theorem represents (a : ℕ) (hj : j ≤ F.time k) :
    seg j (F.path a) = seg j (F.rows k (a%2^k)) :=
  funext fun i => F.reads _ (i.isLt.trans_le hj)

noncomputable def layer (j : ℕ) := nodes ((range (2^j)).image (F.rows j)) j

theorem at_any (hj : j ≤ F.time k) (x : Fin j → α) :
    x ∈ nodes ((range (2^k)).image (F.rows k)) j ↔ ∃ a : ℕ, seg j (F.path a) = x := by
  rw [nodes,image_image]
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨a,by rw [F.represents _ hj,Nat.mod_eq_of_lt (mem_range.mp ha)]; rfl⟩
  rintro ⟨a,rfl⟩
  exact mem_image.mpr ⟨a%2^k,mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    (F.represents _ hj).symm⟩

theorem layer_iff (x : Fin j → α) :
    x ∈ F.layer j ↔ ∃ a : ℕ, seg j (F.path a) = x := F.at_any (F.inc.id_le j) x

theorem layer_lit (j : ℕ) (b : Fin j → X) : #((F.layer j).filter fun x => hits H x b) ≤ K :=
  (F.law j).actual.1 _ (F.inc.id_le _) b

theorem layer_eq (hj : j ≤ F.time k) :
    F.layer j = (range (2^k)).image (seg j ∘ F.rows k) := by
  rw [← image_image]
  ext x
  exact (F.layer_iff x).trans (F.at_any hj x).symm

end History

end PrefixChoice.Window.Game
