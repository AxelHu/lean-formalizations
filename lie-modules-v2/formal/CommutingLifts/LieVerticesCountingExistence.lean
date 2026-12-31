module
public import CommutingLifts.LieVerticesCountingLaw
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Free actions and maximal chains exist at exactly the prescribed ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin Equiv

variable {n p b t : ℕ} {E : Subgroup (Sn n)}

def translate (u : Coordinates p b) :
    Perm (Coordinates p b × Fin t) where
  toFun x := (u * x.1,x.2)
  invFun x := (u⁻¹ * x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def regularBlocks (e : (Coordinates p b × Fin t) ≃ Letter n) :
    Coordinates p b →* Sn n where
  toFun u := e.permCongr (translate u)
  map_one' := by
    ext x : 1
    obtain ⟨a,rfl⟩ := e.surjective x
    simp [Equiv.permCongr_apply,translate]
  map_mul' u v := by
    ext x : 1
    obtain ⟨a,rfl⟩ := e.surjective x
    simp [Equiv.permCongr_apply,translate,mul_assoc]

theorem regular_free (e : (Coordinates p b × Fin t) ≃ Letter n) :
    Free (Letter n) (regularBlocks e) := by
  intro u x hx
  obtain ⟨a,rfl⟩ := e.surjective x
  change e.permCongr (translate u) (e a) = e a at hx
  rw [Equiv.permCongr_apply, e.symm_apply_apply] at hx
  have h : u * a.1 = a.1 := congrArg Prod.fst (e.injective hx)
  exact mul_right_cancel (h.trans (one_mul _).symm)

variable [hp : Fact p.Prime]

theorem stratum_exists (hn : 1 ≤ n) (hd : p^b ∣ n) :
    ∃ E : Subgroup (Sn n), Supported E (Letter n) p ∧ height p E = b := by
  let := letter_nonempty hn
  have hcard : Nat.card (Coordinates p b × Fin (n / p^b)) = Nat.card (Letter n) := by
    rw [Nat.card_prod, coordinates_card, Nat.card_fin,letter_card,Nat.mul_div_cancel' hd]
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  exact ⟨(regularBlocks e).range,(regular_free e).supported,(regular_free e).level⟩

theorem symmetric_actions (hn : 1 ≤ n) (hd : p^b ∣ n) :
    actionCount p b (Sn n) (Letter n) = n.factorial / centralOrder p n b := by
  obtain ⟨E,hE,hb⟩ := stratum_exists hn hd
  have hc : 0 < centralOrder p n b := Nat.mul_pos
    (pow_pos (pow_pos hp.out.pos _) _) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hc (symmetric_free_count hn hE hb).symm).symm

theorem partial_chain (hE : Supported E (Letter n) p) (he : height p E = b) :
    ∃ f : ℕ → Subgroup (Sn n), f 0 = ⊥ ∧ f b = E ∧
      (∀ i j, i ≤ j → j ≤ b → f i ≤ f j) ∧
      (∀ i, i ≤ b → Supported (f i) (Letter n) p) ∧
      (∀ i, i ≤ b → height p (f i) = i) := by
  induction b generalizing E with
  | zero =>
    have hbot : (⊥ : Subgroup (Sn n)) = E :=
      Subgroup.eq_of_le_of_card_ge bot_le (by rw [card_height hE,he,pow_zero,Subgroup.card_bot])
    exact ⟨fun _ => ⊥, rfl,hbot,fun _ _ _ _ => le_rfl,
      fun _ _ => supported_bot _ _ _,fun i hi => (height_bot p _).trans
        (Nat.eq_zero_of_le_zero hi).symm⟩
  | succ b ih =>
    have hlt : (⊥ : Subgroup (Sn n)) < E :=
      lt_of_le_of_ne bot_le (by intro h; rw [← h,height_bot] at he; omega)
    obtain ⟨H,_,hh,hH⟩ := exists_hyperplane hE hlt
    obtain ⟨f,h₀,hb,hm,hf,hr⟩ := ih (supported_down hE hh.le) (by omega)
    refine ⟨fun i => if i ≤ b then f i else E,by simp [h₀],by simp,?_,?_,?_⟩
    · intro i j hij hj
      dsimp only
      split
      next hi =>
        split
        next h => exact hm i j hij h
        next => exact (hm i b hi le_rfl).trans (hb.le.trans hh.le)
      next hi => rw [ite_eq_right (show ¬ j ≤ b by omega)]
    · intro i _
      dsimp only
      split
      next hi => exact hf i hi
      next => exact hE
    · intro i hi
      dsimp only
      split
      next h => exact hr i h
      next => rw [he]; omega

theorem chain_exists (p n : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) :
    Nonempty (Chain p n (n.factorization p)) := by
  have hd := hp.out.pow_dvd_iff_le_factorization (k := n.factorization p) (n := n) (by omega)
  obtain ⟨E,hE,he⟩ := stratum_exists hn (hd.mpr le_rfl)
  obtain ⟨f,h₀,_,hm,hf,hr⟩ := partial_chain hE he
  refine ⟨⟨f,h₀,fun {_ _} hij hj => hm _ _ hij hj,hf,hr,?_⟩⟩
  rw [hp.out.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)]
  omega

end
end CommutingLifts.LieVertices.Counting
