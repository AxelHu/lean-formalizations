module
public import CommutingLifts.LieProportionsReturn

/-!
# A bijection recording each distinct rotation of a primitive necklace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces

open Series

variable {α : Type} {n : ℕ}

theorem free_rotate {w : List α} (h : FreeRotation w) (j : ℕ) :
    FreeRotation (w.rotate j) := by
  intro i hp hl he
  rw [List.length_rotate] at hl
  apply h i hp hl
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate] at he
  exact List.rotate_eq_rotate.mp he

theorem shift_injective {w : List α} (h : FreeRotation w) :
    Function.Injective (fun i : Fin w.length => w.rotate i) := by
  have aux (i j : Fin w.length) (he : w.rotate i = w.rotate j) : j ≤ i := by
    by_contra! hlt
    apply free_rotate h i (j.val - i.val) (by omega) (by rw [List.length_rotate]; omega)
    rw [List.rotate_rotate, Nat.add_sub_of_le hlt.le, he]
  exact fun i j h => le_antisymm (aux j i h.symm) (aux i j h)

def Least [LinearOrder α] (x : List α) : Prop := ∀ j, x ≤ x.rotate j

theorem least_eq [LinearOrder α] {x y : List α} (hx : Least x) (hy : Least y)
    (h : List.IsRotated x y) : x = y := by
  obtain ⟨i,hi⟩ := h.symm
  obtain ⟨j,hj⟩ := h
  exact le_antisymm ((hx j).trans_eq hj) ((hy i).trans_eq hi)

theorem least_exists [LinearOrder α] {x : List α} (hp : 0 < x.length) :
    ∃ j, Least (x.rotate j) := by
  obtain ⟨j, _, hj⟩ := exists_min_image (range x.length) x.rotate
    ⟨0,mem_range.mpr hp⟩
  refine ⟨j, fun k => ?_⟩
  rw [List.rotate_rotate, ← List.rotate_mod x (j+k)]
  exact hj _ (mem_range.mpr (Nat.mod_lt _ hp))

abbrev Primitive (n : ℕ) := {w : Word n // ¬periodic w}
abbrev Canon (n : ℕ) := {w : Word n // ¬periodic w ∧ Least (string w)}
abbrev Pointed (n : ℕ) := Σ c : Canon n, Fin (string c.val).length

theorem word_rotate (w : Word n) (j : ℕ) :
    ∃ r : Word n, string r = (string w).rotate j :=
  as_word _ (by rw [List.length_rotate, string_length]; omega)
    (by rw [List.length_rotate, string_length]; omega)

def turn (w : Word n) (j : ℕ) := Classical.choose (word_rotate w j)

theorem turn_string (w : Word n) (j : ℕ) : string (turn w j) = (string w).rotate j :=
  Classical.choose_spec (word_rotate w j)

def mark (x : Pointed n) : Primitive n :=
  ⟨turn x.1.val x.2, free_primitive (by rw [turn_string]; exact free_rotate (primitive_free x.1.property.1) _)⟩

theorem mark_string (x : Pointed n) :
    string (mark x).val = (string x.1.val).rotate x.2 := turn_string _ _

theorem mark_bijective (n : ℕ) : Function.Bijective (mark (n := n)) := by
  constructor
  · rintro ⟨c,i⟩ ⟨r,j⟩ h
    have he : (string c.val).rotate i = (string r.val).rotate j :=
      (mark_string ⟨c,i⟩).symm.trans ((congrArg (fun x : Primitive n => string x.val) h).trans
        (mark_string ⟨r,j⟩))
    have hr : List.IsRotated (string c.val) (string r.val) :=
      List.IsRotated.trans ⟨i, he⟩ (List.IsRotated.forall _ j)
    have hc : c = r := Subtype.ext (string_injective (least_eq c.property.2 r.property.2 hr))
    subst r
    have hij : i = j := shift_injective (primitive_free c.property.1) he
    rw [hij]
  · intro w
    obtain ⟨j,hj⟩ := least_exists (show 0 < (string w.val).length by rw [string_length]; omega)
    let c : Canon n := ⟨turn w.val j, free_primitive (by
      rw [turn_string]
      exact free_rotate (primitive_free w.property) _), by rw [turn_string]; exact hj⟩
    have hr : List.IsRotated (string c.val) (string w.val) :=
      List.IsRotated.symm ⟨j,(turn_string _ _).symm⟩
    obtain ⟨k,hk⟩ := hr
    have hl : 0 < (string c.val).length := by rw [string_length]; omega
    exact ⟨⟨c,⟨_,Nat.mod_lt k hl⟩⟩, Subtype.ext (string_injective ((mark_string _).trans
      ((List.rotate_mod _ _).trans hk)))⟩

theorem degree_list (w : Word n) :
    ((string w).map (fun i : Fin n => i.val+1)).sum = indexSum w.2 := by
  rw [string, List.map_ofFn, List.sum_ofFn]
  rfl

theorem mark_mass (u : ℕ → ℝ) (x : Pointed n) :
    cyclicMass u (mark x).val = cyclicMass u x.1.val := by
  have hr : List.Perm (string (mark x).val) (string x.1.val) := by
    rw [mark_string]
    exact List.rotate_perm _ _
  have hl := hr.length_eq
  rw [string_length,string_length,Nat.succ_inj] at hl
  rw [cyclicMass, cyclicMass, congrArg (Nat.cast (R := ℝ)) hl, ← degree_list, ← degree_list, ← mass_list,
    ← mass_list, (hr.map _).sum_eq, (hr.map _).prod_eq]

abbrev Neck (n : ℕ) := {c : Canon n // n = indexSum c.val.2}

theorem kept_neck (u : ℕ → ℝ) (n : ℕ) :
    kept u n = ∑ c : Neck n, mass u c.val.val.2 := by
  let e := Equiv.ofBijective mark (mark_bijective n)
  have h : kept u n = ∑ c : Canon n,
      if n = indexSum c.val.2 then mass u c.val.2 else 0 := by
    unfold kept
    rw [← Equiv.sum_comp e (fun w => cyclicMass u w.val)]
    change (∑ x : Pointed n, cyclicMass u (mark x).val) = _
    simp_rw [mark_mass]
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    change (∑ _ : Fin (string c.val).length, cyclicMass u c.val) = _
    rw [sum_const, card_univ, Fintype.card_fin, string_length, nsmul_eq_mul, cyclicMass,
      Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity : (c.val.1.val : ℝ)+1 ≠ 0)]
  rw [h, ← Fintype.sum_subtype_add_sum_subtype (fun c : Canon n => n = indexSum c.val.2)]
  have hz : (∑ c : {c : Canon n // ¬ n = indexSum c.val.2},
      if n = indexSum c.val.val.2 then mass u c.val.val.2 else 0) = 0 :=
    sum_eq_zero (fun c _ => ite_eq_right c.property)
  rw [hz, add_zero]
  exact sum_congr rfl (fun c _ => ite_eq_left c.property)

end Necklaces

end LieProportions

end
end CommutingLifts
