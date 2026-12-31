module

public import CommutingLifts.LieVerticesSmallModel
public import CommutingLifts.LieVerticesSmallLarge

/-!
# The order-two row in every even degree

An explicit labelling by pairs supplies a fixed-point-free
involution. This instantiates the comparison without assuming
any general theorem classifying the vertices.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module Equiv

variable {n m : ℕ}

theorem letter_card (n : ℕ) : Fintype.card (Letter n) = n := by
  rw [Fintype.card_coe,Nat.card_Icc]
  simp

theorem exists_frame (hm : 1 ≤ m) (hn : n = 2*m) :
    ∃ (P : Subgroup (Sn n)) (z : Sn n), Nonempty (Word.Frame P z m) := by
  let e : (Letter m × Bool) ≃ Letter n := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,letter_card,letter_card,Fintype.card_bool,hn,mul_comm])
  let z := e.permCongr ((Equiv.refl _).prodCongr flipBit)
  have hf (i : Letter m) (b : Bool) : z (e (i,b)) = e (i,!b) := by
    unfold z
    rw [permCongr_apply,e.symm_apply_apply]
    rfl
  have hs : z * z = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    rw [Perm.mul_apply,hf,hf,Bool.not_not]
    rfl
  have hz : z ≠ 1 := by
    intro h
    let i : Letter m := ⟨1,mem_Icc.mpr ⟨le_rfl,hm⟩⟩
    have hb := hf i false
    rw [h,Perm.one_apply] at hb
    exact Bool.false_ne_true (congrArg Prod.snd (e.injective hb))
  let P : Subgroup (Sn n) :=
    { carrier := {g | g = 1 ∨ g = z}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro g h (rfl | rfl) (rfl | rfl) <;> simp [hs]
      inv_mem' := by
        rintro g (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right hs) }
  exact ⟨P,z,⟨⟨⟨hs,hz,fun _ => Iff.rfl⟩,hm,e,hf⟩⟩⟩

variable {P : Subgroup (Sn n)} {z : Sn n} (F : Word.Frame P z m)

include F in
theorem frame_nontrivial : P ≠ ⊥ := by
  intro h
  have hz : z ∈ P := (F.pair.mem z).mpr (.inr rfl)
  rw [h,Subgroup.mem_bot] at hz
  exact F.pair.ne hz

include F in
theorem frame_card : Nat.card P = 2 := by
  let f (b : Bool) : P :=
    if b then ⟨z,(F.pair.mem z).mpr (.inr rfl)⟩ else ⟨1,P.one_mem⟩
  have hi : Function.Injective f := by
    intro b c h
    have he := congrArg Subtype.val h
    cases b <;> cases c <;> simp [f,F.pair.ne,Ne.symm F.pair.ne] at he ⊢
  have hs : Function.Surjective f := by
    rintro ⟨g,hg⟩
    rcases (F.pair.mem _).mp hg with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  simp

variable (K : Type) [Field K] [CharP K 2]

include F in
theorem frame_norm (hm : 5 ≤ m) :
    ∃ u : localRing P (End K (lie K n)), InNorm u ∧ IsIdempotentElem u ∧ u ≠ 0 ∧ u ≠ 1 := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  obtain ⟨ι,f,⟨D⟩⟩ := exists_parts (K := K) (G := Sn n) (M := lie K n)
  exact Row.norm_obstruction D F.quotient F.elementary (F.comparison K)
    (large_has_projective K 2 hm) (large_split K 2 hm)

end
end CommutingLifts.LieVertices.Small
