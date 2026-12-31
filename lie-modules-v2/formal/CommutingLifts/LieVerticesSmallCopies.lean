module

public import CommutingLifts.LieVerticesSmallRegularAction

/-!
# Free elementary abelian subgroups at every admissible order

Repeat an action on the letters of one copy in all the copies.
The presence of a copy ensures that the new action is faithful.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual

namespace FreeAction

variable {n a m d p : ℕ}

theorem repeat_action {P : Subgroup (Sn a)} (hs : Supported P (Letter a) p)
    (hm : 1 ≤ m) (hn : n = a*m) :
    ∃ Q : Subgroup (Sn n), Supported Q (Letter n) p ∧ Nat.card Q = Nat.card P := by
  let e : (Letter a × Fin m) ≃ Letter n := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,letter_card,Fintype.card_fin,letter_card,hn])
  let f (g : P) := e.permCongr (g.val.prodCongr (Equiv.refl (Fin m)))
  have he (g : P) (x : Letter a) (i : Fin m) : f g (e (x,i)) = e (g.val x,i) := by
    unfold f
    rw [Equiv.permCongr_apply,e.symm_apply_apply]
    rfl
  let h : P →* Sn n :=
    { toFun := f
      map_one' := by
        apply Equiv.ext
        intro x
        obtain ⟨⟨y,i⟩,rfl⟩ := e.surjective x
        rw [he]
        rfl
      map_mul' := by
        intro u v
        apply Equiv.ext
        intro x
        obtain ⟨⟨y,i⟩,rfl⟩ := e.surjective x
        rw [Equiv.Perm.mul_apply,he,he,he]
        rfl }
  have hi : Function.Injective h := by
    intro u v huv
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let i : Fin m := ⟨0,hm⟩
    have he' : f u (e (x,i)) = f v (e (x,i)) := congrArg (fun k : Sn n => k (e (x,i))) huv
    rw [he,he] at he'
    exact congrArg Prod.fst (e.injective he')
  let u : P ≃ h.range := Equiv.ofBijective h.rangeRestrict
    ⟨fun _ _ ht => hi (congrArg Subtype.val ht),h.rangeRestrict_surjective⟩
  refine ⟨h.range,⟨?_,?_,?_⟩,Nat.card_congr u.symm⟩
  · rintro ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
    exact Subtype.ext (show h g * h k = h k * h g by rw [← map_mul,← map_mul,hs.1])
  · rintro ⟨_,g,rfl⟩
    exact Subtype.ext (show h g ^ p = 1 by rw [← map_pow,hs.2.1,map_one])
  · rintro ⟨_,g,rfl⟩ x hx
    obtain ⟨⟨z,i⟩,rfl⟩ := e.surjective x
    change f g (e (z,i)) = e (z,i) at hx
    rw [he] at hx
    have hg := hs.2.2 g z (congrArg Prod.fst (e.injective hx))
    exact Subtype.ext (show h g = 1 by rw [hg,map_one])

theorem free_copies [Fact p.Prime] (hm : 1 ≤ m) (hn : n = p^d*m) :
    ∃ Q : Subgroup (Sn n), Supported Q (Letter n) p ∧ Nat.card Q = p^d := by
  obtain ⟨P,hs,ha⟩ := regular (show p^d = p^d from rfl)
  obtain ⟨Q,hq,he⟩ := repeat_action hs hm hn
  exact ⟨Q,hq,he.trans ha⟩

end FreeAction

end
end CommutingLifts.LieVertices.Small
