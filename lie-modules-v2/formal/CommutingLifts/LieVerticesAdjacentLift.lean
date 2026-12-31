module
public import CommutingLifts.LieVerticesAdjacentSwaps

/-!
# Lifting adjacent matrices to the actual symmetric group
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

open Dynkin Equiv

variable {M : Type} [Monoid M] {i j m n : ℕ} {s : ℕ → M}

theorem last (s : ℕ → M) (hj : 1 ≤ j) (hjm : j ≤ m+1) (hm : m+1 ≤ n) :
    Perm.ofSubtype (run (pair n s) j (m+1-j)).1 (m+1) = j := by
  have h := run_sends s hj (show j+(m+1-j) ≤ n by omega)
  rwa [Nat.add_sub_of_le hjm] at h

theorem represents (s : ℕ → M) (hm : m ≤ n) {g : Sn n} (hg : Small m g) :
    ∃ z, Word (pair n s) m z ∧ z.1 = g := by
  induction m generalizing g with
  | zero =>
    refine ⟨1, .nil, ?_⟩
    apply Perm.ofSubtype_injective
    ext t
    change Perm.ofSubtype (1 : Sn n) t = _
    rw [map_one, Perm.one_apply]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact (Perm.ofSubtype_apply_of_not_mem _ (by simp)).symm
    · exact (hg _ ht).symm
  | succ m ih =>
    let j := Perm.ofSubtype g (m+1)
    obtain ⟨hj,hjm⟩ : 1 ≤ j ∧ j ≤ m+1 := hg.image (by omega) le_rfl
    let a := run (pair n s) j (m+1-j)
    have ha : Word (pair n s) (m+1) a := run_word _ hj (by omega)
    have hb : Small m (a.1⁻¹ * g) := by
      intro t ht
      rcases lt_or_eq_of_le (show m+1 ≤ t by omega) with ht'|rfl
      · exact ((ha.small hm).inv.mul hg) t ht'
      · rw [map_mul, map_inv, Perm.mul_apply]
        have hl : Perm.ofSubtype a.1 (m+1) = Perm.ofSubtype g (m+1) :=
          last s hj hjm hm
        rw [← hl, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    obtain ⟨z,hz,he⟩ := ih (by omega) hb
    exact ⟨a*z, ha.mul (hz.mono (by omega)), by rw [Prod.fst_mul, he, mul_inv_cancel_left]⟩

theorem exists_word (s : ℕ → M) (g : Sn n) :
    ∃ a, Word (pair n s) n (g,a) := by
  have h : Small n g := fun t ht =>
    Perm.ofSubtype_apply_of_not_mem _ (fun he => ht.not_ge (mem_Icc.mp he).2)
  obtain ⟨⟨b,a⟩,hw,hg⟩ := represents s le_rfl h
  change b = g at hg
  subst b
  exact ⟨a,hw⟩

theorem last_of_normal {z : Sn n × M} (hz : Word (pair n s) m z)
    (hj : 1 ≤ j) (hjm : j ≤ m+1) (hm : m+1 ≤ n) :
    Perm.ofSubtype ((run (pair n s) j (m+1-j) * z).1) (m+1) = j := by
  rw [Prod.fst_mul, map_mul, Perm.mul_apply, hz.small (by omega) _ (by omega), last s hj hjm hm]

namespace Relations

variable (hs : Relations s n)
include hs

theorem unique (hm : m ≤ n) {x y : Sn n × M} (hx : Word (pair n s) m x)
    (hy : Word (pair n s) m y) (he : x.1 = y.1) : x = y := by
  induction m generalizing x y with
  | zero =>
    cases hx with
    | cons lo hi => omega
    | nil => cases hy with
      | cons lo hi => omega
      | nil => rfl
  | succ m ih =>
    obtain ⟨j,hj,hjm,z,hz,rfl⟩ := hs.paired.normal hx hm
    obtain ⟨k,hk,hkm,w,hw,rfl⟩ := hs.paired.normal hy hm
    have h : j = k := by
      rw [← last_of_normal hz hj hjm hm, he, last_of_normal hw hk hkm hm]
    subst k
    rw [Prod.fst_mul, Prod.fst_mul] at he
    rw [ih (by omega) hz hw (mul_left_cancel he)]

def lift : Sn n →* M where
  toFun g := (exists_word s g).choose
  map_one' := congrArg Prod.snd (hs.unique le_rfl (exists_word s 1).choose_spec .nil rfl)
  map_mul' g h := congrArg Prod.snd (hs.unique le_rfl (exists_word s (g*h)).choose_spec
    ((exists_word s g).choose_spec.mul (exists_word s h).choose_spec) rfl)

theorem lift_simple (hi : 1 ≤ i) (hin : i < n) : hs.lift (simple n i) = s i := by
  have hw : Word (pair n s) n (pair n s i) := by
    simpa using (Word.cons (s := pair n s) hi hin .nil)
  exact congrArg Prod.snd (hs.unique le_rfl (exists_word s (simple n i)).choose_spec hw rfl)

end Relations
end Adjacent

end LieVertices

end
end CommutingLifts
