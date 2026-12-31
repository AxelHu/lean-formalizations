module
public import CommutingLifts.LieVerticesDynkin

/-!
# Lifting a unit tabloid entry to a group ring element
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Dynkin
open Equiv

variable {n : ℕ} (K : Type*) [Field K]

def pointRep (n : ℕ) : GroupRing K n →ₐ[K] Module.End K (ℕ →₀ K) :=
  rep K (fun g : Sn n => ⇑(Perm.ofSubtype g))
    (by rw [map_one]; rfl)
    (by intro g h; rw [map_mul]; rfl)

def pairRep (n : ℕ) : GroupRing K n →ₐ[K] Module.End K (Pairs K) :=
  rep K (fun g : Sn n => Sym2.map ⇑(Perm.ofSubtype g))
    (by rw [map_one]; exact Sym2.map_id)
    (by intro g h; rw [map_mul]; exact Sym2.map_comp (g := ⇑(Perm.ofSubtype g)) (f := ⇑(Perm.ofSubtype h)))

theorem point_monomial (g : Sn n) (v : ℕ →₀ K) :
    pointRep K n (monomial K g) v = Finsupp.mapDomain (Perm.ofSubtype g) v := by
  unfold pointRep rep monomial
  rw [MonoidAlgebra.lift_of]
  rfl

theorem pair_monomial (g : Sn n) (v : Pairs K) :
    pairRep K n (monomial K g) v =
      Finsupp.mapDomain (Sym2.map (Perm.ofSubtype g)) v := by
  unfold pairRep rep monomial
  rw [MonoidAlgebra.lift_of]
  rfl

theorem omega_point (hn : 0 < n) (v : ℕ →₀ K) :
    pointRep K n (omegaElement K n) v = word turn (n-1) v := by
  apply represent_word _ _ _ _ (by omega)
  intro j hj hj' x
  rw [point_monomial, show ⇑(Perm.ofSubtype (cycle n j)) = turn j from
    funext (cycle_apply ⟨by omega, hj'⟩)]

theorem omega_pair (hn : 0 < n) (v : Pairs K) :
    pairRep K n (omegaElement K n) v = word rowTurn (n-1) v := by
  apply represent_word _ _ _ _ (by omega)
  intro j hj hj' x
  rw [pair_monomial, show ⇑(Perm.ofSubtype (cycle n j)) = turn j from
    funext (cycle_apply ⟨by omega, hj'⟩)]

def anti (n : ℕ) := (1 - monomial K (letterSwap n 1 4)) *
    (1 - monomial K (letterSwap n 5 3))

theorem pair_edge (g : Sn n) (i j : ℕ) :
    pairRep K n (monomial K g) (edge K i j) =
      edge K (Perm.ofSubtype g i) (Perm.ofSubtype g j) := by
  rw [pair_monomial, edge, Finsupp.mapDomain_single]
  rfl

theorem anti_edge (hn : 5 ≤ n) (i j : ℕ) :
    pairRep K n (anti K n) (edge K i j) =
      (test i j : K) • columnPairs K 1 5 4 3 := by
  have hs := swap_apply (n := n) 5 3 (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)
  have ht := swap_apply (n := n) 1 4 (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)
  have hc (a b : ℕ) : edge K a b = edge K b a := by rw [edge, edge, Sym2.eq_swap]
  rw [anti, map_mul, mul_apply_eq_comp, map_sub, map_sub, map_one, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.sub_apply, one_apply_eq_self, map_sub]
  simp only [pair_edge, hs, ht, swap_apply_def]
  by_cases ha : i = 1 ∨ i = 4
  · rcases ha with rfl | rfl
    all_goals
      by_cases hb : j = 5 ∨ j = 3
      · rcases hb with rfl | rfl <;>
          simp [test, hit, columnPairs] <;> abel
      · push Not at hb
        simp [hb.1, hb.2, test, hit]
  · push Not at ha
    by_cases hb : j = 1 ∨ j = 4
    · rcases hb with rfl | rfl
      all_goals
        by_cases hh : i = 5 ∨ i = 3
        · rcases hh with rfl | rfl <;>
            simp [test, hit, columnPairs, hc 5 1, hc 3 1, hc 5 4, hc 3 4] <;> abel
        · push Not at hh
          simp [hh.1, hh.2, test, hit]
    · push Not at hb
      have haway (a : ℕ) (h : a ≠ 1 ∧ a ≠ 4) :
          (swap 5 3 a) ≠ 1 ∧ (swap 5 3 a) ≠ 4 := by
        simp only [swap_apply_def]
        split_ifs <;> omega
      have h₁ := haway i ha
      have h₂ := haway j hb
      simp only [swap_apply_def] at h₁ h₂
      simp [ha.1, ha.2, hb.1, hb.2, h₁.1, h₁.2, h₂.1, h₂.2, test, hit]

theorem read_smul (r : K) (x : Pairs K) :
    readPairs K 1 5 4 3 (r • x) = r * readPairs K 1 5 4 3 x := by
  simp only [readPairs, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, mul_add, mul_sub]
  rfl

theorem anti_all (hn : 5 ≤ n) (x : Pairs K) :
    pairRep K n (anti K n) x =
      readPairs K 1 5 4 3 x • columnPairs K 1 5 4 3 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, zero_smul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_smul]
  | single x r =>
    induction x using Sym2.ind with
    | mk i j =>
      have h₁ : Finsupp.single s(i,j) r = r • edge K i j := by
        simp [edge, Finsupp.smul_single]
      rw [h₁, map_smul, read_smul, anti_edge K hn, test_value, mul_smul]

def mover (n b : ℕ) : Sn n :=
  letterSwap n 2 5 * (letterSwap n 3 b * letterSwap n 4 b)

theorem moved {b : ℕ} (hn : 5 ≤ n) (hb : b ≤ n) (ht : b = 4 ∨ b = 8) :
    pairRep K n (monomial K (mover n b)) (columnPairs K 1 5 4 3) =
       columnPairs K 1 2 3 b := by
  have hg (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) :=
    swap_apply i j (mem_Icc.mpr hi) (mem_Icc.mpr hj)
  simp only [columnPairs, map_sub, map_add, pair_edge]
  simp only [mover, map_mul, Perm.mul_apply,
    hg 2 5 (by omega) (by omega), hg 3 b (by omega) (by omega), hg 4 b (by omega) (by omega)]
  rcases ht with rfl | rfl <;> simp [swap_apply_def]

theorem pair_operator {b : ℕ} (hn : 5 ≤ n) (hb : b ≤ n) (ht : b = 4 ∨ b = 8) :
    pairRep K n (monomial K (mover n b) * anti K n * omegaElement K n)
        (columnPairs K 1 2 3 b) =
      entry K n b • columnPairs K 1 2 3 b := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, omega_pair K (by omega),
    anti_all K hn, map_smul, moved K hn hb ht]
  rfl

theorem pair_nonzero {b : ℕ} (ht : b = 4 ∨ b = 8) : columnPairs K 1 2 3 b ≠ 0 := by
  intro h
  have hh := DFunLike.congr_fun h s(1,2)
  rcases ht with rfl | rfl <;>
    simp [columnPairs, edge] at hh

def hookAnti (n : ℕ) (K : Type*) [Field K] : GroupRing K n :=
  monomial K (letterSwap n 3 4) * (1 - monomial K (letterSwap n 1 4))

theorem hook_all (hn : 4 ≤ n) (x : ℕ →₀ K) :
    pointRep K n (hookAnti n K) x =
      hookTest K x • (Finsupp.single 1 1 - Finsupp.single 3 1) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, zero_smul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_smul]
  | single i r =>
    have ht := swap_apply (n := n) 1 4 (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)
    have hg := swap_apply (n := n) 3 4 (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)
    rw [hookAnti, map_mul, mul_apply_eq_comp, map_sub, LinearMap.sub_apply, map_one,
      one_apply_eq_self, point_monomial K (letterSwap n 1 4), Finsupp.mapDomain_single, map_sub, point_monomial,
      point_monomial, Finsupp.mapDomain_single, Finsupp.mapDomain_single, ht, hg]
    change _ = ((Finsupp.single i r) 1 - (Finsupp.single i r) 4) • _
    by_cases h₁ : i = 1
    · subst i; simp [swap_apply_def, smul_sub, Finsupp.smul_single]
    by_cases h₄ : i = 4
    · subst i; simp [swap_apply_def, smul_sub, Finsupp.smul_single]; abel
    simp [swap_apply_def, h₁, h₄]

theorem hook_operator (hn : 4 ≤ n) :
    pointRep K n (hookAnti n K * omegaElement K n)
        (Finsupp.single 1 1 - Finsupp.single 3 1) =
      hookEntry K n • (Finsupp.single 1 1 - Finsupp.single 3 1) := by
  rw [map_mul, mul_apply_eq_comp, omega_point K (by omega), hook_all K hn]
  rfl

theorem hook_nonzero : (Finsupp.single 1 1 - Finsupp.single 3 1 : ℕ →₀ K) ≠ 0 := by
  intro h
  have hh := DFunLike.congr_fun h 1
  simp at hh

end Dynkin

end LieVertices

end
end CommutingLifts
