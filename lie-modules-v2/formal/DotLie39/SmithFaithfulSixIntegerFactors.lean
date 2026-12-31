import DotLie39.SmithFaithfulSixIntegerRank
import CommutingLifts.LieVerticesSmithSaturation
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Data.ZMod.QuotientRing

namespace DotLie39.SmithSixInteger
open Module
open CommutingLifts.LieVertices
open scoped Classical
noncomputable section

variable {W I : Type} [AddCommGroup W]
variable {N : Submodule ℤ W} {r : ℕ}
variable (s : Basis.SmithNormalForm N I r)

def diagCoeff (i : I) : ℤ :=
  if h : i ∈ Set.range s.f then s.a (Classical.choose h) else 0

theorem diagCoeff_image (j : Fin r) : diagCoeff s (s.f j) = s.a j := by
  unfold diagCoeff
  rw [dite_eq_left (Set.mem_range_self j)]
  congr 1
  exact s.f.injective (Classical.choose_spec (Set.mem_range_self j))

theorem diagCoeff_outside {i : I} (hi : i ∉ Set.range s.f) :
    diagCoeff s i = 0 := dite_eq_right hi

variable [Fintype I]

theorem diagCoeff_mem (x : W) :
    x ∈ N ↔ ∀ i, diagCoeff s i ∣ s.bM.repr x i := by
  constructor
  · intro hx i
    by_cases hi : i ∈ Set.range s.f
    · obtain ⟨j,rfl⟩ := hi
      rw [diagCoeff_image]
      have h := s.repr_apply_embedding_eq_repr_smul ⟨x,hx⟩ (i := j)
      change _ = s.bN.repr (s.a j • (⟨x,hx⟩ : N)) j at h
      rw [map_smul,smul_apply,smul_eq_mul] at h
      exact ⟨_,h⟩
    · rw [diagCoeff_outside s hi]
      exact zero_dvd_iff.mpr (s.repr_eq_zero_of_notMem_range ⟨x,hx⟩ hi)
  · intro hx
    choose c hc using hx
    rw [← s.bM.sum_repr x]
    apply N.sum_mem
    intro i _
    by_cases hi : i ∈ Set.range s.f
    · obtain ⟨j,rfl⟩ := hi
      rw [hc (s.f j),diagCoeff_image,mul_comm,mul_smul,← s.snf]
      exact N.smul_mem _ (s.bN j).property
    · rw [hc i,diagCoeff_outside s hi,zero_mul,zero_smul]
      exact N.zero_mem

def diagonalQuotient : (W ⧸ N) ≃+ (∀ i : I, ZMod (diagCoeff s i).natAbs) := by
  let N' : Submodule ℤ (I → ℤ) := Submodule.pi Set.univ fun i =>
    Ideal.span ({diagCoeff s i} : Set ℤ)
  have h : Submodule.map (s.bM.equivFun : W →ₗ[ℤ] I → ℤ) N = N' := by
    ext x
    simp only [N', Submodule.mem_map, Submodule.mem_pi, Ideal.mem_span_singleton,
      Set.mem_univ, forall_true_left, LinearEquiv.coe_toLinearMap,
      Basis.equivFun_apply]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (diagCoeff_mem s y).mp hy
    · intro hx
      refine ⟨s.bM.equivFun.symm x,?_,s.bM.equivFun.apply_symm_apply x⟩
      apply (diagCoeff_mem s _).mpr
      intro i
      change diagCoeff s i ∣ s.bM.equivFun (s.bM.equivFun.symm x) i
      rw [LinearEquiv.apply_symm_apply]
      exact hx i
  let e := Submodule.Quotient.equiv N N' s.bM.equivFun h
  let e' := Submodule.quotientPi (fun i : I => (Ideal.span ({diagCoeff s i} : Set ℤ) : Submodule ℤ ℤ))
  exact (e.trans e').toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => (Int.quotientSpanEquivZMod (diagCoeff s i)).toAddEquiv)

omit [Fintype I] in
theorem factors_divide_six
    (hkill : ∀ x : Submodule.torsion ℤ (W ⧸ N), (6 : ℤ) • x = 0) :
    ∀ i, (s.a i).natAbs ∣ 6 := by
  intro i
  rw [← show Int.natAbs (6:ℤ) = 6 from rfl, Int.natAbs_dvd_natAbs]
  apply Smith.diagonal_dvd s
  intro x d hd hx
  let q : W ⧸ N := Submodule.Quotient.mk x
  have hq : q ∈ Submodule.torsion ℤ (W ⧸ N) := by
    apply (Submodule.mem_torsion_iff q).mpr
    refine ⟨⟨d,mem_nonZeroDivisors_of_ne_zero hd⟩,?_⟩
    change d • q = 0
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hx
  have hv := congrArg Subtype.val (hkill ⟨q,hq⟩)
  change (6 : ℤ) • q = 0 at hv
  rw [← Submodule.Quotient.mk_smul] at hv
  exact (Submodule.Quotient.mk_eq_zero N).mp hv


def killedCongr {X Y : Type} [AddMonoid X] [AddMonoid Y]
    (e : X ≃+ Y) (p : ℕ) : {x : X // p • x = 0} ≃ {y : Y // p • y = 0} :=
  Equiv.subtypeEquiv e (fun x => by
    change p • x = 0 ↔ p • e x = 0
    rw [← map_nsmul e, map_eq_zero_iff e e.injective])

def killedPiEquiv {J : Type} {A : J → Type} [∀ j, AddMonoid (A j)] (p : ℕ) :
    {x : (∀ j, A j) // p • x = 0} ≃ (∀ j, {x : A j // p • x = 0}) where
  toFun x j := ⟨x.val j, congrFun x.property j⟩
  invFun x := ⟨fun j => (x j).val, funext (fun j => (x j).property)⟩
  left_inv _x := rfl
  right_inv x := by funext j; exact Subtype.ext rfl

theorem killedZmod_card (p n : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod n // p • x = 0} =
      if n ≠ 0 ∧ p ∣ n then p else 1 := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_right (by simp)]
    let e : {x : ZMod 0 // p • x = 0} ≃ Unit :=
      Equiv.ofBijective (fun _ => ()) ⟨by
        intro x y _
        apply Subtype.ext
        have hx : (p : ZMod 0) * x.val = 0 := by simpa only [nsmul_eq_mul] using x.property
        have hy : (p : ZMod 0) * y.val = 0 := by simpa only [nsmul_eq_mul] using y.property
        exact ((mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)).trans
          ((mul_eq_zero.mp hy).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)).symm, by
        intro u
        exact ⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩⟩
    rw [Nat.card_congr e]
    simp
  · let : NeZero n := ⟨hn⟩
    change Nat.card ((nsmulAddMonoidHom p : ZMod n →+ ZMod n).ker) = _
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
    by_cases hd : p ∣ n
    · rw [ite_eq_left ⟨hn,hd⟩,Nat.gcd_eq_right hd]
    · rw [ite_eq_right (fun h => hd h.2)]
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right n p) with hg|hg
      · exact hg
      · exact False.elim (hd (hg ▸ Nat.gcd_dvd_left n p))

def primaryIndexEquiv (p : ℕ) :
    {j : Fin r // p ∣ (s.a j).natAbs} ≃
      {i : I // (diagCoeff s i).natAbs ≠ 0 ∧ p ∣ (diagCoeff s i).natAbs} :=
  Equiv.ofBijective (fun j => ⟨s.f j.val, by
    rw [diagCoeff_image]
    exact ⟨Int.natAbs_ne_zero.mpr (Smith.nonzero s j.val), j.property⟩⟩)
    ⟨fun x y h => Subtype.ext (s.f.injective (congrArg Subtype.val h)), by
      intro i
      have hi : i.val ∈ Set.range s.f := by
        by_contra hn
        exact i.property.1 (by rw [diagCoeff_outside s hn]; rfl)
      obtain ⟨j,hj⟩ := hi
      have hd := i.property.2
      rw [← hj,diagCoeff_image] at hd
      exact ⟨⟨j,hd⟩,Subtype.ext hj⟩⟩

/-- Number of p-annihilated elements is p to the number of p-divisible
actual nonzero diagonal factors, with each free coordinate contributing one. -/
theorem killedQuotient_card (p : ℕ) (hp : p.Prime) :
    Nat.card {x : W ⧸ N // p • x = 0} =
      p ^ Fintype.card {j : Fin r // p ∣ (s.a j).natAbs} := by
  rw [Nat.card_congr (killedCongr (diagonalQuotient s) p),
    Nat.card_congr (killedPiEquiv p),Nat.card_pi]
  simp_rw [killedZmod_card _ _ hp]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,mul_one,
    ← Fintype.card_subtype]
  rw [← Fintype.card_congr (primaryIndexEquiv s p)]

/-- p-annihilated elements of an integer module all belong to its
actual torsion submodule as soon as p is nonzero. -/
def killedTorsionEquiv (M : Type) [AddCommGroup M] (p : ℕ) (hp : p ≠ 0) :
    {x : M // p • x = 0} ≃ {x : Submodule.torsion ℤ M // p • x = 0} where
  toFun x := ⟨⟨x.val,(Submodule.mem_torsion_iff _).mpr
    ⟨⟨p,mem_nonZeroDivisors_of_ne_zero (Int.ofNat_ne_zero.mpr hp)⟩,by
      change (p : ℤ) • x.val = 0
      simpa using x.property⟩⟩,Subtype.ext x.property⟩
  invFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  left_inv _x := rfl
  right_inv _x := rfl

def killedProdEquiv {X Y : Type} [AddMonoid X] [AddMonoid Y] (p : ℕ) :
    {x : X × Y // p • x = 0} ≃ ({x : X // p • x = 0} × {y : Y // p • y = 0}) where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _x := rfl
  right_inv _x := rfl

theorem primary_card_pair (p : ℕ) (hp : p.Prime) :
    Nat.card {x : (Fin 6 → ZMod 2) × (Fin 2 → ZMod 3) // p • x = 0} =
      (if p ∣ 2 then p else 1)^6 * (if p ∣ 3 then p else 1)^2 := by
  rw [Nat.card_congr (killedProdEquiv p),Nat.card_prod,
    Nat.card_congr (killedPiEquiv p),Nat.card_congr (killedPiEquiv p),Nat.card_pi,Nat.card_pi]
  simp_rw [killedZmod_card _ _ hp]
  simp

theorem primary_counts
    (e : Submodule.torsion ℤ (W ⧸ N) ≃ₗ[ℤ] (Fin 6 → ZMod 2) × (Fin 2 → ZMod 3)) :
    Fintype.card {j : Fin r // 2 ∣ (s.a j).natAbs} = 6 ∧
    Fintype.card {j : Fin r // 3 ∣ (s.a j).natAbs} = 2 := by
  have h (p : ℕ) (hp : p.Prime) :=
    (killedQuotient_card s p hp).symm.trans
      ((Nat.card_congr (killedTorsionEquiv (W ⧸ N) p hp.ne_zero)).trans
        ((Nat.card_congr (killedCongr e.toAddEquiv p)).trans (primary_card_pair p hp)))
  constructor
  · apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
    simpa using h 2 (by decide)
  · apply Nat.pow_right_injective (show 2 ≤ 3 by decide)
    simpa using h 3 (by decide)

omit [Fintype I] in
theorem killed_six_from_primary
    (e : Submodule.torsion ℤ (W ⧸ N) ≃ₗ[ℤ] (Fin 6 → ZMod 2) × (Fin 2 → ZMod 3)) :
    ∀ x : Submodule.torsion ℤ (W ⧸ N), (6 : ℤ) • x = 0 := by
  intro x
  apply e.injective
  rw [map_smul,map_zero]
  ext i
  · change (6 : ℤ) • (e x).1 i = 0
    rw [zsmul_eq_mul, show ((6:ℤ) : ZMod 2) = 0 by decide,zero_mul]
  · change (6 : ℤ) • (e x).2 i = 0
    rw [zsmul_eq_mul, show ((6:ℤ) : ZMod 3) = 0 by decide,zero_mul]

theorem divisor_six_cases {n : ℕ} (h : n ∣ 6) : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
  have hn := Nat.le_of_dvd (by decide : 0 < 6) h
  interval_cases n <;> norm_num at *

/-- A divisibility-ordered diagonal cannot have a pure 3 factor when
six factors are even but only two are divisible by 3. -/
theorem normalized_no_three (a : Fin r → ℕ)
    (hc : ∀ i j, i ≤ j → a i ∣ a j)
    (he : Fintype.card {i : Fin r // 2 ∣ a i} = 6)
    (ht : Fintype.card {i : Fin r // 3 ∣ a i} = 2) :
    ∀ i, a i ≠ 3 := by
  intro i hi
  have H (j : Fin r) (h : 2 ∣ a j) : 3 ∣ a j := by
    rcases le_total i j with hle|hle
    · simpa [hi] using hc i j hle
    · have h' := dvd_trans h (hc j i hle)
      rw [hi] at h'
      norm_num at h'
  have hn := Fintype.card_le_of_injective
    (fun j : {i : Fin r // 2 ∣ a i} =>
      (⟨j.val,H j.val j.property⟩ : {i : Fin r // 3 ∣ a i}))
    (fun x y h => Subtype.ext (congrArg (fun z : {i : Fin r // 3 ∣ a i} => z.val) h))
  rw [he,ht] at hn
  omega

/-- The exact invariant-factor multiplicities, for every diagonal list
which is put in divisibility order. No claim that Mathlib's unordered
SmithNormalForm object itself is already in that order. -/
theorem normalized_factor_counts (a : Fin r → ℕ) (hr : r = 44)
    (hd : ∀ i, a i ∣ 6)
    (hc : ∀ i j, i ≤ j → a i ∣ a j)
    (he : Fintype.card {i : Fin r // 2 ∣ a i} = 6)
    (ht : Fintype.card {i : Fin r // 3 ∣ a i} = 2) :
    (∀ i, a i = 1 ∨ a i = 2 ∨ a i = 6) ∧
    Fintype.card {i : Fin r // a i = 1} = 38 ∧
    Fintype.card {i : Fin r // a i = 2} = 4 ∧
    Fintype.card {i : Fin r // a i = 6} = 2 := by
  have hne := normalized_no_three a hc he ht
  have hf (i : Fin r) : a i = 1 ∨ a i = 2 ∨ a i = 6 := by
    rcases divisor_six_cases (hd i) with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (hne i h)
    · exact Or.inr (Or.inr h)
  have h6 : Fintype.card {i : Fin r // a i = 6} = 2 := by
    rw [← ht]
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) ?_
    intro i
    change a i = 6 ↔ 3 ∣ a i
    rcases hf i with h|h|h <;> rw [h] <;> decide
  have h1 : Fintype.card {i : Fin r // a i = 1} = 38 := by
    have heq : Fintype.card {i : Fin r // a i = 1} =
        Fintype.card {i : Fin r // ¬ 2 ∣ a i} := by
      apply Fintype.card_congr
      refine Equiv.subtypeEquiv (Equiv.refl _) ?_
      intro i
      change a i = 1 ↔ ¬ 2 ∣ a i
      rcases hf i with h|h|h <;> rw [h] <;> decide
    rw [heq,Fintype.card_subtype_compl,Fintype.card_fin,he,hr]
  let E := {i : Fin r // 2 ∣ a i}
  have hE6 : Fintype.card {j : E // a j.val = 6} = 2 := by
    have e : {j : E // a j.val = 6} ≃ {i : Fin r // a i = 6} :=
      Equiv.ofBijective (fun j => (⟨j.val.val,j.property⟩ : {i : Fin r // a i = 6}))
        ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {i : Fin r // a i = 6} => z.val) h)),by
          intro j
          have hj : 2 ∣ a j.val := by rw [j.property]; decide
          exact ⟨⟨⟨j.val,hj⟩,j.property⟩,rfl⟩⟩
    exact (Fintype.card_congr e).trans h6
  have hE2 : Fintype.card {j : E // ¬ a j.val = 6} =
      Fintype.card {i : Fin r // a i = 2} := by
    apply Fintype.card_congr
    have h2 (j : {j : E // ¬ a j.val = 6}) : a j.val.val = 2 := by
      rcases hf j.val.val with h|h|h
      · have he := j.val.property
        rw [h] at he
        norm_num at he
      · exact h
      · exact False.elim (j.property h)
    exact Equiv.ofBijective (fun j => (⟨j.val.val,h2 j⟩ : {i : Fin r // a i = 2}))
      ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {i : Fin r // a i = 2} => z.val) h)),by
        intro j
        have hj : 2 ∣ a j.val := by rw [j.property]
        have hnot : ¬ a j.val = 6 := by rw [j.property]; decide
        exact ⟨⟨⟨j.val,hj⟩,hnot⟩,rfl⟩⟩
  rw [Fintype.card_subtype_compl,hE6] at hE2
  change Fintype.card {i : Fin r // 2 ∣ a i} - 2 = _ at hE2
  rw [he] at hE2
  exact ⟨hf,h1,hE2.symm,h6⟩

variable {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {6} ℚ F]
variable {V : Type} [AddCommGroup V] [Module (NumberField.RingOfIntegers F) V]

/-- The actual restricted scalar map, with its rank and cokernel inputs
proved independently over the cyclotomic integer ring. -/
theorem actual_integer_diagonal_profile
    (f : V →ₗ[NumberField.RingOfIntegers F] V)
    (hrank : finrank F (f.baseChange F).range = 22)
    (et : Submodule.torsion (NumberField.RingOfIntegers F) (V ⧸ f.range)
      ≃ₗ[ℤ] (Fin 6 → ZMod 2) × (Fin 2 → ZMod 3))
    {J : Type} [Fintype J] {k : ℕ}
    (t : Basis.SmithNormalForm (f.restrictScalars ℤ).range J k) :
    k = 44 ∧ (∀ i, (t.a i).natAbs ∣ 6) ∧
    Fintype.card {j : Fin k // 2 ∣ (t.a j).natAbs} = 6 ∧
    Fintype.card {j : Fin k // 3 ∣ (t.a j).natAbs} = 2 := by
  have e := (integerTorsionEquiv f).trans et
  have hr : k = 44 := by
    rw [← Fintype.card_fin k, ← Module.finrank_eq_card_basis t.bN,
      integer_range_rank f,hrank]
  exact ⟨hr,factors_divide_six t (killed_six_from_primary e),primary_counts t e⟩


end
end DotLie39.SmithSixInteger
