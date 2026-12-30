import Sampling

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


variable {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]

def productLaw (row : ι → Law C) : Law (ι → C) where
  p x := ∏ i, (row i).p (x i)
  pos _ := prod_nonneg fun i _ => (row i).pos _
  total := by
    rw [← Fintype.prod_sum (fun i a => (row i).p a)]
    simp only [Law.total, prod_const_one]

def exchange (t : Finset ι) (z : (ι → C) × (ι → C)) :=
  ((fun i => if i ∈ t then z.2 i else z.1 i),
   (fun i => if i ∈ t then z.1 i else z.2 i))

omit [Fintype ι] [Fintype C] in
theorem exchange_involutive (t : Finset ι) :
    Function.Involutive (exchange (C := C) t) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ t <;> simp [exchange, hi]

theorem exchange_weight (row : ι → Law C) (t : Finset ι) (z : (ι → C) × (ι → C)) :
    (productLaw row).p z.1 * (productLaw row).p z.2 =
      (productLaw row).p (exchange t z).1 * (productLaw row).p (exchange t z).2 := by
  simp only [productLaw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ t <;> simp [exchange, hi, mul_comm]

theorem pair_identity {Ω : Type*} [Fintype Ω] (P : Law Ω) (f g : Ω → ℝ) :
    ∑ z : Ω × Ω, P.p z.1 * P.p z.2 * (f z.1 * g z.2) = avg P f * avg P g := by
  rw [Fintype.sum_prod_type, avg, avg, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _

/-- Disjoint coordinates may have different marginal laws. A site outside
    the finite sample is read as a fixed letter. -/
def observe (addr : ℕ → Option ι) (c : C) (x : ι → C) (j : ℕ) : C :=
  match addr j with
  | none => c
  | some i => x i

theorem product_independent (row : ι → Law C) (addr : ℕ → Option ι) (c : C)
    (unique : ∀ a b i, addr a = some i → addr b = some i → a = b) :
    Independent (productLaw row) (observe addr c) := by
  intro s t f g hd hf hg
  classical
  let u := univ.filter fun i : ι => ∃ j ∈ t, addr j = some i
  let P := productLaw row
  have holdF (z : (ι → C) × (ι → C)) : f z.1 = f (exchange u z).1 := by
    apply hf
    intro j hj
    unfold observe
    cases h : addr j with
    | none => rfl
    | some i =>
      have hi : i ∉ u := by
        intro hi
        obtain ⟨k,hk,he⟩ := (mem_filter.mp hi).2
        exact disjoint_left.mp hd hj ((unique j k i h he).symm ▸ hk)
      simp [exchange, hi]
  have moveG (z : (ι → C) × (ι → C)) : g z.1 = g (exchange u z).2 := by
    apply hg
    intro j hj
    unfold observe
    cases h : addr j with
    | none => rfl
    | some i =>
      have hi : i ∈ u := mem_filter.mpr ⟨mem_univ _, j, hj, h⟩
      simp [exchange, hi]
  have one : avg P (fun _ => 1) = 1 := avg_const _ _
  calc
    _ = avg P (fun x => f x * g x) * avg P (fun _ => 1) := by rw [one, mul_one]
    _ = _ := by
      rw [← pair_identity, ← pair_identity]
      apply Fintype.sum_equiv (Function.Involutive.toPerm _ (exchange_involutive u))
      intro z
      change P.p z.1 * P.p z.2 * (f z.1 * g z.1 * 1) =
        P.p (exchange u z).1 * P.p (exchange u z).2 *
          (f (exchange u z).1 * g (exchange u z).2)
      rw [mul_one, holdF z, moveG z]
      exact congrArg (· * _) (exchange_weight row _ _)

def site (n i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i,h⟩ else none

theorem block_independent {n : ℕ} (row : Fin n → Law C) (c : C) :
    Independent (productLaw row) (observe (site n) c) := by
  apply product_independent
  intro a b i ha hb
  unfold site at ha hb
  split at ha <;> split at hb <;> simp_all only [Option.some.injEq, reduceCtorEq]
  exact congrArg Fin.val (ha.trans hb.symm)

end Sample

end FlagRecovery.Pressure
