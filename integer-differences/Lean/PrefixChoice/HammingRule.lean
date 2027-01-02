module
public import PrefixChoice.Correction

/-!
# The integral doubled rule at every binary Hamming length
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset

variable {d : ℕ} {I : Type} [Fintype I]

def node (r : ℤ) (b : Bool) := if b then 1+r else -r

def sign (b : Bool) : ℤ := if b then 1 else -1

def coset (j : Word d) := univ.filter (fun x => check columns x = j)

theorem point_value (r : ℤ) (v e : I → ℤ) (x : I → Bool) :
    (∏ i, sign (x i)) * ∏ i, (v i + node r (x i) * e i) =
      ∏ i, radial r v e i (x i) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    cases x i <;> simp [sign,node,radial]
    ring

theorem radius_sum (j : Word (d+1)) (r : ℤ) (v e : Coord (d+1) → ℤ) :
    ∑ x : ↥(coset j), (∏ i, sign (x.val i)) * ∏ i, (v i + node r (x.val i) * e i) =
      stencil j r v e := by
  simp_rw [point_value]
  exact (sum_subtype (coset j) (p := fun x => x ∈ coset j) (fun _ => Iff.rfl)
    (fun x => ∏ i, radial r v e i (x i))).symm

theorem hamming_raw (a : ℕ) (j : Word (a+2)) :
    ∃ u : ℤ, Odd u ∧ HasRule (Coord (a+2)) (2*u) (2 * (coset j).card) := by
  obtain ⟨u,hu,h⟩ := one_factor a
  let b := (3 : ℤ)^(2^(a+1)-1)
  let C := ↥(coset j)
  let c : C → ℤ := fun x => ∏ i, sign (x.val i)
  let p : ℤ → C → Coord (a+2) → ℤ := fun r x i => node r (x.val i)
  refine ⟨u,hu,C ⊕ C,inferInstance,Sum.elim c (fun x => -b * c x),
    Sum.elim (p 1) (p 0),?_,?_,?_⟩
  · simp only [C,Fintype.card_sum,Fintype.card_coe,two_mul]
  · rintro (x|x) i <;> cases he : x.val i <;> norm_num [p,node,he]
  intro v e
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
  have h₁ := radius_sum j 1 v e
  have h₀ := radius_sum j 0 v e
  dsimp only [c,p]
  rw [h₁,h₀,neg_mul,← sub_eq_add_neg]
  simpa only [mul_assoc] using h j v e

theorem double_hamming (a : ℕ) :
    ∃ m : ℕ, 2^(a+2) * m = 2^(2^(a+2)-1) ∧
    HasRule (Fin (2^(a+2)-1)) 2 (2*m + 2 * 3^(2^(a+1)-1)) := by
  let j : Word (a+2) := 0
  obtain ⟨u,hu,h⟩ := hamming_raw a j
  have hp : 0 < 2^a := by positivity
  have hk : 0 < 2^(a+1)-1 := by rw [pow_succ]; omega
  have hc : Fintype.card (Coord (a+2)) = 2 * (2^(a+1)-1) + 1 := by
    rw [coord_count,pow_succ (2 : ℕ) (a+1)]
    omega
  refine ⟨(coset j).card,coset_size j,(double_rule hu hk hc h).relabel ?_⟩
  rw [coord_count,Fintype.card_fin]

end PrefixChoice.Stencil
