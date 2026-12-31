import MahlerCurves.Digits
import MahlerCurves.Blocks
import Mathlib.Analysis.Subadditive

/-! Existence of the actual word entropy rates, with arbitrary fixed
letter probabilities. No continuity of the entropy as a function of
the parameters is required. -/

noncomputable section
namespace MahlerCurves
open Real Filter
open scoped Topology
variable {m n : ℕ} {p : Fin 3 → ℝ}

def iid (p : Fin 3 → ℝ) (n : ℕ) : Word n → ℝ := prodLaw (fun _ => p)

theorem iid_law (hp : Law p) (n : ℕ) : Law (iid p n) := prod_law (fun _ => hp)

def H (p : Fin 3 → ℝ) (s : Region) (n : ℕ) := entropy (iid p n) (reading s)

theorem append_read (a t : ℝ) (u : Word m) (v : Word n) :
    readAt a t (Fin.append u v) = readAt a t u + a ^ m * readAt a t v := by
  rw [readAt_sum,Fin.sum_univ_add,readAt_sum,readAt_sum,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_assoc]

theorem append_obs (s : Region) (x y : Word m × Word n)
    (he : both (reading s) (reading s) x = both (reading s) (reading s) y) :
    reading s (Fin.append x.1 x.2) = reading s (Fin.append y.1 y.2) := by
  funext z
  have hu := congrFun (Prod.mk.inj he).1 z
  have hv := congrFun (Prod.mk.inj he).2 z
  unfold reading at *
  rw [append_read,append_read,hu,hv]

theorem append_iid (p : Fin 3 → ℝ) :
    (iid p (m+n)) ∘ Fin.appendEquiv m n =
      (fun x : Word m × Word n => iid p m x.1 * iid p n x.2) := by
  funext x
  change ∏ i, p ((Fin.append x.1 x.2) i) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem rate_subadditive (hp : Law p) (s : Region) : Subadditive (H p s) := by
  intro m n
  unfold H
  rw [← entropy_pull (iid p (m+n)) _ (Fin.appendEquiv m n),append_iid,
    ← entropy_both (iid_law hp m) (iid_law hp n)]
  exact (both_law (iid_law hp m) (iid_law hp n)).entropy_mono (append_obs s)

def rate (p : Fin 3 → ℝ) (s : Region) := sInf ((fun n : ℕ => H p s n / n) '' Set.Ici 1)

theorem rate_tendsto (hp : Law p) (s : Region) :
    Tendsto (fun n => H p s n / (n:ℝ)) atTop (𝓝 (rate p s)) := by
  have hb : BddBelow (Set.range fun n => H p s n / (n:ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg ((iid_law hp n).entropy_nonneg _) (Nat.cast_nonneg _)
  have ht := (rate_subadditive hp s).tendsto_lim hb
  rw [Subadditive.lim] at ht
  exact ht

theorem point_H (p : Fin 3 → ℝ) (a t : ℝ) (n : ℕ) :
    H p {(a,t)} n = entropy (iid p n) (readAt a t) := by
  have he (i j : Word n) : reading {(a,t)} i = reading {(a,t)} j ↔
      readAt a t i = readAt a t j := by
    refine ⟨read_of_reading (s := {(a,t)}) (Set.mem_singleton (a,t)),fun h => ?_⟩
    funext x
    obtain ⟨z,hz⟩ := x
    obtain rfl : z = (a,t) := hz
    exact h
  simp only [H,entropy,mass_sum,he]

end MahlerCurves
