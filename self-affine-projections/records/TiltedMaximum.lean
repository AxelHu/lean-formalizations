import Envelope

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Tilt
variable {ι α : Type*}

/-- Maximise the tilted path and remove the maximum of just the tilt. -/
def top (s : Finset ι) (hs : s.Nonempty) (f u : ι → ℝ) :=
  s.sup' hs (fun i => f i + u i) - s.sup' hs u

variable {s : Finset ι} {t : Finset α} {f u : ι → ℝ} {g v : α → ℝ}
  {E H : ℝ}

def Match (s : Finset ι) (t : Finset α)
    (f u : ι → ℝ) (g v : α → ℝ) (E H : ℝ) :=
  ∀ i ∈ s, ∃ j ∈ t, f i ≤ g j + E ∧ u i ≤ v j + H

theorem upper (hs : s.Nonempty) (ht : t.Nonempty)
    (h : Match s t f u g v E H)
    (back : Match t s g v f u E H) :
    top s hs f u ≤ top t ht g v + E + 2 * H := by
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' hs (fun i => f i + u i)
  obtain ⟨j,hj,hf,hu⟩ := h i hi
  obtain ⟨k,hk,ek⟩ := exists_mem_eq_sup' ht v
  obtain ⟨l,hl,_,hv⟩ := back k hk
  have hy := le_sup' (fun j => g j + v j) hj
  have hx := le_sup' u hl
  unfold top
  rw [eq, ek]
  linarith

theorem stable (hs : s.Nonempty) (ht : t.Nonempty)
    (h : Match s t f u g v E H)
    (back : Match t s g v f u E H) :
    |top s hs f u - top t ht g v| ≤ E + 2 * H := by
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [upper hs ht h back, upper ht hs back h]

/-- If the drift selects an endpoint e, the centred maximum is controlled
by the oscillation at points no more than 2M in drift below the endpoint. -/
theorem concentration (hs : s.Nonempty) (f u : ι → ℝ) {e : ι} {M : ℝ}
    (he : e ∈ s) (hu : ∀ i ∈ s, u i ≤ u e) (hf : ∀ i ∈ s, |f i| ≤ M) :
    ∃ i ∈ s, u e - u i ≤ 2 * M ∧
      f e ≤ top s hs f u ∧ top s hs f u ≤ f i := by
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' hs (fun j => f j + u j)
  have hmax : s.sup' hs u = u e := le_antisymm (sup'_le hs u hu) (le_sup' u he)
  have h := le_sup' (fun j => f j + u j) he
  rw [eq] at h
  refine ⟨i,hi,?_,?_⟩
  · linarith [(abs_le.mp (hf i hi)).2, (abs_le.mp (hf e he)).1]
  · unfold top
    rw [hmax,eq]
    constructor <;> linarith [hu i hi]

theorem either_endpoint (hs : s.Nonempty) (f x : ι → ℝ) {e : ι} {M z : ℝ}
    (he : e ∈ s) (hz : 0 < |z|) (pick : ∀ i ∈ s, z * x i ≤ z * x e)
    (hf : ∀ i ∈ s, |f i| ≤ M)
    (modulus : ∀ i ∈ s, |x i - x e| ≤ 2 * M / |z| → f i ≤ f e + E) :
    |top s hs f (fun i => z * x i) - f e| ≤ E := by
  obtain ⟨i,hi,hgap,lo,up⟩ := concentration hs f (fun j => z * x j) he pick hf
  have dist : |x i - x e| ≤ 2 * M / |z| := by
    rw [le_div_iff₀ hz, mul_comm, ← abs_mul, mul_sub, abs_of_nonpos (sub_nonpos.mpr (pick i hi))]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith [modulus i hi dist]

end Tilt
end FlagRecovery.Records
