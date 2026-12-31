import MahlerCurves.Gaussian
import MahlerCurves.Select

/-! Projected displacements in a fixed point fibre, even after arbitrary
further subdivision of that fibre. -/

noncomputable section
open scoped Polynomial
namespace MahlerCurves
open Real Finset
open scoped RealInnerProductSpace
open scoped Classical
variable {Ω α : Type*} [Fintype Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : Ω → ℝ} {C : Ω → α} {Y : Ω → E} {z : E}

variable [FiniteDimensional ℝ E]
theorem out_pair (L : Submodule ℤ E) (x y : E) : ⟪out L x,y⟫ = ⟪x,out L y⟫ := by
  have hx := out_orth L (out_sub L x) y
  have hy := out_orth L (out_sub L y) x
  rw [inner_sub_left,sub_eq_zero] at hx hy
  rw [real_inner_comm,hy,real_inner_comm,hx]

theorem Laplace.project (h : Laplace q Y z) (L : Submodule ℤ E) :
    Laplace q (fun i => out L (Y i)) (out L z) := by
  intro v
  simp only [← map_sub,out_pair L _ v]
  refine (h (out L v)).trans (exp_le_exp.mpr ?_)
  gcongr
  exact out_bound L _

variable {a t : ℝ} {n : ℕ} {s : Region}

theorem disps_sub (w : Ω → Word n) (D : Ω → α) (V : Submodule ℤ (Plane n)) :
    ∀ v ∈ disps (join (readAt a t ∘ w) D) (fun i => out V (code (w i))),
      v ∈ high (out V) (kernel n a t) := by
  intro v hv
  obtain ⟨i,j,hij,rfl⟩ := in_disps hv
  have h : readAt a t (w i) = readAt a t (w j) :=
    (Prod.mk.inj hij).1
  exact (high_mem _ _ _).mpr ⟨_,readAt_eq.mp h,map_sub _ _ _⟩

def gap (w : Ω → Word n) (D : Ω → α) (p : Ω → ℝ) (a t : ℝ) (s : Region) :=
  entropy p (join (reading s ∘ w) D) - entropy p (join (readAt a t ∘ w) D)

theorem Lift.gap_nn (h : Lift a t s) (hp : Law p) (w : Ω → Word n) (D : Ω → α) :
    0 ≤ gap w D p a t s := by
  apply sub_nonneg.mpr
  apply hp.entropy_mono
  intro i j he
  exact Prod.ext (read_of_reading h.through (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem Lift.finite {P : ℤ[X]} {b r : ℝ} (h : Lift a t s)
    (hP : Common a P) (hb : 0 < b) (ht : b < measure P)
    (w : Ω → Word n) (D : Ω → α) (hp : Law p) (hq : Law q)
    (hac : ∀ i, 0 < p i → 0 < q i) {m : Plane n} (hm : Laplace q (code ∘ w) m)
    (hs : ∀ L : Submodule ℤ (Plane n), StableAt b L → ∀ F : Finset (Plane n),
      (∀ v ∈ F, v ∈ L) → ∑ v ∈ F, exp (-(‖v‖^2) / 4) ≤ exp r) :
    gap w D p a t s ≤ KL p q + r := by
  obtain ⟨V,hV⟩ := (kernel_integral n a t).optimum hb
  have h₁ := hs _ (hV.stable (kernel_integral n a t) hb) _
    (disps_sub (a := a) (t := t) w D V)
  have h₂ := (hm.project V).comparison (join (readAt a t ∘ w) D) hp hq hac h₁
  refine le_trans (sub_le_sub ?_ le_rfl) h₂
  apply hp.entropy_mono
  intro i j he
  exact Prod.ext (h.refine hP hb ht hV _ _ (Prod.mk.inj he).2)
    (Prod.mk.inj (Prod.mk.inj he).1).2

end MahlerCurves
