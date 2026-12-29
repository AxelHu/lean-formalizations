import JetChord
import JetDetect

/-! A common finite cone-entry test in every normalized band. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

variable {K : Set Point} {f : Point → ℝ} {L M δ C : ℝ}

theorem secant_error (k : Attractor K) (d : ContDiff ℝ ∞ f) (pl : 0 ≤ L) (pm : 0 ≤ M)
    (grad : ∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ M)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖)
    (w : Path) (n : ℕ) {x y : Point} (hx : x ∈ K) (hy : y ∈ K) (h : Forward x y) :
    |f (word w (shrink n y)) - f (word w (shrink n x)) - scale n x y * probe f w| ≤
      error L M n * scale n x y := by
  have close {u : Point} (hu : u ∈ K) :
      ‖word w (shrink n u) - word w 0‖ ≤ (3/5:ℝ)^n * 3 := by
    have b := k.bounded u hu
    rw [dist_zero_right] at b
    exact (shifted w u n).trans (mul_le_mul_of_nonneg_left b (by positivity))
  have z := word_Q w zero_Q
  have a := first_order (d.differentiable (by simp)) pl lip
    (word_Q w (kQ k (k.shrinks n hx))) (word_Q w (kQ k (k.shrinks n hy))) z
    (close hx) (close hy)
  have b := a.trans (mul_le_mul_of_nonneg_left (chord w n h) (by positivity))
  have c := ((fderiv ℝ f (word w 0)).le_of_opNorm_le (grad _ z)
    (word w (shrink n y)-word w (shrink n x)-scale n x y • partLin w ex)).trans
    (mul_le_mul_of_nonneg_left (chord_error w n h) pm)
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at c
  rw [Real.norm_eq_abs] at b
  rw [probe,← error_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add b c)

def Steep (K : Set Point) (g : Point → ℝ) (e : ℝ) :=
  ∃ s : ℝ, |s| = 1 ∧ Rises K (fun x => s*g x) e

theorem forced (k : Attractor K) (d : ContDiff ℝ ∞ f) (pl : 0 ≤ L) (pm : 0 ≤ M)
    (grad : ∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ M)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖)
    {w : Path} {n : ℕ} (hit : δ ≤ |probe f w|) (late : error L M n ≤ δ/2) :
    Steep K (f ∘ word (w ++ List.replicate n false)) ((δ/2)*(3/5)^n) := by
  obtain ⟨s,ps,eq⟩ : ∃ s : ℝ, |s| = 1 ∧ |probe f w| = s*probe f w := by
    rcases le_total 0 (probe f w) with p|p
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg p]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos p]⟩
  refine ⟨s,ps,?_⟩
  rw [Quad.append,zeros]
  intro x hx y hy h
  have a := secant_error k d pl pm grad lip w n hx hy h
  have sp := (scale_pos n h).le
  have b : |s*(f (word w (shrink n y)) - f (word w (shrink n x)) -
      scale n x y * probe f w)| ≤ δ/2 * scale n x y := by
    rw [abs_mul,ps,one_mul]
    exact a.trans (mul_le_mul_of_nonneg_right late sp)
  have c := mul_le_mul_of_nonneg_right (hit.trans_eq eq) sp
  simp only [Function.comp_apply]
  unfold scale at b c
  linarith only [(abs_le.mp b).1,c]

theorem cone_access (k : Attractor K) {N : ℕ} (pN : 0 < N) (pc : 0 ≤ C) :
    ∃ J : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ g, Band N C g →
      ∃ w : Path, w.length ≤ J ∧ Steep K (g ∘ word w) e := by
  obtain ⟨M,pm,b⟩ := lipschitz_band N pc
  obtain ⟨L,pl,c⟩ := lower_caps N pc 2 (by omega) (by omega)
  obtain ⟨J,δ,p,hit⟩ := detect N pc
  obtain ⟨n,hn⟩ := ((error_zero L M).eventually (gt_mem_nhds (half_pos p))).exists
  refine ⟨J+n,(δ/2)*(3/5)^n,by positivity,?_⟩
  intro g band
  obtain ⟨w,len,h⟩ := hit g band
  refine ⟨w ++ List.replicate n false,by simpa using len,?_⟩
  exact forced k band.smooth pl pm.le (fun _ hx => (b g band).1 _ (Q_sub hx))
    (fun _ hx _ hy => scalar2_lip band.smooth (fun y t => c g band y (Q_sub t)) hx hy)
    h hn.le

end Critical.Cantor.Jets
end
