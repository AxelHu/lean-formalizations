import NearbyChord

/-! All normalized functions admit a bounded-depth cone patch.
The patch works on the entire common ball Q, not just on the
moving compact sets. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {f : Point → ℝ} {L M δ C : ℝ}

theorem Small.down_Q (s : Small z) (n : ℕ) : MapsTo (down z n) Q Q :=
  zeros z n ▸ s.in_Q (List.replicate n false)

theorem Small.secant (s : Small z) (d : ContDiff ℝ ∞ f) (pl : 0 ≤ L) (pm : 0 ≤ M)
    (grad : ∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ M)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖)
    (w : Path) (n : ℕ) {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q) (h : Forward x y) :
    |f (act z w (down z n y)) - f (act z w (down z n x)) - lead z n x y * probe z f w| ≤
      loss L M n * ((59/100)^n * (y 0-x 0)) := by
  have close {u : Point} (hu : u ∈ Q) :
      ‖act z w (down z n u) - act z w 0‖ ≤ (61/100:ℝ)^n * 3 := by
    have b := mem_closedBall.mp hu
    rw [dist_zero_right] at b
    rw [diff,sub_zero]
    exact (s.short w u n).trans (mul_le_mul_of_nonneg_left b (by positivity))
  have q := s.in_Q w zero_Q
  have a := first_order (d.differentiable (by simp)) pl lip
    (s.in_Q w (s.down_Q n hx)) (s.in_Q w (s.down_Q n hy)) q (close hx) (close hy)
  have b := a.trans (mul_le_mul_of_nonneg_left (s.chord w n h) (by positivity))
  have c := ((fderiv ℝ f (act z w 0)).le_of_opNorm_le (grad _ q)
    (act z w (down z n y)-act z w (down z n x)-lead z n x y • lin z w ex)).trans
    (mul_le_mul_of_nonneg_left (s.chord_error w n h) pm)
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at c
  rw [Real.norm_eq_abs] at b
  rw [probe,← loss_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add b c)

theorem Small.forced (k : Small z) (d : ContDiff ℝ ∞ f) (pl : 0 ≤ L) (pm : 0 ≤ M)
    (grad : ∀ x ∈ Q, ‖fderiv ℝ f x‖ ≤ M)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖)
    {w : Path} {n : ℕ} (pd : 0 < δ) (hit : δ ≤ |probe z f w|) (late : loss L M n ≤ δ/2) :
    Steep Q (f ∘ act z (w ++ List.replicate n false)) ((δ/2)*(59/100)^n) := by
  obtain ⟨s,ps,eq⟩ : ∃ s : ℝ, |s| = 1 ∧ |probe z f w| = s*probe z f w := by
    rcases le_total 0 (probe z f w) with p|p
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg p]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos p]⟩
  refine ⟨s,ps,?_⟩
  intro x hx y hy h
  have a := k.secant d pl pm grad lip w n hx hy h
  have sp := sub_pos.mpr h.1
  have b : |s*(f (act z w (down z n y)) - f (act z w (down z n x)) -
      lead z n x y * probe z f w)| ≤ δ/2 * ((59/100)^n * (y 0-x 0)) := by
    rw [abs_mul,ps,one_mul]
    exact a.trans (mul_le_mul_of_nonneg_right late (by positivity))
  have c := mul_le_mul (hit.trans_eq eq) (k.main_term n h)
    (by positivity) (le_trans pd.le (hit.trans_eq eq))
  simp only [Function.comp_apply,act_app,zeros]
  linarith only [(abs_le.mp b).1,c]

theorem Patch.access {P : Set Params} (k : Patch P) {N : ℕ} (pN : 0 < N) (pc : 0 ≤ C) :
    ∃ J : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ z ∈ P, ∀ g, Band N C g →
      ∃ w : Path, w.length ≤ J ∧ Steep Q (g ∘ act z w) e := by
  obtain ⟨M,pm,b⟩ := lipschitz_band N pc
  obtain ⟨L,pl,c⟩ := lower_caps N pc 2 (by omega) (by omega)
  obtain ⟨J,δ,p,hit⟩ := k.detect N pc
  obtain ⟨n,hn⟩ := ((loss_zero L M).eventually (gt_mem_nhds (half_pos p))).exists
  refine ⟨J+n,(δ/2)*(59/100)^n,by positivity,?_⟩
  intro z hz g band
  obtain ⟨w,len,h⟩ := hit z hz g band
  refine ⟨w ++ List.replicate n false,by simpa using len,?_⟩
  exact (k.small _ hz).forced band.smooth pl pm.le (fun _ hx => (b g band).1 _ (Q_sub hx))
    (fun _ hx _ hy => scalar2_lip band.smooth (fun y t => c g band y (Q_sub t)) hx hy)
    p h hn.le

end Critical.Cantor.Near
end
