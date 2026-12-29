import JetAccess

/-! Uniform interval margins inside either chosen child. The factor
relating the child normalization to the parent's oscillation is
controlled on the enlarged ball, including the two inverse images. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre Tree

variable {K : Set Point} {g : Point → ℝ} {N J : ℕ} {e c C R M : ℝ}

theorem steep_panel (k : Attractor K) (smooth : ContDiff ℝ ∞ g)
    {w : Path} {i : Bool} (len : w.length ≤ J) (inc : MapsTo (word w) K (branch i '' K))
    (pe : 0 < e) (h : Steep K (g ∘ word w) e) :
    Buffer K g i (J+2) (e/2) := by
  obtain ⟨s,hs,rise⟩ := h
  let f := fun x => s * g (word w x)
  obtain ⟨L,pl,lip⟩ := smooth_lip k (g := f)
    (contDiff_const.mul (smooth.comp (smooth_word w)))
  have r : Reading K f L := ⟨pl,lip,fun x hx y hy a =>
    sub_pos.mp ((mul_pos pe (sub_pos.mpr a.1)).trans_le (rise x hx y hy a))⟩
  refine ⟨w ++ [false,true],by simpa using len,?_,?_⟩
  · rw [Quad.append]
    exact inc.comp (k.in_word [false,true])
  intro x hx y hy
  rw [Quad.append] at hy
  have m := margin k r pe rise hx
  have b : |s*y - f (left (right x))| ≤ e/2 := by
    unfold f
    rw [← mul_sub,abs_mul,hs,one_mul]
    exact hy
  have t : s*y ∈ Icc (f 0) (f endPoint) := by
    constructor <;> linarith only [m,abs_le.mp b]
  rw [← r.interval k] at t
  obtain ⟨v,hv,eq⟩ := t
  have nz := abs_pos.mp (show 0 < |s| by rw [hs]; norm_num)
  exact ⟨word w v,inc hv,mul_left_cancel₀ nz eq⟩

theorem child_cost (k : Attractor K) (i : Bool) (pc : 0 < c)
    (lip : ∀ x ∈ hull, ∀ y ∈ hull,
      dist ((c • (g ∘ branch i)) x) ((c • (g ∘ branch i)) y) ≤ M * dist x y)
    (pm : 0 < M) (width : Width K g R) : c*R ≤ M*(2*radius) := by
  obtain ⟨x,hx,y,hy,d⟩ := width
  obtain ⟨u,hu,rfl⟩ := inverse_point i (kQ k hx)
  obtain ⟨v,hv,rfl⟩ := inverse_point i (kQ k hy)
  have a := (lip u hu v hv).trans (mul_le_mul_of_nonneg_left (hull_diam hu hv) pm.le)
  simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,Real.dist_eq,
    ← mul_sub,abs_mul,abs_of_pos pc] at a
  exact (mul_le_mul_of_nonneg_left d pc.le).trans a

theorem families (k : Attractor K) (pN : 0 < N) (pC : 0 ≤ C) :
    ∃ J : ℕ, ∃ δ : ℝ, 0 < J ∧ 0 < δ ∧ δ < 1 ∧
      ∀ f, ContDiff ℝ ∞ f → Controlled N C f → Family K f J δ := by
  obtain ⟨M,pm,lip⟩ := lipschitz_band N pC
  obtain ⟨J,e,pe,part⟩ := marked_part k pN pC
  let D := M*(2*radius)
  have pd : 0 < D := mul_pos pm (mul_pos (by norm_num) radius_pos)
  let δ := min (1/2) (e/(2*D))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨J+1+2,δ,by omega,dp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro f smooth ctrl w i R p width
  obtain ⟨c,v,pc,band,len,h⟩ := part f ctrl (w++[i])
  rw [List.append_assoc,Quad.append,← Function.comp_assoc] at h
  rw [Quad.append,← Function.comp_assoc] at band
  have cap : c*R ≤ D := child_cost k i pc (lip _ band).2 pm width
  have incl : MapsTo (word ([i]++v)) K (branch i '' K) :=
    fun x hx => ⟨word v x,k.in_word v hx,rfl⟩
  have panel := steep_panel k (smooth.comp (smooth_word w)) (J := J+1)
    (w := [i]++v) (by simp; omega) incl (div_pos pe pc) h
  refine panel.mono le_rfl ?_
  have high : δ ≤ e/(2*D) := min_le_right _ _
  have b := mul_le_mul_of_nonneg_left cap dp.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ pc]
  linarith only [b,(le_div_iff₀ (by positivity : 0 < 2*D)).mp high]

end Critical.Cantor.Jets
end
