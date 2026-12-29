import NearbyNormalize

/-! Quantitative panels inside a prescribed child, simultaneously
for the entire compact parameter patch. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {K : Set Point} {P : Set Params} {g : Point → ℝ} {N J : ℕ} {e c C R M : ℝ}

theorem compose (z : Params) (u v : Path) : act z (u ++ v) = act z u ∘ act z v :=
  funext (act_app _ _ _)

def Buffer (z : Params) (K : Set Point) (g : Point → ℝ) (i : Bool) (N : ℕ) (b : ℝ) :=
  ∃ w : Path, w.length ≤ N ∧ MapsTo (act z w) K (act z [i] '' K) ∧
    ∀ x ∈ K, ∀ y : ℝ, |y-g (act z w x)| ≤ b → y ∈ g '' (act z [i] '' K)

def Family (z : Params) (K : Set Point) (g : Point → ℝ) (N : ℕ) (d : ℝ) :=
  ∀ w : Path, ∀ i : Bool, ∀ R : ℝ, 0 < R → Width K (g ∘ act z w) R →
    Buffer z K (g ∘ act z w) i N (d*R)

theorem Patch.marked (h : Patch P) (pN : 0 < N) (pc : 0 ≤ C) :
    ∃ J : ℕ, ∃ e : ℝ, 0 < e ∧ ∀ z ∈ P, ∀ f, Controlled z N C f → ∀ u : Path,
      ∃ (c : ℝ) (v : Path), 0 < c ∧ Band N C (c • (f ∘ act z u)) ∧ v.length ≤ J ∧
        Steep Q (f ∘ act z (u++v)) (e/c) := by
  obtain ⟨J,e,pe,access⟩ := h.access pN pc
  refine ⟨J,e,pe,?_⟩
  intro z hz f ctrl u
  obtain ⟨c,p,b⟩ := ctrl u
  obtain ⟨v,l,t⟩ := access z hz _ b
  refine ⟨c,v,p,b,l,?_⟩
  rw [compose]
  exact Steep.unscale p t

theorem steep_panel (k : Small z) (smooth : ContDiff ℝ ∞ g)
    {w : Path} {i : Bool} (len : w.length ≤ J)
    (inc : MapsTo (act z w) k.limitSet (act z [i] '' k.limitSet))
    (pe : 0 < e) (h : Steep Q (g ∘ act z w) e) :
    Buffer z k.limitSet g i (J+2) (e/2) := by
  obtain ⟨s,hs,rise⟩ := h
  let f := fun x => s * g (act z w x)
  obtain ⟨L,pl,lip⟩ := smooth_lip k (g := f)
    (contDiff_const.mul (smooth.comp (smooth_act z w)))
  have a : Rises k.limitSet f e :=
    fun _ x _ y => rise _ (k.sub x).1.1 _ (k.sub y).1.1
  have r : Reading k.limitSet f L := ⟨pl,lip,fun x hx y hy b =>
    sub_pos.mp ((mul_pos pe (sub_pos.mpr b.1)).trans_le (a x hx y hy b))⟩
  refine ⟨w ++ [false,true],by simpa using len,?_,?_⟩
  · rw [compose]
    exact inc.comp (k.maps [false,true])
  intro x hx y hy
  rw [act_app] at hy
  have m := rise_margin k pe a hx
  have b : |s*y - f (act z [false,true] x)| ≤ e/2 := by
    unfold f
    rw [← mul_sub,abs_mul,hs,one_mul]
    exact hy
  have t : s*y ∈ Icc (f 0) (f k.tip) := by
    constructor <;> linarith only [m,abs_le.mp b]
  obtain ⟨v,hv,eq⟩ := cover_interval k r t
  have nz := abs_pos.mp (show 0 < |s| by rw [hs]; norm_num)
  exact ⟨act z w v,inc hv,mul_left_cancel₀ nz eq⟩

theorem child_cost (k : Small z) (i : Bool) (pc : 0 < c)
    (lip : ∀ x ∈ hull, ∀ y ∈ hull,
      dist ((c • (g ∘ act z [i])) x) ((c • (g ∘ act z [i])) y) ≤ M * dist x y)
    (pm : 0 < M) (width : Width k.limitSet g R) : c*R ≤ M*(2*radius) := by
  obtain ⟨x,hx,y,hy,d⟩ := width
  obtain ⟨u,hu,rfl⟩ := inverse_point k i (k.sub hx).1.1
  obtain ⟨v,hv,rfl⟩ := inverse_point k i (k.sub hy).1.1
  have a := (lip u hu v hv).trans (mul_le_mul_of_nonneg_left (hull_diam hu hv) pm.le)
  simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,Real.dist_eq,
    ← mul_sub,abs_mul,abs_of_pos pc] at a
  exact (mul_le_mul_of_nonneg_left d pc.le).trans a

theorem Patch.families (h : Patch P) (pN : 0 < N) (pC : 0 ≤ C) :
    ∃ J : ℕ, ∃ δ : ℝ, 0 < J ∧ 0 < δ ∧ δ < 1 ∧
      ∀ z ∈ P, ∀ k : Small z, ∀ f, ContDiff ℝ ∞ f → Controlled z N C f →
        Family z k.limitSet f J δ := by
  obtain ⟨M,pm,lip⟩ := lipschitz_band N pC
  obtain ⟨J,e,pe,part⟩ := h.marked pN pC
  let D := M*(2*radius)
  have pd : 0 < D := mul_pos pm (mul_pos (by norm_num) radius_pos)
  let δ := min (1/2) (e/(2*D))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨J+1+2,δ,by omega,dp,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro z hz k f smooth ctrl w i R p width
  obtain ⟨c,v,pc,band,len,st⟩ := part z hz f ctrl (w++[i])
  rw [List.append_assoc,compose,← Function.comp_assoc] at st
  rw [compose,← Function.comp_assoc] at band
  have cap : c*R ≤ D := child_cost k i pc (lip _ band).2 pm width
  have incl : MapsTo (act z ([i]++v)) k.limitSet (act z [i] '' k.limitSet) :=
    fun x hx => ⟨act z v x,k.maps v hx,rfl⟩
  obtain ⟨u,lu,inc,panel⟩ := steep_panel k (smooth.comp (smooth_act z w)) (J := J+1)
    (w := [i]++v) (by simp; omega) incl (div_pos pe pc) st
  refine ⟨u,lu,inc,fun x hx y hy => panel x hx y (hy.trans ?_)⟩
  have high : δ ≤ e/(2*D) := min_le_right _ _
  have b := mul_le_mul_of_nonneg_left cap dp.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ pc]
  linarith only [b,(le_div_iff₀ (by positivity : 0 < 2*D)).mp high]

end Critical.Cantor.Near
end
