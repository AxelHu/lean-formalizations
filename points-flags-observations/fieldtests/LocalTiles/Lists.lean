import FlagWindows.Application

/-! # Combining conditional lists and anisotropic scalar grids -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Stack

variable {Ω A U V W Z : Type*}
    {E : Set Ω} {v : Ω → A} {a : Ω → U} {b : Ω → V} {c : Ω → W}
    {d : Ω → Z} {C B : ℝ}

open Finset

lemma enlarge (h : MeshCounts.On E v a b C) (hc : C ≤ B) :
    MeshCounts.On E v a b B := by
  intro y z
  obtain ⟨s,hs,he⟩ := h y z
  exact ⟨s,hs.trans (exp_le_exp.mpr hc),he⟩

lemma side (h : MeshCounts.On E v a b C) (g : W → U)
    (hg : ∀ x ∈ E, g (c x) = a x) : MeshCounts.On E v c b C := by
  intro y z
  obtain ⟨s,hs,he⟩ := h y (g z)
  refine ⟨s,hs,fun x hx ht ↦ he x hx ?_⟩
  exact (hg x hx.2).symm.trans (congrArg g ht)

lemma append (h : MeshCounts.On E v a b C)
    (h' : MeshCounts.On E v (pair a b) c B) : MeshCounts.On E v a (pair b c) (C+B) := by
  intro y z
  obtain ⟨s,hs,he⟩ := h y z
  choose t ht hu using fun r ↦ h' y (z,r)
  refine ⟨s.biUnion fun r ↦ (t r).image (Prod.mk r),?_,?_⟩
  · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum,Real.exp_add]
    have hh (r : V) : (((t r).image (Prod.mk r)).card:ℝ) ≤ exp B :=
      (Nat.cast_le.mpr card_image_le).trans (ht r)
    refine (sum_le_sum fun r _ ↦ hh r).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (exp_pos _).le
  · intro x hx hr
    exact mem_biUnion.mpr ⟨b x,he x hx hr,mem_image.mpr
      ⟨c x,hu _ x hx (Prod.ext hr rfl),rfl⟩⟩

lemma together (h : MeshCounts.On E v a b C)
    (h' : MeshCounts.On E v a c B) : MeshCounts.On E v a (pair b c) (C+B) :=
  append h (side h' Prod.fst (fun _ _ ↦ rfl))

lemma mapped (h : MeshCounts.On E v a b C) (f : A → U → V → W)
    (hf : ∀ x ∈ E, f (v x) (a x) (b x) = c x) : MeshCounts.On E v a c C := by
  intro y z
  obtain ⟨s,hs,he⟩ := h y z
  refine ⟨s.image (f y z),(Nat.cast_le.mpr card_image_le).trans hs,?_⟩
  intro x hx hr
  refine mem_image.mpr ⟨b x,he x hx hr,?_⟩
  rw [← show v x = y from hx.1,← hr]
  exact hf x hx.2

end Stack

section Tiles

variable {Ω A U V W Z : Type*}
    {E : Set Ω} {v : Ω → A} {a : Ω → U} {b : Ω → V} {c : Ω → W}
    {d : Ω → Z} {C B : ℝ}

open Finset

variable {k : ℕ} {f : Ω → Fin k → ℝ} {r : ℝ}

def allowance (k : ℕ) := (k:ℝ) * log 3

lemma allowance_nonneg (k : ℕ) : 0 ≤ allowance k :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))

lemma tile_count (hr : 0 < r)
    (h : ∀ x ∈ E, ∀ y ∈ E, v x = v y → a x = a y → dist (f x) (f y) < r) :
    MeshCounts.On E v a (fun x ↦ Readings.tile r (f x)) (allowance k) := by
  intro p q
  by_cases he : ∃ y ∈ E, v y = p ∧ a y = q
  · obtain ⟨y,hy,hv,ha⟩ := he
    let T := fun j ↦ Readings.shiftBox j (Readings.tile r (f y))
    refine ⟨univ.image T,?_,?_⟩
    · refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,allowance,
        Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.cast_pow,Nat.cast_ofNat]
    · intro x hx hq
      have hv' : v x = p := hx.1
      obtain ⟨j,hj⟩ := Readings.covers hr (h x hx.2 y hy (hv'.trans hv.symm) (hq.trans ha.symm))
      exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  refine ⟨∅,by simpa using (exp_pos (allowance k)).le,?_⟩
  exact fun x hx hq ↦ False.elim (he ⟨x,hx.2,hx.1,hq⟩)

def bins (r : Fin k → ℝ) (z : Fin k → ℝ) := Readings.tile 1 (z/r)

lemma bins_m (r : Fin k → ℝ) : Measurable (bins r) :=
  (Readings.tile_m _ _).comp (measurable_id.div_const r)

lemma bins_count {r : Fin k → ℝ} (hr : ∀ i, 0 < r i)
    (h : ∀ x ∈ E, ∀ y ∈ E, v x = v y → a x = a y → ∀ i, |f x i - f y i| < r i) :
    MeshCounts.On E v a (fun x ↦ bins r (f x)) (allowance k) := by
  apply tile_count zero_lt_one
  intro x hx y hy hv ha
  apply (dist_pi_lt_iff zero_lt_one).mpr
  intro i
  rw [Real.dist_eq,Pi.div_apply,Pi.div_apply,← sub_div,abs_div,abs_of_pos (hr i),
    div_lt_one (hr i)]
  exact h x hx y hy hv ha i

end Tiles

end LocalTiles
end
