import LocalTiles.Readings

/-! # A frozen list for the intermediate cell and all polynomial readings -/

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

section Scanning

variable {Ω E J : Type*}
    {d k : ℕ} {X F : Ω → Frame d} {B : Set Ω} {v : Ω → E}
    {P : E → Frame d} {a : E → Block d}
    {l : Ω → J} {g : E → J → Frame d}
    {s t u w : Block d} {C H A δ : ℝ}
    {z : Ω → Fin k → ℝ} {r : Fin k → ℝ}

variable {q : Block d} {α : ℝ}
open ChartMove

variable [Fintype J] [Nonempty J]

def group (v : Ω → E) (P : E → Frame d) (a : E → Block d)
    (g : E → J → Frame d) (l : Ω → J) (X F : Ω → Frame d) (q t : Block d)
    (S : SectionList d k) (r : Fin k → ℝ) :=
  bundle X F l q t (readings v P a g l X F t S) r

def Aligned (r s w : Block d) (H : ℝ) :=
  Gap (stack r (relative_width s w)) s H ∧ Gap s (stack r (relative_width s w)) H

lemma column_width (s w : Block d) (i j : Fin d) :
    root w i j * root (relative_width s w) i j = root s i j := by
  rw [← root_stack,restore_width]
  simp only [root,show ∀ a, unitEntry (unitEntry a) = unitEntry a from fun a ↦ if_neg (nz a)]

def shortWidth (s : Block d) := power (FlagWindows.bits s)

lemma aligned (b s : Block d) : Aligned b s (shortWidth b) 2 := by
  have he (i j : Fin d) :
      root (relative_width s (shortWidth b)) i j = root (relative_width s (dyadic b)) i j := by
    apply mul_left_cancel₀ (root_ne (shortWidth b) i j)
    rw [column_width,shortWidth,FlagWindows.same_width,column_width]
  have hg (i j : Fin d) : root (stack b (relative_width s (shortWidth b))) i j =
      root (stack b (relative_width s (dyadic b))) i j := by
    rw [root_stack,he,root_stack]
  obtain ⟨hl,hr⟩ := dyadic_alignment s b
  constructor
  · intro i j hij
    rw [hg]
    exact hl _ _ hij
  intro i j hij
  rw [hg]
  exact hr _ _ hij

theorem precise (S : SectionList d k)
    (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (ha : ∀ x ∈ B, Aligned (a (v x)) s w H) (ht : Shrinks (relative_width s w))
    (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h₁ : Gap u s δ) (hd : 0 ≤ δ) (h₂ : Gap u q A) (hA : 0 ≤ A)
    (hf : Fading (relative_width s w) α) (hα : 0 ≤ α) (he : anchorLimit d α C ≤ 1/2)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, width d C (δ*H) < r i) :
    MeshCounts.On B v (pair (report X s) (report X u))
      (group v P a g l X F q (relative_width s w) S r)
      (bill d (Fintype.card J) k C H A) := by
  have hl : MeshCounts.On B v (report X s) (address l F (relative_width s w))
      (localCost d (Fintype.card J) C H) :=
    (FlagTiles.conversion h (fun x hx ↦ (ha x hx).1)
      (fun x hx ↦ (ha x hx).2) ht hc hh).1
  have hx := current_list S h
    (fun x hx ↦ FlagWindows.chain h₁ (ha x hx).2 hd)
    hc (mul_nonneg hd hh) hf hα he hr hw
  have hq : MeshCounts.On B v (report X u) (report X q)
      (FlagTiles.price d (1+A*FlagTiles.diameter d)) :=
    conditional_mesh _ (fun x hx ↦ (h x hx).initial) h₂ hA
  apply together
  · exact side hq Prod.snd (fun _ _ ↦ rfl)
  apply append
  · exact side hl Prod.fst (fun _ _ ↦ rfl)
  exact side hx (fun p ↦ (p.1.2,p.2)) (fun _ _ ↦ rfl)

/-- Physical intermediate label and polynomial coordinates computed
in the frame of the prefix, at possibly very different widths. -/
theorem fine_covers (S : SectionList d k)
    (h : ∀ x ∈ B, Carries (P (v x)) (a (v x)) (g (v x) (l x)) (X x) (F x) C)
    (ha : ∀ x ∈ B, Round (a (v x)) w H) (ht : Shrinks (relative_width s w))
    (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h₁ : Gap u s δ) (hd : 0 ≤ δ) (h₂ : Gap u q A) (hA : 0 ≤ A)
    (hf : Fading (relative_width s w) α) (hα : 0 ≤ α) (he : anchorLimit d α C ≤ 1/2)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, width d C (δ*H) < r i) :
    MeshCounts.On B v (pair (report X s) (report X u))
      (group v P a g l X F q (relative_width s w) S r)
      (bill d (Fintype.card J) k C H A) :=
  precise S h (fun x hx ↦ align_rounding s (ha x hx)) ht hc hh h₁ hd h₂ hA hf hα he hr hw

variable [MeasurableSpace Ω] [MeasurableSpace J]

omit [Nonempty J] [Fintype J] in
lemma group_m (S : SectionList d k) (r : Fin k → ℝ) (q t : Block d)
    (hp : BorelFrame (P ∘ v)) (ha : ∀ i, Measurable fun x ↦ a (v x) i)
    (hg : BorelFrame fun x ↦ g (v x) (l x)) (hl : Measurable l)
    (hx : BorelFrame X) (hf : BorelFrame F) :
    Measurable (group v P a g l X F q t S r) := by
  have hu := back_m hp ha hx
  exact pair_m (report_m hx _) (pair_m (pair_m hl (report_m hf _))
    ((bins_m r).comp (sections_m S (localPoint_m t hg hf hu))))

end Scanning

end LocalTiles
end
