import FairLetters
import ResolutionWords
import ResolutionReader
import SimultaneousGains

/-! ### ObserverConcat -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder

variable {A : Type*} {m n : ℕ} {x y w u : ℕ → A}

lemma agree_later (h : x ∈ begins m y) (hn : n ≤ m) : x ∈ begins n y :=
  fun i hi ↦ h i (by omega)

lemma glue_agree (n : ℕ) (u : ℕ → A) (h : x ∈ begins m y) :
    glue n u x ∈ begins m (glue n u y) := by
  intro i hi
  by_cases hh : i < n
  · simp only [glue,if_pos hh]
  simp only [glue,if_neg hh]
  exact h _ (by omega)

lemma starts_glued (n m : ℕ) (x y : ℕ → A) :
    begins (n+m) (glue n x y) = begins n x ∩ tailSeq n ⁻¹' begins m y := by
  ext w
  constructor
  · intro hw
    refine ⟨fun i hi ↦ (hw i (by omega)).trans (if_pos hi),fun i hi ↦ ?_⟩
    have he := hw (i+n) (by omega)
    simpa [tailSeq,glue] using he
  intro hw i hi
  by_cases h : i < n
  · exact (hw.1 i h).trans (if_pos h).symm
  have he : tailSeq n w (i-n) = y (i-n) := hw.2 _ (by omega)
  simpa only [glue,if_neg h,tailSeq,Nat.sub_add_cancel (not_lt.mp h)] using he

def twins (x y : ℕ → A) (h : x 0 ≠ y 0) (m M : ℕ) (hm : 0 < m) : Kit A where
  len := m + m
  delay := m + m + M
  u := glue m x y
  v := glue m y x
  length := by omega
  gap := by omega
  first := by simp [glue,hm,h]

lemma balanced [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    (p : Measure A) [IsProbabilityMeasure p] (h : x 0 ≠ y 0) (M : ℕ) (hm : 0 < m) :
    (twins x y h m M hm).equal_mass p := by
  simp only [Kit.equal_mass,twins,starts_glued]
  rw [factor p (begins_reads _ _) (begins_reads _ _).measurable,
    factor p (begins_reads _ _) (begins_reads _ _).measurable,mul_comm]

lemma first_half (h : w ∈ begins (m+m) (glue m x y)) : w ∈ begins m x := by
  rw [starts_glued] at h
  exact h.1

end FlagRecovery.Erasure
end

/-! ### ObserverWitness -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A Z : Type*} [MetricSpace Z]
    {g : (ℕ → A) → Z} {r : ℝ} {s : List A} {x y : ℕ → A}


/-- For this radius, two fixed continuations witness every wide cylinder.
They need not maximize the diameters. -/
def witnesses (g : (ℕ → A) → Z) (r : ℝ) (x y : ℕ → A) :=
  x 0 ≠ y 0 ∧ ∀ n u, start n u ∈ wide g r →
    r < dist (g (glue n u x)) (g (glue n u y))

variable [TopologicalSpace A] [T2Space A] [CompactSpace A]

lemma margins (hg : Continuous g) {n : ℕ} {u x y : ℕ → A}
    (h : r < dist (g (glue n u x)) (g (glue n u y))) :
    ∃ m, ∀ a ∈ begins m x, ∀ b ∈ begins m y,
      r < dist (g (glue n u a)) (g (glue n u b)) := by
  let z := g (glue n u x)
  let t := g (glue n u y)
  have h0 : r < dist z t := h
  obtain ⟨m,hm⟩ := modulus hg (show 0 < (dist z t - r) / 2 by linarith)
  refine ⟨m,fun a ha b hb ↦ ?_⟩
  let z' := g (glue n u a)
  let t' := g (glue n u b)
  have h₁ : dist z' z < _ := hm _ _ (glue_agree n u ha)
  have h₂ : dist t' t < _ := hm _ _ (glue_agree n u hb)
  change r < dist z' t'
  linarith only [dist_triangle z z' t,dist_triangle z' t' t,dist_comm z z',h₁,h₂]

lemma common_depth [Fintype (wide g r)] {x y : ℕ → A} (hg : Continuous g)
    (h : witnesses g r x y) {u : wide g r → ℕ → A}
    (hu : ∀ i, start i.val.length (u i) = i.val) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : wide g r, ∀ a ∈ begins m x, ∀ b ∈ begins m y,
      r < dist (g (glue i.val.length (u i) a)) (g (glue i.val.length (u i) b)) := by
  have hh (i : wide g r) := margins hg (h.2 i.val.length (u i)
    (by rw [hu i]; exact i.property))
  choose l hl using hh
  refine ⟨Finset.univ.sup l + 1,Nat.succ_pos _,fun i a ha b hb ↦ ?_⟩
  have he : l i ≤ Finset.univ.sup l + 1 :=
    (Finset.le_sup (f := l) (Finset.mem_univ i)).trans (Nat.le_succ _)
  exact hl i a (agree_later ha he) b (agree_later hb he)

end FlagRecovery.Erasure
end

/-! ### ObserverPay -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

variable {A Z : Type*} [MetricSpace Z]
    {g : (ℕ → A) → Z} {r : ℝ} {s : List A} {x y : ℕ → A}


variable [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MeasurableSpace Z] [BorelSpace Z]

lemma branch_image (hg : Continuous g) (n m : ℕ) (u x : ℕ → A) :
    MeasurableSet (g '' (begins n u ∩ tailSeq n ⁻¹' begins m x)) := by
  have ht : Continuous (tailSeq (A := A) n) :=
    continuous_pi fun i ↦ continuous_apply (i+n)
  exact (((begins_closed n u).inter
    ((begins_closed m x).preimage ht)).isCompact.image hg).isClosed.measurableSet

lemma pays_far {n m : ℕ} {u x y : ℕ → A} (hg : Continuous g)
    (h0 : x 0 ≠ y 0) (hm : 0 < m) (M : ℕ) (hr : 0 ≤ r)
    (h : ∀ a ∈ begins m x, ∀ b ∈ begins m y,
      r < dist (g (glue n u a)) (g (glue n u b))) :
    (twins x y h0 m M hm).pays g (far r) n u 1 := by
  let branch := fun z ↦ g '' (begins n u ∩ tailSeq n ⁻¹' begins m z)
  have hs (a) (ha : a ∈ branch x) (b) (hb : b ∈ branch y) : r < dist a b := by
    obtain ⟨v,hv,rfl⟩ := ha
    obtain ⟨w,hw,rfl⟩ := hb
    have hu := h _ hv.2 _ hw.2
    change r < dist (g (glue n u (tailSeq n v))) (g (glue n u (tailSeq n w))) at hu
    rwa [restore hv.1,restore hw.1] at hu
  refine Or.inr ⟨branch x,branch y,branch_image hg n m u x,branch_image hg n m u y,?_,?_,?_,?_⟩
  · refine disjoint_left.mpr fun t hx hy ↦ ?_
    have he := hs t hx t hy
    rw [dist_self] at he
    exact hr.not_gt he
  · intro w hw
    exact ⟨w,⟨hw.1,first_half (x := x) (y := y) hw.2⟩,rfl⟩
  · intro w hw
    exact ⟨w,⟨hw.1,first_half (x := y) (y := x) hw.2⟩,rfl⟩
  intro a ha b hb
  have h1 := hs a ha b hb
  have h2 : r < dist b a := by rwa [dist_comm]
  simp [far,indicator,h1,h2]

end FlagRecovery.Erasure
end
