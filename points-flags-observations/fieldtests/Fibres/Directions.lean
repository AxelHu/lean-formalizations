import Fibres.Movement

/-! # Reading a direction from its normalized axes and simple entry -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section ShortDiameter

variable {m : ℕ} {t L : ℝ}

def diameterAt (m : ℕ) (t L : ℝ) (n : ℕ) := exp ((Mesh.slackRate m L - t)*n)

/-- One set of diameter just above one cell has a subexponential list.
No choice of the list as a measurable function of the centre is needed. -/
theorem lists (m : ℕ) (t : ℝ) (hL : 0 < L) :
    ∀ᶠ n in atTop, ∀ S : Set (Block m),
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ diameterAt m t L n) →
      ∃ V : Finset (FirstCut.Address m), (V.card:ℝ) ≤ exp (L*n) ∧
        ∀ x ∈ S, index (Mesh.depth t n) x ∈ V := by
  let c : Block m := fun _ ↦ t
  filter_upwards [Mesh.grid_room c t m hL] with n hn
  intro S hs
  by_cases hem : S.Nonempty
  · obtain ⟨a,ha⟩ := hem
    have he : Mesh.meshSize m t n ≤ Mesh.depth t n := by
      apply div_le_self (Mesh.depth_pos t n).le
      simp
    obtain ⟨V,hV,hg⟩ := tube_list (Mesh.depth_pos t n) (Mesh.size_pos m t n)
      (Mesh.width c (Mesh.slackRate m L) n) (fun _ ↦ (exp_pos _).le)
      (fun z ↦ a + z) (fun x y h ↦ by rw [dist_add_left]; exact h.le.trans he)
    refine ⟨V,hV.trans ?_,?_⟩
    · rw [Mesh.payment_zero (fun _ ↦ le_rfl : ∀ i, t ≤ c i),zero_add,mass,
        ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at hn
      exact hn
    intro x hx
    refine hg _ ⟨x-a,?_,by rw [add_sub_cancel,dist_self]; exact (Mesh.depth_pos t n).le⟩
    intro i
    have hu := hs x hx a ha
    rw [dist_eq_norm] at hu
    exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ i).trans hu)
  exact ⟨∅,by simp [(exp_pos _).le],fun x hx ↦ (hem ⟨x,hx⟩).elim⟩

end ShortDiameter

section OrbitStage

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable [StandardBorelSpace A] [Nonempty A]
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y] {v : (ℕ → A) → B}
    [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {m d : ℕ} {u : B → Block m} {F : Ξ × (ℕ → A) → Frame d}
    {δ ρ L J t : ℝ} {k h : Fin d} {S : Set (ℕ → A)}

structure Axes (d n : ℕ) (A : Type u) [MeasurableSpace A] where
  K : (Fin n → A) → Frame d
  diag : (Fin n → A) → Fin d → ℝ
  size : Sizes
  measurable : BorelFrame K

def simple (F : Ξ × (ℕ → A) → Frame d) (k h : Fin d) (x : Ξ × (ℕ → A)) :=
  (F x).val h k

namespace Axes
variable (D : Axes d n A)

def stage (hR : Measurable R) (hf : Measurable f) (hu : Measurable u)
    (F : Ξ × (ℕ → A) → Frame d) (z : Ξ) (t : ℝ) (hS : MeasurableSet S) :
    Stage d (ℕ → A) B (FirstCut.Address m) (Fin n → A) ((Fin n → A) × Y) where
  report := index (Mesh.depth t n) ∘ u
  word := takeWord n
  extra := observed R f n z
  K := D.K ∘ Prod.snd
  s := D.diag ∘ Prod.snd
  tail := fun w ↦ F (fresh R n (z,w))
  S := D.size
  good := S
  report_m := (index_m _).comp hu
  word_m := measurable_takeWord _
  extra_m := observed_m hR hf _ _
  wordFrame := fun i j ↦ (D.measurable i j).comp measurable_snd
  good_m := hS

def matchesAt (F : Ξ × (ℕ → A) → Frame d) (R : Ξ × A → Ξ) (z : Ξ)
    (k h : Fin d) (w : ℕ → A) :=
  Approx (F (z,w)) (D.K (takeWord n w)) (F (fresh R n (z,w)))
    (D.diag (takeWord n w)) k h D.size

def Resolved (D : Axes d n A) (δ ρ : ℝ) : Prop :=
  D.size.angle d ≤ δ ∧ 0 ≤ ρ ∧
    2 * D.size.width d ≤ ρ * (δ * D.size.a)

end Axes

end OrbitStage

section StageTest

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable [StandardBorelSpace A] [Nonempty A]
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y] {v : (ℕ → A) → B}
    [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {m d : ℕ} {u : B → Block m} {F : Ξ × (ℕ → A) → Frame d}
    {δ ρ L J t : ℝ} {k h : Fin d} {S : Set (ℕ → A)}

def Narrow (v : (ℕ → A) → B) (u : B → Block m) (R : Ξ × A → Ξ)
    (f : Ξ × (ℕ → A) → Y) (z : Ξ) (t L : ℝ) (n : ℕ) (S : Set (ℕ → A)) : Prop :=
  ∀ w ∈ S, ∀ w' ∈ S, observed R f n z w = observed R f n z w' →
    dist (u (v w)) (u (v w')) ≤ diameterAt m t L n

namespace Axes
variable (D : Axes d n A)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] in
theorem short (hR : Measurable R) (hf : Measurable f) (hu : Measurable u)
    (hS : MeasurableSet S) (hn : Narrow v u R f z t L n S)
    (hl : ∀ S : Set (Block m),
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ diameterAt m t L n) →
      ∃ V : Finset (FirstCut.Address m), (V.card:ℝ) ≤ exp (L*n) ∧
        ∀ x ∈ S, index (Mesh.depth t n) x ∈ V) (F : Ξ × (ℕ → A) → Frame d) :
    ∀ a, (D.stage hR hf hu F z t hS).Short v (L*n) a := by
  intro a
  let E := (u ∘ v) '' {w ∈ S | observed R f n z w = a}
  have hm : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ diameterAt m t L n := by
    rintro _ ⟨w,⟨hw,h₁⟩,rfl⟩ _ ⟨w',⟨hw',h₂⟩,rfl⟩
    exact hn w hw w' hw' (h₁.trans h₂.symm)
  obtain ⟨V,hV,he⟩ := hl E hm
  refine ⟨⟨V,hV,fun w hw hw' ↦ he _ ⟨w,⟨hw,hw'⟩,rfl⟩⟩,?_⟩
  intro w _ h₁ w' _ h₂
  have he' : takeWord n w = takeWord n w' := congrArg Prod.fst (h₁.trans h₂.symm)
  exact ⟨congrArg D.K he',congrArg D.diag he'⟩

variable {r : ℝ}

theorem test (hR : Measurable R) (hf : Measurable f) (hu : Measurable u)
    (hF : BorelFrame F) (hS : MeasurableSet S) (hn : Narrow v u R f z t L n S)
    (hl : ∀ S : Set (Block m),
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ diameterAt m t L n) →
      ∃ V : Finset (FirstCut.Address m), (V.card:ℝ) ≤ exp (L*n) ∧
        ∀ x ∈ S, index (Mesh.depth t n) x ∈ V)
    (he : ∀ w ∈ S, D.matchesAt F R z k h w)
    (hr : D.Resolved δ (Mesh.depth r n))
    (hp : ∀ w ∈ S, (z,w) ∈ guarded p R f (simple F k h) r (-J) n) :
    Mesh.Confined (D.stage hR hf hu F z t hS) p v (fun w ↦ F (z,w)) k h δ
      (Mesh.depth r n) L J := by
  refine ⟨rfl,he,hr.1,hr.2.1,hr.2.2,ae_of_all _ (D.short hR hf hu hS hn hl F),?_⟩
  have ht := small_given_word (z := z) (n := n) (p := p) (T := simple F k h)
    (S := S) (d := fun w ↦ simple F k h (fresh R n (z,w))) (M := mass (-J*n))
    hR hf (hF h k) (Mesh.depth_pos r n) hp (fun _ _ ↦ rfl)
  simp only [neg_mul,Real.dist_eq] at ht
  exact ht

end Axes

end StageTest

section StageAngle

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {R : Ξ × A → Ξ} {z : Ξ} {n : ℕ}

open LocalTest.Masked.Atlas LocalTest.Masked.Typical
variable [StandardBorelSpace A] [Nonempty A]
    {Y B : Type*} [MeasurableSpace B] [MeasurableSpace Y] {v : (ℕ → A) → B}
    [StandardBorelSpace Y] {f : Ξ × (ℕ → A) → Y}
    {m d : ℕ} {u : B → Block m} {F : Ξ × (ℕ → A) → Frame d}
    {δ ρ L J t : ℝ} {k h : Fin d} {S : Set (ℕ → A)}
variable {r g : ℝ} {N : ℕ → ℕ}

/-- Matrices, sizes and a width estimate on single-path sets.
All conditional laws will be handled separately. -/
def Aligned (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → B)
    (u : B → Block m) (R : Ξ × A → Ξ) (f : Ξ × (ℕ → A) → Y)
    (F : Ξ × (ℕ → A) → Frame d) (N : ℕ → ℕ) (z : Ξ) (t r L : ℝ) : Prop :=
  ∀ k h : Fin d, k.val+1 = h.val → ∀ δ : ℝ, 0 < δ →
    ∃ (D : ∀ a, Axes d (N a) A) (G : ℕ → Set (ℕ → A)), Mesh.Large (iid p) G ∧
      ∀ᶠ a in atTop, (D a).Resolved δ (Mesh.depth r (N a)) ∧
        (∀ w ∈ G a, (D a).matchesAt F R z k h w) ∧ Narrow v u R f z t L (N a) (G a)

def Filtered (p : Measure A) [IsProbabilityMeasure p] (R : Ξ × A → Ξ)
    (f : Ξ × (ℕ → A) → Y) (F : Ξ × (ℕ → A) → Frame d)
    (N : ℕ → ℕ) (z : Ξ) (r J : ℝ) : Prop :=
  ∀ k h : Fin d, k.val+1 = h.val → Mesh.Large (iid p)
    (fun a ↦ Prod.mk z ⁻¹' guarded p R f (simple F k h) r (-J) (N a))

theorem Aligned.neighbors (H : Aligned p v u R f F N z t r L)
    (hR : Measurable R) (hf : Measurable f) (hu : Measurable u) (hF : BorelFrame F)
    (hN : Tendsto N atTop atTop) (hp : Filtered p R f F N z r J)
    (hL : 0 < L) (hg : g < J-L) :
    Mesh.Neighbors (fun a ↦ (Fin (N a) → A) × Y) p v (fun w ↦ F (z,w))
      (fun n ↦ index (Mesh.depth t n) ∘ u) g := by
  intro k h hk δ hd
  obtain ⟨D,G,hG,he⟩ := H k h hk δ hd
  have hS := hG.inter (hp k h hk)
  refine ⟨N,fun a ↦ (D a).stage hR hf hu F z t (hS.measurable a),
    fun a ↦ Mesh.depth r (N a),L,J,hg,hN,?_,hS.tendsto⟩
  filter_upwards [he,hN.eventually (lists m t hL)] with a ha hl
  refine ⟨rfl,(D a).test hR hf hu hF _ (L := L) ?_ hl
    (fun w hw ↦ ha.2.1 w hw.1) ha.1 (fun _ hw ↦ hw.2)⟩
  exact fun x hx y hy ↦ ha.2.2 x hx.1 y hy.1

end StageAngle

end Fibres
end
