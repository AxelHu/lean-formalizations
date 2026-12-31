import Tempo.Prediction

/-! # Independent pieces in their actual order -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Tempo
open Paired Pullback Alignment
universe u

section Splice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}

def skipZero (W : Type u) [MeasurableSpace W] (k : ℕ) :
    ((Fin 0 → W) × (Fin k → W)) ≃ᵐ (Fin k → W) where
  toFun := Prod.snd
  invFun w := (Fin.elim0,w)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  measurable_toFun := measurable_snd
  measurable_invFun := measurable_const.prodMk measurable_id

def splice (W : Type u) [MeasurableSpace W] (j : ℕ) :
    (k : ℕ) → ((Fin k → W) × (Fin j → W)) ≃ᵐ (Fin (j+k) → W)
  | 0 => skipZero W j
  | k+1 =>
    ((MeasurableEquiv.prodCongr (separate W k) (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (splice W j k)).trans
        (separate W (j+k)).symm)

lemma splice_law (p : Measure W) [IsProbabilityMeasure p] (j k : ℕ) :
    MeasurePreserving (splice W j k) ((words p k).prod (words p j)) (words p (j+k)) := by
  induction k with
  | zero => exact measurePreserving_snd
  | succ k ih =>
    exact ((splitLaw p (j+k)).symm _).comp
      (((MeasurePreserving.id p).prod ih).comp
        ((measurePreserving_prodAssoc p (words p k) (words p j)).comp
          ((splitLaw p k).prod (MeasurePreserving.id (words p j)))))

lemma splice_head (j k : ℕ) (v : Fin (k+1) → W) (w : Fin j → W) :
    separate W (j+k) (splice W j (k+1) (v,w)) =
      ((separate W k v).1, splice W j k ((separate W k v).2,w)) := by
  change separate W (j+k) ((separate W (j+k)).symm _) = _
  exact MeasurableEquiv.apply_symm_apply _ _

end Splice

section Exact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ}

lemma splice_B (m : Paired.Action p μ z n) (j k : ℕ) (v : Fin k → W) (w : Fin j → W) :
    (word m (j+k)).B (splice W j k (v,w)) =
      ((word m j).B w).comp ((word m k).B v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let u := splice W j (k+1) (v,w)
    change ((word m (j+k)).B (separate W (j+k) u).2).comp (m.B (separate W (j+k) u).1) = _
    unfold u
    rw [splice_head]
    change ((word m (j+k)).B (splice W j k ((separate W k v).2,w))).comp _ = _
    rw [ih,ContinuousLinearMap.comp_assoc]
    rfl

lemma splice_A (m : Paired.Action p μ z n) (j k : ℕ) (v : Fin k → W) (w : Fin j → W) :
    (word m (j+k)).A (splice W j k (v,w)) =
      ((word m k).A v).comp ((word m j).A w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let u := splice W j (k+1) (v,w)
    change (m.A (separate W (j+k) u).1).comp ((word m (j+k)).A (separate W (j+k) u).2) = _
    unfold u
    rw [splice_head]
    change ContinuousLinearMap.comp _ ((word m (j+k)).A (splice W j k ((separate W k v).2,w))) = _
    rw [ih]
    rfl

lemma splice_step (m : Paired.Action p μ z n) (j k : ℕ) (v : Fin k → W) (w : Fin j → W)
    (x : X) : (word m (j+k)).step (splice W j k (v,w),x) =
      (word m k).step (v,(word m j).step (w,x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let u := splice W j (k+1) (v,w)
    change m.step ((separate W (j+k) u).1,(word m (j+k)).step ((separate W (j+k) u).2,x)) = _
    unfold u
    rw [splice_head]
    change m.step (_,(word m (j+k)).step (splice W j k ((separate W k v).2,w),x)) = _
    rw [ih]
    rfl

lemma splice_trans (m : Paired.Action p μ z n) (j k : ℕ) (v : Fin k → W) (w : Fin j → W) :
    (word m (j+k)).trans (splice W j k (v,w)) =
      (word m k).A v ((word m j).trans w) + (word m k).trans v := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hh := (word m (j+k)).point (splice W j k (v,w)) x
  rw [splice_step,(word m k).point,(word m j).point,map_add,add_assoc,splice_A,
    ContinuousLinearMap.comp_apply] at hh
  exact (add_left_cancel hh).symm

end Exact

section Triple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {z n : X → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} {m : Paired.Action p μ z n}
    [IsProbabilityMeasure p] {V : Type u} [MeasurableSpace V] {q : Measure V}
    [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n} {s α r t g : ℝ} {x y : E} {D ε a : ℝ} {k : ℕ} {j l₀ i : ℕ} {L H τ : ℝ}

def mix (W : Type u) [MeasurableSpace W] (k j l : ℕ) :
    (((Fin k → W) × (Fin l → W)) × (Fin j → W)) ≃ᵐ (Fin (l+j+k) → W) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.prodComm.trans (splice W l j))).trans (splice W (l+j) k))

lemma mix_law (p : Measure W) [IsProbabilityMeasure p] (k j l : ℕ) :
    MeasurePreserving (mix W k j l)
      (((words p k).prod (words p l)).prod (words p j)) (words p (l+j+k)) :=
  (splice_law p (l+j) k).comp
    (((MeasurePreserving.id _).prod ((splice_law p l j).comp
      Measure.measurePreserving_swap)).comp (measurePreserving_prodAssoc ..))

lemma mix_inverse (m : Paired.Action p μ z n) (v : Fin k → W) (w : Fin j → W)
    (u : Fin l₀ → W) :
    (word m (l₀+j+k)).B (mix W k j l₀ ((v,u),w)) =
      ((word m l₀).B u).comp (((word m j).B w).comp ((word m k).B v)) := by
  change (word m _).B (splice W (l₀+j) k (v,splice W l₀ j (w,u))) = _
  rw [splice_B,splice_B,ContinuousLinearMap.comp_assoc]

lemma mix_step (m : Paired.Action p μ z n) (v : Fin k → W) (w : Fin j → W)
    (u : Fin l₀ → W) (x : X) :
    (word m (l₀+j+k)).step (mix W k j l₀ ((v,u),w),x) =
      (word m k).step (v,(word m j).step (w,(word m l₀).step (u,x))) := by
  change (word m _).step (splice W (l₀+j) k (v,splice W l₀ j (w,u)),x) = _
  rw [splice_step,splice_step]

def failed (m : Paired.Action p μ z n) (L τ : ℝ) (i k j l : ℕ) :=
  mix W k j l ⁻¹' miss (word m (l+j+k)) (tick L (l+j+k)) τ i

lemma failed_mass (m : Paired.Action p μ z n) (L τ : ℝ) (i k j l : ℕ) :
    (((words p k).prod (words p l)).prod (words p j)).real (failed m L τ i k j l) =
      (words p (l+j+k)).real (miss (word m (l+j+k)) (tick L (l+j+k)) τ i) := by
  rw [failed,Measure.real,Measure.real,(mix_law p k j l).measure_preimage_emb
    (mix W k j l).measurableEmbedding]

end Triple

end Tempo
end
