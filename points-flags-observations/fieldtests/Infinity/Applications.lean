import Infinity.Density

/-! # Exterior matrix units and applications to affine points and flags -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Isolate

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

/-- An actual matrix of rank n realizes each exterior matrix unit.
In degree zero the empty partial permutation suffices. -/
theorem isolate (s t : Grade I n) :
    ∃ B : Square I, compound n B = Matrix.single s t 1 := by
  let p := powersetCard.ofFinEmbEquiv.symm s
  let q := powersetCard.ofFinEmbEquiv.symm t
  let B := ∑ i, Matrix.single (p i) (q i) (1:ℝ)
  have h (i j : Fin n) : B (p j) (q i) = (1 : Square (Fin n)) i j := by
    unfold B
    rw [Matrix.sum_apply]
    simp only [single_apply,p.injective.eq_iff,q.injective.eq_iff,Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp [eq_comm]
    · intro a _ ha
      simp [ha]
    simp
  refine ⟨B,?_⟩
  ext u v
  rw [single_apply,coefficient]
  by_cases hu : u = s
  · subst u
    by_cases hv : v = t
    · subst v
      rw [if_pos ⟨rfl,rfl⟩]
      have he : (Matrix.of fun i j => B (p j) (q i)) = 1 := Matrix.ext h
      rw [show (Matrix.of fun i j => B (powersetCard.ofFinEmbEquiv.symm s j)
        (powersetCard.ofFinEmbEquiv.symm t i)) = 1 from he,Matrix.det_one]
    rw [if_neg (fun e => hv e.2.symm)]
    obtain ⟨a,ha,ha'⟩ := (powersetCard.exists_mem_notMem_iff_ne v t).mp hv
    obtain ⟨i,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem v a).mpr ha
    apply det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.of_apply]
    unfold B
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [single_apply,if_neg]
    exact fun e => ha' ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨k,e.2⟩)
  rw [if_neg (fun e => hu e.1.symm)]
  obtain ⟨a,ha,ha'⟩ := (powersetCard.exists_mem_notMem_iff_ne u s).mp hu
  obtain ⟨j,rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem u a).mpr ha
  apply det_eq_zero_of_column_eq_zero j
  intro i
  rw [Matrix.of_apply]
  unfold B
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [single_apply,if_neg]
  exact fun e => ha' ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k,e.1⟩)

end Isolate

section Representation

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

theorem basic_coordinates : Coordinates (id : Square I → Square I) 1 := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_,fun i j => ⟨_,rfl⟩⟩
  · intro i j
    exact ⟨MvPolynomial.X (i,j),fun B => by rw [MvPolynomial.eval_X]; rfl⟩
  intro b B
  rw [pow_one]
  rfl

theorem exterior_coordinates (n : ℕ) : Coordinates (compound (I := I) n) n := by
  refine ⟨compound_one n,compound_mul n,?_,?_,isolate⟩
  · intro s t
    let p := powersetCard.ofFinEmbEquiv.symm s
    let q := powersetCard.ofFinEmbEquiv.symm t
    refine ⟨(Matrix.of fun i j => (MvPolynomial.X (p j,q i) : Poly I)).det,?_⟩
    intro B
    rw [RingHom.map_det,coefficient]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply,flat,p,q]
  intro b B
  ext s t
  rw [Matrix.smul_apply,smul_eq_mul,coefficient,coefficient]
  let p := powersetCard.ofFinEmbEquiv.symm s
  let q := powersetCard.ofFinEmbEquiv.symm t
  have he : (Matrix.of fun i j => (b • B) (p j) (q i)) =
      b • Matrix.of (fun i j => B (p j) (q i)) := rfl
  change (Matrix.of fun i j => (b • B) (p j) (q i)).det = _
  rw [he,det_smul,Fintype.card_fin]

end Representation

section Dense

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open LocalTest.Masked.Sensitivity
open Matrix
variable {d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
variable {A M : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Space d}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G (Space d)] [MeasurableSMul₂ G (Space d)] {L : A → G}
    [StandardBorelSpace G] [MeasurableMul₂ G]
    {g : G → Basis (Fin (d+1))} {T : Set A}
    {F : (ℕ → A) → Basis (Fin d)}
/-- Dense positive-determinant words are needed only for the
normalized linear part. All affine products remain unnormalized. -/
theorem affine_dense [NeZero d] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hmat : AEMeasurable (fun a => flat (linear (g (L a)).val)) p)
    (hd : s < cap → DenseSL (essential p (fun a => linear (g (L a)).val)))
    (hn : s < cap → ∀ x : Space d, ¬ ∀ᵐ a ∂p, L a • x = x)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis (Fin d)) (R : Space d → Basis (Fin d)),
      BorelFrame F ∧ (∀ᵐ w ∂iid p, F w = R (v w)) ∧
      ∀ᵐ w ∂iid p,
        Upper (((F w)⁻¹ : Basis _).val * linear (g (L (w 0))).val * (F (tailSeq 1 w)).val)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine affine hL hm hv he hs hc hi hg ht ha hr ?_ ?_ hn hz
  · intro h
    exact basic_coordinates.irred hmat (hd h)
  intro h k
  exact (exterior_coordinates k).irred hmat (hd h)

end Dense

section Flags

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open LocalTest.Masked.Sensitivity
open Matrix

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {u : Parameters}
    {g : G → Basis I} {T : Set A}
    {F : (ℕ → A) → Basis I} {R : Y → Basis I}
/-- Density may be checked before normalization or signs are chosen
for the individual projective letters. -/
theorem flag_dense [CompactSpace Y] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    {N : A → Square I} (hmat : AEMeasurable (flat ∘ N) p)
    (hd : s < cap → DenseSL (essential p N))
    (hn : ∀ᵐ a ∂p, ∃ b : ℝ, N a = b • (g (L a)).val)
    (hp : s < cap → ∃ R : Y → Basis I, BorelFrame R ∧
      (∀ P y, Upper (((R (P • y))⁻¹ : Basis _).val * (g P).val * (R y).val)) ∧
      (∀ r i j, Continuous fun y =>
        normal (R y) (initial r) i * normal (R y) (initial r) j) ∧
      ∀ x y : Y, (∀ r i j,
        normal (R x) (initial r) i * normal (R x) (initial r) j =
        normal (R y) (initial r) i * normal (R y) (initial r) j) → x = y) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine single_flag hL hm hv he hs hc hi hg ht hr ?_
  intro h
  obtain ⟨R,hR,hu,hr',hs'⟩ := hp h
  refine ⟨R,hR,fun i => ⟨?_,hr' i,?_⟩,hs'⟩
  · intro P y
    rw [Units.val_mul,Units.val_mul]
    exact (hu P y).preserve i
  intro V hv'
  have ha := exterior_coordinates (I := I) (level i)
  apply ha.irred hmat (hd h) V
  filter_upwards [hn,hv'] with a he' hi'
  obtain ⟨b,hb⟩ := he'
  intro x hx
  rw [hb,ha.homogeneous,smul_mulVec]
  exact V.smul_mem _ (hi' x hx)

end Flags

end LocalTest.Masked.Infinity
end
