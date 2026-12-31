import Masked.Products
import Masked.Cube

/-! # Signed lifts, the masked rate theorem and boundary recovery -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Represent

open Finset ExactA.Strict
open scoped Classical
namespace Scale

variable {X A M D I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {T : A → Matrix I I ℝ} {R : Matrix I I ℝ} {P : Finset X}
    {E F : Set A} {x : A} {b : Bundle A M D n} {w : Fin n → A}
    {z : X → (I × I) → ℝ}

/-- The sign is allowed to depend on the product. No multiplicative
section for projective classes is needed. -/
def Signed (T : A → Matrix I I ℝ) (R : Matrix I I ℝ)
    (E : Set A) (x : A) (r : Fin n → A) (P : Finset X) (z : X → (I × I) → ℝ) : Prop :=
  ∀ g ∈ P, ∃ w : Fin n → A, blank E x ∘ w = r ∧
    ((∀ i j, z g (i,j) = (R * position T w) i j) ∨
     (∀ i j, z g (i,j) = -((R * position T w) i j)))

theorem Signed.coordinate (hg : Signed T R E x b.2.1 P z) (hf : F.Finite) (hs : E ⊆ F)
    (hx : x ∈ E) {g : X} (hp : g ∈ P) (a : I × I) :
    Span (fun y : ↥(values T R F b (entries T hf.toFinset)) => y.val)
      (Fintype.card I ^ (n+1)) (z g a) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨w,hw,he⟩ := hg g hp
  have ht := entry T R hf hs hx hw i j
  rcases he with he|he
  · rw [he]; exact ht
  rw [he]; exact ht.neg

def degree (I : Type*) [Fintype I] (F : Set A) : ℕ :=
  Fintype.card I + 1 + Fintype.card (I × I) * F.ncard

omit [DecidableEq I] in
theorem height (I : Type*) [Fintype I] (F : Set A) (n : ℕ) :
    2 * Fintype.card I ^ (n+1) ≤ 2^(degree I F * (n+1)) := by
  change 2^1 * _ ≤ _
  have h : Fintype.card I ≤ 2^(Fintype.card I) := Nat.lt_two_pow_self.le
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h (n+1)))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold degree
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

omit [DecidableEq I] in
theorem entries_le (T : A → Matrix I I ℝ) (hf : F.Finite) :
    (entries T hf.toFinset).card ≤ degree I F := by
  apply card_image_le.trans
  rw [card_product,card_univ,← Set.ncard_eq_toFinset_card _ hf]
  unfold degree
  rw [Nat.mul_comm]
  exact Nat.le_add_left _ _

end Scale

end Represent

section Matrix

open Finset ExactA.Strict
open scoped Classical
namespace Scale

variable {X A M D I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    {T : A → Matrix I I ℝ} {R : Matrix I I ℝ} {P : Finset X}
    {E F : Set A} {x : A} {b : Bundle A M D n} {w : Fin n → A}
    {z : X → (I × I) → ℝ}


/-- The shell assumption follows from the signed matrix chart.
There are no bounds on individual entries or on denominators. -/
theorem Signed.capacity [Nonempty I] (hg : Signed T R E x b.2.1 P z)
    (h : Cube.Good P z) (hf : F.Finite) (hs : E ⊆ F) (hx : x ∈ E) :
    Capacity (Cube.box h) (degree I F) (Fintype.card (I × I)) n (exceptions F b) := by
  let V := entries T hf.toFinset
  refine ⟨values T R F b V,?_,?_⟩
  · apply (values_card _ _ _ _ _).trans
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (entries_le T hf))
  intro a ha c hc
  change Span _ _ (Cube.rho P z a c)
  rw [Cube.inside (show a ∈ P from ha) (show c ∈ P from hc)]
  obtain ⟨i,hi⟩ := Cube.maximum (z a) (z c)
  rw [hi]
  have ha' := hg.coordinate hf hs hx ha i
  have hc' := hg.coordinate hf hs hx hc i
  exact (ha'.sub hc').abs.mono (height I F n)

end Scale

end Matrix

section Read

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {t : A → A} {n k : ℕ} {d : (Fin n → A) → D}

open Scale
variable {E F : Set A} {x : A} {u : Parameters} {l c q : ℕ}

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}

/-- A matrix chart and tests on the real experiment. Both the
lift and the reference matrix can be local to the cell. -/
def Reading (I : Type*) [Fintype I] [DecidableEq I]
    (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set A) (x : A) (d : (Fin n → A) → D) (hv : Measurable v)
    (u : Parameters) (k l : ℕ) : Prop :=
  ∀ᵐ b ∂(iid p).map (evidence m (blank E x) d),
    ∀ P : Finset G, P.Nonempty → (∀ g ∈ P, Possible L E x d b g) →
      ∃ (T : A → Matrix I I ℝ) (R : Matrix I I ℝ) (z : G → (I × I) → ℝ),
        Signed T R E x b.2.1 P z ∧ Cube.Good P z ∧
        Tests (row p G hv k) P (fun g y => dist (z g) (z y)) u l

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [Nonempty D] [StandardBorelSpace D] [StandardBorelSpace Y] [Nonempty Y] [MeasurableInv G]
    [StandardBorelSpace G] [MeasurableMul₂ G] in
theorem Reading.chart (h : Reading I p L m E x d hv u k l)
    (hd : 4^Fintype.card (I × I) ≤ u.D) (hx : x ∈ E) (hf : F.Finite) (hs : E ⊆ F) :
    Chart p L m E x d hv u k l F (degree I F) (Fintype.card (I × I)) := by
  filter_upwards [h] with b hb
  intro P hp hposs
  obtain ⟨T,R,z,hz,hg,ht⟩ := hb P hp hposs
  refine ⟨Cube.box hg,rfl,hg.doubling hd,hz.capacity hg hf hs hx,?_⟩
  intro j g hgp i hi hi'
  obtain ⟨S,hS,h1,h2⟩ := ht j g hgp i hi hi'
  refine ⟨S,hS,?_,?_⟩
  · intro y hy
    change 2^j * Cube.rho P z g y ≤ 1/(2:ℝ)^i → _
    rw [Cube.inside hgp hy]
    exact h1 y hy
  intro y hy
  change _ ≤ 2^j * Cube.rho P z g y → 2^j * Cube.rho P z g y ≤ 1 → _
  rw [Cube.inside hgp hy]
  exact h2 y hy

end Read

section Main

open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}

structure MatrixData (I : Type*) [Fintype I] [DecidableEq I]
    (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set A) (x : A) (hv : Measurable v) (s : ℝ) (u : Parameters) : Prop where
  hit : u.b ≤ 1
  dimension : 4^Fintype.card (I × I) ≤ u.D
  data : ∀ l : ℕ → ℕ, Scale.Slow l → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (d : (Fin n → A) → ℕ), Coarse p m d v s δ k ∧
        Reading I p L m E x d hv u k (l n)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M] [Subsingleton M] [MeasurableInv G]
    [StandardBorelSpace G] [MeasurableMul₂ G] in
theorem MatrixData.codes (h : MatrixData I p L m E x hv s u) (hx : x ∈ E) :
    Codes p L m E x hv s u := by
  refine ⟨Scale.degree I,Fintype.card (I × I),?_⟩
  intro l hl δ hδ
  filter_upwards [h.data l hl δ hδ] with n hn
  intro F hf hs
  obtain ⟨k,d,hd,hr⟩ := hn
  exact ⟨k,d,hd,hr.chart h.dimension hx hf hs⟩

/-- Masked product theorem for signed matrix charts. The letter law
has countable support but may have infinite entropy. -/
theorem MatrixData.upper (h : MatrixData I p L m E x hv s u)
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hL : Measurable L) (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, walk_entropy p L (augment m (blank E x)) n ≤ n • ENNReal.ofReal (s+ε) :=
  (h.codes hx).upper hc hL hm hf hx he hi hs h.hit hε

/-- The local reduction for Volume A. No assumed tree estimate,
conditional law of the product, doubling property, shell estimate or
total information cost appears in the input. -/
theorem matrix_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (chart : A → X)
    (tests : s < cap → ∀ᵐ a ∂p, ∃ n,
      Gap p (record p hL hv.1 (measurable_takeWord n)) chart a)
    (codes : s < cap → (∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T) →
      ∀ E : Set A, E.Finite → E.Nonempty → (∀ a ∈ E, 0 < p {a}) →
        ∃ x ∈ E, ∃ u : Parameters, MatrixData I p L m E x hv.1 s u) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine of_codes hL hm hv he hs hc hi chart tests ?_
  intro hdef hcnt E hf hn hp
  obtain ⟨x,hx,u,h⟩ := codes hdef hcnt E hf hn hp
  exact ⟨x,hx,u,h.hit,h.codes hx⟩

end Main

end LocalTest.Masked
end
