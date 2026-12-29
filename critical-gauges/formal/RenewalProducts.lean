import RenewalIndependent

/-! The entropy of fixed-length products. All equal maps receive one
mass, irrespective of how many paths lead to them. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (p : Measure A) [IsProbabilityMeasure p]

/-- Concatenating independent words gives the full product law. -/
theorem draw_append (m n : ℕ) :
    MeasurePreserving (fun z : List A × List A => z.1 ++ z.2)
      ((draw p m).prod (draw p n)) (draw p (m+n)) := by
  induction m with
  | zero =>
    have e : ∀ᵐ z ∂(draw p 0).prod (draw p n), z.1 = [] :=
      (measurePreserving_fst.quasiMeasurePreserving.ae (size_draw p 0)).mono fun _ h =>
        List.length_eq_zero_iff.mp h
    rw [Nat.zero_add]
    refine ⟨measurable_of_countable _,?_⟩
    exact (Measure.map_congr (e.mono fun z hz => show z.1 ++ z.2 = z.2 from by
      rw [hz,List.nil_append])).trans measurePreserving_snd.map_eq
  | succ m ih =>
    rw [Nat.succ_add]
    have left := (cons_map p m).prod (MeasurePreserving.id (draw p n))
    have right := (cons_map p (m+n)).comp (((MeasurePreserving.id p).prod ih).comp
      (measurePreserving_prodAssoc p (draw p m) (draw p n)))
    refine ⟨measurable_of_countable _,?_⟩
    rw [← left.map_eq,Measure.map_map (measurable_of_countable _) left.measurable]
    exact right.map_eq

omit [IsProbabilityMeasure p] in
theorem draw_map {I : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure I} [IsProbabilityMeasure μ] {g : A → I} (h : MeasurePreserving g p μ)
    (n : ℕ) : MeasurePreserving (List.map g) (draw p n) (draw μ n) := by
  induction n with
  | zero =>
    refine ⟨measurable_of_countable _,?_⟩
    simp [draw, Measure.map_dirac]
  | succ n ih =>
    have right := (cons_map μ n).comp (h.prod ih)
    have left := cons_map p n
    refine ⟨measurable_of_countable _,?_⟩
    rw [← left.map_eq,Measure.map_map (measurable_of_countable _) left.measurable]
    exact right.map_eq

/-- The law gives an explicit mass to each finite list. -/
def probability (w : List A) : ℝ := (draw p w.length).real {w}

theorem probability_cons (i : A) (w : List A) :
    probability p (i :: w) = p.real {i} * probability p w := by
  simp only [probability,Measure.real,draw_atom,weight,ENNReal.toReal_mul]

theorem probability_pos (pos : ∀ i, 0 < p.real {i}) (w : List A) :
    0 < probability p w := by
  induction w with
  | nil => simp [probability,Measure.real,draw]
  | cons i w ih => exact (probability_cons p i w).symm ▸ mul_pos (pos i) ih

/-- One-letter Shannon entropy in bits. -/
def letterH : ℝ := H p (identityReport A)

abbrev FiniteLetters := FiniteCost p (identityReport A)

/-- Equality in this predicate means equality of actual functions. -/
def readProduct (f : A → X → X) : Report (List A) (Positions f) := report f id

def FreeAtLengths (f : A → X → X) : Prop :=
  ∀ u v : List A, u.length = v.length → branch f u = branch f v → u = v

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem read_eq (f : A → X → X) (u v : List A) :
    readProduct f u = readProduct f v ↔ branch f u = branch f v := Subtype.ext_iff

omit [IsProbabilityMeasure p] [MeasurableSingletonClass A] in
theorem H_product (f : A → X → X) (n : ℕ) :
    H (draw p n) (readProduct f) = positionBits p f n := by
  unfold H positionBits
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have a : (readProduct f).fibre (readProduct f w) = {v | branch f v = branch f w} :=
    Set.ext fun v => read_eq f v w
  simp only [info,mass,a]

variable {p}

theorem draw_cost (cost : FiniteLetters p) (n : ℕ) :
    FiniteCost (draw p n) (identityReport (List A)) ∧
    H (draw p n) (identityReport (List A)) = n * letterH p := by
  induction n with
  | zero =>
    rw [draw]
    constructor
    · exact integrable_dirac (by finiteness)
    rw [H,integral_dirac]
    simp [info,mass,fibre,identityReport,point,Measure.real,bits]
  | succ n ih =>
    let R := identityReport (List A)
    let e := cons_map p n
    have a := both_cost cost ih.1
    have b := equivalent_cost (Y := R.pull e.measurable) a.1
      (ae_of_all _ fun x => ae_of_all _ fun y => by
        change (y.1,y.2) = (x.1,x.2) ↔ y.1 :: y.2 = x.1 :: x.2
        simp only [Prod.mk.injEq,List.cons.injEq])
    have c := (transfer e R).mp b.1
    refine ⟨c,?_⟩
    rw [← (pull_cost e c).2,b.2,a.2,ih.2,Nat.cast_succ,add_mul,one_mul,add_comm]
    rfl

theorem position_cost (cost : FiniteLetters p) (f : A → X → X) (n : ℕ) :
    FiniteCost (draw p n) (readProduct f) ∧ positionBits p f n ≤ n * letterH p := by
  have a := draw_cost cost n
  have b := finer (Y := readProduct f) a.1 (ae_of_all _ fun _ => ae_of_all _ fun _ e =>
    congrArg (readProduct f) e)
  rw [H_product,a.2] at b
  exact b

theorem free_entropy (cost : FiniteLetters p) {f : A → X → X} (free : FreeAtLengths f)
    (n : ℕ) : positionBits p f n = n * letterH p := by
  have a := draw_cost cost n
  have b := equivalent_cost (Y := readProduct f) a.1
    ((size_draw p n).mono fun x hx => (size_draw p n).mono fun y hy =>
      ⟨fun e => congrArg (readProduct f) e,fun e =>
        free y x (hy.trans hx.symm) ((read_eq _ _ _).mp e)⟩)
  rw [H_product,a.2] at b
  exact b.2

theorem product_subadditive (cost : FiniteLetters p) (f : A → X → X) :
    Subadditive (positionBits p f) := by
  intro m n
  let a := draw_append p m n
  let R := readProduct f
  have x := both_cost (position_cost cost f m).1 (position_cost cost f n).1
  have y := finer (Y := R.pull a.measurable) x.1 (ae_of_all _ fun u => ae_of_all _ fun v h => by
    have e : (R v.1,R v.2) = (R u.1,R u.2) := h
    apply (read_eq f (v.1 ++ v.2) (u.1 ++ u.2)).mpr
    funext z
    rw [branch_append,branch_append,(read_eq _ _ _).mp (Prod.mk.inj e).1,
      (read_eq _ _ _).mp (Prod.mk.inj e).2])
  have z := (pull_cost a (position_cost cost f (m+n)).1).2
  change H _ (R.pull a.measurable) = _ at z
  rw [z,x.2,H_product,H_product,H_product] at y
  exact y.2

theorem nonneg_bits (f : A → X → X) (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    0 ≤ positionBits p f n := by
  rw [← H_product]
  exact integral_nonneg (fun _ => bits_nn _ _ _)

theorem bounded_bits (p : Measure A) [IsProbabilityMeasure p] (f : A → X → X) :
    BddBelow (range fun n => positionBits p f n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (nonneg_bits f p n) (Nat.cast_nonneg _)

/-- Entropy rate of products of maps. -/
def rateBits (p : Measure A) [IsProbabilityMeasure p] (f : A → X → X) : ℝ :=
  sInf ((fun n : ℕ => positionBits p f n / n) '' Ici 1)

theorem rate_limit (cost : FiniteLetters p) (f : A → X → X) :
    Tendsto (fun n => positionBits p f n / n) atTop (𝓝 (rateBits p f)) := by
  have e := (product_subadditive cost f).tendsto_lim (bounded_bits p f)
  rwa [Subadditive.lim] at e

theorem rate_le (cost : FiniteLetters p) (f : A → X → X) :
    rateBits p f ≤ letterH p := by
  have e := (product_subadditive cost f).lim_le_div (bounded_bits p f) one_ne_zero
  rw [Subadditive.lim, Nat.cast_one, div_one] at e
  exact e.trans (by simpa only [Nat.cast_one,one_mul] using (position_cost cost f 1).2)

theorem free_rate (cost : FiniteLetters p) {f : A → X → X} (free : FreeAtLengths f) :
    rateBits p f = letterH p := by
  refine tendsto_nhds_unique (rate_limit cost f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [free_entropy cost free n, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Renewal
end
