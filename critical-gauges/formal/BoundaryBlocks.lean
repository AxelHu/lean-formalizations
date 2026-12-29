import BranchMass

/-! Depletion of mass close to the boundary. All estimates are at the
original measure, including for sources with dependent consecutive letters. -/

noncomputable section
namespace Critical.Cantor.Tree
open MeasureTheory Quad

def band (K : Set Point) (g : Point → ℝ) (t : ℝ) :=
  {x : Point | ∃ y ∈ frontier (g '' K), |y-g x| ≤ t}

variable {K : Set Point} {g : Point → ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]
variable {N : ℕ} {a d R : ℝ}

theorem interior (Y : Set ℝ) {y z b : ℝ} (hz : z ∈ frontier Y)
    (h : ∀ u : ℝ, |u-y| ≤ b → u ∈ Y) : b ≤ |z-y| := by
  by_contra! p
  have m : Set.Ioo (y-b) (y+b) ⊆ Y := by
    rintro t ⟨l,r⟩
    apply h
    rw [abs_le]
    constructor <;> linarith
  have v : z ∈ Set.Ioo (y-b) (y+b) := by
    constructor <;> linarith [abs_lt.mp p]
  exact hz.2 (interior_maximal m isOpen_Ioo v)

theorem missing (k : Attractor K) (h : Family K g N d)
    (p : 0 < d) (u : d < 1) (s : 0 < R) (b : Width K g R) (w : List Bool)
    {T : ℕ} (late : w.length+1 < T) :
    ∃ v : List Bool, v.length ≤ N ∧
      cyl K (w++v) ∩ band K g (d^T * R) = ∅ := by
  obtain ⟨v,len,_,thick⟩ := h w false _ (mul_pos (pow_pos p _) s) (h.width k p s b w)
  refine ⟨v,len,Set.eq_empty_of_forall_notMem ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,small⟩
  have inside : ∀ z, |z-g (word (w++v) x)| ≤ d*(d^w.length*R) → z ∈ g '' K := by
    intro z hz
    rw [append] at hz
    obtain ⟨q,⟨t,ht,rfl⟩,eq⟩ := thick x hx z hz
    exact ⟨_,k.in_word w (k.in_left ht),eq⟩
  have a := (interior _ hy inside).trans small
  rw [← mul_assoc,← pow_succ'] at a
  exact (not_le.mpr (mul_lt_mul_of_pos_right (pow_right_strictAnti₀ p u late) s)) a

theorem decay (k : Attractor K) (h : Family K g N d) (p : 0 < d) (u : d < 1)
    (step : 0 < N) (s : 0 < R) (b : Width K g R)
    (src : Balanced K μ a) (ap : 0 < a) (au : a < 1) (T n : ℕ)
    (w : List Bool) (sz : w.length + (N+1)*n ≤ T) :
    μ.real (cyl K w ∩ band K g (d^T*R)) ≤ (1-a^N)^n * μ.real (cyl K w) := by
  induction n generalizing w with
  | zero =>
    rw [pow_zero,one_mul]
    exact measureReal_mono Set.inter_subset_left
  | succ n ih =>
    rw [Nat.mul_succ] at sz
    obtain ⟨v,l,skip⟩ := missing k h p u s b w (T := T) (by omega)
    have cap := save (μ := μ) k _ (C := (1-a^N)^n) w v skip
      (fun t ht => ih (w++t) (by rw [List.length_append]; omega))
    have free : a^N * μ.real (cyl K w) ≤ μ.real (cyl K (w++v)) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ap.le au.le l)
        measureReal_nonneg).trans (src.path ap.le w v)
    have pos : 0 ≤ 1-a^N := sub_nonneg.mpr (pow_le_one₀ ap.le au.le)
    refine cap.trans ?_
    rw [pow_succ,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg pos n)
    linarith only [free]

theorem cover (k : Attractor K) (src : Balanced K μ a) (E : Set Point) :
    μ.real E ≤ μ.real (K ∩ E) := by
  have z : μ.real Kᶜ = 0 := by
    have eq := measureReal_add_measureReal_compl (μ := μ)
      (s := K) k.compact.measurableSet
    rw [src.total,probReal_univ] at eq
    linarith
  have sub : E ⊆ (K ∩ E) ∪ Kᶜ := by
    intro x hx
    by_cases mem : x ∈ K
    · exact Or.inl ⟨mem,hx⟩
    · exact Or.inr mem
  exact (measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [z,add_zero]))

theorem geometric (k : Attractor K) (h : Family K g N d) (p : 0 < d) (u : d < 1)
    (step : 0 < N) (s : 0 < R) (b : Width K g R)
    (src : Balanced K μ a) (ap : 0 < a) (au : a < 1) (n : ℕ) :
    μ.real (band K g ((d^(N+1))^n*R)) ≤ (1-a^N)^n := by
  rw [← pow_mul]
  have q := decay k h p u step s b src ap au ((N+1)*n) n [] (by simp)
  rw [root,src.total,mul_one] at q
  exact (cover k src _).trans q

end Critical.Cantor.Tree
