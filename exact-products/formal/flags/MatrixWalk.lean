import StrictDepth

/-!
Every finite path whose entries carry at least the assigned depths gains
a uniform margin as soon as it has two charged steps. A path with one
upward edge has a separate bound. Both assertions permit free edges in
an arbitrary number of places, including at either endpoint.
-/

noncomputable section
namespace FlagRecovery.Hidden.Window

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {F : Hidden ι} (W : Window F)

/-- The natural number counts nonfree factors in a path monomial. -/
inductive Walk : ι → ι → ℕ → ℝ → Prop where
  | nil (x) : Walk x x 0 0
  | free {x y z n t} : F.H x y → Walk y z n t → Walk x z n t
  | step {x y z n a t} : ¬ F.H x y → W.depth x y ≤ a →
      Walk y z n t → Walk x z (n+1) (a+t)

variable {W} {x y z : ι} {n : ℕ} {t : ℝ}

theorem Walk.cost (p : W.Walk x z n t) : W.depth x z ≤ t := by
  induction p with
  | nil x => rw [W.free_depth (F.refl x)]
  | free xy _ ih => exact (W.extend xy (F.refl _)).trans ih
  | step _ ax _ ih => exact (W.triangle _ _ _).trans (add_le_add ax ih)

theorem Walk.positive (p : W.Walk x z n t) (hn : 0 < n) : W.gain ≤ t := by
  induction p with
  | nil => omega
  | free _ _ ih => exact ih hn
  | @step x y z n a t xy ax rest _ =>
    have h := (W.lower xy).trans ax
    have u := mul_nonneg W.sp (F.price_nonneg x y)
    have v := (W.nonneg y z).trans rest.cost
    linarith only [h,u,v]

/-- This includes paths which visit an index more than once. -/
theorem Walk.many (p : W.Walk x z n t) (hn : 2 ≤ n) :
    W.depth x z + W.gain ≤ t := by
  induction p with
  | nil => omega
  | free xy _ ih => exact le_trans (add_le_add (W.extend xy (F.refl _)) le_rfl) (ih hn)
  | @step x y z n a t xy ax rest _ =>
    by_cases yz : F.H y z
    · exact add_le_add ((W.extend (F.refl x) yz).trans ax) (rest.positive (by omega))
    · exact (W.strict xy yz).trans (add_le_add ax rest.cost)

theorem Walk.zero (p : W.Walk x z n t) (hn : n = 0) : F.H x z ∧ t = 0 := by
  induction p with
  | nil x => exact ⟨F.refl x, rfl⟩
  | free xy _ ih =>
    obtain ⟨yz,eq⟩ := ih hn
    exact ⟨F.trans xy yz, eq⟩
  | step => omega

theorem Walk.one (p : W.Walk x z n t) (hn : n = 1) :
    ∃ i j, F.H x i ∧ F.H j z ∧ ¬F.H i j ∧ W.depth i j ≤ t := by
  induction p with
  | nil => omega
  | free xy _ ih =>
    obtain ⟨i,j,l,r,h,bd⟩ := ih hn
    exact ⟨i,j,F.trans xy l,r,h,bd⟩
  | @step x y z n a t xy ax rest _ =>
    obtain ⟨yz,eq⟩ := rest.zero (by omega)
    exact ⟨x,y,F.refl x,yz,xy,by simpa [eq] using ax⟩

/-- A single distinguished step extended on both sides either stays
marked, or also enjoys the strict margin. -/
theorem sole {i j : ι} (p : F.H x i) (q : F.H j z)
    (mark : W.marked i j) (ht : W.depth i j ≤ t) :
    W.marked x z ∨ W.depth x z + W.gain ≤ t := by
  have smaller := (F.extend p q).trans_eq mark.2.2
  rcases smaller.eq_or_lt with eq | lt
  · exact Or.inl ⟨F.trans p mark.1, F.trans mark.2.1 q, eq⟩
  · right
    rw [W.marked_depth mark] at ht
    exact (add_le_add ((W.cap x z).trans (W.separate x z lt)) le_rfl).trans ht

/-- A path with a charged edge and without the margin must be a
single step between two free factors. -/
theorem only_one (p : W.Walk x z n t) (hn : 0 < n)
    (cheap : t < W.depth x z + W.gain) :
    n = 1 ∧ ∃ i j, F.H x i ∧ F.H j z ∧ ¬ F.H i j ∧
      W.depth i j ≤ t ∧ t < W.depth i j + W.gain ∧
      (W.marked i j → W.marked x z) := by
  have one : n = 1 := by
    have h : ¬ 2 ≤ n := fun h => (not_le.mpr cheap) (p.many h)
    omega
  obtain ⟨i,j,l,r,h,c⟩ := p.one one
  refine ⟨one,i,j,l,r,h,c,cheap.trans_le (add_le_add (W.extend l r) le_rfl),?_⟩
  exact fun mark => (sole l r mark c).resolve_right (not_le.mpr cheap)

end FlagRecovery.Hidden.Window
