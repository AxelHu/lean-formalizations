import ProjectionOrbit

/-! A direct test for proximality and strong irreducibility in dimension
three. The second matrix only needs nonzero entries in the chosen
basis. No algebraic group input is needed for this test. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Jets

abbrev Pair := Bool → Point → Point

def action (A : Pair) : Path → Point → Point
  | [] => id
  | i :: w => A i ∘ action A w

/-- Pointwise convergence here is convergence of matrices since
the spaces are finite dimensional. The limit has rank exactly one. -/
def Proximal (A : Pair) :=
  ∃ (u : ℕ → Path) (r : ℕ → ℝ) (v : Point) (L : Point →L[ℝ] ℝ),
    v ≠ 0 ∧ L ≠ 0 ∧ ∀ x, Tendsto (fun n => r n • action A (u n) x) atTop (𝓝 (L x • v))

def wrapped (S : Set Plane) : Set Point := {x | ∃ U ∈ S, x ∈ U}

/-- Even forward invariance of such a finite union is impossible. -/
def StronglyIrreducible (A : Pair) :=
  ∀ S : Set Plane, S.Finite → (∀ U ∈ S, U ≠ ⊤) →
    (∀ i, MapsTo (A i) (wrapped S) (wrapped S)) → ∀ x ∈ wrapped S, x = 0

def Regular (A : Pair) := Proximal A ∧ StronglyIrreducible A

def Mixed (B : Point → Point) :=
  (∀ i, B ex i ≠ 0) ∧ (∀ i, B ey i ≠ 0) ∧ (∀ i, B ez i ≠ 0)

structure Simple (A : Pair) (a b c : ℝ) : Prop where
  ba : b < a
  cb : c < b
  pos : 0 < c
  diagonal : ∀ x, A false x = diag a b c 1 x
  mixed : Mixed (A true)

variable {A : Pair} {a b c : ℝ} {S : Set Plane}

theorem Simple.powers (h : Simple A a b c) (x : Point) (n : ℕ) :
    action A (List.replicate n false) x = diag a b c n x := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp [action,diag]
  | succ n ih =>
    rw [List.replicate_succ,action,Function.comp_apply,ih,h.diagonal]
    ext i
    fin_cases i <;> simp [diag,pow_succ] <;> ring

theorem Simple.proximal (h : Simple A a b c) : Proximal A := by
  let L : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have d : L ex = 1 := rfl
  have ne : L ≠ 0 := by
    intro eq
    rw [eq,ContinuousLinearMap.zero_apply] at d
    exact zero_ne_one d
  refine ⟨fun n => List.replicate n false,fun n => (a^n)⁻¹,ex,L,
    by intro e; rw [e,map_zero] at d; exact zero_ne_one d,ne,?_⟩
  intro x
  simp_rw [h.powers,by_axes]
  exact dominant _ _ _ ((h.pos.trans h.cb).trans h.ba)
    ((abs_of_pos (h.pos.trans h.cb)).trans_lt h.ba)
    ((abs_of_pos h.pos).trans_lt (h.cb.trans h.ba))

theorem infinite_visit (fin : S.Finite) {x : ℕ → Point} (h : ∀ n, x n ∈ wrapped S) :
    ∃ U ∈ S, ∃ᶠ n in atTop, x n ∈ U := by
  by_contra! no
  have late : ∀ᶠ n in atTop, ∀ U ∈ S, x n ∉ U := fin.eventually_all.mpr no
  obtain ⟨n,hn⟩ := late.exists
  obtain ⟨U,m,b⟩ := h n
  exact hn U m b

theorem Simple.axes (h : Simple A a b c) (fin : S.Finite)
    (inv : MapsTo (A false) (wrapped S) (wrapped S)) {x : Point} (hx : x ∈ wrapped S) :
    ∃ U ∈ S, (x 0 ≠ 0 → ex ∈ U) ∧ (x 1 ≠ 0 → ey ∈ U) ∧ (x 2 ≠ 0 → ez ∈ U) := by
  have inside (n : ℕ) : action A (List.replicate n false) x ∈ wrapped S := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [List.replicate_succ,action]
      exact inv ih
  simp_rw [h.powers] at inside
  obtain ⟨U,hu,freq⟩ := infinite_visit fin inside
  exact ⟨U,hu,orbit x h.ba h.cb h.pos freq⟩

theorem Simple.strong (h : Simple A a b c) : StronglyIrreducible A := by
  intro S fin proper inv x hx
  have impossible {y : Point} (hy : y ∈ wrapped S) (nz : ∀ i, y i ≠ 0) : False := by
    obtain ⟨U,hu,l,m,r⟩ := h.axes fin (inv false) hy
    exact proper _ hu (axes_top (l (nz 0)) (m (nz 1)) (r (nz 2)))
  obtain ⟨U,hu,l,m,r⟩ := h.axes fin (inv false) hx
  have a0 : x 0 = 0 := by
    by_contra ne
    exact impossible (inv true (show ex ∈ wrapped S from ⟨U,hu,l ne⟩)) h.mixed.1
  have a1 : x 1 = 0 := by
    by_contra ne
    exact impossible (inv true (show ey ∈ wrapped S from ⟨U,hu,m ne⟩)) h.mixed.2.1
  have a2 : x 2 = 0 := by
    by_contra ne
    exact impossible (inv true (show ez ∈ wrapped S from ⟨U,hu,r ne⟩)) h.mixed.2.2
  rw [expand x,a0,a1,a2]
  simp

theorem Simple.regular (h : Simple A a b c) : Regular A := ⟨h.proximal,h.strong⟩

end Critical.Cantor.Projection
end
