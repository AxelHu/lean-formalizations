import SpecialPairs

/-! Elementary matrices generate the derived group of the real SL.
No restriction on the parity of the dimension is needed. -/
noncomputable section
open Set Matrix
namespace Critical.Shuffle
variable {n : Type*} [Fintype n] [DecidableEq n]

def InDerived (A : Matrix n n ℝ) :=
  ∃ g : SLg n, g ∈ commutator (SLg n) ∧ g.val = A

theorem InDerived.one : InDerived (1 : Matrix n n ℝ) := ⟨1,Subgroup.one_mem _,rfl⟩

theorem InDerived.mul {A B : Matrix n n ℝ} (a : InDerived A) (b : InDerived B) :
    InDerived (A*B) := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨h,hh,rfl⟩ := b
  exact ⟨g*h,Subgroup.mul_mem _ hg hh,rfl⟩

theorem InDerived.det {A : Matrix n n ℝ} (a : InDerived A) : A.det = 1 := by
  obtain ⟨g,_,rfl⟩ := a
  exact g.property

theorem elementary {i j : n} (h : i ≠ j) (x : ℝ) :
    InDerived (transvection i j x) := ⟨_,shear_mem i j h x,rfl⟩

theorem pair_scale {i j : n} (h : i ≠ j) {x : ℝ} (hx : x ≠ 0) :
    InDerived (diagonal (pivot i j x)) := by
  rw [pivot_shears i j h hx]
  exact (elementary h _).mul ((elementary h.symm _).mul
    ((elementary h _).mul (elementary h.symm _)))

theorem elementary_list (L : List (TransvectionStruct n ℝ)) :
    InDerived (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => exact .one
  | cons t l ih => exact (elementary t.hij t.c).mul ih

theorem product_of_diagonals (f : n → n → ℝ) (s : Finset n)
    (h : ∀ i ∈ s, InDerived (diagonal (f i))) :
    InDerived (diagonal (fun k => ∏ i ∈ s, f i k)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (InDerived.one (n := n))
  | @insert i s hi ih =>
    have p := (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [diagonal_mul_diagonal] at p
    simpa only [Finset.prod_insert hi,Pi.mul_def] using p

theorem determinant_one (f : n → ℝ) (det : (diagonal f).det = 1) :
    InDerived (diagonal f) := by
  rw [det_diagonal] at det
  cases isEmpty_or_nonempty n with
  | inl h => simpa only [Subsingleton.elim (diagonal f) (1 : Matrix n n ℝ)] using
      (InDerived.one (n := n))
  | inr h =>
    obtain ⟨j⟩ := h
    have nonzero (i : n) : f i ≠ 0 := by
      intro e
      exact one_ne_zero (det.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) e))
    let s := Finset.univ.erase j
    have eq : f = fun k => ∏ i ∈ s, pivot i j (f i) k := by
      funext k
      by_cases hk : k = j
      · subst k
        have inv : (∏ i ∈ s, pivot i j (f i) j) = (∏ i ∈ s, f i)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          apply Finset.prod_congr rfl
          intro i hi
          have hij := (Finset.mem_erase.mp hi).1
          simp [pivot,hij.symm]
        rw [inv]
        apply eq_inv_of_mul_eq_one_left
        exact (Finset.mul_prod_erase _ f (Finset.mem_univ j)).trans det
      · rw [Finset.prod_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)]
        · simp [pivot]
        · intro i _ ne
          simp [pivot,hk,ne.symm]
    rw [eq]
    exact product_of_diagonals (fun i => pivot i j (f i)) s
      fun i hi => pair_scale (Finset.mem_erase.mp hi).1 (nonzero i)

theorem sl_perfect (n : Type*) [Fintype n] [DecidableEq n] :
    Group.IsPerfect (SLg n) := by
  apply Group.IsPerfect.mk
  apply top_unique
  intro g _
  obtain ⟨L,R,f,eq⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hd := g.property
  rw [eq,det_mul,det_mul,(elementary_list L).det,(elementary_list R).det,one_mul,mul_one] at hd
  have ig : InDerived g.val := by
    rw [eq]
    exact ((elementary_list L).mul (determinant_one f hd)).mul (elementary_list R)
  obtain ⟨q,hq,eqg⟩ := ig
  exact (Subtype.ext eqg : q = g) ▸ hq

/-- The exchanged block pairs fill SL × SL in the real Zariski topology. -/
theorem shuffled_SL {s : Set (SLg n)} (dense : DenseIn entries s)
    (h : Submonoid (SLg n × SLg n))
    (diag : ∀ u ∈ s, (u,u) ∈ h)
    (swap : ∀ u ∈ s, ∀ v ∈ s, (u*v,v*u) ∈ h) :
    DenseIn (pair (entries (n := n))) (h : Set (SLg n × SLg n)) := by
  letI := sl_perfect n
  exact pair_dense sl_translates dense h diag swap

end Critical.Shuffle
