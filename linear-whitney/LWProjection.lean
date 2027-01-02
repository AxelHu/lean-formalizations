import LWWholeLine

/-!
Restriction and algebraic factorization on the test space. The flat retraction
criteria for ordered matrices.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section CoreSpace

open scoped ContDiff

lemma smooth_at {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    ContDiffAt ℝ j f x := by
  apply hf.contDiffAt.of_le
  exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)

variable (m : ℕ → Weight)

def space : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Core m f}
  zero_mem' := by
    refine ⟨contDiff_const,?_⟩
    intro k R b _ hb
    refine ⟨1,zero_lt_one,?_⟩
    intro j x _
    have hm := (m k).M_pos j
    change |iteratedDeriv j (fun _ => (0:ℝ)) x| ≤ _
    rw [iteratedDeriv_const,ite_self,abs_zero]
    positivity
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_⟩
    intro k R b hR hb
    obtain ⟨B,hB,hu⟩ := hf.2 k R b hR hb
    obtain ⟨C,hC,hv⟩ := hg.2 k R b hR hb
    refine ⟨B+C,add_pos hB hC,?_⟩
    intro j x hx
    rw [iteratedDeriv_add (smooth_at hf.1 j x) (smooth_at hg.1 j x)]
    apply (abs_add_le _ _).trans
    apply (add_le_add (hu j x hx) (hv j x hx)).trans_eq
    ring
  smul_mem' := by
    intro t f hf
    refine ⟨contDiff_const.mul hf.1,?_⟩
    intro k R b hR hb
    obtain ⟨B,hB,hu⟩ := hf.2 k R b hR hb
    refine ⟨(|t|+1)*B,by positivity,?_⟩
    intro j x hx
    have hm := (m k).M_pos j
    change |iteratedDeriv j (fun y => t*f y) x| ≤ _
    rw [iteratedDeriv_const_mul t (smooth_at hf.1 j x),abs_mul]
    apply (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hu j x hx)
      (abs_nonneg _) (by positivity : 0 ≤ |t|+1)).trans_eq
    ring

lemma member_smooth (f : space m) : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.property.1

def inputJet : space m →ₗ[ℝ] (ℕ → ℝ) where
  toFun f := jet f
  map_add' f g := funext fun j =>
    iteratedDeriv_add (smooth_at (member_smooth m f) j 0) (smooth_at (member_smooth m g) j 0)
  map_smul' t f := funext fun j =>
    iteratedDeriv_const_mul t (smooth_at (member_smooth m f) j 0)

/-- A linear choice on the image endowed with the quotient estimates.
Here it is expressed on functions. Equality on two representatives
amounts to killing a flat input. -/
structure Choice where
  op : space m →ₗ[ℝ] (ℝ → ℝ)
  smooth : ∀ f, ContDiff ℝ ∞ (op f)
  keeps : ∀ f, jet (op f) = inputJet m f
  kills : ∀ f, inputJet m f = 0 → op f = 0

end CoreSpace

section Factor

/-- Algebraic passage to the image. This argument does not assume
surjectivity or a topological complement to the kernel. -/
lemma algebraic_factor {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (J : X →ₗ[ℝ] Y) (A : X →ₗ[ℝ] Z)
    (hf : ∀ x, J x = 0 → A x = 0) :
    ∃ G : Y →ₗ[ℝ] Z, ∀ x, G (J x) = A x := by
  obtain ⟨R,hR⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  obtain ⟨G,hG⟩ := (A.comp R).exists_extend
  refine ⟨G,?_⟩
  intro x
  have hx : J (R (J.rangeRestrict x)) = J x := by
    have h := DFunLike.congr_fun hR (J.rangeRestrict x)
    exact congrArg Subtype.val h
  have he : A (R (J.rangeRestrict x)) = A x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hf _ (by rw [map_sub,hx,sub_self])
  exact (DFunLike.congr_fun hG (J.rangeRestrict x)).trans he

namespace Choice
variable {m : ℕ → Weight} (Q : Choice m)

def rows : space m →ₗ[ℝ] (ℕ → ℝ → ℝ) where
  toFun f j := iteratedDeriv j (Q.op f)
  map_add' := by
    intro f g
    funext j x
    simp only [map_add,Pi.add_apply]
    exact iteratedDeriv_add (smooth_at (Q.smooth f) j x) (smooth_at (Q.smooth g) j x)
  map_smul' := by
    intro t f
    funext j x
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    exact iteratedDeriv_const_mul t (smooth_at (Q.smooth f) j x)

lemma factor :
    ∃ T : Response m, ∀ f : space m, T.T (inputJet m f) = Q.rows f := by
  have hzero (f : space m) (h : inputJet m f = 0) : Q.rows f = 0 := by
    funext j x
    change iteratedDeriv j (Q.op f) x = 0
    rw [Q.kills f h]
    change iteratedDeriv j (fun _ => (0:ℝ)) x = 0
    rw [iteratedDeriv_const,ite_self]
  obtain ⟨P,hP⟩ := algebraic_factor (inputJet m) Q.rows hzero
  refine ⟨⟨P,?_,?_⟩,hP⟩
  · intro f hf
    change Tower (P (inputJet m ⟨f,hf⟩)) 1
    rw [hP]
    exact fun j x _ => smooth_derivative (Q.smooth ⟨f,hf⟩) j x
  · intro f hf j
    change P (inputJet m ⟨f,hf⟩) j 0 = _
    rw [hP]
    exact congrFun (Q.keeps ⟨f,hf⟩) j

end Choice

end Factor

section Quotient

namespace Choice
variable {m : ℕ → Weight} {Q : Choice m} {u v : Weight} {a b : ℝ}

/-- Only one output half interval is involved. The input radius may
depend on the pair of steps. -/
def test (Q : Choice m) (v u : Weight) (b a : ℝ) : Prop :=
  0 < b ∧ 0 < a ∧ ∃ R B : ℝ, 0 < R ∧ 0 < B ∧
    ∀ f : space m, ∀ C : ℝ, 0 < C → Window v f R b C →
      ∀ j x, x ∈ Icc (0:ℝ) 1 → |iteratedDeriv j (Q.op f) x| ≤ B*C*a^j*u.M j

def forward (Q : Choice m) :=
  ∀ i b, 0 < b → ∃ j a, Q.test (m i) (m j) b a

def backward (Q : Choice m) :=
  ∀ j a, 0 < a → ∃ i b, Q.test (m i) (m j) b a

theorem to_channel {T : Response m} (he : ∀ f : space m, T.T (inputJet m f) = Q.rows f)
    (ht : Q.test v u b a) : Nonempty (Channel T v u b a) := by
  obtain ⟨hb,ha,R,B,hR,hB,h⟩ := ht
  refine ⟨hb,ha,R,B,hR,hB,?_⟩
  intro f hf C hC hw
  change Bounds u (T.T (inputJet m ⟨f,hf⟩)) 1 (B*C) a
  rw [he]
  exact h ⟨f,hf⟩ C hC hw

theorem forward.operator (hq : Q.forward) (hm : Increasing m) : MatrixR m := by
  obtain ⟨T,hT⟩ := Q.factor
  apply Response.forward.operator (T := T) _ hm
  intro i b hb
  obtain ⟨j,a,h⟩ := hq i b hb
  exact ⟨j,a,to_channel hT h⟩

theorem backward.operator (hq : Q.backward) (hm : Decreasing m) : MatrixB m := by
  obtain ⟨T,hT⟩ := Q.factor
  apply Response.backward.operator (T := T) _ hm
  intro j a ha
  obtain ⟨i,b,h⟩ := hq j a ha
  exact ⟨i,b,to_channel hT h⟩

end Choice

end Quotient

section Restriction

variable {m : ℕ → Weight} {S : Submodule ℝ (ℕ → ℝ)} {E : S →ₗ[ℝ] (ℝ → ℝ)}
  {i k : ℕ} {L C h : ℝ}

lemma window_origin {v : Weight} {f : ℝ → ℝ} {R F : ℝ}
    (hR : 0 < R) (hf : Window v f R L F) : JetBound v.M (jet f) L F :=
  fun j => hf j 0 (by simpa using hR.le)

/-- A single step already suffices to define the restriction everywhere
on the small space. Other steps then give the required bounds. -/
theorem restrict_operator (hL : 0 < L) (hs : Step (m i).M (m k) E L C h) :
    ∃ Q : Choice m, ∀ f : space m, ∃ hf : inputJet m f ∈ S,
      Q.op f = E ⟨inputJet m f,hf⟩ := by
  have ht (f : space m) : ∃ hf : inputJet m f ∈ S,
      Realizes (inputJet m f) (E ⟨inputJet m f,hf⟩) := by
    obtain ⟨B,hB,hb⟩ := f.property.2 i 1 L zero_lt_one hL
    obtain ⟨hf,he,_⟩ := hs _ B hB (window_origin zero_lt_one hb)
    exact ⟨hf,he⟩
  choose hj he using ht
  let J := (inputJet m).codRestrict S hj
  have hz (f : space m) (hf : inputJet m f = 0) : (E.comp J) f = 0 := by
    have ho : J f = 0 := Subtype.ext hf
    rw [LinearMap.comp_apply,ho,map_zero]
  exact ⟨⟨E.comp J,fun f => (he f).1,fun f => funext (he f).2,hz⟩,fun f => ⟨hj f,rfl⟩⟩

theorem restriction_estimate {Q : Choice m}
    (he : ∀ f : space m, ∃ hf : inputJet m f ∈ S, Q.op f = E ⟨inputJet m f,hf⟩)
    (hL : 0 < L) (hC : 0 < C) (hh : 0 < h) (hs : Step (m i).M (m k) E L C h) :
    Q.test (m i) (m k) L h := by
  refine ⟨hL,hh,1,C,zero_lt_one,hC,?_⟩
  intro f F hF hw j x _
  obtain ⟨_,hf⟩ := he f
  rw [hf]
  obtain ⟨_,_,hb⟩ := hs _ F hF (window_origin zero_lt_one hw)
  exact hb j x

theorem MatrixR.choice (h : MatrixR m) : ∃ Q : Choice m, Q.forward := by
  obtain ⟨_,E,ht⟩ := h
  obtain ⟨_,_,_,_,_,hs⟩ := ht 0 1 zero_lt_one
  obtain ⟨Q,he⟩ := restrict_operator zero_lt_one hs
  refine ⟨Q,?_⟩
  intro j a ha
  obtain ⟨l,b,_,hb,hC,hu⟩ := ht j a ha
  exact ⟨l,b,restriction_estimate he ha hC hb hu⟩

theorem MatrixB.choice (h : MatrixB m) : ∃ Q : Choice m, Q.backward := by
  obtain ⟨_,E,ht⟩ := h
  obtain ⟨_,_,_,hL,_,hs⟩ := ht 0 1 zero_lt_one
  obtain ⟨Q,he⟩ := restrict_operator hL hs
  refine ⟨Q,?_⟩
  intro j a ha
  obtain ⟨l,b,_,hb,hC,hu⟩ := ht j a ha
  exact ⟨l,b,restriction_estimate he hb hC ha hu⟩

end Restriction

section Complement

open scoped ContDiff

variable {m : ℕ → Weight}

/-- A map from core functions to smooth flat functions, identical on
flat core functions. This includes restrictions of projections on any
larger function space. -/
structure FlatRetraction (m : ℕ → Weight) where
  op : space m →ₗ[ℝ] (ℝ → ℝ)
  smooth : ∀ f, ContDiff ℝ ∞ (op f)
  flat : ∀ f, jet (op f) = 0
  fixes : ∀ f, inputJet m f = 0 → op f = f

def complement (A : space m →ₗ[ℝ] (ℝ → ℝ)) := (space m).subtype - A

lemma complement_jet {A : space m →ₗ[ℝ] (ℝ → ℝ)}
    (hs : ∀ f, ContDiff ℝ ∞ (A f)) (f : space m) :
    jet (complement A f) = inputJet m f - jet (A f) := by
  funext j
  exact iteratedDeriv_sub (smooth_at (member_smooth m f) j 0) (smooth_at (hs f) j 0)

def FlatRetraction.choice (P : FlatRetraction m) : Choice m where
  op := complement P.op
  smooth f := (member_smooth m f).sub (P.smooth f)
  keeps f := by rw [complement_jet P.smooth,P.flat,sub_zero]
  kills f hf := sub_eq_zero.mpr (P.fixes f hf).symm

def Choice.retraction (Q : Choice m) : FlatRetraction m where
  op := complement Q.op
  smooth f := (member_smooth m f).sub (Q.smooth f)
  flat f := by rw [complement_jet Q.smooth,Q.keeps,sub_self]
  fixes f hf := by
    change (f : ℝ → ℝ) - Q.op f = _
    rw [Q.kills f hf,sub_zero]

def LocalTest (A : space m →ₗ[ℝ] (ℝ → ℝ)) (v u : Weight) (b a : ℝ) : Prop :=
  0 < b ∧ 0 < a ∧ ∃ R B : ℝ, 0 < R ∧ 0 < B ∧
    ∀ f : space m, ∀ C : ℝ, 0 < C → Window v f R b C →
      ∀ j x, x ∈ Icc (0:ℝ) 1 → |iteratedDeriv j (A f) x| ≤ B*C*a^j*u.M j

theorem LocalTest.subtract {A : space m →ₗ[ℝ] (ℝ → ℝ)}
    {u v u' v' : Weight} {a b a' b' : ℝ} (hs : ∀ f, ContDiff ℝ ∞ (A f))
    (ht : LocalTest A v u b a)
    (hv : ∀ j, v'.M j ≤ v.M j) (hu : ∀ j, u.M j ≤ u'.M j)
    (hvu : ∀ j, v'.M j ≤ u'.M j)
    (hp : 0 < b') (hb : b' ≤ b) (ha : a ≤ a') (he : b' ≤ a') :
    LocalTest (complement A) v' u' b' a' := by
  obtain ⟨hb',ha',R,B,hR,hB,h⟩ := ht
  have hq := ha'.trans_le ha
  refine ⟨hp,hq,max R 1,1+B,hR.trans_le (le_max_left _ _),by positivity,?_⟩
  intro f C hC hw j x hx
  have h1 : Window v f R b C := by
    intro l y hy
    have hm := v'.M_pos l
    apply (hw l y (hy.trans (le_max_left _ _))).trans
    gcongr
    exact hv l
  have h2 := hw j x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_right _ _))
  change |iteratedDeriv j ((f : ℝ → ℝ)-A f) x| ≤ _
  rw [iteratedDeriv_sub (smooth_at (member_smooth m f) j x) (smooth_at (hs f) j x)]
  apply (abs_sub _ _).trans
  have h3 := h f C hC h1 j x hx
  rw [add_mul,one_mul,add_mul,add_mul]
  apply add_le_add
  · have hm := v'.M_pos j
    apply h2.trans
    gcongr
    exact hvu j
  · have hn := u.M_pos j
    apply h3.trans
    gcongr
    exact hu j

end Complement

section Retraction

open scoped ContDiff

variable {m : ℕ → Weight}

def Forward (A : space m →ₗ[ℝ] (ℝ → ℝ)) :=
  ∀ i b, 0 < b → ∃ j a, LocalTest A (m i) (m j) b a

def Backward (A : space m →ₗ[ℝ] (ℝ → ℝ)) :=
  ∀ j a, 0 < a → ∃ i b, LocalTest A (m i) (m j) b a

theorem Forward.flip {A : space m →ₗ[ℝ] (ℝ → ℝ)} (h : Forward A)
    (hs : ∀ f, ContDiff ℝ ∞ (A f)) (hm : Increasing m) : Forward (complement A) := by
  intro i b hb
  obtain ⟨j,a,ht⟩ := h i b hb
  exact ⟨max i j,max b a,LocalTest.subtract hs ht (fun _ => le_rfl)
    (hm (le_max_right _ _)) (hm (le_max_left _ _)) hb le_rfl (le_max_right _ _)
      (le_max_left _ _)⟩

theorem Backward.flip {A : space m →ₗ[ℝ] (ℝ → ℝ)} (h : Backward A)
    (hs : ∀ f, ContDiff ℝ ∞ (A f)) (hm : Decreasing m) : Backward (complement A) := by
  intro j a ha
  obtain ⟨i,b,ht⟩ := h j a ha
  exact ⟨max i j,min b a,LocalTest.subtract hs ht (hm (le_max_left _ _))
    (fun _ => le_rfl) (hm (le_max_right _ _)) (lt_min ht.1 ha) (min_le_left _ _)
      le_rfl (min_le_right _ _)⟩

/-- Flat retraction on the core, with the Roumieu order of estimates on
a single half interval, is equivalent to linear extension of all jets
on the whole real line with the ordered matrix estimates. -/
theorem flat_roumieu (hm : Increasing m) :
    (∃ P : FlatRetraction m, Forward P.op) ↔ MatrixR m := by
  constructor
  · rintro ⟨P,hP⟩
    exact Choice.forward.operator (Q := P.choice) (hP.flip P.smooth hm) hm
  · intro h
    obtain ⟨Q,hQ⟩ := h.choice
    exact ⟨Q.retraction,Forward.flip (A := Q.op) hQ Q.smooth hm⟩

/-- The analogous criterion with the Beurling order of quantifiers. -/
theorem flat_beurling (hm : Decreasing m) :
    (∃ P : FlatRetraction m, Backward P.op) ↔ MatrixB m := by
  constructor
  · rintro ⟨P,hP⟩
    exact Choice.backward.operator (Q := P.choice) (hP.flip P.smooth hm) hm
  · intro h
    obtain ⟨Q,hQ⟩ := h.choice
    exact ⟨Q.retraction,Backward.flip (A := Q.op) hQ Q.smooth hm⟩

end Retraction

end MixedWhitney.Linear
