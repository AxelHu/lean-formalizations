import Paired.Affine

/-! # Separating values and slopes on an invariant family -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Sylvester

variable {U V E : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

def sylvester (P : V →ₗ[ℝ] V) (Q : E →ₗ[ℝ] E) :
    (V →ₗ[ℝ] E) →ₗ[ℝ] (V →ₗ[ℝ] E) where
  toFun H := H.comp P - Q.comp H
  map_add' f g := by
    ext
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,map_add]
    abel
  map_smul' c f := by
    ext
    simp [smul_sub]

lemma sylvester_on_subspace (P : V →ₗ[ℝ] V) (Q : E →ₗ[ℝ] E)
    (R : U →ₗ[ℝ] U) (D : U →ₗ[ℝ] V)
    (hD : Function.Injective D) (h : ∀ u, D (R u) = P (D u))
    (hs : Function.Surjective (sylvester P Q)) :
    Function.Surjective (sylvester R Q) := by
  obtain ⟨J,hJ⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hD)
  intro K
  obtain ⟨H,hH⟩ := hs (K.comp J)
  use H.comp D
  ext u
  have hu : J (D u) = u := DFunLike.congr_fun hJ u
  change H (D (R u)) - Q (H (D u)) = K u
  rw [h]
  exact (DFunLike.congr_fun hH (D u)).trans (congrArg K hu)

/-- A linear observation cannot intertwine the two restricted actions. -/
theorem no_cross [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
    (P : V →ₗ[ℝ] V) (Q : E →ₗ[ℝ] E) (R : U →ₗ[ℝ] U)
    (D : U →ₗ[ℝ] V) (T : U →ₗ[ℝ] E)
    (hD : Function.Injective D)
    (h : ∀ u, D (R u) = P (D u))
    (hs : Function.Surjective (sylvester P Q))
    (ht : ∀ u, T (R u) = Q (T u)) :
    ∀ u, T u = 0 := by
  have hi := LinearMap.injective_iff_surjective.mpr (sylvester_on_subspace P Q R D hD h hs)
  have he : T = 0 := by
    apply hi
    rw [map_zero]
    ext u
    exact sub_eq_zero.mpr (ht u)
  simp [he]

end Sylvester

section Actions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def onSlopes (A B : Endo E) : Endo E →ₗ[ℝ] Endo E where
  toFun L := B.comp (L.comp A)
  map_add' L M := by ext; simp
  map_smul' c L := by ext; simp

def separated (A B : Endo E) := Function.Surjective (sylvester (onSlopes A B) B.toLinearMap)

def readAt (x : E) : Field E →ₗ[ℝ] E where
  toFun F := atPoint F x
  map_add' F G := by simp [atPoint]; abel
  map_smul' r F := by simp [atPoint,smul_add]

def onFields (A B : Endo E) (b : E) : Field E →ₗ[ℝ] Field E where
  toFun := pullField A B b
  map_add' F G := by
    apply fields_ext
    intro x
    rw [atPoint_pull]
    change B (readAt _ (F+G)) = readAt x (_+_)
    rw [map_add,map_add,map_add]
    exact congrArg₂ (· + ·) (atPoint_pull A B b F x).symm (atPoint_pull A B b G x).symm
  map_smul' r F := by
    apply fields_ext
    intro x
    rw [atPoint_pull]
    change B (readAt _ (r • F)) = readAt x (r • _)
    rw [map_smul,map_smul,map_smul]
    exact congrArg (r • ·) (atPoint_pull A B b F x).symm

variable {A B : Endo E}

lemma inverse_right [FiniteDimensional ℝ E] (h : ∀ x, A (B x) = x) : ∀ x, B (A x) = x := by
  have hs : Function.Surjective A.toLinearMap := fun y ↦ ⟨B y,h y⟩
  have hi := LinearMap.injective_iff_surjective.mpr hs
  exact fun x ↦ hi (h (A x))

lemma separated.center [FiniteDimensional ℝ E] (hs : separated A B)
    (h : ∀ x, A (B x) = x) (b : E) : ∃ c, A c+b = c := by
  let K : Endo E →ₗ[ℝ] E :=
    { toFun := fun L ↦ L (B b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let I : Endo E := ContinuousLinearMap.id ℝ E
  obtain ⟨T,hT⟩ := hs K
  have he : T (onSlopes A B I) - B (T I) = B b := DFunLike.congr_fun hT I
  have hid : onSlopes A B I = I := ContinuousLinearMap.ext (inverse_right h)
  rw [hid] at he
  have hh := congrArg A he
  rw [map_sub,h,h] at hh
  use -(T I)
  rw [map_neg,← hh]
  abel

end Actions

section Center

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Submodule ℝ (Field E)} {A B : Endo E} {b : E}

def constants (K : Submodule ℝ (Field E)) : Submodule ℝ E :=
  K.comap (LinearMap.inl ℝ E (Endo E))

def commonKernel (K : Submodule ℝ (Field E)) : Submodule ℝ E where
  carrier := {x | ∀ F ∈ K, F.2 x = 0}
  add_mem' hx hy F hF := by rw [map_add,hx F hF,hy F hF,add_zero]
  zero_mem' F _ := map_zero _
  smul_mem' c _ hx F hF := by rw [map_smul,hx F hF,smul_zero]

def stable (K : Submodule ℝ (Field E)) (A B : Endo E) (b : E) :=
  ∀ F ∈ K, pullField A B b F ∈ K

omit [FiniteDimensional ℝ E] in
lemma stable.constants_map (h : stable K A B b) : ∀ x ∈ constants K, B x ∈ constants K := by
  intro x hx
  change (B x,(0:Endo E)) ∈ K
  simpa [pullField,atPoint] using h (x,0) hx

omit [FiniteDimensional ℝ E] in
lemma stable.kernel_map (h : stable K A B b) (hin : ∀ y, A (B y) = y) :
    ∀ x ∈ commonKernel K, A x ∈ commonKernel K := by
  intro x hx F hF
  have he : B (F.2 (A x)) = 0 := hx _ (h F hF)
  rw [← hin (F.2 (A x)),he,map_zero]

lemma common_center (hk : constants K = ⊥) (h : stable K A B b)
    (hin : ∀ y, A (B y) = y) (hs : separated A B) :
    ∃ c : E, ∀ F ∈ K, atPoint F c = 0 := by
  obtain ⟨c,hc⟩ := hs.center hin b
  let R := (onFields A B b).restrict (show ∀ F ∈ K, onFields A B b F ∈ K from h)
  let D := (LinearMap.snd ℝ E (Endo E)).domRestrict K
  let T := (readAt c).domRestrict K
  have hD : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro F hF
    have he : F.val.2 = 0 := hF
    have h₀ : F.val.1 ∈ constants K := by
      change (F.val.1,(0:Endo E)) ∈ K
      rw [← he]
      exact F.property
    rw [hk,Submodule.mem_bot] at h₀
    exact Subtype.ext (Prod.ext h₀ he)
  have ht (F : K) : T (R F) = B (T F) := by
    change atPoint (pullField A B b F.val) c = B (atPoint F.val c)
    rw [atPoint_pull,hc]
  exact ⟨c,fun F hF ↦ no_cross (onSlopes A B) B.toLinearMap R D T hD
    (fun _ ↦ rfl) hs ht ⟨F,hF⟩⟩

end Center

section Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Type*} [MeasurableSpace W] {p : Measure W}
    {A B : W → Endo E} {b : W → E} {K : Submodule ℝ (Field E)}

def irreducible (p : Measure W) (A : W → Endo E) :=
  ∀ S : Submodule ℝ E, (∀ᵐ w ∂p, ∀ y ∈ S, A w y ∈ S) → S = ⊥ ∨ S = ⊤

lemma irreducible.inverse (hr : irreducible p A) (hl : ∀ w y, A w (B w y) = y) :
    irreducible p B := by
  intro S hS
  apply hr
  filter_upwards [hS] with w hw
  let f := (B w).toLinearMap.restrict (p := S) (q := S) hw
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hl w x.val,← hl w y.val]
    exact congrArg (A w) (congrArg Subtype.val h)
  intro y hy
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨y,hy⟩
  have he : B w x = y := congrArg Subtype.val hx
  rw [← he,hl]
  exact x.property

omit [FiniteDimensional ℝ E] in
lemma stable.next {a d : Endo E} {z : E} {c : E}
    (h : stable K a d z) (hin : ∀ x, a (d x) = x)
    (hc : ∀ F ∈ K, atPoint F c = 0) : a c + z - c ∈ commonKernel K := by
  intro F hF
  have he := hc _ (h F hF)
  rw [atPoint_pull] at he
  have hz : atPoint F (a c+z) = 0 := by rw [← hin (atPoint F _),he,map_zero]
  rw [map_sub]
  exact sub_eq_zero.mpr (add_left_cancel (hz.trans (hc F hF).symm))

/-- One separating product suffices, even if none of the generators separates. -/
theorem rigidity (hr : irreducible p A) (hl : ∀ w y, A w (B w y) = y)
    (hn : ∀ c, ¬∀ᵐ w ∂p, A w c+b w = c) (hk : constants K ≠ ⊤)
    (h : ∀ᵐ w ∂p, stable K (A w) (B w) (b w))
    (word : ∃ a d : Endo E, ∃ z : E, (∀ x, a (d x) = x) ∧ separated a d ∧ stable K a d z) :
    ∀ F ∈ K, F = 0 := by
  have h₀ := (hr.inverse hl (constants K) (h.mono fun _ he ↦ he.constants_map)).resolve_right hk
  obtain ⟨a,d,z,hin,hs,ht⟩ := word
  obtain ⟨c,hc⟩ := common_center h₀ ht hin hs
  have h₁ : commonKernel K = ⊤ := by
    apply (hr _ (h.mono fun w he ↦ he.kernel_map (hl w))).resolve_left
    intro hz
    apply hn c
    filter_upwards [h] with w hw
    have he := hw.next (hl w) hc
    rwa [hz,Submodule.mem_bot,sub_eq_zero] at he
  intro F hF
  have he : F.2 = 0 := ContinuousLinearMap.ext fun x ↦
    (Submodule.eq_top_iff'.mp h₁ x) F hF
  have hf := hc F hF
  rw [atPoint,he,ContinuousLinearMap.zero_apply,add_zero] at hf
  exact Prod.ext hf he

end Rigidity

end Paired
end
