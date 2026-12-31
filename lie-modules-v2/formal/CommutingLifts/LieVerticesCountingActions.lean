module
public import CommutingLifts.LieVerticesCountingCoordinates
public import CommutingLifts.LieVerticesCountingDimension

/-!
# Counting the genuine free actions by their images
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] {p b : ℕ}

def Free (X : Type) [MulAction G X] (f : Coordinates p b →* G) :=
  ∀ (u : Coordinates p b) (x : X), f u • x = x → u = 1

abbrev FreeHom (p b : ℕ) (G X : Type) [Group G] [MulAction G X] :=
  {f : Coordinates p b →* G // Free X f}

def actionCount (p b : ℕ) (G X : Type) [Group G] [MulAction G X] :=
  Nat.card (FreeHom p b G X)

theorem Free.injective [Nonempty X] {f : Coordinates p b →* G} (h : Free X f) :
    Function.Injective f := by
  intro u v hu
  obtain ⟨x⟩ := ‹Nonempty X›
  apply inv_mul_eq_one.mp
  apply h _ x
  rw [map_mul,map_inv,hu,inv_mul_cancel,one_smul]

theorem Free.supported {f : Coordinates p b →* G} (h : Free X f) :
    Supported f.range X p := by
  apply supported_iff.mpr
  constructor
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [← map_mul,← map_mul,mul_comm]
  · rintro _ ⟨u,rfl⟩
    rw [← map_pow,coordinates_exponent,map_one]
  · rintro _ ⟨u,rfl⟩ x hx
    rw [h u x hx,map_one]

theorem Free.level [Nonempty X] [hp : Fact p.Prime] {f : Coordinates p b →* G}
    (h : Free X f) : height p f.range = b := by
  have hc : Nat.card f.range = p^b :=
    (Nat.card_congr (MonoidHom.ofInjective h.injective).toEquiv.symm).trans
      (coordinates_card p b)
  change Nat.log p (Nat.card f.range) = _
  rw [hc, Nat.log_pow hp.out.one_lt]

def fromIso {R : Subgroup G} (hR : Supported R X p) (e : Coordinates p b ≃* R) :
    FreeHom p b G X :=
  ⟨R.subtype.comp e.toMonoidHom,fun u x h => e.injective
    ((hR.2.2 (e u) x h).trans (map_one e).symm)⟩

theorem fromIso_range {R : Subgroup G} (hR : Supported R X p)
    (e : Coordinates p b ≃* R) :
    (fromIso hR e).val.range = R := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact (e u).property
  · intro hg
    obtain ⟨u,hu⟩ := e.surjective ⟨g,hg⟩
    exact ⟨u, congrArg Subtype.val hu⟩

def imageEquiv [Nonempty X] {R : Subgroup G} (hR : Supported R X p) (b : ℕ) :
    (Coordinates p b ≃* R) ≃ {f : FreeHom p b G X // f.val.range = R} := by
  refine Equiv.ofBijective (fun e => ⟨fromIso hR e,fromIso_range hR e⟩) ⟨?_,?_⟩
  · intro e d he
    ext u
    exact congrArg (fun f : {f : FreeHom p b G X // f.val.range = R} =>
      f.val.val u) he
  · rintro ⟨⟨f,hf⟩,he⟩
    change f.range = R at he
    subst R
    exact ⟨MonoidHom.ofInjective hf.injective,Subtype.ext (Subtype.ext (MonoidHom.ext
      (fun _ => rfl)))⟩

variable [Fintype G] [Nonempty X] [hp : Fact p.Prime]

theorem free_count (p b : ℕ) [Fact p.Prime] (G X : Type) [Group G] [Fintype G]
    [MulAction G X] [Nonempty X] :
    actionCount p b G X = (stratum p G X b).card * (size p b * p^(b.choose 2)) := by
  let : Finite (FreeHom p b G X) :=
    Finite.of_injective (fun f : FreeHom p b G X => (f.val : Coordinates p b → G))
      (fun _ _ h => Subtype.ext (MonoidHom.ext (congrFun h)))
  let := Fintype.ofFinite (FreeHom p b G X)
  let r (f : FreeHom p b G X) := f.val.range
  have h : Set.MapsTo r ↑(univ : Finset (FreeHom p b G X)) ↑(stratum p G X b) :=
    fun f _ => mem_stratum.mpr ⟨f.property.supported,f.property.level⟩
  have hf (R : Subgroup G) (hR : R ∈ stratum p G X b) :
      (univ.filter (fun f : FreeHom p b G X => r f = R)).card =
        size p b * p^(b.choose 2) := by
    obtain ⟨hs,he⟩ := mem_stratum.mp hR
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (imageEquiv hs b).symm).trans (iso_count hs he)
  rw [actionCount, Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise h, sum_congr rfl hf, sum_const,smul_eq_mul]

/-- Formula (tail) for individual copies. The free action condition includes every letter. -/
theorem action_tail {n : ℕ} {ι : Type} [Fintype ι] {Q : ι → Subgroup G}
    (h : Copies p X Q (localSize p n)) (hs : ∀ i, Supported (Q i) X p) (b : ℕ) :
    tailDimension p Q b = actionCount p b G X * orbitFactor p n b := by
  rw [h.tail hs b,free_count,localSize]
  ac_rfl

end
end CommutingLifts.LieVertices.Counting
