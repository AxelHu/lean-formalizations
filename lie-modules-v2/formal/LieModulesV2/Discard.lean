import CommutingLifts.LieVerticesIntegralBase

/-!
# Contracting the flags that miss all complements

The antichain assumption identifies the quotient with a sum indexed
by complements. The contraction only needs the dichotomy of meeting
a complement or avoiding all of them. Use one layer for all hits.
-/

namespace LieModulesV2.Discard
open CommutingLifts LieVertices Flags Flags.Integral
open Flags.Integral.Split
open scoped Classical

noncomputable section

variable {D : Type} [Lattice D] {l z r : D}
    (hl : l ≤ z) (hr : z ≤ r)

def meets (z : D) (x : Chain l r) : Prop :=
  ∃ y : Complement l z r, hits y x

private def hit (z : D) (_ : Unit) (x : Chain l r) := meets z x

private theorem single {i j : Unit} {x : Chain l r} (_ : hit z i x) (_ : hit z j x) :
    i = j := Subsingleton.elim _ _

private theorem upward {i : Unit} {x y : Chain l r} (hx : hit z i x)
    (h : x.val ⊆ y.val) : hit z i y := by
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,h hc⟩

private theorem empty_of_miss {x : Chain l r} (h : Layer.Miss (hit z) x) :
    EmptyPart l z r x :=
  fun hx => h ⟨(),hx⟩

variable [Fintype D]

private def misses (hl : l ≤ z) (hr : z ≤ r) : Layer (Layer.Miss (hit (l := l) (r := r) z)) where
  key x h := (Gap.voidLayer hl hr).key x (empty_of_miss h)
  point x h := (Gap.voidLayer hl hr).point x (empty_of_miss h)
  mono x y hx hy := (Gap.voidLayer hl hr).mono x y (empty_of_miss hx) (empty_of_miss hy)
  same x y hx hy := (Gap.voidLayer hl hr).same x y (empty_of_miss hx) (empty_of_miss hy)
  toggle x hx i he := by
    obtain ⟨y,hy,t,k,p⟩ := (Gap.voidLayer hl hr).toggle x (empty_of_miss hx) i he
    exact ⟨y,fun ⟨_,m⟩ => hy m,t,k,p⟩

private def keep (z : D) (i : Unit) : Layer (hit (l := l) (r := r) z i) where
  key x _ := x.val.card
  point _ _ := none
  mono _ _ _ _ := Finset.card_le_card
  same _ _ _ _ h e := ⟨rfl,fun _ => Subtype.ext (Finset.eq_of_subset_of_card_le h e.ge)⟩
  toggle _ _ _ h := by contradiction

def rule (hl : l ≤ z) (hr : z ≤ r) : Rule l r :=
  Layer.glue (hit := hit z) single upward (misses hl hr) (keep z)

theorem pivot {x : Chain l r} (h : EmptyPart l z r x) :
    (rule hl hr).point x =
      some (Gap.pivot z (Gap.leftEnd hl hr x h) (Gap.rightEnd hl hr x h)) := by
  have hm : Layer.Miss (hit z) x := fun ⟨_,m⟩ => h m
  exact Layer.point_miss (hit := hit z) single upward (misses hl hr) (keep z) hm

theorem retained (x : Chain l r) : (rule hl hr).point x = none ↔ meets z x := by
  by_cases h : meets z x
  · have h' : hit z () x := h
    exact iff_of_true (Layer.point_hit (hit := hit z) single upward (misses hl hr)
      (keep z) h') h
  rw [pivot hl hr (show EmptyPart l z r x from h)]
  simp [h]

theorem closed : ClosedUp (rule hl hr) := by
  intro i j hi hij
  apply (retained hl hr j).2
  obtain ⟨c,hc⟩ := (retained hl hr i).1 hi
  exact ⟨c,hij hc⟩

/-- The quotient keeps one coordinate per flag that contains at least one
complement, even if it contains several. -/
theorem retainedListing :
    Listing (rule hl hr) (fun x : {x : Chain l r // meets z x} => x.val) where
  inj := Subtype.val_injective
  covered x := by
    rw [retained]
    exact ⟨fun ⟨i,e⟩ => e ▸ i.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  up := closed hl hr

variable (R : Type) [CommRing R]

/-- The contraction, with a homotopy that takes values in the discarded flags. -/
theorem contracts (x : Chain l r → R) (hx : ∀ i, meets z i → x i = 0) :
    (∀ i, meets z i → homotopy R (rule hl hr) x i = 0) ∧
    d R l r (homotopy R (rule hl hr) x) + homotopy R (rule hl hr) (d R l r x) = x := by
  refine ⟨fun i h => High.vanishes R _ (homotopy_high R _ x) i
    ((retained hl hr i).2 h), ?_⟩
  exact contraction R _ (closed hl hr) fun i h => hx i ((retained hl hr i).1 h)

variable (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)

include gz in
theorem point_move (x : Chain l r) :
    (rule hl hr).point (relabel g gl gr x) = Option.map g ((rule hl hr).point x) := by
  by_cases h : meets z x
  · rw [(retained hl hr x).2 h,(retained hl hr _).2 ((has g gl gz gr x).2 h)]
    rfl
  have k := mt (has g gl gz gr x).mp h
  obtain ⟨hb,ha⟩ := (gap g gl gz gr (Gap.valid hl hr h)).unique (Gap.valid hl hr k)
  rw [pivot hl hr h,pivot hl hr k,← hb,← ha,Option.map_some]
  simp only [Gap.pivot,map_sup,map_inf,gz]

include gz in
theorem equivariant (x : Chain l r → R) :
    homotopy R (rule hl hr) (x ∘ relabel g gl gr) =
      homotopy R (rule hl hr) x ∘ relabel g gl gr := by
  have low (i : Chain l r) (hi : (rule hl hr).Upper i) :
      (rule hl hr).Upper (relabel g gl gr i) := by
    obtain ⟨j,hj,hn⟩ := hi
    exact ⟨g j,by rw [point_move hl hr g gl gz gr,hj]; rfl,mt (mem g gl gr i j).mp hn⟩
  have h := homotopy_high R (rule hl hr) x
  apply identify
  · apply high_of_zero
    · intro i hi
      apply High.vanishes R _ h
      rw [point_move hl hr g gl gz gr,hi]
      rfl
    funext i
    exact congrFun (High.lows_zero R _ h) ⟨_,low i.val i.property⟩
  intro i hi
  rw [boundary_move]
  exact congrFun (clear R (rule hl hr) x) ⟨_,low i hi⟩

include gz in
theorem projection_move (x : Chain l r → R) :
    reduce R l r (rule hl hr) (x ∘ relabel g gl gr) =
      reduce R l r (rule hl hr) x ∘ relabel g gl gr := by
  rw [reduce_apply,reduce_apply,equivariant hl hr R g gl gz gr,boundary_move,
    boundary_move,equivariant hl hr R g gl gz gr]
  rfl

theorem specialize {S : Type} [CommRing S] (φ : R →+* S) (x : Chain l r → R) :
    homotopy S (rule hl hr) (φ ∘ x) = φ ∘ homotopy R (rule hl hr) x :=
  homotopy_base (rule hl hr) φ x

end
end LieModulesV2.Discard
