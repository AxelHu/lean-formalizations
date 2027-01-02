module
public import PrefixChoice.TradeResidual

/-!
# Recovery of arbitrary integer difference equalities from word frequencies
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {T D : Board U} {s t z : ℤ} {a b w : RouteWord U}

variable {P Q : Finset ℤ}

theorem pair_components (hp : Closed T P) (hq : Closed D Q) (h : agrees T D P Q) :
    ∃ f g, Copies T D P Q f g ∧ Copies D T Q P g f := by
  suffices hh : ∀ k : ℕ, #P ≤ k → ∃ f g, Copies T D P Q f g ∧ Copies D T Q P g f from
    hh _ le_rfl
  intro k
  induction k generalizing P Q with
  | zero =>
    intro h0
    have he := h.cards hp.inside hq.inside
    have hu : P = ∅ := card_eq_zero.mp (by omega)
    have hv : Q = ∅ := card_eq_zero.mp (by omega)
    subst P Q
    refine ⟨id,id,?_,?_⟩ <;> constructor <;> simp
  | succ k ih =>
    intro hn
    by_cases hb : P.Nonempty
    · obtain ⟨x,hx⟩ := hb
      obtain ⟨y,hy,he⟩ := matched hp.inside hq.inside h hx
      have ha := hp.component hx
      have hb' := hq.component hy
      have hsize : #(P \ island T x) ≤ k := by
        rw [card_sdiff_of_subset ha]
        have hpos : 0 < #(island T x) := card_pos.mpr ⟨x,belongs (hp.inside hx)⟩
        omega
      obtain ⟨u,v,h₁,h₂⟩ := ih (hp.diff (stays T x)) (hq.diff (stays D y))
        (h.diff he.component ha hb') hsize
      exact ⟨_,_,combine (stays _ _) hp hb' he.copy h₁,
        combine (stays _ _) hq ha he.reverse.copy h₂⟩
    exact ih hp hq h (by rw [not_nonempty_iff_eq_empty.mp hb,card_empty]; omega)

theorem Copies.edge {f g : ℤ → ℤ} (h : Copies T D T.places D.places f g)
    {i j : ℤ} (hi : i ∈ T.places) (hj : j ∈ T.places) (x y : U)
    (he : T.digit x - i = T.digit y - j) : D.digit x - f i = D.digit y - f j := by
  have h0 : i + jump T (x,y) = j := by
    change i + (T.digit y - T.digit x) = j
    omega
  have hc : can T i [(x,y)] := ⟨hi,by rw [empty,h0]; exact hj⟩
  have he' := h.go i hi _ hc
  change f (i + jump T (x,y)) = f i + (D.digit y - D.digit x) at he'
  rw [h0] at he'
  omega

/-- The digit alphabets have already been aligned. Equal path
frequencies recover a *single* relabelling of the second input,
simultaneously identifying all equalities of integer outputs. -/
theorem reconstruct (h : ∀ w, freq T T.places w = freq D D.places w) :
    ∃ e : ↥T.places ≃ ↥D.places, ∀ x y : U, ∀ i j : ↥T.places,
      T.digit x - i.val = T.digit y - j.val ↔
      D.digit x - (e i).val = D.digit y - (e j).val := by
  obtain ⟨f,g,hf,hg⟩ := pair_components (everything _) (everything _) h
  let e : ↥T.places ≃ ↥D.places :=
    ⟨fun i => ⟨_,hf.maps _ i.property⟩,fun j => ⟨_,hg.maps _ j.property⟩,
      fun i => Subtype.ext (hf.undo _ i.property),fun j => Subtype.ext (hg.undo _ j.property)⟩
  refine ⟨e,fun x y i j => ⟨hf.edge i.property j.property x y,fun h0 => ?_⟩⟩
  have he := hg.edge (hf.maps _ i.property) (hf.maps _ j.property) x y h0
  rwa [hf.undo _ i.property,hf.undo _ j.property] at he

end Route

end PrefixChoice.Trade
