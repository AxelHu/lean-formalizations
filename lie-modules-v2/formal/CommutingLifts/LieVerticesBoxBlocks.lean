module
public import CommutingLifts.LieVerticesBoxTotal
public import CommutingLifts.LieVerticesHomologyTransport

/-!
# Mixed direct sums and changes of labels in fixed complexes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix
namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : X → ℤ} {u : Y → ℤ} {n m : ℤ} {d : Matrix X X K} {e : Matrix Y Y K}

def blocks (d : Matrix X X K) (e : Matrix Y Y K) := fromBlocks d 0 0 e

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem blocks_step (hd : Step w d) (he : Step u e) :
    Step (Sum.elim w u) (blocks d e) := by
  rintro (i|i) (j|j) h
  · exact hd i j h
  · rfl
  · rfl
  · exact he i j h

omit [DecidableEq X] [DecidableEq Y] in
theorem blocks_mul (b : Matrix X X K) (c : Matrix Y Y K) (b' : Matrix X X K) (c' : Matrix Y Y K) :
    blocks b c * blocks b' c' = blocks (b*b') (c*c') := by
  simp only [blocks,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem blocks_add (b : Matrix X X K) (c : Matrix Y Y K) (b' : Matrix X X K) (c' : Matrix Y Y K) :
    blocks b c + blocks b' c' = blocks (b+b') (c+c') := by
  simp only [blocks,fromBlocks_add,add_zero]

omit [DecidableEq X] [DecidableEq Y] in
theorem blocks_square (sq : d*d = 0) (sq' : e*e = 0) : blocks d e * blocks d e = 0 := by
  rw [blocks_mul,sq,sq',blocks,fromBlocks_zero]

theorem together (hd : Step w d) (sd : d*d = 0) (cd : Concentrated w d n)
    (he : Step u e) (se : e*e = 0) (ce : Concentrated u e n) :
    Concentrated (Sum.elim w u) (blocks d e) n := by
  obtain ⟨b,h,a,hh,_⟩ := normalized hd sd cd
  obtain ⟨c,k,z,hk,_⟩ := normalized he se ce
  apply Pin.concentrated (b := blocks b c)
  constructor
  · rw [blocks_mul,a.closed,z.closed,blocks,fromBlocks_zero]
  · rw [blocks_mul,a.kills,z.kills,blocks,fromBlocks_zero]
  · exact ⟨blocks h k,by rw [blocks_mul,blocks_mul,blocks_add,blocks_add,hh,hk,blocks,
      fromBlocks_one]⟩
  · rintro (i|i) (j|j) hn
    · exact a.layer i j hn
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact z.layer i j hn

theorem shift (k : ℤ) (hc : Concentrated w d n) :
    Concentrated (fun i => w i + k) d (n+k) := by
  constructor
  · intro v hv
    obtain ⟨x,hx,hb,he⟩ := hc.1 v hv
    exact ⟨x,hx,fun i hi => hb i (lt_of_add_lt_add_right hi),he⟩
  · intro v hv hb
    refine hc.2 v hv fun i hi => hb i ?_
    change n+k-1 < w i + k
    omega

theorem relabel (f : X ≃ Y) (eq : ∀ i j, e (f i) (f j) = d i j)
    (hw : ∀ i, u (f i) = w i) (hc : Concentrated w d n) :
    Concentrated u e n := by
  have ranges (v : X → K) (hv : v ∈ LinearMap.range (lin d)) :
      Move.forward K f v ∈ LinearMap.range (lin e) := by
    obtain ⟨x,rfl⟩ := hv
    exact ⟨Move.forward K f x,Move.intertwine f eq x⟩
  constructor
  · intro v hv
    obtain ⟨x,rfl⟩ := (Move.forward K f).surjective v
    have hxx : lin d x = 0 := (Move.forward K f).injective
      ((Move.intertwine f eq x).symm.trans (hv.trans (map_zero _).symm))
    obtain ⟨z,hz,hb,hx⟩ := hc.1 x hxx
    refine ⟨Move.forward K f z,(Move.intertwine f eq z).trans
      ((congrArg (Move.forward K f) hz).trans (map_zero _)),?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := f.surjective i
      rw [Move.at_image,hw]
      exact hb j
    · rw [← map_sub]
      exact ranges _ hx
  · intro v hv hb
    obtain ⟨x,rfl⟩ := (Move.forward K f).surjective v
    have hxx : lin d x = 0 := (Move.forward K f).injective
      ((Move.intertwine f eq x).symm.trans (hv.trans (map_zero _).symm))
    refine ranges _ (hc.2 x hxx ?_)
    intro i hi
    exact (Move.at_image f x i).symm.trans (hb (f i) (by rw [hw]; exact hi))

end Box

end LieVertices

end
end CommutingLifts
