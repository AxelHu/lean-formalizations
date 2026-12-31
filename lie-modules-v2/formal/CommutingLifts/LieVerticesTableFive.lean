module
public import CommutingLifts.LieVerticesColumnRecord

/-!
# Irreducible matrices in degree 5 and characteristic 5
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

namespace Tab5p5r5

def u : Entry :=
  ⟨[5], [0, 0, 0, 0, 0], 1, 0, [[0, 1, 2, 3, 0]]⟩

def generators : List (Mat (ZMod 5) 1) :=
  [!![1],
  !![1],
  !![1],
  !![1],
  !![1]]

def g (i : ℕ) : (Mat (ZMod 5) 1) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 1) :=
  ⟨!![0],
   !![0],
   !![0],
   !![0]⟩

def s : Seed (Mat (ZMod 5) 1) where
  tip :=
   ⟨!![1],
   !![1],
   !![1],
   !![1]⟩
  path :=
  []
  right := !![1]

theorem adjacent : coxeter (modular 5 1) 1 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 1) 1 5 g (columns (modular 5 1) 1 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 1) 1 0 (ds (modular 5 1) 1 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 1) 1 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 1) g (tables K 5 1) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r5

namespace Tab5p5r41

def u : Entry :=
  ⟨[4, 1], [0, 1, 0, 0, 0], 3, 0, []⟩

def generators : List (Mat (ZMod 5) 3) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![2, 1, 1; 1, 2, 1; 1, 1, 2],
  !![1, 0, 4; 0, 1, 4; 0, 0, 4],
  !![1, 0, 0; 0, 0, 1; 0, 1, 0],
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]]

def g (i : ℕ) : (Mat (ZMod 5) 3) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 3) :=
  ⟨!![0, 0, 0; 0, 0, 0; 0, 0, 0],
   !![0, 0, 0; 0, 0, 0; 0, 0, 0],
   !![0, 0, 0; 0, 0, 0; 0, 0, 0],
   !![0, 0, 0; 0, 0, 0; 0, 0, 0]⟩

def s : Seed (Mat (ZMod 5) 3) where
  tip :=
   ⟨!![4, 0, 0; 0, 0, 0; 0, 0, 0],
   !![1, 0, 0; 0, 0, 0; 0, 0, 0],
   !![4, 0, 0; 4, 0, 0; 4, 0, 0],
   !![1, 1, 1; 0, 0, 0; 0, 0, 0]⟩
  path :=
  [([([4], true), ([4], true), ([3], true), ([1], true)], [([3], false), ([2], false), ([1], true), ([4], true)]),
   ([([1], true), ([4], false), ([2], true), ([1], false)], [([4], false), ([4], true), ([2], true), ([4], false)])]
  right := !![1, 3, 1; 3, 2, 2; 2, 2, 1]

theorem adjacent : coxeter (modular 5 3) 3 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 3) 3 5 g (columns (modular 5 3) 3 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 3) 3 0 (ds (modular 5 3) 3 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 3) 3 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 3) g (tables K 5 3) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r41

namespace Tab5p5r32

def u : Entry :=
  ⟨[3, 2], [0, 1, 0, 1, 0], 5, 1, [[0, 1, 2, 0, 1]]⟩

def generators : List (Mat (ZMod 5) 5) :=
  [!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 4, 4, 0, 4, 0; 1, 0, 4, 0, 4],
  !![1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 4, 0, 0, 0, 1; 0, 1, 0, 0, 0; 1, 0, 1, 0, 0],
  !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 4, 4, 4],
  !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 4, 0, 0, 0, 1; 1, 0, 0, 1, 0]]

def g (i : ℕ) : (Mat (ZMod 5) 5) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 5) :=
  ⟨!![0, 0, 0, 4, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 4, 0, 0, 0, 0; 3, 0, 0, 0, 0],
   !![1, 0, 2, 3, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]⟩

def s : Seed (Mat (ZMod 5) 5) where
  tip :=
   ⟨!![0, 0, 0, 0, 4; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 4, 0, 0, 0, 0],
   !![1, 4, 3, 3, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]⟩
  path :=
  [([([1], true), ([3], true), ([2], true), ([2], false)], [([4], true), ([3], true), ([1], false), ([4], false)]),
   ([([1], true), ([4], false), ([3], true), ([3], true)], [([3], true), ([4], true), ([4], true), ([4], true)]),
   ([([1], true), ([4], false), ([2], true), ([1], false)], [([4], false), ([4], true), ([2], true), ([4], false)])]
  right := !![3, 4, 4, 4, 3; 1, 1, 0, 0, 2; 4, 1, 0, 3, 0; 3, 3, 2, 2, 1; 2, 0, 0, 1, 3]

theorem adjacent : coxeter (modular 5 5) 5 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 5) 5 5 g (columns (modular 5 5) 5 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 5) 5 1 (ds (modular 5 5) 5 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 5) 5 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 5) g (tables K 5 5) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r32

namespace Tab5p5r311

def u : Entry :=
  ⟨[3, 1, 1], [0, 1, 2, 0, 0], 3, 1, []⟩

def generators : List (Mat (ZMod 5) 3) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![3, 1, 4; 1, 3, 1; 4, 1, 3],
  !![1, 4, 1; 0, 4, 0; 0, 0, 4],
  !![0, 1, 0; 1, 0, 0; 0, 0, 4],
  !![4, 0, 0; 0, 0, 1; 0, 1, 0]]

def g (i : ℕ) : (Mat (ZMod 5) 3) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 3) :=
  ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0],
   !![1, 0, 0; 0, 0, 0; 0, 0, 0],
   !![1, 0, 0; 3, 0, 0; 2, 0, 0],
   !![1, 0, 2; 0, 0, 0; 0, 0, 0]⟩

def s : Seed (Mat (ZMod 5) 3) where
  tip :=
   ⟨!![0, 2, 0; 0, 0, 0; 0, 0, 0],
   !![0, 0, 0; 1, 0, 0; 0, 0, 0],
   !![0, 0, 0; 3, 0, 0; 3, 0, 0],
   !![0, 1, 1; 0, 0, 0; 0, 0, 0]⟩
  path :=
  [([([3, 2, 3, 3], false)], [([1, 2, 3, 2], false)]),
   ([([4], true), ([4], true), ([3], true), ([1], true)], [([3], false), ([2], false), ([1], true), ([4], true)])]
  right := !![1, 1, 0; 1, 2, 4; 3, 3, 4]

theorem adjacent : coxeter (modular 5 3) 3 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 3) 3 5 g (columns (modular 5 3) 3 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 3) 3 1 (ds (modular 5 3) 3 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 3) 3 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 3) g (tables K 5 3) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r311

namespace Tab5p5r221

def u : Entry :=
  ⟨[2, 2, 1], [0, 1, 2, 0, 1], 5, 1, []⟩

def generators : List (Mat (ZMod 5) 5) :=
  [!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 4, 0, 4, 0, 0; 0, 4, 0, 4, 0; 4, 1, 0, 0, 4],
  !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 4],
  !![1, 0, 0, 0, 0; 4, 4, 0, 0, 0; 4, 0, 4, 0, 0; 1, 0, 0, 0, 1; 4, 0, 0, 1, 0],
  !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 4]]

def g (i : ℕ) : (Mat (ZMod 5) 5) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 5) :=
  ⟨!![0, 0, 0, 2, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 3, 0, 0, 0, 0; 4, 0, 0, 0, 0],
   !![0, 1, 1, 1, 3; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]⟩

def s : Seed (Mat (ZMod 5) 5) where
  tip :=
   ⟨!![0, 0, 0, 0, 4; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
   !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 4, 0, 0, 0, 0],
   !![1, 4, 4, 1, 3; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]⟩
  path :=
  [([([4], false), ([3], true), ([1], false), ([3], true)], [([3], true), ([4], false), ([1], false), ([2], true)]),
   ([([1, 3, 2], false)], [([3, 1, 4], false)]),
   ([([4], true), ([4], true), ([3], true), ([1], true)], [([3], false), ([2], false), ([1], true), ([4], true)])]
  right := !![2, 2, 2, 3, 0; 3, 1, 3, 4, 2; 2, 0, 0, 3, 1; 4, 4, 4, 0, 2; 3, 4, 4, 0, 2]

theorem adjacent : coxeter (modular 5 5) 5 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 5) 5 5 g (columns (modular 5 5) 5 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 5) 5 1 (ds (modular 5 5) 5 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 5) 5 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 5) g (tables K 5 5) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r221

namespace Tab5p5r2111

def u : Entry :=
  ⟨[2, 1, 1, 1], [0, 1, 2, 3, 0], 1, 0, []⟩

def generators : List (Mat (ZMod 5) 1) :=
  [!![1],
  !![4],
  !![4],
  !![4],
  !![4]]

def g (i : ℕ) : (Mat (ZMod 5) 1) := generators[i]?.getD 0

def q : Factors (Mat (ZMod 5) 1) :=
  ⟨!![0],
   !![0],
   !![0],
   !![0]⟩

def s : Seed (Mat (ZMod 5) 1) where
  tip :=
   ⟨!![4],
   !![1],
   !![4],
   !![1]⟩
  path :=
  []
  right := !![4]

theorem adjacent : coxeter (modular 5 1) 1 5 g = true := by decide +kernel

theorem tip : s.test (modular 5 1) 1 5 g (columns (modular 5 1) 1 g u.profile 5) = true := by
  decide +kernel

theorem rk : q.test (modular 5 1) 1 0 (ds (modular 5 1) 1 g 4) = true := by
  decide +kernel

theorem zero : u.missing.all (absent (modular 5 1) 1 5 g) = true := by decide +kernel

theorem ok (K : Type) [Field K] [CharP K 5] : u.Correct K 5 :=
  certify K 5 u (modular 5 1) g (tables K 5 1) s q (by decide) (by decide +kernel) adjacent tip rk zero

end Tab5p5r2111

end Packed

end LieVertices

end
end CommutingLifts
