module
public import CommutingLifts.LieVerticesCountingRows

/-!
# Numerical Sylow rows in degrees eight, nine and sixteen
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

/-- Columns are the number of subgroups, number of copies, and single-copy dimension. -/
theorem degree_eight :
    primeRow 2 3 3 = (2,1,336) ∧
    primeRow 2 3 2 = (18,1,96) ∧
    primeRow 2 3 1 = (17,6,64) ∧
    primeRow 2 3 0 = (1,33,128) ∧
    primeCount 2 3 1 * orbitFactor 2 8 1 = 816 := by
  decide

theorem degree_nine :
    primeRow 3 2 2 = (3,1,144) ∧
    primeRow 3 2 1 = (13,6,54) ∧
    primeRow 3 2 0 = (1,492,81) ∧
    primeCount 3 2 1 * orbitFactor 3 9 1 = 468 := by
  decide

theorem degree_sixteen :
    primeCount 2 4 1 = 417 ∧
    primeRow 2 4 4 = (32,1,2048*315) ∧
    primeRow 2 4 3 = (1248,12,4096*21) ∧
    primeRow 2 4 2 = (3032,216,8192*3) ∧
    primeRow 2 4 1 = (417,15993,16384) ∧
    primeRow 2 4 0 = (1,39898845,32768) ∧
    primeCount 2 4 1 * orbitFactor 2 16 1 = 269015040 := by
  decide

end
end CommutingLifts.LieVertices.Counting
