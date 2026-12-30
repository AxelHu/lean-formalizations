import CommonInput

/-! Finite and deterministic kernels for the common-input paper.
The entropy convention in the Lean files is the natural logarithm.
The stationary formula, the height estimates and the examples remain
mathematical proofs in the paper. -/

#print FlatIncidence.Bin.entropy
#print FlatIncidence.Bin.mass
#print FlatIncidence.Bin.label

-- Greedy
#check CommonInput.Cover.schedule

-- CodeLength
#check CommonInput.Cover.label_bound
#print CommonInput.Cover.harmonic
#check CommonInput.Cover.harmonic_pos
#check CommonInput.Cover.harmonic_log
#check CommonInput.Cover.index_cost

-- PrivateCover
#check CommonInput.Cover.log_index
#check CommonInput.Cover.greedy_partition

-- Orthogonal
#check CommonInput.Visible.proj_self
#check CommonInput.Visible.proj_zero_iff
#check CommonInput.Visible.off_equal_iff
#check CommonInput.Visible.restrict_kernel
#check CommonInput.Visible.orthogonal_image
#check CommonInput.Visible.read_on_span
#check CommonInput.Visible.proj_move
#check CommonInput.Visible.erase_twice

-- TerminalFrame
#check CommonInput.Visible.frame_left
#check CommonInput.Visible.frame_on_range
#check CommonInput.Visible.frame_project
#check CommonInput.Visible.terminal_kernel

-- LiftedClass
#check CommonInput.Visible.push_agreement
#check CommonInput.Visible.descend_linear
#check CommonInput.Visible.descend_affine

-- Conservation
#print CommonInput.Rigid.test
#check CommonInput.Rigid.conserved
#check CommonInput.Rigid.test_of_close
#check CommonInput.Rigid.second_difference
#check CommonInput.Rigid.small_row

-- Gap
#check CommonInput.Rigid.lost_part
#check CommonInput.Rigid.gap
#check CommonInput.Rigid.same_space

-- Stack
#check CommonInput.Rigid.stack

-- Stabilize
#check CommonInput.Rigid.separated_limit
#print CommonInput.Rigid.Window
#check CommonInput.Rigid.eventual_kernel

-- CoarseTails
#check CommonInput.Information.regroup
#check CommonInput.Information.fiber_tail
#check CommonInput.Information.coarse_high
#check CommonInput.Information.coarse_low
