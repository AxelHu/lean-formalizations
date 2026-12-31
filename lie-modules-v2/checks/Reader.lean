import CommutingLifts
import DotLie39
import LieModulesV2

/- Read the statements and the axioms in the compiled environment.
   Use #print on the following short definitions to see what the
   existential conclusions and predicates actually require. -/
#print CommutingLifts.LieVertices.Actual.Parts
#print CommutingLifts.LieVertices.Labels.Named
#print CommutingLifts.LieVertices.Green.Concludes
#print CommutingLifts.LieVertices.Green.Answer
#print CommutingLifts.LieVertices.Green.Outcome
#print CommutingLifts.LieVertices.Green.Once
#print LieModulesV2.Directional
#print DotLie39.nonprojectiveIsoSetoid
#print DotLie39.SmithFaithfulSix.rawRowMove
#print DotLie39.SmithFaithfulSix.rawRowProduct
#print DotLie39.SmithFaithfulSix.sixDiagonal

/- The ideal, the short proof and its scalar law. -/
#check CommutingLifts.LieVertices.Multilinear.identify
#print axioms CommutingLifts.LieVertices.Multilinear.identify
#check CommutingLifts.LieVertices.Multilinear.equivariant
#print axioms CommutingLifts.LieVertices.Multilinear.equivariant
#check CommutingLifts.LieVertices.Actual.sixteen_comparison
#print axioms CommutingLifts.LieVertices.Actual.sixteen_comparison
#check LieModulesV2.sixteen_algebra
#print axioms LieModulesV2.sixteen_algebra
#check CommutingLifts.LieVertices.Actual.sixteen_splits
#print axioms CommutingLifts.LieVertices.Actual.sixteen_splits
#check CommutingLifts.LieVertices.Word.Frame.extract_kernel
#print axioms CommutingLifts.LieVertices.Word.Frame.extract_kernel
#check CommutingLifts.LieVertices.Word.Frame.extract_onto
#print axioms CommutingLifts.LieVertices.Word.Frame.extract_onto
#check CommutingLifts.LieVertices.Word.Frame.doubles
#print axioms CommutingLifts.LieVertices.Word.Frame.doubles

/- Local algebras and simultaneous comparison. -/
#check CommutingLifts.LieVertices.Actual.exists_parts
#print axioms CommutingLifts.LieVertices.Actual.exists_parts
#check CommutingLifts.LieVertices.Actual.Model.iso_iff
#print axioms CommutingLifts.LieVertices.Actual.Model.iso_iff
#check CommutingLifts.LieVertices.LocalBasis.termwise_result
#print axioms CommutingLifts.LieVertices.LocalBasis.termwise_result
#check CommutingLifts.LieVertices.FlagAction.permuted_end
#print axioms CommutingLifts.LieVertices.FlagAction.permuted_end
#check CommutingLifts.LieVertices.Joint.mixed
#print axioms CommutingLifts.LieVertices.Joint.mixed
#check CommutingLifts.LieVertices.Support.maximal
#print axioms CommutingLifts.LieVertices.Support.maximal

/- The catalogue, normalizer and translation source. -/
#check CommutingLifts.LieVertices.Flags.Partition.necessary
#print axioms CommutingLifts.LieVertices.Flags.Partition.necessary
#check CommutingLifts.LieVertices.Catalogue.classified
#print axioms CommutingLifts.LieVertices.Catalogue.classified
#check CommutingLifts.LieVertices.Labels.all_labels
#print axioms CommutingLifts.LieVertices.Labels.all_labels
#check CommutingLifts.LieVertices.Green.green
#print axioms CommutingLifts.LieVertices.Green.green
#check CommutingLifts.LieVertices.Green.actual_model
#print axioms CommutingLifts.LieVertices.Green.actual_model
#check CommutingLifts.LieVertices.Green.local_formula
#print axioms CommutingLifts.LieVertices.Green.local_formula
#check CommutingLifts.LieVertices.Source.source
#print axioms CommutingLifts.LieVertices.Source.source
#check CommutingLifts.LieVertices.Source.Elementary.at_subgroup
#print axioms CommutingLifts.LieVertices.Source.Elementary.at_subgroup
#check CommutingLifts.LieVertices.AffineRegular.Elementary.integralBasis
#print axioms CommutingLifts.LieVertices.AffineRegular.Elementary.integralBasis
#check CommutingLifts.LieVertices.Labels.name_rank
#print axioms CommutingLifts.LieVertices.Labels.name_rank
#check CommutingLifts.LieVertices.Labels.same_name
#print axioms CommutingLifts.LieVertices.Labels.same_name
#check CommutingLifts.LieVertices.Small.has_projective_iff
#print axioms CommutingLifts.LieVertices.Small.has_projective_iff
#check CommutingLifts.LieVertices.Catalogue.full_table
#print axioms CommutingLifts.LieVertices.Catalogue.full_table
#check CommutingLifts.LieVertices.Dade.source
#print axioms CommutingLifts.LieVertices.Dade.source

/- Marks, sections and lifting. -/
#check CommutingLifts.LieVertices.Marks.restriction_table
#print axioms CommutingLifts.LieVertices.Marks.restriction_table
#check CommutingLifts.LieVertices.Counting.Copies.one_step
#print axioms CommutingLifts.LieVertices.Counting.Copies.one_step
#check CommutingLifts.LieVertices.Counting.Chain.class_law
#print axioms CommutingLifts.LieVertices.Counting.Chain.class_law
#check CommutingLifts.LieVertices.Relative.Primal.buildingHomology
#print axioms CommutingLifts.LieVertices.Relative.Primal.buildingHomology
#check CommutingLifts.LieVertices.Relative.Affine.modularFull
#print axioms CommutingLifts.LieVertices.Relative.Affine.modularFull
#check CommutingLifts.LieVertices.Relative.Affine.all_norm
#print axioms CommutingLifts.LieVertices.Relative.Affine.all_norm
#check CommutingLifts.LieVertices.HomotopyLift.split
#print axioms CommutingLifts.LieVertices.HomotopyLift.split
#check CommutingLifts.LieVertices.HomotopyLift.Cell.lift
#print axioms CommutingLifts.LieVertices.HomotopyLift.Cell.lift
#check CommutingLifts.LieVertices.HomotopyLift.Cell.equiv
#print axioms CommutingLifts.LieVertices.HomotopyLift.Cell.equiv
#check CommutingLifts.LieVertices.OrbitRank.signed_lift
#print axioms CommutingLifts.LieVertices.OrbitRank.signed_lift
#check CommutingLifts.LieVertices.LieLattice.restriction
#print axioms CommutingLifts.LieVertices.LieLattice.restriction
#check CommutingLifts.LieVertices.Multilinear.norm_image
#print axioms CommutingLifts.LieVertices.Multilinear.norm_image
#check CommutingLifts.LieVertices.Euler.smith
#print axioms CommutingLifts.LieVertices.Euler.smith
#check CommutingLifts.LieVertices.Euler.rankperm
#print axioms CommutingLifts.LieVertices.Euler.rankperm
#check CommutingLifts.LieVertices.Deflation.on_pgroup
#print axioms CommutingLifts.LieVertices.Deflation.on_pgroup
#check CommutingLifts.LieVertices.Deflation.quotient_sub
#print axioms CommutingLifts.LieVertices.Deflation.quotient_sub
#check CommutingLifts.LieVertices.Spread.modular_count
#print axioms CommutingLifts.LieVertices.Spread.modular_count

/- Orbit torsion and positive cohomology. -/
#check CommutingLifts.LieVertices.Kly.cyclicEquiv
#print axioms CommutingLifts.LieVertices.Kly.cyclicEquiv
#check CommutingLifts.LieVertices.StableHom.torsionEquiv
#print axioms CommutingLifts.LieVertices.StableHom.torsionEquiv
#check CommutingLifts.LieVertices.OrbitTorsion.cyclotomic
#print axioms CommutingLifts.LieVertices.OrbitTorsion.cyclotomic
#check CommutingLifts.LieVertices.RightAction.torsion
#print axioms CommutingLifts.LieVertices.RightAction.torsion
#check CommutingLifts.LieVertices.Higher.Bar.iso
#print axioms CommutingLifts.LieVertices.Higher.Bar.iso
#check CommutingLifts.LieVertices.LieLattice.squarefree
#print axioms CommutingLifts.LieVertices.LieLattice.squarefree
#check CommutingLifts.LieVertices.Spread.all_units
#print axioms CommutingLifts.LieVertices.Spread.all_units
#check CommutingLifts.LieVertices.Spread.integer_divisors
#print axioms CommutingLifts.LieVertices.Spread.integer_divisors
#check CommutingLifts.LieVertices.LieLattice.RankProfile.series_iso
#print axioms CommutingLifts.LieVertices.LieLattice.RankProfile.series_iso
#check CommutingLifts.LieVertices.LieLattice.RankProfile.rank_two
#print axioms CommutingLifts.LieVertices.LieLattice.RankProfile.rank_two
#check CommutingLifts.LieVertices.LieLattice.RankProfile.six
#print axioms CommutingLifts.LieVertices.LieLattice.RankProfile.six
#check CommutingLifts.LieVertices.LieLattice.RankProfile.bar_sixteen
#print axioms CommutingLifts.LieVertices.LieLattice.RankProfile.bar_sixteen
#check CommutingLifts.LieVertices.LieLattice.young
#print axioms CommutingLifts.LieVertices.LieLattice.young
#check CommutingLifts.LieVertices.LieLattice.composition
#print axioms CommutingLifts.LieVertices.LieLattice.composition
#check CommutingLifts.LieVertices.LieLattice.prime_power
#print axioms CommutingLifts.LieVertices.LieLattice.prime_power
#check CommutingLifts.LieVertices.LieLattice.not_prime_power
#print axioms CommutingLifts.LieVertices.LieLattice.not_prime_power

/- Reading names and counting actual isomorphism classes. -/
#check CommutingLifts.LieVertices.Packed.certify
#print axioms CommutingLifts.LieVertices.Packed.certify
#check CommutingLifts.LieVertices.Packed.possible_of_marker
#print axioms CommutingLifts.LieVertices.Packed.possible_of_marker
#check CommutingLifts.LieVertices.Packed.Known.separate
#print axioms CommutingLifts.LieVertices.Packed.Known.separate
#check DotLie39.triangularIdentification
#print axioms DotLie39.triangularIdentification
#check DotLie39.actual_rows_enumeration_complete
#print axioms DotLie39.actual_rows_enumeration_complete
#check DotLie39.gram_eq_dimension
#print axioms DotLie39.gram_eq_dimension
#check DotLie39.paired_eq_count
#print axioms DotLie39.paired_eq_count
#check DotLie39.eight_actual_integer_matrix_table
#print axioms DotLie39.eight_actual_integer_matrix_table
#check DotLie39.eight_actual_stratum
#print axioms DotLie39.eight_actual_stratum
#check LieModulesV2.eight_directional
#print axioms LieModulesV2.eight_directional
#check DotLie39.five_actual_integer_matrix_table
#print axioms DotLie39.five_actual_integer_matrix_table
#check DotLie39.five_actual_stratum
#print axioms DotLie39.five_actual_stratum
#check LieModulesV2.five_directional
#print axioms LieModulesV2.five_directional
#check DotLie39.nine_actual_integer_matrix_table
#print axioms DotLie39.nine_actual_integer_matrix_table
#check DotLie39.nine_actual_stratum
#print axioms DotLie39.nine_actual_stratum
#check LieModulesV2.nine_directional
#print axioms LieModulesV2.nine_directional
#check DotLie39.sixteen_exact_classes
#print axioms DotLie39.sixteen_exact_classes
#check DotLie39.twentyfive_exact_classes
#print axioms DotLie39.twentyfive_exact_classes
#check DotLie39.twentyseven_exact_classes
#print axioms DotLie39.twentyseven_exact_classes

/- From the normalized row action to the ordered integral diagonal. -/
#check DotLie39.SmithFaithfulSix.normalize_decomposition
#print axioms DotLie39.SmithFaithfulSix.normalize_decomposition
#check DotLie39.SmithFaithfulSix.actual_prefix_step
#print axioms DotLie39.SmithFaithfulSix.actual_prefix_step
#check DotLie39.SmithFaithfulSix.actual_orbit_filter_count
#print axioms DotLie39.SmithFaithfulSix.actual_orbit_filter_count
#check DotLie39.SmithFaithfulSix.actual_good_card
#print axioms DotLie39.SmithFaithfulSix.actual_good_card
#check DotLie39.SmithFaithfulSix.actual_lost_two_card
#print axioms DotLie39.SmithFaithfulSix.actual_lost_two_card
#check DotLie39.SmithFaithfulSix.actual_lost_three_card
#print axioms DotLie39.SmithFaithfulSix.actual_lost_three_card
#check DotLie39.SmithFaithfulSix.faithful_cyclotomic_rank
#print axioms DotLie39.SmithFaithfulSix.faithful_cyclotomic_rank
#check DotLie39.SmithFaithfulSix.faithful_cyclotomic_torsion
#print axioms DotLie39.SmithFaithfulSix.faithful_cyclotomic_torsion
#check DotLie39.SmithFaithfulSix.faithful_six_integer_basis
#print axioms DotLie39.SmithFaithfulSix.faithful_six_integer_basis
#check DotLie39.SmithFaithfulSix.faithful_integer_torsion
#print axioms DotLie39.SmithFaithfulSix.faithful_integer_torsion
#check DotLie39.SmithFaithfulSix.faithful_integer_rank
#print axioms DotLie39.SmithFaithfulSix.faithful_integer_rank
#check DotLie39.SmithFaithfulSix.actual_smith_range_diagonal_240
#print axioms DotLie39.SmithFaithfulSix.actual_smith_range_diagonal_240
#check DotLie39.SmithFaithfulSix.rawRowMove_eq_actual
#print axioms DotLie39.SmithFaithfulSix.rawRowMove_eq_actual
#check DotLie39.SmithFaithfulSix.rawRowProduct_eq_actual
#print axioms DotLie39.SmithFaithfulSix.rawRowProduct_eq_actual
#check DotLie39.SmithFaithfulSix.original_integer_row_apply
#print axioms DotLie39.SmithFaithfulSix.original_integer_row_apply
#check DotLie39.SmithFaithfulSix.original_row_smith_normal_form
#print axioms DotLie39.SmithFaithfulSix.original_row_smith_normal_form
#check DotLie39.SmithFaithfulSix.canonical_full_list
#print axioms DotLie39.SmithFaithfulSix.canonical_full_list

/- The contraction does not need the antichain condition. -/
#check LieModulesV2.Discard.retainedListing
#print axioms LieModulesV2.Discard.retainedListing
#check LieModulesV2.Discard.contracts
#print axioms LieModulesV2.Discard.contracts
#check LieModulesV2.Discard.equivariant
#print axioms LieModulesV2.Discard.equivariant
