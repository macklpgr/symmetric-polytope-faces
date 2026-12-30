import Main

/-! Every line prints the axioms behind a theorem cited in the paper.
The only ones allowed are `propext`, `Classical.choice` and `Quot.sound`. -/

-- The theorems of the paper (Main.lean)
#print axioms symmetric_polytope_faces
#print axioms symmetric_polytope_faces_fine
#print axioms faces_of_many_flags
#print axioms faces_of_many_flags_fine
#print axioms faces_of_flags
#print axioms flags_power
-- The same results in the development
#print axioms Kalai.Hull.central_strict
#print axioms Kalai.Hull.central_faces
-- The flag theorem of Kitamura, and its translation to the flags used here
#print axioms Funk.kalai_full_flags
#print axioms Kalai.Hull.centered_full_flags
-- From flags to faces, for every convex polytope
#print axioms Kalai.Hull.skew_sharp_faces
#print axioms Kalai.Hull.skew_weak_faces
#print axioms Kalai.Hull.skew_flag_faces
#print axioms Kalai.Hull.flag_real
#print axioms Kalai.Grading.flag_real
-- The steps of the proof
#print axioms Kalai.Grading.labelled_move
#print axioms Kalai.Grading.pair_cut
#print axioms Kalai.Grading.Realization.interval_coloring
#print axioms Kalai.Skew.prob_sum
#print axioms Kalai.Skew.entropy
#print axioms Kalai.Grading.Realization.affine_down
#print axioms Kalai.Skew.model_of_vectors
#print axioms Kalai.Skew.Model.extract
#print axioms Kalai.Skew.Model.sharp_multi
#print axioms Kalai.Hull.ordinary_grading
-- Fine certificate and obstruction
#print axioms Kalai.Skew.Fine.grid
#print axioms Kalai.Skew.Fine.finish
#print axioms Kalai.Section.moments
#print axioms Kalai.Section.face_bound
#print axioms Kalai.Section.Model.survives
#print axioms Kalai.Section.Model.flags
#print axioms Kalai.Section.section_estimates
#print axioms Kalai.Section.Tour.circuits
#print axioms Kalai.Section.rich
#print axioms Kalai.Section.abundant
#print axioms Kalai.Section.obstruction
#print axioms flag_count_obstruction
