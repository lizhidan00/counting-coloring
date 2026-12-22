import CountingColoring
import Lean

/-! Audit every theorem in the project namespace in the imported environment.
Check transitive dependencies, including those of opaque proofs. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`CountingColoring).isPrefixOf name && info.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Axiom audit passed for {count} theorem declarations in CountingColoring."

#print axioms CountingColoring.Adaptive.correct
#print axioms CountingColoring.Adaptive.uniform_index
#print axioms CountingColoring.chain_rule
#print axioms CountingColoring.Margins.marginal_of_witness
#print axioms CountingColoring.Pins.child
#print axioms CountingColoring.Program.stop
#print axioms CountingColoring.Program.count
#print axioms CountingColoring.Separation.sphere_objective
#print axioms CountingColoring.Sphere.lfp_contraction
#print axioms CountingColoring.adaptive_count
#print axioms CountingColoring.certified_count
#print axioms CountingColoring.Deletion.grid
#print axioms CountingColoring.Deletion.polynomial_negative
#print axioms CountingColoring.Deletion.flow_from_transitions
#print axioms CountingColoring.EmptySet.empty_set_from_deletions
#print axioms CountingColoring.Palette.derivative_of_moments
#print axioms CountingColoring.Poisson.covariance_inverse
#print axioms CountingColoring.Response.no_large_witness

#print axioms CountingColoring.Boxes.cube
#print axioms CountingColoring.Scalar.bound
#print axioms CountingColoring.Scalar.star_bounds
#print axioms CountingColoring.HC.palette_bound
#print axioms CountingColoring.Cavity.list_bound
#print axioms CountingColoring.Transport.uniform_of_list
#print axioms CountingColoring.Exec.correct
#print axioms CountingColoring.LocalEstimates.estimator
#print axioms CountingColoring.HC.Gen.empty
#print axioms CountingColoring.HC.Gen.deletion
#print axioms CountingColoring.HC.Flow.cost
#print axioms CountingColoring.Memo.tableau_precision
#print axioms CountingColoring.Memo.polynomial_of_responses
#print axioms CountingColoring.Cavity.shifts_threshold
#print axioms CountingColoring.Cavity.LocalStar.list
#print axioms CountingColoring.Cavity.star
#print axioms CountingColoring.HC.exp_tail

#print axioms CountingColoring.Cavity.partition_bound
#print axioms CountingColoring.Cavity.palette_threshold
#print axioms CountingColoring.uniform_inputs
#print axioms CountingColoring.uniform_list_bound
#print axioms CountingColoring.local_estimates
#print axioms CountingColoring.uniform_responses
#print axioms CountingColoring.bounded_radius
#print axioms CountingColoring.countColorings_correct
#print axioms CountingColoring.counting_colorings
#print axioms CountingColoring.Memo.all_raw_widths
#print axioms CountingColoring.Memo.audited_of_responses
#print axioms CountingColoring.fptas
