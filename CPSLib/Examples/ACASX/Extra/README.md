# ACASX Models 1 and 5 extras

- [Simulation](Simulation/README.md): supplied-choice Q/R programs, program
  refinement and run instructions.
- [Liveness.lean](Liveness.lean): Model 1 target attainment and Model 5 positive-duration
  executions with clock progress. These are existential witnesses, without fairness assumptions.
- [Sanity.lean](Sanity.lean): inhabited Model 1 safe and Model 5 safeable preconditions,
  including a safeable execution that reaches the horizon.
- [Ablations.lean](Ablations.lean): proved counterexamples for weakened safety assumptions.
  Model 5 covers removing the initial safeable region or the initial clock bound.

Each file separates the models into `ACASX.Extra.Immediate` and `ACASX.Extra.Safeable`
namespaces. Model 5 results here concern the original real-valued HP; they do not
establish refinement of the rational simulator.
