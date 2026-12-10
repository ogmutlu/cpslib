# ACASX Models 1 and 5 extras

- [Simulation](Simulation/README.md): supplied-choice Q/R programs, program
  refinement and run instructions.
- [Liveness.lean](Liveness.lean): Model 1 target attainment and Model 5 positive-duration
  executions with clock progress. These are existential witnesses, without fairness assumptions.
- [Sanity.lean](Sanity.lean): inhabited Model 1 safe and Model 5 safeable preconditions,
  including a safeable execution that reaches the horizon.
- [Ablations.lean](Ablations.lean): proved counterexamples for weakened safety assumptions.
  Model 5 covers removing the initial safeable region or the initial clock bound.

- [SafeableTimeLock.lean](SafeableTimeLock.lean): for all targets `vloEx ≠ vupEx`, a run of
  Model 5 as the KYX artifact states it, with escape targets fixed as vertical speeds, that reaches the
  end of a horizon with no safeable advisory left and stops in time, so Theorem 5 is not
  `Verified` for it (`safeable_not_verified`). The structured Model 5 (`Structured.safeableModel`)
  uses escape speeds relative to the advisory's direction and is `Verified`
  (`Structured.safeable_verified`).

Each file except `SafeableTimeLock.lean` separates the models into `ACASX.Extra.Immediate` and
`ACASX.Extra.Safeable` namespaces. Model 5 results in those files concern the original
real-valued HP; they do not establish refinement of the rational simulator.
`SafeableTimeLock.lean` is in `ACASX.Structured.SafeableTimeLock` and builds on
`Structured/Proof.lean`.
