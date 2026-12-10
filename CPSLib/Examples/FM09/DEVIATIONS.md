# FM09: differences from the paper

The Lean definitions (`Defs.lean`), models (`Direct/Model.lean`) and statements
(`Direct/Challenge.lean`) transcribe Platzer and Clarke, *Formal verification of curved flight
collision avoidance maneuvers: a case study*, FM 2009. Figure and equation numbers refer to the
extended version, CMU-CS-09-147. The authors' archive (`keymaera/FM09/legacy/case-study/`) holds
the specifications for the older KeYmaera. `FTRM.key` is the two-aircraft FTRM, and
`NTRM-essentials*.key` is NTRM for two to five aircraft.

`Extra/` keeps the paper's two-aircraft programs as printed, with Fig. 10's circle, and states
the paper's properties AC1–AC7. `Structured/` states NTRM and FTRM as hybrid models, with the
`CanReach` and `ControllerNeeded` claims in `Structured/Sanity/`. Its differences from the
paper's models are listed at the end.

## Models

| Item | Paper | KYX artifact | Lean |
|---|---|---|---|
| NTRM, number of aircraft | Fig. 5 for two aircraft. Separation is proved for up to five (Section 4.4, Fig. 13) | Two to five aircraft, one file each | `ntrmProg` is for a fleet of any size. The paper's argument is pairwise. `Extra`'s `ntrm` keeps the two-aircraft NTRM |
| FTRM, number of aircraft | Two aircraft (Fig. 10, Theorem 1). Fig. 14 instantiates it synchronously | Two aircraft | Two aircraft: `ftrmProg` over `Fin 2`, `Extra`'s `ftrm`, and `Structured`'s `ftrm`. The negotiation (`agreeFtrm`, `ConditionC`) is written for any fleet |
| Negotiation (`C`, Eq. (3)) | A separate `λ` per aircraft | Tests that `l = m` | As the paper. With equal speeds, `C` already gives `l = m` (`entry_common_heading` in `Lemmas.lean`) |
| Pre-entry phase | None: the entry starts where `agree` ends | Straight flight, then the test `‖x − c‖² = 3r²` | Left out in every formulation. The test also passes once both aircraft have flown through the centre to the opposite point at distance `√3·r`. With `l = m` both aircraft are at `c` at time `l`, so they collide. The KYX artifact claims separation only at the end of an iteration, so its proof never meets that state |
| Circle | `do F(ω) until ExitReady`, where `ExitReady` says that each aircraft's ray meets its original ray, recorded by `agree`. The paper defines it as `F(ω) ∧ (¬ExitReady ∨ ∂ExitReady); ?ExitReady` | `F(ω)` without a domain or a test ("additional control omitted that ensures leaving into original direction") | `Direct` and `Structured` follow the KYX artifact. Fig. 10's circle never ends after an entry: the circle meets the ready states first in their interior, where the rays cross. The domain stops the flow before that, and the test fails (`circ_f_never_ends` in `Extra`). So no run of Fig. 10 completes an iteration, and Theorem 1 holds vacuously for Fig. 10 as printed. `Extra` keeps this circle (`circ_f`) for comparison |
| Exit test | `F(0); ?S(f)` | Same | `Direct` and `Extra` leave out `?S(f)`. With the test, separation at the end of an iteration would follow from the test itself. Without it, the proofs show that straight exits keep the separation (`AC7`). Leaving out a test only adds runs. `Structured` keeps the test as the guard of the return to free flight |
| `π` in the far separation `f` (Eq. (8)) | `f = √2·(p + (2/3)·π·r)` | `PI := 315/100` | Exact `π` (`far`). `3.15` over-approximates `π`, so the KYX artifact's far separation is larger. Lean's claims therefore start from more states and admit more runs |

## Statements

| Item | Paper | KYX artifact | Lean |
|---|---|---|---|
| Theorem 1, protected distance | `p ∈ ℝ` (Eq. (1)) | `pzone > 0` | `0 ≤ p`. For a negative `p` the printed theorem is false: with `p = −10` and `r = 5`, `f ≈ 0.67`. Two aircraft at distance `1` satisfy `S(f)`, but not `S(p)`, and a run with no iteration ends where it starts |
| Theorem 1, intermediate states | `[FTRM*]S(p)`: states at the end of complete iterations | Same ("Throughout property will need inclusion of other proofs") | `ftrm_end_safe` as the paper. `ftrm_throughout_safe` adds every prefix of an iteration (`ftrmPrefixProg`), and `Structured`'s `ftrm_safe` covers every state of every run |

## The hybrid models (`Structured/`)

| Item | Paper | Lean |
|---|---|---|
| NTRM iteration | `free; agree; entryn; circ` | Two cycles: a free-flight cycle and a roundabout cycle. Every free-flight segment is a cycle of its own. The environment chooses the turn rates before every decision |
| NTRM claims | Safety for up to five aircraft | `Verified` for any fleet of at least two aircraft. A `CanReach` claim adds that the fleet can always go on to fly a roundabout |
| FTRM phases | One program: `free*; agree; entry; circ; exit` | One advisory per phase: free flight, entry, circle and exit. A decision moves to the next phase once its test passes. The exit may negotiate a new roundabout at once, as when the paper's `free*` runs zero times |
| FTRM circle | `do F(ω) until ExitReady` | As the KYX artifact: the circle may switch to the exit at any time |
| FTRM start | `‖d‖ = ‖e‖ ∧ r > 0 ∧ S(f)` | Free flight, separation `p` and `0 ≤ r` (`FtrmStart`). Neither equal speeds nor far separation is assumed: `agree` tests `(rω)² = ‖d‖²` for both aircraft and tests far separation, and free flight keeps far separation as its domain |
| FTRM claims | Theorem 1: safety at the end of complete iterations | `ftrm_safe`: safety at every state of every run. Two `CanReach` claims show that the guarded decisions can be taken: a negotiated roundabout leads through the entry's radius test to the circle, and the circle leads through the exit's test back to free flight |
| FTRM, unresolved conflicts | `agree` resolves only conflicts whose flight paths meet at a point equally far from both aircraft (`C`; Section 5.1 leaves other choices open). A run that cannot go on is discarded, so Theorem 1 does not see it | Not `Verified` (`ftrm_not_verified`), even from the paper's precondition: two aircraft on parallel courses in opposite directions, at the boundary of far separation, can neither fly on freely nor negotiate a roundabout (`ftrm_stuck`) |
| FTRM, far separation in `agree` | The entry needs far separation, not only `p` (Section 5, Fig. 4b) | Proved as `ControllerNeeded` (`ftrm_farSeparationNeeded`): if `agree` accepts separation `p`, two aircraft head-on negotiate a roundabout whose entry ends closer than `p`. The exit's test of far separation is not needed for safety, since free flight's domain enforces it as well. It is needed for runs to go on (`ftrm_canReach_free`) |
