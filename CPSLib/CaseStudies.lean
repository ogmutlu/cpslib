/-!
# CPSLib case studies

The case studies:
- **FM09**: aircraft that resolve conflicts by flying a roundabout. Platzer and Clarke, *Formal
  verification of curved flight collision avoidance maneuvers: a case study*, FM 2009.
- **FM11**: cars on a highway under adaptive cruise control, from one car following another up to
  several lanes with lane changes. Loos, Platzer and Nistor, *Adaptive cruise control: hybrid,
  distributed, and now formally verified*, FM 2011.
- **ACASX**: vertical advisories of an airborne collision avoidance system. Jeannin, Ghorbal,
  Kouskoulas, Schmidt, Gardner, Mitsch and Platzer, *A formally verified hybrid system for safe
  advisories in the next-generation airborne collision avoidance system*, STTT 19(6), 2017.
- **IJRR17**: a ground robot that avoids obstacles and navigates to a goal. Mitsch, Ghorbal,
  Vogelbacher and Platzer, *Formal verification of obstacle avoidance and navigation of ground
  robots*, IJRR 2017.
- **EMSOFT22**: a freight train that must stop before the end of its movement authority. Kabra,
  Mitsch and Platzer, *Verified train controllers for the Federal Railroad Administration train
  kinematics model*, EMSOFT 2022.


## How a case study is organised

- **Defs**: the definitions both formulations share: the dynamics, the controllers' estimates and
  the assumptions on the constants.
- **Direct**: the paper's models transcribed as hybrid programs directly (*Model*), and
  the paper's theorems about them (*Challenge*).
- **Structured**: the same models as structured models of `CPSLib.Stdlib.Models` (*Model*), and
  their claims (*Challenge*). A `Verified` claim says more than the paper's safety theorem: every
  run can also go on in time, and the precondition and the postcondition are not trivial.
- **Structured / Sanity**: claims that rule out models that are safe for the wrong reason: the
  controller's guarded decisions can be taken (`CanReach`), and its tests are needed
  (`ControllerNeeded`).
- **Extra**: further results about a case study.

The *Challenge* pages state the theorems without proofs. The *Model* pages hide the theorems that
the models need. The page *Hybrid models: definitions* introduces the hybrid models that the
*Structured* formulations use.
-/
