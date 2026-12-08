# Theorem 10: checked counterexample and proved correction

The printed safety claim omits initial obstacle-velocity bounds.
[`Counterexample.lean`](Counterexample.lean) gives a successful collision run
for the current Model 12, which uses the angular convention of Eq. (24).

The main [`Proof.lean`](../Proof.lean) proves
`IJRR17.Direct.dynamicWindowNobs_safe` with the additional premise
`∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i`. The matching statement and benchmark
target live in the main [`Challenge.lean`](../Challenge.lean) and
[`config.json`](../config.json).

## Why the original statement fails

Journal (59) initializes the robot stopped, with a nonzero radius and unit
direction. It imposes no obstacle-velocity bounds. The obstacle controller (56)
updates an arbitrary finite number of selected obstacles, possibly zero. Its
test constrains only the newly selected velocities. Unselected velocities survive
into the continuous phase, whose safety guard uses the declared bounds `V i`.

The surrounding prose calls these values maximum velocities. Treating that as a
persistent environmental assumption would rule out the counterexample. That
assumption is absent from the printed initial formula.
The result here concerns that exact formal statement; it does not claim to have
replayed or refuted the predecessor KeYmaera artifact mentioned in the article.
Theorem 10 is absent from the supplied `robix.kyx` archive.

## Concrete checked run

Take `A = b = epsilon = r = 1`, steering bound `Omega = 0`, and all natural-number
obstacle IDs active. Every declared obstacle bound is zero. Initially:

- Robot position is `(0, 0)`, direction `(1, 0)`, speed and angular velocity zero.
- Every obstacle starts at `(2, 0)`.
- Let `q = (sin(1/2), 1 - cos(1/2))`. Every obstacle has initial velocity
  `q - (2, 0)`, whose norm is strictly positive.

The obstacle controller chooses zero updates. The robot chooses acceleration one,
angular velocity zero, and radius one. The actual-acceleration clearance guard
evaluates to `1 < 2`, so this controller choice succeeds.

For `0 <= t <= 1`, the robot trajectory is

```text
position(t)  = (sin(t^2/2), 1 - cos(t^2/2))
direction(t) = (cos(t^2/2), sin(t^2/2))
speed(t) = angular_velocity(t) = t
obstacle_position(i,t) = (2,0) + t * (q - (2,0))
```

Lean checks the derivatives, evolution domain, successful controller choices,
quantified obstacle dynamics, and complete one-iteration program run. At time
one, robot speed is one and every obstacle position equals the robot position.
This violates the exact target's positive infinity-norm separation requirement.

## What the correction proves

The additional initial bound is preserved by every permitted finite update,
including zero updates. The safety proof then:

1. Preserves nonnegative robot speed and unit direction.
2. Maintains the conditional stopping-distance invariant for each active ID.
3. Projects an arbitrary active QODE coordinate onto the ordinary motion model
   using the shared robot dynamics.
4. Reuses the actual-acceleration phase proof from Theorem 5 and composes the
   unchanged controllers and loop with intrinsic contracts and `vcgen`.

No initial position separation is needed when the robot is stopped. No finite
enumeration of the obstacle population is introduced. Inactive coordinates
remain unconstrained and are outside the safety quantifiers.

## Verification

Build the corrected theorem and the counterexample with:

```sh
lake build CPSLib.Examples.IJRR17.Direct.Proof CPSLib.Examples.IJRR17.Extra.Counterexample
```
