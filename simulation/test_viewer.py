"""Regression checks for the JSON boundary and continuous reconstruction."""

import unittest
from copy import deepcopy
from fractions import Fraction as Q
from typing import Any

from viewer import (
    PROOF_NAMESPACE,
    SAFEABLE_PROOF_NAMESPACE,
    SCHEMA,
    State,
    Trace,
    Verification,
    expression_payload,
    figure_payload,
    polynomial,
)


def example() -> dict[str, Any]:
    return {
        "schema": SCHEMA,
        "name": "replacement",
        "parameters": {"rp": "1", "hp": "1", "rv": "1", "alo": "1"},
        "initial": {"r": "4", "h": "-2", "v": "0"},
        "initial_advisory": {"direction": "up", "target": "0"},
        "initial_lo_safe": ["true"],
        "segments": [
            {
                "start_time": "0",
                "polynomials": {
                    "r": ["4", "-1"],
                    "h": ["-2", "0", "-1/2"],
                    "v": ["0", "1"],
                },
                "lo_safe": ["true"],
                "duration": "2",
                "acceleration": "1",
                "replaced": True,
                "initial": {"r": "4", "h": "-2", "v": "0"},
                "after": {"r": "2", "h": "-4", "v": "2"},
                "advisory": {"direction": "up", "target": "2"},
            },
            {
                "start_time": "2",
                "polynomials": {"r": ["2", "-1"], "h": ["-4", "-2"], "v": ["2"]},
                "lo_safe": ["true"],
                "duration": "1",
                "acceleration": "0",
                "replaced": False,
                "initial": {"r": "2", "h": "-4", "v": "2"},
                "after": {"r": "1", "h": "-6", "v": "2"},
                "advisory": {"direction": "up", "target": "2"},
            },
        ],
    }


class ContinuousTraceTests(unittest.TestCase):
    def test_aircraft_frame_preserves_relative_separation(self) -> None:
        trace = Trace.read(example())
        scene = figure_payload(trace)["scene"]
        for index, state in ((0, trace.initial), (-1, trace.at(trace.duration))):
            own, intruder = scene["own_path"][index], scene["intruder_path"][index]
            self.assertAlmostEqual(intruder[0] - own[0], float(state.r))
            self.assertAlmostEqual(intruder[1] - own[1], float(state.h))

    def test_missing_result_metadata_does_not_claim_safety(self) -> None:
        trace = Trace.read(example())
        self.assertEqual(trace.verification.outcome, "execution")
        self.assertIsNone(trace.verification.execution_theorem)

    def test_result_metadata_and_collision_witness(self) -> None:
        raw = example()
        raw["initial"] = {"r": "2", "h": "0", "v": "0"}
        segment = raw["segments"][0]
        segment.update(
            initial=raw["initial"],
            after={"r": "0", "h": "0", "v": "0"},
            acceleration="0",
            polynomials={"r": ["2", "-1"], "h": ["0"], "v": ["0"]},
            replaced=False,
            advisory=raw["initial_advisory"],
        )
        raw["segments"] = [segment]
        raw["verification"] = {
            "execution_theorem": PROOF_NAMESPACE + "progQ_refines_original",
            "outcome": "counterexample",
            "initial_safe_region": False,
            "bounds_satisfied": True,
            "initial_lexpl": False,
            "witness_time": "2",
        }
        self.assertEqual(Trace.read(raw).verification.witness_time, Q(2))
        # A reported violation must remain visible, rather than being treated as impossible.
        violation = deepcopy(raw)
        violation["verification"].update(
            outcome="safety_violation", initial_safe_region=True, initial_lexpl=True
        )
        result = Trace.read(violation)
        self.assertEqual(result.verification.outcome, "safety_violation")
        self.assertTrue(result.verification.initial_safe_region)
        self.assertEqual(result.verification.witness_time, Q(2))
        violation["verification"]["witness_time"] = "1"
        with self.assertRaisesRegex(ValueError, "collision endpoint"):
            Trace.read(violation)
        raw["verification"]["witness_time"] = "1"
        with self.assertRaisesRegex(ValueError, "collision endpoint"):
            Trace.read(raw)
        raw["verification"]["execution_theorem"] = "unknown_theorem"
        with self.assertRaisesRegex(ValueError, "unknown execution theorem"):
            Trace.read(raw)

    def test_classification_metadata_checks_all_four_cases(self) -> None:
        for outcome, safe, witness in (
            ("safe", True, None),
            ("execution", False, None),
            ("counterexample", False, "2"),
            ("safety_violation", True, "2"),
        ):
            metadata = {
                "outcome": outcome,
                "initial_safe_region": safe,
                "bounds_satisfied": True,
                "initial_lexpl": safe,
                "execution_theorem": PROOF_NAMESPACE + "progQ_refines_original",
                "witness_time": witness,
            }
            with self.subTest(outcome=outcome):
                self.assertEqual(Verification.read(metadata).outcome, outcome)
                metadata["initial_safe_region"] = not safe
                with self.assertRaisesRegex(ValueError, "initial"):
                    Verification.read(metadata)

    def test_safeable_proof_metadata_requires_theorem_names_and_assumptions(
        self,
    ) -> None:
        execution = SAFEABLE_PROOF_NAMESPACE + "progQ_refines_original"
        safety = SAFEABLE_PROOF_NAMESPACE + "accepted_endpoint_safe"
        metadata: dict[str, object] = {
            "outcome": "safe",
            "initial_safe_region": True,
            "bounds_satisfied": True,
            "initial_safeable": True,
            "clock_satisfied": True,
            "execution_theorem": execution,
            "safety_theorem": safety,
            "refinement_proved": True,
            "witness_time": None,
        }
        verified = Verification.read(metadata, model="safeable")
        self.assertTrue(verified.refinement_proved)
        self.assertEqual(verified.display()["safety_theorem"], safety)
        with self.assertRaisesRegex(ValueError, "safety theorem"):
            Verification.read(dict(metadata, safety_theorem=None), model="safeable")
        with self.assertRaisesRegex(ValueError, "execution theorem"):
            Verification.read(
                dict(
                    metadata,
                    execution_theorem=PROOF_NAMESPACE + "progQ_refines_original",
                ),
                model="safeable",
            )
        expired = dict(
            metadata,
            clock_satisfied=False,
            initial_safe_region=False,
            outcome="execution",
        )
        with self.assertRaisesRegex(ValueError, "safety theorem"):
            Verification.read(expired, model="safeable")
        execution_only = Verification.read(
            dict(expired, safety_theorem=None), model="safeable"
        )
        self.assertEqual(execution_only.execution_theorem, execution)
        self.assertIsNone(execution_only.safety_theorem)
        legacy = Verification.read(
            dict(
                metadata,
                refinement_proved=False,
                execution_theorem=None,
                safety_theorem=None,
            ),
            model="safeable",
        )
        self.assertFalse(legacy.refinement_proved)
        self.assertIsNone(legacy.safety_theorem)

    def test_bounds_ablation_keeps_q_collision_without_refinement_claim(self) -> None:
        raw = example()
        raw["parameters"]["rv"] = "-1"
        raw["initial"] = {"r": "-2", "h": "0", "v": "0"}
        segment = raw["segments"][0]
        segment.update(
            initial=raw["initial"],
            after={"r": "0", "h": "0", "v": "0"},
            acceleration="0",
            replaced=False,
            advisory=raw["initial_advisory"],
            polynomials={"r": ["-2", "1"], "h": ["0"], "v": ["0"]},
        )
        raw["segments"] = [segment]
        raw["verification"] = {
            "outcome": "counterexample",
            "initial_safe_region": False,
            "bounds_satisfied": False,
            "initial_lexpl": True,
            "execution_theorem": None,
            "witness_time": "2",
        }
        trace = Trace.read(raw)
        self.assertTrue(trace.verification.initial_lexpl)
        self.assertFalse(trace.verification.initial_safe_region)
        self.assertIsNone(trace.verification.execution_theorem)
        self.assertEqual(
            figure_payload(trace)["verification"]["bounds_satisfied"], False
        )
        raw["verification"]["execution_theorem"] = (
            PROOF_NAMESPACE + "progQ_refines_original"
        )
        with self.assertRaisesRegex(ValueError, "failed bounds"):
            Trace.read(raw)
        raw["verification"]["execution_theorem"] = None
        raw["verification"].update(
            bounds_satisfied=True,
            initial_safe_region=True,
            outcome="safety_violation",
            execution_theorem=PROOF_NAMESPACE + "progQ_refines_original",
        )
        with self.assertRaisesRegex(ValueError, "bounds metadata"):
            Trace.read(raw)

    def test_interior_is_a_parabola_not_endpoint_interpolation(self) -> None:
        trace = Trace.read(example())
        self.assertEqual(trace.at(Q(1)), State(Q(3), Q(-5, 2), Q(1)))
        self.assertNotEqual(trace.at(Q(1)).h, Q(-3))
        self.assertEqual(trace.at(Q(5, 2)), State(Q(3, 2), Q(-5), Q(2)))

    def test_boundary_uses_next_choice_and_final_state_is_included(self) -> None:
        trace = Trace.read(example())
        self.assertEqual(trace.segment_at(Q(2)), 1)
        index = trace.segment_at(Q(2))
        assert index is not None
        self.assertEqual(trace.segments[index].acceleration, 0)
        self.assertEqual(trace.at(Q(3)), State(Q(1), Q(-6), Q(2)))
        with self.assertRaises(ValueError):
            trace.at(Q(4))

    def test_rejects_disconnected_and_corrupted_exports(self) -> None:
        for key, value in (
            ("start_time", "5/2"),
            ("duration", "-1"),
            ("replaced", "false"),
        ):
            with self.subTest(key=key):
                raw = example()
                raw["segments"][1][key] = value
                with self.assertRaises((ValueError, TypeError)):
                    Trace.read(raw)
        raw = example()
        raw["segments"][0]["after"]["h"] = "-3"
        with self.assertRaisesRegex(ValueError, "endpoint"):
            Trace.read(raw)
        raw = example()
        raw["segments"][1]["advisory"]["target"] = "3"
        with self.assertRaisesRegex(ValueError, "without a replacement"):
            Trace.read(raw)

    def test_empty_execution_and_zero_duration_choices(self) -> None:
        raw = example()
        raw["segments"] = []
        trace = Trace.read(raw)
        self.assertEqual(trace.at(Q(0)), trace.initial)
        self.assertEqual(figure_payload(trace)["duration"], 0)
        raw = example()
        zero = deepcopy(raw["segments"][0])
        zero.update(duration="0", after=deepcopy(zero["initial"]))
        raw["segments"].insert(0, zero)
        trace = Trace.read(raw)
        self.assertEqual(trace.segment_at(Q(0)), 1)
        self.assertEqual(trace.at(Q(0)), trace.initial)

    def test_generic_polynomials_include_zero_and_higher_degrees(self) -> None:
        self.assertEqual(polynomial([], Q(3)), 0)
        self.assertEqual(polynomial([Q(7)], Q(-2)), 7)
        self.assertEqual(polynomial([Q(1), Q(2), Q(0), Q(-3), Q(1, 2)], Q(2)), -11)
        raw = example()
        # Same boundaries but a different interior: the consumer uses the supplied polynomial.
        raw["segments"][0]["polynomials"]["h"] = ["-2", "2", "-3/2"]
        trace = Trace.read(raw)
        self.assertEqual(trace.at(Q(1)).h, Q(-3, 2))

    def test_region_expression_grammar(self) -> None:
        node = [
            "implies",
            ["le", ["const", "0"], ["var", "v"]],
            ["lt", ["var", "h"], ["const", "-3/2"]],
        ]
        result = expression_payload(node)
        self.assertEqual(result[2], ["lt", ["var", "h"], ["const", -1.5]])
        for bad in (
            ["eval", "code"],
            ["lt", ["var", "unknown"], ["const", "0"]],
            ["and", ["const", "1"], ["true"]],
            ["le", ["const", "1"]],
        ):
            with self.subTest(bad=bad), self.assertRaises((TypeError, ValueError)):
                expression_payload(bad)

    def test_parameters_come_from_export(self) -> None:
        raw = example()
        raw["parameters"]["rp"] = "3/2"
        payload = figure_payload(Trace.read(raw))
        box = payload["figure"]["layout"]["shapes"][0]
        self.assertEqual((box["x0"], box["x1"]), (-1.5, 1.5))


if __name__ == "__main__":
    unittest.main()
