"""Turn exact Lean segment exports into an offline, interactive HTML viewer."""

from __future__ import annotations

import argparse
import json
import math
import webbrowser
from bisect import bisect_right
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from importlib import import_module
from pathlib import Path
from typing import Any, Literal, Protocol, TypedDict, cast


# Plotly's Python API has no inline types. Keep its dynamic imports behind
# the small interface used here; parsing and generic polynomial evaluation remain typed.
class Figure(Protocol):
    @property
    def data(self) -> Sequence[object]: ...

    def add_trace(self, trace: object, *, row: int, col: int) -> object: ...
    def add_shape(self, **kwargs: object) -> object: ...
    def update_xaxes(self, **kwargs: object) -> object: ...
    def update_yaxes(self, **kwargs: object) -> object: ...
    def add_hline(self, **kwargs: object) -> object: ...
    def update_layout(self, **kwargs: object) -> object: ...
    def to_json(self) -> str: ...


class GraphObjects(Protocol):
    def Scatter(self, **kwargs: object) -> object: ...


go = cast(GraphObjects, import_module("plotly.graph_objects"))
make_subplots = cast(
    Callable[..., Figure], import_module("plotly.subplots").make_subplots
)
get_plotlyjs = cast(Callable[[], str], import_module("plotly.offline").get_plotlyjs)


class ScenePayload(TypedDict):
    own_path: list[tuple[float, float]]
    intruder_path: list[tuple[float, float]]
    x_range: list[float]
    y_range: list[float]


class ViewerPayload(TypedDict):
    name: str
    parameters: dict[str, float]
    initial: dict[str, float]
    initial_advisory: dict[str, str | float]
    initial_lo_safe: list[object]
    region_bounds: dict[str, list[float]]
    region_path: list[tuple[float, float]]
    duration: float
    # Plotly owns this JSON schema; it is passed unchanged to plotly.js.
    figure: dict[str, Any]
    markers: list[int]
    segments: list[dict[str, object]]
    verification: dict[str, object]
    scene: ScenePayload
    model: str
    initial_clock: float
    final_clock: float | None
    final_advisory: dict[str, str | float] | None
    final_lo_safe: list[object] | None
    rounds: list[dict[str, object]]


def json_object(value: object) -> dict[str, object]:
    if not isinstance(value, dict):
        raise TypeError("expected a JSON object")
    raw = cast(dict[object, object], value)
    if not all(isinstance(key, str) for key in raw):
        raise TypeError("JSON object keys must be strings")
    return cast(dict[str, object], raw)


def json_array(value: object) -> list[object]:
    if not isinstance(value, list):
        raise TypeError("expected a JSON array")
    return cast(list[object], value)


SCHEMA = "acasx-model1-segments-v2"
SAFEABLE_SCHEMA = "acasx-model5-segments-v1"
BLUE, RED, TEAL = "#2563eb", "#dc4444", "#0f8278"
PROOF_NAMESPACE = "ACASX.Extra.Immediate.Simulation."
SAFEABLE_PROOF_NAMESPACE = "ACASX.Extra.Safeable.Simulation."


@dataclass(frozen=True)
class Verification:
    """Result metadata from Lean, not a certificate verified by this viewer."""

    outcome: Literal["safe", "counterexample", "safety_violation", "execution"] = (
        "execution"
    )
    initial_safe_region: bool | None = None
    bounds_satisfied: bool | None = None
    initial_region: bool | None = None
    clock_satisfied: bool = True
    refinement_proved: bool = False
    model: str = "immediate"
    execution_theorem: str | None = None
    safety_theorem: str | None = None
    witness_time: Fraction | None = None

    @classmethod
    def read(cls, value: object, *, model: str = "immediate") -> Verification:
        if value is None:
            return cls(model=model)
        raw = json_object(value)
        outcome = raw["outcome"]
        if outcome not in ("safe", "counterexample", "safety_violation", "execution"):
            raise ValueError("unknown Lean verification outcome")
        initial_safe = raw["initial_safe_region"]
        bounds = raw["bounds_satisfied"]
        lexpl = raw["initial_safeable"] if model == "safeable" else raw["initial_lexpl"]
        clock = raw["clock_satisfied"] if model == "safeable" else True
        if not isinstance(clock, bool):
            raise TypeError("clock_satisfied must be a boolean")
        if (
            not isinstance(initial_safe, bool)
            or not isinstance(bounds, bool)
            or not isinstance(lexpl, bool)
        ):
            raise TypeError("safety assumption results must be booleans")
        if initial_safe != (bounds and lexpl and clock):
            raise ValueError(
                "initial safety must mean bounds, region, and clock assumptions together"
            )
        if initial_safe != (outcome in ("safe", "safety_violation")):
            raise ValueError("outcome contradicts initial safe-region metadata")
        execution = raw["execution_theorem"]
        safety = raw.get("safety_theorem")
        if not bounds and (execution is not None or safety is not None):
            raise ValueError("failed bounds cannot claim a theorem")
        expected_safety = None
        if model == "safeable":
            refinement = raw["refinement_proved"]
            if not isinstance(refinement, bool):
                raise TypeError("refinement_proved must be a boolean")
            if refinement and not bounds:
                raise ValueError("failed bounds cannot claim an execution theorem")
            expected_execution = (
                SAFEABLE_PROOF_NAMESPACE + "progQ_refines_original"
                if refinement
                else None
            )
            expected_safety = (
                SAFEABLE_PROOF_NAMESPACE + "accepted_endpoint_safe"
                if refinement and outcome == "safe"
                else None
            )
            if safety != expected_safety:
                raise ValueError("unexpected Model 5 safety theorem")
        else:
            refinement = bounds
            expected_execution = (
                PROOF_NAMESPACE + "progQ_refines_original" if bounds else None
            )
            if safety is not None:
                raise ValueError("unexpected Model 1 safety theorem")
        if execution != expected_execution:
            raise ValueError("unknown execution theorem in result metadata")
        witness = raw["witness_time"]
        if outcome in ("counterexample", "safety_violation"):
            witness_time = rational(witness)
        else:
            if witness is not None:
                raise ValueError("only collisions have a witness time")
            witness_time = None
        return cls(
            outcome=outcome,
            initial_safe_region=initial_safe,
            bounds_satisfied=bounds,
            initial_region=lexpl,
            clock_satisfied=clock,
            refinement_proved=refinement,
            model=model,
            execution_theorem=expected_execution,
            safety_theorem=expected_safety,
            witness_time=witness_time,
        )

    @property
    def initial_lexpl(self) -> bool | None:
        """Legacy name for Model 1 callers; use initial_region for model-independent code."""
        return self.initial_region

    def display(self) -> dict[str, object]:
        return {
            "outcome": self.outcome,
            "initial_safe_region": self.initial_safe_region,
            "bounds_satisfied": self.bounds_satisfied,
            "initial_lexpl": self.initial_region,
            "initial_region": self.initial_region,
            "clock_satisfied": self.clock_satisfied,
            "refinement_proved": self.refinement_proved,
            "model": self.model,
            "execution_theorem": self.execution_theorem,
            "safety_theorem": self.safety_theorem,
            "witness_time": float(self.witness_time)
            if self.witness_time is not None
            else None,
        }


def rational(value: object) -> Fraction:
    if not isinstance(value, str):
        raise TypeError("rational values must be strings, such as '3/20'")
    try:
        result = Fraction(value)
        displayed = float(result)
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        raise ValueError(f"invalid or unrenderable rational: {value!r}") from exc
    if not math.isfinite(displayed) or (result and displayed == 0):
        raise ValueError("rational value is outside the floating-point display range")
    return result


@dataclass(frozen=True)
class State:
    r: Fraction
    h: Fraction
    v: Fraction

    @classmethod
    def read(cls, value: object) -> State:
        raw = json_object(value)
        return cls(rational(raw["r"]), rational(raw["h"]), rational(raw["v"]))

    def display(self) -> dict[str, float]:
        return {"r": float(self.r), "h": float(self.h), "v": float(self.v)}


@dataclass(frozen=True)
class Advisory:
    direction: str
    target: Fraction
    upper: Fraction | None = None

    @classmethod
    def read(cls, value: object) -> Advisory:
        raw = json_object(value)
        direction = raw["direction"]
        if not isinstance(direction, str) or direction not in ("up", "down"):
            raise ValueError("advisory direction must be 'up' or 'down'")
        return cls(
            direction,
            rational(raw["target"]),
            rational(raw["upper"]) if "upper" in raw else None,
        )

    def display(self) -> dict[str, str | float]:
        result: dict[str, str | float] = {
            "direction": self.direction,
            "target": float(self.target),
        }
        if self.upper is not None:
            result["upper"] = float(self.upper)
        return result


def polynomial(coefficients: Sequence[Fraction], time: Fraction) -> Fraction:
    """Horner evaluation of any finite univariate polynomial (ascending coefficients)."""
    result = Fraction(0)
    for coefficient in reversed(coefficients):
        result = result * time + coefficient
    return result


def expression_payload(
    value: object, *, predicate: bool = True, depth: int = 0
) -> list[object]:
    """Validate the exported expression grammar and convert only rational constants to floats."""
    if depth > 64:
        raise ValueError("region expression is too deep")
    row = json_array(value)
    if not row or not isinstance(row[0], str):
        raise ValueError("invalid region expression")
    op = row[0]
    if predicate and op == "true" and len(row) == 1:
        return [op]
    if not predicate and op in ("const", "var") and len(row) == 2:
        if op == "const":
            return [op, float(rational(row[1]))]
        if row[1] not in ("r", "h", "v", "t"):
            raise ValueError("unknown region variable")
        return [op, row[1]]
    if not predicate and op == "if_lt" and len(row) == 5:
        return [
            op,
            *(expression_payload(x, predicate=False, depth=depth + 1) for x in row[1:]),
        ]
    numeric = ("add", "sub", "mul", "div", "min", "max")
    comparisons = ("lt", "le")
    logical = ("and", "or", "implies")
    allowed = comparisons + logical if predicate else numeric
    if op not in allowed or len(row) != 3:
        raise ValueError("unknown region operator or invalid arity")
    children_predicate = predicate and op in logical
    return [
        op,
        *(
            expression_payload(x, predicate=children_predicate, depth=depth + 1)
            for x in row[1:]
        ),
    ]


@dataclass(frozen=True)
class Polynomials:
    r: tuple[Fraction, ...]
    h: tuple[Fraction, ...]
    v: tuple[Fraction, ...]
    clock: tuple[Fraction, ...] | None = None

    @classmethod
    def read(cls, value: object) -> Polynomials:
        raw = json_object(value)

        def coefficients(key: str) -> tuple[Fraction, ...]:
            return tuple(rational(q) for q in json_array(raw[key]))

        return cls(
            coefficients("r"),
            coefficients("h"),
            coefficients("v"),
            coefficients("t") if "t" in raw else None,
        )

    def at(self, time: Fraction) -> State:
        return State(*(polynomial(qs, time) for qs in (self.r, self.h, self.v)))

    def display(self) -> dict[str, list[float]]:
        result = {
            key: [float(q) for q in getattr(self, key)] for key in ("r", "h", "v")
        }
        if self.clock is not None:
            result["t"] = [float(q) for q in self.clock]
        return result


@dataclass(frozen=True)
class Segment:
    start_time: Fraction
    duration: Fraction
    initial: State
    after: State
    acceleration: Fraction
    advisory: Advisory
    replaced: bool
    polynomials: Polynomials
    lo_safe: list[object]
    clock_initial: Fraction | None = None
    clock_after: Fraction | None = None
    round_index: int | None = None

    def at(self, elapsed: Fraction) -> State:
        """Evaluate Lean-exported polynomials at local segment time."""
        if not 0 <= elapsed <= self.duration:
            raise ValueError("time is outside this segment")
        return self.polynomials.at(elapsed)


@dataclass(frozen=True)
class RoundEvent:
    time: Fraction
    advisory: Advisory
    clock_before: Fraction
    first_segment: int
    flight_count: int

    @classmethod
    def read(cls, value: object) -> RoundEvent:
        raw = json_object(value)
        first, count = raw["first_segment"], raw["flight_count"]
        if type(first) is not int or type(count) is not int or first < 0 or count < 0:
            raise ValueError("round segment indices must be nonnegative integers")
        return cls(
            rational(raw["time"]),
            Advisory.read(raw["advisory"]),
            rational(raw["clock_before"]),
            first,
            count,
        )

    def display(self) -> dict[str, object]:
        return {
            "time": float(self.time),
            "advisory": self.advisory.display(),
            "clock_before": float(self.clock_before),
            "first_segment": self.first_segment,
            "flight_count": self.flight_count,
        }


@dataclass(frozen=True)
class Trace:
    name: str
    parameters: dict[str, Fraction]
    initial: State
    initial_advisory: Advisory
    segments: tuple[Segment, ...]
    initial_lo_safe: list[object]
    verification: Verification = Verification()
    model: str = "immediate"
    initial_clock: Fraction = Fraction(0)
    final_clock: Fraction | None = None
    final_advisory: Advisory | None = None
    final_lo_safe: list[object] | None = None
    rounds: tuple[RoundEvent, ...] = ()

    @property
    def duration(self) -> Fraction:
        return sum((s.duration for s in self.segments), Fraction(0))

    @classmethod
    def read(cls, value: object) -> Trace:
        raw = json_object(value)
        if raw["schema"] not in (SCHEMA, SAFEABLE_SCHEMA):
            raise ValueError(
                f"expected schema {SCHEMA!r}; sampled CSV is not a segment trace"
            )
        model = "safeable" if raw["schema"] == SAFEABLE_SCHEMA else "immediate"
        name = raw["name"]
        if not isinstance(name, str):
            raise TypeError("trace name must be a string")
        parameters = json_object(raw["parameters"])
        keys = ("rp", "hp", "rv", "alo")
        if model == "safeable":
            keys += ("aup", "horizon", "vlo_ex", "vup_ex")
        p = {key: rational(parameters[key]) for key in keys}
        if not (p["rp"] >= 0 and p["hp"] > 0):
            raise ValueError(
                "display requires nonnegative horizontal and positive vertical dimensions"
            )
        initial = State.read(raw["initial"])
        initial_advisory = Advisory.read(raw["initial_advisory"])
        state, advisory, time = initial, initial_advisory, Fraction(0)
        segments: list[Segment] = []
        for index, segment_value in enumerate(json_array(raw["segments"])):
            row = json_object(segment_value)
            replaced = row["replaced"]
            if not isinstance(replaced, bool):
                raise TypeError(f"segment {index}: replaced must be a boolean")
            s = Segment(
                rational(row["start_time"]),
                rational(row["duration"]),
                State.read(row["initial"]),
                State.read(row["after"]),
                rational(row["acceleration"]),
                Advisory.read(row["advisory"]),
                replaced,
                Polynomials.read(row["polynomials"]),
                expression_payload(row["lo_safe"]),
                rational(row["clock_initial"]) if model == "safeable" else None,
                rational(row["clock_after"]) if model == "safeable" else None,
                cast(int, row["round"]) if model == "safeable" else None,
            )
            if s.duration < 0 or s.start_time != time or s.initial != state:
                raise ValueError(
                    f"segment {index}: invalid duration or disconnected boundary"
                )
            if not s.replaced and s.advisory != advisory:
                raise ValueError(
                    f"segment {index}: advisory changed without a replacement"
                )
            if s.at(Fraction(0)) != s.initial or s.at(s.duration) != s.after:
                raise ValueError(
                    f"segment {index}: endpoint disagrees with exported polynomials"
                )
            segments.append(s)
            state, advisory, time = s.after, s.advisory, time + s.duration
        verification = Verification.read(raw.get("verification"), model=model)
        if verification.outcome in ("counterexample", "safety_violation") and (
            verification.witness_time != time
            or abs(state.r) > p["rp"]
            or abs(state.h) > p["hp"]
        ):
            raise ValueError("collision metadata does not match the collision endpoint")
        bounds = p["rp"] >= 0 and p["hp"] > 0 and p["rv"] >= 0 and p["alo"] > 0
        if model == "safeable":
            bounds = bounds and p["alo"] <= p["aup"] and p["horizon"] >= 0
        if (
            verification.bounds_satisfied is not None
            and verification.bounds_satisfied != bounds
        ):
            raise ValueError("bounds metadata contradicts exported parameters")
        if verification.initial_safe_region is not None:
            collision = abs(state.r) <= p["rp"] and abs(state.h) <= p["hp"]
            if collision != (
                verification.outcome in ("counterexample", "safety_violation")
            ):
                raise ValueError("outcome contradicts the collision endpoint")
        result = cls(
            name,
            p,
            initial,
            initial_advisory,
            tuple(segments),
            expression_payload(raw["initial_lo_safe"]),
            verification,
            model,
        )
        if model == "safeable":
            result = cls(
                name,
                p,
                initial,
                initial_advisory,
                tuple(segments),
                result.initial_lo_safe,
                verification,
                model,
                rational(raw["initial_clock"]),
                rational(raw["final_clock"]),
                Advisory.read(raw["final_advisory"]),
                expression_payload(raw["final_lo_safe"]),
                tuple(RoundEvent.read(x) for x in json_array(raw["rounds"])),
            )
            result.validate_rounds()
        return result

    def validate_rounds(self) -> None:
        index, time, clock, advisory = (
            0,
            Fraction(0),
            self.initial_clock,
            self.initial_advisory,
        )
        if self.verification.clock_satisfied != (clock <= self.parameters["horizon"]):
            raise ValueError("initial clock metadata contradicts the horizon")
        for number, event in enumerate(self.rounds):
            if (
                event.first_segment != index
                or event.time != time
                or event.clock_before != clock
            ):
                raise ValueError("disconnected round or clock reset")
            clock, advisory = Fraction(0), event.advisory
            for flight in range(event.flight_count):
                if index >= len(self.segments):
                    raise ValueError("round flight count exceeds the exported segments")
                segment = self.segments[index]
                if (
                    segment.round_index != number
                    or segment.advisory != advisory
                    or segment.replaced != (flight == 0)
                    or segment.clock_initial != clock
                    or segment.clock_after != clock + segment.duration
                    or segment.polynomials.clock is None
                ):
                    raise ValueError("round advisory or flight clock mismatch")
                if (
                    polynomial(segment.polynomials.clock, Fraction(0)) != clock
                    or polynomial(segment.polynomials.clock, segment.duration)
                    != segment.clock_after
                ):
                    raise ValueError("clock polynomial disagrees with boundaries")
                clock += segment.duration
                time += segment.duration
                index += 1
        if (
            index != len(self.segments)
            or self.final_clock != clock
            or self.final_advisory != advisory
        ):
            raise ValueError("final round state or clock mismatch")

    def clock_at(self, time: Fraction) -> Fraction | None:
        index = self.segment_at(time)
        if self.model != "safeable":
            return None
        if time == self.duration:
            return self.final_clock
        if index is None:
            return self.initial_clock
        segment = self.segments[index]
        assert segment.polynomials.clock is not None
        return polynomial(segment.polynomials.clock, time - segment.start_time)

    def segment_at(self, time: Fraction) -> int | None:
        if not 0 <= time <= self.duration:
            raise ValueError("time is outside the trace")
        if not self.segments:
            return None
        # At a shared boundary, show the next choice, including zero-duration choices.
        return bisect_right([s.start_time for s in self.segments], time) - 1

    def at(self, time: Fraction) -> State:
        index = self.segment_at(time)
        if index is None:
            return self.initial
        s = self.segments[index]
        return s.at(time - s.start_time)


def margin(trace: Trace, state: State) -> Fraction:
    return max(
        abs(state.r) - trace.parameters["rp"],
        abs(state.h) - trace.parameters["hp"],
    )


def figure_payload(trace: Trace) -> ViewerPayload:
    fig = make_subplots(
        rows=3,
        cols=2,
        specs=[[{"rowspan": 2}, {}], [None, {}], [{}, {}]],
        subplot_titles=(
            "Intruder relative to ownship",
            "Altitude difference h",
            "Vertical velocity v",
            "Acceleration a",
            "Separation margin",
        ),
        vertical_spacing=0.12,
        horizontal_spacing=0.12,
    )
    # These points draw the curves; slider states are evaluated independently of this mesh.
    times, states = [Fraction(0)], [trace.initial]
    for s in trace.segments:
        for j in range(1, 9):
            local = s.duration * j / 8
            times.append(s.start_time + local)
            states.append(s.at(local))
    x = [float(t) for t in times]
    rs = [float(s.r) for s in states]
    hs = [float(s.h) for s in states]
    vs = [float(s.v) for s in states]
    margins = [float(margin(trace, s)) for s in states]
    common = {
        "mode": "lines",
        "showlegend": False,
        "line": {"color": BLUE, "width": 2.5},
    }
    fig.add_trace(go.Scatter(x=rs, y=hs, name="Intruder path", **common), row=1, col=1)
    fig.add_trace(go.Scatter(x=x, y=hs, name="h", **common), row=1, col=2)
    fig.add_trace(go.Scatter(x=x, y=vs, name="v", **common), row=2, col=2)
    # Duplicate times make advisory and acceleration changes discontinuous, without ramps.
    control_t: list[float] = []
    accelerations: list[float] = []
    targets: list[float] = []
    for s in trace.segments:
        control_t.extend((float(s.start_time), float(s.start_time + s.duration)))
        accelerations.extend((float(s.acceleration), float(s.acceleration)))
        targets.extend((float(s.advisory.target), float(s.advisory.target)))
    fig.add_trace(
        go.Scatter(
            x=control_t,
            y=targets,
            name="Advisory target",
            mode="lines",
            line={"color": TEAL, "dash": "dash"},
            showlegend=False,
        ),
        row=2,
        col=2,
    )
    upper_targets = [
        float(s.advisory.upper)
        for s in trace.segments
        for _ in (0, 1)
        if s.advisory.upper is not None
    ]
    if upper_targets:
        fig.add_trace(
            go.Scatter(
                x=control_t,
                y=upper_targets,
                name="Upper target",
                mode="lines",
                line={"color": TEAL, "dash": "dot"},
                showlegend=False,
            ),
            row=2,
            col=2,
        )
    fig.add_trace(
        go.Scatter(x=control_t, y=accelerations, name="a", **common),
        row=3,
        col=1,
    )
    fig.add_trace(go.Scatter(x=x, y=margins, name="Margin", **common), row=3, col=2)
    rp, hp = float(trace.parameters["rp"]), float(trace.parameters["hp"])
    fig.add_shape(
        type="rect",
        x0=-rp,
        x1=rp,
        y0=-hp,
        y1=hp,
        fillcolor="rgba(220,68,68,0.13)",
        line={"color": RED},
        row=1,
        col=1,
    )
    fig.add_trace(
        go.Scatter(
            x=[0],
            y=[0],
            mode="markers+text",
            name="Ownship (0, 0)",
            text=["Ownship (0, 0)"],
            textposition="bottom right",
            marker={"color": "#17253c", "size": 12, "symbol": "cross"},
            showlegend=False,
        ),
        row=1,
        col=1,
    )
    # Mark replacements, not every numerical step.
    replacements = [s for s in trace.segments if s.replaced]
    fig.add_trace(
        go.Scatter(
            x=[float(s.initial.r) for s in replacements],
            y=[float(s.initial.h) for s in replacements],
            mode="markers",
            marker={"color": TEAL, "size": 10, "symbol": "diamond"},
            text=[
                f"t={s.start_time}: {s.advisory.direction}, target {s.advisory.target}"
                for s in replacements
            ],
            hovertemplate="%{text}<extra>Replacement</extra>",
            showlegend=False,
        ),
        row=1,
        col=1,
    )
    marker_indices: list[int] = []
    for row, col in ((1, 1), (1, 2), (2, 2), (3, 1), (3, 2)):
        intruder = (row, col) == (1, 1)
        marker_indices.append(len(fig.data))
        fig.add_trace(
            go.Scatter(
                x=[],
                y=[],
                mode="markers+text" if intruder else "markers",
                name="Intruder (r, h)" if intruder else "Current state",
                text=["Intruder (r, h)"] if intruder else [],
                textposition="top right",
                hoverinfo="x+y" if intruder else "skip",
                marker={
                    "color": BLUE if intruder else RED,
                    "size": 11,
                    "line": {"color": "white", "width": 2},
                },
                showlegend=False,
            ),
            row=row,
            col=col,
        )
    fig.update_xaxes(
        title_text="r · intruder − ownship",
        row=1,
        col=1,
        range=padded(rs + [-rp, rp]),
    )
    fig.update_yaxes(
        title_text="h · intruder − ownship",
        row=1,
        col=1,
        range=padded(hs + [-hp, hp]),
    )
    fig.update_yaxes(title_text="h", row=1, col=2, range=padded(hs + [-hp, hp]))
    fig.update_yaxes(
        title_text="v · dashed line is target",
        row=2,
        col=2,
        range=padded(vs + targets + upper_targets),
    )
    fig.update_yaxes(title_text="a", row=3, col=1, range=padded(accelerations + [0]))
    fig.update_yaxes(
        title_text="max(|r| − rp, |h| − hp)",
        row=3,
        col=2,
        range=padded(margins + [0]),
    )
    for row, col in ((1, 2), (2, 2), (3, 1), (3, 2)):
        fig.update_xaxes(
            title_text="Time",
            range=[0, max(float(trace.duration), 1e-6)],
            row=row,
            col=col,
        )
    for y in (-hp, hp):
        fig.add_hline(y=y, line_color=RED, line_dash="dot", row=1, col=2)
    fig.add_hline(y=0, line_color=RED, line_dash="dot", row=3, col=2)
    fig.update_layout(
        height=820,
        margin={"l": 70, "r": 35, "t": 50, "b": 55},
        template="plotly_white",
        font={"family": "system-ui, sans-serif", "color": "#23344d"},
        paper_bgcolor="white",
        hovermode="closest",
    )
    payload: dict[str, Any] = json.loads(fig.to_json())
    own_x = [-r / 2 for r in rs]
    intruder_x = [-x for x in own_x]
    own_y = [-h for h in hs]
    return {
        "name": trace.name,
        "model": trace.model,
        "initial_clock": float(trace.initial_clock),
        "final_clock": float(trace.final_clock)
        if trace.final_clock is not None
        else None,
        "final_advisory": trace.final_advisory.display()
        if trace.final_advisory
        else None,
        "final_lo_safe": trace.final_lo_safe,
        "rounds": [event.display() for event in trace.rounds],
        "parameters": {k: float(v) for k, v in trace.parameters.items()},
        "initial": trace.initial.display(),
        "initial_advisory": trace.initial_advisory.display(),
        "initial_lo_safe": trace.initial_lo_safe,
        "region_path": list(zip(rs, hs, strict=True)),
        "region_bounds": {"r": padded(rs + [-rp, rp]), "h": padded(hs + [-hp, hp])},
        "duration": float(trace.duration),
        "figure": payload,
        "markers": marker_indices,
        "verification": trace.verification.display(),
        "scene": {
            "own_path": list(zip(own_x, own_y, strict=True)),
            "intruder_path": list(zip(intruder_x, [0.0] * len(times), strict=True)),
            "x_range": padded(
                [min(own_x + intruder_x) - rp, max(own_x + intruder_x) + rp]
            ),
            "y_range": padded([min(own_y + [0]) - hp, max(own_y + [0]) + hp]),
        },
        "segments": [
            {
                "start_time": float(s.start_time),
                "duration": float(s.duration),
                "initial": s.initial.display(),
                "after": s.after.display(),
                "acceleration": float(s.acceleration),
                "polynomials": s.polynomials.display(),
                "lo_safe": s.lo_safe,
                "advisory": s.advisory.display(),
                "replaced": s.replaced,
                "exact": {
                    "start": str(s.start_time),
                    "duration": str(s.duration),
                    "a": str(s.acceleration),
                    "r": str(s.initial.r),
                    "h": str(s.initial.h),
                    "v": str(s.initial.v),
                    "target": str(s.advisory.target),
                },
            }
            for s in trace.segments
        ],
    }


def padded(values: list[float]) -> list[float]:
    lo, hi = min(values or [0]), max(values or [0])
    pad = max((hi - lo) * 0.08, 0.25)
    return [lo - pad, hi + pad]


def render(traces: list[Trace], output: Path) -> None:
    """Bundle the template, scripts, and trace data into standalone HTML."""
    data = json.dumps([figure_payload(t) for t in traces], allow_nan=False).replace(
        "<", "\\u003c"
    )
    source = Path(__file__)
    template = source.with_name("viewer.html").read_text(encoding="utf-8")
    viewer_js = source.with_name("viewer.js").read_text(encoding="utf-8")
    html = (
        template.replace("__PLOTLY_JS__", get_plotlyjs())
        .replace("__VIEWER_JS__", viewer_js)
        .replace("__TRACE_DATA__", data)
    )
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(html, encoding="utf-8")


class ViewerArgs(argparse.Namespace):
    traces: list[Path]
    output: Path
    open: bool


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "traces", nargs="+", type=Path, help="segment JSON files or directories"
    )
    parser.add_argument(
        "--output",
        "-o",
        type=Path,
        default=Path("simulation/output/acasx.html"),
    )
    parser.add_argument(
        "--open",
        action="store_true",
        help="open the generated file in your browser",
    )
    args = ViewerArgs()
    parser.parse_args(namespace=args)
    files: list[Path] = []
    for path in args.traces:
        files.extend(sorted(path.glob("*.segments.json")) if path.is_dir() else [path])
    files = list(dict.fromkeys(files))
    if not files:
        parser.error("no *.segments.json traces found; run the Lean exporter first")
    traces: list[Trace] = []
    for path in files:
        try:
            traces.append(Trace.read(json.loads(path.read_text())))
        except (OSError, ValueError, KeyError, TypeError, OverflowError) as exc:
            parser.exit(1, f"{path}: {exc}\n")
    try:
        render(traces, args.output)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{args.output}: {exc}\n")
    print(f"Wrote {args.output.resolve()} ({len(traces)} traces; opens offline)")
    if args.open:
        webbrowser.open(args.output.resolve().as_uri())


if __name__ == "__main__":
    main()
