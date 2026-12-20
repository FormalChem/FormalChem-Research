"""Exact model and certificate contracts shared by construction and replay."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm
import sys
from types import MappingProxyType
from typing import Literal, Mapping, Protocol

Edge = tuple[int, int]
Box = tuple[tuple[F, F], ...]
Order = tuple[tuple[int, int], ...]
Coordinates = tuple[tuple[F, ...], ...]


@dataclass(frozen=True, slots=True)
class InstanceSpec:
    d: int
    n: int
    potential_kind: Literal["lj", "morse"]
    rho: F | None
    U: F
    tau: F
    r_min: F
    diameter: F
    is_stationary: bool

    def __post_init__(self):
        if self.d not in (2, 3) or self.n < 2:
            raise ValueError("unsupported instance dimension or size")
        if self.potential_kind == "morse":
            if self.rho is None or self.rho <= 0:
                raise ValueError("Morse requires positive rho")
        elif self.potential_kind != "lj" or self.rho is not None:
            raise ValueError("LJ has no rho parameter")
        if not 0 < self.tau < 1 or not 0 < self.r_min <= self.diameter:
            raise ValueError("invalid threshold or radial bounds")


@dataclass(frozen=True, slots=True)
class ExactRow:
    """sum(terms[j] * x[j]) <= rhs, or equality in an equality-row collection."""

    terms: Mapping[int, F]
    rhs: F
    tag: str

    def __post_init__(self):
        terms = {i: F(c) for i, c in self.terms.items() if c}
        if any(not isinstance(i, int) or i < 0 for i in terms):
            raise ValueError("row columns must be nonnegative integers")
        object.__setattr__(self, "terms", MappingProxyType(terms))
        object.__setattr__(self, "rhs", F(self.rhs))

    def to_json(self) -> dict:
        return {"terms": {str(i): str(c) for i, c in sorted(self.terms.items())},
                "rhs": str(self.rhs), "tag": self.tag}

    @classmethod
    def from_json(cls, row: Mapping) -> "ExactRow":
        return cls({int(i): F(c) for i, c in row["terms"].items()}, F(row["rhs"]), row["tag"])


@dataclass(frozen=True, slots=True)
class PSDConeSpec:
    """Symmetric affine entries in upper-triangular row-major order.

    For these entries, an ExactRow represents sum(terms[j] * x[j]) + rhs.
    """

    kind: Literal["centered_gram", "shor", "tensor", "compression"]
    size: int
    entries: tuple[ExactRow, ...]

    def __post_init__(self):
        if self.size < 1 or len(self.entries) != self.size * (self.size + 1) // 2:
            raise ValueError("invalid PSD cone shape")


@dataclass(frozen=True, slots=True)
class BoxModelSpec:
    """Squared-distance box in lexicographic edge order and exact lifted model.

    Each variable block lists the global columns in local order. A symmetric
    W block uses upper-triangular row-major order. Weak mask bit e labels edge
    e of the box. Each order pair (e, f) enforces q_e >= q_f. Stabilizer
    permutations act on edge indices and fix the order constraints pointwise.
    """

    instance: InstanceSpec
    weak_mask: int
    box: Box
    variables: Mapping[str, tuple[int, ...]]
    inequalities: tuple[ExactRow, ...] = ()
    equalities: tuple[ExactRow, ...] = ()
    psd_cones: tuple[PSDConeSpec, ...] = ()
    stabilizer: tuple[tuple[int, ...], ...] = ()
    orbits: tuple[tuple[int, ...], ...] = ()
    order: Order = ()

    def __post_init__(self):
        object.__setattr__(self, "variables", MappingProxyType({
            name: tuple(columns) for name, columns in self.variables.items()
        }))


@dataclass(frozen=True, slots=True)
class CertArchiveSpec:
    """Version and inventory for a gzip JSON-lines certificate archive.

    Streams contain CertNode records. Manifest entries associate each relative
    archive path with a SHA-256 digest. IDs are local to an archive.
    """

    kind: Literal["exclusion", "localization"]
    root: int
    node_count: int
    manifest: tuple[tuple[str, str], ...] = ()
    version: int = 1

    def to_json(self) -> dict:
        return {"version": self.version, "kind": self.kind, "root": self.root,
                "node_count": self.node_count, "manifest": dict(self.manifest)}

    @classmethod
    def from_json(cls, record: Mapping) -> "CertArchiveSpec":
        return cls(record["kind"], record["root"], record["node_count"],
                   tuple(sorted(record["manifest"].items())), record["version"])


@dataclass(frozen=True, slots=True)
class CertNode:
    """A binary split or a leaf referencing a replayable certificate record."""

    node_id: int
    kind: Literal["split", "dual", "farkas", "order_infeasible", "localized"]
    children: tuple[int, int] | None = None
    split_edge: int | None = None
    split_value: F | None = None
    certificate: str | None = None

    def __post_init__(self):
        if self.kind == "split":
            if self.children is None or self.split_edge is None or self.split_value is None:
                raise ValueError("split node requires children, edge and value")
            assert_dyadic(self.split_value)
        elif any(value is not None for value in (self.children, self.split_edge, self.split_value)):
            raise ValueError("leaf contains split fields")

    def to_json(self) -> dict:
        row = {"node_id": self.node_id, "kind": self.kind}
        if self.kind == "split":
            row.update(children=self.children, split_edge=self.split_edge,
                       split_value=str(self.split_value))
        if self.certificate is not None:
            row["certificate"] = self.certificate
        return row

    @classmethod
    def from_json(cls, row: Mapping) -> "CertNode":
        return cls(row["node_id"], row["kind"],
                   tuple(row["children"]) if "children" in row else None, row.get("split_edge"),
                   F(row["split_value"]) if "split_value" in row else None, row.get("certificate"))


@dataclass(frozen=True, slots=True)
class SeparationResult:
    """Certified distance bounds, with optional conditional proof references."""

    r_min: F
    diameter: F
    tier: int
    short_root_upper: F
    weak_root_lower: F
    weak_root_upper: F
    certificates: tuple[str, ...] = ()

    @property
    def excludes_short_weak_edges(self) -> bool:
        return self.r_min > self.short_root_upper


@dataclass(frozen=True, slots=True)
class RigidityCertificate:
    """Rigid-slice Hessian bound about the centered reference coordinates."""

    center: Coordinates
    radius: F
    coercivity_lower: F
    slice_basis: tuple[Coordinates, ...]
    certificate: str


@dataclass(frozen=True, slots=True)
class LocalizationSummary:
    weak_mask: int
    reference_orbits_ordered: int
    localized_leaves: int
    excluded_leaves: int
    rigidity: RigidityCertificate | None
    order: Order = ()


# The affine objective is minimized. For localization an implementation may
# place a constant outside the lifted variable vector.
ModelObjective = tuple[BoxModelSpec, Mapping[int, F], F]


class ForceRowInterface(Protocol):
    """Solver-independent force augmentations and model builders."""

    def curved_force_rows(self, model: BoxModelSpec,
                          reference_distances: tuple[F, ...]) -> tuple[ExactRow, ...]: ...

    def distance_model(self, model: BoxModelSpec,
                       reference_distances: tuple[F, ...]) -> ModelObjective: ...

    def energy_model(self, model: BoxModelSpec,
                     reference_distances: tuple[F, ...]) -> ModelObjective: ...

    def gram_model(self, model: BoxModelSpec, reference: Coordinates) -> ModelObjective: ...


class NoClarabel:
    """Install on sys.meta_path for a solver-free replay."""

    def find_spec(self, fullname, path=None, target=None):
        if fullname.partition(".")[0] == "clarabel":
            raise ImportError("exact replay does not permit Clarabel")


def assert_no_clarabel() -> None:
    if any(name.partition(".")[0] == "clarabel" for name in sys.modules):
        raise RuntimeError("Clarabel was loaded during exact replay")


def assert_dyadic(x: F) -> None:
    """Require finite, exact binary64 representation of a serialized cut."""
    try:
        exact = F(float(x)) == x
    except (OverflowError, ValueError):
        exact = False
    if not exact:
        raise ValueError(f"cut is not exactly representable as binary64: {x}")


def distance_moment_coeff(d: int, k: int) -> F:
    return F(2 * (d + 1), d * k * k)


def centered_moment_coeff(d: int, k: int, overlap: int) -> F:
    return F(d * k * overlap - 2 * (d - 1), d * k * k)


def tensor_denom(d: int) -> int:
    return lcm(4, d)
