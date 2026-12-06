"""Value types shared by the verifier and diagnostic adapters."""

from dataclasses import dataclass
from enum import StrEnum
from typing import Literal


class RegionType(StrEnum):
    PARTITION = "PARTITION"
    REPLICATE = "REPLICATE"


def is_count(value: object) -> bool:
    return type(value) is int and value >= 0


@dataclass(frozen=True)
class MetricValue:
    state: Literal["observed", "unavailable", "not_applicable"]
    value: int | None = None
    reason: str | None = None

    def __post_init__(self) -> None:
        if self.state == "observed":
            if not is_count(self.value) or self.reason is not None:
                raise ValueError("An observed metric requires a nonnegative integer")
        elif self.state not in {"unavailable", "not_applicable"} or (
            self.value is not None or not isinstance(self.reason, str) or not self.reason
        ):
            raise ValueError("An unavailable or inapplicable metric requires a reason")

    def as_dict(self) -> dict:
        if self.state == "observed":
            return {"state": self.state, "value": self.value}
        return {"state": self.state, "reason": self.reason}


PARTITION_FIELDS = (
    "configured_redundancy",
    "actual_redundancy",
    "num_buckets_without_redundancy",
    "bucket_count",
)
ACCESSOR = "accessor_only_without_storage"
AGGREGATE_ONLY = "aggregate_only_no_member_attribution"


@dataclass(frozen=True)
class MemberObservation:
    member_id: str
    region_type: RegionType | None = None
    configured_redundancy: int | None = None
    actual_redundancy: int | None = None
    num_buckets_without_redundancy: int | None = None
    bucket_count: int | None = None
    region_missing_on_host: bool = False
    replica_present: bool | None = None
    reason: str | None = None

    def partition_values(self) -> dict:
        return {field: getattr(self, field) for field in PARTITION_FIELDS}


@dataclass(frozen=True)
class MemberCollection:
    # Views are endpoint observations. A matching pair does not imply atomic collection.
    start_members: tuple[str, ...] | None
    end_members: tuple[str, ...] | None
    observations: tuple[MemberObservation, ...] = ()

    @property
    def membership_changed(self) -> bool:
        return self.start_members is not None and (
            self.end_members is None or set(self.start_members) != set(self.end_members)
        )
