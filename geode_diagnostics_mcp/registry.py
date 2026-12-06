"""Validate and allowlist cluster and region configuration."""

import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass

from .models import RegionType, is_count

# Restrict values used as gfsh arguments and JMX object name properties.
IDENTIFIER = re.compile(r"[A-Za-z0-9_.][A-Za-z0-9_.-]*")
REGION_PATH = re.compile(r"(?:/[A-Za-z0-9_.-]+)+")


def valid_identifier(value: object) -> bool:
    return isinstance(value, str) and IDENTIFIER.fullmatch(value) is not None


def valid_region_path(value: object) -> bool:
    return isinstance(value, str) and REGION_PATH.fullmatch(value) is not None


class InvalidRequest(ValueError):
    """The requested cluster or region is outside the registry."""


@dataclass(frozen=True)
class RegionRegistration:
    region_type: RegionType
    expected_hosting_members: tuple[str, ...]
    expected_accessor_members: tuple[str, ...] = ()
    expected_configured_redundancy: int | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "region_type", RegionType(self.region_type))
        for field in ("expected_hosting_members", "expected_accessor_members"):
            members = getattr(self, field)
            if not isinstance(members, (list, tuple)) or not all(
                valid_identifier(member) for member in members
            ):
                raise ValueError(f"Invalid {field}")
            if len(set(members)) != len(members):
                raise ValueError(f"Duplicate {field}")
            object.__setattr__(self, field, tuple(sorted(members)))
        hosts = self.expected_hosting_members
        if not hosts or set(hosts).intersection(self.expected_accessor_members):
            raise ValueError("Expected hosts must be nonempty and disjoint from accessors")
        redundancy = self.expected_configured_redundancy
        if self.region_type == RegionType.PARTITION:
            if not is_count(redundancy):
                raise ValueError("Partition redundancy must be a nonnegative integer")
        elif redundancy is not None:
            raise ValueError("Replicate redundancy must be null")


class ClusterRegistry:
    def __init__(self, clusters: Mapping[str, Mapping[str, RegionRegistration]]):
        self._clusters = {}
        for alias, regions in clusters.items():
            if not valid_identifier(alias):
                raise ValueError("Invalid cluster alias")
            for path, region in regions.items():
                if not valid_region_path(path) or not isinstance(region, RegionRegistration):
                    raise ValueError(f"Invalid region registration in {alias}")
            self._clusters[alias] = dict(regions)

    def regions(self, cluster_alias: str) -> Mapping[str, RegionRegistration]:
        try:
            return self._clusters[cluster_alias].copy()
        except (KeyError, TypeError):
            raise InvalidRequest(f"Unknown cluster alias {cluster_alias!r}") from None

    def region(self, cluster_alias: str, region_path: str) -> RegionRegistration:
        try:
            return self.regions(cluster_alias)[region_path]
        except (KeyError, TypeError):
            raise InvalidRequest(f"Unknown region {region_path!r} in {cluster_alias!r}") from None

    def aliases(self) -> Iterable[str]:
        return self._clusters.keys()
