#!/usr/bin/env python3
"""What the search indices of .github/workflows/physlib-search-index.yml are, for the workflow
that publishes them and for scripts/physlib-search-setup.sh, which reads them
(docs/cache-infrastructure.md, "The Physlib search index").

There are three indices, one per scope:

    physlib   Physlib at the commit lake-manifest.json pins; one per Physlib commit
    project   the same, the project itself at a commit of main, and the part of the pinned
              TauCeti that the project builds on; only the newest is kept
    mathlib   Mathlib at the commit lake-manifest.json pins; one per Mathlib commit. An index
              of its own, as it changes only with a Mathlib bump: an estimated five times
              the Physlib index and two to three times the project's

    ref MANIFEST [mathlib]                the Physlib commit a lake-manifest.json pins, or
                                          the Mathlib one
    plan SCOPE MANIFEST COMMIT REPOSITORY TAUCETI_MODULES TAUCETI_MIN_IMPORTERS
                                          what the workflow builds for a scope, as key=value
                                          lines for $GITHUB_OUTPUT: the object's name, the
                                          registry and the fields that identify the index.
                                          The last two say how much of TauCeti the project
                                          scope takes (see tauceti_package)
    same DESCRIPTION IDENTITY             exit status 0 when a published DESCRIPTION is of the
                                          index that IDENTITY (the plan's JSON) names, else 4
    commit DESCRIPTION                    the project commit a description of scope project names
    unpack [--project|--mathlib] DESCRIPTION REF ARCHIVE DEST
                                          check ARCHIVE against its published DESCRIPTION (the
                                          identity, "sha256" and "size") and unpack it to DEST;
                                          REF is the Physlib commit, with --project the
                                          project's, with --mathlib the Mathlib one

Standard library only. Exit status 1 with a message on stderr for anything refused.
"""

import hashlib
import json
import pathlib
import re
import sys
import tarfile

COMMIT = re.compile(r"\A[0-9a-f]{40}\Z")
SHA256 = re.compile(r"\A[0-9a-f]{64}\Z")
MEMBER = re.compile(r"\A\.(/[A-Za-z0-9._-]+)*\Z")
DATABASE = "lean_explore.db"
# Far above an index (about 250 MB unpacked for Physlib, twice that with the project, and an
# estimated 1.3 GB for Mathlib); a bound, so that an archive cannot fill the disk.
MAX_UNPACKED = 8 * 1024**3


# Each scope: the name of its newest index's objects, and the field of a description that the
# reader checks. A physlib or mathlib index is named by its commit, so its name is not fixed.
PROJECT_OBJECT = "main"
IDENTITY = {"physlib": "physlib_ref", "project": "commit", "mathlib": "mathlib_ref"}
REPOSITORY = re.compile(r"\Ahttps://github\.com/[A-Za-z0-9._-]+/[A-Za-z0-9._-]+\Z")


class Refused(Exception):
    pass


def pinned(manifest: pathlib.Path, name: str) -> str:
    try:
        packages = json.loads(manifest.read_text(encoding="utf-8"))["packages"]
        found = [package["rev"] for package in packages if package["name"] == name]
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Refused(f"{manifest}: not a readable Lake manifest: {error!r}") from error
    if len(found) != 1 or not isinstance(found[0], str) or not COMMIT.match(found[0]):
        raise Refused(f"{manifest}: no single {name} package pinned to a full commit")
    return found[0]


def physlib_ref(manifest: pathlib.Path) -> str:
    return pinned(manifest, "Physlib")


def tauceti_package(ref: str, modules: str, min_importers: str) -> dict | None:
    """The registry entry for the part of TauCeti that the project builds on.

    TauCeti is far too large to index whole. With D its modules that a file of the project
    imports itself, the entry takes D and every module that at least `min_importers` modules
    of D import: through other TauCeti modules too when `modules` is "transitive" (with 1,
    everything the project's build reads of TauCeti), themselves only when it is "direct".
    "none" leaves TauCeti out.
    """
    if modules == "none":
        return None
    if modules not in ("transitive", "direct") or not re.fullmatch(r"[1-9][0-9]{0,3}", min_importers):
        raise Refused(f"TauCeti modules {modules!r} with {min_importers!r} importers: expected "
                      "transitive, direct or none, and a positive number")
    return {
        "name": "tauceti",
        "repo": "https://github.com/TauCetiProject/TauCeti",
        "ref": ref,
        "licence": "Apache-2.0",
        "module_prefixes": ["TauCeti"],
        "used_by": {"packages": ["epsiloneridani"], "min_importers": int(min_importers),
                    "transitive": modules == "transitive"},
    }


def plan(scope: str, manifest: pathlib.Path, commit: str, repository: str,
         tauceti_modules: str = "none", tauceti_min_importers: str = "1") -> dict[str, str]:
    """What the workflow builds for `scope` at `commit` of the project at `repository`."""
    if scope not in IDENTITY:
        raise Refused(f"{scope!r} is not a scope ({', '.join(IDENTITY)})")
    if not COMMIT.match(commit):
        raise Refused(f"{commit!r} is not a full commit id")
    if not REPOSITORY.match(repository):
        raise Refused(f"{repository!r} is not a GitHub repository address")
    if scope == "mathlib":
        ref = pinned(manifest, "mathlib")
        mathlib = {
            "name": "mathlib",
            "repo": "https://github.com/leanprover-community/mathlib4",
            "ref": ref,
            "licence": "Apache-2.0",
            "module_prefixes": ["Mathlib"],
        }
        return {
            "name": ref,
            "subject": f"Mathlib {ref}",
            "identity": json.dumps({"mathlib_ref": ref}),
            "registry": json.dumps({"version": 1, "packages": [mathlib]}, sort_keys=True),
        }
    ref = physlib_ref(manifest)
    packages = [{
        "name": "physlib",
        "repo": "https://github.com/leanprover-community/physlib",
        "ref": ref,
        "licence": "Apache-2.0",
        "module_prefixes": ["Physlib", "PhyslibAlpha", "QuantumInfo"],
    }]
    identity = {"physlib_ref": ref}
    subject = f"Physlib {ref}"
    if scope == "project":
        subject = f"the project at {commit} with {subject}"
        tauceti_ref = pinned(manifest, "TauCeti")
        # A name that two packages declare is listed once, for the first of them here. TauCeti
        # is first: PhyslibAlpha carries copies of TauCeti modules (PhyslibAlpha.Mathematics.
        # TauCeti), and the project imports the originals and none of the copies.
        if tauceti := tauceti_package(tauceti_ref, tauceti_modules, tauceti_min_importers):
            packages.insert(0, tauceti)
            identity["tauceti_ref"] = tauceti_ref
            subject += f" and TauCeti {tauceti_ref}"
        packages.append({
            "name": "epsiloneridani",
            "repo": repository,
            "ref": commit,
            "licence": "Apache-2.0",
            "module_prefixes": ["EpsilonEridani"],
            "depends_on": ["physlib"],
        })
        identity = {"commit": commit} | identity
    return {
        "name": PROJECT_OBJECT if scope == "project" else ref,
        "subject": subject,
        "identity": json.dumps(identity, sort_keys=True),
        "registry": json.dumps({"version": 1, "packages": packages}, sort_keys=True),
    }


def read_description(path: pathlib.Path) -> dict:
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise Refused(f"{path}: not a readable description: {error}") from error
    if not isinstance(doc, dict):
        raise Refused(f"{path}: not a description")
    return doc


def same(path: pathlib.Path, identity: str) -> bool:
    """Whether the description at `path` is of the index that `identity` names."""
    try:
        wanted = json.loads(identity)
    except ValueError as error:
        raise Refused(f"not an identity: {error}") from error
    if not isinstance(wanted, dict) or not wanted:
        raise Refused("not an identity")
    doc = read_description(path)
    return all(doc.get(field) == value for field, value in wanted.items())


def project_commit(path: pathlib.Path) -> str:
    commit = read_description(path).get(IDENTITY["project"])
    if not isinstance(commit, str) or not COMMIT.match(commit):
        raise Refused(f"{path}: names no project commit")
    return commit


def description(path: pathlib.Path, scope: str, ref: str) -> tuple[str, int]:
    """The (sha256, size) a published description gives for the index of `ref`."""
    doc = read_description(path)
    if doc.get(IDENTITY[scope]) != ref:
        raise Refused(f"{path}: not the description of the {scope} index of {ref}")
    sha, size = doc.get("sha256"), doc.get("size")
    if not isinstance(sha, str) or not SHA256.match(sha) or type(size) is not int or size <= 0:
        raise Refused(f"{path}: no sha256 and size")
    return sha, size


def unpack(description_path: pathlib.Path, scope: str, ref: str, archive: pathlib.Path,
           dest: pathlib.Path) -> None:
    sha, size = description(description_path, scope, ref)
    digest, seen = hashlib.sha256(), 0
    try:
        with archive.open("rb") as stream:
            while block := stream.read(1 << 20):
                digest.update(block)
                seen += len(block)
    except OSError as error:
        raise Refused(f"{archive}: cannot read: {error}") from error
    if seen != size or digest.hexdigest() != sha:
        raise Refused(f"{archive}: not the archive its description names (size or sha256 differs)")
    if dest.exists():
        raise Refused(f"{dest}: already exists")
    try:
        with tarfile.open(archive, "r:gz") as tar:
            members = tar.getmembers()
            total = 0
            for member in members:
                # Plain files and directories below the destination, and nothing else.
                if not (member.isreg() or member.isdir()) or not MEMBER.match(member.name) \
                        or ".." in member.name.split("/"):
                    raise Refused(f"{archive}: unexpected entry {member.name!r}")
                total += member.size
            if total > MAX_UNPACKED:
                raise Refused(f"{archive}: unpacks to {total} bytes, over the limit")
            dest.mkdir(parents=True)
            for member in members:
                member.mode = 0o755 if member.isdir() else 0o644
                tar.extract(member, dest, set_attrs=False, filter="data")
    except (tarfile.TarError, OSError, EOFError) as error:
        raise Refused(f"{archive}: cannot unpack: {error}") from error
    if not (dest / DATABASE).is_file():
        raise Refused(f"{archive}: holds no {DATABASE}")


def main(argv: list[str]) -> int:
    try:
        if len(argv) == 3 and argv[1] == "ref":
            print(physlib_ref(pathlib.Path(argv[2])))
        elif len(argv) == 4 and argv[1:4:2] == ["ref", "mathlib"]:
            print(pinned(pathlib.Path(argv[2]), "mathlib"))
        elif len(argv) == 8 and argv[1] == "plan":
            for key, value in plan(argv[2], pathlib.Path(argv[3]), *argv[4:8]).items():
                print(f"{key}={value}")
        elif len(argv) == 4 and argv[1] == "same":
            return 0 if same(pathlib.Path(argv[2]), argv[3]) else 4
        elif len(argv) == 3 and argv[1] == "commit":
            print(project_commit(pathlib.Path(argv[2])))
        elif len(argv) in (6, 7) and argv[1] == "unpack" \
                and (len(argv) == 6 or argv[2] in ("--project", "--mathlib")):
            scope = argv[2][2:] if len(argv) == 7 else "physlib"
            description_path, ref, archive, dest = argv[-4:]
            if not COMMIT.match(ref):
                raise Refused(f"{ref!r} is not a full commit id")
            unpack(pathlib.Path(description_path), scope, ref, pathlib.Path(archive), pathlib.Path(dest))
        else:
            print(__doc__, file=sys.stderr)
            return 2
    except Refused as error:
        print(f"physlib_search_index: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
