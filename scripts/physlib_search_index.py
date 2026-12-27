#!/usr/bin/env python3
"""The reader's side of the Physlib search index that
.github/workflows/physlib-search-index.yml publishes (docs/cache-infrastructure.md, "The Physlib
search index"). Used by scripts/physlib-search-setup.sh.

    ref MANIFEST                        the Physlib commit a lake-manifest.json pins
    unpack DESCRIPTION REF ARCHIVE DEST check ARCHIVE against its published DESCRIPTION
                                        ({"physlib_ref", "sha256", "size"}) and unpack it to DEST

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
# Far above an index of Physlib (about 250 MB unpacked); a bound, so that an archive cannot
# fill the disk.
MAX_UNPACKED = 4 * 1024**3


class Refused(Exception):
    pass


def physlib_ref(manifest: pathlib.Path) -> str:
    try:
        packages = json.loads(manifest.read_text(encoding="utf-8"))["packages"]
        found = [package["rev"] for package in packages if package["name"] == "Physlib"]
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Refused(f"{manifest}: not a readable Lake manifest: {error!r}") from error
    if len(found) != 1 or not isinstance(found[0], str) or not COMMIT.match(found[0]):
        raise Refused(f"{manifest}: no single Physlib package pinned to a full commit")
    return found[0]


def description(path: pathlib.Path, ref: str) -> tuple[str, int]:
    """The (sha256, size) a published description gives for the index of `ref`."""
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise Refused(f"{path}: not a readable description: {error}") from error
    if not isinstance(doc, dict) or doc.get("physlib_ref") != ref:
        raise Refused(f"{path}: not the description of the index of Physlib {ref}")
    sha, size = doc.get("sha256"), doc.get("size")
    if not isinstance(sha, str) or not SHA256.match(sha) or type(size) is not int or size <= 0:
        raise Refused(f"{path}: no sha256 and size")
    return sha, size


def unpack(description_path: pathlib.Path, ref: str, archive: pathlib.Path, dest: pathlib.Path) -> None:
    sha, size = description(description_path, ref)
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
        elif len(argv) == 6 and argv[1] == "unpack":
            if not COMMIT.match(argv[3]):
                raise Refused(f"{argv[3]!r} is not a full commit id")
            unpack(pathlib.Path(argv[2]), argv[3], pathlib.Path(argv[4]), pathlib.Path(argv[5]))
        else:
            print(__doc__, file=sys.stderr)
            return 2
    except Refused as error:
        print(f"physlib_search_index: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
