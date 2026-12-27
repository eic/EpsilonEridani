#!/usr/bin/env python3
"""The naming contract of the Loogle index kept in the Lake cache: one definition for the
workflow that publishes it (.github/workflows/loogle-index.yml) and the script that fetches it
(scripts/loogle-index-get.sh). See docs/cache-infrastructure.md, "The Loogle index".

An index is a Lake cache artifact `<content hash>.loogle-index`, named by a two-line map

    "<Lake map schema version>"
    ["<key>", "<content hash>.loogle-index"]

stored under a scope of its own. The key is the Lake `depHash` of the indexed root module, the
value Loogle itself compares before it reads an index, so a consumer derives the map's name from
the build outputs it already has, and a map exists only for dependency pins that were indexed.

Subcommands (each prints one line, or fails with a message on stderr):

    key TRACE                 the depHash recorded in a root module's .trace file
    scope LOOGLE_REV ROOT     the Lake cache scope for that Loogle revision and root module
    map-url ENDPOINT SCOPE KEY
    map-name FILE KEY         the artifact name in a downloaded map, if it is an index map for KEY
    stage INDEX HASH KEY DIR  move INDEX into DIR under its artifact name and write DIR/outputs.jsonl
    check DIR                 validate a staged directory; print "<key> <artifact file name>"

Only python3's standard library.
"""

from __future__ import annotations

import json
import pathlib
import re
import sys
import urllib.parse

HASH = re.compile(r"\A[0-9a-f]{16}\Z")
LOOGLE_REV = re.compile(r"\A[0-9a-f]{40}\Z")
ROOT = re.compile(r"\A[A-Za-z][A-Za-z0-9_]*\Z")
REPOSITORY = "eic/EpsilonEridani"
# The index is a pickled compact region: it is read back only by the same Loogle revision, on
# the platform that wrote it. Every workflow and worker here is x86_64 Linux.
PLATFORM = "x86_64-unknown-linux-gnu"
EXTENSION = "loogle-index"
# The schema line Lake 5 writes first in a map (`lake build -o`); `lake cache get` rejects a map
# whose schema it does not know, which the publishing workflow's round trip would catch.
MAP_SCHEMA = "2026-03-17"
MAP_NAME = "outputs.jsonl"


class Refused(Exception):
    """A value that does not have the one shape this contract allows."""


def key_of_trace(path: pathlib.Path) -> str:
    try:
        key = json.loads(path.read_text(encoding="utf-8")).get("depHash")
    except (OSError, ValueError, AttributeError) as error:
        raise Refused(f"{path}: not a readable Lake trace file: {error}") from error
    if not isinstance(key, str) or not HASH.match(key):
        raise Refused(f"{path}: no 16-digit depHash")
    return key


def scope(loogle_rev: str, root: str) -> str:
    if not LOOGLE_REV.match(loogle_rev):
        raise Refused(f"{loogle_rev!r} is not a 40-digit Loogle commit")
    if not ROOT.match(root):
        raise Refused(f"{root!r} is not a single-component root module name")
    return f"{REPOSITORY}/loogle/{loogle_rev[:12]}/{PLATFORM}/{root}"


def map_url(endpoint: str, scope_: str, key: str) -> str:
    if not HASH.match(key):
        raise Refused(f"{key!r} is not a 16-digit key")
    parts = [urllib.parse.quote(part, safe="") for part in scope_.split("/")]
    if not endpoint or any(not part for part in parts):
        raise Refused("empty endpoint or scope component")
    return "/".join([endpoint.rstrip("/"), *parts, f"{key}.jsonl"])


def map_text(key: str, content_hash: str) -> str:
    if not HASH.match(key) or not HASH.match(content_hash):
        raise Refused("key and content hash must each be 16 hexadecimal digits")
    return f'"{MAP_SCHEMA}"\n["{key}","{content_hash}.{EXTENSION}"]\n'


def parse_map(text: str) -> tuple[str, str]:
    """The (key, artifact name) of a map, if it is byte for byte a map `map_text` writes."""
    try:
        key, name = json.loads(text.splitlines()[1])
        content_hash = name.removesuffix(f".{EXTENSION}")
    except (ValueError, IndexError, TypeError, AttributeError) as error:
        raise Refused(f"not a two-line index map: {error}") from error
    if not isinstance(key, str) or text != map_text(key, content_hash):
        raise Refused("not byte-for-byte the map this contract writes")
    return key, name


def map_name(path: pathlib.Path, key: str) -> str:
    try:
        found, name = parse_map(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"{path}: unreadable map: {error}") from error
    if found != key:
        raise Refused(f"the map is for key {found!r}, not {key!r}")
    return name


def stage(index: pathlib.Path, content_hash: str, key: str, directory: pathlib.Path) -> str:
    text = map_text(key, content_hash)
    directory.mkdir(parents=True, exist_ok=False)
    name = f"{content_hash}.{EXTENSION}"
    index.rename(directory / name)
    (directory / MAP_NAME).write_text(text, encoding="utf-8")
    return name


def check(directory: pathlib.Path) -> tuple[str, str]:
    """Validate a staged directory that an untrusted job produced: exactly the map and the one
    artifact it names, both regular files, and a map of exactly the shape `map_text` writes."""
    entries = sorted(directory.iterdir())
    if any(entry.is_symlink() or not entry.is_file() for entry in entries):
        raise Refused("the staged tree holds an entry that is not a regular file")
    try:
        text = (directory / MAP_NAME).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"the staged map is unreadable: {error}") from error
    key, name = parse_map(text)
    if [entry.name for entry in entries] != sorted([name, MAP_NAME]):
        raise Refused("the staged tree is not exactly the map and the artifact it names")
    if (directory / name).stat().st_size == 0:
        raise Refused("the staged index is empty")
    return key, name


def main(argv: list[str]) -> int:
    try:
        match argv:
            case ["key", trace]:
                print(key_of_trace(pathlib.Path(trace)))
            case ["scope", loogle_rev, root]:
                print(scope(loogle_rev, root))
            case ["map-url", endpoint, scope_, key]:
                print(map_url(endpoint, scope_, key))
            case ["map-name", path, key]:
                print(map_name(pathlib.Path(path), key))
            case ["stage", index, content_hash, key, directory]:
                print(stage(pathlib.Path(index), content_hash, key, pathlib.Path(directory)))
            case ["check", directory]:
                print(*check(pathlib.Path(directory)))
            case _:
                print(__doc__, file=sys.stderr)
                return 2
    except Refused as error:
        print(f"::error::loogle index: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
