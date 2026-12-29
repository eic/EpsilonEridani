#!/usr/bin/env python3
"""A Model Context Protocol server with one tool: Loogle over a prebuilt index.

    loogle_mcp.py --loogle BIN --index FILE --project DIR [--lean-lib DIR]
                  [--module Mathlib] [--max-results 30]

It speaks MCP over stdio (one JSON-RPC message per line) and keeps one Loogle process running
in `--interactive --index-mode read` mode. `scripts/loogle-setup.sh` builds BIN, fetches FILE
and prints an MCP config that starts this server.

The server starts Loogle in the background, so a client's handshake is answered at once; the
first query waits for Loogle. With the build outputs in the page cache that takes seconds;
cold from disk it has taken minutes.

Loogle finds .olean files through LEAN_PATH, which this server sets itself from the build
outputs under DIR (the project's and each package's) and the toolchain's own library. It does
not go through `lake env`, which may check out packages as a side effect.

Only the standard library is used, so the server runs wherever Python 3 does.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
import threading

PROTOCOL_VERSION = "2025-06-18"
READY = "Loogle is ready."
TOOL = {
    "name": "loogle",
    "description": (
        "Search the pinned Mathlib for declarations with Loogle. A query is a list of "
        "comma-separated filters, all of which must hold: a constant the statement mentions "
        "(`Real.sin`), a substring of the name in quotes (`\"differ\"`), a subexpression "
        "pattern (`_ * (_ ^ _)`, `Real.sqrt ?a * Real.sqrt ?a`), or a conclusion pattern "
        "(`|- tsum _ = _ * tsum _`). Covers Mathlib only: not the project, Physlib or "
        "TauCeti, so no hit here does not show that a declaration is missing from those; "
        "search them another way. A hit is a lead; confirm it with `#check` or by reading "
        "the source."
    ),
    "inputSchema": {
        "type": "object",
        "properties": {
            "query": {"type": "string", "description": "The Loogle query."},
            "max_results": {
                "type": "integer",
                "minimum": 1,
                "description": "Return at most this many hits (default: the server's limit).",
            },
        },
        "required": ["query"],
        "additionalProperties": False,
    },
}


def lean_path(project: pathlib.Path, lean_lib: str | None) -> str:
    """Every build-output library under the project, then the toolchain's own.

    Setting LEAN_PATH replaces Loogle's built-in search path, so the toolchain's library
    (`Init` and the rest of core) has to be on it: `lean_lib` if given, else what `lean`
    reports when it is on PATH.
    """
    found = [project / ".lake" / "build" / "lib" / "lean"]
    packages = project / ".lake" / "packages"
    if packages.is_dir():
        found += sorted(p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir())
    paths = [str(p) for p in found if p.is_dir()]
    if lean_lib:
        return os.pathsep.join(paths + [lean_lib])
    try:
        libdir = subprocess.run(
            ["lean", "--print-libdir"], cwd=project, capture_output=True, text=True, timeout=120
        )
        if libdir.returncode == 0 and libdir.stdout.strip():
            paths.append(libdir.stdout.strip())
    except (OSError, subprocess.SubprocessError):
        pass  # Loogle then fails to find `Init`, and says so on the first query.
    return os.pathsep.join(paths)


class Loogle:
    """One interactive Loogle process, started in the background and queried one at a time."""

    def __init__(self, argv: list[str], env: dict[str, str]):
        self.argv, self.env = argv, env
        self.lock = threading.Lock()
        self.ready = threading.Event()
        self.failure: str | None = None
        self.process: subprocess.Popen[str] | None = None
        threading.Thread(target=self._start, daemon=True).start()

    def _start(self) -> None:
        try:
            self.process = subprocess.Popen(
                self.argv, env=self.env, text=True, bufsize=1,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            assert self.process.stdout is not None
            seen: list[str] = []
            for line in self.process.stdout:
                if line.strip() == READY:
                    break
                seen.append(line.rstrip())
            else:
                assert self.process.stderr is not None
                seen += self.process.stderr.read().splitlines()
                detail = " ".join(seen)[:600] or "no output"
                self.failure = (
                    f"The loogle tool is unavailable; Loogle did not start: {detail} "
                    "(for the operator: scripts/loogle-setup.sh sets it up again after a bump)"
                )
        except OSError as error:
            self.failure = f"Loogle could not be run: {error}"
        finally:
            self.ready.set()

    def query(self, text: str) -> dict:
        self.ready.wait()
        if self.failure:
            raise RuntimeError(self.failure)
        assert self.process and self.process.stdin and self.process.stdout
        with self.lock:
            try:
                self.process.stdin.write(" ".join(text.split()) + "\n")
                self.process.stdin.flush()
                line = self.process.stdout.readline()
            except OSError as error:
                raise RuntimeError(f"Loogle stopped: {error}") from error
        if not line:
            raise RuntimeError("Loogle stopped without answering")
        return json.loads(line)


def render(answer: dict, limit: int) -> tuple[str, bool]:
    """The text of a tool result and whether it is an error."""
    if "error" in answer:
        text = answer["error"]
        if answer.get("suggestions"):
            text += "\nDid you mean: " + "; ".join(answer["suggestions"])
        return text, True
    hits = answer.get("hits") or []
    lines = [str(answer.get("header", "")).strip()]
    for hit in hits[:limit]:
        lines.append(f"{hit.get('name')} {str(hit.get('type', '')).strip()}  [{hit.get('module')}]")
    if len(hits) > limit:
        lines.append(f"({len(hits) - limit} more not shown; narrow the query or raise max_results)")
    return "\n".join(lines), False


def handle(message: dict, loogle: Loogle, limit: int) -> dict | None:
    """The reply to one JSON-RPC message, or None for a notification."""
    method, ident = message.get("method"), message.get("id")
    if ident is None:
        return None
    params = message.get("params") or {}

    def result(value: dict) -> dict:
        return {"jsonrpc": "2.0", "id": ident, "result": value}

    if method == "initialize":
        return result({
            "protocolVersion": params.get("protocolVersion") or PROTOCOL_VERSION,
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "loogle", "version": "1"},
        })
    if method == "ping":
        return result({})
    if method == "tools/list":
        return result({"tools": [TOOL]})
    if method == "tools/call":
        arguments = params.get("arguments") or {}
        query, wanted = arguments.get("query"), arguments.get("max_results", limit)
        if params.get("name") != TOOL["name"] or not isinstance(query, str) or not query.strip():
            text, failed = "expected the tool `loogle` with a non-empty string `query`", True
        elif not isinstance(wanted, int) or isinstance(wanted, bool) or wanted < 1:
            text, failed = "`max_results` must be a positive integer", True
        else:
            try:
                text, failed = render(loogle.query(query), wanted)
            except (RuntimeError, ValueError) as error:
                text, failed = str(error), True
        return result({"content": [{"type": "text", "text": text}], "isError": failed})
    return {"jsonrpc": "2.0", "id": ident,
            "error": {"code": -32601, "message": f"method not found: {method}"}}


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--loogle", required=True, help="the Loogle executable")
    parser.add_argument("--index", required=True, help="the index file for the project's pins")
    parser.add_argument("--project", required=True, help="a checkout with the build outputs")
    parser.add_argument("--lean-lib", help="the toolchain's library directory "
                        "(`lean --print-libdir`); default: ask `lean` on PATH")
    parser.add_argument("--module", default="Mathlib", help="the indexed root module")
    parser.add_argument("--max-results", type=int, default=30, help="hits returned by default")
    args = parser.parse_args(argv)

    project = pathlib.Path(args.project).resolve()
    env = dict(os.environ, LEAN_PATH=lean_path(project, args.lean_lib))
    loogle = Loogle(
        [args.loogle, "--json", "--interactive", "--module", args.module,
         "--index-mode", "read", "--index-file", args.index],
        env,
    )
    for line in sys.stdin:
        if not line.strip():
            continue
        try:
            reply = handle(json.loads(line), loogle, args.max_results)
        except (ValueError, AttributeError):
            reply = {"jsonrpc": "2.0", "id": None,
                     "error": {"code": -32700, "message": "parse error"}}
        if reply is not None:
            sys.stdout.write(json.dumps(reply, ensure_ascii=False) + "\n")
            sys.stdout.flush()
    if loogle.process and loogle.process.poll() is None:
        loogle.process.terminate()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
