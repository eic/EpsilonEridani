#!/usr/bin/env python3
"""Tests for scripts/loogle_mcp.py and scripts/loogle-setup.sh, with stand-ins for Loogle,
Lake and git: no Lean toolchain and no network.

Run with: python3 scripts/test_loogle_mcp.py
"""
from __future__ import annotations

import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
SERVER = HERE / "loogle_mcp.py"
SETUP = HERE / "loogle-setup.sh"
WORKFLOW = HERE.parent / ".github" / "workflows" / "loogle-index.yml"

# Answers like Loogle's `--json --interactive`: a ready line, then one JSON line per query.
FAKE_LOOGLE = r'''#!/usr/bin/env python3
import json, os, sys
if os.environ.get("FAKE_LOOGLE_FAILS"):
    sys.stderr.write("index is out of date\n"); sys.exit(1)
open(os.environ["FAKE_LOOGLE_LOG"], "w").write(json.dumps(
    {"argv": sys.argv[1:], "LEAN_PATH": os.environ.get("LEAN_PATH")}))
print("Loogle is ready.", flush=True)
for line in sys.stdin:
    query = line.strip()
    if query == "bad":
        answer = {"error": "unexpected token", "suggestions": ["good"]}
    else:
        answer = {"header": f"Found 3 for {query}.", "hits": [
            {"name": f"Foo.bar{i}", "type": " : True", "module": "Mathlib.Foo"} for i in range(3)]}
    print(json.dumps(answer), flush=True)
'''


def executable(path: pathlib.Path, text: str) -> pathlib.Path:
    path.write_text(text)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


class Server(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = pathlib.Path(self.tmp.name)
        self.project = root / "project"
        (self.project / ".lake/packages/mathlib/.lake/build/lib/lean").mkdir(parents=True)
        (self.project / ".lake/packages/unbuilt").mkdir()
        self.log = root / "loogle.json"
        self.loogle = executable(root / "loogle", FAKE_LOOGLE)
        self.env = dict(os.environ, FAKE_LOOGLE_LOG=str(self.log))

    def session(self, *messages: dict, env: dict | None = None) -> list[dict]:
        proc = subprocess.run(
            [sys.executable, str(SERVER), "--loogle", str(self.loogle), "--index", "/idx",
             "--project", str(self.project), "--max-results", "2"],
            input="".join(json.dumps(m) + "\n" for m in messages),
            env=env or self.env, capture_output=True, text=True, timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return [json.loads(line) for line in proc.stdout.splitlines()]

    def call(self, arguments: dict, name: str = "loogle", **kwargs) -> dict:
        request = {"jsonrpc": "2.0", "id": 7, "method": "tools/call",
                   "params": {"name": name, "arguments": arguments}}
        (reply,) = self.session(request, **kwargs)
        self.assertEqual(reply["id"], 7)
        return reply["result"]

    def test_handshake_lists_the_one_tool_and_ignores_notifications(self):
        replies = self.session(
            {"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2024-11-05"}},
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list"},
            {"jsonrpc": "2.0", "id": 3, "method": "resources/list"},
        )
        self.assertEqual([r["id"] for r in replies], [1, 2, 3])
        self.assertEqual(replies[0]["result"]["protocolVersion"], "2024-11-05")
        self.assertEqual([t["name"] for t in replies[1]["result"]["tools"]], ["loogle"])
        self.assertEqual(replies[2]["error"]["code"], -32601)

    def test_a_query_reaches_loogle_and_hits_are_capped(self):
        result = self.call({"query": "Real.sqrt  ?x\n* ?x"})
        self.assertFalse(result["isError"])
        text = result["content"][0]["text"]
        self.assertIn("Found 3 for Real.sqrt ?x * ?x.", text)  # one line reaches Loogle
        self.assertIn("Foo.bar1 : True  [Mathlib.Foo]", text)
        self.assertNotIn("Foo.bar2", text)
        self.assertIn("1 more not shown", text)
        self.assertIn("Foo.bar2", self.call({"query": "x", "max_results": 3})["content"][0]["text"])

    def test_loogle_is_started_read_only_with_the_projects_build_outputs(self):
        self.call({"query": "x"})
        seen = json.loads(self.log.read_text())
        self.assertEqual(seen["argv"], ["--json", "--interactive", "--module", "Mathlib",
                                        "--index-mode", "read", "--index-file", "/idx"])
        paths = seen["LEAN_PATH"].split(os.pathsep)
        self.assertEqual(
            paths[0], str(self.project.resolve() / ".lake/packages/mathlib/.lake/build/lib/lean"))
        self.assertFalse(any("unbuilt" in p for p in paths))

    def test_errors_come_back_as_tool_errors(self):
        bad = self.call({"query": "bad"})
        self.assertTrue(bad["isError"])
        self.assertIn("Did you mean: good", bad["content"][0]["text"])
        for arguments, name in (({}, "loogle"), ({"query": "x"}, "other"),
                                ({"query": "x", "max_results": 0}, "loogle")):
            self.assertTrue(self.call(arguments, name)["isError"])

    def test_a_loogle_that_does_not_start_is_reported_on_the_call(self):
        result = self.call({"query": "x"}, env=dict(self.env, FAKE_LOOGLE_FAILS="1"))
        self.assertTrue(result["isError"])
        self.assertIn("index is out of date", result["content"][0]["text"])
        self.assertIn("loogle-setup.sh", result["content"][0]["text"])

    def test_a_given_toolchain_library_ends_the_search_path(self):
        request = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                   "params": {"name": "loogle", "arguments": {"query": "x"}}}
        subprocess.run(
            [sys.executable, str(SERVER), "--loogle", str(self.loogle), "--index", "/idx",
             "--project", str(self.project), "--lean-lib", "/toolchain/lib/lean"],
            input=json.dumps(request) + "\n", env=self.env, capture_output=True, text=True,
            timeout=120, check=True,
        )
        paths = json.loads(self.log.read_text())["LEAN_PATH"].split(os.pathsep)
        self.assertEqual(paths[-1], "/toolchain/lib/lean")


class Setup(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = pathlib.Path(self.tmp.name)
        # A copy of scripts/ beside a copy of the workflow, with stand-ins for the fetch script,
        # git and lake.
        (root / "repo/scripts").mkdir(parents=True)
        (root / "repo/.github/workflows").mkdir(parents=True)
        (root / "repo/.github/workflows/loogle-index.yml").write_text(WORKFLOW.read_text())
        self.setup = root / "repo/scripts/loogle-setup.sh"
        self.setup.write_text(SETUP.read_text())
        (root / "repo/scripts/loogle_mcp.py").write_text("")
        for shared in ("loogle-build.sh", "loogle_index.py"):
            (root / "repo/scripts" / shared).write_text((HERE / shared).read_text())
        self.fetch = root / "repo/scripts/loogle-index-get.sh"
        self.fetch.write_text('echo "$@" > "$CALLS/fetch"; echo /cache/x.loogle-index\n')
        self.project = root / "project"
        self.project.mkdir()
        (self.project / "lean-toolchain").write_text("leanprover/lean4:v4.99.0\n")
        self.calls = root / "calls"
        self.calls.mkdir()
        bin_dir = root / "bin"
        bin_dir.mkdir()
        executable(bin_dir / "git", '#!/usr/bin/env bash\necho "$@" >> "$CALLS/git"\n'
                   'case "$*" in *rev-parse*) echo "$REV" ;; esac\n')
        (root / "lib").mkdir()
        executable(bin_dir / "lean", f'#!/usr/bin/env bash\necho "{root}/lib"\n')
        executable(bin_dir / "lake", '#!/usr/bin/env bash\n'
                   'echo "$ELAN_TOOLCHAIN $LAKE_ARTIFACT_CACHE $*" >> "$CALLS/lake"\n'
                   'mkdir -p .lake/build/bin && printf "#!/bin/sh\\n" > .lake/build/bin/loogle '
                   '&& chmod +x .lake/build/bin/loogle\n')
        self.rev = next(line.split()[1] for line in WORKFLOW.read_text().splitlines()
                        if line.startswith("  LOOGLE_REV:"))
        self.env = dict(os.environ, PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
                        CALLS=str(self.calls), REV=self.rev, LOOGLE_HOME=str(root / "home"))

    def run_setup(self, **env) -> subprocess.CompletedProcess:
        return subprocess.run(["bash", str(self.setup), str(self.project)],
                              env=dict(self.env, **env), capture_output=True, text=True, timeout=120)

    def test_builds_the_pinned_loogle_once_and_prints_an_absolute_config(self):
        proc = self.run_setup()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        server = json.loads(proc.stdout)["mcpServers"]["loogle"]
        self.assertTrue(os.path.isabs(server["command"]))
        args = dict(zip(server["args"][1::2], server["args"][2::2]))
        self.assertTrue(server["args"][0].endswith("scripts/loogle_mcp.py"))
        self.assertEqual(args["--index"], "/cache/x.loogle-index")
        self.assertEqual(args["--project"], str(self.project.resolve()))
        self.assertEqual(args["--module"], "Mathlib")
        self.assertTrue(args["--lean-lib"].endswith("/lib"))
        self.assertIn(f"{self.rev[:12]}-leanprover_lean4_v4.99.0", args["--loogle"])
        self.assertTrue(os.access(args["--loogle"], os.X_OK))
        self.assertIn(f"https://github.com/nomeata/loogle.git {self.rev}",
                      (self.calls / "git").read_text())
        self.assertEqual((self.calls / "lake").read_text(),
                         "leanprover/lean4:v4.99.0 false build loogle\n")
        self.assertEqual((self.calls / "fetch").read_text().split()[1:], [self.rev, "Mathlib"])
        # A second run finds the build and prints the same config.
        again = self.run_setup()
        self.assertEqual(again.stdout, proc.stdout)
        self.assertEqual(len((self.calls / "lake").read_text().splitlines()), 1)

    def test_no_published_index_is_exit_3_with_no_config(self):
        self.fetch.write_text("exit 3\n")
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (3, ""))

    def test_a_root_module_the_naming_contract_refuses_is_refused(self):
        workflow = self.setup.parent.parent / ".github/workflows/loogle-index.yml"
        text = workflow.read_text()
        workflow.write_text(text.replace("  ROOT_MODULE: Mathlib", "  ROOT_MODULE: Mathlib.Data"))
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (1, ""))
        self.assertFalse((self.calls / "git").exists())

    def test_a_different_commit_than_the_pin_is_refused(self):
        proc = self.run_setup(REV="0" * 40)
        self.assertEqual((proc.returncode, proc.stdout), (1, ""))
        self.assertFalse((self.calls / "lake").exists())


if __name__ == "__main__":
    unittest.main()
