"""The Loogle index naming contract, and the fetch script against a local stand-in for the bucket.

Run with: python3 scripts/test_loogle_index.py
"""

import functools
import http.server
import json
import os
import pathlib
import stat
import subprocess
import tempfile
import threading
import unittest

import loogle_index

ROOT = pathlib.Path(__file__).resolve().parent.parent
GET = ROOT / "scripts/loogle-index-get.sh"
WORKFLOW = ROOT / ".github/workflows/loogle-index.yml"
REV = "9f11169aaebf1ed1e7dcc4077f2aafe0fcf66fd0"
KEY, HASH = "948158f1aa2f60c0", "8e8133a967897c26"


class Contract(unittest.TestCase):
    def test_scope_and_url(self):
        scope = loogle_index.scope(REV, "Mathlib")
        self.assertEqual(scope, "eic/EpsilonEridani/loogle/9f11169aaebf/x86_64-unknown-linux-gnu/Mathlib")
        self.assertEqual(loogle_index.map_url("https://h/revisions/", scope, KEY),
                         f"https://h/revisions/{scope}/{KEY}.jsonl")

    def test_refuses_values_that_could_leave_the_scope(self):
        for rev, root in ((REV[:12], "Mathlib"), (REV, "Mathlib/.."), (REV, "Mathlib.Data"), (REV, ""),
                          (REV.upper(), "Mathlib"), (REV + "/x", "Mathlib")):
            with self.assertRaises(loogle_index.Refused):
                loogle_index.scope(rev, root)
        for key in ("", "../" + KEY, KEY.upper(), KEY + "0", KEY[:-1] + "g"):
            with self.assertRaises(loogle_index.Refused):
                loogle_index.map_url("https://h", "a/b", key)
            with self.assertRaises(loogle_index.Refused):
                loogle_index.map_text(key, HASH)

    def test_key_of_trace(self):
        with tempfile.TemporaryDirectory() as tmp:
            trace = pathlib.Path(tmp) / "Mathlib.trace"
            trace.write_text(json.dumps({"depHash": KEY, "outputs": {}}))
            self.assertEqual(loogle_index.key_of_trace(trace), KEY)
            for bad in ("{}", "[]", "nope", json.dumps({"depHash": "../x"}), json.dumps({"depHash": 7})):
                trace.write_text(bad)
                with self.assertRaises(loogle_index.Refused):
                    loogle_index.key_of_trace(trace)
            with self.assertRaises(loogle_index.Refused):
                loogle_index.key_of_trace(pathlib.Path(tmp) / "absent.trace")

    def staged(self, tmp):
        index = pathlib.Path(tmp) / "index"
        index.write_bytes(b"index bytes")
        directory = pathlib.Path(tmp) / "staging"
        name = loogle_index.stage(index, HASH, KEY, directory)
        return directory, name

    def test_stage_then_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory, name = self.staged(tmp)
            self.assertEqual(name, f"{HASH}.loogle-index")
            self.assertEqual((directory / "outputs.jsonl").read_text(),
                             f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}","{HASH}.loogle-index"]\n')
            self.assertEqual(loogle_index.check(directory), (KEY, name))
            self.assertEqual(loogle_index.map_name(directory / "outputs.jsonl", KEY), name)
            with self.assertRaises(loogle_index.Refused):
                loogle_index.map_name(directory / "outputs.jsonl", "0" * 16)

    def test_check_refuses_anything_but_the_map_and_its_artifact(self):
        def spoil(change):
            with tempfile.TemporaryDirectory() as tmp:
                directory, name = self.staged(tmp)
                change(directory, name)
                with self.assertRaises(loogle_index.Refused):
                    loogle_index.check(directory)

        spoil(lambda d, n: (d / "extra").write_text("x"))
        spoil(lambda d, n: (d / "sub").mkdir())
        spoil(lambda d, n: (d / n).unlink())
        spoil(lambda d, n: (d / n).write_bytes(b""))
        spoil(lambda d, n: ((d / n).rename(d / "real"), (d / n).symlink_to(d / "real")))
        spoil(lambda d, n: (d / n).rename(d / f"{HASH}.ltar"))
        maps = (
            "",
            f'"{loogle_index.MAP_SCHEMA}"\n',
            f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}","../{HASH}.loogle-index"]\n',
            f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}","{HASH}.ltar"]\n',
            f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}","{HASH}.loogle-index"]\n["{KEY}","{HASH}.loogle-index"]\n',
            f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}",["{HASH}.loogle-index"]]\n',
            f'"other"\n["{KEY}","{HASH}.loogle-index"]\n',
        )
        for text in maps:
            spoil(lambda d, n, text=text: (d / "outputs.jsonl").write_text(text))


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


class Fetch(unittest.TestCase):
    """loogle-index-get.sh with a stand-in `lake` that performs the one download Lake would."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        tmp = pathlib.Path(self.tmp.name)
        self.project = tmp / "project"
        lib = self.project / ".lake/packages/mathlib/.lake/build/lib/lean"
        lib.mkdir(parents=True)
        (lib / "Mathlib.trace").write_text(json.dumps({"depHash": KEY}))
        self.scope = loogle_index.scope(REV, "Mathlib")
        self.bucket = tmp / "bucket"
        (self.bucket / "artifacts" / self.scope).mkdir(parents=True)
        (self.bucket / "revisions" / self.scope).mkdir(parents=True)
        (self.bucket / "artifacts" / self.scope / f"{HASH}.art").write_bytes(b"index bytes")
        self.map = self.bucket / "revisions" / self.scope / f"{KEY}.jsonl"
        self.map.write_text(loogle_index.map_text(KEY, HASH))
        handler = functools.partial(QuietHandler, directory=str(self.bucket))
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.addCleanup(self.server.server_close)
        self.addCleanup(self.server.shutdown)
        self.base = f"http://127.0.0.1:{self.server.server_address[1]}"
        bin_dir = tmp / "bin"
        bin_dir.mkdir()
        lake = bin_dir / "lake"
        # cache get <map> --service S --scope SCOPE: read the artifact endpoint from LAKE_CONFIG,
        # fetch the one artifact the map names into LAKE_CACHE_DIR/artifacts under its map name.
        lake.write_text(
            "#!/usr/bin/env bash\nset -euo pipefail\n"
            '[ "$1 $2" = "cache get" ] && [ "$4" = --service ] && [ "$6" = --scope ]\n'
            'printf "%s\\n" "$@" > "$LAKE_ARGS"\n'
            """endpoint="$(sed -n 's/^artifactEndpoint = "\\(.*\\)"$/\\1/p' "$LAKE_CONFIG")"\n"""
            """name="$(sed -n '2s/.*"\\([0-9a-f]*\\.loogle-index\\)".*/\\1/p' "$3")"\n"""
            'mkdir -p "$LAKE_CACHE_DIR/artifacts"\n'
            'curl -sSf "$endpoint/$7/${name%%.*}.art" -o "$LAKE_CACHE_DIR/artifacts/$name"\n'
        )
        lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
        self.env = dict(
            os.environ,
            PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
            PUBLIC_ARTIFACT_ENDPOINT=f"{self.base}/artifacts",
            PUBLIC_REVISION_ENDPOINT=f"{self.base}/revisions",
            LOOGLE_INDEX_DIR=str(tmp / "indices"),
            LAKE_ARGS=str(tmp / "lake-args"),
            NO_PROXY="127.0.0.1",
            no_proxy="127.0.0.1",
        )
        self.lake_args = tmp / "lake-args"

    def run_get(self, *args):
        return subprocess.run(["bash", str(GET), str(self.project), *args],
                              env=self.env, capture_output=True, text=True)

    def test_hit(self):
        proc = self.run_get(REV)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        index = pathlib.Path(proc.stdout.strip())
        self.assertEqual(index.name, f"{HASH}.loogle-index")
        self.assertEqual(index.read_bytes(), b"index bytes")
        self.assertEqual(self.lake_args.read_text().splitlines()[3:], ["--service", "epsiloneridani-public",
                                                                      "--scope", self.scope])

    def test_miss_is_status_3_and_never_reaches_lake(self):
        self.map.unlink()
        proc = self.run_get(REV)
        self.assertEqual(proc.returncode, 3, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertFalse(self.lake_args.exists())

    def test_another_loogle_commit_or_root_is_a_miss(self):
        self.assertEqual(self.run_get("0" * 40).returncode, 3)
        self.assertEqual(self.run_get(REV, "Aesop").returncode, 1)  # no build outputs for it

    def test_the_download_runs_under_the_shared_stall_limits(self):
        lake = pathlib.Path(self.env["PATH"].split(os.pathsep)[0]) / "lake"
        lake.write_text(lake.read_text() + 'cat "$CURL" > "$LAKE_ARGS.curl"\n')
        self.assertEqual(self.run_get(REV).returncode, 0)
        wrapper = pathlib.Path(str(self.lake_args) + ".curl").read_text()
        for limit in ("--connect-timeout 15", "--speed-limit 1024", "--speed-time 60", "--max-time 900"):
            self.assertIn(limit, wrapper)

    def test_a_failed_download_is_retried_then_reported(self):
        lake = pathlib.Path(self.env["PATH"].split(os.pathsep)[0]) / "lake"
        lake.write_text('#!/usr/bin/env bash\necho x >> "$LAKE_ARGS"\nexit 1\n')
        proc = self.run_get(REV)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, "")
        self.assertEqual(len(self.lake_args.read_text().splitlines()), 3)

    def test_a_map_of_any_other_shape_never_reaches_lake(self):
        other = "0" * 16
        for text in (loogle_index.map_text(other, HASH),
                     f'"{loogle_index.MAP_SCHEMA}"\n["{KEY}","../../x.loogle-index"]\n',
                     loogle_index.map_text(KEY, HASH) + f'["{other}","{HASH}.ltar"]\n',
                     "<html>not found</html>"):
            self.map.write_text(text)
            proc = self.run_get(REV)
            self.assertEqual(proc.returncode, 1, text)
            self.assertFalse(self.lake_args.exists(), text)


class Workflow(unittest.TestCase):
    def test_the_key_is_confined_to_one_step_of_the_publish_job(self):
        text = WORKFLOW.read_text()
        index_job, publish_job = text.split("\n  publish:\n")
        self.assertNotIn("secrets.", index_job)
        self.assertEqual(publish_job.count("secrets."), 1)
        upload = publish_job.split("- name: Publish the staged index")[1].split("\n      - name:")[0]
        self.assertIn("secrets.LAKE_CACHE_KEY", upload)
        # The key-bearing step runs no repository code and no Lean.
        for word in ("python3", "scripts/", "lake ", "lean "):
            self.assertNotIn(word, upload.split("run: |")[1], word)

    def test_loogle_is_pinned_by_full_commit(self):
        text = WORKFLOW.read_text()
        self.assertRegex(text, r"\n  LOOGLE_REV: [0-9a-f]{40}\n")
        # The build, and the check that the fetched commit is the pinned one, are the shared
        # script's: the workflow builds with it and with nothing else.
        self.assertIn('bash scripts/loogle-build.sh "$RUNNER_TEMP/loogle"', text)
        self.assertNotIn("lake build loogle", text)
        build = (ROOT / "scripts/loogle-build.sh").read_text()
        self.assertIn('rev-parse HEAD)" = "$LOOGLE_REV"', build)


if __name__ == "__main__":
    unittest.main()
