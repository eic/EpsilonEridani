#!/usr/bin/env python3
"""Tests for scripts/physlib_search_index.py and scripts/physlib-search-setup.sh, with a local
HTTP server for the bucket and a stand-in for the installed LeanExplore. The install itself
(pip, the network) is not exercised here.

Run with: python3 scripts/test_physlib_search.py
"""

import functools
import hashlib
import http.server
import io
import json
import os
import pathlib
import subprocess
import sys
import tarfile
import tempfile
import threading
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import physlib_search_index as index  # noqa: E402

WORKFLOW = HERE.parent / ".github/workflows/physlib-search-index.yml"
REF = "a" * 40


def archive(path: pathlib.Path, members: list[tarfile.TarInfo | tuple[str, bytes]]) -> dict:
    """Write a .tar.gz of `members` and return its published description for REF."""
    with tarfile.open(path, "w:gz") as tar:
        for member in members:
            if isinstance(member, tarfile.TarInfo):
                tar.addfile(member)
            else:
                info = tarfile.TarInfo(member[0])
                info.size = len(member[1])
                tar.addfile(info, io.BytesIO(member[1]))
    data = path.read_bytes()
    return {"physlib_ref": REF, "sha256": hashlib.sha256(data).hexdigest(), "size": len(data)}


GOOD = [("./lean_explore.db", b"database"), ("./text_index/a.bin", b"x")]


class Index(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.dir = pathlib.Path(self.tmp.name)

    def unpack(self, members, edit=lambda description: None, ref=REF):
        description = archive(self.dir / "a.tar.gz", members)
        edit(description)
        (self.dir / "d.json").write_text(json.dumps(description))
        index.unpack(self.dir / "d.json", ref, self.dir / "a.tar.gz", self.dir / "out")

    def test_ref_is_the_single_physlib_pin(self):
        manifest = self.dir / "lake-manifest.json"
        manifest.write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "b" * 40},
                                                     {"name": "Physlib", "rev": REF}]}))
        self.assertEqual(index.physlib_ref(manifest), REF)
        for packages in ([], [{"name": "Physlib", "rev": "main"}],
                         [{"name": "Physlib", "rev": REF}] * 2):
            manifest.write_text(json.dumps({"packages": packages}))
            with self.assertRaises(index.Refused):
                index.physlib_ref(manifest)

    def test_the_project_manifest_pins_physlib(self):
        self.assertRegex(index.physlib_ref(HERE.parent / "lake-manifest.json"), r"\A[0-9a-f]{40}\Z")

    def test_a_good_archive_is_unpacked(self):
        self.unpack(GOOD)
        self.assertEqual((self.dir / "out/lean_explore.db").read_bytes(), b"database")
        self.assertEqual((self.dir / "out/text_index/a.bin").read_bytes(), b"x")

    def test_an_archive_that_is_not_the_described_one_is_refused(self):
        for edit in (lambda d: d.update(sha256="0" * 64), lambda d: d.update(size=d["size"] + 1),
                     lambda d: d.update(physlib_ref="b" * 40), lambda d: d.pop("sha256")):
            with self.assertRaises(index.Refused):
                self.unpack(GOOD, edit)
            self.assertFalse((self.dir / "out").exists())

    def test_entries_other_than_plain_files_below_the_destination_are_refused(self):
        link = tarfile.TarInfo("./link")
        link.type, link.linkname = tarfile.SYMTYPE, "/etc/passwd"
        for bad in (link, ("../escape", b"x"), ("/absolute", b"x"), ("./a/../../b", b"x")):
            with self.assertRaises(index.Refused):
                self.unpack(GOOD + [bad])
            self.assertFalse((self.dir / "out").exists())
        self.assertFalse((self.dir / "escape").exists())

    def test_an_archive_with_no_database_is_refused(self):
        with self.assertRaises(index.Refused):
            self.unpack([("./other", b"x")])


class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


class Setup(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = pathlib.Path(self.tmp.name)
        pins = dict(line.split()[:2] for line in WORKFLOW.read_text().splitlines()
                    if line.startswith(("  LEAN_EXPLORE_REV:", "  BUCKET_PREFIX:")))
        self.rev, prefix = pins["LEAN_EXPLORE_REV:"], pins["BUCKET_PREFIX:"]
        self.objects = root / "bucket/artifacts" / prefix
        self.objects.mkdir(parents=True)
        self.project = root / "project"
        self.project.mkdir()
        (self.project / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"name": "Physlib", "rev": REF}]}))
        # An install that is already there: a `python` that records how it was called.
        self.home = root / "home"
        venv = self.home / self.rev[:12]
        (venv / "bin").mkdir(parents=True)
        (venv / ".installed").touch()
        self.calls = root / "calls"
        python = venv / "bin/python"
        python.write_text(f'#!/bin/sh\necho "$HF_HOME" >> "{self.calls}"\ncat > /dev/null\n')
        python.chmod(0o755)
        handler = functools.partial(Quiet, directory=str(root / "bucket"))
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.env = dict(os.environ, LEAN_EXPLORE_HOME=str(self.home),
                        PHYSLIB_SEARCH_INDEX_DIR=str(root / "indices"), NO_PROXY="127.0.0.1",
                        no_proxy="127.0.0.1",
                        PUBLIC_ARTIFACT_ENDPOINT=f"http://127.0.0.1:{server.server_port}/artifacts")
        self.indices = root / "indices"

    def publish(self, members=GOOD, edit=lambda description: None):
        description = archive(self.objects / f"{REF}.tar.gz", members)
        edit(description)
        (self.objects / f"{REF}.json").write_text(json.dumps(description))

    def run_setup(self) -> subprocess.CompletedProcess:
        return subprocess.run(["bash", str(HERE / "physlib-search-setup.sh"), str(self.project)],
                              env=self.env, capture_output=True, text=True, timeout=120)

    def test_fetches_the_pinned_index_once_and_prints_an_offline_absolute_config(self):
        self.publish()
        proc = self.run_setup()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        server = json.loads(proc.stdout)["mcpServers"]["lean-explore"]
        self.assertEqual(server["command"], str(self.home / self.rev[:12] / "bin/python"))
        data = self.indices / REF
        self.assertEqual(server["args"], ["-m", "lean_explore.mcp.server", "--backend", "local",
                                          "--data-dir", str(data)])
        self.assertEqual((data / "lean_explore.db").read_bytes(), b"database")
        hf_home = str(self.home / "huggingface")
        self.assertEqual(server["env"], {"HF_HOME": hf_home, "HF_HUB_OFFLINE": "1",
                                         "LEAN_EXPLORE_RANKING": "fusion"})
        # The model is downloaded to where the config says it is.
        self.assertEqual(self.calls.read_text().split(), [hf_home])
        # A second run needs no bucket and prints the same config.
        (self.objects / f"{REF}.json").unlink()
        again = self.run_setup()
        self.assertEqual((again.returncode, again.stdout), (0, proc.stdout))
        self.assertEqual([path.name for path in self.indices.iterdir()], [REF])

    def test_no_published_index_is_exit_3_with_no_config(self):
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (3, ""))

    def test_an_archive_that_is_not_the_described_one_is_refused(self):
        self.publish(edit=lambda description: description.update(sha256="0" * 64))
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (1, ""))
        self.assertFalse((self.indices / REF).exists())
        self.assertEqual([path.name for path in self.indices.iterdir()], [])


if __name__ == "__main__":
    unittest.main()
