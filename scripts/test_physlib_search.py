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
import textwrap
import threading
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import physlib_search_index as index  # noqa: E402

WORKFLOW = HERE.parent / ".github/workflows/physlib-search-index.yml"
REF = "a" * 40
COMMIT = "c" * 40
TAUCETI = "7" * 40
MATHLIB = "3" * 40
REPOSITORY = "https://github.com/eic/EpsilonEridani"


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
        index.unpack(self.dir / "d.json", "physlib", ref, self.dir / "a.tar.gz", self.dir / "out")

    def manifest(self) -> pathlib.Path:
        manifest = self.dir / "lake-manifest.json"
        manifest.write_text(json.dumps({"packages": [{"name": "Physlib", "rev": REF},
                                                     {"name": "TauCeti", "rev": TAUCETI},
                                                     {"name": "mathlib", "rev": MATHLIB}]}))
        return manifest

    def test_the_physlib_plan_is_one_index_per_physlib_commit(self):
        plan = index.plan("physlib", self.manifest(), COMMIT, REPOSITORY)
        self.assertEqual((plan["name"], json.loads(plan["identity"])), (REF, {"physlib_ref": REF}))
        packages = json.loads(plan["registry"])["packages"]
        self.assertEqual([(package["name"], package["ref"]) for package in packages], [("physlib", REF)])
        # Each value is one line of $GITHUB_OUTPUT.
        self.assertFalse([value for value in plan.values() if "\n" in value])

    def test_the_project_plan_adds_the_project_at_its_commit_under_one_name(self):
        plan = index.plan("project", self.manifest(), COMMIT, REPOSITORY)
        self.assertEqual((plan["name"], json.loads(plan["identity"])),
                         ("main", {"commit": COMMIT, "physlib_ref": REF}))
        packages = json.loads(plan["registry"])["packages"]
        self.assertEqual([(package["name"], package["ref"], package["repo"]) for package in packages],
                         [("physlib", REF, "https://github.com/leanprover-community/physlib"),
                          ("epsiloneridani", COMMIT, REPOSITORY)])
        self.assertEqual(packages[1]["module_prefixes"], ["EpsilonEridani"])
        # The Physlib entry is the one the physlib scope indexes, so its embeddings are reused.
        self.assertEqual(packages[0], json.loads(
            index.plan("physlib", self.manifest(), COMMIT, REPOSITORY)["registry"])["packages"][0])

    def test_the_project_plan_takes_the_chosen_part_of_tauceti(self):
        for modules, count, transitive in (("transitive", "1", True), ("direct", "3", False)):
            plan = index.plan("project", self.manifest(), COMMIT, REPOSITORY, modules, count)
            self.assertEqual(json.loads(plan["identity"]),
                             {"commit": COMMIT, "physlib_ref": REF, "tauceti_ref": TAUCETI})
            packages = json.loads(plan["registry"])["packages"]
            # First, so that a name TauCeti and another package declare is TauCeti's: the
            # project imports TauCeti's modules, not PhyslibAlpha's copies of them.
            self.assertEqual([package["name"] for package in packages],
                             ["tauceti", "physlib", "epsiloneridani"])
            self.assertEqual((packages[0]["ref"], packages[0]["used_by"]),
                             (TAUCETI, {"packages": ["epsiloneridani"], "min_importers": int(count),
                                        "transitive": transitive}))
        # The physlib scope never holds it, whatever is chosen.
        plan = index.plan("physlib", self.manifest(), COMMIT, REPOSITORY, "transitive", "1")
        self.assertEqual(len(json.loads(plan["registry"])["packages"]), 1)
        for modules, count in (("all", "1"), ("transitive", "0"), ("direct", "x"), ("transitive", "")):
            with self.assertRaises(index.Refused):
                index.plan("project", self.manifest(), COMMIT, REPOSITORY, modules, count)

    def test_the_workflow_states_how_much_of_tauceti_is_indexed(self):
        chosen = dict(line.split()[:2] for line in WORKFLOW.read_text().splitlines()
                      if line.startswith(("  TAUCETI_MODULES:", "  TAUCETI_MIN_IMPORTERS:")))
        plan = index.plan("project", HERE.parent / "lake-manifest.json", COMMIT, REPOSITORY,
                          chosen["TAUCETI_MODULES:"], chosen["TAUCETI_MIN_IMPORTERS:"])
        self.assertIn("physlib_ref", json.loads(plan["identity"]))

    def test_the_mathlib_plan_is_mathlib_alone_named_by_its_commit(self):
        plan = index.plan("mathlib", self.manifest(), COMMIT, REPOSITORY, "transitive", "1")
        self.assertEqual((plan["name"], json.loads(plan["identity"])), (MATHLIB, {"mathlib_ref": MATHLIB}))
        self.assertEqual(json.loads(plan["registry"])["packages"], [
            {"name": "mathlib", "repo": "https://github.com/leanprover-community/mathlib4",
             "ref": MATHLIB, "licence": "Apache-2.0", "module_prefixes": ["Mathlib"]}])
        self.assertEqual(index.pinned(self.manifest(), "mathlib"), MATHLIB)
        # A description of another scope's index, or of another Mathlib commit, is refused.
        description = archive(self.dir / "a.tar.gz", GOOD)
        for identity in ({"physlib_ref": MATHLIB}, {"mathlib_ref": REF}):
            (self.dir / "d.json").write_text(json.dumps(description | identity))
            with self.assertRaises(index.Refused):
                index.unpack(self.dir / "d.json", "mathlib", MATHLIB, self.dir / "a.tar.gz", self.dir / "out")
        (self.dir / "d.json").write_text(json.dumps(description | {"mathlib_ref": MATHLIB}))
        index.unpack(self.dir / "d.json", "mathlib", MATHLIB, self.dir / "a.tar.gz", self.dir / "out")
        self.assertTrue((self.dir / "out/lean_explore.db").is_file())

    def test_a_plan_is_refused_for_anything_but_a_scope_a_commit_and_a_github_repository(self):
        for scope, commit, repository in (("batteries", COMMIT, REPOSITORY), ("project", "main", REPOSITORY),
                                          ("project", COMMIT, "https://example.org/a/b"),
                                          ("project", COMMIT, REPOSITORY + "/../x")):
            with self.assertRaises(index.Refused):
                index.plan(scope, self.manifest(), commit, repository)

    def test_same_compares_the_identifying_fields_only(self):
        published = self.dir / "main.json"
        published.write_text(json.dumps({"commit": COMMIT, "physlib_ref": REF, "sha256": "0" * 64, "size": 1}))
        identity = index.plan("project", self.manifest(), COMMIT, REPOSITORY)["identity"]
        self.assertTrue(index.same(published, identity))
        self.assertTrue(index.same(published, json.dumps({"physlib_ref": REF})))
        self.assertFalse(index.same(published, identity.replace(COMMIT, "d" * 40)))
        for bad in ("{}", "[]", "not json"):
            with self.assertRaises(index.Refused):
                index.same(published, bad)

    def test_a_project_index_is_checked_against_its_commit(self):
        description = archive(self.dir / "a.tar.gz", GOOD)
        del description["physlib_ref"]
        (self.dir / "d.json").write_text(json.dumps(description | {"commit": COMMIT}))
        self.assertEqual(index.project_commit(self.dir / "d.json"), COMMIT)
        with self.assertRaises(index.Refused):
            index.unpack(self.dir / "d.json", "project", "d" * 40, self.dir / "a.tar.gz", self.dir / "out")
        index.unpack(self.dir / "d.json", "project", COMMIT, self.dir / "a.tar.gz", self.dir / "out")
        self.assertTrue((self.dir / "out/lean_explore.db").is_file())
        (self.dir / "d.json").write_text(json.dumps(description | {"commit": "main"}))
        with self.assertRaises(index.Refused):
            index.project_commit(self.dir / "d.json")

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


class RestoreStep(unittest.TestCase):
    """The step of the workflow that restores the published index, run on a local bucket."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.dir = pathlib.Path(self.tmp.name)
        self.bucket = self.dir / "bucket"
        self.data = self.dir / "work/data"
        self.data.mkdir(parents=True)
        # The step calls `python`, which a runner has and a developer's machine may not.
        (self.dir / "bin").mkdir()
        (self.dir / "bin/python").symlink_to(sys.executable)
        step = WORKFLOW.read_text().split("      - name: Restore the published index\n")[1]
        self.script = textwrap.dedent(step.split("        run: |\n")[1].split("\n\n      #")[0])

    def publish(self, prefix, name, pointer, members, **description):
        (self.bucket / prefix).mkdir(parents=True)
        described = archive(self.bucket / prefix / f"{name}.tar.gz", members) | description
        (self.bucket / prefix / pointer).write_text(json.dumps(described))

    def restore(self, scope):
        env = os.environ | {"SCOPE": scope, "PUBLIC_ENDPOINT": self.bucket.as_uri(), "BUCKET_PREFIX": "physlib",
                            "PROJECT_BUCKET_PREFIX": "project", "MATHLIB_BUCKET_PREFIX": "mathlib",
                            "PATH": f"{self.dir / 'bin'}:{os.environ['PATH']}"}
        proc = subprocess.run(["bash", "-e", "-c", self.script], cwd=self.data.parent, env=env,
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return {str(path.relative_to(self.data)): path.read_bytes()
                for path in self.data.rglob("*") if path.is_file()}

    def save(self):
        """Put a saved unfinished run in place: its own extraction and the index it restored."""
        for name, content in {"20260101_000000/lean_explore.db": b"unfinished",
                              "00000000_000000/lean_explore.db": b"older index",
                              "00000000_000000/older_file": b"x"}.items():
            (self.data / name).parent.mkdir(exist_ok=True)
            (self.data / name).write_bytes(content)

    def test_the_published_index_is_restored_beside_an_unfinished_run(self):
        for scope, name, pointer in (("project", "main", "main.json"), ("mathlib", MATHLIB, "latest.json")):
            with self.subTest(scope=scope):
                self.publish(scope, name, pointer, GOOD, mathlib_ref=MATHLIB)
                self.save()
                self.assertEqual(self.restore(scope), {
                    "20260101_000000/lean_explore.db": b"unfinished",
                    "00000000_000000/lean_explore.db": b"database",
                    "00000000_000000/text_index/a.bin": b"x"})

    def test_an_unfinished_run_is_kept_when_no_index_is_published(self):
        self.save()
        self.assertEqual(self.restore("mathlib")["20260101_000000/lean_explore.db"], b"unfinished")

    def test_the_first_project_index_starts_from_the_physlib_one(self):
        self.publish("physlib", REF, "latest.json", GOOD)
        self.assertEqual(self.restore("project")["00000000_000000/lean_explore.db"], b"database")


class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


class Setup(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = pathlib.Path(self.tmp.name)
        pins = dict(line.split()[:2] for line in WORKFLOW.read_text().splitlines()
                    if line.startswith(("  LEAN_EXPLORE_REV:", "  BUCKET_PREFIX:", "  PROJECT_BUCKET_PREFIX:",
                                        "  MATHLIB_BUCKET_PREFIX:")))
        self.rev, prefix = pins["LEAN_EXPLORE_REV:"], pins["BUCKET_PREFIX:"]
        self.objects = root / "bucket/artifacts" / prefix
        self.objects.mkdir(parents=True)
        self.project_objects = root / "bucket/artifacts" / pins["PROJECT_BUCKET_PREFIX:"]
        self.project_objects.mkdir(parents=True)
        self.mathlib_objects = root / "bucket/artifacts" / pins["MATHLIB_BUCKET_PREFIX:"]
        self.mathlib_objects.mkdir(parents=True)
        self.project = root / "project"
        self.project.mkdir()
        (self.project / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"name": "Physlib", "rev": REF}, {"name": "mathlib", "rev": MATHLIB}]}))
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

    def publish_project(self, commit=COMMIT, edit=lambda description: None, physlib=REF):
        description = archive(self.project_objects / "main.tar.gz", GOOD + [("./commit", commit.encode())])
        description = {"commit": commit} | description | {"physlib_ref": physlib}
        edit(description)
        (self.project_objects / "main.json").write_text(json.dumps(description))

    def publish_mathlib(self, ref=MATHLIB):
        description = archive(self.mathlib_objects / f"{ref}.tar.gz", GOOD) | {"mathlib_ref": ref}
        (self.mathlib_objects / f"{ref}.json").write_text(json.dumps(description))

    def test_mathlib_is_an_index_and_a_server_of_its_own(self):
        self.assertEqual(self.run_setup("--mathlib").returncode, 3)
        self.publish()
        self.publish_mathlib()
        proc = self.run_setup("--mathlib")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        servers = json.loads(proc.stdout)["mcpServers"]
        # Another name than the other indices' server, so that the two configs can be merged.
        self.assertEqual(list(servers), ["lean-explore-mathlib"])
        data = self.indices / f"mathlib-{MATHLIB}"
        self.assertEqual(servers["lean-explore-mathlib"]["args"][-1], str(data))
        self.assertTrue((data / "lean_explore.db").is_file())
        # The Physlib index is fetched and kept beside it.
        physlib = json.loads(self.run_setup().stdout)["mcpServers"]
        self.assertEqual(list(physlib), ["lean-explore"])
        self.assertTrue((self.indices / REF / "lean_explore.db").is_file())
        # After two bumps the oldest Mathlib index is removed, and nothing else.
        for bump in ("4" * 40, "5" * 40):
            (self.project / "lake-manifest.json").write_text(json.dumps(
                {"packages": [{"name": "Physlib", "rev": REF}, {"name": "mathlib", "rev": bump}]}))
            self.publish_mathlib(bump)
            os.utime(data, (1, 1))
            self.assertEqual(self.run_setup("--mathlib").returncode, 0)
        self.assertEqual(sorted(path.name for path in self.indices.iterdir()),
                         sorted([REF, "mathlib-" + "4" * 40, "mathlib-" + "5" * 40]))

    def run_setup(self, *flags: str) -> subprocess.CompletedProcess:
        return subprocess.run(["bash", str(HERE / "physlib-search-setup.sh"), *flags, str(self.project)],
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
        self.assertNotIn("name_clashes.json", proc.stderr)
        # A second run needs no bucket and prints the same config.
        (self.objects / f"{REF}.json").unlink()
        again = self.run_setup()
        self.assertEqual((again.returncode, again.stdout), (0, proc.stdout))
        self.assertEqual([path.name for path in self.indices.iterdir()], [REF])

    def test_says_where_the_names_that_two_packages_declare_are_listed(self):
        self.publish(GOOD + [("./name_clashes.json", b'{"version": 1, "clashes": []}')])
        proc = self.run_setup()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn(str(self.indices / REF / "name_clashes.json"), proc.stderr)

    def test_the_workflow_reports_the_names_that_two_packages_declare(self):
        step = WORKFLOW.read_text().split("      - name: Report the names that two packages declare\n")[1]
        script = textwrap.dedent(step.split("<<'PY' | tee -a \"$GITHUB_STEP_SUMMARY\"\n")[1].split("\n          PY\n")[0])
        clash = {"name": "A.x", "package": "physlib", "module": "PhyslibAlpha.Copy",
                 "kept_package": "tauceti", "kept_module": "TauCeti.A"}
        odd = clash | {"name": "A.y", "module": "Bad | `module`"}
        listed = self.indices.parent / "name_clashes.json"
        listed.write_text(json.dumps({"version": 1, "clashes": [clash, clash | {"name": "A.z"}, odd]}))
        out = subprocess.run([sys.executable, "-", str(listed)], input=script, capture_output=True,
                             text=True, check=True).stdout
        self.assertIn("### 3 declarations are not in the index", out)
        self.assertIn("| 2 | `PhyslibAlpha.Copy` (physlib) | `TauCeti.A` (tauceti) |", out)
        # A name that is not a plain module name is counted and not printed.
        self.assertNotIn("Bad", out)
        listed.write_text('{"version": 1, "clashes": []}')
        out = subprocess.run([sys.executable, "-", str(listed)], input=script, capture_output=True,
                             text=True, check=True).stdout
        self.assertIn("### 0 declarations", out)
        self.assertNotIn("|", out)

    def test_no_published_index_is_exit_3_with_no_config(self):
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (3, ""))

    def test_an_archive_that_is_not_the_described_one_is_refused(self):
        self.publish(edit=lambda description: description.update(sha256="0" * 64))
        proc = self.run_setup()
        self.assertEqual((proc.returncode, proc.stdout), (1, ""))
        self.assertFalse((self.indices / REF).exists())
        self.assertEqual([path.name for path in self.indices.iterdir()], [])

    def test_with_project_the_newest_index_of_main_is_fetched_and_older_ones_are_removed(self):
        self.assertEqual(self.run_setup("--project").returncode, 3)
        commits = ["c" * 40, "d" * 40, "e" * 40]
        for count, commit in enumerate(commits, start=1):
            self.publish_project(commit)
            proc = self.run_setup("--project")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            data = self.indices / f"project-{commit}"
            self.assertEqual(json.loads(proc.stdout)["mcpServers"]["lean-explore"]["args"][-1], str(data))
            self.assertEqual((data / "commit").read_text(), commit)
            # This one and the one before it are kept.
            self.assertEqual(sorted(path.name for path in self.indices.iterdir()),
                             sorted(f"project-{kept}" for kept in commits[:count][-2:]))
            self.assertNotIn("another Physlib commit", proc.stderr)
        # The index of the pinned Physlib commit is another one, and is left alone.
        self.publish()
        self.assertEqual(self.run_setup().returncode, 0)
        self.assertEqual(self.run_setup("--project").returncode, 0)
        self.assertIn(REF, [path.name for path in self.indices.iterdir()])

    def test_with_project_an_index_of_another_physlib_commit_is_used_and_said(self):
        self.publish_project(physlib="b" * 40)
        proc = self.run_setup("--project")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("another Physlib commit", proc.stderr)

    def test_with_project_an_archive_that_is_not_the_described_one_is_read_again_then_refused(self):
        self.publish_project(edit=lambda description: description.update(sha256="0" * 64))
        proc = self.run_setup("--project")
        self.assertEqual((proc.returncode, proc.stdout), (1, ""))
        self.assertIn("reading it again", proc.stderr)
        self.assertEqual([path.name for path in self.indices.iterdir()], [])


if __name__ == "__main__":
    unittest.main()
