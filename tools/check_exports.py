"""Reproduce the local comparison of a trusted build. See PALOMAR.md.

Use this only for the repository and dependencies you have reviewed. This
script runs an existing build directly, without the registry's protection
against adversarial input. It neither submits nor publishes anything.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import time


# Lake/CLI/Check.lean, Lean 4.35.0-rc3, primitiveTargets.
PRIMITIVES = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()


def run(argv, **kwargs):
    print("Running", Path(argv[0]).name, argv[1], flush=True)
    start = time.monotonic()
    result = subprocess.run(argv, **kwargs)
    if result.returncode and result.stdout:
        print(result.stdout, flush=True)
    result.check_returncode()
    print(f"Finished in {time.monotonic() - start:.1f}s", flush=True)
    return result


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for buf in iter(lambda: f.read(2**20), b""):
            h.update(buf)
    print(path.name, path.stat().st_size, "bytes", h.hexdigest(), flush=True)


def pins(root):
    manifest = json.loads((root / "lake-manifest.json").read_text())
    return {p["name"]: p["rev"] for p in manifest["packages"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workdir", type=Path, help="a new directory for the two exports")
    parser.add_argument("--con-ron", type=Path, required=True, help="checker from Lean v4.37.0-rc2")
    parser.add_argument("--trusted-local-exports", action="store_true",
                        help="allow comparison of these local exports without bubblewrap")
    args = parser.parse_args()
    checker = args.con_ron.resolve(strict=True)
    project = Path.cwd()
    work = args.workdir.resolve()
    work.mkdir()
    home = work / "home"
    home.mkdir()
    temp = work / "tmp"
    temp.mkdir()
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.35.0-rc3," not in version:
        raise SystemExit("Check primitiveTargets before using this script with a new Lean release.")
    config = project / "comparator.json"
    cfg = json.loads(config.read_text())
    if (cfg["challenge_module"], cfg["solution_module"]) != ("Challenge", "Solution"):
        raise SystemExit("Expected the Challenge and Solution modules at the project root.")
    if set(cfg["permitted_axioms"]) != {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit("Unexpected axiom list.")
    targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *cfg["theorem_names"],
               *cfg["permitted_axioms"], *PRIMITIVES, *cfg.get("definition_names", [])]
    print("Targets", *targets, flush=True)

    # Only Mathlib and its own manifest dependencies belong on the statement path.
    packages = project / ".lake/packages"
    deps = pins(project)
    mathlib = pins(packages / "mathlib")
    if not mathlib.items() <= deps.items():
        raise SystemExit("Project dependency pins differ from the Mathlib manifest.")
    lib = Path(".lake/build/lib/lean")
    statement = [packages / name / lib for name in ["mathlib", *mathlib]]
    solution = [project / lib, *(packages / name / lib for name in deps)]
    print("Statement dependencies", "mathlib", *mathlib, flush=True)

    env = {"PATH": f"{tools}:/usr/bin:/bin", "HOME": str(home), "TMPDIR": str(temp),
           "LEAN_ABORT_ON_PANIC": "1", "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4")}

    def search(paths):
        return {**env, "LEAN_PATH": os.pathsep.join(str(p) for p in paths if p.is_dir())}

    namespace = "PalomarCanonical" + secrets.token_hex(10)
    (work / namespace).mkdir()
    isolated = Path(namespace) / "Challenge.lean"
    shutil.copyfile(project / "Challenge.lean", work / isolated)
    run([tools / "lean", "-o", isolated.with_suffix(".olean"), isolated],
        cwd=work, env=search(statement))

    def export(name, module, paths):
        path = work / (name + ".export")
        with path.open("xb") as output:
            run([tools / "leanexport", module, "--", *targets],
                cwd=work, env=search(paths), stdout=output)
        digest(path)
        return path

    a = export("challenge", namespace + ".Challenge", [work, *statement])
    b = export("solution", "Solution", solution)
    command = [tools / "lake", "comparator", "--config", config,
               "--challenge-from-export", a, "--solution-from-export", b]
    if args.trusted_local_exports:
        command.append("--inadvisably-no-sandbox")
    run(command, cwd=work, env=env)
    digest(checker)
    # Also require an explicit verified verdict from the independent checker.
    result = run([checker, "--jobs=2", "--verified", b], cwd=work, env=env,
                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    verdicts = [s for s in result.stdout.splitlines() if re.match(
        r"^con-ron: (?:accepted |rejected:|invalid:|declined:|not implemented yet:|error:)", s)]
    if len(verdicts) != 1 or not re.fullmatch(
        r"con-ron: accepted [1-9][0-9]* declarations \(--verified\)(?: t=[0-9.]+s)?", verdicts[0]
    ):
        raise SystemExit("The independent checker did not return a single verified verdict.")
    print("Local comparison and independent replay passed.", flush=True)


if __name__ == "__main__":
    main()
