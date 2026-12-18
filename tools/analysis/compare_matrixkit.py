"""Compare the four MatrixKit APIs with the pre-replacement tree, Lean 4.28.

Run in the checkout to check, after building the library. The Git history
must contain the baseline. An optional path names a second checkout to check.
The comparison covers exported names and printed types. It cannot check
equality of the definition bodies or the provenance of a proof.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BASE = "a25633d"
KIT = Path("third_party/gao-yu-zhi/GaoYuZhi/MatrixKit")
DIGESTS = {
    "Finite": "aef07daf3d0b0f8713c4d40e2abd53b87d44fac46e47cd591b41c3ff093353cc",
    "Basic": "27ed8dee221165dd553a4b4b469d8a8985c3876e1a3e69db0267d5456358bb6b",
    "Extras": "4557f83d54762b32a2c7bf0457cfdb03349e1c59deec198dcc71e88a1a16e03e",
    "Projections": "d4d82b8643d1b90ee1819c16419316fb9a51bd3ab267990189ebc5d15a526979",
}
DECL = re.compile(r"^(?:@\[[^\n]*?\]\s+)?(?:(?:noncomputable|scoped|public|protected)\s+)*"
                  r"(?:def|instance|abbrev|theorem|lemma|structure|class)\s+([\w']+)", re.M)
EXPORT = re.compile(r"^export +(?:MIPStar\.Connes\.)?MatrixKit\s*\(([^)]+)\)", re.M | re.S)
OPTIONS = """set_option format.width 5000
set_option pp.universes true
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.proofs true
"""


def exports(source):
    return {n for block in EXPORT.findall(source) for n in re.findall(r"[\w']+", block)}


def fullname(n):
    if n == "operatorCStarAlgebra":
        return "MIPStar.Connes.AltPort.CPCompat." + n
    return "MIPStar.Connes.MatrixKit." + n


def check(checkout):
    print("Checkout", subprocess.check_output(["git", "rev-parse", "HEAD"],
                                             cwd=checkout, text=True).strip(), flush=True)
    total = 0
    for stem, digest in DIGESTS.items():
        relpath = KIT / (stem + ".lean")
        original = subprocess.check_output(["git", "show", f"{BASE}:{relpath}"], cwd=ROOT, text=True)
        current = (checkout / relpath).read_text(encoding="utf-8")
        if exports(original) != exports(current):
            raise SystemExit(f"{stem} export names changed")
        names = DECL.findall(original)
        commands = f"import GaoYuZhi.MatrixKit.{stem}\n" + OPTIONS
        commands += "".join("#check @" + fullname(n) + "\n" for n in names)
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "Probe.lean"
            probe.write_text(commands, encoding="utf-8")
            printed = subprocess.check_output(["lake", "env", "lean", "-j1", "-s", "65536", str(probe)],
                                              cwd=checkout)
        observed = sha256(printed).hexdigest()
        if observed != digest:
            raise SystemExit(f"{stem} printed types changed, SHA-256 {observed}")
        print(stem, len(names), "declarations,", len(exports(current)), "exported names,", observed, flush=True)
        total += len(names)
    if total != 307:
        raise SystemExit(f"Unexpected declaration count {total}")
    print("Confirmed all 307 original printed types and the four export sets.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--also", type=Path, help="additional built Lean 4.28 checkout")
    args = parser.parse_args()
    check(Path.cwd())
    if args.also:
        check(args.also.resolve())
