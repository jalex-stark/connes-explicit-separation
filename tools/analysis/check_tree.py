"""Review the source boundary and the logs from the documented clean build.

This inventory handles the simple single-module imports used here. The kernel
replay and the statements in the check files are the proof checks.
"""
from collections import Counter
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[2]
ROOTS = (
    "Connes.Clip57",
    "Connes.DoubleGames",
    "Connes.Tradeoff.Shard55",
    "Connes.Tradeoff.Single10",
    "Connes.Tradeoff.Single11",
    "Connes.Tradeoff.Single13x8",
    "Connes.Tradeoff.Single14x8",
    "Connes.Tradeoff.Single17x12",
    "Connes.Tradeoff.SingleWing",
    "Connes.Phase3Gap.Fjord",
    "Connes.LowerBd.Bits",
    "Connes.LowerBd.Support",
    "Connes.GapFormal.Questions",
    "Connes.GapFormal.Headlines",
    "Connes.HalfGap.Main",
    "Connes.Attain.Headlines",
    "Connes.I3322.Main",
)
PREFIXES = ("Connes", "LeanMipstar", "GaoYuZhi", "Support")
PORT = ROOT / "third_party" / "gao-yu-zhi"
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*(?:--.*)?$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# The saved phase3 logs predate the move of the `Carry` chain to `Deprecated/`.
CARRY = {"MIPStar.Connes.Carry." + n for n in (
    "no", "paper", "other", "ten", "eleven", "thirteen", "fourteen", "seventeen", "singleWing")}
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def require(b, reason):
    if not b:
        raise SystemExit(reason)


def imports():
    graph = {}
    for prefix in PREFIXES:
        base = PORT if prefix == "GaoYuZhi" else ROOT
        for p in sorted((base / prefix).rglob("*.lean")):
            name = ".".join(p.relative_to(base).with_suffix("").parts)
            text = p.read_text(encoding="utf-8")
            graph[name] = IMPORT.findall(text)
            require(len(graph[name]) == len(re.findall(r"^(?:public )?import ", text, re.M)),
                    f"Unrecognized import syntax in {p}")
            for module in graph[name]:
                target = module.split(".")[0]
                if prefix in ("LeanMipstar", "Connes") and target == "GaoYuZhi":
                    require(module == "GaoYuZhi.Interface", f"{name} imports {module}")
                if prefix == "Support":
                    require(target in ("Mathlib", "Support"), f"{name} imports {module}")
                if prefix == "GaoYuZhi":
                    require(target in ("Mathlib", "GaoYuZhi", "Support"), f"{name} imports {module}")
                require(target in PREFIXES + ("Mathlib",), f"Unrecognized import {module} in {name}")
    require(sum(m.startswith("GaoYuZhi.") and not m.startswith("GaoYuZhi.MatrixKit")
                and m != "GaoYuZhi.Interface" for m in graph) == 89, "Unexpected port size")
    return graph


def deprecated(graph):
    """Modules of the Deprecated library. Nothing outside it may import them."""
    for name, mods in graph.items():
        require(not any(m.startswith("Deprecated.") for m in mods), f"{name} imports Deprecated")
    old = {}
    for p in sorted((ROOT / "Deprecated").rglob("*.lean")):
        name = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        text = p.read_text(encoding="utf-8")
        old[name] = IMPORT.findall(text)
        require(len(old[name]) == len(re.findall(r"^(?:public )?import ", text, re.M)),
                f"Unrecognized import syntax in {p}")
    return old, tuple(old)


def reach(graph, roots):
    remaining = list(roots)
    seen = set()
    while remaining:
        name = remaining.pop()
        if name in seen or name.split(".")[0] == "Mathlib":
            continue
        require(name in graph, f"Missing local module {name}")
        seen.add(name)
        remaining.extend(graph[name])
    return seen


def inventory(extra):
    graph = imports()
    for root in (*ROOTS, *extra):
        used = reach(graph, (root,))
        print(f"{root} imports {len(used)} local modules including itself")
    used = reach(graph, (*ROOTS, *extra))
    old, old_roots = deprecated(graph)
    kept = reach({**graph, **old}, old_roots) - set(old)
    require(not (set(graph) - used - kept), f"Unreached local modules {sorted(set(graph)-used-kept)}")
    require(not any(m.startswith("Connes.") for m in set(graph) - used),
            f"Connes modules that no root imports {sorted(m for m in set(graph)-used if m.startswith('Connes.'))}")
    print(f"Deprecated holds {len(old)} modules; {len(set(graph) - used)} modules outside it "
          "are imported only from there")
    counts = Counter(m.split(".")[0] for m in used)
    print("Included modules", len(used), ", ".join(f"{p} {counts[p]}" for p in PREFIXES))
    print("The only direct import from the port into the game library is GaoYuZhi.Interface.")


def logs(folder):
    def read(which):
        return (folder / f"phase3-fresh-{which}.log").read_text(encoding="utf-8")
    build, check, trade = (read(k) for k in ("build", "check", "tradeoff"))
    require("Build completed successfully" in build, "Missing build success")
    for text in (build, check, trade):
        require("error:" not in text and "sorryAx" not in text, "Error or placeholder in log")
        for name, axioms in AXIOMS.findall(text):
            require(set(axioms.split(", ")) <= ALLOWED, f"Unexpected axioms of {name}")
    found = {name for name, _ in AXIOMS.findall(check + trade)}
    replay = (ROOT / "tools/analysis/Replay.lean").read_text(encoding="utf-8")
    expected = set(re.findall(r"`(MIPStar\.Connes\.[.\w]+)", replay)) | CARRY
    require(len(expected) == 24 and found == expected, f"Check list mismatch {expected ^ found}")
    require("Game D matches data/double_table.txt byte for byte." in check, "No table comparison")
    require("(3, 3, 61, 58)" in check and "(9, 9, 6735)" in check, "Unexpected D")
    require("(150, 86, 3, 2)" in check and "(424, 424, 1546)" in check, "Unexpected C")
    rows = re.findall(r"^\(\(([\d, ]+)\), (\d+), (\d+), (\d+), true\)$", trade, re.M)
    shapes = [(3,3,58,55), (10,10,16,16), (11,11,16,16), (13,8,16,16),
              (14,8,16,16), (17,12,16,16), (13,16,16,8)]
    require(len(rows) == len(shapes), "Unexpected Appendix B report count")
    for (vals, weights, total, wins), shape in zip(rows, shapes):
        x, y, a, b = shape
        require(tuple(map(int, vals.split(", "))) == shape, f"Shape mismatch {vals}")
        require(int(weights) == int(total) == x*y and 0 < int(wins) <= x*y*a*b,
                f"Invalid counts for {shape}")
    print("All 24 axiom reports, both endpoints and seven Appendix B table reports checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, help="directory with phase3-fresh-*.log")
    parser.add_argument("--also", action="append", default=[], help="additional starting module")
    args = parser.parse_args()
    inventory(args.also)
    if args.logs:
        logs(args.logs)
