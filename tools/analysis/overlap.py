"""Compare long lines with the pinned upstream Git objects. No network access."""
from pathlib import Path
import subprocess
import argparse
import tarfile

REV = "714041680d5a7125d0f475d63241e433fce65713"
ROOT = Path(__file__).resolve().parents[2]


def lines(text):
    return {line for raw in text.splitlines()
            if len(line := raw.strip()) >= 50 and not line.startswith(("--", "import ", "public import "))}


def source(repo):
    result = set()
    with subprocess.Popen(["git", "-C", repo, "archive", REV, "ThomGame"],
                          stdout=subprocess.PIPE) as git:
        with tarfile.open(fileobj=git.stdout, mode="r|") as tar:
            for member in tar:
                if member.isfile() and member.name.endswith(".lean"):
                    result.update(lines(tar.extractfile(member).read().decode("utf-8")))
        if git.wait():
            raise SystemExit("Cannot read the pinned upstream checkout")
    return result


def inventory(root, upstream):
    for path in sorted(root.rglob("*.lean")):
        text = lines(path.read_text(encoding="utf-8"))
        shared = text & upstream
        if shared:
            yield (path.relative_to(ROOT), len(shared), len(text))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", help="path to an upstream checkout containing the pinned commit")
    parser.add_argument("--minimum", type=int, default=3)
    args = parser.parse_args()
    upstream = source(args.repo)
    print("# Identical long lines outside the vendored code\n")
    print(f"The comparison uses the Lean files under `ThomGame` at `{REV}`.")
    print("It counts distinct lines of at least 50 characters after stripping leading and")
    print("trailing whitespace. It skips imports and lines that start with `--`. It counts")
    print("statements, definitions and block comments as well as proofs. Even independent")
    print("proofs of the same statements can share lines. Conversely, renaming and other")
    print("changes can conceal reuse. Read the [attribution notes](README.md) together")
    print(f"with these counts. The table lists files with at least {args.minimum} matching lines.\n")
    print("Run `python3 tools/analysis/overlap.py /path/to/upstream` from the repository root.")
    print("Append `--minimum 1` to include files with only one or two matches.\n")
    print("| Module | Matching lines | Eligible lines |")
    print("|---|---:|---:|")
    for directory in ("Connes", "LeanMipstar", "Support"):
        for path, count, total in inventory(ROOT / directory, upstream):
            if count < args.minimum:
                continue
            print(f"| [`{path}`](../../{path}) | {count} | {total} |")
