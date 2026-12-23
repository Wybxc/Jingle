"""Check the import boundary, proof inventory and executable guide examples."""

import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def lean(path):
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                   cwd=ROOT, check=True)


def audit_sources():
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    require({p["name"] for p in packages} == {"Qq", "batteries"},
            "Unexpected dependency in lake-manifest.json")
    files = list(ROOT.glob("*.lean"))
    for directory in ("Jingle", "JingleExamples", "JingleTest"):
        files.extend((ROOT / directory).rglob("*.lean"))
    for path in files:
        rel = path.relative_to(ROOT)
        for number, line in enumerate(path.read_text().splitlines(), 1):
            code = line.partition("--")[0]
            loc = f"{rel}:{number}"
            require(not re.search(r"\b(axiom|admit|sorry|sorryAx)\b", code),
                    f"Unexpected declaration at {loc}")
            require("-- GAP " not in line, f"Orphan marker at {loc}")
    print("No proof placeholders in project Lean sources", flush=True)


def check_guides():
    blocks = 0
    with TemporaryDirectory() as folder:
        example = Path(folder) / "Guide.lean"
        for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
            for code in re.findall(r"^```lean\n(.*?)^```", path.read_text(), re.M | re.S):
                print(f"Checking {path.name}, example {blocks + 1}", flush=True)
                example.write_text(code)
                lean(example)
                blocks += 1
    require(blocks, "Missing Lean examples")


if __name__ == "__main__":
    audit_sources()
    lean("scripts/Audit.lean")
    check_guides()
