"""Build the library, enforce the axiom allowlist, and replay local declarations."""

import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "RotaRectangular"
REQUIRED = {
    "Repetition.refinement",
    "Repetition.reserve",
    "Repetition.sparse",
    "Repetition.roundResidual",
    "Repetition.reserveAndRound",
    "Repetition.tradeArray",
    "Repetition.extendPeriod",
    "Repetition.matroidEventual",
    "Repetition.walk",
    "Repetition.factorialPeriod",
    "Repetition.matroidFactorialBound",
    "Repetition.Square.count",
    "Repetition.remainder",
    "Repetition.balanced",
    "Repetition.clearDen",
    "Repetition.multiples",
    "Repetition.matroidMultiples",
    "RotaPacking.Fractional.realizes",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(output):
    source = Path("Audit.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    if not REQUIRED.issubset(expected):
        raise ValueError(f"Missing required audit(s) {REQUIRED.difference(expected)}")
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        output, re.M,
    )
    if sorted(expected) != sorted(name for name, _ in reports):
        raise ValueError("Missing or unexpected axiom reports")
    for name, axioms in reports:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name} uses additional axioms {sorted(extra)}")
    print(f"Axiom check passed for {len(reports)} declarations.", flush=True)


def module_order():
    """Visit every local Lean source in dependency order, including vendored proofs."""
    sources = {LIBRARY: Path(LIBRARY + ".lean")}
    for root in (Path(LIBRARY), Path("vendor")):
        for path in root.rglob("*.lean"):
            rel = path.relative_to(root) if root.name == "vendor" else path
            sources[".".join(rel.with_suffix("").parts)] = path
    order = []

    def visit(name):
        if name in order:
            return
        for dep in re.findall(r"^(?:public |private |meta )*import (?:all )?(\S+)",
                              sources[name].read_text(), re.M):
            if dep in sources:
                visit(dep)
        order.append(name)

    visit(LIBRARY)
    unused = set(sources) - set(order)
    if unused:
        raise ValueError(f"Unreachable modules {sorted(unused)}")
    return order


if __name__ == "__main__":
    os.chdir(ROOT)
    subprocess.run(["lake", "build"], check=True)
    audit = subprocess.run(["lake", "env", "lean", "Audit.lean"],
                           stdout=subprocess.PIPE, text=True)
    sys.stdout.write(audit.stdout)
    audit.check_returncode()
    check_axioms(audit.stdout)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/Replay.lean", *module_order()],
                   check=True)
