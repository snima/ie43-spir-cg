#!/usr/bin/env python3
"""
Boundary & axiom audit for IE-43 Lean 4 verification (`lean-ie43/`).
Checks:
1. `Challenge.lean` imports ONLY `Mathlib` modules (no Proof/Solution imports).
2. Zero forbidden keywords (`sorry`, `admit`, `axiom`, `unsafe`, `partial def`, `implemented_by`, `@[extern`)
   anywhere in `Solution.lean` or `Proof/*.lean`.
3. Exact theorem signature match between `Challenge.lean` and `Solution.lean`.
4. `#print axioms` on `IE43.Solution.ie43_abstract_cg_stability` and `IE43.Solution.ie43_spir_cg_corollary`
   uses ONLY standard axioms `{propext, Classical.choice, Quot.sound}`.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = ["sorry", "admit", "axiom ", "unsafe ", "partial def", "implemented_by", "@[extern"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_challenge_imports():
    text = (ROOT / "Challenge.lean").read_text()
    imports = re.findall(r"^\s*import\s+([^\s]+)", text, flags=re.MULTILINE)
    assert imports, "Challenge.lean has no imports"
    for imp in imports:
        assert imp.startswith("Mathlib."), f"Non-Mathlib import in Challenge.lean: {imp}"
    print(f"[1/4] PASS: Challenge.lean imports only Mathlib ({len(imports)} imports).")


def check_forbidden_keywords():
    files = [ROOT / "Solution.lean"] + sorted((ROOT / "Proof").glob("*.lean"))
    for f in files:
        text = f.read_text()
        # Strip line comments `-- ...` and block comments `/- ... -/` before scanning
        clean = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        clean = re.sub(r"--.*", "", clean)
        for kw in FORBIDDEN:
            assert kw not in clean, f"Forbidden keyword '{kw}' found in {f.relative_to(ROOT)}"
    print(f"[2/4] PASS: Zero forbidden keywords in {len(files)} verified files.")


def check_axioms_and_types():
    check_file = ROOT / ".lake" / "_axiom_check.lean"
    check_file.write_text(
        "import Challenge\n"
        "import Solution\n"
        "example : @IE43.ie43_abstract_cg_stability = @IE43.Solution.ie43_abstract_cg_stability := rfl\n"
        "example : @IE43.ie43_spir_cg_corollary = @IE43.Solution.ie43_spir_cg_corollary := rfl\n"
        "#print axioms IE43.Solution.ie43_abstract_cg_stability\n"
        "#print axioms IE43.Solution.ie43_spir_cg_corollary\n"
    )
    try:
        res = subprocess.run(
            ["lake", "env", "lean", str(check_file)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
    finally:
        if check_file.exists():
            check_file.unlink()

    out = res.stdout + res.stderr
    assert "uses 'sorry'" not in out, f"Unexpected sorry in Solution:\n{out}"
    axiom_lines = [l for l in out.splitlines() if "depends on axioms:" in l]
    assert len(axiom_lines) == 2, f"Expected 2 #print axioms lines, got:\n{out}"
    for line in axiom_lines:
        m = re.search(r"\[(.*?)\]", line)
        assert m, f"Could not parse axioms in line: {line}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        assert not extra, f"Disallowed axioms {extra} in line: {line}"
    print("[3/4] PASS: Exact definitional type match between Challenge and Solution.")
    print(f"[4/4] PASS: #print axioms clean ({', '.join(sorted(ALLOWED_AXIOMS))}).")


if __name__ == "__main__":
    check_challenge_imports()
    check_forbidden_keywords()
    check_axioms_and_types()
    print("\nALL BOUNDARY AND AXIOM CHECKS PASSED")
