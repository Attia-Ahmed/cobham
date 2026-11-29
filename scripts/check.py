#!/usr/bin/env python3
# Copyright (c) 2026 Attia Ahmed.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Attia Ahmed
"""Local checker for a Challenge/Solution pair.

    python3 scripts/check.py <dir with comparator.json> [--solution MODULE] [--no-comparator]
        [--standalone] [--keep] [--replay-with-sorry] [--defs MODULE]

Reads `<Name>/comparator.json` and, without `lake build`:

1. compiles the challenge module with `lake env lean -o` into a private build directory
   (errors fail the check; `sorry` warnings are expected);
2. compiles the solution module the same way (it must not depend on the challenge module);
3. elaborates, in a file importing the challenge's imports and the solution module (with
   `--standalone`, for a self-contained solution such as the single-file bundle: the solution
   module only),
   `example : <statement text of the challenge> := @<name>` for every theorem name, and runs
   `#print axioms <name>`; every axiom must be in `permitted_axioms`;
4. exports both modules with `leanexport` and runs the toolchain's `lake comparator` on the two
   exports (definitions and statements compared constant by constant, kernel replay of the
   solution). This step runs with `--inadvisably-no-sandbox` because `bwrap` does not exist on
   macOS; it is sound for our own solutions, not for untrusted code.

Before step 1 it checks that every `.lean` file of the package has at most 10,000 lines and
begins (after comments) with the `module` keyword, that the challenge imports only Lean core and
Mathlib, as Palomar intake requires, and that the challenge begins (after its
`@[expose] public section` line) with the body of the definitions module (`--defs`, default
`<package>.Defs`) verbatim, so that challenge and solution declare the same definitions.

Exit status 0 iff every step passes. Only files of this directory and a temporary build
directory are written.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN_ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = (LEAN_ROOT / "lean-toolchain").read_text().strip()
ELAN_BIN = Path.home() / ".elan" / "bin"
# Constants Lake's comparator always exports next to the theorem names (kernel built-ins).
BUILTINS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Nat.add", "Nat.sub", "Nat.mul",
            "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land",
            "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "String.ofList",
            "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
            "optParam", "autoParam", "semiOutParam", "outParam"]


def toolchain_bin() -> Path:
    name = TOOLCHAIN.replace("/", "--").replace(":", "---")
    return Path.home() / ".elan" / "toolchains" / name / "bin"


def env_with_path() -> dict:
    env = dict(os.environ)
    env["PATH"] = f"{toolchain_bin()}:{ELAN_BIN}:{env.get('PATH', '')}"
    return env


def run(cmd, cwd=LEAN_ROOT, env=None, timeout=3600):
    p = subprocess.run(cmd, cwd=cwd, env=env or env_with_path(), capture_output=True,
                       text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


MAX_LINES = 10000


def package_lean_files():
    """Every `.lean` file of the package (outside `.lake`)."""
    return sorted(f for f in LEAN_ROOT.rglob("*.lean") if ".lake" not in f.parts)


def starts_with_module(src: Path) -> bool:
    """The first token after leading comments and blank lines is the `module` keyword."""
    text = src.read_text()
    while True:
        text = text.lstrip()
        if text.startswith("/-"):
            depth, i = 0, 0
            while i < len(text):
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                    if depth == 0:
                        break
                else:
                    i += 1
            text = text[i:]
        elif text.startswith("--"):
            text = text.split("\n", 1)[1] if "\n" in text else ""
        else:
            return re.match(r"module\b", text) is not None


def module_file(mod: str) -> Path:
    return LEAN_ROOT / (mod.replace(".", "/") + ".lean")


def lean_path(build: Path) -> str:
    rc, out = run(["lake", "env", "printenv", "LEAN_PATH"])
    if rc != 0:
        sys.exit(f"cannot read LEAN_PATH: {out}")
    return out.strip() + ":" + str(build)


def compile_module(mod: str, src: Path, build: Path, env: dict):
    olean = build / (mod.replace(".", "/") + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    rc, out = run(["lean", "-o", str(olean), "-i", str(olean.with_suffix(".ilean")), str(src)],
                  env=env)
    errors = [l for l in out.splitlines() if ": error" in l]
    return rc == 0 and not errors, out


def imports_of(src: Path):
    return re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", src.read_text(), re.M)


def header_lines(src: Path):
    """`open`/`set_option`/`universe` commands of the file at top level (outside every
    `namespace`/`section`), not the `... in` forms."""
    out, depth = [], 0
    text = re.sub(r"/-.*?-/", "", src.read_text(), flags=re.S)
    for l in text.splitlines():
        if re.match(r"^(noncomputable\s+)?(namespace|section)\b", l) and "public section" not in l:
            depth += 1
        elif re.match(r"^end\b", l):
            depth -= 1
        elif depth == 0 and re.match(r"^(open|set_option|universe)\b", l) \
                and not re.search(r"\bin\s*$", l):
            out.append(l)
    return out


ALLOWED_IMPORT_ROOTS = ("Mathlib", "Init", "Std", "Lean")


def body_after_section(src: Path) -> str:
    """The text after the first `@[expose] public section` line."""
    text = src.read_text()
    i = text.index("@[expose] public section")
    return text[i + len("@[expose] public section"):].lstrip("\n")


def statement_of(src: Path, name: str) -> str:
    text = re.sub(r"/-.*?-/", "", src.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    m = re.search(r"\btheorem\s+" + re.escape(name) + r"\s*:(.*?):=\s*by\s+sorry", text, re.S)
    if not m:
        sys.exit(f"challenge: no `theorem {name} : ... := by sorry` (fully qualified name, "
                 f"no binders) in {src}")
    return " ".join(m.group(1).split())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("challenge_dir")
    ap.add_argument("--solution", help="solution module (default: from comparator.json)")
    ap.add_argument("--no-comparator", action="store_true")
    ap.add_argument("--defs", help="module whose body the challenge must begin with, verbatim "
                    "(default: <package>.Defs, if that file exists)")
    ap.add_argument("--keep", action="store_true", help="keep the build directory")
    ap.add_argument("--replay-with-sorry", action="store_true",
                    help="diagnostic only, never counts toward PASS: run the comparator a second "
                         "time with `sorryAx` added to the permitted axioms, so that the constant "
                         "comparison and the kernel replay run although the solution is open")
    ap.add_argument("--standalone", action="store_true",
                    help="the solution is self-contained (e.g. Bundle.RootSolution, which "
                         "redeclares every definition): the statement check imports only the "
                         "solution, not the challenge's imports")
    a = ap.parse_args()
    cdir = Path(a.challenge_dir).resolve()
    cfg = json.loads((cdir / "comparator.json").read_text())
    ch_mod = cfg["challenge_module"]
    so_mod = a.solution or cfg["solution_module"]
    names = cfg["theorem_names"]
    allowed = set(cfg["permitted_axioms"])
    build = Path(tempfile.mkdtemp(prefix="challenge-build-"))
    env = env_with_path()
    env["LEAN_PATH"] = lean_path(build)
    ok = True

    def report(step, passed, detail=""):
        nonlocal ok
        ok = ok and passed
        print(f"[{'PASS' if passed else 'FAIL'}] {step}" + (f": {detail}" if detail else ""), flush=True)

    files = package_lean_files()
    long = [f"{f.relative_to(LEAN_ROOT)} ({n})" for f in files
            if (n := len(f.read_text().splitlines())) > MAX_LINES]
    report(f"every .lean file has at most {MAX_LINES} lines ({len(files)} files)", not long,
           ", ".join(long))
    nomod = [str(f.relative_to(LEAN_ROOT)) for f in files if not starts_with_module(f)]
    report("every .lean file begins with the `module` header", not nomod, ", ".join(nomod))
    ch_src, so_src = module_file(ch_mod), module_file(so_mod)
    print(f"challenge {ch_mod}  solution {so_mod}  theorems {names}", flush=True)
    bad = [m for m in imports_of(ch_src) if m.split(".")[0] not in ALLOWED_IMPORT_ROOTS]
    report("challenge imports only Lean core and Mathlib", not bad, ", ".join(bad))
    defs_mod = a.defs or ch_mod.rsplit(".", 1)[0] + ".Defs"
    if module_file(defs_mod).exists():
        defs_body = body_after_section(module_file(defs_mod))
        report(f"challenge begins with the body of {defs_mod}, verbatim",
               body_after_section(ch_src).startswith(defs_body))
    if ch_mod in imports_of(so_src):
        report("solution independent of challenge", False, f"{so_mod} imports {ch_mod}")
    passed, out = compile_module(ch_mod, ch_src, build, env)
    report("challenge compiles", passed, "" if passed else out[-2000:])
    passed, out = compile_module(so_mod, so_src, build, env)
    report("solution compiles", passed, "" if passed else out[-2000:])
    if not ok:
        sys.exit(1)

    check = build / "StatementCheck.lean"
    lines = [] if a.standalone else [f"import {m}" for m in imports_of(ch_src) if m != so_mod]
    lines += [f"import {so_mod}"]
    lines += header_lines(ch_src)
    for n in names:
        lines.append(f"example : {statement_of(ch_src, n)} := @{n}")
        lines.append(f"#print axioms {n}")
    check.write_text("\n".join(lines) + "\n")
    rc, out = run(["lean", str(check)], env=env)
    errors = [l for l in out.splitlines() if ": error" in l]
    report("solution has the challenge's statement text", rc == 0 and not errors,
           "" if not errors else out[-2000:])
    for n in names:
        m = re.search(r"'" + re.escape(n) + r"' (?:depends on axioms: \[(.*?)\]|does not depend)",
                      out, re.S)
        if not m:
            report(f"axioms of {n}", False, "no #print axioms output")
            continue
        axs = {x.strip() for x in (m.group(1) or "").split(",") if x.strip()}
        report(f"axioms of {n} within {sorted(allowed)}", axs <= allowed,
               f"found {sorted(axs)}")

    if not a.no_comparator:
        consts = names + sorted(allowed) + cfg.get("definition_names", []) + BUILTINS
        exports, exported = {}, True
        for role, mod in (("challenge", ch_mod), ("solution", so_mod)):
            path = build / f"{role}.ndjson"
            with open(path, "w") as fh:
                p = subprocess.run(["leanexport", mod, "--"] + consts, cwd=LEAN_ROOT, env=env,
                                   stdout=fh, stderr=subprocess.PIPE, text=True)
            if p.returncode != 0 or "PANIC" in p.stderr:
                report(f"export {role}", False, p.stderr[-1500:])
                exported = False
            exports[role] = path
        if exported:
            cfg2 = dict(cfg, solution_module=so_mod)
            (build / "comparator.json").write_text(json.dumps(cfg2))
            rc, out = run(["lake", "comparator", "--config", str(build / "comparator.json"),
                           "--challenge-from-export", str(exports["challenge"]),
                           "--solution-from-export", str(exports["solution"]),
                           "--inadvisably-no-sandbox"], cwd=build, env=env)
            good = rc == 0 and "Your solution is okay!" in out
            tail = "\n".join(l for l in out.splitlines() if not l.startswith("WARNING"))[-1500:]
            report("lake comparator (exports, kernel replay)", good, tail)
            if a.replay_with_sorry:
                cfg3 = dict(cfg2, permitted_axioms=sorted(allowed | {"sorryAx"}))
                (build / "comparator-sorry.json").write_text(json.dumps(cfg3))
                consts3 = names + cfg3["permitted_axioms"] + cfg.get("definition_names", []) + BUILTINS
                ex3 = {}
                for role, mod in (("challenge", ch_mod), ("solution", so_mod)):
                    path = build / f"{role}-sorry.ndjson"
                    with open(path, "w") as fh:
                        subprocess.run(["leanexport", mod, "--"] + consts3, cwd=LEAN_ROOT,
                                       env=env, stdout=fh, stderr=subprocess.PIPE, text=True)
                    ex3[role] = path
                rc, out = run(["lake", "comparator", "--config", str(build / "comparator-sorry.json"),
                               "--challenge-from-export", str(ex3["challenge"]),
                               "--solution-from-export", str(ex3["solution"]),
                               "--inadvisably-no-sandbox"], cwd=build, env=env)
                good3 = rc == 0 and "Your solution is okay!" in out
                tail = "\n".join(l for l in out.splitlines() if not l.startswith("WARNING"))[-1500:]
                print(f"[INFO] diagnostic, not part of RESULT: comparator with sorryAx permitted "
                      f"(constants, statement, kernel replay): {'ok' if good3 else 'FAILED'}: {tail}",
                      flush=True)

    if a.keep:
        print(f"build directory kept: {build}")
    else:
        shutil.rmtree(build, ignore_errors=True)
    print("RESULT:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
