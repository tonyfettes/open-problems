#!/usr/bin/env python3
"""Static linter for Lean 4 files in lean/Pinwheel.

Enforces deterministic, sound, zero-search proofs:
- Forbids proof-search tactics: `grind`, `aesop`, `tauto`.
- Forbids incomplete or unsound escapes: `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `partial`.
- Forbids suppressing linters or raising `maxHeartbeats`.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN_TOKENS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bgrind\b"), "proof-search tactic `grind` is forbidden"),
    (re.compile(r"\baesop\b"), "proof-search tactic `aesop` is forbidden"),
    (re.compile(r"\btauto\b"), "proof-search tactic `tauto` is forbidden"),
    (re.compile(r"\bsorry\b"), "incomplete proof `sorry` is forbidden"),
    (re.compile(r"\badmit\b"), "incomplete proof `admit` is forbidden"),
    (re.compile(r"\baxiom\b"), "custom `axiom` declaration is forbidden"),
    (re.compile(r"\bnative_decide\b"), "`native_decide` introduces Lean.ofReduceBool"),
    (re.compile(r"\bunsafe\b"), "`unsafe` is forbidden"),
    (re.compile(r"\bimplemented_by\b"), "`implemented_by` is forbidden"),
    (re.compile(r"\bpartial\b"), "`partial` definition is forbidden"),
    (re.compile(r"set_option\s+maxHeartbeats\b"), "raising `maxHeartbeats` is forbidden"),
    (re.compile(r"set_option\s+linter\."), "disabling Lean linters is forbidden"),
]


def strip_comments_and_strings(src: str) -> str:
    """Replace Lean comments (`-- ...` and nested `/- ... -/`) and string literals
    with spaces while preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


MAX_DECL_LINES = 300
DECL_START_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+(\S+)"
)


def check_decl_lengths(path: Path, cleaned: str) -> list[str]:
    """Flag overly long top-level declarations (> MAX_DECL_LINES lines)."""
    warnings: list[str] = []
    lines = cleaned.splitlines()
    cur_name: str | None = None
    cur_start = 0
    for lineno, line in enumerate(lines, start=1):
        m = DECL_START_RE.match(line)
        if m:
            if cur_name is not None:
                length = lineno - cur_start
                if length > MAX_DECL_LINES:
                    warnings.append(
                        f"{path}:{cur_start}: declaration `{cur_name}` is {length} lines "
                        f"(limit {MAX_DECL_LINES}); split into smaller lemmas for fast builds"
                    )
            cur_name = m.group(1)
            cur_start = lineno
    if cur_name is not None:
        length = len(lines) - cur_start + 1
        if length > MAX_DECL_LINES:
            warnings.append(
                f"{path}:{cur_start}: declaration `{cur_name}` is {length} lines "
                f"(limit {MAX_DECL_LINES}); split into smaller lemmas for fast builds"
            )
    return warnings


def lint_file(path: Path) -> tuple[list[str], list[str]]:
    text = path.read_text(encoding="utf-8")
    cleaned = strip_comments_and_strings(text)
    errors: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for pat, msg in FORBIDDEN_TOKENS:
            if pat.search(line):
                errors.append(f"{path}:{lineno}: {msg}")
    warnings = check_decl_lengths(path, cleaned)
    return errors, warnings


def main(argv: list[str]) -> int:
    root = Path(__file__).resolve().parent.parent
    strict_size = "--strict-size" in argv[1:]
    args = [a for a in argv[1:] if a != "--strict-size"]
    if args:
        files = [Path(p) for p in args]
    else:
        files = sorted(root.glob("Pinwheel.lean")) + sorted((root / "Pinwheel").rglob("*.lean"))
    all_errors: list[str] = []
    all_warnings: list[str] = []
    for f in files:
        errs, warns = lint_file(f)
        all_errors.extend(errs)
        all_warnings.extend(warns)
    for w in all_warnings:
        print(f"warning: {w}", file=sys.stderr)
    if strict_size:
        all_errors.extend(all_warnings)
    if all_errors:
        for err in all_errors:
            print(err, file=sys.stderr)
        print(f"\nFound {len(all_errors)} lint violation(s).", file=sys.stderr)
        return 1
    print(f"Lean lint passed ({len(files)} files checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
