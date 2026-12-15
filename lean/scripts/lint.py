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


def lint_file(path: Path) -> list[str]:
    text = path.read_text(encoding="utf-8")
    cleaned = strip_comments_and_strings(text)
    errors: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for pat, msg in FORBIDDEN_TOKENS:
            if pat.search(line):
                errors.append(f"{path}:{lineno}: {msg}")
    return errors


def main(argv: list[str]) -> int:
    root = Path(__file__).resolve().parent.parent
    if len(argv) > 1:
        files = [Path(p) for p in argv[1:]]
    else:
        files = sorted(root.glob("Pinwheel.lean")) + sorted((root / "Pinwheel").rglob("*.lean"))
    all_errors: list[str] = []
    for f in files:
        all_errors.extend(lint_file(f))
    if all_errors:
        for err in all_errors:
            print(err, file=sys.stderr)
        print(f"\nFound {len(all_errors)} lint violation(s).", file=sys.stderr)
        return 1
    print(f"Lean lint passed ({len(files)} files checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
