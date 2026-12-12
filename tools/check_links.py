"""Check inline local links, heading fragments and navigation from README.md."""
from collections import defaultdict
from pathlib import Path
import os
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def anchors(text):
    # GitHub-style slugs for the ATX headings used in this repository.
    result = set(re.findall(r'<a\s+(?:id|name)="([^"]+)"', text))
    for heading in re.findall(r"^#{1,6} +(.+)$", text, re.MULTILINE):
        base = re.sub(r"[^\w -]", "", heading.strip().lower()).replace(" ", "-")
        slug = base
        i = 0
        while slug in result:
            i += 1
            slug = f"{base}-{i}"
        result.add(slug)
    return result


def main():
    tracked = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
    files = {Path(name) for name in tracked if name and Path(name).is_file()}
    directories = {parent for path in files for parent in path.parents}
    docs = {p: p.read_text(encoding="utf-8") for p in files if p.suffix == ".md"}
    ids = {p: anchors(s) for p, s in docs.items()}
    edges = defaultdict(set)
    errors = []
    count = 0
    for source, text in docs.items():
        fence = None
        for number, line in enumerate(text.splitlines(), 1):
            marker = re.match(r"^ *(~~~|```)", line)
            if marker and fence in (None, marker[1]):
                fence = None if fence else marker[1]
                continue
            if fence:
                continue
            for raw in re.findall(r"\]\(([^()\s]+)\)", line):
                url = urlsplit(raw)
                if url.scheme or url.netloc:
                    continue
                count += 1
                path = source.parent / unquote(url.path) if url.path else source
                target = Path(os.path.normpath(path))
                if target in directories and target / "README.md" in docs:
                    target /= "README.md"
                if target not in files and target not in directories:
                    errors.append(f"{source}:{number}: missing tracked target {raw}")
                elif target in docs:
                    edges[source].add(target)
                    if url.fragment and unquote(url.fragment) not in ids[target]:
                        errors.append(f"{source}:{number}: missing heading {raw}")

    seen = set()
    todo = [Path("README.md")]
    while todo:
        current = todo.pop()
        if current not in seen:
            seen.add(current)
            todo.extend(edges[current])
    errors.extend(f"{p}: unreachable from README.md" for p in docs.keys() - seen)
    if errors:
        print("\n".join(sorted(errors)), file=sys.stderr)
        return 1
    print(f"Checked {count} local links and reached {len(docs)} Markdown files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
