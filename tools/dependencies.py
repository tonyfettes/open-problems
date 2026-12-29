"""Offline checks for the tools used by the root Makefile."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile


def run(*cmd, **kwargs):
    result = subprocess.run(cmd, text=True, capture_output=True, **kwargs)
    if result.returncode:
        raise RuntimeError((result.stderr or result.stdout).strip() or f"{cmd[0]} failed")
    return result.stdout.strip()


def probe(name):
    if name == "python":
        if sys.version_info < (3, 10) or not __debug__:
            raise RuntimeError("use Python 3.10+ with assertions enabled")
        return sys.version.split()[0]
    if name == "git":
        run("git", "rev-parse", "--show-toplevel")
        return run("git", "--version")
    if name == "node":
        version = run("node", "--version")
        if int(version.split(".")[0].lstrip("v")) < 18:
            raise RuntimeError("use Node.js 18+")
        return version
    if name == "z3":
        return run("z3", "--version")
    if name in ("cxx", "boost"):
        code = "#include <optional>\nstd::optional<int> n;\n"
        if name == "boost":
            code += "#include <boost/multiprecision/cpp_int.hpp>\nboost::multiprecision::int256_t x;\n"
        try:
            run("c++", "-std=c++17", "-x", "c++", "-fsyntax-only", "-", input=code)
        except RuntimeError as error:
            if name == "boost":
                raise RuntimeError("check Boost development headers or CPLUS_INCLUDE_PATH\n" + str(error)) from error
            raise
        return "Boost.Multiprecision" if name == "boost" else "C++17"
    if name == "sympy":
        try:
            return run(sys.executable, "-B", "-c", "import sympy; print(sympy.__version__)")
        except RuntimeError as error:
            raise RuntimeError(f"cannot import SymPy in {sys.executable}") from error
    if name == "lean":
        env = os.environ.copy()
        elan_bin = Path.home() / ".elan" / "bin"
        if elan_bin.is_dir() and str(elan_bin) not in env.get("PATH", "").split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
        lean_dir = Path(__file__).resolve().parents[1] / "lean"
        lean_ver = run("lean", "--version", cwd=lean_dir, env=env).splitlines()[0]
        lake_ver = run("lake", "--version", cwd=lean_dir, env=env).splitlines()[0]
        return f"{lean_ver} / {lake_ver}"
    if name == "agda":
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "Probe.agda").write_text("module Probe where\nimport Data.Nat.Base\n")
            run("agda", "--safe", "--without-K", "-l", "standard-library", "-i", ".", "Probe.agda", cwd=tmp)
        return run("agda", "--version") + " with standard-library"
    if name == "upstream":
        path = os.environ.get("UPSTREAM")
        if not path:
            raise RuntimeError("set UPSTREAM to the certificate ZIP (see REPRODUCING.md)")
        with zipfile.ZipFile(path) as archive:
            archive.getinfo("large-quotas/two-visits/stability/min3-certificate.json")
        return path
    raise ValueError(name)


if __name__ == "__main__":
    failed = False
    for name in sys.argv[1:]:
        try:
            print(f"OK    {name}: {probe(name)}")
        except (OSError, RuntimeError, ValueError, KeyError, zipfile.BadZipFile) as error:
            failed = True
            print(f"FAIL  {name}: {error}", flush=True)
    sys.exit(int(failed))
