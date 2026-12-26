"""Sequential clean build with a pinned third-party cache, followed by replay."""

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def check(ok, error):
    if not ok:
        raise RuntimeError(error)


def sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def check_manifest(source):
    manifest = source / "SHA256SUMS"
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        check(sha(source / name) == expected, "Source digest mismatch: " + name)
    return sha(manifest)


def free_memory():
    if os.name == "nt":
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("size", ctypes.c_uint32), ("load", ctypes.c_uint32),
                        ("total", ctypes.c_uint64), ("available", ctypes.c_uint64),
                        ("other", ctypes.c_uint64 * 5)]
        state = MemoryStatus()
        state.size = ctypes.sizeof(state)
        check(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)), "Memory check failed")
        return state.available / state.total
    entries = dict(line.split(":", 1) for line in Path("/proc/meminfo").read_text().splitlines())
    return int(entries["MemAvailable"].split()[0]) / int(entries["MemTotal"].split()[0])


def run_lean(lean, args, cwd, log, env):
    flags = 0 if os.name != "nt" else subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
    while True:
        while free_memory() < 0.25:
            print("Waiting for 25% available physical memory", flush=True)
            time.sleep(60)
        with log.open("a", encoding="utf-8") as handle:
            process = subprocess.Popen([lean, "-j", "1", *args], cwd=cwd, env=env,
                                       stdout=handle, stderr=subprocess.STDOUT, creationflags=flags)
            while True:
                try:
                    code = process.wait(timeout=30)
                    check(code == 0, f"Lean exit {code}. See {log}")
                    return
                except subprocess.TimeoutExpired:
                    if free_memory() < 0.15:
                        process.terminate()
                        process.wait()
                        print("Paused the current compiler job due to memory pressure", flush=True)
                        break


def module_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def build_order(source, modules):
    seen, stack, result = set(), set(), []

    def visit(name):
        if name in seen:
            return
        check(name not in stack, "Import cycle at " + name)
        stack.add(name)
        for line in (source / module_path(name)).read_text(encoding="utf-8-sig").splitlines():
            if line.startswith("import "):
                for dependency in line.split("--", 1)[0].split()[1:]:
                    if dependency in modules:
                        visit(dependency)
        stack.remove(name)
        seen.add(name)
        result.append(name)

    for name in sorted(modules):
        visit(name)
    return result


def check_exclusions(output, modules):
    declared = set((output / "module-decls.tsv").read_text(encoding="utf-8").splitlines())
    for line in (output / "excluded.tsv").read_text(encoding="utf-8").splitlines():
        mod, name, unsafe, partial, axiom = line.split("\t")
        eager = re.fullmatch(r"(.+)\._elambda_\d+", name)
        recursive = re.fullmatch(r"(.+)\._unsafe_rec", name)
        generated_axiom = eager and axiom == "axiomInfo=true" and f"{mod}\t{eager[1]}" in declared
        generated_rec = recursive and f"{mod}\t{recursive[1]}" in declared
        specialization = "._at." in name and "_spec_" in name
        codegen = "._cstage" in name and axiom == "axiomInfo=false"
        safe = (unsafe == "unsafe=true" and partial == "partial=false" and
                (specialization or codegen or generated_axiom))
        safe_partial = (generated_rec and unsafe == "unsafe=false" and
                        partial == "partial=true" and axiom == "axiomInfo=false")
        check(mod in modules and (safe or safe_partial), "Unexpected replay exclusion: " + line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--dependency-cache", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    output, lean = args.output.resolve(), args.lean.resolve()
    stamp = check_manifest(source)
    cfg = json.loads((source / "toolchain.json").read_text(encoding="utf-8"))
    check(sha(lean) == cfg["lean_sha256"], "Lean binary does not match the pinned build")
    cache = []
    for name, revision in cfg["packages"].items():
        pkg = args.dependency_cache.resolve() / name
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=pkg).strip()
        dirty = subprocess.check_output(["git", "status", "--porcelain", "-uno"], text=True, cwd=pkg)
        check(head == revision and not dirty.strip(), "Dependency checkout differs: " + name)
        cache.append(pkg / ".lake/build/lib/lean")
    modules = set((source / "modules.txt").read_text(encoding="utf-8").splitlines())
    order = build_order(source, modules)
    obj = output / "lib"
    identity, records = output / "source-id.txt", output / "compiled.jsonl"
    if output.exists():
        check(identity.read_text(encoding="ascii").strip() == stamp, "Verification directory belongs to another source")
    else:
        output.mkdir(parents=True)
        identity.write_text(stamp + "\n", encoding="ascii")
    done = {}
    if records.exists():
        for line in records.read_text(encoding="utf-8").splitlines():
            entry = json.loads(line)
            done[entry[0]] = entry[1:]
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [obj, *cache])),
               P8_RUN_ID="hexagon-" + stamp[:16])
    for index, name in enumerate(order, 1):
        path = obj / module_path(name)
        olean, ilean = path.with_suffix(".olean"), path.with_suffix(".ilean")
        if name in done:
            check(done[name] == [sha(olean), sha(ilean)], "Previously built object changed: " + name)
            continue
        print(f"[{index}/{len(order)}] {name}", flush=True)
        path.parent.mkdir(parents=True, exist_ok=True)
        run_lean(lean, ["-o", str(olean), "-i", str(ilean), str(module_path(name))],
                 source, output / "build.log", env)
        with records.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps([name, sha(olean), sha(ilean)]) + "\n")
    for name in ["modules.txt", "roots.tsv"]:
        (output / name).write_bytes((source / name).read_bytes())
    replay = output / "replay.log"
    run_lean(lean, ["--run", str(source / "audit/Replay.lean")], output, replay, env)
    log = replay.read_text(encoding="utf-8").splitlines()
    check(bool(log) and log[-1] == "REPLAY_COMPLETE " + env["P8_RUN_ID"], "Kernel replay did not finish")
    roots = (output / "roots.tsv").read_text(encoding="utf-8").splitlines()
    for root in roots:
        name, _ = root.split("\t", 1)
        check(any(line.startswith(name + " : ") for line in log), "Missing replay result for " + name)
    check_exclusions(output, modules)
    check(check_manifest(source) == stamp, "Source changed during build")
    receipt = {"source_manifest": stamp, "compiled_modules": len(order), "trust": 0,
               "roots": len(roots), "replay_sha256": sha(replay)}
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
