"""Ask Lean to reject four altered copies of the proof of tile 2104.

First run lean/Extension/check.py --piece 263 --proof-cache build/hints.
Only the generated source and its description are read from that cache.
"""
import argparse
import os
import subprocess
from pathlib import Path
import re
import sys
import tempfile
import zlib

from check_lean import CONFIG, EXE, LEAN, execute, require

sys.dont_write_bytecode = True
sys.path.insert(0, str(LEAN / "Extension/grid"))
import assemble
import proof_records


def original(cache):
    """Read the first tile and check the digest of the entire piece before use."""
    archive, _ = assemble.pc.part(263, cache)
    expected = assemble.ledger()[assemble.pc.title(263)]
    digest, _, _ = proof_records.read_piece(cache, 263)
    data = zlib.decompress(archive.read_bytes())
    require(assemble.pc.digest(data) == digest == expected, "Wrong source for piece 263")
    first, sep, _ = data.decode("utf8").partition("private noncomputable def spart2105_0")
    require(sep and first.count("by decide +kernel") == 2, "Review the sample layout")
    return first + "end Octahedral.Grid\n"


def variants(source):
    empty = re.sub(r"(?s)(Evidence := ⟨).*?⟩", r"\g<1>0, 0, 0, 0⟩", source)
    wrong = source.replace(" : Tile 2104 :=", " : Tile 2105 :=")
    short = source.replace("Slice := (48,", "Slice := (47,")
    extra = source.replace("end Octahedral.Grid",
                           "theorem wrongRange : Tiles 2104 2106 := oneTile tile2104\nend Octahedral.Grid")
    return [
        ("Original", source, ()),
        ("EmptyEvidence", empty, ("assess spart2104_0 epart2104_0", "is false")),
        ("WrongTile", wrong, ("areaCheck 2105 [spart2104_0]", "is false")),
        ("ShortSlice", short, ("areaCheck 2104 [spart2104_0]", "is false")),
        ("WrongRange", extra, ("Type mismatch", "oneTile tile2104", "Tiles 2104 2106")),
    ]


def test(args):
    source = original(args.cache.resolve())
    checks = variants(source)
    require(len({text for _, text, _ in checks}) == 5, "Mutations are no longer distinct")
    tool = args.lean_bin or Path(execute(["lean", "--print-prefix"]).strip()) / "bin"
    tool = tool.resolve()
    lean = tool / ("lean" + EXE)
    version = execute([lean, "--version"]).strip()
    require(f"version {CONFIG['lean']}," in version, "Wrong Lean toolchain")
    with tempfile.TemporaryDirectory(prefix="pollock-rejections-", dir=args.tmp) as work:
        root = Path(work).resolve()
        env = dict(os.environ, LEAN_PATH=str(root), LEAN_SYSROOT=str(tool.parent),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1",
                   MIMALLOC_PURGE_DELAY="0", TEMP=str(root), TMP=str(root), TMPDIR=str(root))
        cmd = [str(lean), "-j1", "-DElab.async=false"]
        for m in ("GridData", "GridEngine"):
            src = LEAN / "Extension"
            output = execute([*cmd, "-R", src, "-o", root / f"{m}.olean", src / f"{m}.lean"], env)
            require(not output.strip(), output)
        for name, text, messages in checks:
            path = root / f"{name}.lean"
            path.write_bytes(text.encode("utf8"))
            result = subprocess.run([*cmd, "-R", ".", path.name], cwd=root, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = result.stdout.decode("utf8", "replace").strip()
            if not messages:
                require(result.returncode == 0 and not output, "Valid tile failed\n" + output)
                print("PASS tile 2104")
            else:
                require(result.returncode == 1 and output.count("error:") == 1 and
                        all(m in output for m in messages), f"Unexpected result for {name}\n{output}")
                print("REJECT", name)
    print("PASS one valid tile and four expected rejections")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="Source cache containing GridPiece0263")
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--tmp", type=Path)
    if not __debug__:
        parser.error("Use an interpreter with assertions enabled")
    test(parser.parse_args())
