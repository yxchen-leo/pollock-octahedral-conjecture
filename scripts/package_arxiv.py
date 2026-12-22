"""Make a deterministic TeX-only ZIP for local inspection. Does not submit or upload."""
import argparse
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]


DEFAULT = ROOT / "build" / "paper-source.zip"


def pack(output=DEFAULT):
    output.parent.mkdir(parents=True, exist_ok=True)
    folder = ROOT / "paper"
    tex = sorted(p for p in folder.rglob("*.tex") if p.is_file())
    if folder / "main.tex" not in tex or any(p.is_symlink() for p in tex):
        raise SystemExit("Check the paper tree")
    with ZipFile(output, "w") as z:
        for file in tex:
            item = ZipInfo(file.relative_to(folder).as_posix(), (2026, 12, 22, 0, 0, 0))
            item.external_attr = 0o100644 << 16
            z.writestr(item, file.read_bytes(), compress_type=ZIP_DEFLATED)
    with ZipFile(output) as z:
        if z.testzip() or set(z.namelist()) != {p.relative_to(folder).as_posix() for p in tex}:
            raise SystemExit("Archive verification failed")
    print(f"PASS {output.name} ({len(tex)} TeX files)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT)
    target = parser.parse_args().out
    if target.suffix.lower() != ".zip":
        parser.error("select a .zip file")
    pack(target)
