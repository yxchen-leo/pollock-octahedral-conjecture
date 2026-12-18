"""Make a deterministic TeX-only ZIP for local inspection. Does not submit or upload."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]


def pack():
    output = ROOT / "build" / "paper-source.zip"
    output.parent.mkdir(exist_ok=True)
    folder = ROOT / "paper"
    tex = sorted(p for p in folder.rglob("*.tex") if p.is_file())
    if folder / "main.tex" not in tex or any(p.is_symlink() for p in tex):
        raise SystemExit("Check the paper tree")
    with ZipFile(output, "w") as z:
        for file in tex:
            item = ZipInfo(file.relative_to(folder).as_posix(), (2026, 12, 18, 0, 0, 0))
            item.external_attr = 0o100644 << 16
            z.writestr(item, file.read_bytes(), compress_type=ZIP_DEFLATED)
    with ZipFile(output) as z:
        if z.testzip() or set(z.namelist()) != {p.relative_to(folder).as_posix() for p in tex}:
            raise SystemExit("Archive verification failed")
    print(f"PASS build/paper-source.zip ({len(tex)} TeX files)")


if __name__ == "__main__":
    pack()
