"""Count simultaneous square leaves and emit kernel proofs for disjoint blocks.

The Python estimates choose upper bounds. Overestimating raises the final
budget. Underestimating breaks a concrete proof by decide +kernel.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import zlib


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(src):
    return hashlib.sha256(src).hexdigest()


def table_bytes(rows):
    return "".join(f"{n} {k}\n" for n, k in rows).encode("ascii")


def measure_piece(data: Path, index: int):
    name = f"GridPiece{index:04d}"
    compressed = (data / (name + ".z")).read_bytes()
    metadata = json.loads((data / (name + ".json")).read_bytes())
    require(digest(compressed) == metadata["archive"], name + " archive")
    source = zlib.decompress(compressed)
    require(digest(source) == metadata["source"], name + " source")
    records = re.findall(r"def spart(\d+)_(\d+) : Slice := \((\d+),\n  (.*?)\)\n",
                         source.decode("utf-8"))
    require(len(records) == len(metadata["stats"]), name + " slice count")
    first = index * 8
    counts = [0] * 8
    parents = [set() for _ in range(8)]
    for (tile, sub, count, expr), stat in zip(records, metadata["stats"]):
        j = int(tile) - first
        n = int(count)
        require(0 <= j < 8 and int(sub) == counts[j] and n == stat[0], name + " index")
        counts[j] += 1
        words = re.findall(r"0x([0-9a-f]+)", expr)
        require(words and all(len(v) <= 4096 for v in words), name + " literal")
        # packets.numeral splits the integer from low to high in 16384-bit limbs.
        data_bits = sum(int(v, 16) << (k * 16384) for k, v in enumerate(words))
        raw = data_bits.to_bytes(n * 15, "little")
        for it in range(0, len(raw), 15):
            x = int.from_bytes(raw[it:it + 15], "little")
            y, z, k = x % (1 << 27), (x >> 27) % (1 << 28), (x >> 55) % 32
            require(9 <= k <= 20 and y % (1 << k) == z % (1 << k) == 0, name + " alignment")
            require((y >> 20) == 58 + (first + j) // 256 and
                    (z >> 20) == (first + j) % 256, name + " tile")
            parents[j].update((y >> d, z >> d, d) for d in range(k + 1, 21))
    require(all(counts), name + " omitted tile")
    # Each split replaces one leaf by four. Repeated addresses share parents.
    return [(n, 1 + 3 * len(parts)) for n, parts in zip(counts, parents)]


def measure(data: Path):
    rows = []
    for index in range(1888):
        rows.extend(measure_piece(data, index))
    validate(rows)
    return rows


def validate(rows):
    require(len(rows) == 15104 and all(1 <= n <= 34 and 1 <= k <= 130 for n, k in rows),
            "Invalid tile inventory")
    require(sum(n for n, _ in rows) == 33446 and sum(k for _, k in rows) == 230957,
            "Unexpected slice or leaf count")


def join(terms):
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    return f"(Budget.join {join(terms[:mid])} {join(terms[mid:])})"


def target(rows, lo, hi):
    return f"Budget {lo} {hi} {sum(k for _, k in rows[lo:hi])}"


def batch(rows, index):
    require(0 <= index < 118, "Invalid batch index")
    lo, hi = 128 * index, 128 * (index + 1)
    text = ["module", "public import SquareBudget"]
    text += [f"import all GridPiece{j:04d}" for j in range(lo // 8, hi // 8)]
    text += ["set_option maxHeartbeats 120000000", "set_option maxRecDepth 65536",
             "namespace Octahedral.Grid.Squares"]
    proof = []
    for i in range(lo, hi):
        count, bound = rows[i]
        names = [f"part{i}_{j}" for j in range(count)]
        terms = "[" + ", ".join("s" + key for key in names) + "]"
        step = "AllChecked.nil"
        for key in reversed(names):
            step = f"(AllChecked.cons ok{key} {step})"
        text.append(f"private theorem cover{i} : Limited {i} {bound} :=\n"
                    f"  ⟨{terms}, {step}, by decide +kernel⟩")
        proof.append(f"(Budget.single cover{i})")
    text += [f"public theorem squareBatch{index} : {target(rows, lo, hi)} :=",
             "  " + join(proof), "end Octahedral.Grid.Squares"]
    return ("\n".join(text) + "\n").encode()


def all_batches(rows):
    text = ["module"] + [f"public import SquareBatch{i:03d}" for i in range(118)]
    text += ["namespace Octahedral.Grid.Squares",
             "public theorem allSquares : " + target(rows, 0, 15104) + " :=",
             "  " + join([f"squareBatch{i}" for i in range(118)]),
             "end Octahedral.Grid.Squares"]
    return ("\n".join(text) + "\n").encode()
