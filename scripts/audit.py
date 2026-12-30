#!/usr/bin/env python3
"""
Portable verification of all 56 coloring witnesses and all 50 CNF/LRAT pairs
using verifier/verifier_frozen.py (checked against verifier_frozen.sha256 first).

Losslessly reassembles proofs/q11r2.lrat.gz.part* into a temporary file and
verifies its exact SHA-256 digest before LRAT replay.

Zero bare `assert` statements (safe under `python3 -O`).
"""

import hashlib
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "verifier" / "verifier_frozen.py"
VERIFIER_SHA = ROOT / "verifier" / "verifier_frozen.sha256"
WITNESS_DIR = ROOT / "witnesses"
PROOFS_DIR = ROOT / "proofs"

EXPECTED_Q11R2_LRAT_SHA256 = "29703332516a30092ee79ec7d896d44670a24b04d716e7c70c65a24d841cf288"


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"AUDIT FAILED: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_frozen_verifier_digest():
    line = VERIFIER_SHA.read_text(encoding="ascii").strip()
    expected_hex, rel_path = line.split(None, 1)
    require(rel_path == "verifier/verifier_frozen.py", f"unexpected path in verifier_frozen.sha256: {rel_path}")
    actual_hex = sha256_file(VERIFIER)
    require(actual_hex == expected_hex, f"verifier SHA-256 mismatch: {actual_hex} != {expected_hex}")


def reassemble_split_lrat(tmpdir):
    parts = sorted(PROOFS_DIR.glob("q11r2.lrat.gz.part*"))
    require(len(parts) >= 2, f"expected split parts for q11r2.lrat.gz, found {len(parts)}")
    out_path = Path(tmpdir) / "q11r2.lrat.gz"
    h = hashlib.sha256()
    with open(out_path, "wb") as dst:
        for part in parts:
            data = part.read_bytes()
            h.update(data)
            dst.write(data)
    actual_hex = h.hexdigest()
    require(
        actual_hex == EXPECTED_Q11R2_LRAT_SHA256,
        f"reassembled q11r2.lrat.gz SHA-256 mismatch: {actual_hex} != {EXPECTED_Q11R2_LRAT_SHA256}",
    )
    return out_path


def main():
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    verify_frozen_verifier_digest()

    witnesses = sorted(WITNESS_DIR.glob("*.txt"))
    cnfs = sorted(PROOFS_DIR.glob("*.cnf.gz"))
    require(len(witnesses) == 56, f"expected 56 witness files, found {len(witnesses)}")
    require(len(cnfs) == 50, f"expected 50 CNF files, found {len(cnfs)}")

    workers = int(os.environ.get("AUDIT_WORKERS", str(min(6, max(2, os.cpu_count() or 4)))))

    with tempfile.TemporaryDirectory(prefix="kneser_cfon_audit_") as tmpdir:
        q11r2_lrat = reassemble_split_lrat(tmpdir)

        lrat_pairs = []
        for cnf in cnfs:
            stem = cnf.name[:-7]  # strip .cnf.gz
            if stem == "q11r2":
                lrat = q11r2_lrat
            else:
                lrat = PROOFS_DIR / f"{stem}.lrat.gz"
            require(lrat.exists(), f"missing LRAT proof for {stem}: {lrat}")
            lrat_pairs.append((stem, cnf, lrat))

        # Largest LRATs first so parallel pool finishes quickly
        lrat_pairs.sort(key=lambda item: -item[2].stat().st_size)

        def check_witness(wpath):
            header = wpath.read_text(encoding="ascii").splitlines()[0].split()
            require(len(header) >= 5 and header[0] == "sparse", f"unexpected witness header in {wpath.name}")
            cmd = [sys.executable, "-O", str(VERIFIER), "witness", str(wpath)] + header[1:5]
            out = subprocess.check_output(cmd, text=True).strip()
            require(out.startswith("PASS "), f"witness rejected {wpath.name}: {out}")
            return wpath.name, out

        def check_lrat(item):
            stem, cnf, lrat = item
            cmd = [sys.executable, "-O", str(VERIFIER), "lrat", str(cnf), str(lrat)]
            out = subprocess.check_output(cmd, text=True).strip()
            require(out.startswith("PASS "), f"LRAT rejected {stem}: {out}")
            return stem, out

        with ThreadPoolExecutor(max_workers=workers) as pool:
            lrat_futures = [pool.submit(check_lrat, item) for item in lrat_pairs]
            wit_futures = [pool.submit(check_witness, w) for w in witnesses]

            wit_results = [f.result() for f in wit_futures]
            lrat_results = [f.result() for f in lrat_futures]

    for name, out in sorted(wit_results):
        print(f"WITNESS {name}: {out}")
    for stem, out in sorted(lrat_results):
        print(f"LRAT {stem}: {out}")

    print(
        f"AUDIT PASS: {len(wit_results)}/56 witnesses verified, "
        f"{len(lrat_results)}/50 CNF+LRAT pure-RUP refutations verified."
    )


if __name__ == "__main__":
    main()
