#!/usr/bin/env python3
"""
Hostile negative-control suite (44 distinct perturbations across witnesses,
DIMACS CNFs, pure-RUP LRAT streams, and Lean 4 type/judgment checks).

Exercises verifier/verifier_frozen.py and the Lean 4 project in a clean
temporary directory without mutating any repository file.
Zero bare `assert` statements (safe under `python3 -O`).
"""

import gzip
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "verifier" / "verifier_frozen.py"
WITNESS_DIR = ROOT / "witnesses"
PROOFS_DIR = ROOT / "proofs"
LEAN_DIR = ROOT / "lean"


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"CONTROL SUITE FAILED: {msg}")


def run_verifier(*args):
    return subprocess.run(
        [sys.executable, "-O", str(VERIFIER), *args],
        capture_output=True,
        text=True,
    )


def expect_reject(tag, args, counters):
    res = run_verifier(*args)
    require(res.returncode != 0, f"HOSTILE CONTROL ACCEPTED (should reject): {tag}\nstdout={res.stdout}")
    counters["rejected"] += 1
    msg = (res.stderr or res.stdout).strip().splitlines()[0] if (res.stderr or res.stdout).strip() else ""
    print(f"  [REJECT {counters['rejected']:02d}] {tag}: {msg[:100]}")


def main():
    counters = {"rejected": 0}
    with tempfile.TemporaryDirectory(prefix="kneser_hostile_") as tmpdir:
        tmp = Path(tmpdir)

        # Positive control: unmodified f7k3 CNF + LRAT
        pos = run_verifier("lrat", str(PROOFS_DIR / "f7k3.cnf.gz"), str(PROOFS_DIR / "f7k3.lrat.gz"))
        require(pos.returncode == 0 and pos.stdout.startswith("PASS "), f"positive control failed: {pos.stderr}")

        # --- 14 Witness Hostile Controls ---
        p12_lines = (WITNESS_DIR / "p12_k3.txt").read_text(encoding="ascii").splitlines()
        f12_lines = (WITNESS_DIR / "f12_k3.txt").read_text(encoding="ascii").splitlines()
        p18_lines = (WITNESS_DIR / "p18_k4.txt").read_text(encoding="ascii").splitlines()

        def write_w(name, lines):
            p = tmp / name
            p.write_text("\n".join(lines) + "\n", encoding="ascii")
            return str(p)

        # W01: duplicate key with different color
        expect_reject("W01_dup_diff_color", ["witness", write_w("w01.txt", p12_lines + ["7 2"]), "partial", "12", "3", "3"], counters)
        # W02: repeated identical key
        expect_reject("W02_dup_same_color", ["witness", write_w("w02.txt", p12_lines + [p12_lines[1]]), "partial", "12", "3", "3"], counters)
        # W03: out-of-range high bit
        expect_reject("W03_high_bit", ["witness", write_w("w03.txt", p12_lines + [f"{(1 << 12) | 3} 1"]), "partial", "12", "3", "3"], counters)
        # W04: wrong popcount (weight 2 instead of 3)
        expect_reject("W04_bad_weight", ["witness", write_w("w04.txt", p12_lines + ["3 1"]), "partial", "12", "3", "3"], counters)
        # W05: color exceeds q
        expect_reject("W05_color_gt_q", ["witness", write_w("w05.txt", [p12_lines[0], "7 4"] + p12_lines[2:]), "partial", "12", "3", "3"], counters)
        # W06: negative color
        expect_reject("W06_negative_color", ["witness", write_w("w06.txt", [p12_lines[0], "7 -1"] + p12_lines[2:]), "partial", "12", "3", "3"], counters)
        # W07: zero color in full witness entry
        expect_reject("W07_full_zero_entry", ["witness", write_w("w07.txt", [f12_lines[0], "7 0"] + f12_lines[2:]), "full", "12", "3", "4"], counters)
        # W08: zero default in full witness header
        expect_reject("W08_full_zero_default", ["witness", write_w("w08.txt", ["sparse full 12 3 4 0"] + f12_lines[1:]), "full", "12", "3", "4"], counters)
        # W09: delete critical triple 224 from p12_k3
        expect_reject("W09_delete_triple_224", ["witness", write_w("w09.txt", [l for l in p12_lines if not l.startswith("224 ")]), "partial", "12", "3", "3"], counters)
        # W10: delete critical 4-set from p18_k4
        expect_reject("W10_delete_4set_p18", ["witness", write_w("w10.txt", p18_lines[:-1]), "partial", "18", "4", "4"], counters)
        # W11: empty partial witness
        expect_reject("W11_empty_partial", ["witness", write_w("w11.txt", ["sparse partial 12 3 3 0"]), "partial", "12", "3", "3"], counters)
        # W12: constant full 1-coloring at K(7,3)
        expect_reject("W12_constant_k73", ["witness", write_w("w12.txt", ["sparse full 7 3 1 1"]), "full", "7", "3", "1"], counters)
        # W13: sparse partial with nonzero default
        expect_reject("W13_partial_nonzero_default", ["witness", write_w("w13.txt", ["sparse partial 12 3 3 1"] + p12_lines[1:]), "partial", "12", "3", "3"], counters)
        # W14: recolor triple 224 from 2 to 1 in p12_k3
        expect_reject("W14_recolor_224", ["witness", write_w("w14.txt", [("224 1" if l.startswith("224 ") else l) for l in p12_lines]), "partial", "12", "3", "3"], counters)

        # --- 7 CNF Hostile Controls (paired against valid f7k3 LRAT) ---
        cnf_lines = gzip.decompress((PROOFS_DIR / "f7k3.cnf.gz").read_bytes()).decode("ascii").splitlines()
        lrat_lines = gzip.decompress((PROOFS_DIR / "f7k3.lrat.gz").read_bytes()).decode("ascii").splitlines()
        lrat_ok_path = tmp / "f7k3_ok.lrat"
        lrat_ok_path.write_text("\n".join(lrat_lines) + "\n", encoding="ascii")
        cnf_ok_path = tmp / "f7k3_ok.cnf"
        cnf_ok_path.write_text("\n".join(cnf_lines) + "\n", encoding="ascii")

        def write_c(name, lines):
            p = tmp / name
            p.write_text("\n".join(lines) + "\n", encoding="ascii")
            return str(p)

        # C01: flipped anchor literal
        c01 = cnf_lines[:]
        for idx, l in enumerate(c01):
            if l.strip() == "1 0":
                c01[idx] = "-1 0"
                break
        expect_reject("C01_anchor_flip", ["lrat", write_c("c01.cnf", c01), str(lrat_ok_path)], counters)
        # C02: duplicated clause (mismatches header clause count)
        expect_reject("C02_dup_clause_count", ["lrat", write_c("c02.cnf", cnf_lines + [cnf_lines[-1]]), str(lrat_ok_path)], counters)
        # C03: missing clause
        expect_reject("C03_missing_clause", ["lrat", write_c("c03.cnf", cnf_lines[:-1]), str(lrat_ok_path)], counters)
        # C04: variable index overflow
        expect_reject("C04_var_overflow", ["lrat", write_c("c04.cnf", cnf_lines[:-1] + ["999999 0"]), str(lrat_ok_path)], counters)
        # C05: false header clause count
        hdr_parts = cnf_lines[0].split()
        expect_reject("C05_false_header_count", ["lrat", write_c("c05.cnf", [f"p cnf {hdr_parts[2]} {int(hdr_parts[3]) + 1}"] + cnf_lines[1:]), str(lrat_ok_path)], counters)
        # C06: unterminated clause (missing trailing 0)
        expect_reject("C06_unterminated_clause", ["lrat", write_c("c06.cnf", cnf_lines[:-1] + ["1 2"]), str(lrat_ok_path)], counters)
        # C07: corrupted literal in clause 1
        c07 = cnf_lines[:]
        c07[1] = "1 2 0"
        expect_reject("C07_corrupted_clause", ["lrat", write_c("c07.cnf", c07), str(lrat_ok_path)], counters)

        # --- 13 LRAT Hostile Controls ---
        def write_l(name, lines):
            p = tmp / name
            p.write_text("\n".join(lines) + "\n", encoding="ascii")
            return str(p)

        # L01: missing terminal empty clause
        expect_reject("L01_no_empty_clause", ["lrat", str(cnf_ok_path), write_l("l01.lrat", lrat_lines[:-1])], counters)
        # L02: truncated hint line (missing trailing 0)
        expect_reject("L02_truncated_hint", ["lrat", str(cnf_ok_path), write_l("l02.lrat", [lrat_lines[0].rsplit(" ", 1)[0]] + lrat_lines[1:])], counters)
        # L03: incomplete RUP conflict (drop last hint of final step)
        last_toks = lrat_lines[-1].split()
        expect_reject("L03_incomplete_conflict", ["lrat", str(cnf_ok_path), write_l("l03.lrat", lrat_lines[:-1] + [" ".join(last_toks[:-2] + ["0"])])], counters)
        # L04: wrong/non-unit hint
        first_toks = lrat_lines[0].split()
        zpos = first_toks.index("0", 1)
        expect_reject("L04_bad_hint", ["lrat", str(cnf_ok_path), write_l("l04.lrat", [" ".join(first_toks[:zpos + 1] + ["1", "0"])] + lrat_lines[1:])], counters)
        # L05: negative hint (RAT step rejected in pure-RUP mode)
        expect_reject("L05_rat_negative_hint", ["lrat", str(cnf_ok_path), write_l("l05.lrat", [" ".join(first_toks[:zpos + 1] + ["-1"] + first_toks[zpos + 1:])] + lrat_lines[1:])], counters)
        # L06: self-referencing hint
        expect_reject("L06_self_hint", ["lrat", str(cnf_ok_path), write_l("l06.lrat", [" ".join(first_toks[:zpos + 1] + [first_toks[0]] + first_toks[zpos + 1:])] + lrat_lines[1:])], counters)
        # L07: future clause ID hint
        expect_reject("L07_future_hint", ["lrat", str(cnf_ok_path), write_l("l07.lrat", [" ".join(first_toks[:zpos + 1] + ["999999"] + first_toks[zpos + 1:])] + lrat_lines[1:])], counters)
        # L08: repeated clause ID
        expect_reject("L08_repeated_id", ["lrat", str(cnf_ok_path), write_l("l08.lrat", [lrat_lines[0], lrat_lines[0]] + lrat_lines[1:])], counters)
        # L09: extra trailing step after empty clause
        last_id = int(last_toks[0])
        expect_reject("L09_trailing_step", ["lrat", str(cnf_ok_path), write_l("l09.lrat", lrat_lines + [f"{last_id + 1} 1 0 {last_id} 0"])], counters)
        # L10: altered learned literal
        expect_reject("L10_altered_learned_lit", ["lrat", str(cnf_ok_path), write_l("l10.lrat", [f"{first_toks[0]} 99 0 " + " ".join(first_toks[zpos + 1:])] + lrat_lines[1:])], counters)
        # L11: fake premature empty clause
        expect_reject("L11_fake_empty", ["lrat", str(cnf_ok_path), write_l("l11.lrat", [f"{first_toks[0]} 0 1 0"])], counters)
        # L12: reference to deleted clause
        first_hint = first_toks[zpos + 1]
        expect_reject("L12_deleted_hint", ["lrat", str(cnf_ok_path), write_l("l12.lrat", [f"d {first_hint} 0"] + lrat_lines)], counters)
        # L13: reference to skipped clause ID in trimmed stream (p10k3r0h3 skips ID 16353)
        p10_cnf = PROOFS_DIR / "p10k3r0h3.cnf.gz"
        p10_lrat_lines = gzip.decompress((PROOFS_DIR / "p10k3r0h3.lrat.gz").read_bytes()).decode("ascii").splitlines()
        p10_last = p10_lrat_lines[-1].split()
        expect_reject(
            "L13_skipped_id_ref",
            ["lrat", str(p10_cnf), write_l("l13.lrat", p10_lrat_lines[:-1] + [f"{p10_last[0]} 0 16353 0"])],
            counters,
        )

        # --- 10 Lean 4 Negative Controls (must fail elaboration / typechecking) ---
        lean_snippets = [
            ("N01_false_k63_q0", "theorem bad : KneserCFON.checkFullCFON 6 3 0 [] 1 = true := by decide"),
            ("N02_false_dup_accept", "theorem bad : KneserCFON.checkFullCFON 6 3 2 [(7, 1), (7, 2)] 1 = true := by decide"),
            ("N03_false_popcount", "theorem bad : KneserCFON.checkFullCFON 6 3 1 [(1, 1)] 1 = true := by decide"),
            ("N04_false_oob_mask", "theorem bad : KneserCFON.checkFullCFON 6 3 1 [(67, 1)] 1 = true := by decide"),
            ("N05_false_empty_k73", "theorem bad : KneserCFON.checkSparsePartialCFON 7 3 2 [] = true := by decide"),
            ("N06_false_const_k73", "theorem bad : KneserCFON.checkFullCFON 7 3 1 [] 1 = true := by decide"),
            ("N07_false_oob_domain", "theorem bad : KneserCFON.checkSparsePartialCFON 2 3 1 [] = true := by decide"),
            ("N08_false_zero_k", "theorem bad : KneserCFON.checkFullCFON 4 0 1 [] 1 = true := by decide"),
            ("N09_type_n27_vs_28", "theorem bad : ¬ ∃ c : KneserCFON.KVertex 27 4 -> Nat, KneserCFON.IsPartialCFON 27 4 4 c := KneserCFON.partial_lower_k4_n28 (by omega)"),
            ("N10_type_q2_vs_3", "theorem bad : ¬ ∃ c : KneserCFON.KVertex 12 3 -> Nat, KneserCFON.IsPartialCFON 12 3 3 c := KneserCFON.partial_k3_q2_n12 (by omega)"),
        ]
        for tag, snippet in lean_snippets:
            lf = tmp / f"{tag}.lean"
            lf.write_text(f"import KneserCFON\n{snippet}\n", encoding="utf-8")
            res = subprocess.run(
                ["lake", "env", "lean", str(lf)],
                cwd=str(LEAN_DIR),
                capture_output=True,
                text=True,
            )
            require(res.returncode != 0, f"LEAN NEGATIVE CONTROL ACCEPTED (should fail): {tag}")
            counters["rejected"] += 1
            first_err = (res.stdout + res.stderr).strip().splitlines()[0] if (res.stdout + res.stderr).strip() else "error"
            print(f"  [REJECT {counters['rejected']:02d}] {tag}: {first_err[:100]}")

    require(counters["rejected"] == 44, f"expected 44 rejections, got {counters['rejected']}")
    print(f"HOSTILE CONTROLS PASS: {counters['rejected']}/44 rejected cleanly (1 positive control passed).")


if __name__ == "__main__":
    main()
