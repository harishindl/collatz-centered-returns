# Exact rigidity of centered power-of-two returns in accelerated Collatz dynamics

Harish Thotli, independent researcher, Germany · ORCID [0009-0005-7564-7057](https://orcid.org/0009-0005-7564-7057)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25150153.svg)](https://doi.org/10.5281/zenodo.25150153)

Preprint, version 1, 13 December 2026. Not peer reviewed. The archived record, with checksums, is on Zenodo:
**https://doi.org/10.5281/zenodo.25150153** (all versions: https://doi.org/10.5281/zenodo.25150152).

## Results

For the accelerated (Syracuse) Collatz map T(x) = (3x+1)/2^v2(3x+1), a step is *exceptional* if its 2-adic valuation is not 2.

| | Statement | Status |
|---|---|---|
| Theorem 1 | Segments from 1+2^a to 1+2^b with at most one exceptional step: only 3 → 5 and 17 → 13 → 5, so F(1,1) = 2 | proved; Lean 4 verified |
| Theorem 2 | Endpoint signed binary weight ≤ k, at most m exceptional steps: length ≤ (m+1)·D(2k+2m) | proved; constant ineffective |
| Theorem 3 | Around the fixed point −1: only the cycle −5 → −7 → −5 | proved; Lean 4 verified |
| Theorem 4 | Two exceptional steps, at most 7 valuation-two steps between them: only 9 → 7 → 11 → 17 | proved, computer-assisted |
| Corollary | Every such segment with at most two exceptional steps and a < 131072 has length ≤ 3 | follows |

## Contents

- `paper/`: the PDF and the LaTeX source.
- `lean/TS40_universal.lean`: the Lean 4 + Mathlib proofs of Theorems 1 and 3 (`MATEX.TS40.ts40`, `MATEX.TS40.neg_centre`), with the check log.
- `scripts/ts42_two_exceptions.py`: the computer-assisted part of Theorem 4. It prints every excluding prime, and `logs/06_ts42_two_exceptions.log` ends with `ALL PROVED`.
- `scripts/independent_scan.py`, `scripts/TS40_check.py`: the exact-integer scans.
- `logs/`: the output of every run.

To reproduce:

```bash
python3 -I scripts/ts42_two_exceptions.py 7    # about 2 minutes
python3 -I scripts/independent_scan.py 8192 3
```

To check the Lean file, paste it into https://live.lean-lang.org (Mathlib), or run `lake env lean lean/TS40_universal.lean` in a Mathlib project.

## Use of generative AI

The research questions of the MATEX project, including the one answered here, were posed and directed by the author. OpenAI's ChatGPT and Anthropic's Claude were used to formulate precise statements, develop and review proofs, run the computations, produce the Lean 4 formalization, search the literature and draft the text. The author has reviewed the results and takes full responsibility for the content.

## Licence

The paper is licensed under CC BY 4.0 and the code under MIT (see `LICENSE`).

## Citation

Thotli, H. (2026). *Exact rigidity of centered power-of-two returns in accelerated Collatz dynamics* (Version v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25150153
