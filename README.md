# Collatz T-map Census: √3/2 Contraction

**The T-map contracts at √3/2: a Collatz census below 10^6, a length-16 parity-vector bijection, and a coral inverse tree**

Author: Benjamin Stanley Frohman (ORCID: 0009-0006-7068-3718)  
Affiliation: Lewisville, Texas  
Date: 18 September 2026  

## Abstract

The accelerated Collatz map

T(n) = n/2 if n even,  
(3n + 1)/2 if n odd

has a unique coin-flip geometric mean: one even step contributes a factor 1/2, one odd step a factor 3/2, and

√(1/2 · 3/2) = √3 / 2.

A complete census of every positive integer below 10^6 measures that mean as 0.865312 against √3/2 = 0.866025. Relative error 8 · 10^{-4}. On the same window every orbit reaches 1, the delay record is (837799, 524), and the first sixteen parity vectors are in bijection with residue classes modulo 2^k. The inverse graph on a 433-node window is a tree. These are resolved statements. They are not the Collatz conjecture.

This is a resolution note for a finite window, not a proof that every orbit of T reaches the cycle {1, 2}. The Collatz conjecture remains open.

What is resolved by direct computation and finite conjugacy check:
1. every n < 10^6 reaches 1;
2. the delay-record list ending at 837799 with 524 accelerated steps;
3. the geometric mean of T(n)/n on that window equals √3/2 to three digits;
4. the parity-vector map is bijective for every length k = 1, …, 16;
5. a 433-node inverse fragment is a tree (432 edges).

## Zenodo Deposit Instructions

This is a new record and a new DOI. Title the record by the √3/2 contraction, not by the Collatz conjecture solved.

Upload the PDF and the .tex. Does not prove the Collatz conjecture.

Related identifiers:
- 10.5281/zenodo.23629486
- 10.5281/zenodo.23629484
- 10.5281/zenodo.23629488

License: Apache License 2.0

## Status

Computational finite-window resolution. Does not prove Collatz.

## Citation and copyright

Cite this work with [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button).

© 2026 Benjamin Stanley Frohman.

## Lean 4 formalization

`CollatzCensus/` formalizes the finite claims in Lean 4 (toolchain `leanprover/lean4:v4.30.0-rc1`,
Mathlib `v4.30.0-rc1`). Every proof uses only `propext`, `Classical.choice` and `Quot.sound`;
there is no `sorry`, `admit`, `native_decide` or custom axiom. The census of the window is
checked by the Lean kernel itself (`decide +kernel` on a Boolean checker whose soundness is
proved in `CollatzCensus/Checker.lean`). Read [`TRUTH_GATE.md`](TRUTH_GATE.md) first.

"Stopping time" (delay) of `n` means the least `s` with `T^[s] n = 1`.

| Claim | Lean theorem | Result |
|---|---|---|
| every `0 < n < 10^6` reaches 1 under `T` | `CollatzCensus.T_reaches_one` | proved |
| max `T`-stopping time on the window | `CollatzCensus.max_stopping_T` | **329**, at 837799 |
| "max stopping time 524 at 837799" in `T`-steps | `CollatzCensus.paper_claim_max_524_false` | false as written |
| max stopping time of the unaccelerated map `C` | `CollatzCensus.max_stopping_C` | 524, at 837799 |
| delay records on the window | `CollatzCensus.T_records`, `CollatzCensus.C_records` | all 44 of each |
| `π_k : ℤ/2^kℤ → {0,1}^k` bijective, `k = 1..16` | `CollatzCensus.paper_claim_holds` | proved |
| the same for every `k` (Terras) | `CollatzCensus.parity_bijective_all_k` | proved |
| 433-node / 432-edge coral fragment is a tree | `CollatzCensus.coral_C_tree` | proved for the inverse tree of `C` grown 21 levels from 1 |
| mean 0.865312 | — | not formalized (floating-point measurement) |

Rebuild: `lake exe cache get && lake build`. The `Kernel certificate` workflow uploads the
build log, the scans, `#print axioms` for every theorem, the external kernel re-check and a
sha256 manifest as the `kernel-certificate` artifact.
