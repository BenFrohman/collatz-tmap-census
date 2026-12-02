# Truth Gate

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.

Read this before touching any Lean statement or writing any public claim about this repository.

`CollatzCensus/Semantics.lean` holds the lock, `truth-gate.lock.json` records it, and
`scripts/verify_truth_gate.py` (workflow `Truth gate`) checks it.

* `paper_claim`: a Lean transcription of Section 2, "Machine-checked results (Lean 4, official
  CI)", of the corrected paper (version 1.1), one conjunct per Theorem 2.5 to 2.13, with its own
  copies of the definitions (`Paper.T`, `Paper.C`, `Paper.StoppingTime`, `Paper.parity`,
  `Paper.V`, `Paper.G`, `Paper.IsRecord`). It never mentions `formal_claim`.
* `formal_claim`: the same statements in the development's vocabulary.
* `intended_correspondence : formal_claim ↔ paper_claim`, proved by rewriting each paper
  definition into the development's definition (not by `Iff.rfl`).
* `paper_claim_holds` is obtained as `intended_correspondence.mp formal_claim_holds`.

Paper files (sha256 in `truth-gate.lock.json`): `paper/machine-checked.tex`,
`paper/Frohman_Collatz_Census_2026.tex`, `paper/Frohman_Collatz_Census_2026.pdf`.

**Status: approved** by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for
your entire plan"); `truth-gate.lock.json` has `"approved": true`, and the Truth gate workflow
runs `scripts/verify_truth_gate.py --require-approved`.

## What is in the lock and what is not

| Paper statement | Lean | Status |
|---|---|---|
| 2.5 every `0 < n < 10^6` reaches 1 under `T` and under `C` | `T_reaches_one`, `C_reaches_one` | proved |
| 2.6 `π_k : ℤ/2^kℤ → {0,1}^k` bijective for every `k` | `parity_bijective_all_k` | proved |
| 2.7 max `C`-stopping time 524, at 837799 | `max_stopping_C` | proved |
| 2.8 max `T`-stopping time 329, at 837799 | `max_stopping_T` | proved |
| 2.9 six `C` delay records `216367 385 … 837799 524` | `C_record_*` (all 44 in `C_records`) | proved |
| 2.10 orbit of 27 under `C`: 111 steps, peak 9232 | `C_seed_27` | proved |
| 2.11 orbit of 27 under `T`: 70 steps, peak 4616 | `T_seed_27` | proved |
| 2.12 inverse tree of `C`, 21 levels: 433 vertices, 432 edges, a tree | `coral_C_tree` | proved |
| 2.13 524 is not the `T`-time of 837799; 111 is not the `T`-time of 27 | `T_delay_837799_ne_524`, `T_delay_27_ne_111` | proved |
| heuristic scale `√3/2`, measured mean `0.865312`, height densities | none | not machine-checked; labelled so in Section 3 of the paper |

Never change a locked statement to make it pass. A change to `paper_claim` needs the author's
explicit approval.
