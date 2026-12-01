# Truth Gate

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.

Read this before touching any Lean statement or writing any public claim about this repository.

`CollatzCensus/Semantics.lean` holds the lock:

* `paper_claim`: an independent Lean transcription of the paper's words, with its own copy
  of the map `T` (`Paper.T`). It never mentions `formal_claim`.
* `formal_claim`: the same statements in the development's vocabulary.
* `intended_correspondence : formal_claim ↔ paper_claim`, proved by translating the map and the
  parity vector (not by `Iff.rfl`).
* `paper_claim_holds` is obtained as `intended_correspondence.mp formal_claim_holds`.

Paper: `Frohman_Collatz_Census_2026.pdf` attached to Zenodo draft 24190356, sha256
`b8e4ec56fc464e1b07cd6a838e721a74ff18115144ec62553c502a5dd24e1cdb`.

**Status: the transcription awaits the author's approval.** Until Benjamin Stanley Frohman
approves `paper_claim`, nothing here is a certified statement of the paper.

## What is in the lock and what is not

| Paper claim | Lean | Status |
|---|---|---|
| every `0 < n < 10^6` reaches 1 under `T` | `paper_claim` (part 1), `T_reaches_one` | proved |
| `π_k : ℤ/2^kℤ → {0,1}^k` bijective for `k = 1..16` | `paper_claim` (part 2); for every `k`: `parity_bijective_all_k` | proved |
| max stopping time 524 at 837799, in `T`-steps | `paper_claim_max_524_false` | **false as written**: `T` gives 329 (`max_stopping_T`); 524 is the unaccelerated map (`max_stopping_C`) |
| delay-record table `216367 385 … 837799 524` | `C_records` (all 44 records of `C`); `T_records` (all 44 of `T`) | the table's step counts are `C`-steps |
| orbit of 27: 111 `T`-steps, peak 9232 | `T_delay_27_ne_111`, `C_seed_27`, `T_seed_27` | **false for `T`** (70 steps, peak 4616); true for `C` |
| 433-node, 432-edge inverse fragment is a tree | `coral_C_tree` | proved for the reconstruction (inverse tree of `C`, 21 levels); the paper does not define the window, and no depth truncation of `T`'s inverse tree has 433 nodes |
| measured mean 0.865312 | none | not formalized: a floating-point measurement with no definition in the paper |

Never change a locked statement to make it pass. A change to `paper_claim` needs the author's
explicit approval.
