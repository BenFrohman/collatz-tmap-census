/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksT.Part6

Kernel evaluation of the census checker for the map `T` on the seeds
`600000 ≤ n < 700000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 60 for `T`: seeds `600000 ≤ n < 610000`. -/
theorem chunkT_60 : Kernel.allCheck Kernel.stepT RT 1000 (60 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 61 for `T`: seeds `610000 ≤ n < 620000`. -/
theorem chunkT_61 : Kernel.allCheck Kernel.stepT RT 1000 (61 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 62 for `T`: seeds `620000 ≤ n < 630000`. -/
theorem chunkT_62 : Kernel.allCheck Kernel.stepT RT 1000 (62 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 63 for `T`: seeds `630000 ≤ n < 640000`. -/
theorem chunkT_63 : Kernel.allCheck Kernel.stepT RT 1000 (63 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 64 for `T`: seeds `640000 ≤ n < 650000`. -/
theorem chunkT_64 : Kernel.allCheck Kernel.stepT RT 1000 (64 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 65 for `T`: seeds `650000 ≤ n < 660000`. -/
theorem chunkT_65 : Kernel.allCheck Kernel.stepT RT 1000 (65 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 66 for `T`: seeds `660000 ≤ n < 670000`. -/
theorem chunkT_66 : Kernel.allCheck Kernel.stepT RT 1000 (66 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 67 for `T`: seeds `670000 ≤ n < 680000`. -/
theorem chunkT_67 : Kernel.allCheck Kernel.stepT RT 1000 (67 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 68 for `T`: seeds `680000 ≤ n < 690000`. -/
theorem chunkT_68 : Kernel.allCheck Kernel.stepT RT 1000 (68 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 69 for `T`: seeds `690000 ≤ n < 700000`. -/
theorem chunkT_69 : Kernel.allCheck Kernel.stepT RT 1000 (69 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
