/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair

/-!
# CollatzCensus.ChunksC.Part6

Kernel evaluation of the census checker for the map `C` on the seeds
`600000 ≤ n < 700000`, in ten blocks of `10^4` seeds. Each block is closed by
`decide +kernel` (the kernel itself evaluates the Boolean checker; no `native_decide`).
-/

namespace CollatzCensus

/-- Census block 60 for `C`: seeds `600000 ≤ n < 610000`. -/
theorem chunkC_60 : Kernel.allCheck Kernel.stepC RC 1000 (60 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 61 for `C`: seeds `610000 ≤ n < 620000`. -/
theorem chunkC_61 : Kernel.allCheck Kernel.stepC RC 1000 (61 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 62 for `C`: seeds `620000 ≤ n < 630000`. -/
theorem chunkC_62 : Kernel.allCheck Kernel.stepC RC 1000 (62 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 63 for `C`: seeds `630000 ≤ n < 640000`. -/
theorem chunkC_63 : Kernel.allCheck Kernel.stepC RC 1000 (63 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 64 for `C`: seeds `640000 ≤ n < 650000`. -/
theorem chunkC_64 : Kernel.allCheck Kernel.stepC RC 1000 (64 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 65 for `C`: seeds `650000 ≤ n < 660000`. -/
theorem chunkC_65 : Kernel.allCheck Kernel.stepC RC 1000 (65 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 66 for `C`: seeds `660000 ≤ n < 670000`. -/
theorem chunkC_66 : Kernel.allCheck Kernel.stepC RC 1000 (66 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 67 for `C`: seeds `670000 ≤ n < 680000`. -/
theorem chunkC_67 : Kernel.allCheck Kernel.stepC RC 1000 (67 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 68 for `C`: seeds `680000 ≤ n < 690000`. -/
theorem chunkC_68 : Kernel.allCheck Kernel.stepC RC 1000 (68 * 10000) 10000 = true := by
  decide +kernel

/-- Census block 69 for `C`: seeds `690000 ≤ n < 700000`. -/
theorem chunkC_69 : Kernel.allCheck Kernel.stepC RC 1000 (69 * 10000) 10000 = true := by
  decide +kernel

end CollatzCensus
