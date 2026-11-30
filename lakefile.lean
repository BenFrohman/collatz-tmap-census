/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lake

/-!
# lakefile

Builds every Lean module of the census (all are imported by `CollatzCensus.lean`;
`scripts/check_lean_coverage.py` fails CI if one is not).
-/

open Lake DSL

package «CollatzCensus»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0-rc1"

@[default_target]
lean_lib «CollatzCensus» where
  roots := #[`CollatzCensus]
