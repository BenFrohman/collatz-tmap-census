/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Kernel
import CollatzCensus.Stair
import CollatzCensus.Basic
import CollatzCensus.Checker
import CollatzCensus.ChunksT.Part0
import CollatzCensus.ChunksT.Part1
import CollatzCensus.ChunksT.Part2
import CollatzCensus.ChunksT.Part3
import CollatzCensus.ChunksT.Part4
import CollatzCensus.ChunksT.Part5
import CollatzCensus.ChunksT.Part6
import CollatzCensus.ChunksT.Part7
import CollatzCensus.ChunksT.Part8
import CollatzCensus.ChunksT.Part9
import CollatzCensus.ChunksC.Part0
import CollatzCensus.ChunksC.Part1
import CollatzCensus.ChunksC.Part2
import CollatzCensus.ChunksC.Part3
import CollatzCensus.ChunksC.Part4
import CollatzCensus.ChunksC.Part5
import CollatzCensus.ChunksC.Part6
import CollatzCensus.ChunksC.Part7
import CollatzCensus.ChunksC.Part8
import CollatzCensus.ChunksC.Part9
import CollatzCensus.Window
import CollatzCensus.Parity
import CollatzCensus.Coral
import CollatzCensus.Semantics
import CollatzCensus.Axioms

/-!
# CollatzCensus

Lean 4 formalization of the finite claims of B. S. Frohman, "The T-map contracts at √3/2:
a Collatz census below 10^6, a length-16 parity-vector bijection, and a coral inverse tree"
(18 September 2026). See `CollatzCensus.Semantics` for what is proved and what is not.
-/
