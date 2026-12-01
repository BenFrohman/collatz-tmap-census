/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import CollatzCensus.Semantics

/-!
# CollatzCensus.Axioms

`#print axioms` for the headline theorems. The output lands in the build log, which CI scans;
each must depend on at most `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms CollatzCensus.intended_correspondence
#print axioms CollatzCensus.paper_claim_holds
#print axioms CollatzCensus.parity_bijective_all_k
#print axioms CollatzCensus.paper_claim_max_524_false
#print axioms CollatzCensus.max_stopping_T
#print axioms CollatzCensus.max_stopping_C
#print axioms CollatzCensus.coral_C_tree
#print axioms CollatzCensus.T_reaches_one
#print axioms CollatzCensus.C_reaches_one
#print axioms CollatzCensus.T_records
#print axioms CollatzCensus.C_records
#print axioms CollatzCensus.C_seed_27
#print axioms CollatzCensus.T_seed_27
#print axioms CollatzCensus.T_delay_27_ne_111
