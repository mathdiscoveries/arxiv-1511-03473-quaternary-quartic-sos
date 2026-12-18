/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuaternaryQuarticSos

/-!
# Axiom Verification (`QuaternaryQuarticSos.Verify`)

Audits all nine explicitly listed theorems compared in `comparator.json` via `#print axioms`.
-/

#print axioms QuaternaryQuarticSos.not_quaternary_quartic_single_multiplier_sos
#print axioms QuaternaryQuarticSos.counterexample_homogeneous_and_nonneg
#print axioms QuaternaryQuarticSos.counterexample_disc_not_sos
#print axioms QuaternaryQuarticSos.rank2_reduction
#print axioms QuaternaryQuarticSos.counterexample_af_not_sos
#print axioms QuaternaryQuarticSos.counterexample_S0_not_sos
#print axioms QuaternaryQuarticSos.counterexample_disc_change_of_vars
#print axioms QuaternaryQuarticSos.counterexample_S0_nonneg
#print axioms QuaternaryQuarticSos.newton_support_of_squares
