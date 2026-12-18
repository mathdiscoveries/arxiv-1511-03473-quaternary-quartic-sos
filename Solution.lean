/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QuaternaryQuarticSos

/-!
# Palomar Solution: Disproof of Pasechnik's Conjecture on Single-Multiplier SOS Certificates for Quaternary Quartics (arXiv:1511.03473v4)

Re-exports the definitions of `QuaternaryQuarticSos/Defs.lean` and the nine proved theorems
matching `Challenge.lean` and `comparator.json`:
1. `QuaternaryQuarticSos.not_quaternary_quartic_single_multiplier_sos`
2. `QuaternaryQuarticSos.counterexample_homogeneous_and_nonneg`
3. `QuaternaryQuarticSos.counterexample_disc_not_sos`
4. `QuaternaryQuarticSos.rank2_reduction`
5. `QuaternaryQuarticSos.counterexample_af_not_sos`
6. `QuaternaryQuarticSos.counterexample_S0_not_sos`
7. `QuaternaryQuarticSos.counterexample_disc_change_of_vars`
8. `QuaternaryQuarticSos.counterexample_S0_nonneg`
9. `QuaternaryQuarticSos.newton_support_of_squares`
-/
