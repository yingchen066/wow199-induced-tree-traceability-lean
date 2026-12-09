/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199
public import Solution

/-!
# Axiom Audit for `WOW199` and `Solution`

Verifies that all seven headline theorems in `WOW199Challenge` and their underlying
theorems in `WOW199` depend solely on standard Lean 4 logical axioms
(`[propext, Classical.choice, Quot.sound]`):
- `0 sorryAx`
- `0 Lean.ofReduceBool` / `0 Lean.trustCompiler` (`0 native_decide`)
- `0` custom axioms
-/

@[expose] public section

#print axioms WOW199Challenge.conjecture199_of_vertexConnectivity_le_two
#print axioms WOW199Challenge.largestInducedTreeSize_le_four_traceable
#print axioms WOW199Challenge.clawFree_p5Free_isHamiltonian
#print axioms WOW199Challenge.chvatal_erdos_traceable
#print axioms WOW199Challenge.cliqueSeparator_toughness
#print axioms WOW199Challenge.conjecture199_of_universal_vertex
#print axioms WOW199Challenge.unbounded_alpha_family
#print axioms WOW199.inducedClaw_traceable
#print axioms WOW199.largestInducedTreeSize_le_three_traceable
