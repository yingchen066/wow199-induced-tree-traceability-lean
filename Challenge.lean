/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Challenge Specification: WOWII Conjecture 199 (Induced Trees, Connectivity, and Traceability)

Self-contained Mathlib-only specification of structural traceability results for
Written on the Wall II Conjecture 199 (Graffiti.pc, 2006):
if `G` is a finite simple connected graph on `n > 1` vertices satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, then `G` has a Hamiltonian path.

The definitions `vertexConnectivity` and `largestInducedTreeSize` match
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean`
from `google-deepmind/formal-conjectures` verbatim.
-/

@[expose] public section

namespace WOW199Challenge

open SimpleGraph

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of `|V| - 1`.
Graphs with at most one vertex have vertex connectivity zero.
Matches `SimpleGraph.vertexConnectivity` from `google-deepmind/formal-conjectures` verbatim. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- The maximum number of vertices in an induced subtree of `G`.
Matches `SimpleGraph.largestInducedTreeSize` from `google-deepmind/formal-conjectures` verbatim. -/
noncomputable def largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree}

/-- `G` is claw-free (`K_{1,3}`-free): no vertex has three pairwise non-adjacent neighbors. -/
def IsClawFree {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ c x y z : α, x ≠ y → x ≠ z → y ≠ z →
    G.Adj c x → G.Adj c y → G.Adj c z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

/-- `G` is `P₅`-free: it contains no induced path on 5 vertices. -/
def IsP5Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ v₀ v₁ v₂ v₃ v₄ : α,
    G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₄ →
    ¬G.Adj v₀ v₂ → ¬G.Adj v₀ v₃ → ¬G.Adj v₀ v₄ →
    ¬G.Adj v₁ v₃ → ¬G.Adj v₁ v₄ → ¬G.Adj v₂ v₄ →
    v₀ = v₂ ∨ v₀ = v₃ ∨ v₀ = v₄ ∨ v₁ = v₃ ∨ v₁ = v₄ ∨ v₂ = v₄

/-- **Theorem 1 (WOWII #199 for `κ(G) ≤ 2`)**: Every finite connected graph with `n > 1`,
`vertexConnectivity G ≤ 2`, and `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
has a Hamiltonian path. Strictly extends PR `#8949` (`κ ≤ 1`) to `κ ≤ 2`. -/
theorem conjecture199_of_vertexConnectivity_le_two
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ2 : vertexConnectivity G ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- **Theorem 2 (2-Connected `{P₅, K_{1,4}, fork}`-Free Traceability)**:
Every 2-connected graph with `largestInducedTreeSize G ≤ 4` has a Hamiltonian path.
Directly extends Wang–Xiong (*Electron. J. Combin.* 32(3), #P3.5, 2025). -/
theorem largestInducedTreeSize_le_four_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- **Theorem 3 (Claw-Free `P₅`-Free Hamiltonicity via Ryjáček Closure)**:
Every 2-connected `{K_{1,3}, P₅}`-free graph on at least 3 vertices is Hamiltonian. -/
theorem clawFree_p5Free_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp5 : IsP5Free G) :
    G.IsHamiltonian := by
  sorry

/-- **Theorem 4 (Chvátal–Erdős Traceability for All `κ ≥ 1`)**:
If `G` is connected with `n > 1` and every independent set has size at most
`vertexConnectivity G + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- **Theorem 5 (Clique-Separator Toughness for All `κ ≥ 1`)**:
In any connected graph `G` (`n > 1`) with `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
every clique `S` satisfies both the traceability toughness bound `c(G - S) ≤ |S| + 1` and
the quadratic double-star bound `2 * c(G - S) ≤ |S| + 2 * κ(G) + 1`. -/
theorem cliqueSeparator_toughness
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hS : G.IsClique (S : Set α)) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
        S.card + 2 * vertexConnectivity G + 1 := by
  sorry

/-- **Theorem 6 (Universal-Vertex / Complete-Join Stability, All `κ ≥ 1`)**:
Every graph on `n > 1` vertices containing a universal vertex and satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path. -/
theorem conjecture199_of_universal_vertex
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hu : ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- **Theorem 7 (Unbounded Independence Number at Sharp Equality `κ = 2, tree = 4`)**:
For every `m ≥ 1`, there exists a connected graph `M_m` on `3m + 2` vertices with
`vertexConnectivity M_m = 2`, `largestInducedTreeSize M_m = 4` (tight WOWII #199 equality),
and an independent set of size `m + 2`. Thus Chvátal–Erdős fails by an arbitrarily large
margin even at `κ = 2`. -/
theorem unbounded_alpha_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (3 * m + 2)),
      G.Connected ∧
      vertexConnectivity G = 2 ∧
      largestInducedTreeSize G = 4 ∧
      ∃ I : Finset (Fin (3 * m + 2)), G.IsIndepSet (I : Set (Fin (3 * m + 2))) ∧ I.card = m + 2 := by
  sorry

end WOW199Challenge
