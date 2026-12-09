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
public import WOW199

/-!
# Verified Solution for `Challenge.lean` (WOWII Conjecture 199)

Discharges all seven headline theorems of `WOW199Challenge` from `WOW199` using
exclusively Lean 4's three foundational axioms `[propext, Classical.choice, Quot.sound]`.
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

/-- **Theorem 1 (WOWII #199 for `κ(G) ≤ 2`)**. -/
theorem conjecture199_of_vertexConnectivity_le_two
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ2 : vertexConnectivity G ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WOW199.conjecture199_of_vertexConnectivity_le_two G h hκ hκ2

/-- **Theorem 2 (2-Connected `{P₅, K_{1,4}, fork}`-Free Traceability)**. -/
theorem largestInducedTreeSize_le_four_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WOW199.largestInducedTreeSize_le_four_traceable G h2 ht

/-- **Theorem 3 (Claw-Free `P₅`-Free Hamiltonicity via Ryjáček Closure)**. -/
theorem clawFree_p5Free_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp5 : IsP5Free G) :
    G.IsHamiltonian :=
  WOW199.clawFree_p5Free_isHamiltonian G hcard h2 hclaw hp5

/-- **Theorem 4 (Chvátal–Erdős Traceability for All `κ ≥ 1`)**. -/
theorem chvatal_erdos_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WOW199.chvatal_erdos_traceable G h hα

/-- **Theorem 5 (Clique-Separator Toughness for All `κ ≥ 1`)**. -/
theorem cliqueSeparator_toughness
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hS : G.IsClique (S : Set α)) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
        S.card + 2 * vertexConnectivity G + 1 :=
  WOW199.cliqueSeparator_toughness G h hκ S hS

/-- **Theorem 6 (Universal-Vertex / Complete-Join Stability, All `κ ≥ 1`)**. -/
theorem conjecture199_of_universal_vertex
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hu : ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  WOW199.conjecture199_of_universal_vertex G hu hκ

/-- **Theorem 7 (Unbounded Independence Number at Sharp Equality `κ = 2, tree = 4`)**. -/
theorem unbounded_alpha_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (3 * m + 2)),
      G.Connected ∧
      vertexConnectivity G = 2 ∧
      largestInducedTreeSize G = 4 ∧
      ∃ I : Finset (Fin (3 * m + 2)), G.IsIndepSet (I : Set (Fin (3 * m + 2))) ∧ I.card = m + 2 :=
  WOW199.unbounded_alpha_family m hm

end WOW199Challenge
