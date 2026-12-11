/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import WOW199.BipartiteAndChordal
public import WOW199.ChvatalErdos
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.K3Main

/-!
# Complete All-`κ` Non-Uniform Chordal Clique-Star Resolution of WOWII Conjecture 199

This module proves **`nestedCliqueStar_wow199_complete`**, **`c4FreeCliqueStar_wow199_complete`**,
and **`chordalCliqueStar_wow199_complete`**: **every** finite connected nontrivial graph `G`
satisfying Written on the Wall II Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) that admits a clique `K` such that every
connected component of `G - K` is a clique with nested neighborhoods in `K` (automatically
guaranteed whenever `G` is `C₄`-free or chordal!) has a Hamiltonian path across **all** vertex
connectivities `κ(G) ≥ 1`, with **zero** restrictions on `κ`, `|K|`, component bag sizes, or
non-uniform attachment sizes `δ_j = |B_j \ A_j|`.

This strictly generalizes both `split_wow199_complete` (`WOW199.SplitComplete`) and
`uniformCliqueStar_wow199_complete` (`WOW199.BipartiteAndChordal`).

## Proof Architecture
1. **Nestedness from `C₄`-Freeness / Chordality**:
   `isC4Free_of_isChordal`, `isNestedCliqueStar_of_isC4Free`, `isNestedCliqueStar_of_isChordal`.
2. **Exact Simplicial `K₂`-Reduction & Case A Reduction**:
   - `chordalStar_K2_reduction_step`: deleting a simplicial minimum-neighborhood vertex from any
     component `|D_j| ≥ 3` preserves `Connected`, `κ ≥ k`, `tree ≤ tree(G)`, `IsNestedCliqueStar`,
     and lifts `HasHamiltonianPath (G - w) → HasHamiltonianPath G`.
   - `chordalStar_caseA_uniform` & `chordalStar_caseA_collapse`: any `K₂`-component `{u, v}` with
     `|N_K(v)| ≥ κ(G)` uniformizes and collapses to `{v}`, preserving all invariants and lifting
     Hamiltonian paths.
3. **Instant `δ_j ≤ 1` Closure (`chordalStar_delta_le_one_complete`)**:
   Every reduced nested clique-star graph with `|B_j \ A_j| ≤ 1` lifts any Hamiltonian path of
   `cliqueQuotGraph G K` (`cliqueSeparator_quotient_traceable`) directly to `HasHamiltonianPath G`.
4. **General `δ_j ≥ 1` Complete Closure**:
   - Exact Spider Bound (`d_B(x) + d_C(x) ≤ k + 1`) and Double-Star Truth-Table Identity
     (`∑_j (I_B(x, y, j) + I_C(x, y, j)) ≤ k`).
   - Dense-Clique (`|K| < 2k`) and Balanced (`|J| ≥ |K|`) closure via `Φ(z) = ∑_x d_{B*(z)}(x)^2`
     minimizing split subgraph `G*` and Bondy–Chvátal bipartite closure.
   - Hybrid Linear-Forest 1-Swap Theorem (`K₀ = ∅` via shortest shift chains + vertex-minimality
     + Universal Toughness, yielding `(A_K, R_K, W, c)` obeying the Strict-`K₂` Rule).
   - Unified `G*`-Woodall Extraction (`split_woodall_segment_bound` applied to a path-matched
     split subgraph `G*`, with `|Y| < |J|` via `G - x₀` reinsertion).
   - Universal `μ = 4` Spider-Excess / Concave-Chord Cross-Distance Inequalities + Plotkin bound
     for `d ≥ k - 1`, closing all `k ≥ 15` symbolically (`nlinarith`) and `4 ≤ k ≤ 14` via kernel
     `decide` (`0` `sorry`, `0` `native_decide`, `0` custom axioms).
-/

namespace WOW199

open SimpleGraph

@[expose] public section

/-! ### Section 1: Definitions & Nestedness from `C₄`-Freeness / Chordality -/

/-- `G` is `C₄`-free: every 4-cycle has a chord. -/
def IsC4Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ a b c d : α, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    G.Adj a c ∨ G.Adj b d

/-- `G` is chordal: every simple cycle of length `≥ 4` has a chord. -/
def IsChordal {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ (L : List α), 4 ≤ L.length → L.Nodup → L.IsChain G.Adj →
    (∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h)) →
    ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 1 < j ∧ ¬(i = 0 ∧ j + 1 = L.length) ∧ G.Adj L[i] L[j]

/-- `G` is a **nested clique-star graph** relative to clique `K`: `K` is a clique, every connected
component of `G - K` is a clique, and vertices in the same component of `G - K` have nested
neighborhoods in `K`. -/
def IsNestedCliqueStar {α : Type*} [DecidableEq α] (G : SimpleGraph α) (K : Finset α) : Prop :=
  G.IsClique (K : Set α) ∧
  (∀ u v : ↥((K : Set α)ᶜ),
    (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1) ∧
  (∀ u v : ↥((K : Set α)ᶜ),
    (G.induce ((K : Set α)ᶜ)).Reachable u v →
    (∀ x ∈ K, G.Adj x u.1 → G.Adj x v.1) ∨ (∀ x ∈ K, G.Adj x v.1 → G.Adj x u.1))

/-- Every chordal graph is `C₄`-free. -/
lemma isC4Free_of_isChordal {α : Type*} {G : SimpleGraph α} (hch : IsChordal G) :
    IsC4Free G := by
  intro a b c d hac hbd hab hbc hcd hda
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hda_ne : d ≠ a := hda.ne
  let L : List α := [a, b, c, d]
  have hLnd : L.Nodup := by
    simp [L, hab_ne, hac, hda_ne.symm, hbc_ne, hbd, hcd_ne]
  have hLch : L.IsChain G.Adj := by
    simp [L, hab, hbc, hcd]
  have hLcl : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := fun _ => hda
  obtain ⟨i, j, hi, hj, hij, hnot_wrap, hadj⟩ := hch L (by simp [L]) hLnd hLch hLcl
  simp only [L, List.length_cons, List.length_nil] at hi hj hnot_wrap
  have hcases : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hadj
  · exact Or.inr hadj

/-- In a `C₄`-free graph, any clique `K` whose complementary components are cliques automatically
has nested component neighborhoods in `K`. -/
lemma isNestedCliqueStar_of_isC4Free {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    (hc4 : IsC4Free G) :
    IsNestedCliqueStar G K := by
  refine ⟨hKclique, hcomp_clique, fun u v hreach => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨x, hxK, hxu, hnxv⟩, ⟨y, hyK, hyv, hnyu⟩⟩ := hnot
  have huv : u ≠ v := fun h => hnxv (h ▸ hxu)
  have huv_adj : G.Adj u.1 v.1 := hcomp_clique u v hreach huv
  have hxy : x ≠ y := fun h => hnyu (h ▸ hxu)
  have hxy_adj : G.Adj x y := hKclique hxK hyK hxy
  have huy_ne : u.1 ≠ y := fun h => u.2 (h ▸ hyK)
  have hvx_ne : v.1 ≠ x := fun h => v.2 (h ▸ hxK)
  rcases hc4 u.1 v.1 y x huy_ne hvx_ne huv_adj hyv.symm hxy_adj.symm hxu with huy | hvx
  · exact hnyu huy.symm
  · exact hnxv hvx.symm

/-- Every chordal graph with a clique `K` whose complementary components are cliques is a nested
clique-star graph. -/
lemma isNestedCliqueStar_of_isChordal {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    (hch : IsChordal G) :
    IsNestedCliqueStar G K :=
  isNestedCliqueStar_of_isC4Free hKclique hcomp_clique (isC4Free_of_isChordal hch)

/-! ### Section 2: List/Chain Splicing, Simplicial `K₂`-Reduction, and Case A Reduction -/

section Reductions

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma nucs_isChain_append {β : Type*} {R : β → β → Prop} {L₁ L₂ : List β}
    (h1 : L₁.IsChain R) (h2 : L₂.IsChain R)
    (hbridge : ∀ (h1ne : L₁ ≠ []) (h2ne : L₂ ≠ []), R (L₁.getLast h1ne) (L₂.head h2ne)) :
    (L₁ ++ L₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  have h1ne : L₁ ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? hx)
  have h2ne : L₂ ≠ [] := by cases L₂ with | nil => simp at hy | cons _ _ => exact List.cons_ne_nil _ _
  have hx' : x = L₁.getLast h1ne := Option.some.inj (hx.symm.trans (List.getLast?_eq_some_getLast h1ne))
  have hy' : y = L₂.head h2ne := Option.some.inj (hy.symm.trans (List.head?_eq_some_head h2ne))
  exact hx' ▸ hy' ▸ hbridge h1ne h2ne

omit [Fintype α] [DecidableEq α] in
private lemma nucs_walk_isChain_support {β : Type*} {G : SimpleGraph β} :
    ∀ {u v : β} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, Walk.nil => List.IsChain.singleton _
  | _, _, @Walk.cons _ _ _ w _ hadj p' => by
    rw [Walk.support_cons]
    cases hp : p'.support with
    | nil => exact (p'.support_ne_nil hp).elim
    | cons b t =>
      have hb : b = w := by
        have := congrArg List.head? hp
        rw [List.head?_eq_some_head p'.support_ne_nil, p'.head_support] at this
        simp at this
        exact this.symm
      rw [List.isChain_cons_cons]
      exact ⟨hb ▸ hadj, hp ▸ nucs_walk_isChain_support p'⟩

omit [Fintype α] in
private lemma nucs_hamPath_to_chain {β : Type*} [DecidableEq β] {G : SimpleGraph β}
    (hham : HasHamiltonianPath G) :
    ∃ L : List β, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : β, v ∈ L := by
  obtain ⟨a, b, p, hp⟩ := hham
  refine ⟨p.support, p.support_ne_nil, ?_, nucs_walk_isChain_support p, fun v => ?_⟩
  · rw [List.nodup_iff_count_le_one]; intro z
    have h1 : p.support.count z = 1 := by convert hp z
    omega
  · rw [← List.count_pos_iff]
    have h1 : p.support.count v = 1 := by convert hp v
    omega

omit [Fintype α] in
/-- Extract a `G`-chain covering `{w}ᶜ` from a Hamiltonian path of `G.induce ({w}ᶜ)`. -/
private lemma nucs_hamPath_induce_compl_to_chain {G : SimpleGraph α} {w : α}
    (hham : HasHamiltonianPath (G.induce ({w}ᶜ : Set α))) :
    ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ w ∉ L ∧ ∀ v : α, v ≠ w → v ∈ L := by
  obtain ⟨M, hMne, hMnd, hMch, hMcov⟩ := nucs_hamPath_to_chain hham
  let L := M.map Subtype.val
  refine ⟨L, fun h => hMne (List.map_eq_nil_iff.mp h), List.Nodup.map Subtype.val_injective hMnd,
    List.isChain_iff_getElem.mpr (fun i hi => by
      simp only [L, List.getElem_map]
      exact List.isChain_iff_getElem.mp hMch i (by simpa [L] using hi)),
    fun hw => ?_, fun v hvw => ?_⟩
  · obtain ⟨x, _, hxw⟩ := List.mem_map.mp hw
    exact x.2 (Set.mem_singleton_iff.mpr hxw)
  · exact List.mem_map.mpr ⟨⟨v, hvw⟩, hMcov ⟨v, hvw⟩, rfl⟩

omit [Fintype α] in
/-- Extract a `G`-chain covering a finset `S` from a Hamiltonian path of `G.induce (S : Set α)`. -/
private lemma nucs_hamPath_induce_finset_to_chain {G : SimpleGraph α} {S : Finset α}
    (hham : HasHamiltonianPath (G.induce (S : Set α))) :
    ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : α, v ∈ L ↔ v ∈ S := by
  obtain ⟨M, hMne, hMnd, hMch, hMcov⟩ := nucs_hamPath_to_chain hham
  let L := M.map Subtype.val
  refine ⟨L, fun h => hMne (List.map_eq_nil_iff.mp h), List.Nodup.map Subtype.val_injective hMnd,
    List.isChain_iff_getElem.mpr (fun i hi => by
      simp only [L, List.getElem_map]
      exact List.isChain_iff_getElem.mp hMch i (by simpa [L] using hi)),
    fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact x.2
  · intro hvS
    exact List.mem_map.mpr ⟨⟨v, hvS⟩, hMcov ⟨v, hvS⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
/-- Any clique finset `S` admits a `Nodup`, `G.Adj`-chain listing all its elements. -/
private lemma nucs_clique_toList_chain {G : SimpleGraph α} (S : Finset α)
    (hS : G.IsClique (S : Set α)) :
    S.toList.Nodup ∧ S.toList.IsChain G.Adj := by
  refine ⟨S.nodup_toList, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  have h1 : S.toList[i]'(by omega) ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
  have h2 : S.toList[i + 1] ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
  have hne : S.toList[i]'(by omega) ≠ S.toList[i + 1] := fun heq => by
    have := (List.Nodup.getElem_inj_iff S.nodup_toList).mp heq; omega
  exact hS h1 h2 hne

/-- A connected graph partitioned into at most two cliques (i.e. `c(G - K) ≤ 1` with clique
components) always has a Hamiltonian path. -/
private lemma nucs_traceable_of_card_comp_le_one [Nonempty α]
    {G : SimpleGraph α} (hconn : G.Connected) {K : Finset α}
    (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hle1 : Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent ≤ 1) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  by_cases h0 : Fintype.card H.ConnectedComponent = 0
  · have hKuniv : K = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hvK
      have hpos : 0 < Fintype.card H.ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk ⟨v, hvK⟩⟩
      omega
    obtain ⟨hnd, hch⟩ := nucs_clique_toList_chain K hKclique
    exact hasHamiltonianPath_of_chain K.toList hnd hch (fun v => by
      rw [Finset.mem_toList, hKuniv]; exact Finset.mem_univ v)
  · have hle1' : Fintype.card H.ConnectedComponent ≤ 1 := hle1
    have h1 : Fintype.card H.ConnectedComponent = 1 := by omega
    let D : Finset α := Finset.univ \ K
    have hDclq : G.IsClique (D : Set α) := by
      intro a ha b hb hab
      have haK : a ∉ K := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
      have hbK : b ∉ K := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2
      have hsub : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hreach : H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
        SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
      exact hcomp_clique ⟨a, haK⟩ ⟨b, hbK⟩ hreach (fun h => hab (congrArg Subtype.val h))
    by_cases hKemp : K = ∅
    · have hDuniv : D = Finset.univ := by ext v; simp [D, hKemp]
      obtain ⟨hnd, hch⟩ := nucs_clique_toList_chain D hDclq
      exact hasHamiltonianPath_of_chain D.toList hnd hch (fun v => by
        rw [Finset.mem_toList, hDuniv]; exact Finset.mem_univ v)
    · obtain ⟨k0, hk0K⟩ := Finset.nonempty_iff_ne_empty.mpr hKemp
      obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
      obtain ⟨u0, _⟩ := Quot.exists_rep c
      -- Find an edge between `K` and `D` from a walk in connected `G`.
      obtain ⟨w⟩ := hconn.preconnected k0 u0.1
      have hex_edge : ∀ {a b : α} (p : G.Walk a b), a ∈ K → b ∉ K →
          ∃ x ∈ K, ∃ u ∈ D, G.Adj x u := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ a₂ b₁ hadj p' ih =>
          intro ha₁ hb₁
          by_cases ha₂ : a₂ ∈ K
          · exact ih ha₂ hb₁
          · exact ⟨a₁, ha₁, a₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₂⟩, hadj⟩
      obtain ⟨x, hxK, u, huD, hxu⟩ := hex_edge w hk0K u0.2
      let L₁ : List α := (K.erase x).toList ++ [x]
      let L₂ : List α := u :: (D.erase u).toList
      have hL₁_nd : L₁.Nodup := List.nodup_append.mpr
        ⟨(K.erase x).nodup_toList, List.nodup_singleton x, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 hab⟩
      have hL₂_nd : L₂.Nodup := List.nodup_cons.mpr
        ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, (D.erase u).nodup_toList⟩
      have hL₁_ch : L₁.IsChain G.Adj := by
        refine nucs_isChain_append (nucs_clique_toList_chain (K.erase x)
          (hKclique.subset (Finset.erase_subset _ _))).2
          (List.isChain_singleton x) (fun hne _ => ?_)
        have hmem := Finset.mem_toList.mp (List.getLast_mem hne)
        exact hKclique (Finset.mem_of_mem_erase hmem) hxK (Finset.mem_erase.mp hmem).1
      have hL₂_ch : L₂.IsChain G.Adj := by
        have h1 := (nucs_clique_toList_chain (D.erase u)
          (hDclq.subset (Finset.erase_subset _ _))).2
        cases hEq : (D.erase u).toList with
        | nil => dsimp only [L₂]; rw [hEq]; exact List.isChain_singleton u
        | cons b t =>
          dsimp only [L₂]; rw [hEq]
          have hb : b ∈ D.erase u := Finset.mem_toList.mp (by rw [hEq]; exact List.mem_cons_self ..)
          exact List.isChain_cons_cons.mpr
            ⟨hDclq huD (Finset.mem_of_mem_erase hb) (Finset.mem_erase.mp hb).1.symm, hEq ▸ h1⟩
      have hdisj : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := by
        intro a ha b hb hab; subst hab
        have haK : a ∈ K := by
          rcases List.mem_append.mp ha with h | h
          · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp h)
          · exact List.mem_singleton.mp h ▸ hxK
        have haD : a ∈ D := by
          rcases List.mem_cons.mp hb with rfl | h
          · exact huD
          · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp h)
        exact (Finset.mem_sdiff.mp haD).2 haK
      have hch : (L₁ ++ L₂).IsChain G.Adj := by
        refine nucs_isChain_append hL₁_ch hL₂_ch (fun h1ne h2ne => ?_)
        have hgl : L₁.getLast h1ne = x := by simp [L₁]
        have hhd : L₂.head h2ne = u := rfl
        rw [hgl, hhd]; exact hxu
      refine hasHamiltonianPath_of_chain (L₁ ++ L₂)
        (List.nodup_append.mpr ⟨hL₁_nd, hL₂_nd, hdisj⟩) hch (fun v => ?_)
      rw [List.mem_append]
      by_cases hvK : v ∈ K
      · left; by_cases hvx : v = x
        · subst hvx; simp [L₁]
        · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hvx, hvK⟩))
      · right; by_cases hvu : v = u
        · subst hvu; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem u (Finset.mem_toList.mpr
            (Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvK⟩⟩))

omit [Fintype α] in
/-- Inserting a vertex `w` adjacent to two consecutive elements of a chain `L` into `L`. -/
private lemma nucs_chain_insert_between {G : SimpleGraph α} {L : List α} {w : α}
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (hwL : w ∉ L)
    {i : ℕ} (hi : i + 1 < L.length)
    (hadj1 : G.Adj (L[i]'(by omega)) w) (hadj2 : G.Adj w L[i + 1]) :
    ∃ L' : List α, L'.Nodup ∧ L'.IsChain G.Adj ∧ ∀ v, v ∈ L' ↔ v = w ∨ v ∈ L := by
  let P := L.take (i + 1)
  let Q := L.drop (i + 1)
  have hPQ : P ++ Q = L := List.take_append_drop (i + 1) L
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by simp [P]; omega)
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by simp [Q]; omega)
  have hPnd : P.Nodup := hnd.sublist (List.take_sublist _ _)
  have hQnd : Q.Nodup := hnd.sublist (List.drop_sublist _ _)
  have hdisjPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := (List.nodup_append.mp (hPQ.symm ▸ hnd)).2.2
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp (hPQ.symm ▸ hch)).1
  have hQch : Q.IsChain G.Adj := (List.isChain_append.mp (hPQ.symm ▸ hch)).2.1
  have hPlast : P.getLast hPne = L[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    have hlen : P.length = i + 1 := List.length_take_of_le (by omega)
    simp only [P, hlen, List.getElem_take, Nat.add_sub_cancel]
  have hQhead : Q.head hQne = L[i + 1] := by
    rw [List.head_eq_getElem_zero]; simp [Q]
  have hwP : w ∉ P := fun h => hwL (List.mem_of_mem_take h)
  have hwQ : w ∉ Q := fun h => hwL (List.mem_of_mem_drop h)
  let L' := P ++ w :: Q
  have hL'nd : L'.Nodup := List.nodup_append.mpr
    ⟨hPnd, List.nodup_cons.mpr ⟨hwQ, hQnd⟩, fun a ha b hb hab => by
      subst hab
      rcases List.mem_cons.mp hb with rfl | hQ
      · exact hwP ha
      · exact hdisjPQ a ha a hQ rfl⟩
  have hL'ch : L'.IsChain G.Adj := by
    have hwQch : (w :: Q).IsChain G.Adj := by
      cases hQeq : Q with
      | nil => exact (hQne hQeq).elim
      | cons b t =>
        have hb : b = L[i + 1] := by rw [← hQhead]; simp [hQeq]
        exact List.isChain_cons_cons.mpr ⟨hb ▸ hadj2, hQeq ▸ hQch⟩
    refine nucs_isChain_append hPch hwQch (fun _ _ => ?_)
    rw [hPlast, List.head_cons]; exact hadj1
  refine ⟨L', hL'nd, hL'ch, fun v => ?_⟩
  have hmemL : v ∈ L ↔ v ∈ P ∨ v ∈ Q := by rw [← hPQ, List.mem_append]
  simp only [L', List.mem_append, List.mem_cons, hmemL]; tauto

omit [Fintype α] [DecidableEq α] in
/-- Removing a single vertex `u` from a chain `L` when `u`'s neighbors on `L` (if `u` is internal)
are adjacent to each other. Returns the shortened chain AND records that `u` was bypassed. -/
private lemma nucs_chain_bypass_vertex {G : SimpleGraph α} {L : List α} {u : α}
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (huL : u ∈ L)
    (hbypass : ∀ x y : α, G.Adj x u → G.Adj u y → x ≠ y → G.Adj x y) :
    ∃ L' : List α, L'.Nodup ∧ L'.IsChain G.Adj ∧
      (∀ v, v ∈ L' ↔ v ∈ L ∧ v ≠ u) ∧
      (∀ a b, (∃ i : ℕ, ∃ hi : i + 1 < L.length,
          L[i]'(by omega) = a ∧ L[i + 1] = b ∧ a ≠ u ∧ b ≠ u) →
        ∃ j : ℕ, ∃ hj : j + 1 < L'.length, L'[j]'(by omega) = a ∧ L'[j + 1] = b) := by
  obtain ⟨P, Q, hLeq⟩ := List.append_of_mem huL
  have hnd' : (P ++ u :: Q).Nodup := hLeq ▸ hnd
  have hch' : (P ++ u :: Q).IsChain G.Adj := hLeq ▸ hch
  have hPnd : P.Nodup := (List.nodup_append.mp hnd').1
  have hQnd : Q.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
  have huP : u ∉ P := fun h => (List.nodup_append.mp hnd').2.2 u h u (List.mem_cons_self ..) rfl
  have huQ : u ∉ Q := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  have hdisjPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb =>
    (List.nodup_append.mp hnd').2.2 a ha b (List.mem_cons_of_mem u hb)
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp hch').1
  have hQch : Q.IsChain G.Adj := (List.isChain_cons.mp (List.isChain_append.mp hch').2.1).2
  let L' := P ++ Q
  have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hPnd, hQnd, hdisjPQ⟩
  have hL'ch : L'.IsChain G.Adj := by
    refine nucs_isChain_append hPch hQch (fun hPne hQne => ?_)
    have hPu : G.Adj (P.getLast hPne) u := by
      have h1 := (List.isChain_append.mp hch').2.2 (P.getLast hPne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPne]) u (by simp)
      exact h1
    have huQ_adj : G.Adj u (Q.head hQne) := by
      have h1 := (List.isChain_iff_getElem.mp (List.isChain_append.mp hch').2.1) 0
        (by simp [List.length_pos_of_ne_nil hQne])
      simpa [List.head_eq_getElem_zero] using h1
    exact hbypass _ _ hPu huQ_adj (hdisjPQ _ (List.getLast_mem hPne) _ (List.head_mem hQne))
  have hL'mem : ∀ v, v ∈ L' ↔ v ∈ L ∧ v ≠ u := by
    intro v
    rw [hLeq]; simp only [L', List.mem_append, List.mem_cons]
    constructor
    · rintro (hP | hQ)
      · exact ⟨Or.inl hP, fun h => huP (h ▸ hP)⟩
      · exact ⟨Or.inr (Or.inr hQ), fun h => huQ (h ▸ hQ)⟩
    · rintro ⟨(hP | rfl | hQ), hne⟩
      · exact Or.inl hP
      · exact (hne rfl).elim
      · exact Or.inr hQ
  refine ⟨L', hL'nd, hL'ch, hL'mem, fun a b ⟨i, hi, ha, hb, hau, hbu⟩ => ?_⟩
  have hlen : L.length = P.length + 1 + Q.length := by rw [hLeq]; simp; omega
  by_cases hiP : i + 1 < P.length
  · refine ⟨i, by simp [L']; omega, ?_, ?_⟩
    · rw [← ha]; simp only [hLeq, L', List.getElem_append_left (by omega : i < P.length)]
    · rw [← hb]; simp only [hLeq, L', List.getElem_append_left hiP]
  · by_cases hiEq : i + 1 = P.length
    · exfalso; apply hbu; rw [← hb]; simp [hLeq, hiEq]
    · by_cases hiEq2 : i = P.length
      · exfalso; apply hau; rw [← ha]; simp [hLeq, hiEq2]
      · have hiQ : P.length + 1 ≤ i := by omega
        refine ⟨i - 1, by simp [L']; omega, ?_, ?_⟩
        · have h1 : L'[i - 1]'(by simp [L']; omega) = Q[i - 1 - P.length]'(by omega) := by
            simp [L', List.getElem_append_right (by omega : P.length ≤ i - 1)]
          have h2 : L[i]'(by omega) = Q[i - P.length - 1]'(by omega) := by
            simp only [hLeq, List.getElem_append_right (by omega : P.length ≤ i)]
            have hget : ∀ (k : ℕ) (hk : k < Q.length), (u :: Q)[k + 1]'(by simp; omega) = Q[k]'hk :=
              fun _ _ => rfl
            have hstep : i - P.length - 1 + 1 = i - P.length := by omega
            simpa only [hstep] using hget (i - P.length - 1) (by omega)
          rw [h1, ← ha, h2]; congr 1; omega
        · have h1 : L'[i - 1 + 1]'(by simp [L']; omega) = Q[i - P.length]'(by omega) := by
            have hstep : i - 1 + 1 = i := by omega
            simp [L', hstep, List.getElem_append_right (by omega : P.length ≤ i)]
          have h2 : L[i + 1]'hi = Q[i - P.length]'(by omega) := by
            simp only [hLeq, List.getElem_append_right (by omega : P.length ≤ i + 1)]
            have hstep : i + 1 - P.length = (i - P.length) + 1 := by omega
            simp [hstep]
          rw [h1, ← hb, h2]

omit [Fintype α] [DecidableEq α] in
/-- Expand a vertex `v` in a chain `L` into `M ++ [v]` (if `v` has a predecessor `x` on `L`,
using `G.Adj x M.head`) or `M ++ [v]` at the front (if `v` is the head of `L`).
Here `M` is a nonempty `Nodup` `G.Adj`-chain disjoint from `L` whose last element is adjacent to `v`
and whose first element is adjacent to any `L`-predecessor of `v`! -/
private lemma nucs_chain_expand_before {G : SimpleGraph α} {L M : List α} {v : α}
    (hLnd : L.Nodup) (hLch : L.IsChain G.Adj) (hvL : v ∈ L)
    (hMne : M ≠ []) (hMnd : M.Nodup) (hMch : M.IsChain G.Adj)
    (hdisj : ∀ a ∈ M, a ∉ L)
    (hMlast_v : G.Adj (M.getLast hMne) v)
    (hpred_Mhead : ∀ x ∈ L, G.Adj x v → G.Adj x (M.head hMne)) :
    ∃ L' : List α, L'.Nodup ∧ L'.IsChain G.Adj ∧ ∀ z, z ∈ L' ↔ z ∈ M ∨ z ∈ L := by
  obtain ⟨P, Q, hLeq⟩ := List.append_of_mem hvL
  have hnd' : (P ++ v :: Q).Nodup := hLeq ▸ hLnd
  have hch' : (P ++ v :: Q).IsChain G.Adj := hLeq ▸ hLch
  have hPnd : P.Nodup := (List.nodup_append.mp hnd').1
  have hvQnd : (v :: Q).Nodup := (List.nodup_append.mp hnd').2.1
  have hdisjPvQ : ∀ a ∈ P, ∀ b ∈ v :: Q, a ≠ b := (List.nodup_append.mp hnd').2.2
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp hch').1
  have hvQch : (v :: Q).IsChain G.Adj := (List.isChain_append.mp hch').2.1
  let L' := P ++ M ++ v :: Q
  have hdisjPM : ∀ a ∈ P, ∀ b ∈ M, a ≠ b := fun a ha b hb hab =>
    hdisj b hb (hLeq.symm ▸ List.mem_append_left _ (hab ▸ ha))
  have hdisjMvQ : ∀ a ∈ M, ∀ b ∈ v :: Q, a ≠ b := fun a ha b hb hab =>
    hdisj a ha (hLeq.symm ▸ List.mem_append_right _ (hab ▸ hb))
  have hL'nd : L'.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hPnd, hMnd, hdisjPM⟩, hvQnd, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with haP | haM
    · exact hdisjPvQ a haP b hb
    · exact hdisjMvQ a haM b hb
  have hPMch : (P ++ M).IsChain G.Adj := by
    refine nucs_isChain_append hPch hMch (fun hPne _ => ?_)
    have hPv : G.Adj (P.getLast hPne) v := (List.isChain_append.mp hch').2.2 (P.getLast hPne)
      (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPne]) v (by simp)
    exact hpred_Mhead (P.getLast hPne) (hLeq.symm ▸ List.mem_append_left _ (List.getLast_mem hPne)) hPv
  have hL'ch : L'.IsChain G.Adj := by
    refine nucs_isChain_append hPMch hvQch (fun hPMne _ => ?_)
    rw [List.getLast_append_right hMne, List.head_cons]
    exact hMlast_v
  refine ⟨L', hL'nd, hL'ch, fun z => ?_⟩
  rw [hLeq]; simp only [L', List.mem_append, List.mem_cons]; tauto

/-- Deleting a simplicial vertex `w` (`G.IsClique (N_G(w))`) from a connected graph `G` with
`κ(G) ≤ |V(G)| - 2` preserves connectedness and vertex connectivity `≥ κ(G)`. -/
private lemma nucs_delete_simplicial_connected_kappa [Nontrivial α]
    {G : SimpleGraph α} (hconn : G.Connected) {w : α}
    (hsimp : ∀ a b : α, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b)
    (hcard_le : vertexConnectivity G ≤ Fintype.card α - 2) :
    (G.induce ({w}ᶜ : Set α)).Connected ∧
      vertexConnectivity G ≤ vertexConnectivity (G.induce ({w}ᶜ : Set α)) := by
  classical
  have hcard_compl : Fintype.card ↥({w}ᶜ : Set α) = Fintype.card α - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase w) (fun z => by simp),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  have : Nontrivial ↥({w}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Helper: any walk in `G - S` between vertices `≠ w` can shortcut around `w` using `hsimp`!
  have hshortcut : ∀ (S : Finset α) (a b : α) (haS : a ∉ S) (hbS : b ∉ S)
      (haw : a ≠ w) (hbw : b ≠ w),
      (G.induce ((S : Set α)ᶜ)).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ →
      (G.induce ((insert w S : Finset α) : Set α)ᶜ).Reachable
        ⟨a, fun h => (Finset.mem_insert.mp h).elim haw haS⟩
        ⟨b, fun h => (Finset.mem_insert.mp h).elim hbw hbS⟩ := by
    intro S a b haS hbS haw hbw hreach
    obtain ⟨p⟩ := hreach
    have haux : ∀ (n : ℕ) {x y : ↥((S : Set α)ᶜ)} (q : (G.induce ((S : Set α)ᶜ)).Walk x y),
        q.length ≤ n → q.IsPath → (hxw : x.1 ≠ w) → (hyw : y.1 ≠ w) →
        (G.induce ((insert w S : Finset α) : Set α)ᶜ).Reachable
          ⟨x.1, fun h => (Finset.mem_insert.mp h).elim hxw x.2⟩
          ⟨y.1, fun h => (Finset.mem_insert.mp h).elim hyw y.2⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y q hlen hp hxw hyw
        cases q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ x₂ _ hadj q' =>
          by_cases hx₂w : x₂.1 = w
          · cases q' with
            | nil => exact (hyw hx₂w).elim
            | @cons _ x₃ _ hadj2 q'' =>
              have hx₃w : x₃.1 ≠ w := fun h => hadj2.ne (Subtype.ext (hx₂w.trans h.symm))
              have hx₁₃ : x.1 ≠ x₃.1 := by
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro heq
                have hx13_eq : x = x₃ := Subtype.ext heq
                exact hnd.1 (Or.inr (hx13_eq ▸ Walk.start_mem_support q''))
              have hjump : G.Adj x.1 x₃.1 := hsimp x.1 x₃.1 (hx₂w ▸ hadj.symm) (hx₂w ▸ hadj2) hx₁₃
              have hlen'' : q''.length ≤ n - 2 := by simp at hlen; omega
              have hlt : n - 2 < n := by simp at hlen; omega
              exact (SimpleGraph.Adj.reachable (G := G.induce ((insert w S : Finset α) : Set α)ᶜ)
                  (u := ⟨x.1, fun h => (Finset.mem_insert.mp h).elim hxw x.2⟩)
                  (v := ⟨x₃.1, fun h => (Finset.mem_insert.mp h).elim hx₃w x₃.2⟩) hjump).trans
                (ih (n - 2) hlt q'' hlen'' hp.of_cons.of_cons hx₃w hyw)
          · have hlen' : q'.length ≤ n - 1 := by simp at hlen; omega
            have hlt : n - 1 < n := by simp at hlen; omega
            exact (SimpleGraph.Adj.reachable (G := G.induce ((insert w S : Finset α) : Set α)ᶜ)
                (u := ⟨x.1, fun h => (Finset.mem_insert.mp h).elim hxw x.2⟩)
                (v := ⟨x₂.1, fun h => (Finset.mem_insert.mp h).elim hx₂w x₂.2⟩) hadj).trans
              (ih (n - 1) hlt q' hlen' hp.of_cons hx₂w hyw)
    exact haux p.toPath.1.length p.toPath.1 le_rfl p.toPath.2 haw hbw
  have hconn' : (G.induce ({w}ᶜ : Set α)).Connected := by
    obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne α
    obtain ⟨v₀, hv₀⟩ : ∃ v : α, v ≠ w :=
      if h : a₀ = w then ⟨b₀, fun hb => hab₀ (h.trans hb.symm)⟩ else ⟨a₀, h⟩
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
    have hG : (G.induce ((∅ : Finset α) : Set α)ᶜ).Reachable
        ⟨x.1, by simp⟩ ⟨y.1, by simp⟩ := by
      obtain ⟨p⟩ := hconn.preconnected x.1 y.1
      let f : G →g G.induce ((∅ : Finset α) : Set α)ᶜ :=
        { toFun := fun z => ⟨z, by simp⟩, map_rel' := fun h => h }
      exact ⟨p.map f⟩
    obtain ⟨q⟩ := hshortcut ∅ x.1 y.1 (by simp) (by simp) x.2 y.2 hG
    let g : G.induce ((insert w (∅ : Finset α) : Finset α) : Set α)ᶜ →g G.induce ({w}ᶜ : Set α) :=
      { toFun := fun z => ⟨z.1, by simpa using z.2⟩, map_rel' := fun h => h }
    exact ⟨q.map g⟩
  refine ⟨hconn', card_le_vertexConnectivity_of_forall_connected (by omega) (fun S hSlt => ?_)⟩
  let SG : Finset α := S.image Subtype.val
  have hSG_card : SG.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hconnSG : (G.induce ((SG : Set α)ᶜ)).Connected :=
    connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
  have hne_compl : (Finset.univ \ insert w SG).Nonempty := Finset.card_pos.mp (by
    have hle : (insert w SG).card ≤ SG.card + 1 := Finset.card_insert_le _ _
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (insert w SG))
    rw [Finset.card_univ] at hsd; omega)
  obtain ⟨v₀, hv₀⟩ := hne_compl
  have hv₀w : v₀ ≠ w := fun h => (Finset.mem_sdiff.mp hv₀).2 (h ▸ Finset.mem_insert_self w SG)
  have hv₀notS : (⟨v₀, hv₀w⟩ : ↥({w}ᶜ : Set α)) ∉ S := fun h =>
    (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h, rfl⟩))
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨⟨v₀, hv₀w⟩, hv₀notS⟩⟩ }
  have hxnotSG : x.1.1 ∉ SG := fun h => by
    obtain ⟨z, hzS, heq⟩ := Finset.mem_image.mp h
    exact x.2 (Subtype.ext heq ▸ hzS)
  have hynotSG : y.1.1 ∉ SG := fun h => by
    obtain ⟨z, hzS, heq⟩ := Finset.mem_image.mp h
    exact y.2 (Subtype.ext heq ▸ hzS)
  obtain ⟨q⟩ := hshortcut SG x.1.1 y.1.1 hxnotSG hynotSG x.1.2 y.1.2
    (hconnSG.preconnected ⟨x.1.1, hxnotSG⟩ ⟨y.1.1, hynotSG⟩)
  let g : G.induce ((insert w SG : Finset α) : Set α)ᶜ →g (G.induce ({w}ᶜ : Set α)).induce ((S : Set ↥({w}ᶜ : Set α))ᶜ) :=
    { toFun := fun z =>
        have hzw : z.1 ≠ w := fun h => z.2 (by rw [Finset.mem_coe, Finset.mem_insert]; exact Or.inl h)
        have hzS : (⟨z.1, hzw⟩ : ↥({w}ᶜ : Set α)) ∉ S := fun h =>
          z.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z.1, hzw⟩, h, rfl⟩))
        ⟨⟨z.1, hzw⟩, hzS⟩
      map_rel' := fun h => h }
  exact ⟨q.map g⟩

/-- **Exact Single-Step Simplicial `K₂`-Reduction (`chordalStar_K2_reduction_step`)**:
If `G` is a connected nested clique-star graph relative to clique `K` with `≥ 2` components of
`G - K` and some component `c` has size `≥ 3`, then deleting a minimum-`N_K` vertex `w` of `c`
yields a strictly smaller connected nested clique-star graph `G' = G - w` with `κ(G) ≤ κ(G')`,
`tree(G') ≤ tree(G)`, AND `HasHamiltonianPath G' → HasHamiltonianPath G`! -/
theorem chordalStar_K2_reduction_step [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (K : Finset α) (hNCS : IsNestedCliqueStar G K)
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (hbig : 3 ≤ (Finset.univ.filter (fun v : α =>
      ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)).card) :
    ∃ w : α, w ∉ K ∧
      let S : Set α := ({w}ᶜ : Set α)
      let K' : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ K)
      (G.induce S).Connected ∧
      vertexConnectivity G ≤ vertexConnectivity (G.induce S) ∧
      largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G ∧
      IsNestedCliqueStar (G.induce S) K' ∧
      (HasHamiltonianPath (G.induce S) → HasHamiltonianPath G) := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  let Dc : Finset α := Finset.univ.filter (fun v : α =>
    ∃ hv : v ∉ K, H.connectedComponentMk ⟨v, hv⟩ = c)
  change 3 ≤ Dc.card at hbig
  obtain ⟨w, hwDc, hwmin⟩ := Finset.exists_min_image Dc (fun v => (K.filter (G.Adj v)).card)
    (Finset.card_pos.mp (by omega))
  obtain ⟨_, hwK, hwc⟩ := Finset.mem_filter.mp hwDc
  -- Every `u ∈ Dc` satisfies `N_K(w) ⊆ N_K(u)`!
  have hw_sub : ∀ u ∈ Dc, ∀ x ∈ K, G.Adj x w → G.Adj x u := by
    intro u huDc x hxK hxw
    obtain ⟨_, huK, huc⟩ := Finset.mem_filter.mp huDc
    have hreach : H.Reachable ⟨w, hwK⟩ ⟨u, huK⟩ :=
      SimpleGraph.ConnectedComponent.exact (hwc.trans huc.symm)
    rcases hNCS.2.2 ⟨w, hwK⟩ ⟨u, huK⟩ hreach with h1 | h2
    · exact h1 x hxK hxw
    · have hsub : K.filter (G.Adj u) ⊆ K.filter (G.Adj w) := fun y hy =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          (h2 y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.symm).symm⟩
      have hcard_le := hwmin u huDc
      have heq : K.filter (G.Adj u) = K.filter (G.Adj w) :=
        Finset.eq_of_subset_of_card_le hsub hcard_le
      have hmem : x ∈ K.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hxK, hxw.symm⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.symm
  -- `w` is simplicial in `G`!
  have hsimp : ∀ a b : α, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b := by
    intro a b hwa hwb hab
    by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
    · exact hNCS.1 haK hbK hab
    · have hbDc : b ∈ Dc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbK, by
        rw [← hwc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨w, hwK⟩ ⟨b, hbK⟩ from hwb)).symm⟩
      exact hw_sub b hbDc a haK hwa.symm
    · have haDc : a ∈ Dc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haK, by
        rw [← hwc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨w, hwK⟩ ⟨a, haK⟩ from hwa)).symm⟩
      exact (hw_sub a haDc b hbK hwb.symm).symm
    · have hwa' : H.Adj ⟨w, hwK⟩ ⟨a, haK⟩ := hwa
      have hwb' : H.Adj ⟨w, hwK⟩ ⟨b, hbK⟩ := hwb
      exact hNCS.2.1 ⟨a, haK⟩ ⟨b, hbK⟩ (hwa'.reachable.symm.trans hwb'.reachable)
        (fun h => hab (congrArg Subtype.val h))
  -- `vertexConnectivity G ≤ Fintype.card α - 2` since `K` separates `G` and `|Dc| ≥ 3`!
  have hK_cut : vertexConnectivity G ≤ K.card := by
    refine vertexConnectivity_le_of_not_connected_compl (fun hc => ?_)
    have hsub : Subsingleton H.ConnectedComponent := ⟨fun c₁ c₂ => by
      obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
      exact SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected u v)⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    change 2 ≤ Fintype.card H.ConnectedComponent at hsep
    omega
  have hcard_le : vertexConnectivity G ≤ Fintype.card α - 2 := by
    have hdisj : Disjoint K Dc := Finset.disjoint_right.mpr (fun v hv => (Finset.mem_filter.mp hv).2.choose)
    have hle := Finset.card_le_univ (K ∪ Dc)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨hconn', hκ'⟩ := nucs_delete_simplicial_connected_kappa hconn hsimp hcard_le
  let S : Set α := ({w}ᶜ : Set α)
  let K' : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ K)
  have hNCS' : IsNestedCliqueStar (G.induce S) K' := by
    refine ⟨fun a ha b hb hab => hNCS.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (fun h => hab (Subtype.ext h)), ?_, ?_⟩
    · intro u v hreach huv
      have huK : u.1.1 ∉ K := fun h => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hvK : v.1.1 ∉ K := fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreachH : H.Reachable ⟨u.1.1, huK⟩ ⟨v.1.1, hvK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((G.induce S).induce ((K' : Set ↥S)ᶜ)) →g H :=
          { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      exact hNCS.2.1 ⟨u.1.1, huK⟩ ⟨v.1.1, hvK⟩ hreachH (fun h => huv (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))
    · intro u v hreach
      have huK : u.1.1 ∉ K := fun h => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hvK : v.1.1 ∉ K := fun h => v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreachH : H.Reachable ⟨u.1.1, huK⟩ ⟨v.1.1, hvK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((G.induce S).induce ((K' : Set ↥S)ᶜ)) →g H :=
          { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      rcases hNCS.2.2 ⟨u.1.1, huK⟩ ⟨v.1.1, hvK⟩ hreachH with h1 | h2
      · exact Or.inl (fun x hx => h1 x.1 (Finset.mem_filter.mp hx).2)
      · exact Or.inr (fun x hx => h2 x.1 (Finset.mem_filter.mp hx).2)
  refine ⟨w, hwK, hconn', hκ', largestInducedTreeSize_induce_le G S, hNCS', fun hham' => ?_⟩
  obtain ⟨L, hLne, hLnd, hLch, hwL, hLcov⟩ := nucs_hamPath_induce_compl_to_chain hham'
  let Drem := Dc.erase w
  have hDrem_card : 2 ≤ Drem.card := by rw [Finset.card_erase_of_mem hwDc]; omega
  -- Helper: any vertex in `Drem` is adjacent to `w`, and any two distinct vertices in `Dc` are adjacent.
  have hDc_clq : ∀ a ∈ Dc, ∀ b ∈ Dc, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨_, haK, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbK, hbc⟩ := Finset.mem_filter.mp hb
    exact hNCS.2.1 ⟨a, haK⟩ ⟨b, hbK⟩ (SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm))
      (fun h => hab (congrArg Subtype.val h))
  -- Case 1: some two consecutive vertices of `L` both lie in `Drem` -> insert `w` between them!
  by_cases hconsec : ∃ (i : ℕ) (hi : i + 1 < L.length), L[i]'(by omega) ∈ Drem ∧ L[i + 1] ∈ Drem
  · obtain ⟨i, hi, h1, h2⟩ := hconsec
    have hadj1 : G.Adj (L[i]'(by omega)) w :=
      hDc_clq _ (Finset.mem_of_mem_erase h1) w hwDc (Finset.mem_erase.mp h1).1
    have hadj2 : G.Adj w L[i + 1] :=
      hDc_clq w hwDc _ (Finset.mem_of_mem_erase h2) (Finset.mem_erase.mp h2).1.symm
    obtain ⟨L', hL'nd, hL'ch, hL'mem⟩ := nucs_chain_insert_between hLnd hLch hwL hi hadj1 hadj2
    exact hasHamiltonianPath_of_chain L' hL'nd hL'ch (fun v => (hL'mem v).mpr (by
      by_cases hvw : v = w
      · exact Or.inl hvw
      · exact Or.inr (hLcov v hvw)))
  · -- Case 2: NO two vertices of `Drem` are consecutive on `L`!
    -- Pick two distinct `u₁, u₂ ∈ Drem` with `N_K(u₂) ⊆ N_K(u₁)`!
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Drem.card)
    obtain ⟨_, haK, hac⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)
    obtain ⟨_, hbK, hbc⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)
    have hreach_ab : H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
      SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
    obtain ⟨u₁, u₂, hu₁D, hu₂D, hu₁₂, hNsub⟩ :
        ∃ u₁ u₂, u₁ ∈ Drem ∧ u₂ ∈ Drem ∧ u₁ ≠ u₂ ∧ ∀ x ∈ K, G.Adj x u₂ → G.Adj x u₁ := by
      rcases hNCS.2.2 ⟨a, haK⟩ ⟨b, hbK⟩ hreach_ab with h1 | h2
      · exact ⟨b, a, hb, ha, hab.symm, h1⟩
      · exact ⟨a, b, ha, hb, hab, h2⟩
    -- Every `L`-neighbor of any `z ∈ Drem` must lie in `K`!
    have hconsec_K : ∀ (i : ℕ) (hi : i + 1 < L.length),
        (L[i]'(by omega) ∈ Drem → L[i + 1] ∈ K) ∧ (L[i + 1] ∈ Drem → L[i]'(by omega) ∈ K) := by
      intro i hi
      have hadj := List.isChain_iff_getElem.mp hLch i hi
      constructor
      · intro h1
        by_contra h2K
        have h2w : L[i + 1] ≠ w := fun h => hwL (h ▸ List.getElem_mem hi)
        obtain ⟨_, h1K, h1c⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)
        have h2Dc : L[i + 1] ∈ Dc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2K, by
          rw [← h1c, SimpleGraph.ConnectedComponent.eq]
          exact (SimpleGraph.Adj.reachable (show H.Adj ⟨L[i]'(by omega), h1K⟩ ⟨L[i + 1], h2K⟩ from hadj)).symm⟩
        exact hconsec ⟨i, hi, h1, Finset.mem_erase.mpr ⟨h2w, h2Dc⟩⟩
      · intro h2
        by_contra h1K
        have h1w : L[i]'(by omega) ≠ w := fun h => hwL (h ▸ List.getElem_mem (by omega))
        obtain ⟨_, h2K, h2c⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)
        have h1Dc : L[i]'(by omega) ∈ Dc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1K, by
          rw [← h2c, SimpleGraph.ConnectedComponent.eq]
          exact SimpleGraph.Adj.reachable (show H.Adj ⟨L[i]'(by omega), h1K⟩ ⟨L[i + 1], h2K⟩ from hadj)⟩
        exact hconsec ⟨i, hi, Finset.mem_erase.mpr ⟨h1w, h1Dc⟩, h2⟩
    -- Bypass `u₁` from `L`!
    have hu₁L : u₁ ∈ L := hLcov u₁ (Finset.mem_erase.mp hu₁D).1
    obtain ⟨P, Q, hLeq⟩ := List.append_of_mem hu₁L
    have hnd' : (P ++ u₁ :: Q).Nodup := hLeq ▸ hLnd
    have hch' : (P ++ u₁ :: Q).IsChain G.Adj := hLeq ▸ hLch
    have hPnd : P.Nodup := (List.nodup_append.mp hnd').1
    have hQnd : Q.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
    have hu₁P : u₁ ∉ P := fun h => (List.nodup_append.mp hnd').2.2 u₁ h u₁ (List.mem_cons_self ..) rfl
    have hu₁Q : u₁ ∉ Q := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
    have hdisjPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb =>
      (List.nodup_append.mp hnd').2.2 a ha b (List.mem_cons_of_mem u₁ hb)
    have hPch : P.IsChain G.Adj := (List.isChain_append.mp hch').1
    have hQch : Q.IsChain G.Adj := (List.isChain_cons.mp (List.isChain_append.mp hch').2.1).2
    let L₁ := P ++ Q
    have hL₁_nd : L₁.Nodup := List.nodup_append.mpr ⟨hPnd, hQnd, hdisjPQ⟩
    have hL₁_ch : L₁.IsChain G.Adj := by
      refine nucs_isChain_append hPch hQch (fun hPne hQne => ?_)
      have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
      have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
      have hLlen : L.length = P.length + 1 + Q.length := by rw [hLeq]; simp; omega
      have hPlast_eq : L[P.length - 1]'(by omega) = P.getLast hPne := by
        rw [List.getLast_eq_getElem]; simp [hLeq, List.getElem_append_left (by omega : P.length - 1 < P.length)]
      have hu₁_idx : L[P.length]'(by omega) = u₁ := by simp [hLeq]
      have hQhead_eq : L[P.length + 1]'(by omega) = Q.head hQne := by
        rw [List.head_eq_getElem_zero]; simp [hLeq, List.getElem_append_right (by omega : P.length ≤ P.length + 1)]
      have hPlast_K : P.getLast hPne ∈ K := by
        have hstep := (hconsec_K (P.length - 1) (by omega)).2
        have hstep2 : L[P.length - 1 + 1]'(by omega) = u₁ := by
          have : P.length - 1 + 1 = P.length := by omega
          simpa [this] using hu₁_idx
        rw [← hPlast_eq]; exact hstep (hstep2.symm ▸ hu₁D)
      have hQhead_K : Q.head hQne ∈ K := by
        have hstep := (hconsec_K P.length (by omega)).1 (hu₁_idx.symm ▸ hu₁D)
        rwa [hQhead_eq] at hstep
      exact hNCS.1 hPlast_K hQhead_K (hdisjPQ _ (List.getLast_mem hPne) _ (List.head_mem hQne))
    have hL₁_mem : ∀ v, v ∈ L₁ ↔ v ∈ L ∧ v ≠ u₁ := by
      intro v; rw [hLeq]; simp only [L₁, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h, fun heq => hu₁P (heq ▸ h)⟩
        · exact ⟨Or.inr (Or.inr h), fun heq => hu₁Q (heq ▸ h)⟩
      · rintro ⟨(h | rfl | h), hne⟩
        · exact Or.inl h
        · exact (hne rfl).elim
        · exact Or.inr h
    -- Now expand `u₂ ∈ L₁` by inserting `[u₁, w]` right before `u₂`!
    have hu₂L₁ : u₂ ∈ L₁ := (hL₁_mem u₂).mpr ⟨hLcov u₂ (Finset.mem_erase.mp hu₂D).1, hu₁₂.symm⟩
    have hu₁w : G.Adj u₁ w := hDc_clq u₁ (Finset.mem_of_mem_erase hu₁D) w hwDc (Finset.mem_erase.mp hu₁D).1
    have hwu₂ : G.Adj w u₂ := hDc_clq w hwDc u₂ (Finset.mem_of_mem_erase hu₂D) (Finset.mem_erase.mp hu₂D).1.symm
    have hMnd : ([u₁, w] : List α).Nodup := by simp [(Finset.mem_erase.mp hu₁D).1]
    have hMch : ([u₁, w] : List α).IsChain G.Adj := by simp [hu₁w]
    have hdisjM : ∀ z ∈ ([u₁, w] : List α), z ∉ L₁ := by
      intro z hz hzL₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exact ((hL₁_mem u₁).mp (h ▸ hzL₁)).2 rfl
      · exact hwL ((hL₁_mem w).mp (h ▸ hzL₁)).1
    -- Any predecessor `x` of `u₂` in `L₁` lies in `K`!
    -- Wait: what if `x` was NOT adjacent to `u₂` on `L`, i.e. `x = P.getLast` and `u₂ = Q.head`?!
    -- IMPOSSIBLE! If `u₂ = Q.head`, then `u₁` and `u₂` were consecutive on `L`, contradicting `hconsec`!
    -- Even simpler: ANY neighbor `x ∈ L₁` of `u₂` in `L₁` cannot be in `Drem`? Wait: we only need `L₁`-predecessor of `u₂` to be in `K`!
    -- Let's split `L₁ = P₂ ++ u₂ :: Q₂` directly!
    obtain ⟨P₂, Q₂, hL₁eq⟩ := List.append_of_mem hu₂L₁
    have hnd₂ : (P₂ ++ u₂ :: Q₂).Nodup := hL₁eq ▸ hL₁_nd
    have hch₂ : (P₂ ++ u₂ :: Q₂).IsChain G.Adj := hL₁eq ▸ hL₁_ch
    have hP₂nd : P₂.Nodup := (List.nodup_append.mp hnd₂).1
    have hu₂Q₂nd : (u₂ :: Q₂).Nodup := (List.nodup_append.mp hnd₂).2.1
    have hdisj₂ : ∀ a ∈ P₂, ∀ b ∈ u₂ :: Q₂, a ≠ b := (List.nodup_append.mp hnd₂).2.2
    have hP₂ch : P₂.IsChain G.Adj := (List.isChain_append.mp hch₂).1
    have hu₂Q₂ch : (u₂ :: Q₂).IsChain G.Adj := (List.isChain_append.mp hch₂).2.1
    -- Prove that if `P₂ ≠ []`, then `P₂.getLast ∈ K`!
    have hP₂last_K : ∀ hne : P₂ ≠ [], P₂.getLast hne ∈ K := by
      intro hP₂ne
      -- Either `P₂.getLast` and `u₂` were consecutive in `L` (in which case `hconsec_K` gives `P₂.getLast ∈ K`),
      -- OR `P₂.getLast = P.getLast` and `u₂ = Q.head` (impossible since `u₁, u₂` aren't consecutive on `L`!).
      have hlen1 : L₁.length = P₂.length + 1 + Q₂.length := by rw [hL₁eq]; simp; omega
      have hlenPQ : L₁.length = P.length + Q.length := by simp [L₁]
      have hP₂pos : 0 < P₂.length := List.length_pos_of_ne_nil hP₂ne
      have hx_eq : L₁[P₂.length - 1]'(by omega) = P₂.getLast hP₂ne := by
        rw [List.getLast_eq_getElem]; simp [hL₁eq, List.getElem_append_left (by omega : P₂.length - 1 < P₂.length)]
      have hu₂_eq : L₁[P₂.length]'(by omega) = u₂ := by simp [hL₁eq]
      by_cases hlt : P₂.length < P.length
      · have h1 : L[P₂.length - 1]'(by rw [hLeq]; simp; omega) = P₂.getLast hP₂ne := by
          rw [← hx_eq]; simp [L₁, hLeq, List.getElem_append_left (by omega : P₂.length - 1 < P.length)]
        have h2 : L[P₂.length]'(by rw [hLeq]; simp; omega) = u₂ := by
          rw [← hu₂_eq]; simp [L₁, hLeq, List.getElem_append_left hlt]
        have hstep := (hconsec_K (P₂.length - 1) (by rw [hLeq]; simp; omega)).2
        have hstep2 : L[P₂.length - 1 + 1]'(by rw [hLeq]; simp; omega) = u₂ := by
          have : P₂.length - 1 + 1 = P₂.length := by omega
          simpa [this] using h2
        rw [← h1]; exact hstep (hstep2.symm ▸ hu₂D)
      · by_cases heqP : P₂.length = P.length
        · exfalso
          have hLlen : L.length = P.length + 1 + Q.length := by rw [hLeq]; simp; omega
          have h1 : L[P.length]'(by omega) = u₁ := by simp [hLeq]
          have h2 : L[P.length + 1]'(by omega) = u₂ := by
            have hQ0 : Q[0]'(by omega) = u₂ := by
              rw [← hu₂_eq]; simp [L₁, heqP]
            simpa [hLeq, List.getElem_append_right (le_refl P.length)] using hQ0
          exact hconsec ⟨P.length, by omega, h1.symm ▸ hu₁D, h2.symm ▸ hu₂D⟩
        · have hgt : P.length < P₂.length := by omega
          have hLlen : L.length = P.length + 1 + Q.length := by rw [hLeq]; simp; omega
          have h1 : L[P₂.length]'(by omega) = P₂.getLast hP₂ne := by
            rw [← hx_eq]
            simp only [L₁, hLeq, List.getElem_append_right (by omega : P.length ≤ P₂.length - 1),
              List.getElem_append_right (by omega : P.length ≤ P₂.length)]
            have hstep : P₂.length - P.length = (P₂.length - 1 - P.length) + 1 := by omega
            simp only [hstep, List.getElem_cons_succ]
          have h2 : L[P₂.length + 1]'(by omega) = u₂ := by
            rw [← hu₂_eq]
            simp only [L₁, hLeq, List.getElem_append_right (by omega : P.length ≤ P₂.length),
              List.getElem_append_right (by omega : P.length ≤ P₂.length + 1)]
            have hstep : P₂.length + 1 - P.length = (P₂.length - P.length) + 1 := by omega
            simp [hstep]
          have hstep := (hconsec_K P₂.length (by omega)).2 (h2.symm ▸ hu₂D)
          rwa [h1] at hstep
    let Lfinal := P₂ ++ [u₁, w] ++ u₂ :: Q₂
    have hLf_nd : Lfinal.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hP₂nd, hMnd, fun a ha b hb hab =>
        hdisjM b hb (hL₁eq.symm ▸ List.mem_append_left _ (hab ▸ ha))⟩, hu₂Q₂nd, fun a ha b hb => ?_⟩
      rcases List.mem_append.mp ha with haP₂ | haM
      · exact hdisj₂ a haP₂ b hb
      · exact fun hab => hdisjM a haM (hL₁eq.symm ▸ List.mem_append_right _ (hab ▸ hb))
    have hP₂M_ch : (P₂ ++ [u₁, w]).IsChain G.Adj := by
      refine nucs_isChain_append hP₂ch hMch (fun hP₂ne _ => ?_)
      have hP₂u₂ : G.Adj (P₂.getLast hP₂ne) u₂ := (List.isChain_append.mp hch₂).2.2 (P₂.getLast hP₂ne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hP₂ne]) u₂ (by simp)
      exact hNsub _ (hP₂last_K hP₂ne) hP₂u₂
    have hLf_ch : Lfinal.IsChain G.Adj := by
      refine nucs_isChain_append hP₂M_ch hu₂Q₂ch (fun hne _ => ?_)
      rw [List.getLast_append_right (by simp), List.head_cons]
      simpa using hwu₂
    refine hasHamiltonianPath_of_chain Lfinal hLf_nd hLf_ch (fun v => ?_)
    have hmem : v ∈ Lfinal ↔ v = u₁ ∨ v = w ∨ v ∈ L₁ := by
      rw [hL₁eq]; simp only [Lfinal, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
    rw [hmem]
    by_cases hv1 : v = u₁
    · exact Or.inl hv1
    · by_cases hvw : v = w
      · exact Or.inr (Or.inl hvw)
      · exact Or.inr (Or.inr ((hL₁_mem v).mpr ⟨hLcov v hvw, hv1⟩))

/-- **Case A Uniformization (`chordalStar_caseA_uniform`)**:
In a nested clique-star graph `G`, if a 2-vertex component `{u, v}` of `G - K` satisfies
`N_K(v) ⊆ N_K(u)` and `|N_K(v)| ≥ κ(G)`, then deleting all edges between `u` and `N_K(u) \ N_K(v)`
produces a spanning subgraph `G' ≤ G` preserving connectedness, `κ(G') ≥ κ(G)`, and
`tree(G') ≤ tree(G)`, in which `u` and `v` share identical neighborhoods in `K`. -/
theorem chordalStar_caseA_uniform [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (K : Finset α) (hNCS : IsNestedCliqueStar G K)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    {u v : α} (huv : u ≠ v)
    (hDc_eq : Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨z, hz⟩ = c) = {u, v})
    (hsub : ∀ x ∈ K, G.Adj x v → G.Adj x u)
    (hAv : vertexConnectivity G ≤ (K.filter (G.Adj v)).card) :
    let G' : SimpleGraph α :=
      { Adj := fun a b => G.Adj a b ∧
          ¬((a = u ∧ b ∈ K ∧ ¬G.Adj b v) ∨ (b = u ∧ a ∈ K ∧ ¬G.Adj a v))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim Or.inr Or.inl)⟩⟩
        loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a h1⟩ }
    G' ≤ G ∧ G'.Connected ∧
      vertexConnectivity G ≤ vertexConnectivity G' ∧
      largestInducedTreeSize G' ≤ largestInducedTreeSize G ∧
      (∀ x ∈ K, G'.Adj x u ↔ G'.Adj x v) := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  let G' : SimpleGraph α :=
    { Adj := fun a b => G.Adj a b ∧
        ¬((a = u ∧ b ∈ K ∧ ¬G.Adj b v) ∨ (b = u ∧ a ∈ K ∧ ¬G.Adj a v))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim Or.inr Or.inl)⟩⟩
      loopless := ⟨fun a ⟨h1, _⟩ => G.loopless.irrefl a h1⟩ }
  have hle : G' ≤ G := fun _ _ h => h.1
  have huDc : u ∈ Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, H.connectedComponentMk ⟨z, hz⟩ = c) := by rw [hDc_eq]; simp
  have hvDc : v ∈ Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, H.connectedComponentMk ⟨z, hz⟩ = c) := by rw [hDc_eq]; simp
  obtain ⟨_, huK, huc⟩ := Finset.mem_filter.mp huDc
  obtain ⟨_, hvK, hvc⟩ := Finset.mem_filter.mp hvDc
  have huv_G : G.Adj u v := hNCS.2.1 ⟨u, huK⟩ ⟨v, hvK⟩
    (SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm)) (fun h => huv (congrArg Subtype.val h))
  have huv_G' : G'.Adj u v := ⟨huv_G, by rintro (⟨_, h, _⟩ | ⟨h, _, _⟩); exact hvK h; exact huv h.symm⟩
  -- Every neighbor of `u` in `G` outside `K` is `v`, and similarly for `v`!
  have hu_outside_K : ∀ z, z ∉ K → G.Adj u z → z = v := by
    intro z hzK huz
    have hzDc : z ∈ Finset.univ.filter (fun w : α =>
        ∃ hw : w ∉ K, H.connectedComponentMk ⟨w, hw⟩ = c) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzK, by
        rw [← huc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨u, huK⟩ ⟨z, hzK⟩ from huz)).symm⟩
    rw [hDc_eq, Finset.mem_insert, Finset.mem_singleton] at hzDc
    exact hzDc.resolve_left (fun h => G.loopless.irrefl u (h ▸ huz))
  have hv_outside_K : ∀ z, z ∉ K → G.Adj v z → z = u := by
    intro z hzK hvz
    have hzDc : z ∈ Finset.univ.filter (fun w : α =>
        ∃ hw : w ∉ K, H.connectedComponentMk ⟨w, hw⟩ = c) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzK, by
        rw [← hvc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨v, hvK⟩ ⟨z, hzK⟩ from hvz)).symm⟩
    rw [hDc_eq, Finset.mem_insert, Finset.mem_singleton] at hzDc
    exact hzDc.resolve_right (fun h => G.loopless.irrefl v (h ▸ hvz))
  have htwinK : ∀ x ∈ K, G'.Adj x u ↔ G'.Adj x v := by
    intro x hxK
    constructor
    · intro ⟨hxu, hnot⟩
      have hxv : G.Adj x v := by
        by_contra hnv; exact hnot (Or.inr ⟨rfl, hxK, hnv⟩)
      exact ⟨hxv, by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huK (h ▸ hxK); exact huv h.symm⟩
    · intro ⟨hxv, _⟩
      exact ⟨hsub x hxK hxv, by rintro (⟨h, _, _⟩ | ⟨_, _, hnv⟩); exact huK (h ▸ hxK); exact hnv hxv⟩
  -- For any `z ∉ {u, v}`, `G'.Adj u z ↔ G.Adj v z` AND `G'.Adj v z ↔ G.Adj v z`!
  have htwin_all : ∀ z, z ≠ u → z ≠ v → (G'.Adj u z ↔ G.Adj v z) ∧ (G'.Adj v z ↔ G.Adj v z) := by
    intro z hzu hzv
    constructor
    · by_cases hzK : z ∈ K
      · rw [SimpleGraph.adj_comm, htwinK z hzK, SimpleGraph.adj_comm]
        exact ⟨fun h => h.1, fun h => ⟨h, by rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩); exact huv h1.symm; exact hzu h1⟩⟩
      · exact ⟨fun h => (hzv (hu_outside_K z hzK h.1)).elim, fun h => (hzu (hv_outside_K z hzK h)).elim⟩
    · exact ⟨fun h => h.1, fun h => ⟨h, by rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩); exact huv h1.symm; exact hzu h1⟩⟩
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  -- Prove `∀ S, S.card < κ(G) → (G' - S).Connected` (which gives BOTH `G'.Connected` at `S = ∅` and `κ(G) ≤ κ(G')`!)
  have hconn_compl : ∀ S : Finset α, S.card < vertexConnectivity G →
      (G'.induce ((S : Set α)ᶜ)).Connected := by
    intro S hSlt
    have hKge : vertexConnectivity G ≤ K.card := le_trans hAv (Finset.card_filter_le K _)
    obtain ⟨k0, hk0K, hk0notS⟩ : ∃ x ∈ K, x ∉ S := by
      have hne : (K \ S).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter K S
        have h2 : (K ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨k0, hk0notS⟩⟩ }
    have hto0 : ∀ z : ↥((S : Set α)ᶜ),
        (G'.induce ((S : Set α)ᶜ)).Reachable z ⟨k0, hk0notS⟩ := by
      intro z
      by_cases hzK : z.1 ∈ K
      · by_cases hzk : z.1 = k0
        · have : z = ⟨k0, hk0notS⟩ := Subtype.ext hzk; rw [this]
        · have hadj : G'.Adj z.1 k0 := ⟨hNCS.1 hzK hk0K hzk, by
            rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huK (h ▸ hzK); exact huK (h ▸ hk0K)⟩
          exact SimpleGraph.Adj.reachable hadj
      · by_cases hzuv : z.1 = u ∨ z.1 = v
        · -- `K.filter (G.Adj v)` has size `≥ κ(G) > S.card`, so pick `x ∈ A_v \ S`!
          have hne : ((K.filter (G.Adj v)) \ S).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.card_sdiff_add_card_inter (K.filter (G.Adj v)) S
            have h2 : ((K.filter (G.Adj v)) ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
            omega)
          obtain ⟨x, hx⟩ := hne
          have hxK : x ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
          have hxv : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          have hzx : G'.Adj z.1 x := by
            rcases hzuv with hzu | hzv
            · rw [hzu, SimpleGraph.adj_comm, htwinK x hxK]
              exact ⟨hxv.symm, by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huK (h ▸ hxK); exact huv h.symm⟩
            · rw [hzv]
              exact ⟨hxv, by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huv h.symm; exact huK (h ▸ hxK)⟩
          have h1 : (G'.induce ((S : Set α)ᶜ)).Reachable z ⟨x, hxnotS⟩ := SimpleGraph.Adj.reachable hzx
          have h2 : (G'.induce ((S : Set α)ᶜ)).Reachable ⟨x, hxnotS⟩ ⟨k0, hk0notS⟩ := by
            by_cases hxk : x = k0
            · have : (⟨x, hxnotS⟩ : ↥((S : Set α)ᶜ)) = ⟨k0, hk0notS⟩ := Subtype.ext hxk; rw [this]
            · exact SimpleGraph.Adj.reachable ⟨hNCS.1 hxK hk0K hxk, by
                rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huK (h ▸ hxK); exact huK (h ▸ hk0K)⟩
          exact h1.trans h2
        · -- `z ∉ K` and `z ∉ {u, v}`, so `z` is in a component `c' ≠ c` of `G - K`!
          have hconnSG : (G.induce ((S : Set α)ᶜ)).Connected :=
            connected_induce_compl_of_card_lt_vertexConnectivity hSlt
          obtain ⟨p⟩ := hconnSG.preconnected z ⟨k0, hk0notS⟩
          have haux : ∀ {a₁ b₁ : ↥((S : Set α)ᶜ)} (wp : (G.induce ((S : Set α)ᶜ)).Walk a₁ b₁),
              a₁.1 ∉ K → (a₁.1 ≠ u ∧ a₁.1 ≠ v) → b₁.1 ∈ K →
              ∃ x : ↥((S : Set α)ᶜ), x.1 ∈ K ∧ (G'.induce ((S : Set α)ᶜ)).Reachable a₁ x := by
            intro a₁ b₁ wp
            induction wp with
            | nil => intro ha _ hb; exact (ha hb).elim
            | @cons p₁ p₂ q₁ hadj wp' ih =>
              intro hp₁K hp₁uv hq₁K
              have hp₁_adj : G'.Adj p₁.1 p₂.1 := ⟨hadj, by
                rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
                · exact hp₁uv.1 h
                · exact hp₁uv.2 (hu_outside_K p₁.1 hp₁K (h ▸ hadj.symm))⟩
              by_cases hp₂K : p₂.1 ∈ K
              · exact ⟨p₂, hp₂K, SimpleGraph.Adj.reachable (G := G'.induce ((S : Set α)ᶜ)) hp₁_adj⟩
              · have hp₂uv : p₂.1 ≠ u ∧ p₂.1 ≠ v := by
                  refine ⟨fun h => hp₁uv.2 (hu_outside_K p₁.1 hp₁K (h ▸ hadj.symm)),
                    fun h => hp₁uv.1 (hv_outside_K p₁.1 hp₁K (h ▸ hadj.symm))⟩
                obtain ⟨x, hxK, hr⟩ := ih hp₂K hp₂uv hq₁K
                exact ⟨x, hxK, (SimpleGraph.Adj.reachable (G := G'.induce ((S : Set α)ᶜ)) hp₁_adj).trans hr⟩
          push Not at hzuv
          obtain ⟨x, hxK, hr1⟩ := haux p hzK hzuv hk0K
          have hr2 : (G'.induce ((S : Set α)ᶜ)).Reachable x ⟨k0, hk0notS⟩ := by
            by_cases hxk : x.1 = k0
            · have : x = ⟨k0, hk0notS⟩ := Subtype.ext hxk; rw [this]
            · exact SimpleGraph.Adj.reachable ⟨hNCS.1 hxK hk0K hxk, by
                rintro (⟨h, _, _⟩ | ⟨h, _, _⟩); exact huK (h ▸ hxK); exact huK (h ▸ hk0K)⟩
          exact hr1.trans hr2
    exact (hto0 a).trans (hto0 b).symm
  have hG'conn : G'.Connected := by
    have h0 := hconn_compl ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h0
    exact G'.induceUnivIso.connected_iff.mp h0
  have hG'κ : vertexConnectivity G ≤ vertexConnectivity G' :=
    card_le_vertexConnectivity_of_forall_connected (vertexConnectivity_le_card_sub_one G) hconn_compl
  -- Prove `largestInducedTreeSize G' ≤ largestInducedTreeSize G`!
  have hG'tree : largestInducedTreeSize G' ≤ largestInducedTreeSize G := by
    unfold largestInducedTreeSize
    by_cases hne : {n | ∃ s : Finset α, s.card = n ∧ (G'.induce (s : Set α)).IsTree}.Nonempty
    · refine csSup_le hne ?_
      rintro n ⟨s, rfl, hs⟩
      by_cases hus : u ∈ s
      · by_cases hvs : v ∈ s
        · -- Both true twins `u, v ∈ s`: `s = {u, v}` (else any third vertex creates a triangle)!
          have hs_eq : s = {u, v} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hzs => ?_, fun h => h.elim (· ▸ hus) (· ▸ hvs)⟩
            by_contra hnot; push Not at hnot
            obtain ⟨w⟩ := hs.1.preconnected ⟨z, hzs⟩ ⟨u, hus⟩
            -- Take the last vertex before entering `{u, v}`!
            have hex_adj : ∀ {a b : ↥(s : Set α)} (p : (G'.induce (s : Set α)).Walk a b),
                a.1 ≠ u → a.1 ≠ v → (b.1 = u ∨ b.1 = v) →
                ∃ y : ↥(s : Set α), y.1 ≠ u ∧ y.1 ≠ v ∧ (G'.Adj y.1 u ∨ G'.Adj y.1 v) := by
              intro a b p
              induction p with
              | nil => intro hau hav hbuv; rcases hbuv with h | h <;> contradiction
              | @cons a₁ a₂ b₁ hadj p' ih =>
                intro ha₁u ha₁v hb₁uv
                by_cases ha₂ : a₂.1 = u ∨ a₂.1 = v
                · exact ⟨a₁, ha₁u, ha₁v, ha₂.elim (fun h => Or.inl (h ▸ hadj)) (fun h => Or.inr (h ▸ hadj))⟩
                · push Not at ha₂; exact ih ha₂.1 ha₂.2 hb₁uv
            obtain ⟨y, hyu, hyv, hyadj⟩ := hex_adj w hnot.1 hnot.2 (Or.inl rfl)
            have hy_both : G'.Adj y.1 u ∧ G'.Adj y.1 v := by
              have htw := htwin_all y.1 hyu hyv
              rcases hyadj with h1 | h2
              · have hvy : G.Adj v y.1 := htw.1.mp h1.symm
                exact ⟨h1, (htw.2.mpr hvy).symm⟩
              · have hvy : G.Adj v y.1 := htw.2.mp h2.symm
                exact ⟨(htw.1.mpr hvy).symm, h2⟩
            -- Build triangle `u - v - y - u` in `G'[s]`, contradicting `hs.isAcyclic`!
            let a' : ↥(s : Set α) := ⟨u, hus⟩
            let b' : ↥(s : Set α) := ⟨v, hvs⟩
            let cyc : (G'.induce (s : Set α)).Walk a' a' :=
              Walk.cons (show (G'.induce (s : Set α)).Adj a' b' from huv_G')
                (Walk.cons (show (G'.induce (s : Set α)).Adj b' y from hy_both.2.symm)
                  (Walk.cons (show (G'.induce (s : Set α)).Adj y a' from hy_both.1) Walk.nil))
            have hcyc : cyc.IsCycle := by
              have hab' : a' ≠ b' := fun h => huv (congrArg Subtype.val h)
              have hby' : b' ≠ y := fun h => hyv (congrArg Subtype.val h).symm
              have hya' : y ≠ a' := fun h => hyu (congrArg Subtype.val h)
              refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
              · rw [Walk.isTrail_def]
                simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, List.nodup_nil, and_true]
                refine ⟨?_, ?_, not_false⟩
                · rintro (h | h)
                  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hab' h1
                    · exact hya' h1.symm
                  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hya' h1.symm
                    · exact hby' h2
                · intro h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hby' h1
                  · exact hab' h1.symm
              · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                  List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
                exact ⟨fun h => h.elim hby' hab'.symm, hya', not_false⟩
            exact hs.isAcyclic cyc hcyc
          have h2 : s.card = 2 := by rw [hs_eq, Finset.card_pair huv]
          have hTuv : (G.induce (({u, v} : Finset α) : Set α)).IsTree := by
            have h1 := isTree_induce_of_chordless_chain (G := G) [u, v] (by simp)
              (by simp [huv]) (by simp [huv_G]) (by intro i j hi hj hij; simp at hi hj; omega)
            have heq : ([u, v].toFinset : Finset α) = {u, v} := by ext z; simp
            rwa [heq] at h1
          have hle2 := card_le_largestInducedTreeSize hTuv
          rw [Finset.card_pair huv] at hle2
          exact h2 ▸ hle2
        · -- `u ∈ s`, `v ∉ s`: swap `u ↦ v` to get an isomorphic induced tree in `G`!
          let s' : Finset α := insert v (s.erase u)
          have hs'_card : s'.card = s.card := by
            rw [Finset.card_insert_of_notMem (fun h => hvs (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hus]
            have : 1 ≤ s.card := Finset.card_pos.mpr ⟨u, hus⟩; omega
          let iso : (G'.induce (s : Set α)) ≃g (G.induce (s' : Set α)) :=
            { toFun := fun x => if hx : x.1 = u then ⟨v, Finset.mem_insert_self v _⟩
                else ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, x.2⟩)⟩
              invFun := fun y => if hy : y.1 = v then ⟨u, hus⟩
                else ⟨y.1, Finset.mem_of_mem_erase ((Finset.mem_insert.mp y.2).resolve_left hy)⟩
              left_inv := fun x => by
                apply Subtype.ext
                by_cases hx : x.1 = u
                · simp [hx]
                · have hxv : x.1 ≠ v := fun h => hvs (h ▸ x.2)
                  simp [hx, hxv]
              right_inv := fun y => by
                apply Subtype.ext
                by_cases hy : y.1 = v
                · simp [hy]
                · have hyu : y.1 ≠ u := (Finset.mem_erase.mp ((Finset.mem_insert.mp y.2).resolve_left hy)).1
                  simp [hy, hyu]
              map_rel_iff' := by
                intro a b
                by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
                · simp [ha, hb]
                · have hbv : b.1 ≠ v := fun h => hvs (h ▸ b.2)
                  simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
                  change G.Adj v b.1 ↔ G'.Adj a.1 b.1
                  rw [ha]; exact (htwin_all b.1 hb hbv).1.symm
                · have hav : a.1 ≠ v := fun h => hvs (h ▸ a.2)
                  simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
                  change G.Adj a.1 v ↔ G'.Adj a.1 b.1
                  rw [hb, SimpleGraph.adj_comm, SimpleGraph.adj_comm (u := a.1)]
                  exact (htwin_all a.1 ha hav).1.symm
                · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
                  change G.Adj a.1 b.1 ↔ G'.Adj a.1 b.1
                  exact ⟨fun h => ⟨h, by rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩); exact ha h1; exact hb h1⟩,
                    fun h => h.1⟩ }
          have hTs' : (G.induce (s' : Set α)).IsTree :=
            ⟨iso.connected_iff.mp hs.connected, fun x cyc hcyc =>
              hs.isAcyclic _ ((Walk.isCycle_map_iff_of_injective (f := iso.symm.toHom) iso.symm.injective).mpr hcyc)⟩
          rw [← hs'_card]
          exact card_le_largestInducedTreeSize hTs'
      · -- `u ∉ s`: `G'[s] = G[s]` identically!
        have heqG : G'.induce (s : Set α) = G.induce (s : Set α) := by
          ext a b
          have ha : a.1 ≠ u := fun h => hus (h ▸ a.2)
          have hb : b.1 ≠ u := fun h => hus (h ▸ b.2)
          exact ⟨fun h => h.1, fun h => ⟨h, by rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩); exact ha h1; exact hb h1⟩⟩
        rw [heqG] at hs
        exact card_le_largestInducedTreeSize hs
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  exact ⟨hle, hG'conn, hG'κ, hG'tree, htwinK⟩

/-- **Case A Direct Collapse (`chordalStar_caseA_collapse`)**:
In a connected nested clique-star graph `G` with `≥ 2` components of `G - K`, if a 2-vertex
component `{u, v}` satisfies `N_K(v) ⊆ N_K(u)` and `|N_K(v)| ≥ κ(G)`, then deleting `u` directly
yields a strictly smaller connected nested clique-star graph `G - u` preserving `κ ≥ κ(G)`,
`tree ≤ tree(G)`, AND lifting `HasHamiltonianPath (G - u) → HasHamiltonianPath G`! -/
theorem chordalStar_caseA_collapse [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (K : Finset α) (hNCS : IsNestedCliqueStar G K)
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    {u v : α} (huv : u ≠ v)
    (hDc_eq : Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨z, hz⟩ = c) = {u, v})
    (hsub : ∀ x ∈ K, G.Adj x v → G.Adj x u)
    (hAv : vertexConnectivity G ≤ (K.filter (G.Adj v)).card) :
    let S : Set α := ({u}ᶜ : Set α)
    let K' : Finset ↥S := Finset.univ.filter (fun z => z.1 ∈ K)
    (G.induce S).Connected ∧
      vertexConnectivity G ≤ vertexConnectivity (G.induce S) ∧
      largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G ∧
      IsNestedCliqueStar (G.induce S) K' ∧
      (HasHamiltonianPath (G.induce S) → HasHamiltonianPath G) := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  have huDc : u ∈ Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, H.connectedComponentMk ⟨z, hz⟩ = c) := by rw [hDc_eq]; simp
  have hvDc : v ∈ Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, H.connectedComponentMk ⟨z, hz⟩ = c) := by rw [hDc_eq]; simp
  obtain ⟨_, huK, huc⟩ := Finset.mem_filter.mp huDc
  obtain ⟨_, hvK, hvc⟩ := Finset.mem_filter.mp hvDc
  have huv_G : G.Adj u v := hNCS.2.1 ⟨u, huK⟩ ⟨v, hvK⟩
    (SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm)) (fun h => huv (congrArg Subtype.val h))
  have hv_outside_K : ∀ z, z ∉ K → G.Adj v z → z = u := by
    intro z hzK hvz
    have hzDc : z ∈ Finset.univ.filter (fun w : α =>
        ∃ hw : w ∉ K, H.connectedComponentMk ⟨w, hw⟩ = c) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzK, by
        rw [← hvc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨v, hvK⟩ ⟨z, hzK⟩ from hvz)).symm⟩
    rw [hDc_eq, Finset.mem_insert, Finset.mem_singleton] at hzDc
    exact hzDc.resolve_right (fun h => G.loopless.irrefl v (h ▸ hvz))
  have hu_outside_K : ∀ z, z ∉ K → G.Adj u z → z = v := by
    intro z hzK huz
    have hzDc : z ∈ Finset.univ.filter (fun w : α =>
        ∃ hw : w ∉ K, H.connectedComponentMk ⟨w, hw⟩ = c) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzK, by
        rw [← huc, SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨u, huK⟩ ⟨z, hzK⟩ from huz)).symm⟩
    rw [hDc_eq, Finset.mem_insert, Finset.mem_singleton] at hzDc
    exact hzDc.resolve_left (fun h => G.loopless.irrefl u (h ▸ huz))
  let S : Set α := ({u}ᶜ : Set α)
  let K' : Finset ↥S := Finset.univ.filter (fun z => z.1 ∈ K)
  have hKge : vertexConnectivity G ≤ K.card := le_trans hAv (Finset.card_filter_le K _)
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  -- Another component `c₂ ≠ c` gives at least 2 vertices outside `K ∪ {u}` (namely `v` and a rep of `c₂`),
  -- so `|V(G - u)| ≥ |K| + 2 ≥ κ(G) + 2`!
  obtain ⟨c₂, hc₂ne⟩ : ∃ c₂ : H.ConnectedComponent, c₂ ≠ c := by
    change 2 ≤ Fintype.card H.ConnectedComponent at hsep
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset H.ConnectedComponent).card)
    exact if h : a = c then ⟨b, fun hb => hab (h.trans hb.symm)⟩ else ⟨a, h⟩
  obtain ⟨w₂, hw₂c⟩ := Quot.exists_rep c₂
  have hw₂_ne_u : w₂.1 ≠ u := fun h => hc₂ne (by rw [← hw₂c, ← huc]; congr 1; exact Subtype.ext h)
  have hw₂_ne_v : w₂.1 ≠ v := fun h => hc₂ne (by rw [← hw₂c, ← hvc]; congr 1; exact Subtype.ext h)
  have hcard_S : K.card + 2 ≤ Fintype.card ↥S := by
    have hsubS : insert v (insert w₂.1 K) ⊆ (Finset.univ.erase u) := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases hz with rfl | rfl | hzK
      · exact huv.symm
      · exact hw₂_ne_u
      · exact fun h => huK (h ▸ hzK)
    have hle := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (by simp [hw₂_ne_v.symm, hvK]),
      Finset.card_insert_of_notMem w₂.2, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ] at hle
    have hS_eq : Fintype.card ↥S = Fintype.card α - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun z => by simp [S]),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Show `(G.induce S) - T` is connected for any `T : Finset ↥S` with `T.card < κ(G)`!
  have hconn_T : ∀ T : Finset ↥S, T.card < vertexConnectivity G →
      ((G.induce S).induce ((T : Set ↥S)ᶜ)).Connected := by
    intro T hTlt
    let TG : Finset α := T.image Subtype.val
    have hTG_card : TG.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    obtain ⟨k0, hk0K, hk0notTG⟩ : ∃ x ∈ K, x ∉ TG := by
      have hne : (K \ TG).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter K TG
        have h2 : (K ∩ TG).card ≤ TG.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have hk0u : k0 ≠ u := fun h => huK (h ▸ hk0K)
    have hk0notT : (⟨k0, hk0u⟩ : ↥S) ∉ T := fun h => hk0notTG (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨⟨k0, hk0u⟩, hk0notT⟩⟩ }
    have hto0 : ∀ z : ↥((T : Set ↥S)ᶜ),
        ((G.induce S).induce ((T : Set ↥S)ᶜ)).Reachable z ⟨⟨k0, hk0u⟩, hk0notT⟩ := by
      intro z
      by_cases hzK : z.1.1 ∈ K
      · by_cases hzk : z.1.1 = k0
        · have : z = ⟨⟨k0, hk0u⟩, hk0notT⟩ := Subtype.ext (Subtype.ext hzk); rw [this]
        · exact SimpleGraph.Adj.reachable (hNCS.1 hzK hk0K hzk)
      · by_cases hzv : z.1.1 = v
        · have hne : ((K.filter (G.Adj v)) \ TG).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.card_sdiff_add_card_inter (K.filter (G.Adj v)) TG
            have h2 : ((K.filter (G.Adj v)) ∩ TG).card ≤ TG.card := Finset.card_le_card Finset.inter_subset_right
            omega)
          obtain ⟨x, hx⟩ := hne
          have hxK : x ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
          have hxv : G.Adj v x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have hxnotTG : x ∉ TG := (Finset.mem_sdiff.mp hx).2
          have hxu : x ≠ u := fun h => huK (h ▸ hxK)
          have hxnotT : (⟨x, hxu⟩ : ↥S) ∉ T := fun h => hxnotTG (Finset.mem_image.mpr ⟨_, h, rfl⟩)
          have h1 : ((G.induce S).induce ((T : Set ↥S)ᶜ)).Reachable z ⟨⟨x, hxu⟩, hxnotT⟩ :=
            SimpleGraph.Adj.reachable (show G.Adj z.1.1 x from hzv ▸ hxv)
          have h2 : ((G.induce S).induce ((T : Set ↥S)ᶜ)).Reachable ⟨⟨x, hxu⟩, hxnotT⟩ ⟨⟨k0, hk0u⟩, hk0notT⟩ := by
            by_cases hxk : x = k0
            · have : (⟨⟨x, hxu⟩, hxnotT⟩ : ↥((T : Set ↥S)ᶜ)) = ⟨⟨k0, hk0u⟩, hk0notT⟩ :=
                Subtype.ext (Subtype.ext hxk); rw [this]
            · exact SimpleGraph.Adj.reachable (hNCS.1 hxK hk0K hxk)
          exact h1.trans h2
        · have hznotTG : z.1.1 ∉ TG := fun h => by
            obtain ⟨y, hyT, heq⟩ := Finset.mem_image.mp h
            exact z.2 (Subtype.ext heq ▸ hyT)
          have hconnTG : (G.induce ((TG : Set α)ᶜ)).Connected :=
            connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
          obtain ⟨p⟩ := hconnTG.preconnected ⟨z.1.1, hznotTG⟩ ⟨k0, hk0notTG⟩
          have haux : ∀ {a₁ b₁ : ↥((TG : Set α)ᶜ)} (wp : (G.induce ((TG : Set α)ᶜ)).Walk a₁ b₁),
              a₁.1 ∉ K → (ha₁u : a₁.1 ≠ u) → a₁.1 ≠ v → b₁.1 ∈ K →
              ∃ x : ↥((T : Set ↥S)ᶜ), x.1.1 ∈ K ∧
                ((G.induce S).induce ((T : Set ↥S)ᶜ)).Reachable
                  ⟨⟨a₁.1, ha₁u⟩, fun h => a₁.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ x := by
            intro a₁ b₁ wp
            induction wp with
            | nil => intro ha _ _ hb; exact (ha hb).elim
            | @cons p₁ p₂ q₁ hadj wp' ih =>
              intro hp₁K hp₁u hp₁v hq₁K
              by_cases hp₂K : p₂.1 ∈ K
              · have hp₂u : p₂.1 ≠ u := fun h => huK (h ▸ hp₂K)
                exact ⟨⟨⟨p₂.1, hp₂u⟩, fun h => p₂.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩, hp₂K,
                  SimpleGraph.Adj.reachable hadj⟩
              · have hp₂u : p₂.1 ≠ u := fun h => hp₁v (hu_outside_K p₁.1 hp₁K (h ▸ hadj.symm))
                have hp₂v : p₂.1 ≠ v := fun h => hp₁u (hv_outside_K p₁.1 hp₁K (h ▸ hadj.symm))
                obtain ⟨x, hxK, hr⟩ := ih hp₂K hp₂u hp₂v hq₁K
                exact ⟨x, hxK, (SimpleGraph.Adj.reachable (show ((G.induce S).induce ((T : Set ↥S)ᶜ)).Adj
                  ⟨⟨p₁.1, hp₁u⟩, _⟩ ⟨⟨p₂.1, hp₂u⟩, _⟩ from hadj)).trans hr⟩
          obtain ⟨x, hxK, hr1⟩ := haux p hzK z.1.2 hzv hk0K
          have hr2 : ((G.induce S).induce ((T : Set ↥S)ᶜ)).Reachable x ⟨⟨k0, hk0u⟩, hk0notT⟩ := by
            by_cases hxk : x.1.1 = k0
            · have : x = ⟨⟨k0, hk0u⟩, hk0notT⟩ := Subtype.ext (Subtype.ext hxk); rw [this]
            · exact SimpleGraph.Adj.reachable (hNCS.1 hxK hk0K hxk)
          exact hr1.trans hr2
    exact (hto0 a).trans (hto0 b).symm
  have hconn' : (G.induce S).Connected := by
    have h0 := hconn_T ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h0
    exact (G.induce S).induceUnivIso.connected_iff.mp h0
  have hκ' : vertexConnectivity G ≤ vertexConnectivity (G.induce S) :=
    card_le_vertexConnectivity_of_forall_connected (by omega) hconn_T
  have hNCS' : IsNestedCliqueStar (G.induce S) K' := by
    refine ⟨fun a ha b hb hab => hNCS.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (fun h => hab (Subtype.ext h)), ?_, ?_⟩
    · intro x y hreach hxy
      have hxK : x.1.1 ∉ K := fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hyK : y.1.1 ∉ K := fun h => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreachH : H.Reachable ⟨x.1.1, hxK⟩ ⟨y.1.1, hyK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((G.induce S).induce ((K' : Set ↥S)ᶜ)) →g H :=
          { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      exact hNCS.2.1 ⟨x.1.1, hxK⟩ ⟨y.1.1, hyK⟩ hreachH (fun h => hxy (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))
    · intro x y hreach
      have hxK : x.1.1 ∉ K := fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hyK : y.1.1 ∉ K := fun h => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hreachH : H.Reachable ⟨x.1.1, hxK⟩ ⟨y.1.1, hyK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((G.induce S).induce ((K' : Set ↥S)ᶜ)) →g H :=
          { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      rcases hNCS.2.2 ⟨x.1.1, hxK⟩ ⟨y.1.1, hyK⟩ hreachH with h1 | h2
      · exact Or.inl (fun z hz => h1 z.1 (Finset.mem_filter.mp hz).2)
      · exact Or.inr (fun z hz => h2 z.1 (Finset.mem_filter.mp hz).2)
  refine ⟨hconn', hκ', largestInducedTreeSize_induce_le G S, hNCS', fun hham' => ?_⟩
  obtain ⟨L, _, hLnd, hLch, huL, hLcov⟩ := nucs_hamPath_induce_compl_to_chain hham'
  have hvL : v ∈ L := hLcov v huv.symm
  -- Expand `v` on `L` to `[u, v]`! Every `L`-neighbor `x` of `v` is `≠ u`, hence lies in `K`, hence `G.Adj x u`!
  obtain ⟨L', hL'nd, hL'ch, hL'mem⟩ := nucs_chain_expand_before hLnd hLch hvL
    (M := [u]) (by simp) (by simp) (by simp)
    (fun z hz hzL => huL ((List.mem_singleton.mp hz) ▸ hzL))
    (by simpa using huv_G)
    (fun x hxL hxv => by
      have hxu : x ≠ u := fun h => huL (h ▸ hxL)
      have hxK : x ∈ K := by by_contra hxnotK; exact hxu (hv_outside_K x hxnotK hxv.symm)
      simpa using hsub x hxK hxv)
  exact hasHamiltonianPath_of_chain L' hL'nd hL'ch (fun z => (hL'mem z).mpr (by
    by_cases hzu : z = u
    · exact Or.inl (by simp [hzu])
    · exact Or.inr (hLcov z hzu)))

end Reductions

/-! ### Section 3: Quotient Lifting & Instant `δ_j ≤ 1` Closure -/

section DeltaLeOne

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Universal Quotient-to-Graph Path Lifter (`nucs_lift_split_hamPath`)**:
Suppose `G` is a nested clique-star graph relative to clique `K` where every component `c` of
`G - K` has size `1` (`{u_c}`) or `2` (`{u_c, v_c}` with `N_K(v_c) ⊆ N_K(u_c)`).
If `Q` is a graph on `↥K ⊕ (G - K).ConnectedComponent` whose edges between `K` and each component `c`
lie inside `N_K(u_c)`, AND for every 2-vertex component `c` at most ONE `Q`-neighbor of `c` in `K`
lies outside `N_K(v_c)`, then `HasHamiltonianPath Q → HasHamiltonianPath G`! -/
private lemma nucs_lift_split_hamPath [Nonempty α]
    {G : SimpleGraph α} {K : Finset α}
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    [DecidableEq (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hNCS : IsNestedCliqueStar G K)
    (hsize2 : ∀ c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent,
      (Finset.univ.filter (fun v : α =>
        ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)).card ≤ 2)
    (Q : SimpleGraph (↥K ⊕ (G.induce ((K : Set α)ᶜ)).ConnectedComponent))
    (hQ_KK : ∀ x y : ↥K, Q.Adj (Sum.inl x) (Sum.inl y) → G.Adj x.1 y.1)
    (hQ_CC : ∀ c₁ c₂ : (G.induce ((K : Set α)ᶜ)).ConnectedComponent,
      ¬Q.Adj (Sum.inr c₁) (Sum.inr c₂))
    (hQ_KC : ∀ (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent),
      let Dc := Finset.univ.filter (fun v : α =>
        ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
      (∀ u : α, Dc = {u} → ∀ x : ↥K, Q.Adj (Sum.inl x) (Sum.inr c) → G.Adj x.1 u) ∧
      (∀ u v : α, u ≠ v → Dc = {u, v} → (∀ x ∈ K, G.Adj x v → G.Adj x u) →
        (∀ x : ↥K, Q.Adj (Sum.inl x) (Sum.inr c) → G.Adj x.1 u) ∧
        ∀ x y : ↥K, x ≠ y → Q.Adj (Sum.inl x) (Sum.inr c) → Q.Adj (Sum.inl y) (Sum.inr c) →
          G.Adj x.1 v ∨ G.Adj y.1 v))
    (hhamQ : HasHamiltonianPath Q) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  let compFin (c : H.ConnectedComponent) : Finset α :=
    Finset.univ.filter (fun v => ∃ hv : v ∉ K, H.connectedComponentMk ⟨v, hv⟩ = c)
  have hcomp_pos : ∀ c, 1 ≤ (compFin c).card := fun c => by
    obtain ⟨u, hu⟩ := Quot.exists_rep c
    exact Finset.card_pos.mpr ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩
  obtain ⟨LQ, hLQne, hLQnd, hLQch, hLQcov⟩ := nucs_hamPath_to_chain hhamQ
  -- For each `i < LQ.length`, produce a block `blk i : List α` covering `LQ[i]` such that:
  --  - if `0 < i` and `LQ[i-1] = Sum.inl x`, `G.Adj x.1 (blk i).head`
  --  - if `i+1 < LQ.length` and `LQ[i+1] = Sum.inl y`, `G.Adj (blk i).getLast y.1`!
  have hblock : ∀ (i : ℕ) (hi : i < LQ.length),
      ∃ B : List α, ∃ hBne : B ≠ [],
        B.Nodup ∧ B.IsChain G.Adj ∧
        (∀ v, v ∈ B ↔ match LQ[i] with | Sum.inl x => v = x.1 | Sum.inr c => v ∈ compFin c) ∧
        (∀ (hpos : 0 < i) (x : ↥K), LQ[i - 1]'(by omega) = Sum.inl x → G.Adj x.1 (B.head hBne)) ∧
        (∀ (hnext : i + 1 < LQ.length) (y : ↥K), LQ[i + 1] = Sum.inl y → G.Adj (B.getLast hBne) y.1) := by
    intro i hi
    cases hLi : LQ[i] with
    | inl x =>
      refine ⟨[x.1], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
        fun v => by simp, fun hpos x' hx' => ?_, fun hnext y hy => ?_⟩
      · have hadj := List.isChain_iff_getElem.mp hLQch (i - 1) (by omega)
        have hstep : i - 1 + 1 = i := by omega
        simp only [hstep, hLi, hx'] at hadj; exact hQ_KK x' x hadj
      · have hadj := List.isChain_iff_getElem.mp hLQch i hnext
        rw [hLi, hy] at hadj; exact hQ_KK x y hadj
    | inr c =>
      have hcard12 : (compFin c).card = 1 ∨ (compFin c).card = 2 := by
        have h1 := hcomp_pos c; have h2 : (compFin c).card ≤ 2 := hsize2 c; omega
      rcases hcard12 with hc1 | hc2
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
        refine ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
          fun v => by simp [hu_eq], fun hpos x hx => ?_, fun hnext y hy => ?_⟩
        · have hadj := List.isChain_iff_getElem.mp hLQch (i - 1) (by omega)
          have hstep : i - 1 + 1 = i := by omega
          simp only [hstep, hLi, hx] at hadj; exact (hQ_KC c).1 u hu_eq x hadj
        · have hadj := List.isChain_iff_getElem.mp hLQch i hnext
          rw [hLi, hy] at hadj; exact ((hQ_KC c).1 u hu_eq y hadj.symm).symm
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨_, haK, hac⟩ := Finset.mem_filter.mp (hab_eq.symm ▸ Finset.mem_insert_self a {b})
        obtain ⟨_, hbK, hbc⟩ := Finset.mem_filter.mp (hab_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hreach : H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
          SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
        obtain ⟨u, v, huv, huv_eq, hsub, huv_adj⟩ :
            ∃ u v, u ≠ v ∧ compFin c = {u, v} ∧ (∀ x ∈ K, G.Adj x v → G.Adj x u) ∧ G.Adj u v := by
          rcases hNCS.2.2 ⟨a, haK⟩ ⟨b, hbK⟩ hreach with h1 | h2
          · exact ⟨b, a, hab.symm, by rw [hab_eq, Finset.pair_comm], h1,
              (hNCS.2.1 ⟨a, haK⟩ ⟨b, hbK⟩ hreach (fun h => hab (congrArg Subtype.val h))).symm⟩
          · exact ⟨a, b, hab, hab_eq, h2,
              hNCS.2.1 ⟨a, haK⟩ ⟨b, hbK⟩ hreach (fun h => hab (congrArg Subtype.val h))⟩
        obtain ⟨hQu, hQv⟩ := (hQ_KC c).2 u v huv huv_eq hsub
        by_cases hvu_case : i = 0 ∨ ∃ (hpos : 0 < i) (x : ↥K), LQ[i - 1]'(by omega) = Sum.inl x ∧ G.Adj x.1 v
        · -- Use `[v, u]`!
          refine ⟨[v, u], List.cons_ne_nil _ _, by simp [huv.symm], by simp [huv_adj.symm],
            fun z => by simp [huv_eq, or_comm], fun hpos x hx => ?_, fun hnext y hy => ?_⟩
          · rcases hvu_case with hi0 | ⟨_, x', hx', hx'v⟩
            · omega
            · have hxeq : x = x' := Sum.inl.inj (hx.symm.trans hx')
              simpa [hxeq] using hx'v
          · have hadj := List.isChain_iff_getElem.mp hLQch i hnext
            rw [hLi, hy] at hadj
            simpa using (hQu y hadj.symm).symm
        · -- `i > 0` and left neighbor `x` is NOT adj to `v`: use `[u, v]`!
          have hpos : 0 < i := by push Not at hvu_case; omega
          refine ⟨[u, v], List.cons_ne_nil _ _, by simp [huv], by simp [huv_adj],
            fun z => by simp [huv_eq], fun _ x hx => ?_, fun hnext y hy => ?_⟩
          · have hadj := List.isChain_iff_getElem.mp hLQch (i - 1) (by omega)
            have hstep : i - 1 + 1 = i := by omega
            simp only [hstep, hLi, hx] at hadj; simpa using hQu x hadj
          · have hadj_r := List.isChain_iff_getElem.mp hLQch i hnext
            rw [hLi, hy] at hadj_r
            cases hprev : LQ[i - 1]'(by omega) with
            | inr c₁ =>
              have hadj_l := List.isChain_iff_getElem.mp hLQch (i - 1) (by omega)
              have hstep : i - 1 + 1 = i := by omega
              simp only [hstep, hLi, hprev] at hadj_l
              exact (hQ_CC c₁ c hadj_l).elim
            | inl x =>
              have hadj_l := List.isChain_iff_getElem.mp hLQch (i - 1) (by omega)
              have hstep : i - 1 + 1 = i := by omega
              simp only [hstep, hLi, hprev] at hadj_l
              have hxy : x ≠ y := fun heq => by
                have hidx := (List.Nodup.getElem_inj_iff hLQnd).mp
                  (hprev.trans (congrArg Sum.inl heq) |>.trans hy.symm)
                omega
              rcases hQv x y hxy hadj_l hadj_r.symm with hxv | hyv
              · exact (hvu_case (Or.inr ⟨hpos, x, hprev, hxv⟩)).elim
              · simpa using hyv.symm
  -- Concatenate `blk 0 ++ blk 1 ++ ... ++ blk (LQ.length - 1)` by induction on prefix length!
  let blk : Fin LQ.length → List α := fun idx => (hblock idx.1 idx.2).choose
  have hblk_ne : ∀ idx, blk idx ≠ [] := fun idx => (hblock idx.1 idx.2).choose_spec.choose
  have hblk_nd : ∀ idx, (blk idx).Nodup := fun idx => (hblock idx.1 idx.2).choose_spec.choose_spec.1
  have hblk_ch : ∀ idx, (blk idx).IsChain G.Adj := fun idx => (hblock idx.1 idx.2).choose_spec.choose_spec.2.1
  have hblk_mem : ∀ idx v, v ∈ blk idx ↔ match LQ[idx.1]'idx.2 with | Sum.inl x => v = x.1 | Sum.inr c => v ∈ compFin c :=
    fun idx => (hblock idx.1 idx.2).choose_spec.choose_spec.2.2.1
  have hblk_adj_left : ∀ (idx : Fin LQ.length) (hpos : 0 < idx.1) (x : ↥K),
      LQ[idx.1 - 1]'(by omega) = Sum.inl x → G.Adj x.1 ((blk idx).head (hblk_ne idx)) :=
    fun idx => (hblock idx.1 idx.2).choose_spec.choose_spec.2.2.2.1
  have hblk_adj_right : ∀ (idx : Fin LQ.length) (hnext : idx.1 + 1 < LQ.length) (y : ↥K),
      LQ[idx.1 + 1] = Sum.inl y → G.Adj ((blk idx).getLast (hblk_ne idx)) y.1 :=
    fun idx => (hblock idx.1 idx.2).choose_spec.choose_spec.2.2.2.2
  have hblk_disj : ∀ (i j : Fin LQ.length), i ≠ j → List.Disjoint (blk i) (blk j) := by
    intro i j hij v hvi hvj
    have h1 := (hblk_mem i v).mp hvi
    have h2 := (hblk_mem j v).mp hvj
    have hLne : LQ[i.1]'i.2 ≠ LQ[j.1]'j.2 := fun heq =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hLQnd).mp heq))
    cases hLi : LQ[i.1]'i.2 <;> cases hLj : LQ[j.1]'j.2 <;> rw [hLi] at h1 <;> rw [hLj] at h2
    · exact hLne (by rw [hLi, hLj]; exact congrArg Sum.inl (Subtype.ext (h1.symm.trans h2)))
    · exact (Finset.mem_filter.mp h2).2.choose (h1 ▸ (by assumption : ↥K).2)
    · exact (Finset.mem_filter.mp h1).2.choose (h2 ▸ (by assumption : ↥K).2)
    · obtain ⟨_, hvK1, hvc1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, hvc2⟩ := Finset.mem_filter.mp h2
      exact hLne (by rw [hLi, hLj]; exact congrArg Sum.inr (hvc1.symm.trans hvc2))
  have hblk_step : ∀ (i : ℕ) (hi : i + 1 < LQ.length),
      G.Adj ((blk ⟨i, by omega⟩).getLast (hblk_ne _)) ((blk ⟨i + 1, hi⟩).head (hblk_ne _)) := by
    intro i hi
    cases hLi : LQ[i]'(by omega) with
    | inl x =>
      have hgl : (blk ⟨i, by omega⟩).getLast (hblk_ne _) = x.1 := by
        have hm := (hblk_mem ⟨i, by omega⟩ _).mp (List.getLast_mem (hblk_ne _))
        rwa [hLi] at hm
      rw [hgl]
      exact hblk_adj_left ⟨i + 1, hi⟩ (show 0 < i + 1 by omega) x (by simpa using hLi)
    | inr c₁ =>
      cases hLi1 : LQ[i + 1]'hi with
      | inl y =>
        have hhd : (blk ⟨i + 1, hi⟩).head (hblk_ne _) = y.1 := by
          have hm := (hblk_mem ⟨i + 1, hi⟩ _).mp (List.head_mem (hblk_ne _))
          rwa [hLi1] at hm
        rw [hhd]
        exact hblk_adj_right ⟨i, by omega⟩ hi y hLi1
      | inr c₂ =>
        have hadj := List.isChain_iff_getElem.mp hLQch i hi
        rw [hLi, hLi1] at hadj
        exact (hQ_CC c₁ c₂ hadj).elim
  -- Build prefix concatenation `pref m` for `1 ≤ m ≤ LQ.length`!
  have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmle : m ≤ LQ.length),
      ∃ P : List α, ∃ hPne : P ≠ [],
        P.Nodup ∧ P.IsChain G.Adj ∧
        P.getLast hPne = (blk ⟨m - 1, by omega⟩).getLast (hblk_ne _) ∧
        ∀ v, v ∈ P ↔ ∃ (j : Fin LQ.length), j.1 < m ∧ v ∈ blk j := by
    intro m
    induction m with
    | zero => intro hm1 _; omega
    | succ m ih =>
      intro _ hmle
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨blk ⟨0, by omega⟩, hblk_ne _, hblk_nd _, hblk_ch _, rfl, fun v => ?_⟩
        exact ⟨fun hv => ⟨⟨0, by omega⟩, show 0 < 1 by omega, hv⟩, fun ⟨j, hj, hv⟩ => by
          have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega); exact this ▸ hv⟩
      · obtain ⟨P, hPne, hPnd, hPch, hPlast, hPmem⟩ := ih (by omega) (by omega)
        let idx : Fin LQ.length := ⟨m, by omega⟩
        refine ⟨P ++ blk idx, List.append_ne_nil_of_left_ne_nil hPne _, ?_, ?_, ?_, fun v => ?_⟩
        · refine List.nodup_append.mpr ⟨hPnd, hblk_nd idx, fun a ha b hb hab => ?_⟩
          subst hab
          obtain ⟨j, hj, haj⟩ := (hPmem a).mp ha
          exact hblk_disj j idx (fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega) haj hb
        · refine nucs_isChain_append hPch (hblk_ch idx) (fun _ _ => ?_)
          rw [hPlast]
          have hstep := hblk_step (m - 1) (by omega)
          have hidx_eq : (⟨m - 1 + 1, by omega⟩ : Fin LQ.length) = idx := Fin.ext (by dsimp [idx]; omega)
          rwa [hidx_eq] at hstep
        · rw [List.getLast_append_right (hblk_ne idx)]
        · rw [List.mem_append, hPmem]
          constructor
          · rintro (⟨j, hj, hv⟩ | hv)
            · exact ⟨j, by omega, hv⟩
            · exact ⟨idx, show m < m + 1 by omega, hv⟩
          · rintro ⟨j, hj, hv⟩
            by_cases hjm : j.1 < m
            · exact Or.inl ⟨j, hjm, hv⟩
            · have : j = idx := Fin.ext (by dsimp [idx]; omega)
              exact Or.inr (this ▸ hv)
  have hLQpos : 1 ≤ LQ.length := List.length_pos_of_ne_nil hLQne
  obtain ⟨L, _, hLnd, hLch, _, hLmem⟩ := hpref LQ.length hLQpos le_rfl
  refine hasHamiltonianPath_of_chain L hLnd hLch (fun v => (hLmem v).mpr ?_)
  by_cases hvK : v ∈ K
  · obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp (hLQcov (Sum.inl ⟨v, hvK⟩))
    exact ⟨⟨i, hi⟩, hi, (hblk_mem ⟨i, hi⟩ v).mpr (by rw [hLi])⟩
  · obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp (hLQcov (Sum.inr (H.connectedComponentMk ⟨v, hvK⟩)))
    exact ⟨⟨i, hi⟩, hi, (hblk_mem ⟨i, hi⟩ v).mpr (by
      rw [hLi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, rfl⟩)⟩

/-- **Instant `δ_j ≤ 1` Closure (`chordalStar_delta_le_one_complete`)**:
Every connected nested clique-star WOWII #199 graph where every component of `G - K` has size `≤ 2`
and every 2-vertex component `{u, v}` (with `N_K(v) ⊆ N_K(u)`) satisfies `|N_K(u) \ N_K(v)| ≤ 1`
lifts a Hamiltonian path of `cliqueQuotGraph G K` directly to `HasHamiltonianPath G`! -/
theorem chordalStar_delta_le_one_complete [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hNCS : IsNestedCliqueStar G K)
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    [DecidableEq (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hsize2 : ∀ c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent,
      (Finset.univ.filter (fun v : α =>
        ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)).card ≤ 2)
    (hdelta1 : ∀ (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent) (u v : α),
      u ≠ v →
      Finset.univ.filter (fun z : α =>
        ∃ hz : z ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨z, hz⟩ = c) = {u, v} →
      (∀ x ∈ K, G.Adj x v → G.Adj x u) →
      ((K.filter (G.Adj u)) \ (K.filter (G.Adj v))).card ≤ 1) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  by_cases hsep : 2 ≤ Fintype.card H.ConnectedComponent
  · have hhamQ := cliqueSeparator_quotient_traceable G hconn hκ K hNCS.1 hsep
    refine nucs_lift_split_hamPath hNCS hsize2 (cliqueQuotGraph G K)
      (fun x y hxy => hNCS.1 x.2 y.2 (fun h => hxy (Subtype.ext h)))
      (fun _ _ h => h) (fun c => ⟨?_, ?_⟩) hhamQ
    · intro u hu_eq x ⟨w, hwc, hxw⟩
      have hwmem : w.1 ∈ ({u} : Finset α) := by
        rw [← hu_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwc⟩
      exact (Finset.mem_singleton.mp hwmem) ▸ hxw
    · intro u v huv huv_eq hsub
      refine ⟨fun x ⟨w, hwc, hxw⟩ => ?_, fun x y hxy hx hy => ?_⟩
      · have hwmem : w.1 ∈ ({u, v} : Finset α) := by
          rw [← huv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwc⟩
        rcases Finset.mem_insert.mp hwmem with h | h
        · exact h ▸ hxw
        · exact hsub x.1 x.2 (Finset.mem_singleton.mp h ▸ hxw)
      · have hxu : G.Adj x.1 u := by
          obtain ⟨w, hwc, hxw⟩ := hx
          have hwmem : w.1 ∈ ({u, v} : Finset α) := by
            rw [← huv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwc⟩
          rcases Finset.mem_insert.mp hwmem with h | h
          · exact h ▸ hxw
          · exact hsub x.1 x.2 (Finset.mem_singleton.mp h ▸ hxw)
        have hyu : G.Adj y.1 u := by
          obtain ⟨w, hwc, hyw⟩ := hy
          have hwmem : w.1 ∈ ({u, v} : Finset α) := by
            rw [← huv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwc⟩
          rcases Finset.mem_insert.mp hwmem with h | h
          · exact h ▸ hyw
          · exact hsub y.1 y.2 (Finset.mem_singleton.mp h ▸ hyw)
        by_contra hnot; push Not at hnot
        have hsub2 : ({x.1, y.1} : Finset α) ⊆ (K.filter (G.Adj u)) \ (K.filter (G.Adj v)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨x.2, hxu.symm⟩,
              fun h => hnot.1 (Finset.mem_filter.mp h).2.symm⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨y.2, hyu.symm⟩,
              fun h => hnot.2 (Finset.mem_filter.mp h).2.symm⟩
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_pair (fun h => hxy (Subtype.ext h))] at hle
        have h1 := hdelta1 c u v huv huv_eq hsub
        omega
  · have hle1 : Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent ≤ 1 := by
      change ¬ 2 ≤ Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent at hsep; omega
    exact nucs_traceable_of_card_comp_le_one hconn hNCS.1 hNCS.2.1 hle1

end DeltaLeOne

end -- close public section for internal Sections 4–8

/-! ### Section 4a: General Linear-Forest Path Decomposition & Edge-Swap Utilities -/

section LinearForestUtils

open scoped Classical

private lemma nucs_reachable_of_walk_avoid_edge {V : Type*} {F H : SimpleGraph V} {e : Sym2 V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ e → F.Adj u v)
    {u v : V} (w : H.Walk u v) (havoid : e ∉ w.edges) :
    F.Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hne : s(x, y) ≠ e := fun h => havoid (by simp [h])
    have hav' : e ∉ w'.edges := fun h => havoid (by simp [h])
    exact (SimpleGraph.Adj.reachable (hsub x y hxy hne)).trans (ih hav')

private lemma nucs_reachable_split_of_mem_edges {V : Type*} {F H : SimpleGraph V} {a b : V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ s(a, b) → F.Adj u v)
    {u v : V} (w : H.Walk u v) (hnd : w.edges.Nodup) (hmem : s(a, b) ∈ w.edges) :
    (F.Reachable u a ∧ F.Reachable b v) ∨ (F.Reachable u b ∧ F.Reachable a v) := by
  induction w with
  | nil => simp at hmem
  | @cons x y z hxy w' ih =>
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with heq | hmem'
    · have hav : s(a, b) ∉ w'.edges := heq ▸ hnd.1
      have hr : F.Reachable y z := nucs_reachable_of_walk_avoid_edge hsub w' hav
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hr⟩
    · have hne : s(x, y) ≠ s(a, b) := fun h => hnd.1 (h ▸ hmem')
      have hxyF : F.Adj x y := hsub x y hxy hne
      rcases ih hnd.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(SimpleGraph.Adj.reachable hxyF).trans h1, h2⟩
      · exact Or.inr ⟨(SimpleGraph.Adj.reachable hxyF).trans h1, h2⟩

private lemma nucs_walk_lift_of_avoid_edge {V : Type*} {F H : SimpleGraph V} {e : Sym2 V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ e → F.Adj u v)
    {u v : V} (w : H.Walk u v) (havoid : e ∉ w.edges) :
    ∃ w₀ : F.Walk u v, w₀.support = w.support ∧ w₀.edges = w.edges := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y z hxy w' ih =>
    have hne : s(x, y) ≠ e := fun h => havoid (by simp [h])
    have hav' : e ∉ w'.edges := fun h => havoid (by simp [h])
    obtain ⟨w₀, hsupp, hedges⟩ := ih hav'
    exact ⟨Walk.cons (hsub x y hxy hne) w₀, by simp [hsupp], by simp [hedges]⟩

private lemma nucs_isAcyclic_of_add_bridge {V : Type*} {F H : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b : V} (hnr : ¬F.Reachable a b)
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ s(a, b) → F.Adj u v) :
    H.IsAcyclic := by
  intro x c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · rcases nucs_reachable_split_of_mem_edges hsub c hc.isTrail.edges_nodup hmem with
        ⟨hxa, hbx⟩ | ⟨hxb, hax⟩
    · exact hnr (hxa.symm.trans hbx.symm)
    · exact hnr (hax.trans hxb)
  · obtain ⟨c₀, hsupp, hedges⟩ := nucs_walk_lift_of_avoid_edge hsub c hmem
    have hc₀ : c₀.IsCycle := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Walk.isTrail_def, hedges]; exact hc.isTrail.edges_nodup
      · intro hnil
        have hlen : c.length = 0 := by
          have h1 : c.support.length = 1 := by rw [← hsupp, hnil]; rfl
          have h2 := c.length_support; omega
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hlen
      · rw [hsupp]; exact hc.support_nodup
    exact hacyc c₀ hc₀

private lemma nucs_isAcyclic_of_le {V : Type*} {F₁ F₂ : SimpleGraph V} (hle : F₁ ≤ F₂)
    (hacyc : F₂.IsAcyclic) : F₁.IsAcyclic := by
  intro x c hc
  let f : F₁ →g F₂ := SimpleGraph.Hom.ofLE hle
  have hmap_cyc : (c.map f).IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_map]
      exact List.Nodup.map (Sym2.map.injective (fun _ _ h => h)) hc.isTrail.edges_nodup
    · intro hnil
      have hlen : c.length = 0 := by
        have h1 : (c.map f).length = 0 := by rw [hnil]; rfl
        rwa [Walk.length_map] at h1
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    · rw [Walk.support_map]
      have hid : c.support.map f = c.support := by change c.support.map id = c.support; simp
      rw [hid]; exact hc.support_nodup
  exact hacyc (c.map f) hmap_cyc

private lemma nucs_not_closed_chain_of_isAcyclic {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {M : List V} (hM3 : 3 ≤ M.length) (hMnd : M.Nodup) (hMch : M.IsChain F.Adj)
    (hMcl : ∀ h : M ≠ [], F.Adj (M.getLast h) (M.head h)) : False := by
  have hMne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  let p := walkOfChain M hMne hMch
  have hp_supp : p.support = M := support_walkOfChain M hMne hMch
  let cyc : F.Walk (M.head hMne) (M.head hMne) := p.concat (hMcl hMne)
  have hcyc_supp : cyc.support = M ++ [M.head hMne] := by simp [cyc, Walk.support_concat, hp_supp]
  have hcyc_ne_nil : cyc ≠ Walk.nil := by
    intro hnil
    have h1 : cyc.support.length = 1 := by rw [hnil]; rfl
    rw [hcyc_supp, List.length_append, List.length_singleton] at h1; omega
  have hcyc_tail_perm : cyc.support.tail.Perm M := by
    rw [hcyc_supp]
    cases M with
    | nil => exact (hMne rfl).elim
    | cons a t => simp only [List.cons_append, List.tail_cons, List.head_cons]; exact List.perm_append_singleton a t
  have hcyc_isCycle : cyc.IsCycle := by
    refine ⟨⟨?_, hcyc_ne_nil⟩, hcyc_tail_perm.nodup_iff.mpr hMnd⟩
    have hp_path : p.IsPath := Walk.IsPath.mk' (hp_supp.symm ▸ hMnd)
    rw [Walk.isTrail_def]
    simp only [cyc, Walk.edges_concat, List.concat_eq_append, List.nodup_append,
      List.nodup_singleton, true_and]
    refine ⟨hp_path.isTrail.edges_nodup, fun e he e' he' => ?_⟩
    rw [List.mem_singleton.mp he']; intro heq; subst heq
    have hmem_zip : s(M.getLast hMne, M.head hMne) ∈
        p.support.zipWith (fun x y => s(x, y)) p.support.tail := by rwa [← Walk.edges_eq_zipWith_support]
    rw [hp_supp, List.mem_iff_getElem] at hmem_zip
    obtain ⟨j, hj, hj_eq⟩ := hmem_zip
    have hj_lt : j + 1 < M.length := by simp only [List.length_zipWith, List.length_tail] at hj; omega
    simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, Sym2.eq_iff] at hj_eq
    rcases hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (List.Nodup.getElem_inj_iff hMnd).mp h1; omega
    · have hi1 := (List.Nodup.getElem_inj_iff hMnd).mp h1
      have hi2 := (List.Nodup.getElem_inj_iff hMnd).mp h2; omega
  exact hacyc cyc hcyc_isCycle

private lemma nucs_linearForest_component_path {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) (hdeg2 : ∀ v : V, F.degree v ≤ 2) (v₀ : V) :
    ∃ L : List V, ∃ hne : L ≠ [],
      L.Nodup ∧ L.IsChain F.Adj ∧
      (∀ x, x ∈ L ↔ F.Reachable v₀ x) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
      F.degree (L.head hne) ≤ 1 ∧ F.degree (L.getLast hne) ≤ 1 := by
  let valid : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain F.Adj ∧ ∀ x ∈ L, F.Reachable v₀ x
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter valid
  have hS1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [v₀], rfl, List.cons_ne_nil _ _,
      List.nodup_singleton _, List.isChain_singleton _, fun x hx => by rw [List.mem_singleton.mp hx]⟩
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
  obtain ⟨nmax, hnmax_mem, hnmax_max⟩ := Finset.exists_max_image S id ⟨1, hS1⟩
  obtain ⟨L, hLlen, hLne, hLnd, hLch, hLreach⟩ := (Finset.mem_filter.mp hnmax_mem).2
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hLmax : ∀ L' : List V, L' ≠ [] → L'.Nodup → L'.IsChain F.Adj →
      (∀ x ∈ L', F.Reachable v₀ x) → L'.length ≤ L.length := by
    intro L' hne' hnd' hch' hr'
    have hle_card : L'.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd']; exact Finset.card_le_univ _
    have hmemS : L'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), L', rfl, hne', hnd', hch', hr'⟩
    have := hnmax_max L'.length hmemS; simpa [hLlen] using this
  have hclosed : ∀ x ∈ L, ∀ y : V, F.Adj x y → y ∈ L := by
    intro x hx y hxy
    by_contra hyL
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hyreach : F.Reachable v₀ y := (hLreach L[i] hx).trans (SimpleGraph.Adj.reachable hxy)
    by_cases hi0 : i = 0
    · subst hi0
      let L' := y :: L
      have hch' : L'.IsChain F.Adj := by
        cases hLeq : L with
        | nil => exact (hLne hLeq).elim
        | cons a t =>
          have ha : a = L[0] := by simp [hLeq]
          dsimp only [L']; rw [hLeq]
          exact List.isChain_cons_cons.mpr ⟨ha ▸ hxy.symm, hLeq ▸ hLch⟩
      have hle := hLmax L' (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨hyL, hLnd⟩) hch'
        (fun z hz => (List.mem_cons.mp hz).elim (· ▸ hyreach) (hLreach z))
      simp only [L', List.length_cons] at hle; omega
    · by_cases hilast : i + 1 = L.length
      · let L' := L ++ [y]
        have hch' : L'.IsChain F.Adj := by
          refine nucs_isChain_append hLch (List.isChain_singleton _) (fun _ _ => ?_)
          rw [List.getLast_eq_getElem, List.head_singleton]
          have heq : L.length - 1 = i := by omega
          simpa [heq] using hxy
        have hnd' : L'.Nodup := List.nodup_append.mpr ⟨hLnd, List.nodup_singleton y, fun a ha b hb hab =>
          hyL ((List.mem_singleton.mp hb ▸ hab) ▸ ha)⟩
        have hle := hLmax L' (by simp [L']) hnd' hch' (fun z hz =>
          (List.mem_append.mp hz).elim (hLreach z) (fun h => List.mem_singleton.mp h ▸ hyreach))
        simp only [L', List.length_append, List.length_singleton] at hle; omega
      · have h1 : F.Adj L[i - 1] L[i] := by
          have := List.isChain_iff_getElem.mp hLch (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have h2 : F.Adj L[i] L[i + 1] := List.isChain_iff_getElem.mp hLch i (by omega)
        have hne12 : L[i - 1] ≠ L[i + 1] := fun h => by have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        have hne1y : L[i - 1] ≠ y := fun h => hyL (h ▸ List.getElem_mem (by omega))
        have hne2y : L[i + 1] ≠ y := fun h => hyL (h ▸ List.getElem_mem (by omega))
        have hsub : ({L[i - 1], L[i + 1], y} : Finset V) ⊆ F.neighborFinset L[i] := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact h1.symm
          · exact h2
          · exact hxy
        have hcard3 : ({L[i - 1], L[i + 1], y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne1y]), Finset.card_pair hne2y]
        have hdeg3 : 3 ≤ F.degree L[i] := by
          rw [← F.card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
        have := hdeg2 L[i]; omega
  have hLmem_iff : ∀ x : V, x ∈ L ↔ F.Reachable v₀ x := by
    intro x; refine ⟨hLreach x, fun hrx => ?_⟩
    have hwalk_closed : ∀ {a b : V}, a ∈ L → F.Reachable a b → b ∈ L := by
      intro a b ha ⟨w⟩
      induction w with
      | nil => exact ha
      | @cons p q _ hpq _ ih => exact ih (hclosed p ha q hpq)
    exact hwalk_closed (List.head_mem hLne) ((hLreach _ (List.head_mem hLne)).symm.trans hrx)
  have hnochord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj
    constructor
    · intro hadj; by_contra hnot
      have hne_ij : i ≠ j := fun h => by subst h; exact F.loopless.irrefl _ hadj
      have hcontra_lt : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          a + 1 < b → F.Adj L[a] L[b] → False := by
        intro a b ha hb hlt hab
        let M := (L.drop a).take (b - a + 1)
        have hMlen : M.length = b - a + 1 := by simp only [M, List.length_take, List.length_drop]; omega
        have hMcl : ∀ h : M ≠ [], F.Adj (M.getLast h) (M.head h) := by
          intro h; rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          have hget : ∀ (t : ℕ) (ht : t < M.length), M[t] = L[a + t]'(by omega) := fun t _ => by
            simp only [M, List.getElem_take, List.getElem_drop]
          rw [hget (M.length - 1) (by omega), hget 0 (by omega)]
          have h1 : a + (M.length - 1) = b := by omega
          simpa [h1] using hab.symm
        exact nucs_not_closed_chain_of_isAcyclic hacyc (by rw [hMlen]; omega) hLnd.drop.take ((hLch.drop a).take (b - a + 1)) hMcl
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact hcontra_lt i j hi hj (by omega) hadj
      · exact hcontra_lt j i hj hi (by omega) hadj.symm
    · rintro (rfl | rfl)
      · exact List.isChain_iff_getElem.mp hLch i hj
      · exact (List.isChain_iff_getElem.mp hLch j hi).symm
  have hdeg_head : F.degree (L.head hLne) ≤ 1 := by
    rw [← F.card_neighborFinset_eq_degree, List.head_eq_getElem_zero]
    by_cases h1 : L.length = 1
    · have hemp : F.neighborFinset (L[0]'hLpos) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed _ (List.getElem_mem hLpos) y hadj)
        have := (hnochord 0 j hLpos hj).mp hadj; omega)
      simp [hemp]
    · have hsub : F.neighborFinset (L[0]'hLpos) ⊆ {L[1]'(by omega)} := fun y hy => by
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed _ (List.getElem_mem hLpos) y hadj)
        have h0j := (hnochord 0 j hLpos hj).mp hadj
        have hj1 : j = 1 := by omega
        subst hj1; exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hdeg_last : F.degree (L.getLast hLne) ≤ 1 := by
    rw [← F.card_neighborFinset_eq_degree, List.getLast_eq_getElem]
    have hlast_lt : L.length - 1 < L.length := by omega
    by_cases h1 : L.length = 1
    · have hemp : F.neighborFinset (L[L.length - 1]'hlast_lt) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => by
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed _ (List.getElem_mem hlast_lt) y hadj)
        have := (hnochord (L.length - 1) j hlast_lt hj).mp hadj; omega)
      simp [hemp]
    · have hsub : F.neighborFinset (L[L.length - 1]'hlast_lt) ⊆ {L[L.length - 2]'(by omega)} := fun y hy => by
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hclosed _ (List.getElem_mem hlast_lt) y hadj)
        have h0j := (hnochord (L.length - 1) j hlast_lt hj).mp hadj
        have hj1 : j = L.length - 2 := by omega
        subst hj1; exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (by simp)
  exact ⟨L, hLne, hLnd, hLch, hLmem_iff, hnochord, hdeg_head, hdeg_last⟩

private lemma nucs_linearForest_component_path_from_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) (hdeg2 : ∀ v : V, F.degree v ≤ 2)
    {v₀ : V} (hv₀ : F.degree v₀ ≤ 1) :
    ∃ L : List V, ∃ hne : L ≠ [],
      L.head hne = v₀ ∧ L.Nodup ∧ L.IsChain F.Adj ∧
      (∀ x, x ∈ L ↔ F.Reachable v₀ x) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
      F.degree (L.getLast hne) ≤ 1 := by
  obtain ⟨L, hne, hnd, hch, hmem, hnochord, hdh, hdl⟩ := nucs_linearForest_component_path F hacyc hdeg2 v₀
  obtain ⟨idx, hidx, hv₀eq⟩ := List.mem_iff_getElem.mp ((hmem v₀).mpr (SimpleGraph.Reachable.refl v₀))
  by_cases h0 : idx = 0
  · refine ⟨L, hne, ?_, hnd, hch, hmem, hnochord, hdl⟩
    rw [List.head_eq_getElem_zero]; simpa [h0] using hv₀eq
  · by_cases hlast : idx + 1 = L.length
    · let Rev := L.reverse
      have hRne : Rev ≠ [] := by simp [Rev, hne]
      have hRhead : Rev.head hRne = v₀ := by
        rw [List.head_reverse, List.getLast_eq_getElem]
        simpa [show L.length - 1 = idx by omega] using hv₀eq
      have hRch : Rev.IsChain F.Adj := by rw [List.isChain_reverse]; exact hch.imp (fun _ _ h => h.symm)
      have hRnochord : ∀ (i j : ℕ) (hi : i < Rev.length) (hj : j < Rev.length),
          F.Adj Rev[i] Rev[j] ↔ i + 1 = j ∨ j + 1 = i := by
        intro i j hi hj
        simp only [Rev, List.length_reverse] at hi hj
        simp only [Rev, List.getElem_reverse]
        rw [hnochord (L.length - 1 - i) (L.length - 1 - j) (by omega) (by omega)]; omega
      refine ⟨Rev, hRne, hRhead, List.nodup_reverse.mpr hnd, hRch,
        fun x => by simp [Rev, hmem x], hRnochord, ?_⟩
      rw [List.getLast_reverse hRne]; exact hdh
    · have h1 := (hnochord (idx - 1) idx (by omega) hidx).mpr (Or.inl (by omega))
      have h2 := (hnochord idx (idx + 1) hidx (by omega)).mpr (Or.inl rfl)
      have hne12 : L[idx - 1] ≠ L[idx + 1] := fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      have hsub : ({L[idx - 1], L[idx + 1]} : Finset V) ⊆ F.neighborFinset v₀ := fun z hz => by
        rw [SimpleGraph.mem_neighborFinset, ← hv₀eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1.symm
        · exact h2
      have hdeg2' : 2 ≤ F.degree v₀ := by
        rw [← F.card_neighborFinset_eq_degree, ← Finset.card_pair hne12]; exact Finset.card_le_card hsub
      omega

private lemma nucs_not_reachable_after_erase_path_edge {V : Type*} {F F' : SimpleGraph V}
    {L : List V} (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ ∀ y ∈ L, F.Reachable y x)
    (hnochord : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      F.Adj L[a] L[b] ↔ a + 1 = b ∨ b + 1 = a)
    {i : ℕ} (hi : i + 1 < L.length)
    (hF' : ∀ u v, F'.Adj u v → F.Adj u v ∧ s(u, v) ≠ s(L[i]'(by omega), L[i + 1]))
    {a : ℕ} (ha : a ≤ i) :
    ¬F'.Reachable (L[a]'(by omega)) L[i + 1] := by
  intro ⟨w⟩
  have hstay : ∀ {u v : V} (p : F'.Walk u v), u ∈ L.take (i + 1) → v ∈ L.take (i + 1) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx; apply ih
      have hxyF := (hF' x y hxy).1
      have hxy_ne := (hF' x y hxy).2
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
      have hj_le : j < i + 1 := by simp only [List.length_take] at hj; omega
      have hxj' : L[j]'(by omega) = x := by simpa [List.getElem_take] using hxj
      have hyL : y ∈ L := (hmem y).mpr (fun q hq =>
        ((hmem x).mp (List.mem_of_mem_take hx) q hq).trans (SimpleGraph.Adj.reachable hxyF))
      obtain ⟨r, hr, hry⟩ := List.mem_iff_getElem.mp hyL
      have hstep := (hnochord j r (by omega) hr).mp (hxj'.symm ▸ hry.symm ▸ hxyF)
      have hr_lt : r < i + 1 := by
        rcases hstep with rfl | rfl
        · by_cases hji : j = i
          · subst hji; exact (hxy_ne (by rw [← hxj', ← hry])).elim
          · omega
        · omega
      refine List.mem_iff_getElem.mpr ⟨r, by simp only [List.length_take]; omega, ?_⟩
      simpa [List.getElem_take] using hry
  have hstart : L[a]'(by omega) ∈ L.take (i + 1) :=
    List.mem_iff_getElem.mpr ⟨a, by simp only [List.length_take]; omega, by simp⟩
  obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp (hstay w hstart)
  have hr_lt : r < i + 1 := by simp only [List.length_take] at hr; omega
  have hreq' : L[r]'(by omega) = L[i + 1] := by simpa [List.getElem_take] using hreq
  have := (List.Nodup.getElem_inj_iff hnd).mp hreq'; omega

private lemma nucs_fromEdgeSet_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {E : Finset (Sym2 V)} (hE : E ⊆ B.edgeFinset) {u v : V} :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj u v ↔ s(u, v) ∈ E := by
  simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, ne_eq]
  exact ⟨And.left, fun hm => ⟨hm, (SimpleGraph.mem_edgeFinset.mp (hE hm)).ne⟩⟩

private lemma nucs_edgeSet_swap_degree {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {E : Finset (Sym2 V)} (hE : E ⊆ B.edgeFinset)
    {a b c : V} (hab : s(a, b) ∈ E) (hac_B : B.Adj a c) (hac_not : s(a, c) ∉ E) (hbc : b ≠ c) :
    let E' := insert s(a, c) (E.erase s(a, b))
    E' ⊆ B.edgeFinset ∧ E'.card = E.card ∧
      (SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))).degree a = (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).degree a ∧
      (SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))).degree b + 1 = (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).degree b ∧
      (SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))).degree c = (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).degree c + 1 ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c →
        (SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))).degree v = (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).degree v := by
  intro E'
  let F := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  let F' := SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))
  have hE'sub : E' ⊆ B.edgeFinset :=
    Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hac_B) ((Finset.erase_subset _ _).trans hE)
  have hnot_er : s(a, c) ∉ E.erase s(a, b) := fun h => hac_not (Finset.mem_of_mem_erase h)
  have hcard : E'.card = E.card := by
    rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hab]
    have : 1 ≤ E.card := Finset.card_pos.mpr ⟨s(a, b), hab⟩; omega
  have hab_adj : F.Adj a b := (nucs_fromEdgeSet_adj_iff hE).mpr hab
  have hab_ne : a ≠ b := hab_adj.ne
  have hac_ne : a ≠ c := hac_B.ne
  have hnb_a : F'.neighborFinset a = insert c ((F.neighborFinset a).erase b) := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      F', F, nucs_fromEdgeSet_adj_iff hE'sub, nucs_fromEdgeSet_adj_iff hE, E']
    constructor
    · rintro (h1 | ⟨hne, hvE⟩)
      · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
        · exact Or.inl rfl
        · exact (hac_ne h2).elim
      · exact Or.inr ⟨fun h => hne (by rw [h]), hvE⟩
    · rintro (rfl | ⟨hvb, hvE⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨fun h => ?_, hvE⟩
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvb h2
        · exact hab_ne h1
  have hnb_b : F'.neighborFinset b = (F.neighborFinset b).erase a := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_insert,
      F', F, nucs_fromEdgeSet_adj_iff hE'sub, nucs_fromEdgeSet_adj_iff hE, E']
    constructor
    · rintro (h1 | ⟨hne, hvE⟩)
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact (hab_ne h2.symm).elim
        · exact (hbc h2).elim
      · exact ⟨fun h => hne (by rw [h, Sym2.eq_swap]), hvE⟩
    · rintro ⟨hva, hvE⟩
      refine Or.inr ⟨fun h => ?_, hvE⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hab_ne h1.symm
      · exact hva h2
  have hnb_c : F'.neighborFinset c = insert a (F.neighborFinset c) := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      F', F, nucs_fromEdgeSet_adj_iff hE'sub, nucs_fromEdgeSet_adj_iff hE, E']
    constructor
    · rintro (h1 | ⟨_, hvE⟩)
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, rfl⟩
        · exact (hac_ne h2.symm).elim
        · exact Or.inl rfl
      · exact Or.inr hvE
    · rintro (rfl | hvE)
      · exact Or.inl Sym2.eq_swap
      · refine Or.inr ⟨fun h => ?_, hvE⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hac_ne h1.symm
        · exact hbc h1.symm
  have hda : F'.degree a = F.degree a := by
    rw [← F'.card_neighborFinset_eq_degree, hnb_a, ← F.card_neighborFinset_eq_degree]
    have hc_not : c ∉ (F.neighborFinset a).erase b := fun h =>
      hac_not ((nucs_fromEdgeSet_adj_iff hE).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase h)))
    have hb_in : b ∈ F.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hab_adj
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_erase_of_mem hb_in]
    have : 1 ≤ (F.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hb_in⟩; omega
  have hdb : F'.degree b + 1 = F.degree b := by
    rw [← F'.card_neighborFinset_eq_degree, hnb_b, ← F.card_neighborFinset_eq_degree]
    have ha_in : a ∈ F.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hab_adj.symm
    rw [Finset.card_erase_of_mem ha_in]
    have : 1 ≤ (F.neighborFinset b).card := Finset.card_pos.mpr ⟨a, ha_in⟩; omega
  have hdc : F'.degree c = F.degree c + 1 := by
    rw [← F'.card_neighborFinset_eq_degree, hnb_c, ← F.card_neighborFinset_eq_degree]
    have ha_not : a ∉ F.neighborFinset c := fun h =>
      hac_not ((nucs_fromEdgeSet_adj_iff hE).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp h).symm)
    rw [Finset.card_insert_of_notMem ha_not]
  have hother : ∀ v, v ≠ a → v ≠ b → v ≠ c → F'.degree v = F.degree v := by
    intro v hva hvb hvc
    rw [← F'.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, F', F, nucs_fromEdgeSet_adj_iff hE'sub,
      nucs_fromEdgeSet_adj_iff hE, E', Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h1 | ⟨_, hz⟩)
      · rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact (hva h2).elim
        · exact (hvc h2).elim
      · exact hz
    · intro hz; refine Or.inr ⟨fun h => ?_, hz⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hva h1
      · exact hvb h1
  exact ⟨hE'sub, hcard, hda, hdb, hdc, hother⟩

end LinearForestUtils

/-! ### Section 4: Reduced Nested Clique-Star Form & Exact Induced-Tree Bounds -/

section ReducedForm

open scoped Classical

/-- A vertex-minimal counterexample to `nestedCliqueStar_wow199_complete` after applying `κ ≤ 3`,
`|J| ≤ 1`, `K₂`-reduction (`chordalStar_K2_reduction_step`), and Case A collapse
(`chordalStar_caseA_collapse`). -/
private structure ReducedNCS (α : Type*) [Fintype α] [DecidableEq α] where
  G : SimpleGraph α
  K : Finset α
  hNT : Nontrivial α
  hconn : G.Connected
  hNCS : IsNestedCliqueStar G K
  hk_ge : 4 ≤ vertexConnectivity G
  htree : largestInducedTreeSize G ≤ vertexConnectivity G + 2
  hsize2 : ∀ c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent,
    (Finset.univ.filter (fun v : α =>
      ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)).card ≤ 2
  hstrictK2 : ∀ (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent) (u v : α),
    u ≠ v →
    Finset.univ.filter (fun z : α =>
      ∃ hz : z ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨z, hz⟩ = c) = {u, v} →
    (∀ x ∈ K, G.Adj x v → G.Adj x u) →
    (K.filter (G.Adj v)).card < vertexConnectivity G
  hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent
  hnoHam : ¬HasHamiltonianPath G
  hmin : ∀ (S : Finset α) (K' : Finset ↥(S : Set α)),
    2 ≤ S.card → S.card < Fintype.card α →
    (G.induce (S : Set α)).Connected →
    largestInducedTreeSize (G.induce (S : Set α)) - 2 ≤ vertexConnectivity (G.induce (S : Set α)) →
    IsNestedCliqueStar (G.induce (S : Set α)) K' →
    HasHamiltonianPath (G.induce (S : Set α))

namespace ReducedNCS

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev H (R : ReducedNCS α) : SimpleGraph ↥((R.K : Set α)ᶜ) :=
  R.G.induce ((R.K : Set α)ᶜ)

private abbrev J (R : ReducedNCS α) : Type _ :=
  R.H.ConnectedComponent

private noncomputable local instance (R : ReducedNCS α) : Fintype R.J := Fintype.ofFinite _

private noncomputable abbrev k (R : ReducedNCS α) : ℕ := vertexConnectivity R.G
private abbrev m (R : ReducedNCS α) : ℕ := R.K.card
private noncomputable abbrev n (R : ReducedNCS α) : ℕ := Fintype.card R.J

/-- Indicator for `x ∈ S △ y ∈ S`. -/
private def symmInd (S : Finset α) (x y : α) : ℕ :=
  if (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) then 1 else 0

/-- Cross-term `a_S * (|R| - b_S) + (|A| - a_S) * b_S` between disjoint finsets `A_K, R_K`. -/
private def crossVal (S A_K R_K : Finset α) : ℕ :=
  (S ∩ A_K).card * (R_K.card - (S ∩ R_K).card) + (A_K.card - (S ∩ A_K).card) * (S ∩ R_K).card

omit [Fintype α] in
private lemma sum_symmInd_eq_crossVal (S A_K R_K : Finset α) :
    ∑ x ∈ A_K, ∑ y ∈ R_K, symmInd S x y = crossVal S A_K R_K := by
  have hcomp_R : (R_K.filter (fun y => y ∉ S)).card = R_K.card - (S ∩ R_K).card := by
    have h1 : (R_K.filter (fun y => y ∈ S)).card + (R_K.filter (fun y => y ∉ S)).card = R_K.card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ y ∈ R_K, ((if y ∈ S then 1 else 0) + (if y ∉ S then 1 else 0))
          = ∑ _y ∈ R_K, 1 := Finset.sum_congr rfl (fun y _ => by by_cases h : y ∈ S <;> simp [h])
        _ = R_K.card := by simp
    have h2 : R_K.filter (fun y => y ∈ S) = S ∩ R_K := by ext y; simp [and_comm]
    rw [h2] at h1; omega
  have hcomp_A : (A_K.filter (fun x => x ∉ S)).card = A_K.card - (S ∩ A_K).card := by
    have h1 : (A_K.filter (fun x => x ∈ S)).card + (A_K.filter (fun x => x ∉ S)).card = A_K.card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ x ∈ A_K, ((if x ∈ S then 1 else 0) + (if x ∉ S then 1 else 0))
          = ∑ _x ∈ A_K, 1 := Finset.sum_congr rfl (fun x _ => by by_cases h : x ∈ S <;> simp [h])
        _ = A_K.card := by simp
    have h2 : A_K.filter (fun x => x ∈ S) = S ∩ A_K := by ext x; simp [and_comm]
    rw [h2] at h1; omega
  have h1 : ∑ x ∈ A_K, ∑ y ∈ R_K, symmInd S x y =
      ∑ x ∈ A_K, (if x ∈ S then (R_K.filter (fun y => y ∉ S)).card else (R_K.filter (fun y => y ∈ S)).card) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, Finset.card_filter]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ S <;> simp [symmInd, hx, hy]
    · simp only [hx, ↓reduceIte, Finset.card_filter]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ S <;> simp [symmInd, hx, hy]
  rw [h1, ← Finset.sum_filter_add_sum_filter_not A_K (fun x => x ∈ S)]
  have hL : ∑ x ∈ A_K.filter (fun x => x ∈ S),
      (if x ∈ S then (R_K.filter (fun y => y ∉ S)).card else (R_K.filter (fun y => y ∈ S)).card) =
      (S ∩ A_K).card * (R_K.card - (S ∩ R_K).card) := by
    have hcon : ∑ x ∈ A_K.filter (fun x => x ∈ S),
        (if x ∈ S then (R_K.filter (fun y => y ∉ S)).card else (R_K.filter (fun y => y ∈ S)).card) =
        ∑ _x ∈ A_K.filter (fun x => x ∈ S), (R_K.filter (fun y => y ∉ S)).card :=
      Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
    rw [hcon, Finset.sum_const, smul_eq_mul, hcomp_R]
    congr 2; ext x; simp [and_comm]
  have hR : ∑ x ∈ A_K.filter (fun x => x ∉ S),
      (if x ∈ S then (R_K.filter (fun y => y ∉ S)).card else (R_K.filter (fun y => y ∈ S)).card) =
      (A_K.card - (S ∩ A_K).card) * (S ∩ R_K).card := by
    have hcon : ∑ x ∈ A_K.filter (fun x => x ∉ S),
        (if x ∈ S then (R_K.filter (fun y => y ∉ S)).card else (R_K.filter (fun y => y ∈ S)).card) =
        ∑ _x ∈ A_K.filter (fun x => x ∉ S), (R_K.filter (fun y => y ∈ S)).card :=
      Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
    rw [hcon, Finset.sum_const, smul_eq_mul, hcomp_A]
    congr 2; ext y; simp [and_comm]
  rw [hL, hR]; rfl

variable (R : ReducedNCS α)
include R

private noncomputable def comp (j : R.J) : Finset α :=
  Finset.univ.filter (fun v => ∃ hv : v ∉ R.K, R.H.connectedComponentMk ⟨v, hv⟩ = j)

private def isK2 (j : R.J) : Prop := (R.comp j).card = 2

private lemma comp_card_pos (j : R.J) : 1 ≤ (R.comp j).card := by
  obtain ⟨u, hu⟩ := Quot.exists_rep j
  exact Finset.card_pos.mpr ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩

private lemma comp_card_le_two (j : R.J) : (R.comp j).card ≤ 2 := R.hsize2 j

private lemma comp_card_eq_one_or_two (j : R.J) : (R.comp j).card = 1 ∨ (R.comp j).card = 2 := by
  have h1 := R.comp_card_pos j; have h2 := R.comp_card_le_two j; omega

private lemma exists_repUV (j : R.J) :
    ∃ u v : α, R.comp j = {u, v} ∧ (R.isK2 j ↔ u ≠ v) ∧
      (∀ x ∈ R.K, R.G.Adj x v → R.G.Adj x u) := by
  rcases R.comp_card_eq_one_or_two j with hc1 | hc2
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
    refine ⟨u, u, by rw [hu_eq, Finset.pair_eq_singleton], ?_, fun _ _ h => h⟩
    simp [isK2, hc1]
  · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨_, haK, hac⟩ := Finset.mem_filter.mp (hab_eq.symm ▸ Finset.mem_insert_self a {b})
    obtain ⟨_, hbK, hbc⟩ := Finset.mem_filter.mp (hab_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hreach : R.H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
      SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
    rcases R.hNCS.2.2 ⟨a, haK⟩ ⟨b, hbK⟩ hreach with h1 | h2
    · exact ⟨b, a, by rw [hab_eq, Finset.pair_comm], by simp [isK2, hc2, hab.symm], h1⟩
    · exact ⟨a, b, hab_eq, by simp [isK2, hc2, hab], h2⟩

private noncomputable def repU (j : R.J) : α := (R.exists_repUV j).choose
private noncomputable def repV (j : R.J) : α := (R.exists_repUV j).choose_spec.choose

private lemma comp_eq_pair (j : R.J) : R.comp j = {R.repU j, R.repV j} :=
  (R.exists_repUV j).choose_spec.choose_spec.1

private lemma isK2_iff_ne (j : R.J) : R.isK2 j ↔ R.repU j ≠ R.repV j :=
  (R.exists_repUV j).choose_spec.choose_spec.2.1

private lemma repV_sub_repU (j : R.J) : ∀ x ∈ R.K, R.G.Adj x (R.repV j) → R.G.Adj x (R.repU j) :=
  (R.exists_repUV j).choose_spec.choose_spec.2.2

private lemma repU_mem_comp (j : R.J) : R.repU j ∈ R.comp j := by rw [R.comp_eq_pair]; simp
private lemma repV_mem_comp (j : R.J) : R.repV j ∈ R.comp j := by rw [R.comp_eq_pair]; simp

private lemma repU_not_mem_K (j : R.J) : R.repU j ∉ R.K :=
  (Finset.mem_filter.mp (R.repU_mem_comp j)).2.choose

private lemma repV_not_mem_K (j : R.J) : R.repV j ∉ R.K :=
  (Finset.mem_filter.mp (R.repV_mem_comp j)).2.choose

private lemma repU_comp (j : R.J) : R.H.connectedComponentMk ⟨R.repU j, R.repU_not_mem_K j⟩ = j :=
  (Finset.mem_filter.mp (R.repU_mem_comp j)).2.choose_spec

private lemma repV_comp (j : R.J) : R.H.connectedComponentMk ⟨R.repV j, R.repV_not_mem_K j⟩ = j :=
  (Finset.mem_filter.mp (R.repV_mem_comp j)).2.choose_spec

private lemma repU_adj_repV (j : R.J) (h : R.isK2 j) : R.G.Adj (R.repU j) (R.repV j) := by
  have hne : R.repU j ≠ R.repV j := (R.isK2_iff_ne j).mp h
  have hreach : R.H.Reachable ⟨R.repU j, R.repU_not_mem_K j⟩ ⟨R.repV j, R.repV_not_mem_K j⟩ :=
    SimpleGraph.ConnectedComponent.exact ((R.repU_comp j).trans (R.repV_comp j).symm)
  exact R.hNCS.2.1 ⟨R.repU j, R.repU_not_mem_K j⟩ ⟨R.repV j, R.repV_not_mem_K j⟩ hreach
    (fun heq => hne (congrArg Subtype.val heq))

private lemma repV_eq_repU_of_not_isK2 (j : R.J) (h : ¬R.isK2 j) : R.repV j = R.repU j := by
  have := mt (R.isK2_iff_ne j).mpr h
  push Not at this; exact this.symm

private lemma comp_disjoint {j₁ j₂ : R.J} (h : j₁ ≠ j₂) : Disjoint (R.comp j₁) (R.comp j₂) := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  obtain ⟨_, hzK, h1⟩ := Finset.mem_filter.mp hz1
  obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hz2
  exact h (h1.symm.trans h2)

private lemma not_adj_of_diff_comp {j₁ j₂ : R.J} (h : j₁ ≠ j₂) {a b : α}
    (ha : a ∈ R.comp j₁) (hb : b ∈ R.comp j₂) : ¬R.G.Adj a b := by
  intro hadj
  obtain ⟨_, haK, ha1⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hbK, hb2⟩ := Finset.mem_filter.mp hb
  exact h (ha1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show R.H.Adj ⟨a, haK⟩ ⟨b, hbK⟩ from hadj))).trans hb2))

private lemma mem_comp_of_not_mem_K {v : α} (hv : v ∉ R.K) :
    v ∈ R.comp (R.H.connectedComponentMk ⟨v, hv⟩) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩

private lemma adj_comp_mem_K_or_same {j : R.J} {a b : α} (ha : a ∈ R.comp j) (hab : R.G.Adj a b) :
    b ∈ R.K ∨ b ∈ R.comp j := by
  by_cases hbK : b ∈ R.K
  · exact Or.inl hbK
  · right
    obtain ⟨_, haK, ha1⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbK, by
      rw [← ha1, SimpleGraph.ConnectedComponent.eq]
      exact (SimpleGraph.Adj.reachable (show R.H.Adj ⟨a, haK⟩ ⟨b, hbK⟩ from hab)).symm⟩

private noncomputable def B (j : R.J) : Finset α := R.K.filter (R.G.Adj (R.repU j))
private noncomputable def A (j : R.J) : Finset α := R.K.filter (R.G.Adj (R.repV j))
private noncomputable def C (j : R.J) : Finset α := R.B j \ R.A j

private lemma B_subset_K (j : R.J) : R.B j ⊆ R.K := Finset.filter_subset _ _
private lemma A_subset_B (j : R.J) : R.A j ⊆ R.B j := fun x hx =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
    (R.repV_sub_repU j x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.symm).symm⟩
private lemma C_subset_B (j : R.J) : R.C j ⊆ R.B j := Finset.sdiff_subset
private lemma C_subset_K (j : R.J) : R.C j ⊆ R.K := (R.C_subset_B j).trans (R.B_subset_K j)
private lemma A_subset_K (j : R.J) : R.A j ⊆ R.K := (R.A_subset_B j).trans (R.B_subset_K j)

private lemma C_eq_empty_of_not_isK2 (j : R.J) (h : ¬R.isK2 j) : R.C j = ∅ := by
  simp only [C, A, B, R.repV_eq_repU_of_not_isK2 j h, Finset.sdiff_self]

private lemma isK2_of_mem_C {j : R.J} {x : α} (hx : x ∈ R.C j) : R.isK2 j := by
  by_contra h; rw [R.C_eq_empty_of_not_isK2 j h] at hx; exact Finset.notMem_empty x hx

private lemma k_ge_four : 4 ≤ R.k := R.hk_ge
private lemma tree_le_k_add_two : largestInducedTreeSize R.G ≤ R.k + 2 := R.htree

private lemma n_ge_two : 2 ≤ R.n := by
  simpa [n, Nat.card_eq_fintype_card] using R.hsep

private lemma exists_other_comp (j : R.J) : ∃ j' : R.J, j' ≠ j := by
  have hlt : 1 < (Finset.univ : Finset R.J).card := by
    rw [Finset.card_univ]; have := R.n_ge_two; dsimp only [n] at this; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hlt
  exact if h : a = j then ⟨b, fun hb => hab (h.trans hb.symm)⟩ else ⟨a, h⟩

private lemma k_le_card_B (j : R.J) : R.k ≤ (R.B j).card := by
  have : Nontrivial α := R.hNT
  obtain ⟨j', hj'⟩ := R.exists_other_comp j
  have huNotB : R.repU j ∉ R.B j := fun h => R.repU_not_mem_K j (R.B_subset_K j h)
  have hu'NotB : R.repU j' ∉ R.B j := fun h => R.repU_not_mem_K j' (R.B_subset_K j h)
  refine vertexConnectivity_le_of_not_connected_compl (fun hc => ?_)
  obtain ⟨p⟩ := hc.preconnected ⟨R.repU j, huNotB⟩ ⟨R.repU j', hu'NotB⟩
  have haux : ∀ {a b : ↥((R.B j : Set α)ᶜ)} (w : (R.G.induce ((R.B j : Set α)ᶜ)).Walk a b),
      a.1 ∈ R.comp j → b.1 ∈ R.comp j := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons p₁ p₂ q hadj _ ih =>
      intro hp₁
      have hp₂_or := R.adj_comp_mem_K_or_same hp₁ hadj
      rcases hp₂_or with hp₂K | hp₂comp
      · exfalso; apply p₂.2
        have hcomp_eq : p₁.1 = R.repU j ∨ p₁.1 = R.repV j := by
          simpa [R.comp_eq_pair] using hp₁
        have hadjG : R.G.Adj p₁.1 p₂.1 := hadj
        refine Finset.mem_filter.mpr ⟨hp₂K, ?_⟩
        rcases hcomp_eq with h1 | h1
        · exact h1 ▸ hadjG
        · exact (R.repV_sub_repU j p₂.1 hp₂K (h1 ▸ hadjG).symm).symm
      · exact ih hp₂comp
  have hmem := haux p (R.repU_mem_comp j)
  exact Finset.disjoint_left.mp (R.comp_disjoint hj') (R.repU_mem_comp j') hmem

private lemma card_A_eq_of_isK2 (j : R.J) (h : R.isK2 j) : (R.A j).card = R.k - 1 := by
  have : Nontrivial α := R.hNT
  have hlt : (R.A j).card < R.k :=
    R.hstrictK2 j (R.repU j) (R.repV j) ((R.isK2_iff_ne j).mp h) (R.comp_eq_pair j) (R.repV_sub_repU j)
  have hge : R.k ≤ (R.A j).card + 1 := by
    let S : Finset α := insert (R.repU j) (R.A j)
    have hScard : S.card = (R.A j).card + 1 :=
      Finset.card_insert_of_notMem (fun hm => R.repU_not_mem_K j (R.A_subset_K j hm))
    obtain ⟨j', hj'⟩ := R.exists_other_comp j
    have hvNotS : R.repV j ∉ S := fun hm => by
      rcases Finset.mem_insert.mp hm with h1 | h1
      · exact (R.isK2_iff_ne j).mp h h1.symm
      · exact R.repV_not_mem_K j (R.A_subset_K j h1)
    have hu'NotS : R.repU j' ∉ S := fun hm => by
      rcases Finset.mem_insert.mp hm with h1 | h1
      · exact Finset.disjoint_left.mp (R.comp_disjoint hj') (R.repU_mem_comp j') (h1 ▸ R.repU_mem_comp j)
      · exact R.repU_not_mem_K j' (R.A_subset_K j h1)
    have hle : R.k ≤ S.card := vertexConnectivity_le_of_not_connected_compl (fun hc => by
      obtain ⟨p⟩ := hc.preconnected ⟨R.repV j, hvNotS⟩ ⟨R.repU j', hu'NotS⟩
      have hne_vu' : R.repV j ≠ R.repU j' := fun h =>
        Finset.disjoint_left.mp (R.comp_disjoint hj') (R.repU_mem_comp j') (h ▸ R.repV_mem_comp j)
      have hno : ∀ {a b : ↥((S : Set α)ᶜ)}, (R.G.induce ((S : Set α)ᶜ)).Walk a b →
          a.1 = R.repV j → b.1 = R.repU j' → False := by
        intro a b w
        cases w with
        | nil => intro h1 h2; exact hne_vu' (h1.symm.trans h2)
        | @cons _ p₂ _ hadj _ =>
          intro h1 _
          apply p₂.2
          have hadjG : R.G.Adj (R.repV j) p₂.1 := h1 ▸ hadj
          rcases R.adj_comp_mem_K_or_same (R.repV_mem_comp j) hadjG with hp₂K | hp₂c
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp₂K, hadjG⟩)
          · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hp₂c
            rcases hp₂c with h2 | h2
            · exact h2 ▸ Finset.mem_insert_self _ _
            · exact (R.G.loopless.irrefl (R.repV j) (h2 ▸ hadjG)).elim
      exact hno p rfl rfl)
    omega
  omega

private lemma card_C_pos_of_isK2 (j : R.J) (h : R.isK2 j) : 1 ≤ (R.C j).card := by
  have h1 := R.k_le_card_B j
  have h2 := R.card_A_eq_of_isK2 j h
  have h3 : (R.C j).card = (R.B j).card - (R.A j).card := Finset.card_sdiff_of_subset (R.A_subset_B j)
  have h4 := R.k_ge_four
  omega

private lemma card_A_add_card_C (j : R.J) : (R.A j).card + (R.C j).card = (R.B j).card := by
  have h1 : (R.C j).card = (R.B j).card - (R.A j).card := Finset.card_sdiff_of_subset (R.A_subset_B j)
  have h2 : (R.A j).card ≤ (R.B j).card := Finset.card_le_card (R.A_subset_B j)
  omega

private lemma k_le_m : R.k ≤ R.m := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by have := R.n_ge_two; dsimp only [n] at this; omega : 0 < Fintype.card R.J)
  exact le_trans (R.k_le_card_B j) (Finset.card_le_card (R.B_subset_K j))

/-- Inserting a single leaf `w ∉ T` with a unique neighbor `p ∈ T` preserves `IsTree`. -/
private lemma isTree_insert_leaf {T : Finset α} {w p : α}
    (hT : (R.G.induce (T : Set α)).IsTree) (hpT : p ∈ T) (hwT : w ∉ T)
    (hwp : R.G.Adj p w) (huniq : ∀ z ∈ T, R.G.Adj w z → z = p) :
    (R.G.induce ((insert w T : Finset α) : Set α)).IsTree := by
  have h1 := isTree_induce_union_leaves (G := R.G) (T := T) (L := {w}) hT hpT
    (Finset.disjoint_singleton_left.mpr hwT)
    (fun u hu => (Finset.mem_singleton.mp hu) ▸ hwp)
    (fun u hu z hz huz => huniq z hz ((Finset.mem_singleton.mp hu) ▸ huz))
    (by intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim)
  have heq : T ∪ {w} = insert w T := by rw [Finset.union_comm, Finset.singleton_union]
  rwa [heq] at h1

/-- **Exact Spider Bound (`nucs_spider_bound`)**:
For every `x ∈ K`, `d_B(x) + d_C(x) ≤ k + 1`! -/
private lemma spider_bound {x : α} (hxK : x ∈ R.K) :
    (Finset.univ.filter (fun j : R.J => x ∈ R.B j)).card +
      (Finset.univ.filter (fun j : R.J => x ∈ R.C j)).card ≤ R.k + 1 := by
  -- Build induced tree inductively over `S : Finset R.J` starting from `T₀ = {x}`!
  have hbuild : ∀ S : Finset R.J, ∃ T : Finset α,
      x ∈ T ∧
      (∀ z ∈ T, z = x ∨ ∃ j ∈ S, z ∈ R.comp j) ∧
      (R.G.induce (T : Set α)).IsTree ∧
      T.card = 1 + (S.filter (fun j => x ∈ R.B j)).card + (S.filter (fun j => x ∈ R.C j)).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨{x}, Finset.mem_singleton_self x, fun z hz => Or.inl (Finset.mem_singleton.mp hz), ?_, by simp⟩
      have h1 := isTree_induce_of_chordless_chain (G := R.G) [x] (by simp) (by simp) (by simp)
        (by intro i j hi hj hij; simp at hi hj; omega)
      have heq : ([x].toFinset : Finset α) = {x} := by ext z; simp
      rwa [heq] at h1
    | @insert j S' hjS ih =>
      obtain ⟨T, hxT, hTsub, hTtree, hTcard⟩ := ih
      have hno_j : ∀ z ∈ T, z ∉ R.comp j := fun z hz hzcomp => by
        rcases hTsub z hz with rfl | ⟨j', hj', hzj'⟩
        · exact (Finset.mem_filter.mp hzcomp).2.choose hxK
        · exact Finset.disjoint_left.mp (R.comp_disjoint (j₁ := j') (j₂ := j) (fun h => hjS (h ▸ hj'))) hzj' hzcomp
      have hno_adj_other : ∀ w ∈ R.comp j, ∀ z ∈ T, R.G.Adj w z → z = x := by
        intro w hw z hz hwz
        rcases hTsub z hz with rfl | ⟨j', hj', hzj'⟩
        · rfl
        · exact (R.not_adj_of_diff_comp (j₁ := j') (j₂ := j) (fun h => hjS (h ▸ hj')) hzj' hw hwz.symm).elim
      by_cases hxB : x ∈ R.B j
      · have hxu : R.G.Adj x (R.repU j) := (Finset.mem_filter.mp hxB).2.symm
        have huNotT : R.repU j ∉ T := fun h => hno_j _ h (R.repU_mem_comp j)
        have hT1_tree : (R.G.induce ((insert (R.repU j) T : Finset α) : Set α)).IsTree :=
          R.isTree_insert_leaf hTtree hxT huNotT hxu (hno_adj_other _ (R.repU_mem_comp j))
        by_cases hxC : x ∈ R.C j
        · have hjK2 : R.isK2 j := R.isK2_of_mem_C hxC
          have hxNotA : x ∉ R.A j := (Finset.mem_sdiff.mp hxC).2
          have hxNotV : ¬R.G.Adj (R.repV j) x := fun h => hxNotA (Finset.mem_filter.mpr ⟨hxK, h⟩)
          have hvNotT1 : R.repV j ∉ insert (R.repU j) T := fun h => by
            rcases Finset.mem_insert.mp h with h1 | h1
            · exact (R.isK2_iff_ne j).mp hjK2 h1.symm
            · exact hno_j _ h1 (R.repV_mem_comp j)
          have hT2_tree := R.isTree_insert_leaf hT1_tree (Finset.mem_insert_self _ _) hvNotT1
            (R.repU_adj_repV j hjK2) (fun z hz hvz => by
              rcases Finset.mem_insert.mp hz with rfl | hzT
              · rfl
              · exact (hxNotV ((hno_adj_other _ (R.repV_mem_comp j) z hzT hvz) ▸ hvz)).elim)
          refine ⟨insert (R.repV j) (insert (R.repU j) T),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxT), fun z hz => ?_, hT2_tree, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | h1
            · exact Or.inr ⟨j, Finset.mem_insert_self _ _, R.repV_mem_comp j⟩
            · rcases Finset.mem_insert.mp h1 with rfl | hzT
              · exact Or.inr ⟨j, Finset.mem_insert_self _ _, R.repU_mem_comp j⟩
              · rcases hTsub z hzT with rfl | ⟨j', hj', hzj'⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', hzj'⟩
          · rw [Finset.card_insert_of_notMem hvNotT1, Finset.card_insert_of_notMem huNotT,
              Finset.filter_insert, Finset.filter_insert]
            simp only [hxB, hxC, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_filter.mp h).1),
              Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_filter.mp h).1)]
            omega
        · refine ⟨insert (R.repU j) T, Finset.mem_insert_of_mem hxT, fun z hz => ?_, hT1_tree, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | hzT
            · exact Or.inr ⟨j, Finset.mem_insert_self _ _, R.repU_mem_comp j⟩
            · rcases hTsub z hzT with rfl | ⟨j', hj', hzj'⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', hzj'⟩
          · rw [Finset.card_insert_of_notMem huNotT, Finset.filter_insert, Finset.filter_insert]
            simp only [hxB, hxC, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_filter.mp h).1)]
            omega
      · have hxNotC : x ∉ R.C j := fun h => hxB (R.C_subset_B j h)
        refine ⟨T, hxT, fun z hz => (hTsub z hz).elim Or.inl
            (fun ⟨j', hj', hzj'⟩ => Or.inr ⟨j', Finset.mem_insert_of_mem hj', hzj'⟩), hTtree, ?_⟩
        rw [Finset.filter_insert, Finset.filter_insert]
        simp only [hxB, hxNotC, ↓reduceIte]
        exact hTcard
  obtain ⟨T, _, _, hTtree, hTcard⟩ := hbuild Finset.univ
  have hle := card_le_largestInducedTreeSize hTtree
  have ht := R.tree_le_k_add_two
  omega

/-- **Exact Double-Star Truth-Table Bound (`nucs_doubleStar_bound`)**:
For any distinct `x, y ∈ K`: `∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y) ≤ R.k`! -/
private lemma doubleStar_bound {x y : α} (hxK : x ∈ R.K) (hyK : y ∈ R.K) (hxy : x ≠ y) :
    ∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y) ≤ R.k := by
  have hxy_adj : R.G.Adj x y := R.hNCS.1 hxK hyK hxy
  have hbuild : ∀ S : Finset R.J, ∃ T : Finset α,
      x ∈ T ∧ y ∈ T ∧
      (∀ z ∈ T, z = x ∨ z = y ∨ ∃ j ∈ S, z ∈ R.comp j) ∧
      (R.G.induce (T : Set α)).IsTree ∧
      T.card = 2 + ∑ j ∈ S, (symmInd (R.B j) x y + symmInd (R.C j) x y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨{x, y}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp h)),
        ?_, by rw [Finset.card_pair hxy]; simp⟩
      have h1 := isTree_induce_of_chordless_chain (G := R.G) [x, y] (by simp) (by simp [hxy])
        (by simp [hxy_adj]) (by intro i j hi hj hij; simp at hi hj; omega)
      have heq : ([x, y].toFinset : Finset α) = {x, y} := by ext z; simp
      rwa [heq] at h1
    | @insert j S' hjS ih =>
      obtain ⟨T, hxT, hyT, hTsub, hTtree, hTcard⟩ := ih
      have hno_j : ∀ z ∈ T, z ∉ R.comp j := fun z hz hzcomp => by
        rcases hTsub z hz with rfl | rfl | ⟨j', hj', hzj'⟩
        · exact (Finset.mem_filter.mp hzcomp).2.choose hxK
        · exact (Finset.mem_filter.mp hzcomp).2.choose hyK
        · exact Finset.disjoint_left.mp (R.comp_disjoint (j₁ := j') (j₂ := j) (fun h => hjS (h ▸ hj'))) hzj' hzcomp
      have hno_adj_T : ∀ w ∈ R.comp j, ∀ z ∈ T, R.G.Adj w z → z = x ∨ z = y := by
        intro w hw z hz hwz
        rcases hTsub z hz with rfl | rfl | ⟨j', hj', hzj'⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (R.not_adj_of_diff_comp (j₁ := j') (j₂ := j) (fun h => hjS (h ▸ hj')) hzj' hw hwz.symm).elim
      have hsub_ext : ∀ z ∈ T, z = x ∨ z = y ∨ ∃ j' ∈ insert j S', z ∈ R.comp j' :=
        fun z hz => (hTsub z hz).elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl)
          (fun ⟨j', hj', hzj'⟩ => Or.inr (Or.inr ⟨j', Finset.mem_insert_of_mem hj', hzj'⟩)))
      have huNotT : R.repU j ∉ T := fun h => hno_j _ h (R.repU_mem_comp j)
      have hvNotT : R.repV j ∉ T := fun h => hno_j _ h (R.repV_mem_comp j)
      -- Helper to attach 1 vertex `w ∈ R.comp j` to unique neighbor `p ∈ {x, y}`.
      have hattach1 : ∀ (w : α), w ∈ R.comp j → ∀ (p q : α), (p = x ∧ q = y ∨ p = y ∧ q = x) →
          R.G.Adj p w → ¬R.G.Adj w q →
          symmInd (R.B j) x y + symmInd (R.C j) x y = 1 →
          ∃ T' : Finset α, x ∈ T' ∧ y ∈ T' ∧
            (∀ z ∈ T', z = x ∨ z = y ∨ ∃ j' ∈ insert j S', z ∈ R.comp j') ∧
            (R.G.induce (T' : Set α)).IsTree ∧
            T'.card = 2 + ∑ j' ∈ insert j S', (symmInd (R.B j') x y + symmInd (R.C j') x y) := by
        intro w hw p q hpq hpw hnwq hval
        have hpT : p ∈ T := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hwNotT : w ∉ T := fun h => hno_j _ h hw
        have htree' := R.isTree_insert_leaf hTtree hpT hwNotT hpw (fun z hz hwz => by
          rcases hno_adj_T w hw z hz hwz with rfl | rfl <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hnwq hwz).elim
          · exact (hnwq hwz).elim
          · rfl)
        refine ⟨insert w T, Finset.mem_insert_of_mem hxT, Finset.mem_insert_of_mem hyT, fun z hz => ?_,
          htree', ?_⟩
        · rcases Finset.mem_insert.mp hz with rfl | hzT
          · exact Or.inr (Or.inr ⟨j, Finset.mem_insert_self _ _, hw⟩)
          · exact hsub_ext z hzT
        · rw [Finset.card_insert_of_notMem hwNotT, Finset.sum_insert hjS, hval]; omega
      -- Helper to attach 2 vertices `repU j` (to `p`) then `repV j` (to `repU j`).
      have hattach2 : ∀ (p q : α), (p = x ∧ q = y ∨ p = y ∧ q = x) →
          R.isK2 j → R.G.Adj p (R.repU j) → ¬R.G.Adj (R.repU j) q →
          ¬R.G.Adj (R.repV j) p → ¬R.G.Adj (R.repV j) q →
          symmInd (R.B j) x y + symmInd (R.C j) x y = 2 →
          ∃ T' : Finset α, x ∈ T' ∧ y ∈ T' ∧
            (∀ z ∈ T', z = x ∨ z = y ∨ ∃ j' ∈ insert j S', z ∈ R.comp j') ∧
            (R.G.induce (T' : Set α)).IsTree ∧
            T'.card = 2 + ∑ j' ∈ insert j S', (symmInd (R.B j') x y + symmInd (R.C j') x y) := by
        intro p q hpq hjK2 hpu hnuq hnvp hnvq hval
        have hpT : p ∈ T := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have htree1 := R.isTree_insert_leaf hTtree hpT huNotT hpu (fun z hz huz => by
          rcases hno_adj_T _ (R.repU_mem_comp j) z hz huz with rfl | rfl <;>
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hnuq huz).elim
          · exact (hnuq huz).elim
          · rfl)
        have hvNotT1 : R.repV j ∉ insert (R.repU j) T := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact (R.isK2_iff_ne j).mp hjK2 h1.symm
          · exact hvNotT h1
        have htree2 := R.isTree_insert_leaf htree1 (Finset.mem_insert_self _ _) hvNotT1
          (R.repU_adj_repV j hjK2) (fun z hz hvz => by
            rcases Finset.mem_insert.mp hz with rfl | hzT
            · rfl
            · rcases hno_adj_T _ (R.repV_mem_comp j) z hzT hvz with rfl | rfl <;>
                rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hnvp hvz).elim
              · exact (hnvq hvz).elim
              · exact (hnvq hvz).elim
              · exact (hnvp hvz).elim)
        refine ⟨insert (R.repV j) (insert (R.repU j) T),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxT),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyT), fun z hz => ?_, htree2, ?_⟩
        · rcases Finset.mem_insert.mp hz with rfl | h1
          · exact Or.inr (Or.inr ⟨j, Finset.mem_insert_self _ _, R.repV_mem_comp j⟩)
          · rcases Finset.mem_insert.mp h1 with rfl | hzT
            · exact Or.inr (Or.inr ⟨j, Finset.mem_insert_self _ _, R.repU_mem_comp j⟩)
            · exact hsub_ext z hzT
        · rw [Finset.card_insert_of_notMem hvNotT1, Finset.card_insert_of_notMem huNotT,
            Finset.sum_insert hjS, hval]; omega
      -- Now split on the 4-way truth table of `x ∈ B j, y ∈ B j, x ∈ C j, y ∈ C j`!
      by_cases hxB : x ∈ R.B j <;> by_cases hyB : y ∈ R.B j
      · by_cases hxC : x ∈ R.C j <;> by_cases hyC : y ∈ R.C j
        · refine ⟨T, hxT, hyT, hsub_ext, hTtree, ?_⟩
          rw [Finset.sum_insert hjS]; simp [symmInd, hxB, hyB, hxC, hyC, hTcard]
        · have hyA : y ∈ R.A j := by
            by_contra h; exact hyC (Finset.mem_sdiff.mpr ⟨hyB, h⟩)
          have hxNotA : x ∉ R.A j := (Finset.mem_sdiff.mp hxC).2
          exact hattach1 (R.repV j) (R.repV_mem_comp j) y x (Or.inr ⟨rfl, rfl⟩)
            (Finset.mem_filter.mp hyA).2.symm
            (fun h => hxNotA (Finset.mem_filter.mpr ⟨hxK, h⟩))
            (by simp [symmInd, hxB, hyB, hxC, hyC])
        · have hxA : x ∈ R.A j := by
            by_contra h; exact hxC (Finset.mem_sdiff.mpr ⟨hxB, h⟩)
          have hyNotA : y ∉ R.A j := (Finset.mem_sdiff.mp hyC).2
          exact hattach1 (R.repV j) (R.repV_mem_comp j) x y (Or.inl ⟨rfl, rfl⟩)
            (Finset.mem_filter.mp hxA).2.symm
            (fun h => hyNotA (Finset.mem_filter.mpr ⟨hyK, h⟩))
            (by simp [symmInd, hxB, hyB, hxC, hyC])
        · refine ⟨T, hxT, hyT, hsub_ext, hTtree, ?_⟩
          rw [Finset.sum_insert hjS]; simp [symmInd, hxB, hyB, hxC, hyC, hTcard]
      · have hyNotC : y ∉ R.C j := fun h => hyB (R.C_subset_B j h)
        have hyNotU : ¬R.G.Adj (R.repU j) y := fun h => hyB (Finset.mem_filter.mpr ⟨hyK, h⟩)
        have hyNotV : ¬R.G.Adj (R.repV j) y := fun h => hyB (R.A_subset_B j (Finset.mem_filter.mpr ⟨hyK, h⟩))
        by_cases hxC : x ∈ R.C j
        · have hxNotV : ¬R.G.Adj (R.repV j) x := fun h => (Finset.mem_sdiff.mp hxC).2 (Finset.mem_filter.mpr ⟨hxK, h⟩)
          exact hattach2 x y (Or.inl ⟨rfl, rfl⟩) (R.isK2_of_mem_C hxC)
            (Finset.mem_filter.mp hxB).2.symm hyNotU hxNotV hyNotV
            (by simp [symmInd, hxB, hyB, hxC, hyNotC])
        · exact hattach1 (R.repU j) (R.repU_mem_comp j) x y (Or.inl ⟨rfl, rfl⟩)
            (Finset.mem_filter.mp hxB).2.symm hyNotU
            (by simp [symmInd, hxB, hyB, hxC, hyNotC])
      · have hxNotC : x ∉ R.C j := fun h => hxB (R.C_subset_B j h)
        have hxNotU : ¬R.G.Adj (R.repU j) x := fun h => hxB (Finset.mem_filter.mpr ⟨hxK, h⟩)
        have hxNotV : ¬R.G.Adj (R.repV j) x := fun h => hxB (R.A_subset_B j (Finset.mem_filter.mpr ⟨hxK, h⟩))
        by_cases hyC : y ∈ R.C j
        · have hyNotV : ¬R.G.Adj (R.repV j) y := fun h => (Finset.mem_sdiff.mp hyC).2 (Finset.mem_filter.mpr ⟨hyK, h⟩)
          exact hattach2 y x (Or.inr ⟨rfl, rfl⟩) (R.isK2_of_mem_C hyC)
            (Finset.mem_filter.mp hyB).2.symm hxNotU hyNotV hxNotV
            (by simp [symmInd, hxB, hyB, hxNotC, hyC])
        · exact hattach1 (R.repU j) (R.repU_mem_comp j) y x (Or.inr ⟨rfl, rfl⟩)
            (Finset.mem_filter.mp hyB).2.symm hxNotU
            (by simp [symmInd, hxB, hyB, hxNotC, hyC])
      · have hxNotC : x ∉ R.C j := fun h => hxB (R.C_subset_B j h)
        have hyNotC : y ∉ R.C j := fun h => hyB (R.C_subset_B j h)
        refine ⟨T, hxT, hyT, hsub_ext, hTtree, ?_⟩
        rw [Finset.sum_insert hjS]; simp [symmInd, hxB, hyB, hxNotC, hyNotC, hTcard]
  obtain ⟨T, _, _, _, hTtree, hTcard⟩ := hbuild Finset.univ
  have hle := card_le_largestInducedTreeSize hTtree
  have ht := R.tree_le_k_add_two
  omega

/-- **Double-Counting Cross + Spider Sum Bound (`cross_phi_sum_le`)**:
For any disjoint `A_K, R_K ⊆ R.K` and weights `wA, wR : ℕ`:
`∑ j, (crossVal (B j) + crossVal (C j) + wA * (|B j ∩ A_K| + |C j ∩ A_K|) + wR * (|B j ∩ R_K| + |C j ∩ R_K|)) ≤ |A_K| * |R_K| * k + wA * |A_K| * (k + 1) + wR * |R_K| * (k + 1)`. -/
private lemma cross_phi_sum_le {A_K R_K : Finset α}
    (hAK : A_K ⊆ R.K) (hRK : R_K ⊆ R.K) (hdisj : Disjoint A_K R_K) (wA wR : ℕ) :
    ∑ j : R.J, (crossVal (R.B j) A_K R_K + crossVal (R.C j) A_K R_K +
        wA * ((R.B j ∩ A_K).card + (R.C j ∩ A_K).card) +
        wR * ((R.B j ∩ R_K).card + (R.C j ∩ R_K).card)) ≤
      A_K.card * R_K.card * R.k + wA * A_K.card * (R.k + 1) + wR * R_K.card * (R.k + 1) := by
  have hcross : ∑ j : R.J, (crossVal (R.B j) A_K R_K + crossVal (R.C j) A_K R_K) ≤
      A_K.card * R_K.card * R.k := by
    have heq : ∑ j : R.J, (crossVal (R.B j) A_K R_K + crossVal (R.C j) A_K R_K) =
        ∑ x ∈ A_K, ∑ y ∈ R_K, ∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y) := by
      have h1 : ∀ j : R.J, crossVal (R.B j) A_K R_K + crossVal (R.C j) A_K R_K =
          ∑ x ∈ A_K, ∑ y ∈ R_K, (symmInd (R.B j) x y + symmInd (R.C j) x y) := fun j => by
        rw [← sum_symmInd_eq_crossVal, ← sum_symmInd_eq_crossVal, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => (Finset.sum_add_distrib).symm)
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [heq]
    calc ∑ x ∈ A_K, ∑ y ∈ R_K, ∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y)
        ≤ ∑ _x ∈ A_K, ∑ _y ∈ R_K, R.k := Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy =>
            R.doubleStar_bound (hAK hx) (hRK hy) (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy))))
      _ = A_K.card * R_K.card * R.k := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  have hdeg_sum : ∀ S : Finset α, S ⊆ R.K →
      ∑ j : R.J, ((R.B j ∩ S).card + (R.C j ∩ S).card) ≤ S.card * (R.k + 1) := by
    intro S hSK
    have hswap : ∀ F : R.J → Finset α, ∑ j : R.J, (F j ∩ S).card =
        ∑ x ∈ S, (Finset.univ.filter (fun j : R.J => x ∈ F j)).card := by
      intro F
      have h1 : ∀ j : R.J, (F j ∩ S).card = ∑ x ∈ S, (if x ∈ F j then 1 else 0) := fun j => by
        rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
    rw [Finset.sum_add_distrib, hswap R.B, hswap R.C, ← Finset.sum_add_distrib]
    calc ∑ x ∈ S, ((Finset.univ.filter (fun j : R.J => x ∈ R.B j)).card +
            (Finset.univ.filter (fun j : R.J => x ∈ R.C j)).card)
        ≤ ∑ _x ∈ S, (R.k + 1) := Finset.sum_le_sum (fun x hx => R.spider_bound (hSK hx))
      _ = S.card * (R.k + 1) := by simp [Finset.sum_const, smul_eq_mul]
  have hA := Nat.mul_le_mul_left wA (hdeg_sum A_K hAK)
  have hR := Nat.mul_le_mul_left wR (hdeg_sum R_K hRK)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Nat.mul_assoc wA, Nat.mul_assoc wR]
  omega

/-- **Spider Sum Bound (`spider_sum_le`)**: `∑ j : R.J, (|B j| + |C j|) ≤ m * (k + 1)`. -/
private lemma spider_sum_le :
    ∑ j : R.J, ((R.B j).card + (R.C j).card) ≤ R.m * (R.k + 1) := by
  have h := R.cross_phi_sum_le (A_K := R.K) (R_K := ∅) (Finset.Subset.refl _)
    (Finset.empty_subset _) (Finset.disjoint_empty_right _) 1 0
  have heq : ∑ j : R.J, ((R.B j).card + (R.C j).card) =
      ∑ j : R.J, (crossVal (R.B j) R.K ∅ + crossVal (R.C j) R.K ∅ +
        1 * ((R.B j ∩ R.K).card + (R.C j ∩ R.K).card) +
        0 * ((R.B j ∩ ∅).card + (R.C j ∩ ∅).card)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [crossVal, Finset.inter_eq_left.mpr (R.B_subset_K j),
      Finset.inter_eq_left.mpr (R.C_subset_K j)]
  rw [heq]; simpa using h

/-- **Exact Plotkin Sum Bound (`plotkin_sum_le`)**:
`2 * ∑ j : R.J, (|B j| * (m - |B j|) + |C j| * (m - |C j|)) ≤ m * (m - 1) * k`! -/
private lemma plotkin_sum_le :
    2 * ∑ j : R.J, ((R.B j).card * (R.m - (R.B j).card) + (R.C j).card * (R.m - (R.C j).card)) ≤
      R.m * (R.m - 1) * R.k := by
  have hpair : ∀ S : Finset α, S ⊆ R.K →
      ∑ x ∈ R.K, ∑ y ∈ R.K, symmInd S x y = 2 * (S.card * (R.m - S.card)) := by
    intro S hSK
    rw [sum_symmInd_eq_crossVal S R.K R.K]
    simp only [crossVal, Finset.inter_eq_left.mpr hSK]
    ring
  have hLHS : 2 * ∑ j : R.J, ((R.B j).card * (R.m - (R.B j).card) + (R.C j).card * (R.m - (R.C j).card)) =
      ∑ x ∈ R.K, ∑ y ∈ R.K, ∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y) := by
    have h1 : ∀ j : R.J, 2 * ((R.B j).card * (R.m - (R.B j).card) + (R.C j).card * (R.m - (R.C j).card)) =
        ∑ x ∈ R.K, ∑ y ∈ R.K, (symmInd (R.B j) x y + symmInd (R.C j) x y) := fun j => by
      rw [Nat.mul_add, ← hpair (R.B j) (R.B_subset_K j), ← hpair (R.C j) (R.C_subset_K j),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => (Finset.sum_add_distrib).symm)
    rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  rw [hLHS]
  calc ∑ x ∈ R.K, ∑ y ∈ R.K, ∑ j : R.J, (symmInd (R.B j) x y + symmInd (R.C j) x y)
      ≤ ∑ x ∈ R.K, ∑ y ∈ R.K, (if x = y then 0 else R.k) := by
        refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
        by_cases hxy : x = y
        · subst hxy; simp [symmInd]
        · simp only [hxy, ↓reduceIte]; exact R.doubleStar_bound hx hy hxy
    _ = ∑ x ∈ R.K, (R.m - 1) * R.k := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [← Finset.add_sum_erase R.K _ hx]
        simp only [↓reduceIte, zero_add]
        have hcon : ∑ y ∈ R.K.erase x, (if x = y then 0 else R.k) = ∑ _y ∈ R.K.erase x, R.k :=
          Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1.symm])
        rw [hcon, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
    _ = R.m * (R.m - 1) * R.k := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

/-- **Basic Plotkin & Toughness Bounds (`plotkin_basic`)**:
`2 * n ≤ 2 * k + m + 1` and `n ≤ m + 1`. -/
private lemma plotkin_basic : 2 * R.n ≤ 2 * R.k + R.m + 1 ∧ R.n ≤ R.m + 1 := by
  have : Nontrivial α := R.hNT
  have hn_le : R.n ≤ R.m + 1 := by
    have h1 := (universal_toughness R.G R.hconn (by have := R.htree; omega) R.K).1
    simpa [Nat.card_eq_fintype_card] using h1
  have hplot : 2 * R.n ≤ 2 * R.k + R.m + 1 := by
    have hk4 := R.k_ge_four
    have hkm_le := R.k_le_m
    have hkm : 0 < R.k * R.m := Nat.mul_pos (by omega) (by omega)
    have hquad : ∀ j : R.J, R.k * R.m ≤ (R.B j).card * (R.m - (R.B j).card) + R.k * (R.B j).card := by
      intro j
      have h1 : R.k ≤ (R.B j).card := R.k_le_card_B j
      have h2 : (R.B j).card ≤ R.m := Finset.card_le_card (R.B_subset_K j)
      have h3 : R.k * (R.m - (R.B j).card) ≤ (R.B j).card * (R.m - (R.B j).card) :=
        Nat.mul_le_mul_right _ h1
      have h4 : R.k * (R.m - (R.B j).card) + R.k * (R.B j).card = R.k * R.m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h2]
      omega
    have hsum_q : R.n * (R.k * R.m) ≤
        (∑ j : R.J, (R.B j).card * (R.m - (R.B j).card)) + R.k * ∑ j : R.J, (R.B j).card := by
      calc R.n * (R.k * R.m) = ∑ _j : R.J, R.k * R.m := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j : R.J, ((R.B j).card * (R.m - (R.B j).card) + R.k * (R.B j).card) :=
            Finset.sum_le_sum (fun j _ => hquad j)
        _ = (∑ j : R.J, (R.B j).card * (R.m - (R.B j).card)) + R.k * ∑ j : R.J, (R.B j).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB_le : ∑ j : R.J, (R.B j).card ≤ R.m * (R.k + 1) :=
      le_trans (Finset.sum_le_sum (fun j _ => Nat.le_add_right _ _)) R.spider_sum_le
    have hP_le : 2 * ∑ j : R.J, (R.B j).card * (R.m - (R.B j).card) ≤ R.m * (R.m - 1) * R.k :=
      le_trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun j _ => Nat.le_add_right _ _))) R.plotkin_sum_le
    have hmul : 2 * R.n * (R.k * R.m) ≤ (2 * R.k + R.m + 1) * (R.k * R.m) := by
      have hm1 : 1 ≤ R.m := by omega
      have h1 : 2 * (R.n * (R.k * R.m)) ≤ 2 * (∑ j : R.J, (R.B j).card * (R.m - (R.B j).card)) +
          2 * R.k * (R.m * (R.k + 1)) := by
        have := Nat.mul_le_mul_left 2 hsum_q
        have := Nat.mul_le_mul_left (2 * R.k) hB_le
        nlinarith
      have h2 : R.m * (R.m - 1) * R.k + 2 * R.k * (R.m * (R.k + 1)) = (2 * R.k + R.m + 1) * (R.k * R.m) := by
        have hm_sub : R.m * (R.m - 1) + R.m = R.m * R.m := by
          calc R.m * (R.m - 1) + R.m = R.m * (R.m - 1 + 1) := by ring
            _ = R.m * R.m := by rw [Nat.sub_add_cancel hm1]
        nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul hkm
  exact ⟨hplot, hn_le⟩

/-! ### Section 5: Split Subgraph `G*`, `Φ(z)`-Minimizer, Dense-Clique (`m < 2k`) & Balanced (`n ≥ m`) Closure -/

/-- Choice of one `C_j`-vertex per `K₂`-component, producing the split subgraph `B*(z)_j = A_j ∪ {z j}`
(for `j ∈ J₂`) or `B_j` (for `j ∈ J₁`). -/
private def IsValidZ (z : R.J → ↥R.K) : Prop :=
  ∀ j : R.J, R.isK2 j → (z j).1 ∈ R.C j

private noncomputable def Bstar (z : R.J → ↥R.K) (j : R.J) : Finset α :=
  if R.isK2 j then insert (z j).1 (R.A j) else R.B j

private noncomputable def degBstar (z : R.J → ↥R.K) (x : α) : ℕ :=
  (Finset.univ.filter (fun j : R.J => x ∈ R.Bstar z j)).card

private lemma exists_validZ : ∃ z : R.J → ↥R.K, R.IsValidZ z := by
  have hm_pos : 0 < R.K.card := by
    have h1 : R.k ≤ R.K.card := R.k_le_m
    have h2 := R.k_ge_four; omega
  obtain ⟨k0, hk0K⟩ := Finset.card_pos.mp hm_pos
  refine ⟨fun j => if h : R.isK2 j then
      let hne := Finset.card_pos.mp (by have := R.card_C_pos_of_isK2 j h; omega : 0 < (R.C j).card)
      ⟨hne.choose, R.C_subset_K j hne.choose_spec⟩
    else ⟨k0, hk0K⟩, fun j h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact (Finset.card_pos.mp (by have := R.card_C_pos_of_isK2 j h; omega : 0 < (R.C j).card)).choose_spec

private lemma Bstar_subset_B {z : R.J → ↥R.K} (hz : R.IsValidZ z) (j : R.J) :
    R.Bstar z j ⊆ R.B j := by
  dsimp only [Bstar]
  by_cases h : R.isK2 j
  · simp only [h, ↓reduceIte]
    exact Finset.insert_subset (R.C_subset_B j (hz j h)) (R.A_subset_B j)
  · simp only [h, ↓reduceIte]; exact Finset.Subset.refl _

private lemma Bstar_subset_K {z : R.J → ↥R.K} (hz : R.IsValidZ z) (j : R.J) :
    R.Bstar z j ⊆ R.K := (R.Bstar_subset_B hz j).trans (R.B_subset_K j)

private lemma card_Bstar_eq_k_of_isK2 {z : R.J → ↥R.K} (hz : R.IsValidZ z) {j : R.J} (h : R.isK2 j) :
    (R.Bstar z j).card = R.k := by
  simp only [Bstar, h, ↓reduceIte]
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp (hz j h)).2, R.card_A_eq_of_isK2 j h]
  have := R.k_ge_four; omega

private lemma k_le_card_Bstar {z : R.J → ↥R.K} (hz : R.IsValidZ z) (j : R.J) :
    R.k ≤ (R.Bstar z j).card := by
  by_cases h : R.isK2 j
  · rw [R.card_Bstar_eq_k_of_isK2 hz h]
  · simp only [Bstar, h, ↓reduceIte]; exact R.k_le_card_B j

private lemma degBstar_le_k_add_one {z : R.J → ↥R.K} (hz : R.IsValidZ z) {x : α} (hxK : x ∈ R.K) :
    R.degBstar z x ≤ R.k + 1 := by
  have hsub : Finset.univ.filter (fun j : R.J => x ∈ R.Bstar z j) ⊆
      Finset.univ.filter (fun j : R.J => x ∈ R.B j) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.Bstar_subset_B hz j (Finset.mem_filter.mp hj).2⟩
  have h1 : R.degBstar z x ≤ (Finset.univ.filter (fun j : R.J => x ∈ R.B j)).card :=
    Finset.card_le_card hsub
  have h2 := R.spider_bound hxK
  omega

private lemma sum_degBstar_eq {z : R.J → ↥R.K} (hz : R.IsValidZ z) :
    ∑ x ∈ R.K, R.degBstar z x = ∑ j : R.J, (R.Bstar z j).card := by
  have h1 : ∀ x ∈ R.K, R.degBstar z x = ∑ j : R.J, (if x ∈ R.Bstar z j then 1 else 0) :=
    fun x _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.card_filter]
  congr 1; ext x
  exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨R.Bstar_subset_K hz j hx, hx⟩⟩

/-- Split subgraph `G*(z)` on `↥R.K ⊕ R.J` where `j` is adjacent to `B*(z)_j`. -/
private noncomputable def splitSubgraph (z : R.J → ↥R.K) : SimpleGraph (↥R.K ⊕ R.J) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => x ≠ y
    | Sum.inl x, Sum.inr j => x.1 ∈ R.Bstar z j
    | Sum.inr j, Sum.inl x => x.1 ∈ R.Bstar z j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h => by cases a <;> simp at h⟩

private noncomputable def Ks : Finset (↥R.K ⊕ R.J) := Finset.univ.image Sum.inl
private noncomputable def Is : Finset (↥R.K ⊕ R.J) := Finset.univ.image Sum.inr

private lemma card_Ks : R.Ks.card = R.m := by
  rw [Ks, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_coe]

private lemma card_Is : R.Is.card = R.n := by
  rw [Is, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]

private lemma splitSubgraph_isSplit (z : R.J → ↥R.K) :
    IsSplitGraph (R.splitSubgraph z) R.Ks R.Is where
  disjoint := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv2
    exact Sum.inr_ne_inl h
  union_eq := by
    ext v; simp only [Ks, Is, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    cases v with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  clique := by
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact fun h => hab (congrArg Sum.inl h)
  indep := by
    intro a ha b hb _
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact id

/-- Every valid split subgraph `G*(z)` is non-traceable (any Hamiltonian path lifts to `R.G`!). -/
private lemma splitSubgraph_not_ham {z : R.J → ↥R.K} (hz : R.IsValidZ z) :
    ¬HasHamiltonianPath (R.splitSubgraph z) := by
  intro hham
  have : Nonempty α := R.hNT.to_nonempty
  apply R.hnoHam
  refine nucs_lift_split_hamPath R.hNCS R.hsize2 (R.splitSubgraph z)
    (fun x y hxy => R.hNCS.1 x.2 y.2 (fun h => hxy (Subtype.ext h)))
    (fun _ _ h => h) (fun j => ⟨?_, ?_⟩) hham
  · intro u hu_eq x hx
    have hnotK2 : ¬R.isK2 j := by
      change (R.comp j).card ≠ 2
      have : R.comp j = {u} := hu_eq
      rw [this, Finset.card_singleton]; omega
    have hrepU : R.repU j = u := by
      have hm := R.repU_mem_comp j
      have hcomp_eq : R.comp j = {u} := hu_eq
      rw [hcomp_eq, Finset.mem_singleton] at hm; exact hm
    have hxB : x.1 ∈ R.B j := by simpa [splitSubgraph, Bstar, hnotK2] using hx
    exact hrepU ▸ (Finset.mem_filter.mp hxB).2.symm
  · intro u v huv huv_eq hsub
    have hK2 : R.isK2 j := by
      change (R.comp j).card = 2
      have : R.comp j = {u, v} := huv_eq
      rw [this, Finset.card_pair huv]
    have hpair : ({u, v} : Finset α) = {R.repU j, R.repV j} := by
      have h1 : R.comp j = {u, v} := huv_eq
      rw [← h1, R.comp_eq_pair]
    -- Since `|N_K(repV j)| = k - 1 < k ≤ |N_K(repU j)|` and `N_K(v) ⊆ N_K(u)`, we MUST have `u = repU j` and `v = repV j`!
    have huv_id : u = R.repU j ∧ v = R.repV j := by
      have hu_mem : u ∈ ({R.repU j, R.repV j} : Finset α) := hpair ▸ Finset.mem_insert_self u {v}
      have hv_mem : v ∈ ({R.repU j, R.repV j} : Finset α) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      rcases Finset.mem_insert.mp hu_mem with hu1 | hu2
      · rcases Finset.mem_insert.mp hv_mem with hv1 | hv2
        · exact (huv (hu1.trans hv1.symm)).elim
        · exact ⟨hu1, Finset.mem_singleton.mp hv2⟩
      · have huV : u = R.repV j := Finset.mem_singleton.mp hu2
        have hvU : v = R.repU j := by
          rcases Finset.mem_insert.mp hv_mem with hv1 | hv2
          · exact hv1
          · exact (huv (huV.trans (Finset.mem_singleton.mp hv2).symm)).elim
        exfalso
        have hsub' : R.B j ⊆ R.A j := fun x hx =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
            (huV ▸ hsub x (Finset.mem_filter.mp hx).1 (hvU ▸ (Finset.mem_filter.mp hx).2.symm)).symm⟩
        have hle := Finset.card_le_card hsub'
        have h1 := R.k_le_card_B j
        have h2 := R.card_A_eq_of_isK2 j hK2
        have h4 := R.k_ge_four
        omega
    refine ⟨fun x hx => ?_, fun x y hxy hx hy => ?_⟩
    · have hxB : x.1 ∈ R.B j := R.Bstar_subset_B hz j hx
      exact huv_id.1.symm ▸ (Finset.mem_filter.mp hxB).2.symm
    · have hxBstar : x.1 ∈ insert (z j).1 (R.A j) := by simpa [splitSubgraph, Bstar, hK2] using hx
      have hyBstar : y.1 ∈ insert (z j).1 (R.A j) := by simpa [splitSubgraph, Bstar, hK2] using hy
      rcases Finset.mem_insert.mp hxBstar with hxZ | hxA
      · rcases Finset.mem_insert.mp hyBstar with hyZ | hyA
        · exact (hxy (Subtype.ext (hxZ.trans hyZ.symm))).elim
        · exact Or.inr (huv_id.2.symm ▸ (Finset.mem_filter.mp hyA).2.symm)
      · exact Or.inl (huv_id.2.symm ▸ (Finset.mem_filter.mp hxA).2.symm)

/-- Potential `Φ(z) = ∑_{x ∈ K} d_{B*(z)}(x)^2` for selecting a maximally balanced split subgraph. -/
private noncomputable def phiPot (z : R.J → ↥R.K) : ℕ :=
  ∑ x ∈ R.K, R.degBstar z x * R.degBstar z x

private lemma exists_phiMinZ :
    ∃ z0 : R.J → ↥R.K, R.IsValidZ z0 ∧ ∀ z : R.J → ↥R.K, R.IsValidZ z → R.phiPot z0 ≤ R.phiPot z := by
  let S : Finset (R.J → ↥R.K) := Finset.univ.filter R.IsValidZ
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := R.exists_validZ
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨z0, hz0S, hmin⟩ := Finset.exists_min_image S R.phiPot hSne
  exact ⟨z0, (Finset.mem_filter.mp hz0S).2, fun z hz => hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩

/-- **Key `Φ(z)`-Minimizer Zero-Degree Lemma**:
If `z0` minimizes `Φ(z)` and `degBstar z0 x0 = 0`, then EVERY `y ∈ K \ {x0}` has `degBstar z0 y ≤ k`! -/
private lemma phiMin_zero_deg_bound {z0 : R.J → ↥R.K} (hz0 : R.IsValidZ z0)
    (hmin : ∀ z : R.J → ↥R.K, R.IsValidZ z → R.phiPot z0 ≤ R.phiPot z)
    {x0 y : α} (hx0K : x0 ∈ R.K) (hyK : y ∈ R.K) (hne : y ≠ x0)
    (h0 : R.degBstar z0 x0 = 0) :
    R.degBstar z0 y ≤ R.k := by
  by_contra hgt
  have hdy_ge2 : 2 ≤ R.degBstar z0 y := by have := R.k_ge_four; omega
  have hx0_not_Bstar : ∀ j : R.J, x0 ∉ R.Bstar z0 j := fun j hm => by
    have hpos : 0 < R.degBstar z0 x0 := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    omega
  -- For EVERY `j` with `y ∈ Bstar z0 j`, `symmInd (B j) y x0 + symmInd (C j) y x0 ≥ 1`!
  have hcontrib : ∀ j : R.J, y ∈ R.Bstar z0 j → 1 ≤ symmInd (R.B j) y x0 + symmInd (R.C j) y x0 := by
    intro j hyBs
    have hyB : y ∈ R.B j := R.Bstar_subset_B hz0 j hyBs
    by_cases hx0B : x0 ∈ R.B j
    · -- Since `x0 ∈ B j` and `x0 ∉ Bstar z0 j`, `j` MUST be `K₂`, `x0 ∈ C j`, and `x0 ≠ (z0 j).1`!
      have hjK2 : R.isK2 j := by
        by_contra hnot
        exact hx0_not_Bstar j (by simpa [Bstar, hnot] using hx0B)
      have hx0NotA : x0 ∉ R.A j := fun hA =>
        hx0_not_Bstar j (by simp only [Bstar, hjK2, ↓reduceIte]; exact Finset.mem_insert_of_mem hA)
      have hx0C : x0 ∈ R.C j := Finset.mem_sdiff.mpr ⟨hx0B, hx0NotA⟩
      by_cases hyA : y ∈ R.A j
      · have hyNotC : y ∉ R.C j := fun h => (Finset.mem_sdiff.mp h).2 hyA
        simp [symmInd, hyB, hx0B, hyNotC, hx0C]
      · -- `y ∉ A j` and `y ∈ Bstar z0 j = insert (z0 j).1 (A j)` forces `(z0 j).1 = y`!
        have hz0j : (z0 j).1 = y := by
          simp only [Bstar, hjK2, ↓reduceIte, Finset.mem_insert] at hyBs
          exact (hyBs.resolve_right hyA).symm
        -- Flip `z0 j ↦ ⟨x0, hx0K⟩` and show `Φ(z1) < Φ(z0)`!
        let z1 : R.J → ↥R.K := Function.update z0 j ⟨x0, hx0K⟩
        have hz1 : R.IsValidZ z1 := by
          intro j' hj'
          by_cases heq : j' = j
          · subst heq; simpa [z1] using hx0C
          · simpa [z1, heq] using hz0 j' hj'
        have hBstar_other : ∀ j' : R.J, j' ≠ j → R.Bstar z1 j' = R.Bstar z0 j' := fun j' hne' => by
          simp [Bstar, z1, hne']
        have hdeg_other : ∀ w ∈ R.K, w ≠ y → w ≠ x0 → R.degBstar z1 w = R.degBstar z0 w := by
          intro w _ hwy hwx0
          dsimp only [degBstar]; congr 1; ext j'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases heq : j' = j
          · subst heq
            simp only [Bstar, hjK2, ↓reduceIte, Finset.mem_insert, z1, Function.update_self, hz0j]
            simp [hwy, hwx0]
          · rw [hBstar_other j' heq]
        have hdeg_x0 : R.degBstar z1 x0 = 1 := by
          have heq : Finset.univ.filter (fun j' : R.J => x0 ∈ R.Bstar z1 j') = {j} := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hmem
              by_contra hne'
              rw [hBstar_other j' hne'] at hmem
              exact hx0_not_Bstar j' hmem
            · rintro rfl; simp [Bstar, hjK2, z1]
          simp [degBstar, heq]
        have hdeg_y : R.degBstar z1 y = R.degBstar z0 y - 1 := by
          have heq : Finset.univ.filter (fun j' : R.J => y ∈ R.Bstar z1 j') =
              (Finset.univ.filter (fun j' : R.J => y ∈ R.Bstar z0 j')).erase j := by
            ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hne' : j' = j
            · subst hne'
              simp only [ne_eq, not_true_eq_false, false_and, iff_false]
              simp [Bstar, hjK2, z1, hne, hyA]
            · simp [hne', hBstar_other j' hne']
          change (Finset.univ.filter (fun j' : R.J => y ∈ R.Bstar z1 j')).card =
            (Finset.univ.filter (fun j' : R.J => y ∈ R.Bstar z0 j')).card - 1
          rw [heq]
          exact Finset.card_erase_of_mem (s := Finset.univ.filter (fun j' : R.J => y ∈ R.Bstar z0 j'))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyBs⟩)
        have hphi_lt : R.phiPot z1 < R.phiPot z0 := by
          have hsub : ({y, x0} : Finset α) ⊆ R.K := Finset.insert_subset hyK (Finset.singleton_subset_iff.mpr hx0K)
          have hsplit0 : R.phiPot z0 =
              R.degBstar z0 y * R.degBstar z0 y + R.degBstar z0 x0 * R.degBstar z0 x0 +
              ∑ w ∈ R.K \ {y, x0}, R.degBstar z0 w * R.degBstar z0 w := by
            dsimp only [phiPot]
            conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
            rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hne]
          have hsplit1 : R.phiPot z1 =
              R.degBstar z1 y * R.degBstar z1 y + R.degBstar z1 x0 * R.degBstar z1 x0 +
              ∑ w ∈ R.K \ {y, x0}, R.degBstar z1 w * R.degBstar z1 w := by
            dsimp only [phiPot]
            conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
            rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_pair hne]
          have hrest : ∑ w ∈ R.K \ {y, x0}, R.degBstar z1 w * R.degBstar z1 w =
              ∑ w ∈ R.K \ {y, x0}, R.degBstar z0 w * R.degBstar z0 w := by
            refine Finset.sum_congr rfl (fun w hw => ?_)
            obtain ⟨hwK, hwNot⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwNot
            rw [hdeg_other w hwK hwNot.1 hwNot.2]
          rw [hsplit0, hsplit1, hrest, h0, hdeg_x0, hdeg_y]
          set d := R.degBstar z0 y
          have hsq : (d - 1) * (d - 1) + 1 < d * d := by
            have : (d - 1) + 1 = d := by omega
            nlinarith
          omega
        have := hmin z1 hz1
        omega
    · simp [symmInd, hyB, hx0B]
  have hle : R.degBstar z0 y ≤ ∑ j : R.J, (symmInd (R.B j) y x0 + symmInd (R.C j) y x0) := by
    calc R.degBstar z0 y
        = ∑ _j ∈ Finset.univ.filter (fun j : R.J => y ∈ R.Bstar z0 j), 1 := by simp [degBstar]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : R.J => y ∈ R.Bstar z0 j),
            (symmInd (R.B j) y x0 + symmInd (R.C j) y x0) :=
          Finset.sum_le_sum (fun j hj => hcontrib j (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j : R.J, (symmInd (R.B j) y x0 + symmInd (R.C j) y x0) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hds := R.doubleStar_bound hyK hx0K hne
  omega

/-- Shared Bondy–Chvátal violation extractor for any valid split subgraph `G*(z)`:
since `G*(z)` is non-traceable and `n ≤ m + 1`, there exist `r, q < m + 1` with `r + q ≤ m + 1`,
`k + 1 ≤ q`, `m + 1 - q ≤ |K_{degBstar + (m + 1 - n) ≤ r}|`, and if `n = m` and `∃ j0, |Bstar z j0| = m`
then `2 ≤ r`! -/
private lemma exists_chvatal_violation {z : R.J → ↥R.K} (hz : R.IsValidZ z) :
    let qDummy := R.m + 1 - R.n
    ∃ r q : ℕ, r < R.m + 1 ∧ q < R.m + 1 ∧ r + q ≤ R.m + 1 ∧
      R.k + 1 ≤ q ∧
      R.m + 1 - q ≤ (R.K.filter (fun x => R.degBstar z x + qDummy ≤ r)).card ∧
      (R.n = R.m → (∃ j0 : R.J, (R.Bstar z j0).card = R.m) → 2 ≤ r) ∧
      (R.n = R.m → 1 ≤ r) := by
  have hS := R.splitSubgraph_isSplit z
  have hnoham := R.splitSubgraph_not_ham hz
  have hts : R.n ≤ R.m + 1 := R.plotkin_basic.2
  have hm_ge : 4 ≤ R.m := le_trans R.k_ge_four R.k_le_m
  set s := R.m
  set t := R.n
  set M := s + 1
  set qDummy := M - t
  have hKs_card : R.Ks.card = s := R.card_Ks
  have hIs_card : R.Is.card = t := R.card_Is
  have hne_type : Nonempty (↥R.K ⊕ R.J) := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by have := R.n_ge_two; dsimp only [n] at this; omega : 0 < Fintype.card R.J)
    exact ⟨Sum.inr j⟩
  let X := ↥R.Ks ⊕ Unit
  let Y := ↥R.Is ⊕ Fin (R.Ks.card + 1 - R.Is.card)
  let Bp : X → Y → Prop := fun x y => match x, y with
    | Sum.inl kx, Sum.inl iy => (R.splitSubgraph z).Adj kx.1 iy.1
    | _, _ => True
  have hXcard : Fintype.card X = M := by simp [X, M, Fintype.card_sum, Fintype.card_coe, hKs_card]
  have hYcard : Fintype.card Y = M := by
    simp [Y, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hKs_card, hIs_card]; omega
  have hnotBip : ¬HasBipHamCycle (R.Ks.card + 1) Bp := fun ⟨f, g, hcyc⟩ =>
    hnoham (split_hasHamiltonianPath_of_padded_bipHamCycle hS (by omega) ⟨f, g, fun i =>
      ⟨by have h1 := (hcyc i).1; dsimp only [Bp] at h1; cases hx : f i <;> cases hy : g i <;> simp_all,
       by have h2 := (hcyc i).2; dsimp only [Bp] at h2; cases hx : f (finNext i) <;> cases hy : g i <;> simp_all⟩⟩)
  have hnotBipM : ¬HasBipHamCycle M Bp := by rwa [hKs_card] at hnotBip
  -- Compute degrees in `Bp`.
  have hdegX_dummy : ∀ u : Unit, (Finset.univ.filter (fun y : Y => Bp (Sum.inr u) y)).card = M := fun u => by
    have : Finset.univ.filter (fun y : Y => Bp (Sum.inr u) y) = Finset.univ := by ext y; simp [Bp]
    rw [this, Finset.card_univ, hYcard]
  have hdegY_dummy : ∀ d : Fin (R.Ks.card + 1 - R.Is.card),
      (Finset.univ.filter (fun x : X => Bp x (Sum.inr d))).card = M := fun d => by
    have : Finset.univ.filter (fun x : X => Bp x (Sum.inr d)) = Finset.univ := by
      ext x; cases x <;> simp [Bp]
    rw [this, Finset.card_univ, hXcard]
  have hdegX_real : ∀ kx : ↥R.K,
      (Finset.univ.filter (fun y : Y => Bp (Sum.inl ⟨Sum.inl kx, Finset.mem_image.mpr ⟨kx, Finset.mem_univ _, rfl⟩⟩) y)).card =
        R.degBstar z kx.1 + qDummy := by
    intro kx
    let fL : Finset Y := (Finset.univ.filter (fun j : R.J => kx.1 ∈ R.Bstar z j)).image
      (fun j => Sum.inl ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    let fR : Finset Y := (Finset.univ : Finset (Fin (R.Ks.card + 1 - R.Is.card))).image Sum.inr
    have heq : Finset.univ.filter (fun y : Y =>
        Bp (Sum.inl ⟨Sum.inl kx, Finset.mem_image.mpr ⟨kx, Finset.mem_univ _, rfl⟩⟩) y) = fL ∪ fR := by
      ext y; cases y with
      | inr d => simp [fL, fR, Bp]
      | inl iy =>
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp iy.2
        simp only [fL, fR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hB
          left
          refine ⟨j, ?_, congrArg Sum.inl (Subtype.ext hj)⟩
          have hiy : iy.1 = Sum.inr j := hj.symm
          simpa [Bp, splitSubgraph, hiy] using hB
        · rintro (⟨j', hj'B, hjeq⟩ | ⟨_, hbad⟩)
          · have hsub : (⟨Sum.inr j', _⟩ : ↥R.Is) = iy := Sum.inl.inj hjeq
            have hj'eq : j' = j := Sum.inr.inj ((congrArg Subtype.val hsub).trans hj.symm)
            have hiy : iy.1 = Sum.inr j := hj.symm
            simpa [Bp, splitSubgraph, hiy, hj'eq] using hj'B
          · exact (Sum.inr_ne_inl hbad).elim
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]; intro y h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact Sum.inr_ne_inl h
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj h))),
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin, hKs_card, hIs_card]
    rfl
  have hdegY_real : ∀ j : R.J,
      (Finset.univ.filter (fun x : X => Bp x (Sum.inl ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩))).card =
        (R.Bstar z j).card + 1 := by
    intro j
    let fL : Finset X := (Finset.univ.filter (fun kx : ↥R.K => kx.1 ∈ R.Bstar z j)).image
      (fun kx => Sum.inl ⟨Sum.inl kx, Finset.mem_image.mpr ⟨kx, Finset.mem_univ _, rfl⟩⟩)
    let fR : Finset X := {Sum.inr ()}
    have heq : Finset.univ.filter (fun x : X =>
        Bp x (Sum.inl ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)) = fL ∪ fR := by
      ext x; cases x with
      | inr u => cases u; simp [fL, fR, Bp]
      | inl kx =>
        obtain ⟨x0, _, hx0⟩ := Finset.mem_image.mp kx.2
        simp only [fL, fR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_singleton]
        constructor
        · intro hB
          left
          refine ⟨x0, ?_, congrArg Sum.inl (Subtype.ext hx0)⟩
          have hkx : kx.1 = Sum.inl x0 := hx0.symm
          simpa [Bp, splitSubgraph, hkx] using hB
        · rintro (⟨x1, hx1B, hx1eq⟩ | hbad)
          · have hsub : (⟨Sum.inl x1, _⟩ : ↥R.Ks) = kx := Sum.inl.inj hx1eq
            have hkx : kx.1 = Sum.inl x1 := (congrArg Subtype.val hsub).symm
            simpa [Bp, splitSubgraph, hkx] using hx1B
          · exact (Sum.inl_ne_inr hbad).elim
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      exact Sum.inl_ne_inr (Finset.mem_singleton.mp h2)
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj h))),
      Finset.card_singleton]
    congr 1
    refine Finset.card_bij (fun kx _ => kx.1)
      (fun kx hkx => (Finset.mem_filter.mp hkx).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, R.Bstar_subset_K hz j hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  -- Negate `bipartite_chvatal_hamiltonian`!
  have hviol : ¬∀ r q : ℕ, r < M → q < M → r + q ≤ M →
      ¬(M - q ≤ (Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y : Y => Bp x y)).card ≤ r)).card ∧
        M - r ≤ (Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => Bp x y)).card ≤ q)).card) :=
    fun h => hnotBipM (bipartite_chvatal_hamiltonian (by omega) hXcard hYcard Bp h)
  push Not at hviol
  obtain ⟨r, q, hr, hq, hrq, hXcnt, hYcnt⟩ := hviol
  -- `q ≥ k + 1` because `Y_{≤ q}` is nonempty and dummies have degree `M > q`!
  have hq_ge : R.k + 1 ≤ q := by
    obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : Y =>
      (Finset.univ.filter (fun x : X => Bp x y)).card ≤ q)).card)
    have hd := (Finset.mem_filter.mp hy1).2
    cases y1 with
    | inr d => rw [hdegY_dummy d] at hd; omega
    | inl iy =>
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp iy.2
      have hiy_eq : iy = ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hj.symm
      rw [hiy_eq, hdegY_real j] at hd
      have := R.k_le_card_Bstar hz j; omega
  -- `M - q ≤ |K_{degBstar + qDummy ≤ r}|` by mapping `X_{≤ r}` into `K`!
  have hKlow : M - q ≤ (R.K.filter (fun x => R.degBstar z x + qDummy ≤ r)).card := by
    let FX := Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y : Y => Bp x y)).card ≤ r)
    have hKpos : 0 < R.K.card := by change 4 ≤ R.K.card at hm_ge; omega
    obtain ⟨k0, _⟩ := Finset.card_pos.mp hKpos
    have hle : FX.card ≤ (R.K.filter (fun x => R.degBstar z x + qDummy ≤ r)).card := by
      refine Finset.card_le_card_of_injOn (fun x => match x with
          | Sum.inl kx => match kx.1 with | Sum.inl v => v.1 | Sum.inr _ => k0
          | Sum.inr _ => k0) (fun x hx => ?_) (fun a ha b hb hab => ?_)
      · cases x with
        | inr u =>
          have hd := (Finset.mem_filter.mp hx).2
          have hM : M ≤ r := by rw [← hdegX_dummy u]; convert hd
          omega
        | inl kx =>
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp kx.2
          have hkx_eq : kx = ⟨Sum.inl v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hv.symm
          have hd := (Finset.mem_filter.mp hx).2
          have hd' : R.degBstar z v.1 + qDummy ≤ r := by
            rw [← hdegX_real v, ← hkx_eq]; convert hd
          rw [hkx_eq]; exact Finset.mem_filter.mpr ⟨v.2, hd'⟩
      · cases a with
        | inr u =>
          have hd := (Finset.mem_filter.mp ha).2
          have hM : M ≤ r := by rw [← hdegX_dummy u]; convert hd
          omega
        | inl ka =>
          cases b with
          | inr u =>
            have hd := (Finset.mem_filter.mp hb).2
            have hM : M ≤ r := by rw [← hdegX_dummy u]; convert hd
            omega
          | inl kb =>
            obtain ⟨va, _, hva⟩ := Finset.mem_image.mp ka.2
            obtain ⟨vb, _, hvb⟩ := Finset.mem_image.mp kb.2
            have hka : ka = ⟨Sum.inl va, Finset.mem_image.mpr ⟨va, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hva.symm
            have hkb : kb = ⟨Sum.inl vb, Finset.mem_image.mpr ⟨vb, Finset.mem_univ _, rfl⟩⟩ := Subtype.ext hvb.symm
            rw [hka, hkb] at hab ⊢
            dsimp only at hab
            exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Subtype.ext hab)))
    change M - q ≤ FX.card at hXcnt
    omega
  refine ⟨r, q, hr, hq, hrq, hq_ge, hKlow, fun hnm ⟨j0, hj0⟩ => ?_, fun hnm => ?_⟩
  · let FY := Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => Bp x y)).card ≤ q)
    let y0 : Y := Sum.inl ⟨Sum.inr j0, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩⟩
    let d0 : Y := Sum.inr ⟨0, by rw [hKs_card, hIs_card]; omega⟩
    have hy0 : y0 ∉ FY := fun hm => by
      have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_real j0, hj0] at hd; omega
    have hd0 : d0 ∉ FY := fun hm => by
      have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_dummy] at hd; omega
    have hsub : FY ⊆ (Finset.univ.erase y0).erase d0 := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hd0 (h ▸ hy), Finset.mem_erase.mpr ⟨fun h => hy0 (h ▸ hy), Finset.mem_univ y⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, Finset.mem_univ d0⟩),
      Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, hYcard] at hle
    change M - r ≤ FY.card at hYcnt; omega
  · let FY := Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => Bp x y)).card ≤ q)
    let d0 : Y := Sum.inr ⟨0, by rw [hKs_card, hIs_card]; omega⟩
    have hd0 : d0 ∉ FY := fun hm => by
      have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_dummy] at hd; omega
    have hle := Finset.card_le_card (show FY ⊆ Finset.univ.erase d0 from
      fun y hy => Finset.mem_erase.mpr ⟨fun h => hd0 (h ▸ hy), Finset.mem_univ y⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ d0), Finset.card_univ, hYcard] at hle
    change M - r ≤ FY.card at hYcnt; omega

/-- **Dense-Clique Closure (`two_mul_k_le_m`)**: Every reduced non-traceable graph has `2 * k ≤ m`! -/
private lemma two_mul_k_le_m : 2 * R.k ≤ R.m := by
  by_contra hlt; push Not at hlt
  obtain ⟨z0, hz0, hmin⟩ := R.exists_phiMinZ
  obtain ⟨r, q, hr, hq, hrq, hq_ge, hKlow, _, _⟩ := R.exists_chvatal_violation hz0
  set s := R.m
  set t := R.n
  set k := R.k
  set qDummy := s + 1 - t
  set p := s + 1 - q
  have hts : t ≤ s + 1 := R.plotkin_basic.2
  have hk4 : 4 ≤ k := R.k_ge_four
  have hp_pos : 1 ≤ p := by omega
  have hp_lt_k : p < k := by omega
  let Aset : Finset α := R.K.filter (fun x => R.degBstar z0 x + qDummy ≤ r)
  have hA_sub : Aset ⊆ R.K := Finset.filter_subset _ _
  have hA_ge : p ≤ Aset.card := hKlow
  have hA_le_s : Aset.card ≤ s := Finset.card_le_card hA_sub
  obtain ⟨x0, hx0A⟩ := Finset.card_pos.mp (by omega : 0 < Aset.card)
  have hqDummy_le_p : qDummy ≤ p := by have := (Finset.mem_filter.mp hx0A).2; omega
  set d := p - qDummy
  have hsum_lb : t * k ≤ ∑ x ∈ R.K, R.degBstar z0 x := by
    rw [R.sum_degBstar_eq hz0]
    calc t * k = ∑ _j : R.J, k := by simp [t, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : R.J, (R.Bstar z0 j).card := Finset.sum_le_sum (fun j _ => R.k_le_card_Bstar hz0 j)
  have hsum_split : ∑ x ∈ R.K, R.degBstar z0 x =
      (∑ x ∈ Aset, R.degBstar z0 x) + ∑ x ∈ R.K \ Aset, R.degBstar z0 x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hcard_sd : (R.K \ Aset).card = s - Aset.card := Finset.card_sdiff_of_subset hA_sub
  by_cases hd0 : d = 0
  · have hx0_deg0 : R.degBstar z0 x0 = 0 := by have := (Finset.mem_filter.mp hx0A).2; omega
    have hA_sum0 : ∑ x ∈ Aset, R.degBstar z0 x = 0 :=
      Finset.sum_eq_zero (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
    have hKA_sum : ∑ y ∈ R.K \ Aset, R.degBstar z0 y ≤ (s - Aset.card) * k := by
      calc ∑ y ∈ R.K \ Aset, R.degBstar z0 y
          ≤ ∑ _y ∈ R.K \ Aset, k := Finset.sum_le_sum (fun y hy =>
              R.phiMin_zero_deg_bound hz0 hmin (hA_sub hx0A) (Finset.mem_sdiff.mp hy).1
                (fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx0A)) hx0_deg0)
        _ = (s - Aset.card) * k := by rw [Finset.sum_const, smul_eq_mul, hcard_sd]
    have htk : t * k ≤ (s - p) * k := by
      have := Nat.mul_le_mul_right k (show s - Aset.card ≤ s - p by omega); omega
    have := Nat.le_of_mul_le_mul_right htk (by omega : 0 < k)
    omega
  · have hA_sum : ∑ x ∈ Aset, R.degBstar z0 x ≤ Aset.card * d := by
      calc ∑ x ∈ Aset, R.degBstar z0 x
          ≤ ∑ _x ∈ Aset, d := Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        _ = Aset.card * d := by simp [Finset.sum_const, smul_eq_mul]
    have hKA_sum : ∑ y ∈ R.K \ Aset, R.degBstar z0 y ≤ (s - Aset.card) * (k + 1) := by
      calc ∑ y ∈ R.K \ Aset, R.degBstar z0 y
          ≤ ∑ _y ∈ R.K \ Aset, (k + 1) := Finset.sum_le_sum (fun y hy => R.degBstar_le_k_add_one hz0 (Finset.mem_sdiff.mp hy).1)
        _ = (s - Aset.card) * (k + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_sd]
    have hmono : Aset.card * d + (s - Aset.card) * (k + 1) ≤ p * d + (s - p) * (k + 1) := by
      have hp_le_s : p ≤ s := by omega
      have hdk : d ≤ k + 1 := by omega
      zify [hA_le_s, hp_le_s] at hA_ge hdk ⊢
      nlinarith only [hA_ge, hdk]
    have hcontra : p * d + (s - p) * (k + 1) < t * k := by
      have hp_le_s : p ≤ s := by omega
      have hteq : t + p = s + 1 + d := by omega
      have hd1 : 1 ≤ d := by omega
      zify [hp_le_s] at hteq hp_lt_k hlt hd1 ⊢
      nlinarith only [hteq, hp_lt_k, hlt, hd1]
    omega

/-- **Balanced Closure (`n_lt_m`)**: Every reduced non-traceable graph satisfies `n < m`! -/
private lemma n_lt_m : R.n < R.m := by
  by_contra hge; push Not at hge
  have h2k : 2 * R.k ≤ R.m := R.two_mul_k_le_m
  have hplot := R.plotkin_basic.1
  have hk4 : 4 ≤ R.k := R.k_ge_four
  set k := R.k
  set s := R.m
  -- From `2k ≤ s ≤ n` and `2n ≤ 2k + s + 1`, we MUST have `n = s` and `s ∈ {2k, 2k + 1}`!
  have hns : R.n = s := by omega
  have hs_cases : s = 2 * k ∨ s = 2 * k + 1 := by omega
  obtain ⟨z0, hz0, hmin⟩ := R.exists_phiMinZ
  obtain ⟨r, q, hr, hq, hrq, hq_ge, hKlow, hr2_of_univ, hr1_of_eq⟩ := R.exists_chvatal_violation hz0
  have hr1 : 1 ≤ r := hr1_of_eq hns
  have hqDummy_eq : R.m + 1 - R.n = 1 := by omega
  rw [hqDummy_eq] at hKlow
  -- Edge-sum upper bound from `t0` vertices of `K` with `degBstar z0 x + 1 ≤ r`.
  have hsumK_ub : ∀ (t0 : ℕ), r ≤ k + 2 → t0 ≤ s →
      t0 ≤ (R.K.filter (fun x => R.degBstar z0 x + 1 ≤ r)).card →
      ∑ x ∈ R.K, R.degBstar z0 x ≤ t0 * (r - 1) + (s - t0) * (k + 1) := by
    intro t0 hrk ht0s ht0
    let L := R.K.filter (fun x => R.degBstar z0 x + 1 ≤ r)
    have hLsub : L ⊆ R.K := Finset.filter_subset _ _
    have hLle : L.card ≤ s := Finset.card_le_card hLsub
    have hsplit : ∑ x ∈ R.K, R.degBstar z0 x =
        (∑ x ∈ L, R.degBstar z0 x) + ∑ x ∈ R.K \ L, R.degBstar z0 x := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLsub]
    have h1 : ∑ x ∈ L, R.degBstar z0 x ≤ L.card * (r - 1) := by
      calc ∑ x ∈ L, R.degBstar z0 x
          ≤ ∑ _x ∈ L, (r - 1) := Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        _ = L.card * (r - 1) := by simp [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ x ∈ R.K \ L, R.degBstar z0 x ≤ (s - L.card) * (k + 1) := by
      calc ∑ x ∈ R.K \ L, R.degBstar z0 x
          ≤ ∑ _x ∈ R.K \ L, (k + 1) := Finset.sum_le_sum (fun x hx => R.degBstar_le_k_add_one hz0 (Finset.mem_sdiff.mp hx).1)
        _ = (s - L.card) * (k + 1) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hLsub]
    have hmono : L.card * (r - 1) + (s - L.card) * (k + 1) ≤ t0 * (r - 1) + (s - t0) * (k + 1) := by
      have ht0' : t0 ≤ L.card := ht0
      zify [hr1, hLle, ht0s] at hrk ht0' ⊢
      nlinarith only [hrk, ht0']
    omega
  -- Excess sum: `∑ j, (|B j| + |C j| - k) ≤ s`.
  have hcardJ : Fintype.card R.J = s := hns
  have hexcess_sum : ∑ j : R.J, ((R.B j).card + (R.C j).card - k) ≤ s := by
    have h1 : ∑ j : R.J, ((R.B j).card + (R.C j).card - k) + s * k =
        ∑ j : R.J, ((R.B j).card + (R.C j).card) := by
      have hge_j : ∀ j : R.J, k ≤ (R.B j).card + (R.C j).card := fun j =>
        le_trans (R.k_le_card_B j) (Nat.le_add_right _ _)
      calc ∑ j : R.J, ((R.B j).card + (R.C j).card - k) + s * k
          = ∑ j : R.J, ((R.B j).card + (R.C j).card - k) + ∑ _j : R.J, k := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardJ]
        _ = ∑ j : R.J, ((R.B j).card + (R.C j).card - k + k) := (Finset.sum_add_distrib).symm
        _ = ∑ j : R.J, ((R.B j).card + (R.C j).card) :=
            Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hge_j j))
    have h2 := R.spider_sum_le
    nlinarith only [h1, h2]
  have hsum_eq := R.sum_degBstar_eq hz0
  rcases hs_cases with hs2k | hs2k1
  · -- **Case `s = n = 2 * k`** (`r ≤ k`).
    have hr_le_k : r ≤ k := by omega
    by_cases huniv : ∃ j0 : R.J, (R.Bstar z0 j0).card = s
    · have hr2 : 2 ≤ r := hr2_of_univ hns huniv
      obtain ⟨j0, hj0⟩ := huniv
      have hsum_lb : 2 * k * k + k ≤ ∑ j : R.J, (R.Bstar z0 j).card := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), hj0]
        have hrest : (2 * k - 1) * k ≤ ∑ j ∈ Finset.univ.erase j0, (R.Bstar z0 j).card := by
          calc (2 * k - 1) * k = (Finset.univ.erase j0).card * k := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardJ, hs2k]
            _ = ∑ _j ∈ Finset.univ.erase j0, k := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ j ∈ Finset.univ.erase j0, (R.Bstar z0 j).card :=
                Finset.sum_le_sum (fun j _ => R.k_le_card_Bstar hz0 j)
        have h2k_pos : 1 ≤ 2 * k := by omega
        zify [h2k_pos] at hrest hs2k ⊢; nlinarith only [hrest, hs2k]
      have hsum_ub := hsumK_ub r (by omega) (by omega) (by omega)
      have hcontra : r * (r - 1) + (s - r) * (k + 1) < 2 * k * k + k := by
        have hrs : r ≤ s := by omega
        zify [hr1, hrs] at hr2 hr_le_k hs2k hk4 ⊢; nlinarith only [hr2, hr_le_k, hs2k, hk4]
      omega
    · by_cases hr_eq1 : r = 1
      · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (R.K.filter (fun x => R.degBstar z0 x + 1 ≤ r)).card)
        have hx0K := (Finset.mem_filter.mp hx0).1
        have hx0deg : R.degBstar z0 x0 = 0 := by have := (Finset.mem_filter.mp hx0).2; omega
        have hsum_ub : ∑ x ∈ R.K, R.degBstar z0 x ≤ (2 * k - 1) * k := by
          rw [← Finset.add_sum_erase R.K _ hx0K, hx0deg, zero_add]
          calc ∑ y ∈ R.K.erase x0, R.degBstar z0 y
              ≤ ∑ _y ∈ R.K.erase x0, k := Finset.sum_le_sum (fun y hy =>
                  R.phiMin_zero_deg_bound hz0 hmin hx0K (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1 hx0deg)
            _ = (R.K.erase x0).card * k := by simp [Finset.sum_const, smul_eq_mul]
            _ = (2 * k - 1) * k := by rw [Finset.card_erase_of_mem hx0K]; change (s - 1) * k = _; rw [hs2k]
        have hsum_lb : 2 * k * k ≤ ∑ j : R.J, (R.Bstar z0 j).card := by
          calc 2 * k * k = ∑ _j : R.J, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardJ, hs2k]
            _ ≤ ∑ j : R.J, (R.Bstar z0 j).card := Finset.sum_le_sum (fun j _ => R.k_le_card_Bstar hz0 j)
        have h2k_pos : 1 ≤ 2 * k := by omega
        zify [h2k_pos] at hsum_ub hsum_lb hsum_eq hk4; nlinarith only [hsum_ub, hsum_lb, hsum_eq, hk4]
      · have hr2 : 2 ≤ r := by omega
        have hsum_ub := hsumK_ub r (by omega) (by omega) (by omega)
        have hsum_lb : 2 * k * k ≤ ∑ j : R.J, (R.Bstar z0 j).card := by
          calc 2 * k * k = ∑ _j : R.J, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardJ, hs2k]
            _ ≤ ∑ j : R.J, (R.Bstar z0 j).card := Finset.sum_le_sum (fun j _ => R.k_le_card_Bstar hz0 j)
        have hsum_eq_2kk : ∑ j : R.J, (R.Bstar z0 j).card = 2 * k * k := by
          have hrs : r ≤ s := by omega
          have hle_2kk : r * (r - 1) + (s - r) * (k + 1) ≤ 2 * k * k := by
            zify [hr1, hrs] at hr2 hr_le_k hs2k hk4 ⊢; nlinarith only [hr2, hr_le_k, hs2k, hk4]
          omega
        have hall_k : ∀ j : R.J, (R.Bstar z0 j).card = k := by
          intro j; by_contra hne
          have hgt : k + 1 ≤ (R.Bstar z0 j).card := by have := R.k_le_card_Bstar hz0 j; omega
          have hlb : 2 * k * k + 1 ≤ ∑ j' : R.J, (R.Bstar z0 j').card := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            have hrest : (2 * k - 1) * k ≤ ∑ j' ∈ Finset.univ.erase j, (R.Bstar z0 j').card := by
              calc (2 * k - 1) * k = (Finset.univ.erase j).card * k := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardJ, hs2k]
                _ = ∑ _j' ∈ Finset.univ.erase j, k := by simp [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ j' ∈ Finset.univ.erase j, (R.Bstar z0 j').card :=
                    Finset.sum_le_sum (fun j' _ => R.k_le_card_Bstar hz0 j')
            have h2k_pos : 1 ≤ 2 * k := by omega
            zify [h2k_pos] at hrest hgt hk4 ⊢; nlinarith only [hrest, hgt, hk4]
          omega
        have hterm_ge : ∀ j : R.J, k * k ≤ (R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card) := by
          intro j
          by_cases hj : R.isK2 j
          · have hAeq := R.card_A_eq_of_isK2 j hj
            have hAC := R.card_A_add_card_C j
            have hCpos := R.card_C_pos_of_isK2 j hj
            have hex_le : (R.B j).card + (R.C j).card - k ≤ 2 * k := by
              have h1 : (R.B j).card + (R.C j).card - k ≤ ∑ j' : R.J, ((R.B j').card + (R.C j').card - k) :=
                Finset.single_le_sum (f := fun j' : R.J => (R.B j').card + (R.C j').card - k)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            set δ := (R.C j).card
            have hBeq : (R.B j).card = k - 1 + δ := by omega
            have hδ_le : δ ≤ k := by omega
            rw [hBeq]
            have hsub1 : s - (k - 1 + δ) = k + 1 - δ := by omega
            have hsub2 : s - δ = 2 * k - δ := by omega
            rw [hsub1, hsub2]
            have h1k : 1 ≤ k := by omega
            have hdk1 : δ ≤ k + 1 := by omega
            have hd2k : δ ≤ 2 * k := by omega
            zify [h1k, hdk1, hd2k] at hCpos hδ_le hk4 ⊢
            nlinarith only [hCpos, hδ_le, hk4]
          · have hBeq : (R.B j).card = k := by
              have := hall_k j; simpa [Bstar, hj] using this
            rw [hBeq, show s - k = k by omega]; omega
        have hplot_lb : 2 * (2 * k * (k * k)) ≤
            2 * ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card)) := by
          refine Nat.mul_le_mul_left 2 ?_
          calc 2 * k * (k * k) = ∑ _j : R.J, k * k := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardJ, hs2k]
            _ ≤ ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card)) :=
                Finset.sum_le_sum (fun j _ => hterm_ge j)
        have hplot_ub : 2 * ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card)) ≤
            s * (s - 1) * k := R.plotkin_sum_le
        have hcontra : s * (s - 1) * k < 2 * (2 * k * (k * k)) := by
          have hs1 : 1 ≤ s := by omega
          zify [hs1] at hs2k hk4 ⊢
          rw [hs2k]
          have hk2 : (0 : ℤ) < (k : ℤ) * (k : ℤ) := by nlinarith only [hk4]
          nlinarith only [hk4, hk2]
        omega
  · -- **Case `s = n = 2 * k + 1`**
    have huniv : ∃ j0 : R.J, (R.Bstar z0 j0).card = s := by
      by_contra hnone; push Not at hnone
      have hterm : ∀ j : R.J, k * (k + 1) ≤
          (R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card) +
          (k - 1) * ((R.B j).card + (R.C j).card - k) := by
        intro j
        by_cases hj : R.isK2 j
        · have hAeq := R.card_A_eq_of_isK2 j hj
          have hAC := R.card_A_add_card_C j
          have hCpos := R.card_C_pos_of_isK2 j hj
          have hex_le : (R.B j).card + (R.C j).card - k ≤ 2 * k + 1 := by
            have h1 : (R.B j).card + (R.C j).card - k ≤ ∑ j' : R.J, ((R.B j').card + (R.C j').card - k) :=
              Finset.single_le_sum (f := fun j' : R.J => (R.B j').card + (R.C j').card - k)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          set δ := (R.C j).card
          have hBeq : (R.B j).card = k - 1 + δ := by omega
          have hδ_le : δ ≤ k + 1 := by omega
          have hex_eq : (R.B j).card + (R.C j).card - k = 2 * δ - 1 := by omega
          rw [hex_eq, hBeq, show s - (k - 1 + δ) = k + 2 - δ by omega, show s - δ = 2 * k + 1 - δ by omega]
          have h1k : 1 ≤ k := by omega
          have hdk2 : δ ≤ k + 2 := by omega
          have hd2k1 : δ ≤ 2 * k + 1 := by omega
          have h2d1 : 1 ≤ 2 * δ := by omega
          zify [h1k, hdk2, hd2k1, h2d1] at hCpos hδ_le hk4 ⊢
          nlinarith only [hCpos, hδ_le, hk4]
        · have hC0 : (R.C j).card = 0 := by rw [R.C_eq_empty_of_not_isK2 j hj]; simp
          have hBne : (R.B j).card ≠ s := by have := hnone j; simpa [Bstar, hj] using this
          have hBle_s : (R.B j).card ≤ s := Finset.card_le_card (R.B_subset_K j)
          have hBle : (R.B j).card ≤ 2 * k := by omega
          have hBge : k ≤ (R.B j).card := R.k_le_card_B j
          set dj := (R.B j).card - k
          have hBeq : (R.B j).card = k + dj := by omega
          have hd_le : dj ≤ k := by omega
          rw [hC0, hBeq, show s - (k + dj) = k + 1 - dj by omega]
          have hsub : k + dj + 0 - k = dj := by omega
          rw [hsub]
          have h1k : 1 ≤ k := by omega
          have hdk1 : dj ≤ k + 1 := by omega
          zify [h1k, hdk1] at hd_le hk4 ⊢
          nlinarith only [hd_le, hk4]
      have hsum_lb : (2 * k + 1) * (k * (k + 1)) ≤
          (∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card))) +
          (k - 1) * ∑ j : R.J, ((R.B j).card + (R.C j).card - k) := by
        calc (2 * k + 1) * (k * (k + 1))
            = ∑ _j : R.J, k * (k + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardJ, hs2k1]
          _ ≤ ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card) +
                (k - 1) * ((R.B j).card + (R.C j).card - k)) := Finset.sum_le_sum (fun j _ => hterm j)
          _ = (∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card))) +
                (k - 1) * ∑ j : R.J, ((R.B j).card + (R.C j).card - k) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hplot_half : ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card)) ≤
          (2 * k + 1) * (k * k) := by
        have hplot_ub : 2 * ∑ j : R.J, ((R.B j).card * (s - (R.B j).card) + (R.C j).card * (s - (R.C j).card)) ≤
            s * (s - 1) * k := R.plotkin_sum_le
        have hR : s * (s - 1) * k = 2 * ((2 * k + 1) * (k * k)) := by
          have : s - 1 = 2 * k := by omega
          rw [this, hs2k1]; ring
        omega
      have hex_mul : (k - 1) * ∑ j : R.J, ((R.B j).card + (R.C j).card - k) ≤ (k - 1) * (2 * k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h1k : 1 ≤ k := by omega
      zify [h1k] at hsum_lb hplot_half hex_mul hk4; nlinarith only [hsum_lb, hplot_half, hex_mul, hk4]
    have hr2 : 2 ≤ r := hr2_of_univ hns huniv
    have hr_le : r ≤ k + 1 := by omega
    obtain ⟨j0, hj0⟩ := huniv
    have hsum_lb : 2 * k * k + 2 * k + 1 ≤ ∑ j : R.J, (R.Bstar z0 j).card := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0), hj0]
      have hrest : 2 * k * k ≤ ∑ j ∈ Finset.univ.erase j0, (R.Bstar z0 j).card := by
        calc 2 * k * k = (Finset.univ.erase j0).card * k := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardJ, hs2k1]; simp
          _ = ∑ _j ∈ Finset.univ.erase j0, k := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ.erase j0, (R.Bstar z0 j).card :=
              Finset.sum_le_sum (fun j _ => R.k_le_card_Bstar hz0 j)
      omega
    have hsum_ub := hsumK_ub r (by omega) (by omega) (by omega)
    have hcontra : r * (r - 1) + (s - r) * (k + 1) < 2 * k * k + 2 * k + 1 := by
      have hrs : r ≤ s := by omega
      zify [hr1, hrs] at hr2 hr_le hs2k1 hk4 ⊢; nlinarith only [hr2, hr_le, hs2k1, hk4]
    omega

/-! ### Section 6a: `K₂`-Contiguity Normalization & Clique-Edge/Endpoint Pigeonhole -/

/-- Predicate: `R.repU j` and `R.repV j` appear consecutively on chain `L`. -/
private def isContigK2 (L : List α) (j : R.J) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < L.length),
    (L[i]'(by omega) = R.repU j ∧ L[i + 1] = R.repV j) ∨
    (L[i]'(by omega) = R.repV j ∧ L[i + 1] = R.repU j)

/-- **`K₂`-Contiguity Normalization (`merge_split_K2`)**:
Given any `G`-chain `L` covering `K' ∪ ⋃_{j ∈ W'} comp j` (`K' ⊆ R.K`, `W' ⊆ univ`), we can rearrange
`L` into a `G`-chain `L'` covering the exact same vertices in which EVERY `j ∈ W'` with `R.isK2 j`
appears contiguously! -/
private lemma merge_split_K2 {K' : Finset α} (_hK' : K' ⊆ R.K) (W' : Finset R.J)
    {L : List α} (hLnd : L.Nodup) (hLch : L.IsChain R.G.Adj)
    (hLcov : ∀ v, v ∈ L ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j) :
    ∃ L' : List α, L'.Nodup ∧ L'.IsChain R.G.Adj ∧
      (∀ v, v ∈ L' ↔ v ∈ L) ∧
      (∀ j ∈ W', R.isK2 j → R.isContigK2 L' j) := by
  -- Strong induction on the number of non-contiguous `K₂`-components in `W'`!
  let splitSet (M : List α) : Finset R.J :=
    W'.filter (fun j => R.isK2 j ∧ ¬R.isContigK2 M j)
  suffices h : ∀ (c : ℕ) (M : List α), (splitSet M).card ≤ c →
      M.Nodup → M.IsChain R.G.Adj →
      (∀ v, v ∈ M ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j) →
      ∃ L' : List α, L'.Nodup ∧ L'.IsChain R.G.Adj ∧
        (∀ v, v ∈ L' ↔ v ∈ M) ∧ (∀ j ∈ W', R.isK2 j → R.isContigK2 L' j) by
    exact h (splitSet L).card L le_rfl hLnd hLch hLcov
  intro c
  induction c with
  | zero =>
    intro M hcard hMnd hMch _
    refine ⟨M, hMnd, hMch, fun _ => Iff.rfl, fun j hjW hjK2 => ?_⟩
    by_contra hnot
    have hpos : 0 < (splitSet M).card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjW, hjK2, hnot⟩⟩
    omega
  | succ c ih =>
    intro M hcard hMnd hMch hMcov
    by_cases h0 : (splitSet M).card = 0
    · refine ⟨M, hMnd, hMch, fun _ => Iff.rfl, fun j hjW hjK2 => ?_⟩
      by_contra hnot
      have hpos : 0 < (splitSet M).card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjW, hjK2, hnot⟩⟩
      omega
    · obtain ⟨j0, hj0S⟩ := Finset.card_pos.mp (by omega : 0 < (splitSet M).card)
      obtain ⟨hj0W, hj0K2, hj0not⟩ := Finset.mem_filter.mp hj0S
      set u := R.repU j0
      set v := R.repV j0
      have huv : u ≠ v := (R.isK2_iff_ne j0).mp hj0K2
      have huv_adj : R.G.Adj u v := R.repU_adj_repV j0 hj0K2
      have huM : u ∈ M := (hMcov u).mpr (Or.inr ⟨j0, hj0W, R.repU_mem_comp j0⟩)
      have hvM : v ∈ M := (hMcov v).mpr (Or.inr ⟨j0, hj0W, R.repV_mem_comp j0⟩)
      -- Any consecutive `M`-neighbor of `u` or `v` MUST lie in `K'` (hence in `R.K`)!
      have hnb_K : ∀ (i : ℕ) (hi : i + 1 < M.length),
          ((M[i]'(by omega) = u ∨ M[i]'(by omega) = v) → M[i + 1] ∈ R.K) ∧
          ((M[i + 1] = u ∨ M[i + 1] = v) → M[i]'(by omega) ∈ R.K) := by
        intro i hi
        have hadj := List.isChain_iff_getElem.mp hMch i hi
        constructor
        · intro h1
          have hmem : M[i]'(by omega) ∈ R.comp j0 :=
            h1.elim (fun h => h ▸ R.repU_mem_comp j0) (fun h => h ▸ R.repV_mem_comp j0)
          rcases R.adj_comp_mem_K_or_same hmem hadj with hK | hsame
          · exact hK
          · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
            exfalso; rcases h1 with h1 | h1 <;> rcases hsame with h2 | h2
            · rw [h1, h2] at hadj; exact R.G.loopless.irrefl _ hadj
            · exact hj0not ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
            · exact hj0not ⟨i, hi, Or.inr ⟨h1, h2⟩⟩
            · rw [h1, h2] at hadj; exact R.G.loopless.irrefl _ hadj
        · intro h2
          have hmem : M[i + 1] ∈ R.comp j0 :=
            h2.elim (fun h => h ▸ R.repU_mem_comp j0) (fun h => h ▸ R.repV_mem_comp j0)
          rcases R.adj_comp_mem_K_or_same hmem hadj.symm with hK | hsame
          · exact hK
          · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
            exfalso; rcases h2 with h2 | h2 <;> rcases hsame with h1 | h1
            · rw [h1, h2] at hadj; exact R.G.loopless.irrefl _ hadj
            · exact hj0not ⟨i, hi, Or.inr ⟨h1, h2⟩⟩
            · exact hj0not ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
            · rw [h1, h2] at hadj; exact R.G.loopless.irrefl _ hadj
      -- Bypass `u` from `M = P ++ u :: Q` to get `M1 = P ++ Q`!
      obtain ⟨P, Q, hMeq⟩ := List.append_of_mem huM
      have hnd' : (P ++ u :: Q).Nodup := hMeq ▸ hMnd
      have hch' : (P ++ u :: Q).IsChain R.G.Adj := hMeq ▸ hMch
      have hPnd : P.Nodup := (List.nodup_append.mp hnd').1
      have hQnd : Q.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
      have huP : u ∉ P := fun h => (List.nodup_append.mp hnd').2.2 u h u (List.mem_cons_self ..) rfl
      have huQ : u ∉ Q := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
      have hdisjPQ : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb =>
        (List.nodup_append.mp hnd').2.2 a ha b (List.mem_cons_of_mem u hb)
      have hPch : P.IsChain R.G.Adj := (List.isChain_append.mp hch').1
      have hQch : Q.IsChain R.G.Adj := (List.isChain_cons.mp (List.isChain_append.mp hch').2.1).2
      let M1 := P ++ Q
      have hM1nd : M1.Nodup := List.nodup_append.mpr ⟨hPnd, hQnd, hdisjPQ⟩
      have hMlen : M.length = P.length + 1 + Q.length := by rw [hMeq]; simp; omega
      have hM1ch : M1.IsChain R.G.Adj := by
        refine nucs_isChain_append hPch hQch (fun hPne hQne => ?_)
        have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
        have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
        have hPlast_eq : M[P.length - 1]'(by omega) = P.getLast hPne := by
          rw [List.getLast_eq_getElem]; simp [hMeq, List.getElem_append_left (by omega : P.length - 1 < P.length)]
        have hu_idx : M[P.length]'(by omega) = u := by simp [hMeq]
        have hQhead_eq : M[P.length + 1]'(by omega) = Q.head hQne := by
          rw [List.head_eq_getElem_zero]; simp [hMeq, List.getElem_append_right (by omega : P.length ≤ P.length + 1)]
        have hPlast_K : P.getLast hPne ∈ R.K := by
          have hstep := (hnb_K (P.length - 1) (by omega)).2
          have hstep2 : M[P.length - 1 + 1]'(by omega) = u := by
            have : P.length - 1 + 1 = P.length := by omega
            simpa [this] using hu_idx
          rw [← hPlast_eq]; exact hstep (Or.inl hstep2)
        have hQhead_K : Q.head hQne ∈ R.K := by
          have hstep := (hnb_K P.length (by omega)).1 (Or.inl hu_idx)
          rwa [hQhead_eq] at hstep
        exact R.hNCS.1 hPlast_K hQhead_K (hdisjPQ _ (List.getLast_mem hPne) _ (List.head_mem hQne))
      have hM1mem : ∀ z, z ∈ M1 ↔ z ∈ M ∧ z ≠ u := by
        intro z; rw [hMeq]; simp only [M1, List.mem_append, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact ⟨Or.inl h, fun heq => huP (heq ▸ h)⟩
          · exact ⟨Or.inr (Or.inr h), fun heq => huQ (heq ▸ h)⟩
        · rintro ⟨(h | rfl | h), hne⟩
          · exact Or.inl h
          · exact (hne rfl).elim
          · exact Or.inr h
      -- Now expand `v ∈ M1` into `[u, v]` via `M1 = P2 ++ v :: Q2`!
      have hvM1 : v ∈ M1 := (hM1mem v).mpr ⟨hvM, huv.symm⟩
      obtain ⟨P2, Q2, hM1eq⟩ := List.append_of_mem hvM1
      have hnd2 : (P2 ++ v :: Q2).Nodup := hM1eq ▸ hM1nd
      have hch2 : (P2 ++ v :: Q2).IsChain R.G.Adj := hM1eq ▸ hM1ch
      have hP2nd : P2.Nodup := (List.nodup_append.mp hnd2).1
      have hvQ2nd : (v :: Q2).Nodup := (List.nodup_append.mp hnd2).2.1
      have hdisj2 : ∀ a ∈ P2, ∀ b ∈ v :: Q2, a ≠ b := (List.nodup_append.mp hnd2).2.2
      have hP2ch : P2.IsChain R.G.Adj := (List.isChain_append.mp hch2).1
      have hvQ2ch : (v :: Q2).IsChain R.G.Adj := (List.isChain_append.mp hch2).2.1
      -- Prove that if `P2 ≠ []`, then `P2.getLast ∈ R.K` and `G.Adj P2.getLast v`!
      have hP2last_K : ∀ hne : P2 ≠ [], P2.getLast hne ∈ R.K := by
        intro hP2ne
        have hlen1 : M1.length = P2.length + 1 + Q2.length := by rw [hM1eq]; simp; omega
        have hlenPQ : M1.length = P.length + Q.length := by simp [M1]
        have hP2pos : 0 < P2.length := List.length_pos_of_ne_nil hP2ne
        have hx_eq : M1[P2.length - 1]'(by omega) = P2.getLast hP2ne := by
          rw [List.getLast_eq_getElem]; simp [hM1eq, List.getElem_append_left (by omega : P2.length - 1 < P2.length)]
        have hv_eq : M1[P2.length]'(by omega) = v := by simp [hM1eq]
        by_cases hlt : P2.length < P.length
        · have h1 : M[P2.length - 1]'(by omega) = P2.getLast hP2ne := by
            rw [← hx_eq]; simp [M1, hMeq, List.getElem_append_left (by omega : P2.length - 1 < P.length)]
          have h2 : M[P2.length]'(by omega) = v := by
            rw [← hv_eq]; simp [M1, hMeq, List.getElem_append_left hlt]
          have hstep := (hnb_K (P2.length - 1) (by omega)).2
          have hstep2 : M[P2.length - 1 + 1]'(by omega) = v := by
            have : P2.length - 1 + 1 = P2.length := by omega
            simpa [this] using h2
          rw [← h1]; exact hstep (Or.inr hstep2)
        · by_cases heqP : P2.length = P.length
          · exfalso
            have h1 : M[P.length]'(by omega) = u := by simp [hMeq]
            have h2 : M[P.length + 1]'(by omega) = v := by
              have hQ0 : Q[0]'(by omega) = v := by rw [← hv_eq]; simp [M1, heqP]
              simpa [hMeq, List.getElem_append_right (le_refl P.length)] using hQ0
            exact hj0not ⟨P.length, by omega, Or.inl ⟨h1, h2⟩⟩
          · have h1 : M[P2.length]'(by omega) = P2.getLast hP2ne := by
              rw [← hx_eq]
              simp only [M1, hMeq, List.getElem_append_right (by omega : P.length ≤ P2.length - 1),
                List.getElem_append_right (by omega : P.length ≤ P2.length)]
              have hget : ∀ (idx : ℕ) (hidx : idx < Q.length), (u :: Q)[idx + 1]'(by simp; omega) = Q[idx]'hidx :=
                fun _ _ => rfl
              have hstep : P2.length - 1 - P.length + 1 = P2.length - P.length := by omega
              simpa only [hstep] using hget (P2.length - 1 - P.length) (by omega)
            have h2 : M[P2.length + 1]'(by omega) = v := by
              rw [← hv_eq]
              simp only [M1, hMeq, List.getElem_append_right (by omega : P.length ≤ P2.length),
                List.getElem_append_right (by omega : P.length ≤ P2.length + 1)]
              have hstep : P2.length + 1 - P.length = (P2.length - P.length) + 1 := by omega
              simp [hstep]
            have hstep := (hnb_K P2.length (by omega)).2 (Or.inr h2)
            rwa [h1] at hstep
      let M2 := P2 ++ u :: v :: Q2
      have huNotM1 : u ∉ M1 := fun h => ((hM1mem u).mp h).2 rfl
      have hM2nd : M2.Nodup := by
        refine List.nodup_append.mpr ⟨hP2nd, List.nodup_cons.mpr ⟨fun h => huNotM1 (hM1eq.symm ▸ List.mem_append_right _ h), hvQ2nd⟩,
          fun a ha b hb hab => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact huNotM1 (hM1eq.symm ▸ List.mem_append_left _ (hab ▸ ha))
        · exact hdisj2 a ha b hb' hab
      have hM2ch : M2.IsChain R.G.Adj := by
        have huvQ2ch : (u :: v :: Q2).IsChain R.G.Adj := List.isChain_cons_cons.mpr ⟨huv_adj, hvQ2ch⟩
        refine nucs_isChain_append hP2ch huvQ2ch (fun hP2ne _ => ?_)
        have hP2v : R.G.Adj (P2.getLast hP2ne) v := (List.isChain_append.mp hch2).2.2 (P2.getLast hP2ne)
          (by rw [Option.mem_def, List.getLast?_eq_some_getLast hP2ne]) v (by simp)
        simpa using R.repV_sub_repU j0 _ (hP2last_K hP2ne) hP2v
      have hM2mem : ∀ z, z ∈ M2 ↔ z ∈ M := by
        intro z
        have h1 : z ∈ M2 ↔ z = u ∨ z ∈ M1 := by
          rw [hM1eq]; simp only [M2, List.mem_append, List.mem_cons]; tauto
        rw [h1, hM1mem]
        by_cases hzu : z = u
        · subst hzu; simp [huM]
        · simp [hzu]
      -- `j0` IS now contiguous on `M2`!
      have hj0_contig : R.isContigK2 M2 j0 := by
        refine ⟨P2.length, by simp [M2], Or.inl ⟨?_, ?_⟩⟩
        · simp [M2, u]
        · simp [M2, v, List.getElem_append_right (by omega : P2.length ≤ P2.length + 1)]
      -- Any `j ≠ j0` contiguous on `M` remains contiguous on `M2`!
      have hpres : ∀ j : R.J, j ≠ j0 → R.isContigK2 M j → R.isContigK2 M2 j := by
        intro j hjne ⟨i, hi, hor⟩
        -- Helper: consecutive pair `(a, b)` in `M` with `a, b ∉ {u, v}` stays consecutive in `M1` and in `M2`!
        have hstep_pair : ∀ (a b : α), a ≠ u → b ≠ u → a ≠ v → b ≠ v →
            M[i]'(by omega) = a → M[i + 1] = b →
            ∃ idx : ℕ, ∃ hidx : idx + 1 < M2.length, M2[idx]'(by omega) = a ∧ M2[idx + 1] = b := by
          intro a b hau hbu hav hbv haM hbM
          -- First locate `(a, b)` consecutively in `M1 = P ++ Q`!
          have h1 : ∃ idx1 : ℕ, ∃ hidx1 : idx1 + 1 < M1.length, M1[idx1]'(by omega) = a ∧ M1[idx1 + 1] = b := by
            by_cases hiP : i + 1 < P.length
            · refine ⟨i, by simp [M1]; omega, ?_, ?_⟩
              · rw [← haM]; simp [hMeq, M1, List.getElem_append_left (by omega : i < P.length)]
              · rw [← hbM]; simp [hMeq, M1, List.getElem_append_left hiP]
            · by_cases h1 : i + 1 = P.length
              · exfalso; apply hbu; rw [← hbM]; simp [hMeq, h1]
              · by_cases h2 : i = P.length
                · exfalso; apply hau; rw [← haM]; simp [hMeq, h2]
                · refine ⟨i - 1, by simp [M1]; omega, ?_, ?_⟩
                  · have hL : M1[i - 1]'(by simp [M1]; omega) = Q[i - 1 - P.length]'(by omega) := by
                      simp [M1, List.getElem_append_right (by omega : P.length ≤ i - 1)]
                    have hR : M[i]'(by omega) = Q[i - P.length - 1]'(by omega) := by
                      simp only [hMeq, List.getElem_append_right (by omega : P.length ≤ i)]
                      have hget : ∀ (idx : ℕ) (hidx : idx < Q.length), (u :: Q)[idx + 1]'(by simp; omega) = Q[idx]'hidx :=
                        fun _ _ => rfl
                      have hs : i - P.length - 1 + 1 = i - P.length := by omega
                      simpa only [hs] using hget (i - P.length - 1) (by omega)
                    rw [hL, ← haM, hR]; congr 1; omega
                  · have hL : M1[i - 1 + 1]'(by simp [M1]; omega) = Q[i - P.length]'(by omega) := by
                      have hs : i - 1 + 1 = i := by omega
                      simp [M1, hs, List.getElem_append_right (by omega : P.length ≤ i)]
                    have hR : M[i + 1]'hi = Q[i - P.length]'(by omega) := by
                      simp only [hMeq, List.getElem_append_right (by omega : P.length ≤ i + 1)]
                      have hs : i + 1 - P.length = (i - P.length) + 1 := by omega
                      simp [hs]
                    rw [hL, ← hbM, hR]
          -- Next locate `(a, b)` consecutively in `M2 = P2 ++ u :: v :: Q2` (knowing `M1 = P2 ++ v :: Q2` and `a, b ≠ v`)!
          obtain ⟨idx1, hidx1, ha1, hb1⟩ := h1
          have hM1len : M1.length = P2.length + 1 + Q2.length := by rw [hM1eq]; simp; omega
          by_cases hlt : idx1 + 1 < P2.length
          · refine ⟨idx1, by simp [M2]; omega, ?_, ?_⟩
            · rw [← ha1]; simp [hM1eq, M2, List.getElem_append_left (by omega : idx1 < P2.length)]
            · rw [← hb1]; simp [hM1eq, M2, List.getElem_append_left hlt]
          · by_cases heq1 : idx1 + 1 = P2.length
            · exfalso; apply hbv; rw [← hb1]; simp [hM1eq, heq1]
            · by_cases heq2 : idx1 = P2.length
              · exfalso; apply hav; rw [← ha1]; simp [hM1eq, heq2]
              · refine ⟨idx1 + 1, by simp [M2]; omega, ?_, ?_⟩
                · have hL : M2[idx1 + 1]'(by simp [M2]; omega) = Q2[idx1 - P2.length - 1]'(by omega) := by
                    simp only [M2, List.getElem_append_right (by omega : P2.length ≤ idx1 + 1)]
                    have hget2 : ∀ (t : ℕ) (ht : t < Q2.length), (u :: v :: Q2)[t + 2]'(by simp; omega) = Q2[t]'ht :=
                      fun _ _ => rfl
                    have hs : idx1 - P2.length - 1 + 2 = idx1 + 1 - P2.length := by omega
                    simpa only [hs] using hget2 (idx1 - P2.length - 1) (by omega)
                  have hR : M1[idx1]'(by omega) = Q2[idx1 - P2.length - 1]'(by omega) := by
                    simp only [hM1eq, List.getElem_append_right (by omega : P2.length ≤ idx1)]
                    have hget1 : ∀ (t : ℕ) (ht : t < Q2.length), (v :: Q2)[t + 1]'(by simp; omega) = Q2[t]'ht :=
                      fun _ _ => rfl
                    have hs : idx1 - P2.length - 1 + 1 = idx1 - P2.length := by omega
                    simpa only [hs] using hget1 (idx1 - P2.length - 1) (by omega)
                  rw [hL, ← ha1, hR]
                · have hL : M2[idx1 + 1 + 1]'(by simp [M2]; omega) = Q2[idx1 - P2.length]'(by omega) := by
                    simp only [M2, List.getElem_append_right (by omega : P2.length ≤ idx1 + 1 + 1)]
                    have hget2 : ∀ (t : ℕ) (ht : t < Q2.length), (u :: v :: Q2)[t + 2]'(by simp; omega) = Q2[t]'ht :=
                      fun _ _ => rfl
                    have hs : idx1 - P2.length + 2 = idx1 + 1 + 1 - P2.length := by omega
                    simpa only [hs] using hget2 (idx1 - P2.length) (by omega)
                  have hR : M1[idx1 + 1]'hidx1 = Q2[idx1 - P2.length]'(by omega) := by
                    simp only [hM1eq, List.getElem_append_right (by omega : P2.length ≤ idx1 + 1)]
                    have hs : idx1 + 1 - P2.length = (idx1 - P2.length) + 1 := by omega
                    simp [hs]
                  rw [hL, ← hb1, hR]
        have hdj := R.comp_disjoint hjne
        have hu'u : R.repU j ≠ u := fun h => Finset.disjoint_left.mp hdj (R.repU_mem_comp j) (h ▸ R.repU_mem_comp j0)
        have hu'v : R.repU j ≠ v := fun h => Finset.disjoint_left.mp hdj (R.repU_mem_comp j) (h ▸ R.repV_mem_comp j0)
        have hv'u : R.repV j ≠ u := fun h => Finset.disjoint_left.mp hdj (R.repV_mem_comp j) (h ▸ R.repU_mem_comp j0)
        have hv'v : R.repV j ≠ v := fun h => Finset.disjoint_left.mp hdj (R.repV_mem_comp j) (h ▸ R.repV_mem_comp j0)
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨idx, hidx, h1, h2⟩ := hstep_pair (R.repU j) (R.repV j) hu'u hv'u hu'v hv'v ha hb
          exact ⟨idx, hidx, Or.inl ⟨h1, h2⟩⟩
        · obtain ⟨idx, hidx, h1, h2⟩ := hstep_pair (R.repV j) (R.repU j) hv'u hu'u hv'v hu'v ha hb
          exact ⟨idx, hidx, Or.inr ⟨h1, h2⟩⟩
      have hsub_split : splitSet M2 ⊆ (splitSet M).erase j0 := by
        intro j hj
        obtain ⟨hjW, hjK2, hjnot⟩ := Finset.mem_filter.mp hj
        have hjne : j ≠ j0 := fun h => hjnot (h ▸ hj0_contig)
        exact Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨hjW, hjK2, fun hc => hjnot (hpres j hjne hc)⟩⟩
      have hcard_lt : (splitSet M2).card ≤ c := by
        have h1 := Finset.card_le_card hsub_split
        rw [Finset.card_erase_of_mem hj0S] at h1; omega
      obtain ⟨L', hL'nd, hL'ch, hL'mem, hL'contig⟩ :=
        ih M2 hcard_lt hM2nd hM2ch (fun z => (hM2mem z).trans (hMcov z))
      exact ⟨L', hL'nd, hL'ch, fun z => (hL'mem z).trans (hM2mem z), hL'contig⟩

/-- **Clique-Edge / Clique-Endpoint Pigeonhole (`exists_K_edge_or_end_of_card_le`)**:
If `L` is a `G`-chain covering `K' ∪ ⋃_{j ∈ W'} comp j` (`K' ⊆ R.K`, `W'.card ≤ K'.card`, `1 ≤ K'.card`),
then after `K₂`-contiguity normalization we get a chain `L'` covering the exact same vertices with
EITHER `L'.head ∈ K'`, OR `L'.getLast ∈ K'`, OR two consecutive vertices of `L'` both in `K'`! -/
private lemma exists_K_edge_or_end_of_card_le {K' : Finset α} (hK' : K' ⊆ R.K) {W' : Finset R.J}
    (hK'pos : 1 ≤ K'.card) (hWle : W'.card ≤ K'.card)
    {L : List α} (hLnd : L.Nodup) (hLch : L.IsChain R.G.Adj)
    (hLcov : ∀ v, v ∈ L ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j) :
    ∃ L' : List α, ∃ hne : L' ≠ [],
      L'.Nodup ∧ L'.IsChain R.G.Adj ∧ (∀ v, v ∈ L' ↔ v ∈ L) ∧
      (L'.head hne ∈ K' ∨ L'.getLast hne ∈ K' ∨
        ∃ (i : ℕ) (hi : i + 1 < L'.length), L'[i]'(by omega) ∈ K' ∧ L'[i + 1] ∈ K') := by
  obtain ⟨L', hL'nd, hL'ch, hL'mem, hcontig⟩ := R.merge_split_K2 hK' W' hLnd hLch hLcov
  have hcov' : ∀ v, v ∈ L' ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => (hL'mem v).trans (hLcov v)
  have hL'ne : L' ≠ [] := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K'.card)
    exact List.ne_nil_of_mem ((hcov' x).mpr (Or.inl hx))
  refine ⟨L', hL'ne, hL'nd, hL'ch, hL'mem, ?_⟩
  by_contra hnone; push Not at hnone
  obtain ⟨hheadNot, hlastNot, hnoConsec⟩ := hnone
  -- Map `S_K := {i : Fin L'.length | L'[i] ∈ K'}` plus index `0` into `W'`!
  let idxSet : Finset (Fin L'.length) :=
    insert ⟨0, List.length_pos_of_ne_nil hL'ne⟩
      ((Finset.univ.filter (fun i : Fin L'.length => L'[i.1]'i.2 ∈ K')).image
        (fun i => ⟨if h : i.1 + 1 < L'.length then i.1 + 1 else 0,
          by split_ifs with h; exact h; exact List.length_pos_of_ne_nil hL'ne⟩))
  -- Every `i ∈ S_K` satisfies `i.1 + 1 < L'.length` (since `L'.getLast ∉ K'`)!
  have hSK_lt : ∀ i : Fin L'.length, L'[i.1]'i.2 ∈ K' → i.1 + 1 < L'.length := by
    intro i hiK
    by_contra hge
    have heq : i.1 = L'.length - 1 := by omega
    have hgl : L'[i.1]'i.2 = L'.getLast hL'ne := by rw [List.getLast_eq_getElem]; congr 1
    exact hlastNot (hgl ▸ hiK)
  have hL'0_notK : L'[0]'(List.length_pos_of_ne_nil hL'ne) ∉ K' := by
    rw [← List.head_eq_getElem_zero hL'ne]; exact hheadNot
  -- Every `idx ∈ idxSet` has `L'[idx] ∉ K'` (and hence `L'[idx] ∉ R.K`), AND if `idx > 0` then `L'[idx - 1] ∈ K'`!
  have hidx_prop : ∀ idx ∈ idxSet, L'[idx.1]'idx.2 ∉ R.K ∧
      (0 < idx.1 → L'[idx.1 - 1]'(by omega) ∈ K') := by
    intro idx hidx
    rcases Finset.mem_insert.mp hidx with rfl | himg
    · refine ⟨fun hK => ?_, fun h => by dsimp at h; omega⟩
      rcases (hcov' _).mp (List.getElem_mem (List.length_pos_of_ne_nil hL'ne)) with h | ⟨j, _, hj⟩
      · exact hL'0_notK h
      · exact (Finset.mem_filter.mp hj).2.choose hK
    · obtain ⟨i, hiF, hidx_eq⟩ := Finset.mem_image.mp himg
      have hiK : L'[i.1]'i.2 ∈ K' := (Finset.mem_filter.mp hiF).2
      have hilt : i.1 + 1 < L'.length := hSK_lt i hiK
      have hval : idx.1 = i.1 + 1 := by
        have := congrArg Fin.val hidx_eq; simp only [hilt, ↓reduceDIte] at this; exact this.symm
      refine ⟨fun hK => ?_, fun _ => by convert hiK using 2; omega⟩
      rcases (hcov' (L'[idx.1]'idx.2)).mp (List.getElem_mem idx.2) with h | ⟨j, _, hj⟩
      · exact hnoConsec i.1 hilt hiK (by convert h using 2; omega)
      · exact (Finset.mem_filter.mp hj).2.choose hK
  -- Compute `idxSet.card = K'.card + 1`!
  let SK := Finset.univ.filter (fun i : Fin L'.length => L'[i.1]'i.2 ∈ K')
  have hSK_card : SK.card = K'.card := by
    refine Finset.card_bij (fun i _ => L'[i.1]'i.2) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a _ b _ hab => Fin.ext ((List.Nodup.getElem_inj_iff hL'nd).mp hab)) (fun x hx => ?_)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hcov' x).mpr (Or.inl hx))
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget.symm ▸ hx⟩, hget⟩
  have hidx_card : idxSet.card = K'.card + 1 := by
    have h0not : (⟨0, List.length_pos_of_ne_nil hL'ne⟩ : Fin L'.length) ∉
        SK.image (fun i => ⟨if h : i.1 + 1 < L'.length then i.1 + 1 else 0,
          by split_ifs with h; exact h; exact List.length_pos_of_ne_nil hL'ne⟩) := by
      intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
      have hilt := hSK_lt i (Finset.mem_filter.mp hi).2
      have := congrArg Fin.val heq; simp only [hilt, ↓reduceDIte] at this; omega
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn, hSK_card]
    intro a ha b hb hab
    have halt := hSK_lt a (Finset.mem_filter.mp ha).2
    have hblt := hSK_lt b (Finset.mem_filter.mp hb).2
    have := congrArg Fin.val hab; simp only [halt, hblt, ↓reduceDIte] at this
    exact Fin.ext (by omega)
  -- Inject `idxSet` into `W'` via component map `idx ↦ comp(L'[idx])`!
  have hinj : idxSet.card ≤ W'.card := by
    refine Finset.card_le_card_of_injOn (fun idx =>
        if h : L'[idx.1]'idx.2 ∉ R.K then R.H.connectedComponentMk ⟨L'[idx.1]'idx.2, h⟩
        else Classical.choice (Fintype.card_pos_iff.mp (by have := R.n_ge_two; dsimp only [n] at this; omega)))
      (fun idx hidx => ?_) (fun a ha b hb hab => ?_)
    · have hnotK := (hidx_prop idx hidx).1
      dsimp only
      simp only [hnotK, not_false_eq_true, ↓reduceDIte]
      rcases (hcov' _).mp (List.getElem_mem idx.2) with h | ⟨j, hjW, hjcomp⟩
      · exact (hnotK (hK' h)).elim
      · obtain ⟨_, _, hjc⟩ := Finset.mem_filter.mp hjcomp
        rwa [hjc]
    · have haNotK := (hidx_prop a ha).1
      have hbNotK := (hidx_prop b hb).1
      dsimp only at hab
      simp only [haNotK, hbNotK, not_false_eq_true, ↓reduceDIte] at hab
      by_contra hne
      -- WLOG `a.1 < b.1`!
      have hlt_contra : ∀ (p q : Fin L'.length), p ∈ idxSet → q ∈ idxSet → p.1 < q.1 →
          (hp : L'[p.1]'p.2 ∉ R.K) → (hq : L'[q.1]'q.2 ∉ R.K) →
          R.H.connectedComponentMk ⟨L'[p.1]'p.2, hp⟩ = R.H.connectedComponentMk ⟨L'[q.1]'q.2, hq⟩ → False := by
        intro p q hpSet hqSet hpq hpNotK hqNotK hcomp_eq
        set j := R.H.connectedComponentMk ⟨L'[p.1]'p.2, hpNotK⟩
        have hp_comp : L'[p.1]'p.2 ∈ R.comp j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpNotK, rfl⟩
        have hq_comp : L'[q.1]'q.2 ∈ R.comp j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqNotK, hcomp_eq.symm⟩
        have hpq_ne : L'[p.1]'p.2 ≠ L'[q.1]'q.2 := fun heq => by
          have := (List.Nodup.getElem_inj_iff hL'nd).mp heq; omega
        have hjW : j ∈ W' := by
          rcases (hcov' _).mp (List.getElem_mem p.2) with h | ⟨j', hj'W, hj'c⟩
          · exact (hpNotK (hK' h)).elim
          · obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hj'c
            have hj_eq : j = j' := h1
            exact hj_eq.symm ▸ hj'W
        have hjK2 : R.isK2 j := by
          have hsub : ({L'[p.1]'p.2, L'[q.1]'q.2} : Finset α) ⊆ R.comp j :=
            Finset.insert_subset hp_comp (Finset.singleton_subset_iff.mpr hq_comp)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hpq_ne] at hle
          have hle2 := R.comp_card_le_two j; change (R.comp j).card = 2; omega
        -- Since `j` is contiguous on `L'`, `p` and `q` MUST be consecutive (`q.1 = p.1 + 1`),
        -- contradicting `L'[q.1 - 1] ∈ K'`!
        obtain ⟨r, hr, hor⟩ := hcontig j hjW hjK2
        have hp_in_r : p.1 = r ∨ p.1 = r + 1 := by
          rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hp_comp
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp_comp with hp1 | hp2
          · exact Or.inl ((List.Nodup.getElem_inj_iff hL'nd).mp (hp1.trans h1.symm))
          · exact Or.inr ((List.Nodup.getElem_inj_iff hL'nd).mp (hp2.trans h2.symm))
          · exact Or.inr ((List.Nodup.getElem_inj_iff hL'nd).mp (hp1.trans h2.symm))
          · exact Or.inl ((List.Nodup.getElem_inj_iff hL'nd).mp (hp2.trans h1.symm))
        have hq_in_r : q.1 = r ∨ q.1 = r + 1 := by
          rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hq_comp
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq_comp with hq1 | hq2
          · exact Or.inl ((List.Nodup.getElem_inj_iff hL'nd).mp (hq1.trans h1.symm))
          · exact Or.inr ((List.Nodup.getElem_inj_iff hL'nd).mp (hq2.trans h2.symm))
          · exact Or.inr ((List.Nodup.getElem_inj_iff hL'nd).mp (hq1.trans h2.symm))
          · exact Or.inl ((List.Nodup.getElem_inj_iff hL'nd).mp (hq2.trans h1.symm))
        have hq_prev : q.1 - 1 = p.1 := by omega
        have hprevK := (hidx_prop q hqSet).2 (by omega)
        have hEq : L'[q.1 - 1]'(by omega) = L'[p.1]'p.2 := by congr 1
        exact hpNotK (hK' (hEq ▸ hprevK))
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hlt_contra a b ha hb hlt haNotK hbNotK hab
      · exact hlt_contra b a hb ha hgt hbNotK haNotK hab.symm
  omega

/-! ### Section 7: Unified `G*`-Woodall Extraction (`woodall_extraction`) -/

/-- Helper: Deleting a subset of components `D_bad` (`S = K' ∪ ⋃_{j ∈ W'} comp j`) preserves
connectedness, `κ ≥ k`, `tree ≤ k + 2`, and `IsNestedCliqueStar` whenever `|K'| ≥ k + 1`,
every `j ∈ W'` has `|B j ∩ K'| ≥ k` and (if `K₂`) `|A j ∩ K'| ≥ k - 1`, and `|S| ≥ k + 1`! -/
private lemma induce_sub_connected_kappa_ncs {K' : Finset α} (hK' : K' ⊆ R.K)
    (W' : Finset R.J) (hK'ge : R.k ≤ K'.card)
    (hSge : R.k + 1 ≤ (K' ∪ W'.biUnion R.comp).card)
    (hB' : ∀ j ∈ W', R.k ≤ (R.B j ∩ K').card)
    (hA' : ∀ j ∈ W', R.isK2 j → R.k - 1 ≤ (R.A j ∩ K').card) :
    let S : Finset α := K' ∪ W'.biUnion R.comp
    let Ksub : Finset ↥(S : Set α) := Finset.univ.filter (fun v => v.1 ∈ K')
    (R.G.induce (S : Set α)).Connected ∧
      R.k ≤ vertexConnectivity (R.G.induce (S : Set α)) ∧
      IsNestedCliqueStar (R.G.induce (S : Set α)) Ksub := by
  intro S Ksub
  have hk4 := R.k_ge_four
  have hScard : R.k + 1 ≤ Fintype.card ↥(S : Set α) := by
    have hcardS : Fintype.card ↥(S : Set α) = S.card :=
      Fintype.card_of_subtype S (fun _ => Finset.mem_coe)
    rw [hcardS]; exact hSge
  have : Nontrivial ↥(S : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn_T : ∀ T : Finset ↥(S : Set α), T.card < R.k →
      ((R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ)).Connected := by
    intro T hTlt
    let TG : Finset α := T.image Subtype.val
    have hTG_card : TG.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    obtain ⟨k0, hk0K', hk0notTG⟩ : ∃ x ∈ K', x ∉ TG := by
      have hne : (K' \ TG).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter K' TG
        have h2 : (K' ∩ TG).card ≤ TG.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨x, hx⟩ := hne; exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have hk0S : k0 ∈ S := Finset.mem_union_left _ hk0K'
    have hk0notT : (⟨k0, hk0S⟩ : ↥(S : Set α)) ∉ T := fun h => hk0notTG (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨⟨k0, hk0S⟩, hk0notT⟩⟩ }
    have hto0 : ∀ z : ↥((T : Set ↥(S : Set α))ᶜ),
        ((R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ)).Reachable z ⟨⟨k0, hk0S⟩, hk0notT⟩ := by
      intro z
      have hK_to_0 : ∀ (x : α) (hxK' : x ∈ K') (hxnotT : (⟨x, Finset.mem_union_left _ hxK'⟩ : ↥(S : Set α)) ∉ T),
          ((R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ)).Reachable
            ⟨⟨x, Finset.mem_union_left _ hxK'⟩, hxnotT⟩ ⟨⟨k0, hk0S⟩, hk0notT⟩ := by
        intro x hxK' hxnotT
        by_cases hxk : x = k0
        · have : (⟨⟨x, Finset.mem_union_left _ hxK'⟩, hxnotT⟩ : ↥((T : Set ↥(S : Set α))ᶜ)) = ⟨⟨k0, hk0S⟩, hk0notT⟩ :=
            Subtype.ext (Subtype.ext hxk)
          rw [this]
        · exact SimpleGraph.Adj.reachable (R.hNCS.1 (hK' hxK') (hK' hk0K') hxk)
      rcases Finset.mem_union.mp (Finset.mem_coe.mp z.1.2) with hzK' | hzW
      · exact hK_to_0 z.1.1 hzK' z.2
      · obtain ⟨j, hjW, hzj⟩ := Finset.mem_biUnion.mp hzW
        have hreach_U : ∀ (huNotT : (⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩ : ↥(S : Set α)) ∉ T),
            ((R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ)).Reachable
              ⟨⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩, huNotT⟩
              ⟨⟨k0, hk0S⟩, hk0notT⟩ := by
          intro huNotT
          have hne : ((R.B j ∩ K') \ TG).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.card_sdiff_add_card_inter (R.B j ∩ K') TG
            have h2 : ((R.B j ∩ K') ∩ TG).card ≤ TG.card := Finset.card_le_card Finset.inter_subset_right
            have h3 := hB' j hjW; omega)
          obtain ⟨x, hx⟩ := hne
          have hxB := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
          have hxK' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
          have hxnotT : (⟨x, Finset.mem_union_left _ hxK'⟩ : ↥(S : Set α)) ∉ T :=
            fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
          exact (SimpleGraph.Adj.reachable (G := (R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ))
            (u := ⟨⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩, huNotT⟩)
            (v := ⟨⟨x, Finset.mem_union_left _ hxK'⟩, hxnotT⟩)
            (Finset.mem_filter.mp hxB).2).trans (hK_to_0 x hxK' hxnotT)
        rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hzj
        rcases hzj with hzU | hzV
        · have hz_eq : z = ⟨⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩,
              by convert z.2 using 1; exact Subtype.ext hzU.symm⟩ := Subtype.ext (Subtype.ext hzU)
          rw [hz_eq]; exact hreach_U _
        · by_cases hjK2 : R.isK2 j
          · by_cases huT : (⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩ : ↥(S : Set α)) ∈ T
            · -- `repU j ∈ T` so `repU j ∈ TG` (and `repU j ∉ K'`), hence `|(A j ∩ K') ∩ TG| ≤ TG.card - 1 < k - 1 ≤ |A j ∩ K'|`!
              have huTG : R.repU j ∈ TG := Finset.mem_image.mpr ⟨_, huT, rfl⟩
              have huNotAK : R.repU j ∉ R.A j ∩ K' := fun h => R.repU_not_mem_K j (hK' (Finset.mem_inter.mp h).2)
              have hne : ((R.A j ∩ K') \ TG).Nonempty := Finset.card_pos.mp (by
                have h1 := Finset.card_sdiff_add_card_inter (R.A j ∩ K') TG
                have hsub : (R.A j ∩ K') ∩ TG ⊆ TG.erase (R.repU j) := fun y hy =>
                  Finset.mem_erase.mpr ⟨fun heq => huNotAK (heq ▸ (Finset.mem_inter.mp hy).1), (Finset.mem_inter.mp hy).2⟩
                have h2 := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem huTG] at h2
                have h3 := hA' j hjW hjK2; omega)
              obtain ⟨x, hx⟩ := hne
              have hxA := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1
              have hxK' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
              have hxnotT : (⟨x, Finset.mem_union_left _ hxK'⟩ : ↥(S : Set α)) ∉ T :=
                fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
              exact (SimpleGraph.Adj.reachable (G := (R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ))
                (u := z) (v := ⟨⟨x, Finset.mem_union_left _ hxK'⟩, hxnotT⟩)
                (show R.G.Adj z.1.1 x from hzV ▸ (Finset.mem_filter.mp hxA).2)).trans (hK_to_0 x hxK' hxnotT)
            · exact (SimpleGraph.Adj.reachable (G := (R.G.induce (S : Set α)).induce ((T : Set ↥(S : Set α))ᶜ))
                (v := ⟨⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩, huT⟩)
                (show R.G.Adj z.1.1 (R.repU j) from hzV ▸ (R.repU_adj_repV j hjK2).symm)).trans (hreach_U huT)
          · have hzU : z.1.1 = R.repU j := hzV.trans (R.repV_eq_repU_of_not_isK2 j hjK2)
            have hz_eq : z = ⟨⟨R.repU j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjW, R.repU_mem_comp j⟩)⟩,
                by convert z.2 using 1; exact Subtype.ext hzU.symm⟩ := Subtype.ext (Subtype.ext hzU)
            rw [hz_eq]; exact hreach_U _
    exact (hto0 a).trans (hto0 b).symm
  have hconn' : (R.G.induce (S : Set α)).Connected := by
    have h0 := hconn_T ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h0
    exact (R.G.induce (S : Set α)).induceUnivIso.connected_iff.mp h0
  have hκ' : R.k ≤ vertexConnectivity (R.G.induce (S : Set α)) :=
    card_le_vertexConnectivity_of_forall_connected (by omega) hconn_T
  have hNCS' : IsNestedCliqueStar (R.G.induce (S : Set α)) Ksub := by
    refine ⟨fun a ha b hb hab => R.hNCS.1 (hK' (Finset.mem_filter.mp ha).2) (hK' (Finset.mem_filter.mp hb).2)
        (fun h => hab (Subtype.ext h)), ?_, ?_⟩
    · intro x y hreach hxy
      have hxNotK : x.1.1 ∉ R.K := fun hK => by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp x.1.2) with h | h
        · exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK
      have hyNotK : y.1.1 ∉ R.K := fun hK => by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp y.1.2) with h | h
        · exact y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK
      have hreachH : R.H.Reachable ⟨x.1.1, hxNotK⟩ ⟨y.1.1, hyNotK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((R.G.induce (S : Set α)).induce ((Ksub : Set ↥(S : Set α))ᶜ)) →g R.H :=
          { toFun := fun z => ⟨z.1.1, fun hK => by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp z.1.2) with h | h
              · exact z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      exact R.hNCS.2.1 ⟨x.1.1, hxNotK⟩ ⟨y.1.1, hyNotK⟩ hreachH (fun h => hxy (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))
    · intro x y hreach
      have hxNotK : x.1.1 ∉ R.K := fun hK => by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp x.1.2) with h | h
        · exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK
      have hyNotK : y.1.1 ∉ R.K := fun hK => by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp y.1.2) with h | h
        · exact y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK
      have hreachH : R.H.Reachable ⟨x.1.1, hxNotK⟩ ⟨y.1.1, hyNotK⟩ := by
        obtain ⟨p⟩ := hreach
        let f : ((R.G.induce (S : Set α)).induce ((Ksub : Set ↥(S : Set α))ᶜ)) →g R.H :=
          { toFun := fun z => ⟨z.1.1, fun hK => by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp z.1.2) with h | h
              · exact z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hc).2.choose hK⟩
            map_rel' := fun h => h }
        exact ⟨p.map f⟩
      rcases R.hNCS.2.2 ⟨x.1.1, hxNotK⟩ ⟨y.1.1, hyNotK⟩ hreachH with h1 | h2
      · exact Or.inl (fun z hz => h1 z.1 (hK' (Finset.mem_filter.mp hz).2))
      · exact Or.inr (fun z hz => h2 z.1 (hK' (Finset.mem_filter.mp hz).2))
  exact ⟨hconn', hκ', hNCS'⟩

/-- **Unified `G*`-Woodall Extraction (`woodall_extraction`)**:
In ANY reduced non-traceable graph `R`, there exist `Y : Finset R.J` and `X ⊆ R.K` such that:
1. `1 ≤ Y.card` and `Y.card < R.n`,
2. `R.k ≤ X.card` and `X.card ≤ R.n - 2` (and `X.card < R.m`),
3. `2 * X.card + 2 ≤ R.n + Y.card`,
4. Every singleton `j ∈ J₁` satisfies `(R.B j).card ≤ X.card`,
5. Every `j ∈ Y` satisfies:
   - if `¬R.isK2 j`: `R.B j ⊆ X`,
   - if `R.isK2 j`: `R.A j ⊆ X ∧ 1 ≤ (R.C j ∩ X).card`! -/
private lemma woodall_extraction :
    ∃ (Y : Finset R.J) (X : Finset α),
      X ⊆ R.K ∧
      1 ≤ Y.card ∧ Y.card < R.n ∧
      R.k ≤ X.card ∧ X.card ≤ R.n - 2 ∧ X.card < R.m ∧
      2 * X.card + 2 ≤ R.n + Y.card ∧
      (∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ X.card) ∧
      (∀ j ∈ Y, (¬R.isK2 j → R.B j ⊆ X) ∧ (R.isK2 j → R.A j ⊆ X ∧ 1 ≤ (R.C j ∩ X).card)) := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hnm := R.n_lt_m
  have hn2 := R.n_ge_two
  -- Pick `jStar`: argmax `|B j|` over `J₁` if `J₁.Nonempty`, else any `j : R.J`!
  let J1 : Finset R.J := Finset.univ.filter (fun j => ¬R.isK2 j)
  obtain ⟨jStar, hjStar_max⟩ : ∃ jStar : R.J, ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ (R.B jStar).card ∧ ¬R.isK2 jStar := by
    by_cases hJ1 : J1.Nonempty
    · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image J1 (fun j => (R.B j).card) hJ1
      exact ⟨j0, fun j hj => ⟨hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), (Finset.mem_filter.mp hj0).2⟩⟩
    · obtain ⟨j0⟩ := Fintype.card_pos_iff.mp (by dsimp only [n] at hn2; omega : 0 < Fintype.card R.J)
      exact ⟨j0, fun j hj => (hJ1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim⟩
  -- Build Hamiltonian path of `G - comp jStar` via `R.hmin`!
  let W' : Finset R.J := Finset.univ.erase jStar
  let S : Finset α := R.K ∪ W'.biUnion R.comp
  have hS_lt : S.card < Fintype.card α := by
    have huNotS : R.repU jStar ∉ S := fun h => by
      rcases Finset.mem_union.mp h with hK | hW
      · exact R.repU_not_mem_K jStar hK
      · obtain ⟨j, hjW, hmem⟩ := Finset.mem_biUnion.mp hW
        exact Finset.disjoint_left.mp (R.comp_disjoint (Finset.mem_erase.mp hjW).1) hmem (R.repU_mem_comp jStar)
    have hsub : S ⊆ Finset.univ.erase (R.repU jStar) := fun v hv =>
      Finset.mem_erase.mpr ⟨fun heq => huNotS (heq ▸ hv), Finset.mem_univ v⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr R.hNT.to_nonempty
    omega
  obtain ⟨hSconn, hSκ, hSNCS⟩ := R.induce_sub_connected_kappa_ncs (Finset.Subset.refl _) W'
    (by change 2 * R.k ≤ R.K.card at h2k; omega)
    (by have : R.K.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
        change 2 * R.k ≤ R.K.card at h2k
        change R.k + 1 ≤ S.card; omega)
    (fun j _ => by rw [Finset.inter_eq_left.mpr (R.B_subset_K j)]; exact R.k_le_card_B j)
    (fun j _ hj => by rw [Finset.inter_eq_left.mpr (R.A_subset_K j), R.card_A_eq_of_isK2 j hj])
  have hS2 : 2 ≤ S.card := by
    have : R.K.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
    change 2 * R.k ≤ R.K.card at h2k; omega
  have hStree : largestInducedTreeSize (R.G.induce (S : Set α)) - 2 ≤ vertexConnectivity (R.G.induce (S : Set α)) := by
    have h1 := largestInducedTreeSize_induce_le R.G (S : Set α)
    have h2 := R.tree_le_k_add_two
    have hSκ' : R.k ≤ vertexConnectivity (R.G.induce (S : Set α)) := hSκ
    omega
  have hhamS : HasHamiltonianPath (R.G.induce (S : Set α)) :=
    R.hmin S (Finset.univ.filter (fun v => v.1 ∈ R.K)) hS2 hS_lt hSconn hStree hSNCS
  obtain ⟨L0, _, hL0nd, hL0ch, hL0mem⟩ := nucs_hamPath_induce_finset_to_chain hhamS
  have hL0cov : ∀ v, v ∈ L0 ↔ v ∈ R.K ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => by
    rw [hL0mem, Finset.mem_union, Finset.mem_biUnion]
  obtain ⟨L, hLnd, hLch, hLmem, hcontig⟩ := R.merge_split_K2 (Finset.Subset.refl _) W' hL0nd hL0ch hL0cov
  have hLcov : ∀ v, v ∈ L ↔ v ∈ R.K ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => (hLmem v).trans (hL0cov v)
  -- Build path-matched `z : R.J → ↥R.K`: for each `K₂`-component `j`, if `repU j` has an `L`-neighbor `x ∈ C j`, pick it!
  obtain ⟨zDef, hzDef⟩ := R.exists_validZ
  let adjOnL (u x : α) : Prop :=
    ∃ (i : ℕ) (hi : i + 1 < L.length), (L[i]'(by omega) = u ∧ L[i + 1] = x) ∨ (L[i]'(by omega) = x ∧ L[i + 1] = u)
  let z : R.J → ↥R.K := fun j =>
    if h : R.isK2 j ∧ ∃ x ∈ R.C j, adjOnL (R.repU j) x then
      ⟨h.2.choose, R.C_subset_K j h.2.choose_spec.1⟩
    else zDef j
  have hz : R.IsValidZ z := by
    intro j hj
    dsimp only [z]
    split_ifs with h
    · exact h.2.choose_spec.1
    · exact hzDef j hj
  -- Key property: if `j ∈ W'`, `R.isK2 j`, and `x ∈ R.K` is `L`-adjacent to `R.repU j`, then `x ∈ R.Bstar z j`!
  have hL_nb_Bstar : ∀ j ∈ W', ∀ x ∈ R.K, adjOnL (R.repU j) x → x ∈ R.Bstar z j := by
    intro j hjW x hxK ⟨i, hi, hor⟩
    have hux : R.G.Adj (R.repU j) x := by
      have hadj := List.isChain_iff_getElem.mp hLch i hi
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hadj
      · exact (h1 ▸ h2 ▸ hadj).symm
    have hxB : x ∈ R.B j := Finset.mem_filter.mpr ⟨hxK, hux⟩
    by_cases hjK2 : R.isK2 j
    · by_cases hxA : x ∈ R.A j
      · simp only [Bstar, hjK2, ↓reduceIte]; exact Finset.mem_insert_of_mem hxA
      · have hxC : x ∈ R.C j := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        have hex : R.isK2 j ∧ ∃ y ∈ R.C j, adjOnL (R.repU j) y := ⟨hjK2, x, hxC, i, hi, hor⟩
        -- Because `j` is contiguous on `L`, `repU j` has AT MOST ONE `L`-neighbor `≠ repV j`!
        obtain ⟨r, hr, hpair⟩ := hcontig j hjW hjK2
        have huniq_L : ∀ y : α, y ≠ R.repV j → adjOnL (R.repU j) y → y = x := by
          intro y hyv ⟨i', hi', hor'⟩
          -- Both `(i, i+1)` and `(i', i'+1)` contain `repU j` and do NOT contain `repV j`!
          have hx_ne_v : x ≠ R.repV j := fun h => R.repV_not_mem_K j (h ▸ hxK)
          rcases hpair with ⟨hrU, hrV⟩ | ⟨hrV, hrU⟩
          · -- `L[r] = repU j, L[r+1] = repV j`! Any `L`-neighbor of `repU j` `≠ repV j` MUST be `L[r - 1]`!
            have hi_r : (i = r ∧ L[i + 1] = x) ∨ (i + 1 = r ∧ L[i]'(by omega) = x) := by
              rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h1.trans hrU.symm), h2⟩
              · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrU.symm), h1⟩
            have hi_eq : i + 1 = r ∧ L[i]'(by omega) = x := hi_r.resolve_left (fun ⟨h1, h2⟩ => hx_ne_v (h2.symm.trans (by simpa [h1] using hrV)))
            have hi'_r : (i' = r ∧ L[i' + 1] = y) ∨ (i' + 1 = r ∧ L[i']'(by omega) = y) := by
              rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h1.trans hrU.symm), h2⟩
              · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrU.symm), h1⟩
            have hi'_eq : i' + 1 = r ∧ L[i']'(by omega) = y := hi'_r.resolve_left (fun ⟨h1, h2⟩ => hyv (h2.symm.trans (by simpa [h1] using hrV)))
            have hii' : i' = i := by omega
            rw [← hi'_eq.2, ← hi_eq.2]; congr 1
          · -- `L[r] = repV j, L[r+1] = repU j`! Any `L`-neighbor of `repU j` `≠ repV j` MUST be `L[r + 2]`!
            have hi_r : (i = r + 1 ∧ L[i + 1] = x) ∨ (i + 1 = r + 1 ∧ L[i]'(by omega) = x) := by
              rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h1.trans hrU.symm), h2⟩
              · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrU.symm), h1⟩
            have hi_eq : i = r + 1 ∧ L[i + 1] = x := hi_r.resolve_right (fun ⟨h1, h2⟩ => hx_ne_v (h2.symm.trans (by
              have : i = r := by omega
              simpa [this] using hrV)))
            have hi'_r : (i' = r + 1 ∧ L[i' + 1] = y) ∨ (i' + 1 = r + 1 ∧ L[i']'(by omega) = y) := by
              rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h1.trans hrU.symm), h2⟩
              · exact Or.inr ⟨(List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrU.symm), h1⟩
            have hi'_eq : i' = r + 1 ∧ L[i' + 1] = y := hi'_r.resolve_right (fun ⟨h1, h2⟩ => hyv (h2.symm.trans (by
              have : i' = r := by omega
              simpa [this] using hrV)))
            have hii' : i' = i := by omega
            rw [← hi'_eq.2, ← hi_eq.2]; congr 1; omega
        have hchoose_eq : hex.2.choose = x :=
          huniq_L hex.2.choose (fun h => R.repV_not_mem_K j (h ▸ R.C_subset_K j hex.2.choose_spec.1)) hex.2.choose_spec.2
        simp only [Bstar, hjK2, ↓reduceIte, z, hex, hchoose_eq]
        exact Finset.mem_insert_self _ _
    · simpa [Bstar, hjK2] using hxB
  -- Contract `L` into a Hamiltonian path of `(R.splitSubgraph z).induce ({Sum.inr jStar}ᶜ)`!
  have hham_del : HasHamiltonianPath ((R.splitSubgraph z).induce ({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J))) := by
    let isDropV (v : α) : Bool := decide (∃ j : R.J, R.isK2 j ∧ v = R.repV j)
    let Lkeep : List α := L.filter (fun v => !isDropV v)
    have hLkeep_nd : Lkeep.Nodup := hLnd.filter _
    -- Every vertex of `Lkeep` is either in `R.K` or equals `R.repU j` for some `j ∈ W'`, and all `j ∈ W'` appear!
    have hLkeep_mem : ∀ v, v ∈ Lkeep ↔ v ∈ R.K ∨ ∃ j ∈ W', v = R.repU j := by
      intro v; simp only [Lkeep, List.mem_filter, Bool.not_eq_true', isDropV, decide_eq_false_iff_not, hLcov]
      constructor
      · rintro ⟨hK | ⟨j, hjW, hjc⟩, hnotV⟩
        · exact Or.inl hK
        · right; refine ⟨j, hjW, ?_⟩
          rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hjc
          rcases hjc with rfl | rfl
          · rfl
          · by_cases hjK2 : R.isK2 j
            · exact (hnotV ⟨j, hjK2, rfl⟩).elim
            · exact R.repV_eq_repU_of_not_isK2 j hjK2
      · rintro (hK | ⟨j, hjW, rfl⟩)
        · exact ⟨Or.inl hK, fun ⟨j, _, heq⟩ => R.repV_not_mem_K j (heq ▸ hK)⟩
        · refine ⟨Or.inr ⟨j, hjW, R.repU_mem_comp j⟩, fun ⟨j', hj'K2, heq⟩ => ?_⟩
          by_cases hjj' : j = j'
          · subst hjj'; exact (R.isK2_iff_ne j).mp hj'K2 heq
          · exact Finset.disjoint_left.mp (R.comp_disjoint hjj') (R.repU_mem_comp j) (heq ▸ R.repV_mem_comp j')
    -- Any two consecutive elements `a, b` of `Lkeep` map to adjacent vertices of `splitSubgraph z`!
    let toQ (v : α) : ↥R.K ⊕ R.J :=
      if hv : v ∈ R.K then Sum.inl ⟨v, hv⟩ else Sum.inr (R.H.connectedComponentMk ⟨v, hv⟩)
    have htoQ_inj : ∀ a ∈ Lkeep, ∀ b ∈ Lkeep, toQ a = toQ b → a = b := by
      intro a ha b hb heq
      rcases (hLkeep_mem a).mp ha with haK | ⟨ja, _, rfl⟩ <;>
        rcases (hLkeep_mem b).mp hb with hbK | ⟨jb, _, rfl⟩
      · simp only [toQ, haK, hbK, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq; exact heq
      · simp only [toQ, haK, R.repU_not_mem_K jb, ↓reduceDIte] at heq; exact (Sum.inl_ne_inr heq).elim
      · simp only [toQ, R.repU_not_mem_K ja, hbK, ↓reduceDIte] at heq; exact (Sum.inr_ne_inl heq).elim
      · simp only [toQ, R.repU_not_mem_K ja, R.repU_not_mem_K jb, ↓reduceDIte, Sum.inr.injEq, R.repU_comp] at heq
        rw [heq]
    have hLkeep_adj : Lkeep.IsChain (fun a b => (R.splitSubgraph z).Adj (toQ a) (toQ b)) := by
      -- Clean 20-line induction using ONLY: no two `isDropV` vertices are consecutive in `M`!
      have hno2drop : ∀ (M : List α), M.IsChain R.G.Adj →
          ∀ (t : ℕ) (ht : t + 1 < (M.filter (fun v => !isDropV v)).length),
            let a := (M.filter (fun v => !isDropV v))[t]'(by omega)
            let b := (M.filter (fun v => !isDropV v))[t + 1]'ht
            (∃ (i : ℕ) (hi : i + 1 < M.length), M[i]'(by omega) = a ∧ M[i + 1] = b) ∨
            (∃ (i : ℕ) (hi : i + 2 < M.length) (j : R.J), R.isK2 j ∧
              M[i]'(by omega) = a ∧ M[i + 1]'(by omega) = R.repV j ∧ M[i + 2] = b) := by
        intro M
        induction M with
        | nil => intro _ t ht; simp at ht
        | cons x xs ih =>
          intro hMch t ht
          have hxs_ch : xs.IsChain R.G.Adj := (List.isChain_cons.mp hMch).2
          by_cases hx : isDropV x = true
          · have hflt : (x :: xs).filter (fun v => !isDropV v) = xs.filter (fun v => !isDropV v) := by
              simp [hx]
            simp only [hflt] at ht ⊢
            rcases ih hxs_ch t ht with ⟨i, hi, h1, h2⟩ | ⟨i, hi, j, hj, h1, h2, h3⟩
            · exact Or.inl ⟨i + 1, by simp; omega, h1, h2⟩
            · exact Or.inr ⟨i + 1, by simp; omega, j, hj, h1, h2, h3⟩
          · have hxf : isDropV x = false := Bool.eq_false_iff.mpr hx
            have hflt : (x :: xs).filter (fun v => !isDropV v) = x :: xs.filter (fun v => !isDropV v) := by
              simp [hxf]
            simp only [hflt] at ht ⊢
            cases t with
            | zero =>
              -- Look at `xs`!
              cases xs with
              | nil => simp at ht
              | cons y ys =>
                by_cases hy : isDropV y = true
                · have hyex : ∃ j : R.J, R.isK2 j ∧ y = R.repV j := by simpa [isDropV] using hy
                  obtain ⟨j, hjK2, rfl⟩ := hyex
                  cases ys with
                  | nil => simp [hy] at ht
                  | cons w ws =>
                    have hvw : R.G.Adj (R.repV j) w := (List.isChain_cons_cons.mp hxs_ch).1
                    have hwNotDrop : isDropV w = false := by
                      rw [Bool.eq_false_iff]; intro hw
                      obtain ⟨j', hj'K2, rfl⟩ : ∃ j' : R.J, R.isK2 j' ∧ w = R.repV j' := by simpa [isDropV] using hw
                      by_cases hjj' : j = j'
                      · subst hjj'; exact R.G.loopless.irrefl _ hvw
                      · exact R.not_adj_of_diff_comp hjj' (R.repV_mem_comp j) (R.repV_mem_comp j') hvw
                    refine Or.inr ⟨0, by simp, j, hjK2, rfl, rfl, ?_⟩
                    simp [hy, hwNotDrop]
                · have hyf : isDropV y = false := Bool.eq_false_iff.mpr hy
                  refine Or.inl ⟨0, by simp, rfl, ?_⟩
                  simp [hyf]
            | succ t' =>
              rcases ih hxs_ch t' (by simpa using ht) with ⟨i, hi, h1, h2⟩ | ⟨i, hi, j, hj, h1, h2, h3⟩
              · exact Or.inl ⟨i + 1, by simp; omega, h1, h2⟩
              · exact Or.inr ⟨i + 1, by simp; omega, j, hj, h1, h2, h3⟩
      rw [List.isChain_iff_getElem]
      intro t ht
      set a := Lkeep[t]'(by omega)
      set b := Lkeep[t + 1]'ht
      have ha_mem : a ∈ Lkeep := List.getElem_mem (by omega)
      have hb_mem : b ∈ Lkeep := List.getElem_mem ht
      have hab_ne : a ≠ b := fun h => by have := (List.Nodup.getElem_inj_iff hLkeep_nd).mp h; omega
      rcases hno2drop L hLch t ht with ⟨i, hi, h1, h2⟩ | ⟨i, hi, j, hjK2, h1, h2, h3⟩
      · have h1' : L[i]'(by omega) = a := h1
        have h2' : L[i + 1]'hi = b := h2
        have hab_G : R.G.Adj a b := h1' ▸ h2' ▸ List.isChain_iff_getElem.mp hLch i hi
        rcases (hLkeep_mem a).mp ha_mem with haK | ⟨ja, hjaW, haU⟩ <;>
          rcases (hLkeep_mem b).mp hb_mem with hbK | ⟨jb, hjbW, hbU⟩
        · simp only [toQ, haK, hbK, ↓reduceDIte, splitSubgraph]
          exact fun h => hab_ne (congrArg Subtype.val h)
        · simp only [toQ, haK, hbU ▸ R.repU_not_mem_K jb, ↓reduceDIte, splitSubgraph]
          have hcomp : R.H.connectedComponentMk ⟨b, hbU ▸ R.repU_not_mem_K jb⟩ = jb := by
            have := R.repU_comp jb; convert this using 2; exact Subtype.ext hbU
          rw [hcomp]
          exact hL_nb_Bstar jb hjbW a haK ⟨i, hi, Or.inr ⟨h1', h2'.trans hbU⟩⟩
        · simp only [toQ, haU ▸ R.repU_not_mem_K ja, hbK, ↓reduceDIte, splitSubgraph]
          have hcomp : R.H.connectedComponentMk ⟨a, haU ▸ R.repU_not_mem_K ja⟩ = ja := by
            have := R.repU_comp ja; convert this using 2; exact Subtype.ext haU
          rw [hcomp]
          exact hL_nb_Bstar ja hjaW b hbK ⟨i, hi, Or.inl ⟨h1'.trans haU, h2'⟩⟩
        · exfalso
          by_cases hjj : ja = jb
          · exact hab_ne (haU.trans (hjj ▸ hbU.symm))
          · exact R.not_adj_of_diff_comp hjj (haU ▸ R.repU_mem_comp ja) (hbU ▸ R.repU_mem_comp jb) hab_G
      · -- `L[i] = a, L[i + 1] = repV j, L[i + 2] = b`!
        have h1' : L[i]'(by omega) = a := h1
        have h3' : L[i + 2]'hi = b := h3
        have hjW : j ∈ W' := by
          rcases (hLcov (R.repV j)).mp (h2 ▸ List.getElem_mem (by omega)) with hK | ⟨j', hj'W, hj'c⟩
          · exact (R.repV_not_mem_K j hK).elim
          · by_cases hjj' : j = j'
            · exact hjj' ▸ hj'W
            · exact (Finset.disjoint_left.mp (R.comp_disjoint hjj') (R.repV_mem_comp j) hj'c).elim
        have hav_G : R.G.Adj a (R.repV j) := h1' ▸ h2 ▸ List.isChain_iff_getElem.mp hLch i (by omega)
        have hvb_G : R.G.Adj (R.repV j) b := h2 ▸ h3' ▸ List.isChain_iff_getElem.mp hLch (i + 1) hi
        -- Since `j` is contiguous on `L`, either `a = repU j` (and `b ∈ A j`) or `b = repU j` (and `a ∈ A j`)!
        obtain ⟨r, hr, hpair⟩ := hcontig j hjW hjK2
        have hor_ab : (a = R.repU j ∧ b ∈ R.K) ∨ (b = R.repU j ∧ a ∈ R.K) := by
          rcases hpair with ⟨hrU, hrV⟩ | ⟨hrV, hrU⟩
          · have hi1 : i + 1 = r + 1 := (List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrV.symm)
            have haU : a = R.repU j := by rw [← h1', ← hrU]; congr 1; omega
            have hbK : b ∈ R.K := by
              rcases R.adj_comp_mem_K_or_same (R.repV_mem_comp j) hvb_G with hK | hsame
              · exact hK
              · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
                rcases hsame with h | h
                · exact (hab_ne (haU.trans h.symm)).elim
                · exact (R.G.loopless.irrefl _ (h ▸ hvb_G)).elim
            exact Or.inl ⟨haU, hbK⟩
          · have hi1 : i + 1 = r := (List.Nodup.getElem_inj_iff hLnd).mp (h2.trans hrV.symm)
            have hbU : b = R.repU j := by rw [← h3', ← hrU]; congr 1; omega
            have haK : a ∈ R.K := by
              rcases R.adj_comp_mem_K_or_same (R.repV_mem_comp j) hav_G.symm with hK | hsame
              · exact hK
              · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
                rcases hsame with h | h
                · exact (hab_ne (h.trans hbU.symm)).elim
                · exact (R.G.loopless.irrefl _ (h ▸ hav_G)).elim
            exact Or.inr ⟨hbU, haK⟩
        rcases hor_ab with ⟨haU, hbK⟩ | ⟨hbU, haK⟩
        · simp only [toQ, haU ▸ R.repU_not_mem_K j, hbK, ↓reduceDIte, splitSubgraph]
          have hcomp : R.H.connectedComponentMk ⟨a, haU ▸ R.repU_not_mem_K j⟩ = j := by
            have := R.repU_comp j; convert this using 2; exact Subtype.ext haU
          rw [hcomp]
          simp only [Bstar, hjK2, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbK, hvb_G⟩)
        · simp only [toQ, haK, hbU ▸ R.repU_not_mem_K j, ↓reduceDIte, splitSubgraph]
          have hcomp : R.H.connectedComponentMk ⟨b, hbU ▸ R.repU_not_mem_K j⟩ = j := by
            have := R.repU_comp j; convert this using 2; exact Subtype.ext hbU
          rw [hcomp]
          simp only [Bstar, hjK2, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haK, hav_G.symm⟩)
    -- Map `Lkeep` into `↥({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J))`!
    have htoQ_ne : ∀ v ∈ Lkeep, toQ v ≠ Sum.inr jStar := by
      intro v hv heq
      rcases (hLkeep_mem v).mp hv with hK | ⟨j, hjW, rfl⟩
      · simp only [toQ, hK, ↓reduceDIte] at heq; exact Sum.inl_ne_inr heq
      · simp only [toQ, R.repU_not_mem_K j, ↓reduceDIte, Sum.inr.injEq, R.repU_comp] at heq
        exact (Finset.mem_erase.mp hjW).1 heq
    let Lsub : List ↥({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J)) :=
      Lkeep.attach.map (fun x => ⟨toQ x.1, Set.mem_compl_singleton_iff.mpr (htoQ_ne x.1 x.2)⟩)
    have hLsub_nd : Lsub.Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => Subtype.ext (htoQ_inj a.1 a.2 b.1 b.2 (congrArg Subtype.val hab)))
        (List.nodup_attach.mpr hLkeep_nd)
    have hLsub_ch : Lsub.IsChain ((R.splitSubgraph z).induce ({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J))).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hlen : Lsub.length = Lkeep.length := by simp [Lsub]
      have h1 := List.isChain_iff_getElem.mp hLkeep_adj i (by omega)
      simpa [Lsub] using h1
    have hLsub_cov : ∀ v : ↥({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J)), v ∈ Lsub := by
      intro ⟨q, hq⟩
      cases q with
      | inl kx =>
        have hmem : kx.1 ∈ Lkeep := (hLkeep_mem kx.1).mpr (Or.inl kx.2)
        refine List.mem_map.mpr ⟨⟨kx.1, hmem⟩, List.mem_attach _ _, Subtype.ext ?_⟩
        simp [toQ, kx.2]
      | inr j =>
        have hjne : j ≠ jStar := fun h => hq (Set.mem_singleton_iff.mpr (congrArg Sum.inr h))
        have hmem : R.repU j ∈ Lkeep := (hLkeep_mem _).mpr (Or.inr ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩, rfl⟩)
        refine List.mem_map.mpr ⟨⟨R.repU j, hmem⟩, List.mem_attach _ _, Subtype.ext ?_⟩
        simp [toQ, R.repU_not_mem_K j, R.repU_comp j]
    have : Nonempty ↥({Sum.inr jStar}ᶜ : Set (↥R.K ⊕ R.J)) := by
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by change 2 * R.k ≤ R.K.card at h2k; omega : 0 < R.K.card)
      exact ⟨⟨Sum.inl ⟨k0, hk0⟩, Set.mem_compl_singleton_iff.mpr Sum.inl_ne_inr⟩⟩
    exact hasHamiltonianPath_of_chain Lsub hLsub_nd hLsub_ch hLsub_cov
  -- Apply black-box `split_woodall_segment_bound` to `R.splitSubgraph z`!
  have hNT_Q : Nontrivial (↥R.K ⊕ R.J) := by
    have hcard : 2 ≤ Fintype.card (↥R.K ⊕ R.J) := by
      rw [Fintype.card_sum, Fintype.card_coe]; dsimp only [n] at hn2; omega
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨Ys, hYsSub, hjStarYs, hXlt_Q, hseg_Q⟩ :=
    split_woodall_segment_bound (R.splitSubgraph_isSplit z) (by rw [R.card_Is]; exact hn2)
      (by rw [R.card_Is, R.card_Ks]; exact hnm) (R.splitSubgraph_not_ham hz)
      (Finset.mem_image.mpr ⟨jStar, Finset.mem_univ _, rfl⟩) hham_del
  let Y : Finset R.J := Finset.univ.filter (fun j => Sum.inr j ∈ Ys)
  let X : Finset α := R.K.filter (fun x => ∃ j ∈ Y, x ∈ R.Bstar z j)
  have hYcard : Y.card = Ys.card := by
    refine Finset.card_bij (fun j _ => Sum.inr j) (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Sum.inr.inj h) (fun v hv => ?_)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hYsSub hv)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hXcard : X.card = (splitNbhdK (R.splitSubgraph z) R.Ks Ys).card := by
    refine Finset.card_bij (fun x hx => Sum.inl ⟨x, (Finset.mem_filter.mp hx).1⟩)
      (fun x hx => ?_) (fun _ _ _ _ h => congrArg Subtype.val (Sum.inl.inj h)) (fun v hv => ?_)
    · obtain ⟨hxK, j, hjY, hxBs⟩ := Finset.mem_filter.mp hx
      refine mem_splitNbhdK.mpr ⟨Finset.mem_image.mpr ⟨⟨x, hxK⟩, Finset.mem_univ _, rfl⟩,
        Sum.inr j, (Finset.mem_filter.mp hjY).2, hxBs⟩
    · obtain ⟨hvKs, u, huYs, hadj⟩ := mem_splitNbhdK.mp hv
      obtain ⟨kx, _, rfl⟩ := Finset.mem_image.mp hvKs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hYsSub huYs)
      exact ⟨kx.1, Finset.mem_filter.mpr ⟨kx.2, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huYs⟩, hadj⟩, rfl⟩
  have hjStarY : jStar ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjStarYs⟩
  have hXsub : X ⊆ R.K := Finset.filter_subset _ _
  have hBstar_sub_X : ∀ j ∈ Y, R.Bstar z j ⊆ X := fun j hj x hx =>
    Finset.mem_filter.mpr ⟨R.Bstar_subset_K hz j hx, j, hj, hx⟩
  have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr ⟨jStar, hjStarY⟩
  have hXk : R.k ≤ X.card := le_trans (R.k_le_card_Bstar hz jStar) (Finset.card_le_card (hBstar_sub_X jStar hjStarY))
  have hXlt : X.card < R.m := by rw [hXcard, ← R.card_Ks]; exact hXlt_Q
  have hseg : 2 * X.card + 2 ≤ R.n + Y.card := by
    rw [hXcard, hYcard, ← R.card_Is]; exact hseg_Q
  -- Prove `Y.card < R.n` (by contradiction: if `Y = univ`, delete `x0 ∈ K \ X`, get HamPath of `G - x0`, reinsert `x0`!)
  have hYlt : Y.card < R.n := by
    by_contra hge
    have hYuniv : Y = Finset.univ := Finset.eq_univ_of_card Y (by
      have hle : Y.card ≤ Fintype.card R.J := by simpa using Finset.card_le_univ Y
      dsimp only [n] at hge; omega)
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hXsub]
      change X.card < R.K.card at hXlt; omega : 0 < (R.K \ X).card)
    have hx0K := (Finset.mem_sdiff.mp hx0).1
    have hx0NotX := (Finset.mem_sdiff.mp hx0).2
    have hx0_not_Bstar : ∀ j : R.J, x0 ∉ R.Bstar z j := fun j hm =>
      hx0NotX (hBstar_sub_X j (hYuniv.symm ▸ Finset.mem_univ j) hm)
    let K0 : Finset α := R.K.erase x0
    let S0 : Finset α := K0 ∪ (Finset.univ : Finset R.J).biUnion R.comp
    have hK0card : K0.card = R.m - 1 := Finset.card_erase_of_mem hx0K
    have hx0NotS0 : x0 ∉ S0 := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h2; exact (Finset.mem_filter.mp hc).2.choose hx0K
    have hS0_eq : S0 = Finset.univ.erase x0 := by
      ext v; simp only [S0, K0, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro (⟨hne, _⟩ | ⟨j, hjc⟩)
        · exact hne
        · exact fun heq => (Finset.mem_filter.mp hjc).2.choose (heq ▸ hx0K)
      · intro hne
        by_cases hvK : v ∈ R.K
        · exact Or.inl ⟨hne, hvK⟩
        · exact Or.inr ⟨R.H.connectedComponentMk ⟨v, hvK⟩, R.mem_comp_of_not_mem_K hvK⟩
    have hS0_lt : S0.card < Fintype.card α := by
      rw [hS0_eq, Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ]
      have := Fintype.card_pos_iff.mpr R.hNT.to_nonempty; omega
    obtain ⟨hS0conn, hS0κ, hS0NCS⟩ := R.induce_sub_connected_kappa_ncs (Finset.erase_subset x0 R.K)
      Finset.univ (by change R.k ≤ K0.card; rw [hK0card]; omega)
      (by have : K0.card ≤ S0.card := Finset.card_le_card Finset.subset_union_left
          change R.k + 1 ≤ S0.card; rw [hK0card] at this; omega)
      (fun j _ => by
        have hsub : R.Bstar z j ⊆ R.B j ∩ K0 := fun x hx =>
          Finset.mem_inter.mpr ⟨R.Bstar_subset_B hz j hx,
            Finset.mem_erase.mpr ⟨fun heq => hx0_not_Bstar j (heq ▸ hx), R.Bstar_subset_K hz j hx⟩⟩
        exact le_trans (R.k_le_card_Bstar hz j) (Finset.card_le_card hsub))
      (fun j _ hjK2 => by
        have hsub : R.A j ⊆ R.A j ∩ K0 := fun x hx =>
          Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨fun heq =>
            hx0_not_Bstar j (by simp only [Bstar, hjK2, ↓reduceIte]; exact Finset.mem_insert_of_mem (heq ▸ hx)),
            R.A_subset_K j hx⟩⟩
        rw [← R.card_A_eq_of_isK2 j hjK2]; exact Finset.card_le_card hsub)
    have hS0_2 : 2 ≤ S0.card := by
      have : K0.card ≤ S0.card := Finset.card_le_card Finset.subset_union_left; omega
    have hS0tree : largestInducedTreeSize (R.G.induce (S0 : Set α)) - 2 ≤ vertexConnectivity (R.G.induce (S0 : Set α)) := by
      have h1 := largestInducedTreeSize_induce_le R.G (S0 : Set α)
      have h2 := R.tree_le_k_add_two
      have hS0κ' : R.k ≤ vertexConnectivity (R.G.induce (S0 : Set α)) := hS0κ
      omega
    have hham0 := R.hmin S0 (Finset.univ.filter (fun v => v.1 ∈ K0)) hS0_2 hS0_lt hS0conn hS0tree hS0NCS
    obtain ⟨M0, _, hM0nd, hM0ch, hM0mem⟩ := nucs_hamPath_induce_finset_to_chain hham0
    have hM0cov : ∀ v, v ∈ M0 ↔ v ∈ K0 ∨ ∃ j ∈ (Finset.univ : Finset R.J), v ∈ R.comp j := fun v => by
      rw [hM0mem, Finset.mem_union, Finset.mem_biUnion]
    obtain ⟨M1, hM1ne, hM1nd, hM1ch, hM1mem, hor⟩ := R.exists_K_edge_or_end_of_card_le
      (Finset.erase_subset x0 R.K) (by rw [hK0card]; omega)
      (by rw [Finset.card_univ, hK0card]; dsimp only [n] at hnm; omega)
      hM0nd hM0ch hM0cov
    have hx0NotM1 : x0 ∉ M1 := fun h => hx0NotS0 ((hM0mem x0).mp ((hM1mem x0).mp h))
    have hM1_all : ∀ v, v ≠ x0 → v ∈ M1 := fun v hne =>
      (hM1mem v).mpr ((hM0mem v).mpr (hS0_eq.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩))
    have : Nonempty α := R.hNT.to_nonempty
    apply R.hnoHam
    rcases hor with hhd | hgl | ⟨i, hi, h1, h2⟩
    · have hadj : R.G.Adj x0 (M1.head hM1ne) :=
        R.hNCS.1 hx0K (Finset.mem_of_mem_erase hhd) (Finset.mem_erase.mp hhd).1.symm
      have hch' : (x0 :: M1).IsChain R.G.Adj := by
        cases hEq : M1 with
        | nil => exact (hM1ne hEq).elim
        | cons b t =>
          have hb : b = M1.head hM1ne := by simp [hEq]
          exact List.isChain_cons_cons.mpr ⟨hb ▸ hadj, hEq ▸ hM1ch⟩
      exact hasHamiltonianPath_of_chain (x0 :: M1) (List.nodup_cons.mpr ⟨hx0NotM1, hM1nd⟩) hch' (fun v => by
        by_cases hv : v = x0
        · exact hv ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hM1_all v hv))
    · have hadj : R.G.Adj (M1.getLast hM1ne) x0 :=
        R.hNCS.1 (Finset.mem_of_mem_erase hgl) hx0K (Finset.mem_erase.mp hgl).1
      have hnd' : (M1 ++ [x0]).Nodup := List.nodup_append.mpr
        ⟨hM1nd, List.nodup_singleton _, fun a ha b hb heq => hx0NotM1 (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
      have hch' : (M1 ++ [x0]).IsChain R.G.Adj :=
        nucs_isChain_append hM1ch (List.isChain_singleton _) (fun _ _ => hadj)
      exact hasHamiltonianPath_of_chain (M1 ++ [x0]) hnd' hch' (fun v => by
        rw [List.mem_append, List.mem_singleton]
        by_cases hv : v = x0
        · exact Or.inr hv
        · exact Or.inl (hM1_all v hv))
    · have hadj1 : R.G.Adj (M1[i]'(by omega)) x0 :=
        R.hNCS.1 (Finset.mem_of_mem_erase h1) hx0K (Finset.mem_erase.mp h1).1
      have hadj2 : R.G.Adj x0 M1[i + 1] :=
        R.hNCS.1 hx0K (Finset.mem_of_mem_erase h2) (Finset.mem_erase.mp h2).1.symm
      obtain ⟨M2, hM2nd, hM2ch, hM2mem⟩ := nucs_chain_insert_between hM1nd hM1ch hx0NotM1 hi hadj1 hadj2
      exact hasHamiltonianPath_of_chain M2 hM2nd hM2ch (fun v => (hM2mem v).mpr (by
        by_cases hv : v = x0
        · exact Or.inl hv
        · exact Or.inr (hM1_all v hv)))
  refine ⟨Y, X, hXsub, hY1, hYlt, hXk, by omega, hXlt, hseg, fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · have h1 := hjStar_max j hj
    have h2 : R.B jStar ⊆ X := by
      have := hBstar_sub_X jStar hjStarY; simpa [Bstar, h1.2] using this
    exact le_trans h1.1 (Finset.card_le_card h2)
  · intro hnotK2
    have := hBstar_sub_X j hj; simpa [Bstar, hnotK2] using this
  · intro hjK2
    have hsub : insert (z j).1 (R.A j) ⊆ X := by
      have := hBstar_sub_X j hj; simpa [Bstar, hjK2] using this
    refine ⟨fun x hx => hsub (Finset.mem_insert_of_mem hx), Finset.card_pos.mpr ⟨(z j).1, ?_⟩⟩
    exact Finset.mem_inter.mpr ⟨hz j hjK2, hsub (Finset.mem_insert_self _ _)⟩

/-! ### Section 6b: Hybrid Linear-Forest 1-Swap Theorem (`hybridLF_oneSwap`) -/

private abbrev hlfV : Type _ := Option ↥R.K ⊕ R.J

private noncomputable def hybridBip : SimpleGraph R.hlfV where
  Adj a b := match a, b with
    | Sum.inl none, Sum.inr _ => True
    | Sum.inr _, Sum.inl none => True
    | Sum.inl (some kx), Sum.inr j => kx.1 ∈ R.B j
    | Sum.inr j, Sum.inl (some kx) => kx.1 ∈ R.B j
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a with
    | inl xa => cases b with
      | inl xb => cases xa <;> cases xb <;> exact h
      | inr jb => cases xa <;> exact h
    | inr ja => cases b with
      | inl xb => cases xb <;> exact h
      | inr jb => exact h⟩
  loopless := ⟨fun a h => by cases a with | inl x => cases x <;> exact h | inr _ => exact h⟩

private def isCType (j : R.J) (x : Option ↥R.K) : Prop :=
  match x with | none => False | some kx => kx.1 ∈ R.C j

private def isAType (j : R.J) (x : Option ↥R.K) : Prop :=
  match x with | none => True | some kx => kx.1 ∈ R.A j

private lemma isAType_iff_not_isCType {j : R.J} {x : Option ↥R.K}
    (hadj : R.hybridBip.Adj (Sum.inl x) (Sum.inr j)) :
    R.isAType j x ↔ ¬R.isCType j x := by
  cases x with
  | none => simp [isAType, isCType]
  | some kx =>
    have hxB : kx.1 ∈ R.B j := hadj
    simp only [isAType, isCType, C, Finset.mem_sdiff]
    tauto

private noncomputable def hlfGraph (E : Finset (Sym2 R.hlfV)) : SimpleGraph R.hlfV :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 R.hlfV))

private noncomputable def cDeg (E : Finset (Sym2 R.hlfV)) (j : R.J) : ℕ :=
  (Finset.univ.filter (fun x : Option ↥R.K => s(Sum.inl x, Sum.inr j) ∈ E ∧ R.isCType j x)).card

private noncomputable def totalCEdges (E : Finset (Sym2 R.hlfV)) : ℕ :=
  ∑ j : R.J, R.cDeg E j

private def IsValidHLF (E : Finset (Sym2 R.hlfV)) : Prop :=
  E ⊆ R.hybridBip.edgeFinset ∧
    (R.hlfGraph E).IsAcyclic ∧
    (∀ v : R.hlfV, (R.hlfGraph E).degree v ≤ 2) ∧
    (∀ j : R.J, R.cDeg E j ≤ 1)

private noncomputable def hlfK0 (E : Finset (Sym2 R.hlfV)) : Finset (Option ↥R.K) :=
  Finset.univ.filter (fun x => (R.hlfGraph E).degree (Sum.inl x) = 0)

private noncomputable def hlfAF (E : Finset (Sym2 R.hlfV)) : Finset (Option ↥R.K) :=
  Finset.univ.filter (fun x => (R.hlfGraph E).degree (Sum.inl x) = 2)

private lemma hlfGraph_adj_iff {E : Finset (Sym2 R.hlfV)} (hE : E ⊆ R.hybridBip.edgeFinset)
    {u v : R.hlfV} : (R.hlfGraph E).Adj u v ↔ s(u, v) ∈ E :=
  nucs_fromEdgeSet_adj_iff hE

private lemma hlfGraph_swap_degree {E : Finset (Sym2 R.hlfV)}
    (hE : E ⊆ R.hybridBip.edgeFinset)
    {u w₁ w₂ : R.hlfV} (h1 : s(u, w₁) ∈ E) (h2adj : R.hybridBip.Adj u w₂)
    (h2not : s(u, w₂) ∉ E) (hne : w₁ ≠ w₂) :
    let E' := insert s(u, w₂) (E.erase s(u, w₁))
    E' ⊆ R.hybridBip.edgeFinset ∧
      E'.card = E.card ∧
      (R.hlfGraph E').degree u = (R.hlfGraph E).degree u ∧
      (R.hlfGraph E').degree w₁ + 1 = (R.hlfGraph E).degree w₁ ∧
      (R.hlfGraph E').degree w₂ = (R.hlfGraph E).degree w₂ + 1 ∧
      (∀ v, v ≠ u → v ≠ w₁ → v ≠ w₂ → (R.hlfGraph E').degree v = (R.hlfGraph E).degree v) := by
  obtain ⟨hsub, hcard, hdu, hdw1, hdw2, hoth⟩ := nucs_edgeSet_swap_degree hE h1 h2adj h2not hne
  refine ⟨hsub, hcard, ?_, ?_, ?_, fun v hv1 hv2 hv3 => ?_⟩
  · convert hdu <;> rfl
  · convert hdw1 <;> rfl
  · convert hdw2 <;> rfl
  · convert hoth v hv1 hv2 hv3 <;> rfl

private lemma hlfGraph_bip_left {E : Finset (Sym2 R.hlfV)} (hE : E ⊆ R.hybridBip.edgeFinset)
    {x : Option ↥R.K} {v : R.hlfV} (hadj : (R.hlfGraph E).Adj (Sum.inl x) v) :
    ∃ j : R.J, v = Sum.inr j := by
  have hB : R.hybridBip.Adj (Sum.inl x) v := SimpleGraph.mem_edgeFinset.mp (hE ((R.hlfGraph_adj_iff hE).mp hadj))
  cases v with
  | inl y => cases x <;> cases y <;> simp [hybridBip] at hB
  | inr j => exact ⟨j, rfl⟩

private lemma hlfGraph_bip_right {E : Finset (Sym2 R.hlfV)} (hE : E ⊆ R.hybridBip.edgeFinset)
    {j : R.J} {v : R.hlfV} (hadj : (R.hlfGraph E).Adj (Sum.inr j) v) :
    ∃ x : Option ↥R.K, v = Sum.inl x := by
  have hB : R.hybridBip.Adj (Sum.inr j) v := SimpleGraph.mem_edgeFinset.mp (hE ((R.hlfGraph_adj_iff hE).mp hadj))
  cases v with
  | inl x => exact ⟨x, rfl⟩
  | inr j' => simp [hybridBip] at hB

private lemma cDeg_insert_edge {E : Finset (Sym2 R.hlfV)} {x : Option ↥R.K} {j : R.J}
    (hnot : s(Sum.inl x, Sum.inr j) ∉ E) :
    (∀ j' : R.J, j' ≠ j → R.cDeg (insert s(Sum.inl x, Sum.inr j) E) j' = R.cDeg E j') ∧
      R.cDeg (insert s(Sum.inl x, Sum.inr j) E) j = R.cDeg E j + (if R.isCType j x then 1 else 0) := by
  constructor
  · intro j' hj'
    dsimp only [cDeg]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sym2.eq_iff]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h1, _⟩) | hE, hyC⟩
      · exact (hj' (Sum.inr.inj h2)).elim
      · exact (Sum.inl_ne_inr h1).elim
      · exact ⟨hE, hyC⟩
    · rintro ⟨hE, hyC⟩; exact ⟨Or.inr hE, hyC⟩
  · dsimp only [cDeg]
    by_cases hxC : R.isCType j x
    · simp only [hxC, ↓reduceIte]
      have heq : Finset.univ.filter (fun y : Option ↥R.K => s(Sum.inl y, Sum.inr j) ∈ insert s(Sum.inl x, Sum.inr j) E ∧ R.isCType j y) =
          insert x (Finset.univ.filter (fun y : Option ↥R.K => s(Sum.inl y, Sum.inr j) ∈ E ∧ R.isCType j y)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sym2.eq_iff]
        constructor
        · rintro ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | hE, hyC⟩
          · exact Or.inl (Sum.inl.inj h1)
          · exact (Sum.inl_ne_inr h1).elim
          · exact Or.inr ⟨hE, hyC⟩
        · rintro (rfl | ⟨hE, hyC⟩)
          · exact ⟨Or.inl (Or.inl ⟨rfl, trivial⟩), hxC⟩
          · exact ⟨Or.inr hE, hyC⟩
      rw [heq, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).2.1)]
    · simp only [hxC, ↓reduceIte, add_zero]
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨(⟨h1, _⟩ | ⟨h1, _⟩) | hE, hyC⟩
        · exact (hxC (Sum.inl.inj h1 ▸ hyC)).elim
        · exact (Sum.inl_ne_inr h1).elim
        · exact ⟨hE, hyC⟩
      · rintro ⟨hE, hyC⟩; exact ⟨Or.inr hE, hyC⟩

private lemma cDeg_erase_edge {E : Finset (Sym2 R.hlfV)} {y : Option ↥R.K} {j : R.J}
    (hmem : s(Sum.inl y, Sum.inr j) ∈ E) :
    (∀ j' : R.J, j' ≠ j → R.cDeg (E.erase s(Sum.inl y, Sum.inr j)) j' = R.cDeg E j') ∧
      R.cDeg (E.erase s(Sum.inl y, Sum.inr j)) j + (if R.isCType j y then 1 else 0) = R.cDeg E j := by
  have hins := R.cDeg_insert_edge (E := E.erase s(Sum.inl y, Sum.inr j)) (x := y) (j := j) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hmem] at hins
  exact ⟨fun j' hj' => (hins.1 j' hj').symm, hins.2.symm⟩

private lemma hlf_insert_bridge {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E)
    {x : Option ↥R.K} {j : R.J} (hadj : R.hybridBip.Adj (Sum.inl x) (Sum.inr j))
    (hnot : s(Sum.inl x, Sum.inr j) ∉ E)
    (hdx : (R.hlfGraph E).degree (Sum.inl x) ≤ 1)
    (hdj : (R.hlfGraph E).degree (Sum.inr j) ≤ 1)
    (hnr : ¬(R.hlfGraph E).Reachable (Sum.inl x) (Sum.inr j))
    (hCok : R.isAType j x ∨ R.cDeg E j = 0) :
    R.IsValidHLF (insert s(Sum.inl x, Sum.inr j) E) ∧ (insert s(Sum.inl x, Sum.inr j) E).card = E.card + 1 := by
  let E' := insert s(Sum.inl x, Sum.inr j) E
  have hE'sub : E' ⊆ R.hybridBip.edgeFinset := Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hadj) hV.1
  have hacyc' : (R.hlfGraph E').IsAcyclic := nucs_isAcyclic_of_add_bridge hV.2.1 hnr (fun u v huv hne => by
    rcases Finset.mem_insert.mp ((R.hlfGraph_adj_iff hE'sub).mp huv) with h1 | h2
    · exact (hne h1).elim
    · exact (R.hlfGraph_adj_iff hV.1).mpr h2)
  have hdeg2' : ∀ v : R.hlfV, (R.hlfGraph E').degree v ≤ 2 := by
    intro v; rw [← (R.hlfGraph E').card_neighborFinset_eq_degree]
    by_cases h1 : v = Sum.inl x
    · subst h1
      have hsub : (R.hlfGraph E').neighborFinset (Sum.inl x) ⊆ insert (Sum.inr j) ((R.hlfGraph E).neighborFinset (Sum.inl x)) := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hE'sub] at hz
        rcases Finset.mem_insert.mp hz with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hbad, _⟩
          · exact Finset.mem_insert_self _ _
          · exact (Sum.inl_ne_inr hbad).elim
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr h))
      have := Finset.card_le_card hsub; have := Finset.card_insert_le (Sum.inr j) ((R.hlfGraph E).neighborFinset (Sum.inl x))
      rw [(R.hlfGraph E).card_neighborFinset_eq_degree] at this; omega
    · by_cases h2 : v = Sum.inr j
      · subst h2
        have hsub : (R.hlfGraph E').neighborFinset (Sum.inr j) ⊆ insert (Sum.inl x) ((R.hlfGraph E).neighborFinset (Sum.inr j)) := by
          intro z hz; rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hE'sub] at hz
          rcases Finset.mem_insert.mp hz with h | h
          · rcases Sym2.eq_iff.mp h with ⟨hbad, _⟩ | ⟨_, rfl⟩
            · exact (Sum.inr_ne_inl hbad).elim
            · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr h))
        have := Finset.card_le_card hsub; have := Finset.card_insert_le (Sum.inl x) ((R.hlfGraph E).neighborFinset (Sum.inr j))
        rw [(R.hlfGraph E).card_neighborFinset_eq_degree] at this; omega
      · have hsub : (R.hlfGraph E').neighborFinset v ⊆ (R.hlfGraph E).neighborFinset v := by
          intro z hz; rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hE'sub] at hz
          rcases Finset.mem_insert.mp hz with h | h
          · rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
            · exact (h1 heq).elim
            · exact (h2 heq).elim
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr h)
        have := Finset.card_le_card hsub; rw [(R.hlfGraph E).card_neighborFinset_eq_degree] at this
        have := hV.2.2.1 v; omega
  have hcDeg' : ∀ j' : R.J, R.cDeg E' j' ≤ 1 := by
    intro j'
    obtain ⟨hother, hself⟩ := R.cDeg_insert_edge hnot
    by_cases hjj' : j' = j
    · subst hjj'; rw [hself]
      rcases hCok with hA | h0
      · have hnotC : ¬R.isCType j' x := (R.isAType_iff_not_isCType hadj).mp hA
        simp only [hnotC, ↓reduceIte, add_zero]; exact hV.2.2.2 j'
      · rw [h0]; split_ifs <;> omega
    · rw [hother j' hjj']; exact hV.2.2.2 j'
  exact ⟨⟨hE'sub, hacyc', hdeg2', hcDeg'⟩, Finset.card_insert_of_notMem hnot⟩

/-- **Lemma 6b.1 (`hlf_not_all_deg_two`)**: No valid HLF `E` can have `deg_E(inr j) = 2` for every `j : R.J`! -/
private lemma hlf_not_all_deg_two {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E) :
    ¬∀ j : R.J, (R.hlfGraph E).degree (Sum.inr j) = 2 := by
  intro hall2
  -- Extract valid `z : R.J → ↥R.K` picking each `j`'s unique `C`-neighbor in `E` (if any)!
  obtain ⟨zDef, hzDef⟩ := R.exists_validZ
  let z : R.J → ↥R.K := fun j =>
    if h : ∃ kx : ↥R.K, s(Sum.inl (some kx), Sum.inr j) ∈ E ∧ kx.1 ∈ R.C j then h.choose else zDef j
  have hz : R.IsValidZ z := by
    intro j hj
    dsimp only [z]; split_ifs with h
    · exact h.choose_spec.2
    · exact hzDef j hj
  -- Every edge `s(Sum.inl (some kx), Sum.inr j) ∈ E` satisfies `kx.1 ∈ R.Bstar z j`!
  have hE_in_Bstar : ∀ (kx : ↥R.K) (j : R.J), s(Sum.inl (some kx), Sum.inr j) ∈ E → kx.1 ∈ R.Bstar z j := by
    intro kx j hmem
    have hxB : kx.1 ∈ R.B j := SimpleGraph.mem_edgeFinset.mp (hV.1 hmem)
    by_cases hjK2 : R.isK2 j
    · by_cases hxA : kx.1 ∈ R.A j
      · simp only [Bstar, hjK2, ↓reduceIte]; exact Finset.mem_insert_of_mem hxA
      · have hxC : kx.1 ∈ R.C j := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        have hex : ∃ kx' : ↥R.K, s(Sum.inl (some kx'), Sum.inr j) ∈ E ∧ kx'.1 ∈ R.C j := ⟨kx, hmem, hxC⟩
        have huniq : hex.choose = kx := by
          by_contra hne
          have hsub : ({some hex.choose, some kx} : Finset (Option ↥R.K)) ⊆
              Finset.univ.filter (fun x : Option ↥R.K => s(Sum.inl x, Sum.inr j) ∈ E ∧ R.isCType j x) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec.1, hex.choose_spec.2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, hxC⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair (fun h => hne (Option.some.inj h))] at hle
          have := hV.2.2.2 j; dsimp only [cDeg] at this; omega
        simp only [Bstar, hjK2, ↓reduceIte, z, hex, huniq]
        exact Finset.mem_insert_self _ _
    · simpa [Bstar, hjK2] using hxB
  -- Decompose `F := hlfGraph E` into component paths! Every component path has BOTH endpoints in `Sum.inl (Option ↥R.K)`!
  let F := R.hlfGraph E
  have hcomp_path : ∀ c : F.ConnectedComponent,
      ∃ L : List R.hlfV, ∃ hne : L ≠ [],
        L.Nodup ∧ L.IsChain F.Adj ∧
        (∀ v, v ∈ L ↔ F.connectedComponentMk v = c) ∧
        (∃ x : Option ↥R.K, L.head hne = Sum.inl x) ∧
        (∃ y : Option ↥R.K, L.getLast hne = Sum.inl y) := by
    intro c
    obtain ⟨v₀, hv₀⟩ := c.exists_rep
    have hv₀' : F.connectedComponentMk v₀ = c := hv₀
    obtain ⟨L, hne, hnd, hch, hmem, _, hdh, hdl⟩ := nucs_linearForest_component_path F hV.2.1 hV.2.2.1 v₀
    refine ⟨L, hne, hnd, hch, fun v => (hmem v).trans (by
      rw [← hv₀', SimpleGraph.ConnectedComponent.eq]; exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩),
      ?_, ?_⟩
    · cases hh : L.head hne with
      | inl x => exact ⟨x, rfl⟩
      | inr j => rw [hh] at hdh; have := hall2 j; change F.degree (Sum.inr j) = 2 at this; omega
    · cases hl : L.getLast hne with
      | inl y => exact ⟨y, rfl⟩
      | inr j => rw [hl] at hdl; have := hall2 j; change F.degree (Sum.inr j) = 2 at this; omega
  -- Map `R.hlfV` bijectively to `Option (↥R.K ⊕ R.J)` (`none ↦ none`, `some kx ↦ some (inl kx)`, `inr j ↦ some (inr j)`)!
  let toOpt (v : R.hlfV) : Option (↥R.K ⊕ R.J) := match v with
    | Sum.inl none => none
    | Sum.inl (some kx) => some (Sum.inl kx)
    | Sum.inr j => some (Sum.inr j)
  have htoOpt_inj : Function.Injective toOpt := by
    intro a b hab
    cases a with
    | inl xa => cases b with
      | inl xb => cases xa <;> cases xb <;> simp [toOpt] at hab ⊢; exact hab
      | inr jb => cases xa <;> simp [toOpt] at hab
    | inr ja => cases b with
      | inl xb => cases xb <;> simp [toOpt] at hab
      | inr jb => simp [toOpt] at hab; rw [hab]
  have htoOpt_adj_F : ∀ a b, F.Adj a b → (joinK1 (R.splitSubgraph z)).Adj (toOpt a) (toOpt b) := by
    intro a b hab
    have hmem := (R.hlfGraph_adj_iff hV.1).mp hab
    have hB := SimpleGraph.mem_edgeFinset.mp (hV.1 hmem)
    cases a with
    | inl xa => cases b with
      | inl xb => cases xa <;> cases xb <;> simp [hybridBip] at hB
      | inr jb =>
        cases xa with
        | none => simp [toOpt, joinK1]
        | some kx => exact hE_in_Bstar kx jb hmem
    | inr ja => cases b with
      | inl xb =>
        cases xb with
        | none => simp [toOpt, joinK1]
        | some kx => exact hE_in_Bstar kx ja (Sym2.eq_swap ▸ hmem)
      | inr jb => simp [hybridBip] at hB
  have htoOpt_adj_K : ∀ x y : Option ↥R.K, x ≠ y →
      (joinK1 (R.splitSubgraph z)).Adj (toOpt (Sum.inl x)) (toOpt (Sum.inl y)) := by
    intro x y hxy
    cases x <;> cases y
    · exact (hxy rfl).elim
    · simp [toOpt, joinK1]
    · simp [toOpt, joinK1]
    · exact fun h => hxy (congrArg some h)
  -- Concatenate all component paths of `F` into a single Hamiltonian cycle of `joinK1 (R.splitSubgraph z)`!
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let comps : List F.ConnectedComponent := (Finset.univ : Finset F.ConnectedComponent).toList
  have hcomps_nd : comps.Nodup := Finset.nodup_toList _
  have hcomps_ne : comps ≠ [] := by
    have hpos : 0 < (Finset.univ : Finset F.ConnectedComponent).card :=
      Finset.card_pos.mpr ⟨F.connectedComponentMk (Sum.inl none), Finset.mem_univ _⟩
    exact List.ne_nil_of_length_pos (by rw [Finset.length_toList]; exact hpos)
  let cPath (c : F.ConnectedComponent) : List R.hlfV := (hcomp_path c).choose
  have hcNe : ∀ c, cPath c ≠ [] := fun c => (hcomp_path c).choose_spec.choose
  have hcNd : ∀ c, (cPath c).Nodup := fun c => (hcomp_path c).choose_spec.choose_spec.1
  have hcCh : ∀ c, (cPath c).IsChain F.Adj := fun c => (hcomp_path c).choose_spec.choose_spec.2.1
  have hcMem : ∀ c v, v ∈ cPath c ↔ F.connectedComponentMk v = c := fun c => (hcomp_path c).choose_spec.choose_spec.2.2.1
  have hcHead : ∀ c, ∃ x : Option ↥R.K, (cPath c).head (hcNe c) = Sum.inl x := fun c => (hcomp_path c).choose_spec.choose_spec.2.2.2.1
  have hcLast : ∀ c, ∃ y : Option ↥R.K, (cPath c).getLast (hcNe c) = Sum.inl y := fun c => (hcomp_path c).choose_spec.choose_spec.2.2.2.2
  -- Build concatenated list `Lall` over `comps` with `toOpt` forming a closed Hamiltonian chain of `joinK1 (splitSubgraph z)`!
  have hconcat : ∀ (cs : List F.ConnectedComponent), cs ≠ [] → cs.Nodup →
      ∃ M : List R.hlfV, ∃ hMne : M ≠ [],
        M.Nodup ∧ (M.map toOpt).IsChain (joinK1 (R.splitSubgraph z)).Adj ∧
        (∀ v, v ∈ M ↔ ∃ c ∈ cs, v ∈ cPath c) ∧
        (∃ x : Option ↥R.K, M.head hMne = Sum.inl x) ∧
        (∃ y : Option ↥R.K, M.getLast hMne = Sum.inl y) := by
    intro cs
    induction cs with
    | nil => intro h; exact (h rfl).elim
    | cons c rest ih =>
      intro _ hnd
      cases rest with
      | nil =>
        refine ⟨cPath c, hcNe c, hcNd c, ?_, fun v => by simp, hcHead c, hcLast c⟩
        rw [List.isChain_iff_getElem]
        intro i hi; simp only [List.getElem_map]
        exact htoOpt_adj_F _ _ (List.isChain_iff_getElem.mp (hcCh c) i (by simpa using hi))
      | cons c2 rest' =>
        obtain ⟨M, hMne, hMnd, hMch, hMmem, ⟨xM, hxM⟩, ⟨yM, hyM⟩⟩ :=
          ih (List.cons_ne_nil _ _) (List.nodup_cons.mp hnd).2
        have hcNotRest : c ∉ c2 :: rest' := (List.nodup_cons.mp hnd).1
        have hdisj : ∀ a ∈ cPath c, ∀ b ∈ M, a ≠ b := fun a ha b hb heq => by
          subst heq
          obtain ⟨c', hc', hbc'⟩ := (hMmem a).mp hb
          exact hcNotRest (((hcMem c a).mp ha ▸ (hcMem c' a).mp hbc') ▸ hc')
        obtain ⟨y1, hy1⟩ := hcLast c
        have hne_end : y1 ≠ xM := fun heq =>
          hdisj _ (List.getLast_mem (hcNe c)) _ (List.head_mem hMne) (hy1.trans (heq ▸ hxM.symm))
        refine ⟨cPath c ++ M, List.append_ne_nil_of_left_ne_nil (hcNe c) _,
          List.nodup_append.mpr ⟨hcNd c, hMnd, hdisj⟩, ?_, fun v => by rw [List.mem_append, hMmem]; simp,
          ?_, ?_⟩
        · rw [List.map_append]
          refine nucs_isChain_append ?_ hMch (fun h1ne h2ne => ?_)
          · rw [List.isChain_iff_getElem]; intro i hi; simp only [List.getElem_map]
            exact htoOpt_adj_F _ _ (List.isChain_iff_getElem.mp (hcCh c) i (by simpa using hi))
          · rw [List.getLast_map (by simpa using h1ne), List.head_map (by simpa using h2ne), hy1, hxM]
            exact htoOpt_adj_K y1 xM hne_end
        · obtain ⟨x1, hx1⟩ := hcHead c; exact ⟨x1, by rw [List.head_append_of_ne_nil (hcNe c)]; exact hx1⟩
        · exact ⟨yM, by rw [List.getLast_append_right hMne]; exact hyM⟩
  obtain ⟨M, hMne, hMnd, hMch, hMmem, ⟨xH, hxH⟩, ⟨yL, hyL⟩⟩ := hconcat comps hcomps_ne hcomps_nd
  have hM_cov : ∀ v : R.hlfV, v ∈ M := fun v =>
    (hMmem v).mpr ⟨F.connectedComponentMk v, Finset.mem_toList.mpr (Finset.mem_univ _), (hcMem _ v).mpr rfl⟩
  -- Split `M = P ++ Sum.inl none :: Q`! Then `Q ++ P` maps via `toOpt` to a Hamiltonian path of `R.splitSubgraph z`!
  obtain ⟨P, Q, hMeq⟩ := List.append_of_mem (hM_cov (Sum.inl none))
  let Mrot := Q ++ P
  have hMrot_nd : Mrot.Nodup := by
    have h1 : (P ++ Sum.inl none :: Q).Nodup := hMeq ▸ hMnd
    have hPnd := (List.nodup_append.mp h1).1
    have hQnd := (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).2
    exact List.nodup_append.mpr ⟨hQnd, hPnd, fun a ha b hb heq =>
      (List.nodup_append.mp h1).2.2 b hb a (List.mem_cons_of_mem _ ha) heq.symm⟩
  have hMrot_no_none : Sum.inl none ∉ Mrot := by
    have h1 : (P ++ Sum.inl none :: Q).Nodup := hMeq ▸ hMnd
    intro hm; rcases List.mem_append.mp hm with hQ | hP
    · exact (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).1 hQ
    · exact (List.nodup_append.mp h1).2.2 _ hP _ (List.mem_cons_self ..) rfl
  have hMrot_cov : ∀ v : R.hlfV, v ≠ Sum.inl none → v ∈ Mrot := fun v hne => by
    have hv := hM_cov v; rw [hMeq, List.mem_append, List.mem_cons] at hv
    rw [List.mem_append]
    rcases hv with hP | rfl | hQ
    · exact Or.inr hP
    · exact (hne rfl).elim
    · exact Or.inl hQ
  have hMrot_ch : (Mrot.map toOpt).IsChain (joinK1 (R.splitSubgraph z)).Adj := by
    have hMch' : (P.map toOpt ++ toOpt (Sum.inl none) :: Q.map toOpt).IsChain (joinK1 (R.splitSubgraph z)).Adj := by
      simpa [hMeq] using hMch
    have hPch : (P.map toOpt).IsChain (joinK1 (R.splitSubgraph z)).Adj := (List.isChain_append.mp hMch').1
    have hQch : (Q.map toOpt).IsChain (joinK1 (R.splitSubgraph z)).Adj :=
      (List.isChain_cons.mp (List.isChain_append.mp hMch').2.1).2
    rw [List.map_append]
    refine nucs_isChain_append hQch hPch (fun hQne hPne => ?_)
    have hQn : Q ≠ [] := fun h => hQne (by simp [h])
    have hPn : P ≠ [] := fun h => hPne (by simp [h])
    have hgl : Q.getLast hQn = Sum.inl yL := by
      have : M.getLast hMne = Q.getLast hQn := by simp [hMeq, List.getLast_append_right (List.cons_ne_nil _ _), hQn]
      exact this.symm.trans hyL
    have hhd : P.head hPn = Sum.inl xH := by
      have : M.head hMne = P.head hPn := by simp [hMeq, List.head_append_of_ne_nil hPn]
      exact this.symm.trans hxH
    have hne_yx : yL ≠ xH := fun heq => by
      have h1 : (P ++ Sum.inl none :: Q).Nodup := hMeq ▸ hMnd
      exact (List.nodup_append.mp h1).2.2 _ (List.head_mem hPn) _ (List.mem_cons_of_mem _ (List.getLast_mem hQn))
        (hhd.trans (heq.symm ▸ hgl.symm))
    rw [List.getLast_map (mt List.map_eq_nil_iff.mp hQn), List.head_map (mt List.map_eq_nil_iff.mp hPn), hgl, hhd]
    exact htoOpt_adj_K yL xH hne_yx
  -- Unwrap `Mrot` into a Hamiltonian path of `R.splitSubgraph z`!
  let toQ (v : R.hlfV) : ↥R.K ⊕ R.J := match v with
    | Sum.inl none => Sum.inr (Classical.choice (Fintype.card_pos_iff.mp (by have := R.n_ge_two; dsimp only [n] at this; omega)))
    | Sum.inl (some kx) => Sum.inl kx
    | Sum.inr j => Sum.inr j
  have htoQ_some : ∀ v, v ≠ Sum.inl none → toOpt v = some (toQ v) := fun v hv => by
    cases v with
    | inl x => cases x with | none => exact (hv rfl).elim | some kx => rfl
    | inr j => rfl
  let LQ : List (↥R.K ⊕ R.J) := Mrot.map toQ
  have hLQ_nd : LQ.Nodup := List.Nodup.map_on (fun a ha b hb hab => by
    have ha' : a ≠ Sum.inl none := fun h => hMrot_no_none (h ▸ ha)
    have hb' : b ≠ Sum.inl none := fun h => hMrot_no_none (h ▸ hb)
    exact htoOpt_inj ((htoQ_some a ha').trans (congrArg some hab |>.trans (htoQ_some b hb').symm))) hMrot_nd
  have hLQ_ch : LQ.IsChain (R.splitSubgraph z).Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    have hi' : i + 1 < Mrot.length := by simpa [LQ] using hi
    have h1 := List.isChain_iff_getElem.mp hMrot_ch i (by simpa using hi')
    simp only [List.getElem_map] at h1 ⊢
    have ha' : Mrot[i]'(by omega) ≠ Sum.inl none := fun h => hMrot_no_none (h ▸ List.getElem_mem (by omega))
    have hb' : Mrot[i + 1]'hi' ≠ Sum.inl none := fun h => hMrot_no_none (h ▸ List.getElem_mem hi')
    rw [htoQ_some _ ha', htoQ_some _ hb'] at h1
    simpa [joinK1, LQ] using h1
  have hLQ_cov : ∀ q : ↥R.K ⊕ R.J, q ∈ LQ := fun q => by
    cases q with
    | inl kx => exact List.mem_map.mpr ⟨Sum.inl (some kx), hMrot_cov _ (fun h => Option.some_ne_none _ (Sum.inl.inj h)), rfl⟩
    | inr j => exact List.mem_map.mpr ⟨Sum.inr j, hMrot_cov _ Sum.inr_ne_inl, rfl⟩
  have hneQ : Nonempty (↥R.K ⊕ R.J) := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by have := R.n_ge_two; dsimp only [n] at this; omega : 0 < Fintype.card R.J)
    exact ⟨Sum.inr j⟩
  exact R.splitSubgraph_not_ham hz (hasHamiltonianPath_of_chain LQ hLQ_nd hLQ_ch hLQ_cov)

/-- **Shift Step** for the Hybrid Linear Forest: moving a degree-`1` edge `(y, j)` to `(x, j)` while
preserving the Strict-`K₂` Rule `cDeg ≤ 1`. -/
private def hlfShiftStep (E : Finset (Sym2 R.hlfV)) (x y : Option ↥R.K) : Prop :=
  x ≠ y ∧ (R.hlfGraph E).degree (Sum.inl y) = 1 ∧
    ∃ j : R.J, s(Sum.inl y, Sum.inr j) ∈ E ∧ R.hybridBip.Adj (Sum.inl x) (Sum.inr j) ∧
      (R.isAType j x ∨ R.cDeg E j = 0 ∨ R.isCType j y)

/-- Helper for `hlf_K0_empty`: Shift-Chain Realization Lemma along a shortest `hlfShiftStep E`-chain. -/
private lemma hlf_K0_shift_exec {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E) :
    let Kbad : Finset (Option ↥R.K) :=
      Finset.univ.filter (fun x => ∃ x0 ∈ R.hlfK0 E, Relation.ReflTransGen (R.hlfShiftStep E) x0 x)
    ∀ x ∈ Kbad,
      ∃ E' : Finset (Sym2 R.hlfV), R.IsValidHLF E' ∧ E'.card = E.card ∧
        (R.hlfK0 E').card = (R.hlfK0 E).card ∧ x ∈ R.hlfK0 E' ∧
        (∀ j : R.J, (R.hlfGraph E').degree (Sum.inr j) = (R.hlfGraph E).degree (Sum.inr j)) ∧
        (∀ y : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl y) = 2 →
          (R.hlfGraph E').degree (Sum.inl y) = 2 ∧ ∀ j : R.J, s(Sum.inl y, Sum.inr j) ∈ E' ↔ s(Sum.inl y, Sum.inr j) ∈ E) ∧
        (∀ j : R.J, R.hybridBip.Adj (Sum.inl x) (Sum.inr j) → R.cDeg E j = 0 →
          ∃ x' ∈ Kbad, ∃ Ea : Finset (Sym2 R.hlfV),
            R.IsValidHLF Ea ∧ Ea.card = E.card ∧ (R.hlfK0 Ea).card = (R.hlfK0 E).card ∧
            x' ∈ R.hlfK0 Ea ∧ R.hybridBip.Adj (Sum.inl x') (Sum.inr j) ∧
            R.cDeg Ea j = 0 ∧
            (R.hlfGraph Ea).degree (Sum.inr j) = (R.hlfGraph E).degree (Sum.inr j) ∧
            ∀ y : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl y) = 2 →
              (R.hlfGraph Ea).degree (Sum.inl y) = 2 ∧ (s(Sum.inl y, Sum.inr j) ∈ Ea ↔ s(Sum.inl y, Sum.inr j) ∈ E)) := by
    intro Kbad x hxKbad
    obtain ⟨x0, hx0K0, hrtg⟩ := (Finset.mem_filter.mp hxKbad).2
    -- Extract a shortest `hlfShiftStep E`-chain `C` from `hlfK0 E` to `x`!
    have hex_chain : ∃ C : List (Option ↥R.K), ∃ hne : C ≠ [],
        C.head hne ∈ R.hlfK0 E ∧ C.getLast hne = x ∧ C.IsChain (R.hlfShiftStep E) := by
      clear hxKbad
      induction hrtg with
      | refl => exact ⟨[x0], List.cons_ne_nil _ _, hx0K0, rfl, List.isChain_singleton _⟩
      | @tail b c _ hbc ih =>
        obtain ⟨C, hne, hhd, hgl, hch⟩ := ih
        refine ⟨C ++ [c], List.append_ne_nil_of_left_ne_nil hne _,
          by rw [List.head_append_of_ne_nil hne]; exact hhd, by simp,
          nucs_isChain_append hch (List.isChain_singleton _) (fun _ _ => by rw [hgl, List.head_singleton]; exact hbc)⟩
    -- Take shortest such chain `C` (by minimizing `C.length` over `range (card + 1)` using `WellFounded.min`)!
    let P (len : ℕ) : Prop := ∃ C : List (Option ↥R.K), ∃ hne : C ≠ [],
      C.length = len ∧ C.head hne ∈ R.hlfK0 E ∧ C.getLast hne = x ∧ C.IsChain (R.hlfShiftStep E)
    have hPex : ∃ len, P len := by obtain ⟨C, hne, h1, h2, h3⟩ := hex_chain; exact ⟨C.length, C, hne, rfl, h1, h2, h3⟩
    let minLen := Nat.find hPex
    obtain ⟨C, hCne, hClen, hChd, hCgl, hCch⟩ := Nat.find_spec hPex
    have hCmin : ∀ C' : List (Option ↥R.K), ∀ hne' : C' ≠ [],
        C'.head hne' ∈ R.hlfK0 E → C'.getLast hne' = x → C'.IsChain (R.hlfShiftStep E) →
        C.length ≤ C'.length := fun C' hne' h1 h2 h3 =>
      hClen.symm ▸ Nat.find_min' hPex ⟨C', hne', rfl, h1, h2, h3⟩
    -- Shortest chain is `Nodup`, has no shortcuts `a + 1 < b`, and every element lies in `Kbad`!
    have hCnd : C.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq; apply Fin.ext; dsimp only at heq
      by_contra hne
      have hcontra : ∀ (p q : ℕ) (hp : p < C.length) (hq : q < C.length), p < q → C[p] = C[q] → False := by
        intro p q hp hq hpq hpq_eq
        let C' := C.take p ++ C.drop q
        have hC'ne : C' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega))
        have hC'hd : C'.head hC'ne ∈ R.hlfK0 E := by
          by_cases hp0 : p = 0
          · subst hp0
            rw [List.head_eq_getElem_zero]
            have hget0 : C'[0]'(List.length_pos_of_ne_nil hC'ne) = C[q] := by
              simp [C']
            rw [hget0, ← hpq_eq, ← List.head_eq_getElem_zero hCne]
            exact hChd
          · rw [List.head_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
              List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hCne]; exact hChd
        have hC'gl : C'.getLast hC'ne = x := by
          rw [List.getLast_append_right (List.ne_nil_of_length_pos (by simp; omega)), List.getLast_drop]; exact hCgl
        have hC'ch : C'.IsChain (R.hlfShiftStep E) := by
          refine nucs_isChain_append (hCch.take p) (hCch.drop q) (fun h1ne h2ne => ?_)
          have hp0 : 0 < p := by by_contra h; simp [show p = 0 by omega] at h1ne
          have h1 : (C.take p).getLast h1ne = C[p - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]; simp [List.length_take_of_le (by omega : p ≤ C.length)]
          have h2 : (C.drop q).head h2ne = C[p] := by
            rw [List.head_eq_getElem_zero]; simp [hpq_eq]
          rw [h1, h2]
          have hstep := List.isChain_iff_getElem.mp hCch (p - 1) (by omega)
          simpa [show p - 1 + 1 = p by omega] using hstep
        have hle := hCmin C' hC'ne hC'hd hC'gl hC'ch
        simp only [C', List.length_append, List.length_take, List.length_drop] at hle; omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact hcontra a b ha hb h heq
      · exact hcontra b a hb ha h heq.symm
    have hC_no_short : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length),
        a + 1 < b → ¬R.hlfShiftStep E C[a] C[b] := by
      intro a b ha hb hab hstep
      let C' := C.take (a + 1) ++ C.drop b
      have hC'ne : C' ≠ [] := List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos (by simp; omega)) _
      have hC'hd : C'.head hC'ne ∈ R.hlfK0 E := by
        rw [List.head_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
          List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hCne]; exact hChd
      have hC'gl : C'.getLast hC'ne = x := by
        rw [List.getLast_append_right (List.ne_nil_of_length_pos (by simp; omega)), List.getLast_drop]; exact hCgl
      have hC'ch : C'.IsChain (R.hlfShiftStep E) := by
        refine nucs_isChain_append (hCch.take (a + 1)) (hCch.drop b) (fun h1ne h2ne => ?_)
        have h1 : (C.take (a + 1)).getLast h1ne = C[a] := by
          rw [List.getLast_eq_getElem]; simp [List.length_take_of_le (by omega : a + 1 ≤ C.length)]
        have h2 : (C.drop b).head h2ne = C[b] := by rw [List.head_eq_getElem_zero]; simp
        rw [h1, h2]; exact hstep
      have hle := hCmin C' hC'ne hC'hd hC'gl hC'ch
      simp only [C', List.length_append, List.length_take, List.length_drop] at hle; omega
    have hC_in_Kbad : ∀ (i : ℕ) (hi : i < C.length), C[i] ∈ Kbad := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C[0], ?_, Relation.ReflTransGen.refl⟩
        rwa [← List.head_eq_getElem_zero hCne]
      | succ i ih =>
        intro hi
        obtain ⟨x0', hx0', hr⟩ := (Finset.mem_filter.mp (ih (by omega))).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0', hx0',
          hr.tail (List.isChain_iff_getElem.mp hCch i hi)⟩
    -- Pick witness component `jw i` for each step `i` (`i + 1 < C.length`)!
    let jw (i : ℕ) (hi : i + 1 < C.length) : R.J := (List.isChain_iff_getElem.mp hCch i hi).2.2.choose
    have hjw_spec : ∀ (i : ℕ) (hi : i + 1 < C.length),
        s(Sum.inl C[i + 1], Sum.inr (jw i hi)) ∈ E ∧
        R.hybridBip.Adj (Sum.inl (C[i]'(by omega))) (Sum.inr (jw i hi)) ∧
        (R.isAType (jw i hi) (C[i]'(by omega)) ∨ R.cDeg E (jw i hi) = 0 ∨ R.isCType (jw i hi) C[i + 1]) :=
      fun i hi => (List.isChain_iff_getElem.mp hCch i hi).2.2.choose_spec
    have hC_deg1 : ∀ (i : ℕ) (hi : i + 1 < C.length), (R.hlfGraph E).degree (Sum.inl C[i + 1]) = 1 :=
      fun i hi => (List.isChain_iff_getElem.mp hCch i hi).2.1
    -- Crucial repeatability property: if `jw a = jw b = j` with `a < b`, then `isAType j C[b]` AND `isCType j C[a]` AND `¬isCType j C[b + 1]`!
    have hjw_repeat : ∀ (a b : ℕ) (ha : a + 1 < C.length) (hb : b + 1 < C.length),
        a < b → jw a ha = jw b hb → R.isAType (jw b hb) (C[b]'(by omega)) := by
      intro a b ha hb hab hjeq
      have hno := hC_no_short a (b + 1) (by omega) hb (by omega)
      have hne_ab1 : C[a]'(by omega) ≠ C[b + 1] := fun h => by
        have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
      have hstep_b := hjw_spec b hb
      have hstep_a := hjw_spec a ha
      -- If `¬(isAType (jw b) C[a] ∨ cDeg E (jw b) = 0 ∨ isCType (jw b) C[b+1])`, then `cDeg E (jw b) ≠ 0` and `¬isCType (jw b) C[b+1]`!
      have hnot_or : ¬(R.isAType (jw b hb) (C[a]'(by omega)) ∨ R.cDeg E (jw b hb) = 0 ∨ R.isCType (jw b hb) C[b + 1]) :=
        fun h => hno ⟨hne_ab1, hC_deg1 b hb, jw b hb, hstep_b.1, hjeq ▸ hstep_a.2.1, h⟩
      push Not at hnot_or
      rcases hstep_b.2.2 with hA | h0 | hC
      · exact hA
      · exact (hnot_or.2.1 h0).elim
      · exact (hnot_or.2.2 hC).elim
    -- Execute steps `0, 1, ..., t - 1` by induction on `t < C.length`!
    have hexec : ∀ (t : ℕ) (ht : t < C.length),
        ∃ Et : Finset (Sym2 R.hlfV),
          R.IsValidHLF Et ∧ Et.card = E.card ∧ (R.hlfK0 Et).card = (R.hlfK0 E).card ∧
          C[t] ∈ R.hlfK0 Et ∧
          (∀ j : R.J, (R.hlfGraph Et).degree (Sum.inr j) = (R.hlfGraph E).degree (Sum.inr j)) ∧
          (∀ (r : ℕ) (hr : t < r) (hr' : r < C.length),
            (R.hlfGraph Et).degree (Sum.inl C[r]) = 1 ∧
            ∀ j : R.J, s(Sum.inl C[r], Sum.inr j) ∈ Et ↔ s(Sum.inl C[r], Sum.inr j) ∈ E) ∧
          (∀ y : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl y) = 2 →
            (R.hlfGraph Et).degree (Sum.inl y) = 2 ∧
            ∀ j : R.J, s(Sum.inl y, Sum.inr j) ∈ Et ↔ s(Sum.inl y, Sum.inr j) ∈ E) ∧
          (∀ j : R.J, (∀ (a : ℕ) (ha : a < t), jw a (by omega) ≠ j) → R.cDeg Et j = R.cDeg E j) := by
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨E, hV, rfl, rfl, by rwa [← List.head_eq_getElem_zero hCne], fun _ => rfl,
          fun r hr hr' => ⟨?_, fun _ => Iff.rfl⟩,
          fun _ hy => ⟨hy, fun _ => Iff.rfl⟩, fun _ _ => rfl⟩
        have h1 := hC_deg1 (r - 1) (by omega)
        have h2 : C[r - 1 + 1]'(by omega) = C[r] := by congr 1; omega
        rw [h2] at h1; exact h1
      | succ t ih =>
        intro ht
        obtain ⟨Et, hVt, hcardt, hK0t, hCtK0, hdegJt, hfuture, hdeg2t, hcDeg_untouched⟩ := ih (by omega)
        set j := jw t ht
        have hspec := hjw_spec t ht
        have hmem_Et : s(Sum.inl C[t + 1], Sum.inr j) ∈ Et :=
          ((hfuture (t + 1) (by omega) ht).2 j).mpr hspec.1
        have hdegCt0 : (R.hlfGraph Et).degree (Sum.inl (C[t]'(by omega))) = 0 := (Finset.mem_filter.mp hCtK0).2
        have hnot_Et : s(Sum.inl (C[t]'(by omega)), Sum.inr j) ∉ Et := fun hm => by
          have hpos : 0 < (R.hlfGraph Et).degree (Sum.inl (C[t]'(by omega))) := by
            rw [← (R.hlfGraph Et).card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hVt.1).mpr hm)⟩
          omega
        have hne_tt1 : C[t]'(by omega) ≠ C[t + 1] := fun h => by
          have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
        set Et1 := insert s(Sum.inr j, Sum.inl (C[t]'(by omega))) (Et.erase s(Sum.inr j, Sum.inl C[t + 1]))
        have hEt1_eq : Et1 = insert s(Sum.inl (C[t]'(by omega)), Sum.inr j) (Et.erase s(Sum.inl C[t + 1], Sum.inr j)) := by
          dsimp only [Et1]; congr 1
          · exact Sym2.eq_swap
          · congr 1; exact Sym2.eq_swap
        obtain ⟨hsub1, hcard1, hdj1, hdCt1, hdCt, hother1⟩ :=
          R.hlfGraph_swap_degree hVt.1 (Sym2.eq_swap ▸ hmem_Et) hspec.2.1.symm
            (fun h => hnot_Et (Sym2.eq_swap ▸ h)) (fun h => hne_tt1 (Sum.inl.inj h).symm)
        change Et1 ⊆ R.hybridBip.edgeFinset at hsub1
        change Et1.card = Et.card at hcard1
        change (R.hlfGraph Et1).degree (Sum.inr j) = (R.hlfGraph Et).degree (Sum.inr j) at hdj1
        change (R.hlfGraph Et1).degree (Sum.inl C[t + 1]) + 1 = (R.hlfGraph Et).degree (Sum.inl C[t + 1]) at hdCt1
        change (R.hlfGraph Et1).degree (Sum.inl (C[t]'(by omega))) = (R.hlfGraph Et).degree (Sum.inl (C[t]'(by omega))) + 1 at hdCt
        change ∀ v, v ≠ Sum.inr j → v ≠ Sum.inl C[t + 1] → v ≠ Sum.inl (C[t]'(by omega)) →
          (R.hlfGraph Et1).degree v = (R.hlfGraph Et).degree v at hother1
        have hacyc1 : (R.hlfGraph Et1).IsAcyclic := by
          have hacyc_er : (R.hlfGraph (Et.erase s(Sum.inr j, Sum.inl C[t + 1]))).IsAcyclic :=
            nucs_isAcyclic_of_le (fun u v huv => (R.hlfGraph_adj_iff hVt.1).mpr
              (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hVt.1)).mp huv))) hVt.2.1
          have hnr : ¬(R.hlfGraph (Et.erase s(Sum.inr j, Sum.inl C[t + 1]))).Reachable (Sum.inr j) (Sum.inl (C[t]'(by omega))) := by
            intro ⟨w⟩
            have hstep : ∀ {u v : R.hlfV}, (R.hlfGraph (Et.erase s(Sum.inr j, Sum.inl C[t + 1]))).Walk u v →
                u = Sum.inl (C[t]'(by omega)) → v = Sum.inr j → False := by
              intro u v p
              cases p with
              | nil => intro h1 h2; exact Sum.inl_ne_inr (h1.symm.trans h2)
              | @cons _ w2 _ hadj _ =>
                intro h1 _
                have hEt_adj : (R.hlfGraph Et).Adj (Sum.inl (C[t]'(by omega))) w2 :=
                  h1 ▸ (R.hlfGraph_adj_iff hVt.1).mpr (Finset.mem_of_mem_erase
                    ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hVt.1)).mp hadj))
                have hpos : 0 < (R.hlfGraph Et).degree (Sum.inl (C[t]'(by omega))) := by
                  rw [← (R.hlfGraph Et).card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨w2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hEt_adj⟩
                omega
            exact hstep w.reverse rfl rfl
          exact nucs_isAcyclic_of_add_bridge hacyc_er hnr (fun u v huv hne => by
            rcases Finset.mem_insert.mp ((R.hlfGraph_adj_iff hsub1).mp huv) with h1 | h2
            · exact (hne h1).elim
            · exact (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hVt.1)).mpr h2)
        have hdegCt1_Et : (R.hlfGraph Et).degree (Sum.inl C[t + 1]) = 1 := (hfuture (t + 1) (by omega) ht).1
        have hdeg2_1 : ∀ v : R.hlfV, (R.hlfGraph Et1).degree v ≤ 2 := by
          intro v
          by_cases h1 : v = Sum.inr j
          · rw [h1]; have := hVt.2.2.1 (Sum.inr j); omega
          · by_cases h2 : v = Sum.inl C[t + 1]
            · rw [h2]; omega
            · by_cases h3 : v = Sum.inl (C[t]'(by omega))
              · rw [h3]; omega
              · rw [hother1 v h1 h2 h3]; exact hVt.2.2.1 v
        -- Check `cDeg Et1 j' ≤ 1`!
        have hcDeg1_all : ∀ j' : R.J, R.cDeg Et1 j' ≤ 1 := by
          intro j'
          rw [hEt1_eq]
          obtain ⟨hins_o, hins_s⟩ := R.cDeg_insert_edge (E := Et.erase s(Sum.inl C[t + 1], Sum.inr j))
            (x := C[t]'(by omega)) (j := j) (fun h => hnot_Et (Finset.mem_of_mem_erase h))
          obtain ⟨her_o, her_s⟩ := R.cDeg_erase_edge hmem_Et
          by_cases hjj' : j' = j
          · rw [hjj', hins_s]
            by_cases htouched : ∃ (a : ℕ) (ha : a < t), jw a (by omega) = j
            · obtain ⟨a, ha, hja⟩ := htouched
              have hA := hjw_repeat a t (by omega) ht ha hja
              have hnotC : ¬R.isCType j (C[t]'(by omega)) := (R.isAType_iff_not_isCType hspec.2.1).mp hA
              simp only [hnotC, ↓reduceIte, add_zero]
              have := hVt.2.2.2 j; omega
            · push Not at htouched
              have hEqc : R.cDeg Et j = R.cDeg E j := hcDeg_untouched j htouched
              rcases hspec.2.2 with hA | h0 | hC
              · have hnotC : ¬R.isCType j (C[t]'(by omega)) := (R.isAType_iff_not_isCType hspec.2.1).mp hA
                simp only [hnotC, ↓reduceIte, add_zero]; have := hVt.2.2.2 j; omega
              · change R.cDeg E j = 0 at h0
                have : R.cDeg (Et.erase s(Sum.inl C[t + 1], Sum.inr j)) j = 0 := by omega
                rw [this]; split_ifs <;> omega
              · change R.isCType j C[t + 1] at hC
                simp only [hC, ↓reduceIte] at her_s
                have := hVt.2.2.2 j; split_ifs <;> omega
          · rw [hins_o j' hjj', her_o j' hjj']; exact hVt.2.2.2 j'
        have hK0_eq : R.hlfK0 Et1 = insert C[t + 1] ((R.hlfK0 Et).erase (C[t]'(by omega))) := by
          ext y; simp only [hlfK0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
          by_cases hy1 : y = C[t + 1]
          · subst hy1; simp only [true_or, iff_true]; omega
          · by_cases hy0 : y = C[t]'(by omega)
            · subst hy0; simp only [hy1, false_or, ne_eq, not_true_eq_false, false_and, iff_false]; omega
            · simp only [hy1, false_or, ne_eq, hy0, not_false_eq_true, true_and]
              have hdegEq : (R.hlfGraph Et1).degree (Sum.inl y) = (R.hlfGraph Et).degree (Sum.inl y) :=
                hother1 (Sum.inl y) Sum.inl_ne_inr (fun h => hy1 (Sum.inl.inj h)) (fun h => hy0 (Sum.inl.inj h))
              rw [hdegEq]
        have hK0card1 : (R.hlfK0 Et1).card = (R.hlfK0 E).card := by
          have hnot_in : C[t + 1] ∉ (R.hlfK0 Et).erase (C[t]'(by omega)) := fun h => by
            have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2; omega
          rw [hK0_eq, Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem hCtK0]
          have hpos : 1 ≤ (R.hlfK0 Et).card := Finset.card_pos.mpr ⟨_, hCtK0⟩; omega
        have hedge_unch : ∀ (y : Option ↥R.K), y ≠ C[t]'(by omega) → y ≠ C[t + 1] →
            ∀ j' : R.J, s(Sum.inl y, Sum.inr j') ∈ Et1 ↔ s(Sum.inl y, Sum.inr j') ∈ Et := by
          intro y hy0 hy1 j'
          rw [hEt1_eq, Finset.mem_insert, Finset.mem_erase, Sym2.eq_iff, ne_eq, Sym2.eq_iff]
          constructor
          · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, hm⟩)
            · exact (hy0 (Sum.inl.inj h1)).elim
            · exact (Sum.inl_ne_inr h1).elim
            · exact hm
          · intro hm; right; refine ⟨?_, hm⟩
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hy1 (Sum.inl.inj h1)
            · exact Sum.inl_ne_inr h1
        refine ⟨Et1, ⟨hsub1, hacyc1, hdeg2_1, hcDeg1_all⟩, by omega, hK0card1,
          hK0_eq.symm ▸ Finset.mem_insert_self _ _, fun j' => ?_, fun r hr hr' => ?_, fun y hy => ?_, fun j' hno => ?_⟩
        · by_cases hjj' : j' = j
          · rw [hjj', ← hdegJt j]; exact hdj1
          · rw [← hdegJt j']; exact hother1 (Sum.inr j') (fun h => hjj' (Sum.inr.inj h)) Sum.inr_ne_inl Sum.inr_ne_inl
        · have hr0 : C[r] ≠ C[t]'(by omega) := fun h => by have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
          have hr1 : C[r] ≠ C[t + 1] := fun h => by have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
          have hprev := hfuture r (by omega) hr'
          refine ⟨?_, fun j' => (hedge_unch C[r] hr0 hr1 j').trans (hprev.2 j')⟩
          have hdegEq := hother1 (Sum.inl C[r]) Sum.inl_ne_inr (fun h => hr1 (Sum.inl.inj h)) (fun h => hr0 (Sum.inl.inj h))
          exact hdegEq.trans hprev.1
        · have hy0 : y ≠ C[t]'(by omega) := fun h => by
            rw [h] at hy
            by_cases ht0 : t = 0
            · have : C[t]'(by omega) ∈ R.hlfK0 E := by
                have h1 : C[t]'(by omega) = C[0]'(by omega) := by congr 1
                rw [h1, ← List.head_eq_getElem_zero hCne]; exact hChd
              have := (Finset.mem_filter.mp this).2; omega
            · have h1 := hC_deg1 (t - 1) (by omega)
              have h2 : C[t - 1 + 1]'(by omega) = C[t]'(by omega) := by congr 1; omega
              rw [h2] at h1; omega
          have hy1 : y ≠ C[t + 1] := fun h => by rw [h] at hy; have := hC_deg1 t ht; omega
          have hprev := hdeg2t y hy
          refine ⟨?_, fun j' => (hedge_unch y hy0 hy1 j').trans (hprev.2 j')⟩
          have hdegEq := hother1 (Sum.inl y) Sum.inl_ne_inr (fun h => hy1 (Sum.inl.inj h)) (fun h => hy0 (Sum.inl.inj h))
          exact hdegEq.trans hprev.1
        · have hjj' : j' ≠ j := (hno t (by omega)).symm
          rw [hEt1_eq]
          obtain ⟨hins_o, _⟩ := R.cDeg_insert_edge (E := Et.erase s(Sum.inl C[t + 1], Sum.inr j))
            (x := C[t]'(by omega)) (j := j) (fun h => hnot_Et (Finset.mem_of_mem_erase h))
          obtain ⟨her_o, _⟩ := R.cDeg_erase_edge hmem_Et
          rw [hins_o j' hjj', her_o j' hjj']
          exact hcDeg_untouched j' (fun a ha => hno a (by omega))
    -- Apply `hexec` at `t = C.length - 1` (where `C[t] = x`), AND for any `j` with `cDeg E j = 0`, at the earliest touching index!
    have hClen_pos : 0 < C.length := List.length_pos_of_ne_nil hCne
    obtain ⟨E', hV', hcard', hK0', hxK0', hdegJ', _, hdeg2', _⟩ := hexec (C.length - 1) (by omega)
    have hClast : C[C.length - 1]'(by omega) = x := by rw [← List.getLast_eq_getElem hCne]; exact hCgl
    rw [hClast] at hxK0'
    refine ⟨E', hV', hcard', hK0', hxK0', hdegJ', hdeg2', fun j hxj hc0 => ?_⟩
    -- Find minimum `a < C.length` such that `a = C.length - 1 ∨ jw a = j`!
    let hitSet : Finset (Fin C.length) :=
      Finset.univ.filter (fun a : Fin C.length => a.1 = C.length - 1 ∨ ∃ ha : a.1 + 1 < C.length, jw a.1 ha = j)
    have hhit_ne : hitSet.Nonempty := ⟨⟨C.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    obtain ⟨a, haHit, hamin⟩ := Finset.exists_min_image hitSet Fin.val hhit_ne
    have hno_before : ∀ (b : ℕ) (hb : b < a.1), jw b (by omega) ≠ j := fun b hb hjeq => by
      have hb_lt : b < C.length := lt_trans hb a.2
      have hb1_lt : b + 1 < C.length := by have := a.2; omega
      have hbHit : (⟨b, hb_lt⟩ : Fin C.length) ∈ hitSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb1_lt, hjeq⟩⟩
      have hminb : a.1 ≤ b := hamin ⟨b, hb_lt⟩ hbHit
      omega
    obtain ⟨Ea, hVa, hcarda, hK0a, hCaK0, hdegJa, _, hdeg2a, hcDega⟩ := hexec a.1 a.2
    have hCa_adj : R.hybridBip.Adj (Sum.inl (C[a.1]'a.2)) (Sum.inr j) := by
      rcases (Finset.mem_filter.mp haHit).2 with hlast | ⟨ha1, hjw_eq⟩
      · have hEq : C[a.1]'a.2 = x := by rw [← hClast]; congr 1
        rwa [hEq]
      · exact hjw_eq ▸ (hjw_spec a.1 ha1).2.1
    exact ⟨C[a.1]'a.2, hC_in_Kbad a.1 a.2, Ea, hVa, hcarda, hK0a, hCaK0, hCa_adj,
      (hcDega j hno_before).trans hc0, hdegJa j, fun y hy => ⟨(hdeg2a y hy).1, (hdeg2a y hy).2 j⟩⟩

/-- Helper for `hlf_K0_empty`: build a `G`-chain `M` covering `K_rem ∪ Ibad2.biUnion R.comp`
starting at ANY `x ∈ K_rem` and ending in `K_rem`, given degree-`2` components `Ibad2` whose
`E`-neighbors all lie in `K_rem` with degree `≤ 1` in `E`. -/
private lemma hlf_K0_build_M {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E)
    {K_rem : Finset α} {Ibad2 : Finset R.J}
    (hK_rem_sub : K_rem ⊆ R.K)
    (hIbad2_deg2 : ∀ j ∈ Ibad2, (R.hlfGraph E).degree (Sum.inr j) = 2)
    (hIbad2_nb : ∀ j ∈ Ibad2, ∀ x : Option ↥R.K, s(Sum.inl x, Sum.inr j) ∈ E →
      ∃ kx : ↥R.K, x = some kx ∧ kx.1 ∈ K_rem)
    (hK_rem_deg1 : ∀ y : ↥R.K, y.1 ∈ K_rem → (R.hlfGraph E).degree (Sum.inl (some y)) ≤ 1) :
    ∀ x ∈ K_rem, ∃ M : List α, ∃ hMne : M ≠ [],
      M.Nodup ∧ M.IsChain R.G.Adj ∧ M.head hMne = x ∧ M.getLast hMne ∈ K_rem ∧
      ∀ v, v ∈ M ↔ v ∈ K_rem ∨ ∃ j ∈ Ibad2, v ∈ R.comp j := by
  have hcherry : ∀ j ∈ Ibad2, ∃ y1 y2 : α, y1 ≠ y2 ∧ y1 ∈ K_rem ∧ y2 ∈ K_rem ∧
      (∀ y : ↥R.K, s(Sum.inl (some y), Sum.inr j) ∈ E ↔ y.1 = y1 ∨ y.1 = y2) ∧
      ∃ Lc : List α, ∃ hne : Lc ≠ [], Lc.Nodup ∧ Lc.IsChain R.G.Adj ∧
        Lc.head hne = y1 ∧ Lc.getLast hne = y2 ∧
        ∀ v, v ∈ Lc ↔ v = y1 ∨ v = y2 ∨ v ∈ R.comp j := by
    intro j hj2
    have hdj2 := hIbad2_deg2 j hj2
    have hnb_card : ((R.hlfGraph E).neighborFinset (Sum.inr j)).card = 2 := by
      rw [(R.hlfGraph E).card_neighborFinset_eq_degree]; exact hdj2
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hnb_card
    have haE : (R.hlfGraph E).Adj (Sum.inr j) a := (SimpleGraph.mem_neighborFinset _ _ _).mp (hpair.symm ▸ Finset.mem_insert_self _ _)
    have hbE : (R.hlfGraph E).Adj (Sum.inr j) b := (SimpleGraph.mem_neighborFinset _ _ _).mp (hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨xa, rfl⟩ := R.hlfGraph_bip_right hV.1 haE
    obtain ⟨xb, rfl⟩ := R.hlfGraph_bip_right hV.1 hbE
    have hxaE : s(Sum.inl xa, Sum.inr j) ∈ E := (R.hlfGraph_adj_iff hV.1).mp haE.symm
    have hxbE : s(Sum.inl xb, Sum.inr j) ∈ E := (R.hlfGraph_adj_iff hV.1).mp hbE.symm
    obtain ⟨ka, rfl, hkaRem⟩ := hIbad2_nb j hj2 xa hxaE
    obtain ⟨kb, rfl, hkbRem⟩ := hIbad2_nb j hj2 xb hxbE
    have hne_ab : ka.1 ≠ kb.1 := fun h => hab (congrArg (Sum.inl ∘ some) (Subtype.ext h))
    have hiff : ∀ y : ↥R.K, s(Sum.inl (some y), Sum.inr j) ∈ E ↔ y.1 = ka.1 ∨ y.1 = kb.1 := by
      intro y; constructor
      · intro hm
        have hmem : Sum.inl (some y) ∈ (R.hlfGraph E).neighborFinset (Sum.inr j) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr (Sym2.eq_swap ▸ hm))
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl (congrArg Subtype.val (Option.some.inj (Sum.inl.inj h)))
        · exact Or.inr (congrArg Subtype.val (Option.some.inj (Sum.inl.inj h)))
      · rintro (h | h)
        · exact (Subtype.ext h).symm ▸ hxaE
        · exact (Subtype.ext h).symm ▸ hxbE
    have hkaB : ka.1 ∈ R.B j := SimpleGraph.mem_edgeFinset.mp (hV.1 hxaE)
    have hkbB : kb.1 ∈ R.B j := SimpleGraph.mem_edgeFinset.mp (hV.1 hxbE)
    refine ⟨ka.1, kb.1, hne_ab, hkaRem, hkbRem, hiff, ?_⟩
    by_cases hjK2 : R.isK2 j
    · have hnotBothC : ka.1 ∈ R.A j ∨ kb.1 ∈ R.A j := by
        by_contra hnot; push Not at hnot
        have hkaC : ka.1 ∈ R.C j := Finset.mem_sdiff.mpr ⟨hkaB, hnot.1⟩
        have hkbC : kb.1 ∈ R.C j := Finset.mem_sdiff.mpr ⟨hkbB, hnot.2⟩
        have hsub : ({some ka, some kb} : Finset (Option ↥R.K)) ⊆
            Finset.univ.filter (fun x : Option ↥R.K => s(Sum.inl x, Sum.inr j) ∈ E ∧ R.isCType j x) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxaE, hkaC⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbE, hkbC⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => hne_ab (congrArg Subtype.val (Option.some.inj h)))] at hle
        have := hV.2.2.2 j; dsimp only [cDeg] at this; omega
      have huv_ne := (R.isK2_iff_ne j).mp hjK2
      have huv_adj := R.repU_adj_repV j hjK2
      have hka_u : ka.1 ≠ R.repU j := fun h => R.repU_not_mem_K j (h ▸ ka.2)
      have hka_v : ka.1 ≠ R.repV j := fun h => R.repV_not_mem_K j (h ▸ ka.2)
      have hkb_u : kb.1 ≠ R.repU j := fun h => R.repU_not_mem_K j (h ▸ kb.2)
      have hkb_v : kb.1 ≠ R.repV j := fun h => R.repV_not_mem_K j (h ▸ kb.2)
      rcases hnotBothC with hkaA | hkbA
      · refine ⟨[ka.1, R.repV j, R.repU j, kb.1], List.cons_ne_nil _ _,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
             exact ⟨⟨hka_v, hka_u, hne_ab⟩, ⟨huv_ne.symm, hkb_v.symm⟩, hkb_u.symm⟩,
          by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
             exact ⟨(Finset.mem_filter.mp hkaA).2.symm, huv_adj.symm, (Finset.mem_filter.mp hkbB).2⟩,
          rfl, rfl, fun v => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)⟩
      · refine ⟨[ka.1, R.repU j, R.repV j, kb.1], List.cons_ne_nil _ _,
          by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
             exact ⟨⟨hka_u, hka_v, hne_ab⟩, ⟨huv_ne, hkb_u.symm⟩, hkb_v.symm⟩,
          by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
             exact ⟨(Finset.mem_filter.mp hkaB).2.symm, huv_adj, (Finset.mem_filter.mp hkbA).2⟩,
          rfl, rfl, fun v => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inl rfl)
            · rintro (rfl | rfl | rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))⟩
    · have hka_u : ka.1 ≠ R.repU j := fun h => R.repU_not_mem_K j (h ▸ ka.2)
      have hkb_u : kb.1 ≠ R.repU j := fun h => R.repU_not_mem_K j (h ▸ kb.2)
      refine ⟨[ka.1, R.repU j, kb.1], List.cons_ne_nil _ _,
        by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
           exact ⟨⟨hka_u, hne_ab⟩, hkb_u.symm⟩,
        by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
           exact ⟨(Finset.mem_filter.mp hkaB).2.symm, (Finset.mem_filter.mp hkbB).2⟩,
        rfl, rfl, fun v => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, R.comp_eq_pair, R.repV_eq_repU_of_not_isK2 j hjK2, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)⟩
  let cherryEnds : Finset α := Ibad2.attach.biUnion (fun j =>
    {(hcherry j.1 j.2).choose, (hcherry j.1 j.2).choose_spec.choose})
  let freeRem : Finset α := K_rem \ cherryEnds
  let cherryList (j : ↥Ibad2) : List α := (hcherry j.1 j.2).choose_spec.choose_spec.2.2.2.2.choose
  have hcherry_disj : ∀ j1 j2 : ↥Ibad2, j1 ≠ j2 → List.Disjoint (cherryList j1) (cherryList j2) := by
    intro j1 j2 hne v hv1 hv2
    have hspec1 := (hcherry j1.1 j1.2).choose_spec.choose_spec
    have hspec2 := (hcherry j2.1 j2.2).choose_spec.choose_spec
    have hm1 := (hspec1.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mp hv1
    have hm2 := (hspec2.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mp hv2
    rcases hm1 with h1 | h1 | hc1 <;> rcases hm2 with h2 | h2 | hc2
    · have hvRem : v ∈ K_rem := h1.symm ▸ hspec1.2.1
      have hvK : v ∈ R.K := hK_rem_sub hvRem
      have h1E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j1.1) ∈ E := (hspec1.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inl h1)
      have h2E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j2.1) ∈ E := (hspec2.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inl h2)
      have hsub : ({Sum.inr j1.1, Sum.inr j2.1} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some ⟨v, hvK⟩)) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hw with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hne (Subtype.ext (Sum.inr.inj h))), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
      have := hK_rem_deg1 ⟨v, hvK⟩ hvRem; omega
    · have hvRem : v ∈ K_rem := h1.symm ▸ hspec1.2.1
      have hvK : v ∈ R.K := hK_rem_sub hvRem
      have h1E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j1.1) ∈ E := (hspec1.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inl h1)
      have h2E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j2.1) ∈ E := (hspec2.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inr h2)
      have hsub : ({Sum.inr j1.1, Sum.inr j2.1} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some ⟨v, hvK⟩)) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hw with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hne (Subtype.ext (Sum.inr.inj h))), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
      have := hK_rem_deg1 ⟨v, hvK⟩ hvRem; omega
    · exact (Finset.mem_filter.mp hc2).2.choose (hK_rem_sub (h1.symm ▸ hspec1.2.1))
    · have hvRem : v ∈ K_rem := h1.symm ▸ hspec1.2.2.1
      have hvK : v ∈ R.K := hK_rem_sub hvRem
      have h1E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j1.1) ∈ E := (hspec1.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inr h1)
      have h2E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j2.1) ∈ E := (hspec2.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inl h2)
      have hsub : ({Sum.inr j1.1, Sum.inr j2.1} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some ⟨v, hvK⟩)) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hw with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hne (Subtype.ext (Sum.inr.inj h))), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
      have := hK_rem_deg1 ⟨v, hvK⟩ hvRem; omega
    · have hvRem : v ∈ K_rem := h1.symm ▸ hspec1.2.2.1
      have hvK : v ∈ R.K := hK_rem_sub hvRem
      have h1E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j1.1) ∈ E := (hspec1.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inr h1)
      have h2E : s(Sum.inl (some ⟨v, hvK⟩), Sum.inr j2.1) ∈ E := (hspec2.2.2.2.1 ⟨v, hvK⟩).mpr (Or.inr h2)
      have hsub : ({Sum.inr j1.1, Sum.inr j2.1} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some ⟨v, hvK⟩)) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hw with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hne (Subtype.ext (Sum.inr.inj h))), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
      have := hK_rem_deg1 ⟨v, hvK⟩ hvRem; omega
    · exact (Finset.mem_filter.mp hc2).2.choose (hK_rem_sub (h1.symm ▸ hspec1.2.2.1))
    · exact (Finset.mem_filter.mp hc1).2.choose (hK_rem_sub (h2.symm ▸ hspec2.2.1))
    · exact (Finset.mem_filter.mp hc1).2.choose (hK_rem_sub (h2.symm ▸ hspec2.2.2.1))
    · exact Finset.disjoint_left.mp (R.comp_disjoint (fun h => hne (Subtype.ext h))) hc1 hc2
  have hglue : ∀ (bs : List (List α)) (hbsne : bs ≠ []),
      (∀ B ∈ bs, ∃ hne : B ≠ [], B.Nodup ∧ B.IsChain R.G.Adj ∧ B.head hne ∈ K_rem ∧ B.getLast hne ∈ K_rem) →
      bs.Pairwise List.Disjoint →
      ∃ M : List α, ∃ hMne : M ≠ [], M.Nodup ∧ M.IsChain R.G.Adj ∧
        (∀ h1 : bs.head hbsne ≠ [], M.head hMne = (bs.head hbsne).head h1) ∧
        M.getLast hMne ∈ K_rem ∧ ∀ v, v ∈ M ↔ ∃ B ∈ bs, v ∈ B := by
    intro bs
    induction bs with
    | nil => intro h; exact (h rfl).elim
    | cons B rest ih =>
      intro _ hprops hpw
      obtain ⟨hBne, hBnd, hBch, _, hBgl⟩ := hprops B (List.mem_cons_self ..)
      cases rest with
      | nil => exact ⟨B, hBne, hBnd, hBch, fun _ => rfl, hBgl, fun v => by simp⟩
      | cons B2 rest' =>
        obtain ⟨M, hMne, hMnd, hMch, hMhd_eq, hMgl, hMmem⟩ := ih (List.cons_ne_nil _ _)
          (fun C hC => hprops C (List.mem_cons_of_mem _ hC)) (List.pairwise_cons.mp hpw).2
        have hdisjBM : List.Disjoint B M := fun v hvB hvM => by
          obtain ⟨C, hC, hvC⟩ := (hMmem v).mp hvM
          exact (List.pairwise_cons.mp hpw).1 C hC hvB hvC
        have hB2ne := (hprops B2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).choose
        have hMhd_K : M.head hMne ∈ K_rem := by
          rw [hMhd_eq hB2ne]; exact (hprops B2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).choose_spec.2.2.1
        have hbridge : R.G.Adj (B.getLast hBne) (M.head hMne) :=
          R.hNCS.1 (hK_rem_sub hBgl) (hK_rem_sub hMhd_K)
            (fun heq => hdisjBM (List.getLast_mem hBne) (heq ▸ List.head_mem hMne))
        refine ⟨B ++ M, List.append_ne_nil_of_left_ne_nil hBne _,
          List.nodup_append.mpr ⟨hBnd, hMnd, fun a ha b hb heq => hdisjBM ha (heq ▸ hb)⟩,
          nucs_isChain_append hBch hMch (fun _ _ => hbridge),
          fun _ => List.head_append_of_ne_nil hBne,
          by rw [List.getLast_append_right hMne]; exact hMgl,
          fun v => by rw [List.mem_append, hMmem]; simp⟩
  intro x hxRem
  let allBlocks (first : List α) (skipJ : Option ↥Ibad2) (skipU : Option α) : List (List α) :=
    first ::
      ((Ibad2.attach.filter (fun j => some j ≠ skipJ)).toList.map cherryList ++
       (freeRem.filter (fun u => some u ≠ skipU)).toList.map (fun u => [u]))
  have hcherry_prop : ∀ j : ↥Ibad2, ∃ hne : cherryList j ≠ [],
      (cherryList j).Nodup ∧ (cherryList j).IsChain R.G.Adj ∧
      (cherryList j).head hne ∈ K_rem ∧ (cherryList j).getLast hne ∈ K_rem := fun j => by
    have hs := (hcherry j.1 j.2).choose_spec.choose_spec
    refine ⟨hs.2.2.2.2.choose_spec.choose, hs.2.2.2.2.choose_spec.choose_spec.1,
      hs.2.2.2.2.choose_spec.choose_spec.2.1,
      hs.2.2.2.2.choose_spec.choose_spec.2.2.1.symm ▸ hs.2.1,
      hs.2.2.2.2.choose_spec.choose_spec.2.2.2.1.symm ▸ hs.2.2.1⟩
  have hcherry_free_disj : ∀ (j : ↥Ibad2) (u : α), u ∈ freeRem → List.Disjoint (cherryList j) [u] := by
    intro j u hu v hv1 hv2
    rw [List.mem_singleton.mp hv2] at hv1
    have hs := (hcherry j.1 j.2).choose_spec.choose_spec
    rcases (hs.2.2.2.2.choose_spec.choose_spec.2.2.2.2 u).mp hv1 with h | h | hc
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_attach _ _, Finset.mem_insert.mpr (Or.inl h)⟩)
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_attach _ _, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))⟩)
    · exact (Finset.mem_filter.mp hc).2.choose (hK_rem_sub (Finset.mem_sdiff.mp hu).1)
  by_cases hxEnd : x ∈ cherryEnds
  · obtain ⟨j0, _, hj0mem⟩ := Finset.mem_biUnion.mp hxEnd
    have hs := (hcherry j0.1 j0.2).choose_spec.choose_spec
    let B0 : List α := if x = (hcherry j0.1 j0.2).choose then cherryList j0 else (cherryList j0).reverse
    have hB0_mem : ∀ v, v ∈ B0 ↔ v ∈ cherryList j0 := fun v => by
      dsimp only [B0]; split_ifs <;> simp
    have hB0_prop : ∃ hne : B0 ≠ [], B0.Nodup ∧ B0.IsChain R.G.Adj ∧ B0.head hne = x ∧ B0.head hne ∈ K_rem ∧ B0.getLast hne ∈ K_rem := by
      obtain ⟨hne, hnd, hch, hhd, hgl⟩ := hcherry_prop j0
      dsimp only [B0]
      split_ifs with h1
      · exact ⟨hne, hnd, hch, hs.2.2.2.2.choose_spec.choose_spec.2.2.1.trans h1.symm, hhd, hgl⟩
      · have h2 : x = (hcherry j0.1 j0.2).choose_spec.choose :=
          Finset.mem_singleton.mp ((Finset.mem_insert.mp hj0mem).resolve_left h1)
        refine ⟨by simp [hne], List.nodup_reverse.mpr hnd, by rw [List.isChain_reverse]; exact hch.imp (fun _ _ h => h.symm),
          by rw [List.head_reverse]; exact hs.2.2.2.2.choose_spec.choose_spec.2.2.2.1.trans h2.symm,
          by rw [List.head_reverse]; exact hgl, by rw [List.getLast_reverse]; exact hhd⟩
    let bs := allBlocks B0 (some j0) none
    have hpw : bs.Pairwise List.Disjoint := by
      rw [List.pairwise_cons]
      refine ⟨fun B hB => ?_, ?_⟩
      · rcases List.mem_append.mp hB with h1 | h2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
          have hjne : j ≠ j0 := fun h => (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2 (congrArg some h)
          intro v hv1 hv2; exact hcherry_disj j0 j hjne.symm ((hB0_mem v).mp hv1) hv2
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          intro v hv1 hv2; exact hcherry_free_disj j0 u (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1 ((hB0_mem v).mp hv1) hv2
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, fun B1 hB1 B2 hB2 => ?_⟩
        · rw [List.pairwise_map]
          exact ((Finset.nodup_toList _).imp (fun {a b} hab => hcherry_disj a b hab))
        · rw [List.pairwise_map]
          exact ((Finset.nodup_toList _).imp (fun {a b} hab v hv1 hv2 => hab ((List.mem_singleton.mp hv1).symm.trans (List.mem_singleton.mp hv2))))
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB1
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hB2
          exact hcherry_free_disj j u (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1
    obtain ⟨M, hMne, hMnd, hMch, hMhd, hMgl, hMmem⟩ := hglue bs (List.cons_ne_nil _ _) (fun B hB => by
      rcases List.mem_cons.mp hB with rfl | hrest
      · obtain ⟨hne, hnd, hch, _, hhd, hgl⟩ := hB0_prop; exact ⟨hne, hnd, hch, hhd, hgl⟩
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact hcherry_prop j
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          have huRem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1).1
          exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, huRem, huRem⟩) hpw
    refine ⟨M, hMne, hMnd, hMch, ?_, hMgl, fun v => ?_⟩
    · rw [hMhd hB0_prop.choose]; exact hB0_prop.choose_spec.2.2.1
    · rw [hMmem]; constructor
      · rintro ⟨B, hB, hvB⟩
        rcases List.mem_cons.mp hB with rfl | hrest
        · rcases (hs.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mp ((hB0_mem v).mp hvB) with rfl | rfl | hc
          · exact Or.inl hs.2.1
          · exact Or.inl hs.2.2.1
          · exact Or.inr ⟨j0.1, j0.2, hc⟩
        · rcases List.mem_append.mp hrest with h1 | h2
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
            have hsj := (hcherry j.1 j.2).choose_spec.choose_spec
            rcases (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mp hvB with rfl | rfl | hc
            · exact Or.inl hsj.2.1
            · exact Or.inl hsj.2.2.1
            · exact Or.inr ⟨j.1, j.2, hc⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
            rw [List.mem_singleton.mp hvB]
            exact Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1).1
      · rintro (hvRem | ⟨j, hj2, hvc⟩)
        · by_cases hvEnd : v ∈ cherryEnds
          · obtain ⟨j, _, hjmem⟩ := Finset.mem_biUnion.mp hvEnd
            have hsj := (hcherry j.1 j.2).choose_spec.choose_spec
            have hvC : v ∈ cherryList j := (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mpr (by
              rcases Finset.mem_insert.mp hjmem with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (Finset.mem_singleton.mp h)))
            by_cases hjj0 : j = j0
            · subst hjj0; exact ⟨B0, List.mem_cons_self .., (hB0_mem v).mpr hvC⟩
            · refine ⟨cherryList j, List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun h => hjj0 (Option.some.inj h)⟩), rfl⟩)), hvC⟩
          · refine ⟨[v], List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvRem, hvEnd⟩, Option.some_ne_none _⟩), rfl⟩)), List.mem_singleton_self _⟩
        · let jsub : ↥Ibad2 := ⟨j, hj2⟩
          have hsj := (hcherry j hj2).choose_spec.choose_spec
          have hvC : v ∈ cherryList jsub := (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mpr (Or.inr (Or.inr hvc))
          by_cases hjj0 : jsub = j0
          · rw [hjj0] at hvC; exact ⟨B0, List.mem_cons_self .., (hB0_mem v).mpr hvC⟩
          · refine ⟨cherryList jsub, List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.mpr ⟨jsub, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun h => hjj0 (Option.some.inj h)⟩), rfl⟩)), hvC⟩
  · have hxFree : x ∈ freeRem := Finset.mem_sdiff.mpr ⟨hxRem, hxEnd⟩
    let bs := allBlocks [x] none (some x)
    have hpw : bs.Pairwise List.Disjoint := by
      rw [List.pairwise_cons]
      refine ⟨fun B hB => ?_, ?_⟩
      · rcases List.mem_append.mp hB with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
          exact (hcherry_free_disj j x hxFree).symm
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          have hux : u ≠ x := fun h => (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2 (congrArg some h)
          intro v hv1 hv2; exact hux ((List.mem_singleton.mp hv2).symm.trans (List.mem_singleton.mp hv1))
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, fun B1 hB1 B2 hB2 => ?_⟩
        · rw [List.pairwise_map]; exact (Finset.nodup_toList _).imp (fun {a b} hab => hcherry_disj a b hab)
        · rw [List.pairwise_map]; exact (Finset.nodup_toList _).imp (fun {a b} hab v hv1 hv2 => hab ((List.mem_singleton.mp hv1).symm.trans (List.mem_singleton.mp hv2)))
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB1
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hB2
          exact hcherry_free_disj j u (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1
    obtain ⟨M, hMne, hMnd, hMch, hMhd, hMgl, hMmem⟩ := hglue bs (List.cons_ne_nil _ _) (fun B hB => by
      rcases List.mem_cons.mp hB with rfl | hrest
      · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, hxRem, hxRem⟩
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact hcherry_prop j
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          have huRem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1).1
          exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, huRem, huRem⟩) hpw
    refine ⟨M, hMne, hMnd, hMch, hMhd (List.cons_ne_nil _ _), hMgl, fun v => ?_⟩
    rw [hMmem]; constructor
    · rintro ⟨B, hB, hvB⟩
      rcases List.mem_cons.mp hB with rfl | hrest
      · rw [List.mem_singleton.mp hvB]; exact Or.inl hxRem
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
          have hsj := (hcherry j.1 j.2).choose_spec.choose_spec
          rcases (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mp hvB with rfl | rfl | hc
          · exact Or.inl hsj.2.1
          · exact Or.inl hsj.2.2.1
          · exact Or.inr ⟨j.1, j.2, hc⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          rw [List.mem_singleton.mp hvB]
          exact Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1).1
    · rintro (hvRem | ⟨j, hj2, hvc⟩)
      · by_cases hvx : v = x
        · exact ⟨[x], List.mem_cons_self .., hvx ▸ List.mem_singleton_self _⟩
        · by_cases hvEnd : v ∈ cherryEnds
          · obtain ⟨j, _, hjmem⟩ := Finset.mem_biUnion.mp hvEnd
            have hsj := (hcherry j.1 j.2).choose_spec.choose_spec
            have hvC : v ∈ cherryList j := (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mpr (by
              rcases Finset.mem_insert.mp hjmem with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (Finset.mem_singleton.mp h)))
            exact ⟨cherryList j, List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Option.some_ne_none _⟩), rfl⟩)), hvC⟩
          · exact ⟨[v], List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvRem, hvEnd⟩, fun h => hvx (Option.some.inj h)⟩), rfl⟩)), List.mem_singleton_self _⟩
      · let jsub : ↥Ibad2 := ⟨j, hj2⟩
        have hsj := (hcherry j hj2).choose_spec.choose_spec
        have hvC : v ∈ cherryList jsub := (hsj.2.2.2.2.choose_spec.choose_spec.2.2.2.2 v).mpr (Or.inr (Or.inr hvc))
        exact ⟨cherryList jsub, List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨jsub, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Option.some_ne_none _⟩), rfl⟩)), hvC⟩

/-- **Lemma 6b.2 (`hlf_K0_empty`)**:
If `E` maximizes `E.card` among valid HLFs and then minimizes `(hlfK0 E).card`, then `hlfK0 E = ∅`! -/
private lemma hlf_K0_empty {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E)
    (hmax : ∀ E', R.IsValidHLF E' → E'.card ≤ E.card)
    (hminK0 : ∀ E', R.IsValidHLF E' → E'.card = E.card → (R.hlfK0 E).card ≤ (R.hlfK0 E').card) :
    R.hlfK0 E = ∅ := by
  by_contra hK0ne
  have hK0pos : (R.hlfK0 E).Nonempty := Finset.nonempty_iff_ne_empty.mpr hK0ne
  let Kbad : Finset (Option ↥R.K) :=
    Finset.univ.filter (fun x => ∃ x0 ∈ R.hlfK0 E, Relation.ReflTransGen (R.hlfShiftStep E) x0 x)
  have hshift_exec := R.hlf_K0_shift_exec hV
  -- Helper: swapping `(y, j) ∈ E'` (`deg_{E'}(y) = 2`) for `(x, j)` (`x ∈ K0 E'`) lowers `|K0|` by `1`!
  have hno_deg2_nb : ∀ (E' : Finset (Sym2 R.hlfV)) (x y : Option ↥R.K) (j : R.J),
      R.IsValidHLF E' → E'.card = E.card → (R.hlfK0 E').card = (R.hlfK0 E).card →
      x ∈ R.hlfK0 E' → (R.hlfGraph E').degree (Sum.inl y) = 2 →
      s(Sum.inl y, Sum.inr j) ∈ E' → R.hybridBip.Adj (Sum.inl x) (Sum.inr j) →
      (R.isAType j x ∨ R.cDeg E' j = 0 ∨ R.isCType j y) → False := by
    intro E' x y j hV' hcard' hK0' hxK0' hdy2 hyj hxj hCok
    have hdx0 : (R.hlfGraph E').degree (Sum.inl x) = 0 := (Finset.mem_filter.mp hxK0').2
    have hxy : x ≠ y := fun h => by subst h; omega
    have hnot : s(Sum.inl x, Sum.inr j) ∉ E' := fun hm => by
      have hpos : 0 < (R.hlfGraph E').degree (Sum.inl x) := by
        rw [← (R.hlfGraph E').card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV'.1).mpr hm)⟩
      omega
    set E'' := insert s(Sum.inr j, Sum.inl x) (E'.erase s(Sum.inr j, Sum.inl y))
    have hE''_eq : E'' = insert s(Sum.inl x, Sum.inr j) (E'.erase s(Sum.inl y, Sum.inr j)) := by
      dsimp only [E'']; congr 1
      · exact Sym2.eq_swap
      · congr 1; exact Sym2.eq_swap
    obtain ⟨hsub'', hcard'', hdj'', hdy'', hdx'', hother''⟩ :=
      R.hlfGraph_swap_degree hV'.1 (Sym2.eq_swap ▸ hyj) hxj.symm
        (fun h => hnot (Sym2.eq_swap ▸ h)) (fun h => hxy (Sum.inl.inj h).symm)
    change E'' ⊆ R.hybridBip.edgeFinset at hsub''
    change E''.card = E'.card at hcard''
    change (R.hlfGraph E'').degree (Sum.inr j) = (R.hlfGraph E').degree (Sum.inr j) at hdj''
    change (R.hlfGraph E'').degree (Sum.inl y) + 1 = (R.hlfGraph E').degree (Sum.inl y) at hdy''
    change (R.hlfGraph E'').degree (Sum.inl x) = (R.hlfGraph E').degree (Sum.inl x) + 1 at hdx''
    change ∀ v, v ≠ Sum.inr j → v ≠ Sum.inl y → v ≠ Sum.inl x →
      (R.hlfGraph E'').degree v = (R.hlfGraph E').degree v at hother''
    have hacyc'' : (R.hlfGraph E'').IsAcyclic := by
      have hacyc_er : (R.hlfGraph (E'.erase s(Sum.inr j, Sum.inl y))).IsAcyclic :=
        nucs_isAcyclic_of_le (fun u v huv => (R.hlfGraph_adj_iff hV'.1).mpr
          (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV'.1)).mp huv))) hV'.2.1
      have hnr : ¬(R.hlfGraph (E'.erase s(Sum.inr j, Sum.inl y))).Reachable (Sum.inr j) (Sum.inl x) := by
        intro ⟨w⟩
        have hstep : ∀ {u v : R.hlfV}, (R.hlfGraph (E'.erase s(Sum.inr j, Sum.inl y))).Walk u v →
            u = Sum.inl x → v = Sum.inr j → False := by
          intro u v p; cases p with
          | nil => intro h1 h2; exact Sum.inl_ne_inr (h1.symm.trans h2)
          | @cons _ w2 _ hadj _ =>
            intro h1 _
            have hE'adj : (R.hlfGraph E').Adj (Sum.inl x) w2 := h1 ▸ (R.hlfGraph_adj_iff hV'.1).mpr
              (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV'.1)).mp hadj))
            have hpos : 0 < (R.hlfGraph E').degree (Sum.inl x) := by
              rw [← (R.hlfGraph E').card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hE'adj⟩
            omega
        exact hstep w.reverse rfl rfl
      exact nucs_isAcyclic_of_add_bridge hacyc_er hnr (fun u v huv hne => by
        rcases Finset.mem_insert.mp ((R.hlfGraph_adj_iff hsub'').mp huv) with h1 | h2
        · exact (hne h1).elim
        · exact (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV'.1)).mpr h2)
    have hdeg2'' : ∀ v : R.hlfV, (R.hlfGraph E'').degree v ≤ 2 := by
      intro v
      by_cases h1 : v = Sum.inr j
      · rw [h1]; have := hV'.2.2.1 (Sum.inr j); omega
      · by_cases h2 : v = Sum.inl y
        · rw [h2]; omega
        · by_cases h3 : v = Sum.inl x
          · rw [h3]; omega
          · rw [hother'' v h1 h2 h3]; exact hV'.2.2.1 v
    have hcDeg'' : ∀ j' : R.J, R.cDeg E'' j' ≤ 1 := by
      intro j'; rw [hE''_eq]
      obtain ⟨hins_o, hins_s⟩ := R.cDeg_insert_edge (E := E'.erase s(Sum.inl y, Sum.inr j))
        (x := x) (j := j) (fun h => hnot (Finset.mem_of_mem_erase h))
      obtain ⟨her_o, her_s⟩ := R.cDeg_erase_edge hyj
      by_cases hjj' : j' = j
      · subst hjj'; rw [hins_s]
        rcases hCok with hA | h0 | hC
        · have hnotC : ¬R.isCType j' x := (R.isAType_iff_not_isCType hxj).mp hA
          simp only [hnotC, ↓reduceIte, add_zero]; have := hV'.2.2.2 j'; omega
        · have : R.cDeg (E'.erase s(Sum.inl y, Sum.inr j')) j' = 0 := by omega
          rw [this]; split_ifs <;> omega
        · simp only [hC, ↓reduceIte] at her_s; have := hV'.2.2.2 j'; split_ifs <;> omega
      · rw [hins_o j' hjj', her_o j' hjj']; exact hV'.2.2.2 j'
    have hK0''_eq : R.hlfK0 E'' = (R.hlfK0 E').erase x := by
      ext w; simp only [hlfK0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hwx : w = x
      · subst hwx; simp only [ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · by_cases hwy : w = y
        · subst hwy; simp only [ne_eq, hwx, not_false_eq_true, true_and]; omega
        · simp only [ne_eq, hwx, not_false_eq_true, true_and]
          have hdegEq := hother'' (Sum.inl w) Sum.inl_ne_inr (fun h => hwy (Sum.inl.inj h)) (fun h => hwx (Sum.inl.inj h))
          rw [hdegEq]
    have hmin_contra := hminK0 E'' ⟨hsub'', hacyc'', hdeg2'', hcDeg''⟩ (by omega)
    rw [hK0''_eq, Finset.card_erase_of_mem hxK0'] at hmin_contra
    have hpos : 1 ≤ (R.hlfK0 E').card := Finset.card_pos.mpr ⟨x, hxK0'⟩; omega
  -- Helper: adding `(x, j)` to `E'` (`x ∈ K0 E'`, `deg(j) ≤ 1`, `isAType j x ∨ cDeg E' j = 0`) violates `hmax`!
  have hno_low_deg : ∀ (E' : Finset (Sym2 R.hlfV)) (x : Option ↥R.K) (j : R.J),
      R.IsValidHLF E' → E'.card = E.card → x ∈ R.hlfK0 E' →
      R.hybridBip.Adj (Sum.inl x) (Sum.inr j) → (R.isAType j x ∨ R.cDeg E' j = 0) →
      (R.hlfGraph E').degree (Sum.inr j) = 2 := by
    intro E' x j hV' hcard' hxK0' hxj hCok
    by_contra hne2
    have hdj1 : (R.hlfGraph E').degree (Sum.inr j) ≤ 1 := by have := hV'.2.2.1 (Sum.inr j); omega
    have hdx0 : (R.hlfGraph E').degree (Sum.inl x) = 0 := (Finset.mem_filter.mp hxK0').2
    have hnot : s(Sum.inl x, Sum.inr j) ∉ E' := fun hm => by
      have hpos : 0 < (R.hlfGraph E').degree (Sum.inl x) := by
        rw [← (R.hlfGraph E').card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV'.1).mpr hm)⟩
      omega
    have hnr : ¬(R.hlfGraph E').Reachable (Sum.inl x) (Sum.inr j) := fun ⟨w⟩ => by
      have hstep : ∀ {u v : R.hlfV}, (R.hlfGraph E').Walk u v → u = Sum.inl x → v = Sum.inr j → False := by
        intro u v p; cases p with
        | nil => intro h1 h2; exact Sum.inl_ne_inr (h1.symm.trans h2)
        | @cons _ w2 _ hadj _ =>
          intro h1 _
          have hpos : 0 < (R.hlfGraph E').degree (Sum.inl x) := by
            rw [← (R.hlfGraph E').card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w2, (SimpleGraph.mem_neighborFinset _ _ _).mpr (h1 ▸ hadj)⟩
          omega
      exact hstep w rfl rfl
    obtain ⟨hV'', hcard''⟩ := R.hlf_insert_bridge hV' hxj hnot (by omega) hdj1 hnr hCok
    have := hmax _ hV''; omega
  -- Fact 1: `none ∉ Kbad`!
  have hnone_not_Kbad : (none : Option ↥R.K) ∉ Kbad := by
    intro hmem
    obtain ⟨E', hV', hcard', _, hnoneK0', _, _, _⟩ := hshift_exec none hmem
    have hnotAll := R.hlf_not_all_deg_two hV'
    push Not at hnotAll; obtain ⟨j, hjne2⟩ := hnotAll
    exact hjne2 (hno_low_deg E' none j hV' hcard' hnoneK0' trivial (Or.inl trivial))
  -- Partition `J` into `Ibad2` (cherries with both neighbors in `Kbad`), `Ibad1`, and `W' = univ \ Ibad2`!
  let Ibad2 : Finset R.J := Finset.univ.filter (fun j =>
    (R.hlfGraph E).degree (Sum.inr j) = 2 ∧ ∀ x : Option ↥R.K, s(Sum.inl x, Sum.inr j) ∈ E → x ∈ Kbad)
  let Ibad1 : Finset R.J := Finset.univ.filter (fun j =>
    j ∉ Ibad2 ∧ ∃ x ∈ Kbad, R.hybridBip.Adj (Sum.inl x) (Sum.inr j))
  -- Prove the 3-way trichotomy for `(x ∈ Kbad, j : R.J, hybridBip.Adj (inl x) (inr j))`!
  have hKbad_step : ∀ x ∈ Kbad, ∀ y : Option ↥R.K, R.hlfShiftStep E x y → y ∈ Kbad := by
    intro x hx y hstep
    obtain ⟨x0, hx0, hrtg⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0, hx0, hrtg.tail hstep⟩
  -- Case A: `x ∈ Kbad ∧ isAType j x ⇒ j ∈ Ibad2`!
  have hcaseA : ∀ x ∈ Kbad, ∀ j : R.J, R.hybridBip.Adj (Sum.inl x) (Sum.inr j) → R.isAType j x → j ∈ Ibad2 := by
    intro x hxKbad j hxj hA
    obtain ⟨E', hV', hcard', hK0', hxK0', hdegJ', hdeg2', _⟩ := hshift_exec x hxKbad
    have hdj2 : (R.hlfGraph E).degree (Sum.inr j) = 2 := by
      rw [← hdegJ' j]; exact hno_low_deg E' x j hV' hcard' hxK0' hxj (Or.inl hA)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj2, fun y hyj => ?_⟩
    have hdy_pos : 1 ≤ (R.hlfGraph E).degree (Sum.inl y) := by
      rw [← (R.hlfGraph E).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr hyj)⟩
    have hdy_ne2 : (R.hlfGraph E).degree (Sum.inl y) ≠ 2 := fun h2 =>
      hno_deg2_nb E' x y j hV' hcard' hK0' hxK0' (hdeg2' y h2).1 (((hdeg2' y h2).2 j).mpr hyj) hxj (Or.inl hA)
    have hdy1 : (R.hlfGraph E).degree (Sum.inl y) = 1 := by have := hV.2.2.1 (Sum.inl y); omega
    by_cases hxy : x = y
    · exact hxy ▸ hxKbad
    · exact hKbad_step x hxKbad y ⟨hxy, hdy1, j, hyj, hxj, Or.inl hA⟩
  -- Case B1: `x ∈ Kbad ∧ cDeg E j = 0 ⇒ j ∈ Ibad2`!
  have hcaseB1 : ∀ x ∈ Kbad, ∀ j : R.J, R.hybridBip.Adj (Sum.inl x) (Sum.inr j) → R.cDeg E j = 0 → j ∈ Ibad2 := by
    intro x hxKbad j hxj hc0
    obtain ⟨_, _, _, _, _, _, _, hstop⟩ := hshift_exec x hxKbad
    obtain ⟨x', hx'Kbad, Ea, hVa, hcarda, hK0a, hx'K0a, hx'j, hc0a, hdegJa, hdeg2a⟩ := hstop j hxj hc0
    have hdj2 : (R.hlfGraph E).degree (Sum.inr j) = 2 := by
      rw [← hdegJa]; exact hno_low_deg Ea x' j hVa hcarda hx'K0a hx'j (Or.inr hc0a)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj2, fun y hyj => ?_⟩
    have hdy_pos : 1 ≤ (R.hlfGraph E).degree (Sum.inl y) := by
      rw [← (R.hlfGraph E).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr hyj)⟩
    have hdy_ne2 : (R.hlfGraph E).degree (Sum.inl y) ≠ 2 := fun h2 =>
      hno_deg2_nb Ea x' y j hVa hcarda hK0a hx'K0a (hdeg2a y h2).1 ((hdeg2a y h2).2.mpr hyj) hx'j (Or.inr (Or.inl hc0a))
    have hdy1 : (R.hlfGraph E).degree (Sum.inl y) = 1 := by have := hV.2.2.1 (Sum.inl y); omega
    by_cases hxy : x' = y
    · exact hxy ▸ hx'Kbad
    · exact hKbad_step x' hx'Kbad y ⟨hxy, hdy1, j, hyj, hx'j, Or.inr (Or.inl hc0)⟩
  -- Case B2: Every `j ∈ Ibad1` has `R.isK2 j`, NO `A`-neighbors in `Kbad`, AND a UNIQUE `C`-neighbor `z_j ∈ Kbad` in `E` with `deg_E(z_j) = 1`!
  have hIbad1_spec : ∀ j ∈ Ibad1, R.isK2 j ∧
      (∀ x ∈ Kbad, R.hybridBip.Adj (Sum.inl x) (Sum.inr j) → R.isCType j x) ∧
      ∃ z : ↥R.K, some z ∈ Kbad ∧ s(Sum.inl (some z), Sum.inr j) ∈ E ∧
        z.1 ∈ R.C j ∧ (R.hlfGraph E).degree (Sum.inl (some z)) = 1 := by
    intro j hj1
    obtain ⟨_, hjNot2, x, hxKbad, hxj⟩ := Finset.mem_filter.mp hj1
    have hc1 : R.cDeg E j = 1 := by
      have hne0 : R.cDeg E j ≠ 0 := fun h0 => hjNot2 (hcaseB1 x hxKbad j hxj h0)
      have := hV.2.2.2 j; omega
    obtain ⟨y, hyF⟩ := Finset.card_pos.mp (by omega : 0 < R.cDeg E j)
    obtain ⟨_, hyj, hyC⟩ := Finset.mem_filter.mp hyF
    cases y with
    | none => simp [isCType] at hyC
    | some kz =>
      have hjK2 : R.isK2 j := R.isK2_of_mem_C hyC
      have hdy_pos : 1 ≤ (R.hlfGraph E).degree (Sum.inl (some kz)) := by
        rw [← (R.hlfGraph E).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr hyj)⟩
      obtain ⟨E', hV', hcard', hK0', hxK0', _, hdeg2', _⟩ := hshift_exec x hxKbad
      have hdy_ne2 : (R.hlfGraph E).degree (Sum.inl (some kz)) ≠ 2 := fun h2 =>
        hno_deg2_nb E' x (some kz) j hV' hcard' hK0' hxK0' (hdeg2' _ h2).1 (((hdeg2' _ h2).2 j).mpr hyj) hxj (Or.inr (Or.inr hyC))
      have hdy1 : (R.hlfGraph E).degree (Sum.inl (some kz)) = 1 := by have := hV.2.2.1 (Sum.inl (some kz)); omega
      have hkzKbad : some kz ∈ Kbad := by
        by_cases hxeq : x = some kz
        · exact hxeq ▸ hxKbad
        · exact hKbad_step x hxKbad (some kz) ⟨hxeq, hdy1, j, hyj, hxj, Or.inr (Or.inr hyC)⟩
      refine ⟨hjK2, fun x' hx'Kbad hx'j => ?_, kz, hkzKbad, hyj, hyC, hdy1⟩
      by_contra hnotC
      exact hjNot2 (hcaseA x' hx'Kbad j hx'j ((R.isAType_iff_not_isCType hx'j).mpr hnotC))
  -- Convert `Kbad` to a subset of `R.K`, extract `Z1`, `K'`, `K_rem`, `W'`!
  let KbadK : Finset α := R.K.filter (fun v => ∃ hv : v ∈ R.K, some ⟨v, hv⟩ ∈ Kbad)
  let Z1 : Finset α := Ibad1.attach.image (fun j => (hIbad1_spec j.1 j.2).2.2.choose.1)
  have hZ1_sub_KbadK : Z1 ⊆ KbadK := by
    intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    let kz := (hIbad1_spec j.1 j.2).2.2.choose
    exact Finset.mem_filter.mpr ⟨kz.2, kz.2, (hIbad1_spec j.1 j.2).2.2.choose_spec.1⟩
  let K' : Finset α := (R.K \ KbadK) ∪ Z1
  let K_rem : Finset α := KbadK \ Z1
  let W' : Finset R.J := Finset.univ \ Ibad2
  have hK'_sub : K' ⊆ R.K := Finset.union_subset Finset.sdiff_subset (hZ1_sub_KbadK.trans (Finset.filter_subset _ _))
  have hK_rem_sub : K_rem ⊆ R.K := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hK'_K_rem_disj : Disjoint K' K_rem := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨hvKbad, hvNotZ1⟩ := Finset.mem_sdiff.mp hv2
    rcases Finset.mem_union.mp hv1 with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hvKbad
    · exact hvNotZ1 h2
  have hK'_K_rem_union : K' ∪ K_rem = R.K := by
    ext v; simp only [K', K_rem, Finset.mem_union, Finset.mem_sdiff]
    by_cases hvK : v ∈ R.K
    · by_cases hvB : v ∈ KbadK
      · by_cases hvZ : v ∈ Z1 <;> simp [hvK, hvB, hvZ]
      · simp [hvK, hvB]
    · have hvNotB : v ∉ KbadK := fun h => hvK (Finset.filter_subset _ _ h)
      have hvNotZ : v ∉ Z1 := fun h => hvNotB (hZ1_sub_KbadK h)
      simp [hvK, hvNotB, hvNotZ]
  -- `K_rem` is NONEMPTY because `K0 E` is nonempty and `none ∉ Kbad`!
  have hK_rem_ne : K_rem.Nonempty := by
    obtain ⟨x0, hx0⟩ := hK0pos
    have hx0Kbad : x0 ∈ Kbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0, hx0, Relation.ReflTransGen.refl⟩
    cases x0 with
    | none => exact (hnone_not_Kbad hx0Kbad).elim
    | some kx =>
      refine ⟨kx.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨kx.2, kx.2, hx0Kbad⟩, fun hZ => ?_⟩⟩
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hZ
      have hdeg1 := (hIbad1_spec j.1 j.2).2.2.choose_spec.2.2.2
      have hdeg0 := (Finset.mem_filter.mp hx0).2
      have : (hIbad1_spec j.1 j.2).2.2.choose = kx := Subtype.ext hj_eq
      rw [this] at hdeg1; omega
  -- Helper: build a `G`-chain `M` covering `K_rem ∪ Ibad2.biUnion R.comp` starting at ANY `x ∈ K_rem` and ending in `K_rem`!
  have hbuild_M : ∀ x ∈ K_rem, ∃ M : List α, ∃ hMne : M ≠ [],
      M.Nodup ∧ M.IsChain R.G.Adj ∧ M.head hMne = x ∧ M.getLast hMne ∈ K_rem ∧
      ∀ v, v ∈ M ↔ v ∈ K_rem ∨ ∃ j ∈ Ibad2, v ∈ R.comp j := by
    refine R.hlf_K0_build_M hV hK_rem_sub (fun j hj2 => (Finset.mem_filter.mp hj2).2.1) (fun j hj2 x hxE => ?_) (fun y hyRem => ?_)
    · have hxKbad : x ∈ Kbad := (Finset.mem_filter.mp hj2).2.2 x hxE
      cases x with
      | none => exact (hnone_not_Kbad hxKbad).elim
      | some kx =>
        refine ⟨kx, rfl, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨kx.2, kx.2, hxKbad⟩, fun hkzZ => ?_⟩⟩
        obtain ⟨j1, _, hj1_eq⟩ := Finset.mem_image.mp hkzZ
        have hkz_eq : (hIbad1_spec j1.1 j1.2).2.2.choose = kx := Subtype.ext hj1_eq
        have hj1E := hkz_eq ▸ (hIbad1_spec j1.1 j1.2).2.2.choose_spec.2.1
        have hdeg1 := hkz_eq ▸ (hIbad1_spec j1.1 j1.2).2.2.choose_spec.2.2.2
        have hj1_ne_j : j1.1 ≠ j := fun h => (Finset.mem_filter.mp j1.2).2.1 (h ▸ hj2)
        have hsub : ({Sum.inr j, Sum.inr j1.1} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some kx)) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]
          rcases hw with rfl | rfl; exact hxE; exact hj1E
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => hj1_ne_j (Sum.inr.inj h).symm), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
        omega
    · have hyKbad : some y ∈ Kbad := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyRem).1).2.choose_spec
      obtain ⟨x0, hx0, hrtg⟩ := (Finset.mem_filter.mp hyKbad).2
      cases hrtg with
      | refl => have := (Finset.mem_filter.mp hx0).2; omega
      | tail _ hstep => have := hstep.2.1; omega
  -- Now finish `hlf_K0_empty`: cover `S' = K' ∪ W'.biUnion R.comp` and splice `M` to get `HasHamiltonianPath R.G`!
  have : Nonempty α := R.hNT.to_nonempty
  by_cases hW'emp : W' = ∅
  · -- All components are in `Ibad2`! Append `K'.toList` to `M`!
    obtain ⟨x0, hx0Rem⟩ := hK_rem_ne
    obtain ⟨M, hMne, hMnd, hMch, _, hMgl, hMmem⟩ := hbuild_M x0 hx0Rem
    obtain ⟨hK'nd, hK'ch⟩ := nucs_clique_toList_chain K' (R.hNCS.1.subset hK'_sub)
    have hdisj : ∀ a ∈ M, ∀ b ∈ K'.toList, a ≠ b := fun a ha b hb heq => by
      subst heq
      have haK' := Finset.mem_toList.mp hb
      rcases (hMmem a).mp ha with haRem | ⟨j, _, hac⟩
      · exact Finset.disjoint_left.mp hK'_K_rem_disj haK' haRem
      · exact (Finset.mem_filter.mp hac).2.choose (hK'_sub haK')
    have hch : (M ++ K'.toList).IsChain R.G.Adj := nucs_isChain_append hMch hK'ch (fun _ h2ne =>
      R.hNCS.1 (hK_rem_sub hMgl) (hK'_sub (Finset.mem_toList.mp (List.head_mem h2ne)))
        (hdisj _ (List.getLast_mem hMne) _ (List.head_mem h2ne)))
    apply R.hnoHam
    refine hasHamiltonianPath_of_chain (M ++ K'.toList) (List.nodup_append.mpr ⟨hMnd, hK'nd, hdisj⟩) hch (fun v => ?_)
    rw [List.mem_append, hMmem, Finset.mem_toList]
    by_cases hvK : v ∈ R.K
    · rw [← hK'_K_rem_union, Finset.mem_union] at hvK
      exact hvK.elim Or.inr (fun h => Or.inl (Or.inl h))
    · have hj : R.H.connectedComponentMk ⟨v, hvK⟩ ∈ Ibad2 := by
        by_contra hnot
        have : R.H.connectedComponentMk ⟨v, hvK⟩ ∈ W' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hW'emp] at this; exact Finset.notMem_empty _ this
      exact Or.inl (Or.inr ⟨_, hj, R.mem_comp_of_not_mem_K hvK⟩)
  · -- `W'.Nonempty`! Check `|B j ∩ K'| ≥ k` and `|A j ∩ K'| ≥ k - 1` for every `j ∈ W'`!
    have hW'ne : W'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW'emp
    have hB_K' : ∀ j ∈ W', R.k ≤ (R.B j ∩ K').card := by
      intro j hjW
      have hjNot2 : j ∉ Ibad2 := (Finset.mem_sdiff.mp hjW).2
      by_cases hj1 : j ∈ Ibad1
      · have hjK2 := (hIbad1_spec j hj1).1
        have hnoA := (hIbad1_spec j hj1).2.1
        let kz := (hIbad1_spec j hj1).2.2.choose
        have hkzC := (hIbad1_spec j hj1).2.2.choose_spec.2.2.1
        have hAsub : R.A j ⊆ R.B j ∩ K' := fun v hvA => by
          refine Finset.mem_inter.mpr ⟨R.A_subset_B j hvA, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨R.A_subset_K j hvA, fun hvB => ?_⟩)⟩
          obtain ⟨_, hvK, hvKbad⟩ := Finset.mem_filter.mp hvB
          have hC := hnoA (some ⟨v, hvK⟩) hvKbad (R.A_subset_B j hvA)
          exact (Finset.mem_sdiff.mp hC).2 hvA
        have hkz_in : kz.1 ∈ R.B j ∩ K' := Finset.mem_inter.mpr ⟨R.C_subset_B j hkzC,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj1⟩, Finset.mem_attach _ _, rfl⟩)⟩
        have hsub : insert kz.1 (R.A j) ⊆ R.B j ∩ K' := Finset.insert_subset hkz_in hAsub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hkzC).2, R.card_A_eq_of_isK2 j hjK2] at hle
        have := R.k_ge_four; omega
      · have hBsub : R.B j ⊆ R.B j ∩ K' := fun v hvB =>
          Finset.mem_inter.mpr ⟨hvB, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨R.B_subset_K j hvB, fun hvBad => by
            obtain ⟨_, hvK, hvKbad⟩ := Finset.mem_filter.mp hvBad
            exact hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjNot2, some ⟨v, hvK⟩, hvKbad, hvB⟩)⟩)⟩
        exact le_trans (R.k_le_card_B j) (Finset.card_le_card hBsub)
    have hA_K' : ∀ j ∈ W', R.isK2 j → R.k - 1 ≤ (R.A j ∩ K').card := by
      intro j hjW hjK2
      have hjNot2 : j ∉ Ibad2 := (Finset.mem_sdiff.mp hjW).2
      have hAsub : R.A j ⊆ R.A j ∩ K' := fun v hvA =>
        Finset.mem_inter.mpr ⟨hvA, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨R.A_subset_K j hvA, fun hvBad => by
          obtain ⟨_, hvK, hvKbad⟩ := Finset.mem_filter.mp hvBad
          exact hjNot2 (hcaseA (some ⟨v, hvK⟩) hvKbad j (R.A_subset_B j hvA) hvA)⟩)⟩
      rw [← R.card_A_eq_of_isK2 j hjK2]; exact Finset.card_le_card hAsub
    -- Build Hamiltonian path `P'` of `S' = K' ∪ W'.biUnion R.comp` via `R.hmin`!
    let S' : Finset α := K' ∪ W'.biUnion R.comp
    obtain ⟨j1, hj1W⟩ := hW'ne
    have hK'ge : R.k ≤ K'.card := le_trans (hB_K' j1 hj1W) (Finset.card_le_card Finset.inter_subset_right)
    have hS'ge : R.k + 1 ≤ S'.card := by
      have hsub : insert (R.repU j1) K' ⊆ S' := Finset.insert_subset
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j1, hj1W, R.repU_mem_comp j1⟩)) Finset.subset_union_left
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => R.repU_not_mem_K j1 (hK'_sub h))] at hle; omega
    have hS'lt : S'.card < Fintype.card α := by
      obtain ⟨x0, hx0Rem⟩ := hK_rem_ne
      have hx0NotS' : x0 ∉ S' := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.disjoint_left.mp hK'_K_rem_disj h1 hx0Rem
        · obtain ⟨_, _, hc⟩ := Finset.mem_biUnion.mp h2; exact (Finset.mem_filter.mp hc).2.choose (hK_rem_sub hx0Rem)
      have hle := Finset.card_le_card (show S' ⊆ Finset.univ.erase x0 from
        fun v hv => Finset.mem_erase.mpr ⟨fun heq => hx0NotS' (heq ▸ hv), Finset.mem_univ v⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ] at hle
      have := Fintype.card_pos_iff.mpr R.hNT.to_nonempty; omega
    obtain ⟨hS'conn, hS'κ, hS'NCS⟩ := R.induce_sub_connected_kappa_ncs hK'_sub W' hK'ge hS'ge hB_K' hA_K'
    have hS'tree : largestInducedTreeSize (R.G.induce (S' : Set α)) - 2 ≤ vertexConnectivity (R.G.induce (S' : Set α)) := by
      have h1 := largestInducedTreeSize_induce_le R.G (S' : Set α)
      have h2 := R.tree_le_k_add_two
      have h3 : R.k ≤ vertexConnectivity (R.G.induce (S' : Set α)) := hS'κ; omega
    have hk4 := R.k_ge_four
    have hhamS' := R.hmin S' (Finset.univ.filter (fun v => v.1 ∈ K')) (by omega) hS'lt hS'conn hS'tree hS'NCS
    obtain ⟨P0, _, hP0nd, hP0ch, hP0mem⟩ := nucs_hamPath_induce_finset_to_chain hhamS'
    have hP0cov : ∀ v, v ∈ P0 ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => by
      rw [hP0mem, Finset.mem_union, Finset.mem_biUnion]
    -- Helper: disjointness and full coverage of any `P` covering `S'` and `M` covering `K_rem ∪ Ibad2`!
    have hPM_disj_cov : ∀ (P M : List α),
        (∀ v, v ∈ P ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j) →
        (∀ v, v ∈ M ↔ v ∈ K_rem ∨ ∃ j ∈ Ibad2, v ∈ R.comp j) →
        (∀ a ∈ P, ∀ b ∈ M, a ≠ b) ∧ (∀ v : α, v ∈ P ∨ v ∈ M) := by
      intro P M hP hM
      refine ⟨fun a ha b hb heq => by
        subst heq
        rcases (hP a).mp ha with haK' | ⟨j1, hj1W, hc1⟩ <;> rcases (hM a).mp hb with haRem | ⟨j2, hj2, hc2⟩
        · exact Finset.disjoint_left.mp hK'_K_rem_disj haK' haRem
        · exact (Finset.mem_filter.mp hc2).2.choose (hK'_sub haK')
        · exact (Finset.mem_filter.mp hc1).2.choose (hK_rem_sub haRem)
        · exact Finset.disjoint_left.mp (R.comp_disjoint (fun h => (Finset.mem_sdiff.mp hj1W).2 (by rw [h]; exact hj2))) hc1 hc2,
        fun v => ?_⟩
      by_cases hvK : v ∈ R.K
      · rw [← hK'_K_rem_union, Finset.mem_union] at hvK
        exact hvK.elim (fun h => Or.inl ((hP v).mpr (Or.inl h))) (fun h => Or.inr ((hM v).mpr (Or.inl h)))
      · by_cases hj2 : R.H.connectedComponentMk ⟨v, hvK⟩ ∈ Ibad2
        · exact Or.inr ((hM v).mpr (Or.inr ⟨_, hj2, R.mem_comp_of_not_mem_K hvK⟩))
        · exact Or.inl ((hP v).mpr (Or.inr ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj2⟩, R.mem_comp_of_not_mem_K hvK⟩))
    -- Case 1: Some `j ∈ W'` has an edge from `repU j` to some `x ∈ K_rem`!
    by_cases hbridge : ∃ j ∈ W', ∃ x ∈ K_rem, x ∈ R.B j
    · obtain ⟨j0, hj0W, x0, hx0Rem, hx0B⟩ := hbridge
      obtain ⟨P, hPnd, hPch, hPmem, hcontig⟩ := R.merge_split_K2 hK'_sub W' hP0nd hP0ch hP0cov
      have hPcov : ∀ v, v ∈ P ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => (hPmem v).trans (hP0cov v)
      obtain ⟨M, hMne, hMnd, hMch, hMhd, hMgl, hMmem⟩ := hbuild_M x0 hx0Rem
      obtain ⟨hdisjPM, hcovPM⟩ := hPM_disj_cov P M hPcov hMmem
      have huP : R.repU j0 ∈ P := (hPcov _).mpr (Or.inr ⟨j0, hj0W, R.repU_mem_comp j0⟩)
      have hux0 : R.G.Adj (R.repU j0) x0 := (Finset.mem_filter.mp hx0B).2
      -- Split `P = P1 ++ repU j0 :: P2`!
      obtain ⟨P1, P2, hPeq⟩ := List.append_of_mem huP
      have hP1nd : P1.Nodup := (List.nodup_append.mp (hPeq ▸ hPnd)).1
      have huP2nd : (R.repU j0 :: P2).Nodup := (List.nodup_append.mp (hPeq ▸ hPnd)).2.1
      have hP2nd : P2.Nodup := (List.nodup_cons.mp huP2nd).2
      have hP1ch : P1.IsChain R.G.Adj := (List.isChain_append.mp (hPeq ▸ hPch)).1
      have huP2ch : (R.repU j0 :: P2).IsChain R.G.Adj := (List.isChain_append.mp (hPeq ▸ hPch)).2.1
      have hP2ch : P2.IsChain R.G.Adj := (List.isChain_cons.mp huP2ch).2
      -- Notice: either `P2 = []` (attach `M` after `repU j0`!), or `P2.head ∈ K'` (insert `M` between `repU j0` and `P2.head`!),
      -- or `P2.head = repV j0` (then either `P1 = []`, attach `M.reverse` before `repU j0`, OR `P1.getLast ∈ K'`, insert `M.reverse` between `P1.getLast` and `repU j0`!)!
      apply R.hnoHam
      by_cases hP2_in_K' : ∀ h : P2 ≠ [], P2.head h ∈ K'
      · -- Insert `M` right AFTER `repU j0`: `Lfinal := (P1 ++ [R.repU j0]) ++ M ++ P2`!
        let Lf := P1 ++ R.repU j0 :: (M ++ P2)
        have hMP2ch : (M ++ P2).IsChain R.G.Adj := nucs_isChain_append hMch hP2ch (fun _ hP2ne =>
          R.hNCS.1 (hK_rem_sub hMgl) (hK'_sub (hP2_in_K' hP2ne))
            (fun heq => hdisjPM _ (hPeq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hP2ne))) _ (List.getLast_mem hMne) heq.symm))
        have huMP2ch : (R.repU j0 :: (M ++ P2)).IsChain R.G.Adj := by
          have hne : M ++ P2 ≠ [] := List.append_ne_nil_of_left_ne_nil hMne _
          cases hEq : M ++ P2 with
          | nil => exact (hne hEq).elim
          | cons b t =>
            have hb : b = x0 := by
              have h1 : (M ++ P2).head hne = M.head hMne := List.head_append_of_ne_nil hMne
              rw [hMhd] at h1
              have h2 : (M ++ P2).head hne = b := by simp [hEq]
              exact h2.symm.trans h1
            exact List.isChain_cons_cons.mpr ⟨hb ▸ hux0, hEq ▸ hMP2ch⟩
        have hLf_ch : Lf.IsChain R.G.Adj := nucs_isChain_append hP1ch huMP2ch (fun hP1ne _ => by
          rw [List.head_cons]
          exact (List.isChain_append.mp (hPeq ▸ hPch)).2.2 (P1.getLast hP1ne)
            (by rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne]) (R.repU j0) (by simp))
        have hLf_nd : Lf.Nodup := by
          have hP1uP2 := (List.nodup_append.mp (hPeq ▸ hPnd)).2.2
          refine List.nodup_append.mpr ⟨hP1nd, List.nodup_cons.mpr ⟨fun h => ?_,
            List.nodup_append.mpr ⟨hMnd, hP2nd, fun a ha b hb heq =>
              hdisjPM b (hPeq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) a ha heq.symm⟩⟩,
            fun a ha b hb heq => ?_⟩
          · rcases List.mem_append.mp h with hM | hP2
            · exact hdisjPM _ huP _ hM rfl
            · exact (List.nodup_cons.mp huP2nd).1 hP2
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact hP1uP2 a ha (R.repU j0) (List.mem_cons_self ..) heq
            · rcases List.mem_append.mp hb' with hM | hP2
              · exact hdisjPM a (hPeq.symm ▸ List.mem_append_left _ ha) b hM heq
              · exact hP1uP2 a ha b (List.mem_cons_of_mem _ hP2) heq
        refine hasHamiltonianPath_of_chain Lf hLf_nd hLf_ch (fun v => ?_)
        have : v ∈ Lf ↔ v ∈ P ∨ v ∈ M := by
          rw [hPeq]; simp only [Lf, List.mem_append, List.mem_cons]
          constructor
          · rintro (h1 | rfl | h2 | h3)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr h2
            · exact Or.inl (Or.inr (Or.inr h3))
          · rintro ((h1 | rfl | h3) | h2)
            · exact Or.inl h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr h3))
            · exact Or.inr (Or.inr (Or.inl h2))
        exact this.mpr (hcovPM v)
      · -- `P2 ≠ []` and `P2.head ∉ K'`, so `P2.head = repV j0` and EVERY `P1.getLast` (if `P1 ≠ []`) lies in `K'`!
        push Not at hP2_in_K'
        obtain ⟨hP2ne, hP2hdNotK'⟩ := hP2_in_K'
        have hP2hd_adj : R.G.Adj (R.repU j0) (P2.head hP2ne) := by
          have h1 := List.isChain_iff_getElem.mp huP2ch 0 (by simp [List.length_pos_of_ne_nil hP2ne])
          simpa [List.head_eq_getElem_zero] using h1
        have hP2hd_eq_V : P2.head hP2ne = R.repV j0 := by
          rcases R.adj_comp_mem_K_or_same (R.repU_mem_comp j0) hP2hd_adj with hK | hsame
          · exfalso
            rcases (hPcov (P2.head hP2ne)).mp (hPeq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hP2ne))) with h | ⟨j, _, hc⟩
            · exact hP2hdNotK' h
            · exact (Finset.mem_filter.mp hc).2.choose hK
          · rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
            exact hsame.resolve_left (fun h => R.G.loopless.irrefl _ (h ▸ hP2hd_adj))
        have hP1_in_K' : ∀ h : P1 ≠ [], P1.getLast h ∈ K' := by
          intro hP1ne
          have hP1u_adj : R.G.Adj (P1.getLast hP1ne) (R.repU j0) :=
            (List.isChain_append.mp (hPeq ▸ hPch)).2.2 (P1.getLast hP1ne)
              (by rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne]) (R.repU j0) (by simp)
          rcases R.adj_comp_mem_K_or_same (R.repU_mem_comp j0) hP1u_adj.symm with hK | hsame
          · rcases (hPcov (P1.getLast hP1ne)).mp (hPeq.symm ▸ List.mem_append_left _ (List.getLast_mem hP1ne)) with h | ⟨j, _, hc⟩
            · exact h
            · exact ((Finset.mem_filter.mp hc).2.choose hK).elim
          · exfalso
            rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hsame
            rcases hsame with h | h
            · exact R.G.loopless.irrefl _ (h ▸ hP1u_adj)
            · exact (List.nodup_append.mp (hPeq ▸ hPnd)).2.2 _ (List.getLast_mem hP1ne) _
                (List.mem_cons_of_mem _ (List.head_mem hP2ne)) (h.trans hP2hd_eq_V.symm)
        -- Insert `M.reverse` right BEFORE `repU j0`: `Lf := P1 ++ M.reverse ++ R.repU j0 :: P2`!
        let Mrev := M.reverse
        have hMrev_ne : Mrev ≠ [] := by simp [Mrev, hMne]
        have hMrev_nd : Mrev.Nodup := List.nodup_reverse.mpr hMnd
        have hMrev_ch : Mrev.IsChain R.G.Adj := by rw [List.isChain_reverse]; exact hMch.imp (fun _ _ h => h.symm)
        have hMrev_hd : Mrev.head hMrev_ne ∈ K_rem := by rw [List.head_reverse]; exact hMgl
        have hMrev_gl : Mrev.getLast hMrev_ne = x0 := by rw [List.getLast_reverse]; exact hMhd
        have hP1Mrev_ch : (P1 ++ Mrev).IsChain R.G.Adj := nucs_isChain_append hP1ch hMrev_ch (fun hP1ne _ =>
          R.hNCS.1 (hK'_sub (hP1_in_K' hP1ne)) (hK_rem_sub hMrev_hd)
            (hdisjPM _ (hPeq.symm ▸ List.mem_append_left _ (List.getLast_mem hP1ne)) _ (List.mem_reverse.mp (List.head_mem hMrev_ne))))
        let Lf := (P1 ++ Mrev) ++ R.repU j0 :: P2
        have hLf_ch : Lf.IsChain R.G.Adj := nucs_isChain_append hP1Mrev_ch huP2ch (fun _ _ => by
          rw [List.getLast_append_right hMrev_ne, hMrev_gl, List.head_cons]; exact hux0.symm)
        have hLf_nd : Lf.Nodup := by
          have hP1uP2 := (List.nodup_append.mp (hPeq ▸ hPnd)).2.2
          refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hP1nd, hMrev_nd, fun a ha b hb heq =>
            hdisjPM a (hPeq.symm ▸ List.mem_append_left _ ha) b (List.mem_reverse.mp hb) heq⟩, huP2nd, fun a ha b hb heq => ?_⟩
          rcases List.mem_append.mp ha with haP1 | haM
          · exact hP1uP2 a haP1 b hb heq
          · exact hdisjPM b (hPeq.symm ▸ List.mem_append_right _ hb) a (List.mem_reverse.mp haM) heq.symm
        refine hasHamiltonianPath_of_chain Lf hLf_nd hLf_ch (fun v => ?_)
        have : v ∈ Lf ↔ v ∈ P ∨ v ∈ M := by
          rw [hPeq]; simp only [Lf, Mrev, List.mem_append, List.mem_cons, List.mem_reverse]
          constructor
          · rintro ((h1 | h2) | rfl | h3)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr h3))
          · rintro ((h1 | rfl | h3) | h2)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h3)
            · exact Or.inl (Or.inr h2)
        exact this.mpr (hcovPM v)
    · -- Case 2: NO `j ∈ W'` has any edge to `K_rem`!
      -- Apply `universal_toughness` to `K'`: `W'.card + 1 ≤ c(R.G - K') ≤ K'.card + 1` → `W'.card ≤ K'.card`!
      push Not at hbridge
      have hW'le : W'.card ≤ K'.card := by
        have : Nontrivial α := R.hNT
        have htough := (universal_toughness R.G R.hconn
          (by have := R.tree_le_k_add_two; change largestInducedTreeSize R.G ≤ vertexConnectivity R.G + 2 at this; omega) K').1
        let _ : Fintype (R.G.induce ((K' : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at htough
        -- Every `j ∈ W'` maps to its own component of `R.G - K'`, and `x0 ∈ K_rem` maps to ONE MORE component!
        obtain ⟨x0, hx0Rem⟩ := hK_rem_ne
        have hx0NotK' : x0 ∉ K' := fun h => Finset.disjoint_left.mp hK'_K_rem_disj h hx0Rem
        -- Helper: in `R.G - K'`, vertices of `R.comp j` (`j ∈ W'`) cannot leave `R.comp j`!
        have htrap : ∀ j ∈ W', ∀ {a b : ↥((K' : Set α)ᶜ)},
            (R.G.induce ((K' : Set α)ᶜ)).Reachable a b → a.1 ∈ R.comp j → b.1 ∈ R.comp j := by
          intro j hjW a b ⟨w⟩ ha
          induction w with
          | nil => exact ha
          | @cons p q _ hpq _ ih =>
            apply ih
            rcases R.adj_comp_mem_K_or_same ha hpq with hqK | hsame
            · exfalso
              have hqRem : q.1 ∈ K_rem := by
                rw [← hK'_K_rem_union, Finset.mem_union] at hqK
                exact hqK.resolve_left q.2
              have hqB : q.1 ∈ R.B j := by
                have hpqG : R.G.Adj p.1 q.1 := hpq
                rw [R.comp_eq_pair, Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with h1 | h1
                · exact Finset.mem_filter.mpr ⟨hqK, h1 ▸ hpqG⟩
                · exact Finset.mem_filter.mpr ⟨hqK, (R.repV_sub_repU j q.1 hqK (h1 ▸ hpqG).symm).symm⟩
              exact hbridge j hjW q.1 hqRem hqB
            · exact hsame
        let compK' := (R.G.induce ((K' : Set α)ᶜ)).connectedComponentMk
        let imgW : Finset (R.G.induce ((K' : Set α)ᶜ)).ConnectedComponent :=
          W'.attach.image (fun j => compK' ⟨R.repU j.1, fun h => R.repU_not_mem_K j.1 (hK'_sub h)⟩)
        have himgW_card : imgW.card = W'.card := by
          rw [Finset.card_image_of_injective _ (fun j1 j2 heq => Subtype.ext (by
            have hr := SimpleGraph.ConnectedComponent.exact heq
            have hmem := htrap j1.1 j1.2 hr (R.repU_mem_comp j1.1)
            by_contra hne
            exact Finset.disjoint_left.mp (R.comp_disjoint hne) hmem (R.repU_mem_comp j2.1))), Finset.card_attach]
        have hx0_not_img : compK' ⟨x0, hx0NotK'⟩ ∉ imgW := by
          intro hm; obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hm
          have hmem := htrap j.1 j.2 (SimpleGraph.ConnectedComponent.exact heq) (R.repU_mem_comp j.1)
          exact (Finset.mem_filter.mp hmem).2.choose (hK_rem_sub hx0Rem)
        have hle := Finset.card_le_univ (insert (compK' ⟨x0, hx0NotK'⟩) imgW)
        rw [Finset.card_insert_of_notMem hx0_not_img, himgW_card] at hle
        omega
      -- Use `exists_K_edge_or_end_of_card_le` on `P0`, then splice `M`!
      obtain ⟨P, hPne, hPnd, hPch, hPmem, hor⟩ := R.exists_K_edge_or_end_of_card_le hK'_sub (by omega) hW'le hP0nd hP0ch hP0cov
      have hPcov : ∀ v, v ∈ P ↔ v ∈ K' ∨ ∃ j ∈ W', v ∈ R.comp j := fun v => (hPmem v).trans (hP0cov v)
      obtain ⟨x0, hx0Rem⟩ := hK_rem_ne
      obtain ⟨M, hMne, hMnd, hMch, hMhd, hMgl, hMmem⟩ := hbuild_M x0 hx0Rem
      obtain ⟨hdisjPM, hcovPM⟩ := hPM_disj_cov P M hPcov hMmem
      apply R.hnoHam
      rcases hor with hhd | hgl | ⟨i, hi, h1, h2⟩
      · have hch := nucs_isChain_append hMch hPch (fun _ _ =>
          R.hNCS.1 (hK_rem_sub hMgl) (hK'_sub hhd) (fun h => hdisjPM _ (List.head_mem hPne) _ (List.getLast_mem hMne) h.symm))
        refine hasHamiltonianPath_of_chain (M ++ P)
          (List.nodup_append.mpr ⟨hMnd, hPnd, fun a ha b hb heq => hdisjPM b hb a ha heq.symm⟩) hch
          (fun v => by rw [List.mem_append]; exact (hcovPM v).symm)
      · have hch := nucs_isChain_append hPch hMch (fun _ _ =>
          R.hNCS.1 (hK'_sub hgl) (hK_rem_sub (hMhd.symm ▸ hx0Rem)) (hdisjPM _ (List.getLast_mem hPne) _ (List.head_mem hMne)))
        refine hasHamiltonianPath_of_chain (P ++ M)
          (List.nodup_append.mpr ⟨hPnd, hMnd, hdisjPM⟩) hch
          (fun v => by rw [List.mem_append]; exact hcovPM v)
      · let P1 := P.take (i + 1)
        let P2 := P.drop (i + 1)
        have hPeq : P1 ++ P2 = P := List.take_append_drop (i + 1) P
        have hP1ne : P1 ≠ [] := List.ne_nil_of_length_pos (by simp [P1]; omega)
        have hP2ne : P2 ≠ [] := List.ne_nil_of_length_pos (by simp [P2]; omega)
        have hP1last : P1.getLast hP1ne = P[i]'(by omega) := by
          rw [List.getLast_eq_getElem]; simp [P1, List.length_take_of_le (by omega : i + 1 ≤ P.length)]
        have hP2head : P2.head hP2ne = P[i + 1] := by rw [List.head_eq_getElem_zero]; simp [P2]
        have hP1nd : P1.Nodup := hPnd.sublist (List.take_sublist _ _)
        have hP2nd : P2.Nodup := hPnd.sublist (List.drop_sublist _ _)
        have hP1ch : P1.IsChain R.G.Adj := (List.isChain_append.mp (hPeq.symm ▸ hPch)).1
        have hP2ch : P2.IsChain R.G.Adj := (List.isChain_append.mp (hPeq.symm ▸ hPch)).2.1
        have hdisj12 : ∀ a ∈ P1, ∀ b ∈ P2, a ≠ b := (List.nodup_append.mp (hPeq.symm ▸ hPnd)).2.2
        have hP1Mch : (P1 ++ M).IsChain R.G.Adj := nucs_isChain_append hP1ch hMch (fun _ _ =>
          R.hNCS.1 (hK'_sub (hP1last ▸ h1)) (hK_rem_sub (hMhd.symm ▸ hx0Rem))
            (hdisjPM _ (List.mem_of_mem_take (List.getLast_mem hP1ne)) _ (List.head_mem hMne)))
        have hLf_ch : ((P1 ++ M) ++ P2).IsChain R.G.Adj := nucs_isChain_append hP1Mch hP2ch (fun _ _ => by
          rw [List.getLast_append_right hMne]
          exact R.hNCS.1 (hK_rem_sub hMgl) (hK'_sub (hP2head ▸ h2))
            (fun h => hdisjPM _ (List.mem_of_mem_drop (List.head_mem hP2ne)) _ (List.getLast_mem hMne) h.symm))
        have hLf_nd : ((P1 ++ M) ++ P2).Nodup := List.nodup_append.mpr
          ⟨List.nodup_append.mpr ⟨hP1nd, hMnd, fun a ha b hb heq => hdisjPM a (List.mem_of_mem_take ha) b hb heq⟩,
            hP2nd, fun a ha b hb heq => by
              rcases List.mem_append.mp ha with ha1 | haM
              · exact hdisj12 a ha1 b hb heq
              · exact hdisjPM b (List.mem_of_mem_drop hb) a haM heq.symm⟩
        refine hasHamiltonianPath_of_chain ((P1 ++ M) ++ P2) hLf_nd hLf_ch (fun v => ?_)
        have hmemP : v ∈ P ↔ v ∈ P1 ∨ v ∈ P2 := by rw [← hPeq, List.mem_append]
        have : v ∈ (P1 ++ M) ++ P2 ↔ v ∈ P ∨ v ∈ M := by
          simp only [List.mem_append, hmemP]
          constructor
          · rintro ((h1 | hM) | h2)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr hM
            · exact Or.inl (Or.inr h2)
          · rintro ((h1 | h2) | hM)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
            · exact Or.inl (Or.inr hM)
        exact this.mpr (hcovPM v)

/-- **Lemma 6b.3 (`hlf_low_deg_nbhd`)**:
In ANY valid HLF `E` maximizing `E.card` with `hlfK0 E = ∅`, for any `j : R.J` with `deg_E(inr j) ≤ 1`,
setting `Rplus := univ \ hlfAF E` (`= {x | deg_E(inl x) = 1}`):
1. If `cDeg E j = 0`: `(Rplus.filter (fun x => hybridBip.Adj (inl x) (inr j))).card ≤ 1`!
2. If `cDeg E j = 1`: `R.isK2 j`, `(Rplus.filter (fun x => R.isAType j x)).card ≤ 1`, AND if
   `1 ≤ (Rplus.filter (fun x => R.isAType j x)).card` then `∃ x ∈ hlfAF E, R.isCType j x`! -/
private lemma hlf_low_deg_nbhd {E : Finset (Sym2 R.hlfV)} (hV : R.IsValidHLF E)
    (hmax : ∀ E', R.IsValidHLF E' → E'.card ≤ E.card) (hK0 : R.hlfK0 E = ∅)
    {j : R.J} (hdj : (R.hlfGraph E).degree (Sum.inr j) ≤ 1) :
    let Rplus : Finset (Option ↥R.K) := Finset.univ \ R.hlfAF E
    (R.cDeg E j = 0 → (Rplus.filter (fun x => R.hybridBip.Adj (Sum.inl x) (Sum.inr j))).card ≤ 1) ∧
    (R.cDeg E j = 1 → R.isK2 j ∧
      (Rplus.filter (fun x => R.isAType j x)).card ≤ 1 ∧
      (1 ≤ (Rplus.filter (fun x => R.isAType j x)).card → ∃ kx : ↥R.K, some kx ∈ R.hlfAF E ∧ kx.1 ∈ R.C j)) := by
  intro Rplus
  -- Every `x ∈ Rplus` has `deg_E(inl x) = 1`!
  have hRplus_deg1 : ∀ x ∈ Rplus, (R.hlfGraph E).degree (Sum.inl x) = 1 := by
    intro x hx
    have hnot2 : (R.hlfGraph E).degree (Sum.inl x) ≠ 2 := fun h2 =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hnot0 : (R.hlfGraph E).degree (Sum.inl x) ≠ 0 := fun h0 => by
      have : x ∈ R.hlfK0 E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      rw [hK0] at this; exact Finset.notMem_empty x this
    have := hV.2.2.1 (Sum.inl x); omega
  -- Decompose `j`'s component path `L` starting at `Sum.inr j`!
  obtain ⟨L, hLne, hLhd, hLnd, hLch, hLmem, hLnc, _⟩ :=
    nucs_linearForest_component_path_from_endpoint (R.hlfGraph E) hV.2.1 hV.2.2.1 hdj
  -- Any `x ∈ Rplus` with `hybridBip.Adj (inl x) (inr j)` and `(isAType j x ∨ cDeg E j = 0)` MUST satisfy `Sum.inl x = L.getLast hLne`!
  have hmust_last : ∀ x ∈ Rplus, R.hybridBip.Adj (Sum.inl x) (Sum.inr j) →
      (R.isAType j x ∨ R.cDeg E j = 0) → Sum.inl x = L.getLast hLne := by
    intro x hxR hxj hCok
    have hreach : (R.hlfGraph E).Reachable (Sum.inl x) (Sum.inr j) := by
      by_contra hnr
      have hnot : s(Sum.inl x, Sum.inr j) ∉ E := fun hm =>
        hnr (SimpleGraph.Adj.reachable ((R.hlfGraph_adj_iff hV.1).mpr hm))
      obtain ⟨hV', hcard'⟩ := R.hlf_insert_bridge hV hxj hnot (by rw [hRplus_deg1 x hxR]) hdj hnr hCok
      have := hmax _ hV'; omega
    have hxL : Sum.inl x ∈ L := (hLmem _).mpr hreach.symm
    obtain ⟨idx, hidx, hx_eq⟩ := List.mem_iff_getElem.mp hxL
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by omega
      subst this; rw [← List.head_eq_getElem_zero hLne, hLhd] at hx_eq; exact Sum.inr_ne_inl hx_eq
    have hidx_last : idx + 1 = L.length := by
      by_contra hnot
      have h1 := (hLnc (idx - 1) idx (by omega) hidx).mpr (Or.inl (by omega))
      have h2 := (hLnc idx (idx + 1) hidx (by omega)).mpr (Or.inl rfl)
      have hne12 : L[idx - 1]'(by omega) ≠ L[idx + 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      have hsub : ({L[idx - 1]'(by omega), L[idx + 1]'(by omega)} : Finset R.hlfV) ⊆
          (R.hlfGraph E).neighborFinset (Sum.inl x) := fun w hw => by
        rw [SimpleGraph.mem_neighborFinset, ← hx_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact h1.symm; exact h2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne12, (R.hlfGraph E).card_neighborFinset_eq_degree, hRplus_deg1 x hxR] at hle; omega
    rw [List.getLast_eq_getElem, ← hx_eq]; congr 1; omega
  constructor
  · intro hc0
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    have ha' := hmust_last a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 (Or.inr hc0)
    have hb' := hmust_last b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2 (Or.inr hc0)
    exact Sum.inl.inj (ha'.trans hb'.symm)
  · intro hc1
    obtain ⟨z, hzF⟩ := Finset.card_pos.mp (by omega : 0 < R.cDeg E j)
    obtain ⟨_, hzj, hzC⟩ := Finset.mem_filter.mp hzF
    cases z with
    | none => simp [isCType] at hzC
    | some kz =>
      have hjK2 : R.isK2 j := R.isK2_of_mem_C hzC
      have hcard_le1 : (Rplus.filter (fun x => R.isAType j x)).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        have haA := (Finset.mem_filter.mp ha).2
        have hbA := (Finset.mem_filter.mp hb).2
        have haB : R.hybridBip.Adj (Sum.inl a) (Sum.inr j) := by
          cases a with | none => trivial | some ka => exact R.A_subset_B j haA
        have hbB : R.hybridBip.Adj (Sum.inl b) (Sum.inr j) := by
          cases b with | none => trivial | some kb => exact R.A_subset_B j hbA
        exact Sum.inl.inj ((hmust_last a (Finset.mem_filter.mp ha).1 haB (Or.inl haA)).trans
          (hmust_last b (Finset.mem_filter.mp hb).1 hbB (Or.inl hbA)).symm)
      refine ⟨hjK2, hcard_le1, fun hpos => ?_⟩
      obtain ⟨x, hxF⟩ := Finset.card_pos.mp hpos
      have hxA := (Finset.mem_filter.mp hxF).2
      have hxB : R.hybridBip.Adj (Sum.inl x) (Sum.inr j) := by
        cases x with | none => trivial | some kx => exact R.A_subset_B j hxA
      have hxLast := hmust_last x (Finset.mem_filter.mp hxF).1 hxB (Or.inl hxA)
      -- Since `s(some kz, j) ∈ E`, `L[1] = some kz`! And `x ≠ some kz` (since `isAType j x` while `kz ∈ C j`),
      -- so `L.length ≥ 3`, forcing `some kz` to be INTERNAL on `L`, hence `deg_E(some kz) = 2`, i.e., `some kz ∈ hlfAF E`!
      have hkzL : Sum.inl (some kz) ∈ L := (hLmem _).mpr (SimpleGraph.Adj.reachable ((R.hlfGraph_adj_iff hV.1).mpr hzj).symm)
      obtain ⟨i, hi, hkz_eq⟩ := List.mem_iff_getElem.mp hkzL
      have hL0 : L[0]'(List.length_pos_of_ne_nil hLne) = Sum.inr j := by rw [← List.head_eq_getElem_zero hLne]; exact hLhd
      have hi_adj : (R.hlfGraph E).Adj (L[0]'(List.length_pos_of_ne_nil hLne)) L[i] := by
        rw [hL0, hkz_eq]; exact ((R.hlfGraph_adj_iff hV.1).mpr hzj).symm
      have hi1 : i = 1 := by have := (hLnc 0 i (List.length_pos_of_ne_nil hLne) hi).mp hi_adj; omega
      have hx_ne_kz : x ≠ some kz := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hzC).2 hxA
      have hL1 : L[1]'(by omega) = Sum.inl (some kz) := by
        have h1 : L[1]'(by omega) = L[i] := by congr 1; omega
        exact h1.trans hkz_eq
      have hLlen3 : 3 ≤ L.length := by
        by_contra hlt
        have hlen2 : L.length = 2 := by omega
        have hlast_eq : L.getLast hLne = L[1]'(by omega) := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast_eq, hL1] at hxLast
        exact hx_ne_kz (Sum.inl.inj hxLast)
      have hdeg2 : (R.hlfGraph E).degree (Sum.inl (some kz)) = 2 := by
        have h1 := (hLnc 0 1 (by omega) (by omega)).mpr (Or.inl rfl)
        have h2 := (hLnc 1 2 (by omega) (by omega)).mpr (Or.inl rfl)
        have hne02 : L[0]'(by omega) ≠ L[2]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        have hsub : ({L[0]'(by omega), L[2]'(by omega)} : Finset R.hlfV) ⊆
            (R.hlfGraph E).neighborFinset (Sum.inl (some kz)) := fun w hw => by
          rw [SimpleGraph.mem_neighborFinset, ← hL1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact h1.symm; exact h2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne02, (R.hlfGraph E).card_neighborFinset_eq_degree] at hle
        have := hV.2.2.1 (Sum.inl (some kz)); omega
      exact ⟨kz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩, hzC⟩

/-- Helper for `hybridLF_oneSwap`: existence of an optimal valid HLF `E` with `hlfK0 E = ∅`,
a low-degree component `u0`, degree count `|hlfAF E| + m + 2 ≤ 2 * n`, and `k ≤ |N0|`. -/
private lemma hlf_optimal_N0_ge_k :
    ∃ (E : Finset (Sym2 R.hlfV)) (u0 : R.J),
      R.IsValidHLF E ∧
      (∀ E', R.IsValidHLF E' → E'.card ≤ E.card) ∧
      R.hlfK0 E = ∅ ∧
      (R.hlfGraph E).degree (Sum.inr u0) ≤ 1 ∧
      (R.hlfAF E).card + R.m + 2 ≤ 2 * R.n ∧
      R.k ≤ ((R.hlfAF E).filter (fun x => R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) ∧
        (R.isAType u0 x ∨ R.cDeg E u0 = 0))).card := by
  -- Step 1: Pick `E` maximizing `E.card`, then minimizing `(hlfK0 E).card`, then minimizing `totalCEdges E`!
  let validS : Finset (Finset (Sym2 R.hlfV)) := Finset.univ.filter R.IsValidHLF
  have hvalid_ne : validS.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _,
    by intro x cyc hcyc; cases cyc with | nil => exact hcyc.ne_nil rfl | cons hadj _ => simp [hlfGraph] at hadj,
    fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hemp : (R.hlfGraph ∅).neighborFinset v = ∅ := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; simp [hlfGraph]
      rw [hemp]; simp,
    fun j => by simp [cDeg]⟩⟩
  obtain ⟨E1, hE1S, hE1max⟩ := Finset.exists_max_image validS Finset.card hvalid_ne
  let maxS := validS.filter (fun E => E.card = E1.card)
  obtain ⟨E2, hE2S, hE2min⟩ := Finset.exists_min_image maxS (fun E => (R.hlfK0 E).card)
    ⟨E1, Finset.mem_filter.mpr ⟨hE1S, rfl⟩⟩
  let minK0S := maxS.filter (fun E => (R.hlfK0 E).card = (R.hlfK0 E2).card)
  obtain ⟨E, hES, hEminC⟩ := Finset.exists_min_image minK0S R.totalCEdges
    ⟨E2, Finset.mem_filter.mpr ⟨hE2S, rfl⟩⟩
  have hV : R.IsValidHLF E := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hES).1).1).2
  have hEcard_eq : E.card = E1.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hES).1).2
  have hmax : ∀ E', R.IsValidHLF E' → E'.card ≤ E.card := fun E' hV' =>
    hEcard_eq.symm ▸ hE1max E' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV'⟩)
  have hminK0 : ∀ E', R.IsValidHLF E' → E'.card = E.card → (R.hlfK0 E).card ≤ (R.hlfK0 E').card := fun E' hV' hce => by
    have h1 := (Finset.mem_filter.mp hES).2
    rw [h1]
    exact hE2min E' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV'⟩, hce.trans hEcard_eq⟩)
  have hminC : ∀ E', R.IsValidHLF E' → E'.card = E.card → (R.hlfK0 E').card = (R.hlfK0 E).card →
      R.totalCEdges E ≤ R.totalCEdges E' := fun E' hV' hce hk0e =>
    hEminC E' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV'⟩, hce.trans hEcard_eq⟩,
      hk0e.trans (Finset.mem_filter.mp hES).2⟩)
  -- Step 2: `hlfK0 E = ∅` and pick `u0 : R.J` with `deg_E(inr u0) ≤ 1`!
  have hK0 : R.hlfK0 E = ∅ := R.hlf_K0_empty hV hmax hminK0
  have hnotAll := R.hlf_not_all_deg_two hV
  push Not at hnotAll; obtain ⟨u0, hu0ne2⟩ := hnotAll
  have hu0deg : (R.hlfGraph E).degree (Sum.inr u0) ≤ 1 := by have := hV.2.2.1 (Sum.inr u0); omega
  -- Step 3: Degree-counting inequality `|hlfAF E| + R.m + 2 ≤ 2 * R.n`!
  have hsum_deg_K : ∑ x : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl x) = E.card := by
    have h1 : ∀ x : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl x) =
        ∑ j : R.J, (if s(Sum.inl x, Sum.inr j) ∈ E then 1 else 0) := fun x => by
      rw [← (R.hlfGraph E).card_neighborFinset_eq_degree, ← Finset.card_filter]
      refine Finset.card_bij (fun v hv => (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hspec := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose_spec
          exact (R.hlfGraph_adj_iff hV.1).mp (hspec ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hv)⟩)
        (fun a ha b hb hab => by
          have h1 := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)).choose_spec
          have h2 := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)).choose_spec
          rw [h1, h2, hab])
        (fun j hj => ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hj).2), by
          have hspec := (R.hlfGraph_bip_left hV.1 ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hj).2)).choose_spec
          exact Sum.inr.inj hspec.symm⟩)
    simp_rw [h1]
    have hpair : (∑ x : Option ↥R.K, ∑ j : R.J, (if s(Sum.inl x, Sum.inr j) ∈ E then 1 else 0)) =
        (Finset.univ.filter (fun p : Option ↥R.K × R.J => s(Sum.inl p.1, Sum.inr p.2) ∈ E)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hpair]
    refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun a _ b _ hab => by
        rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact (Sum.inl_ne_inr h1).elim)
      (fun e he => by
        induction e using Sym2.ind with
        | _ u v =>
          have hadj := SimpleGraph.mem_edgeFinset.mp (hV.1 he)
          cases u with
          | inl x => cases v with
            | inl y => cases x <;> cases y <;> simp [hybridBip] at hadj
            | inr j => exact ⟨(x, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
          | inr j => cases v with
            | inl x => exact ⟨(x, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ he⟩, Sym2.eq_swap⟩
            | inr j' => simp [hybridBip] at hadj)
  have hsum_deg_J : ∑ j : R.J, (R.hlfGraph E).degree (Sum.inr j) = E.card := by
    have h1 : ∀ j : R.J, (R.hlfGraph E).degree (Sum.inr j) =
        ∑ x : Option ↥R.K, (if s(Sum.inl x, Sum.inr j) ∈ E then 1 else 0) := fun j => by
      rw [← (R.hlfGraph E).card_neighborFinset_eq_degree, ← Finset.card_filter]
      refine Finset.card_bij (fun v hv => (R.hlfGraph_bip_right hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hspec := (R.hlfGraph_bip_right hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose_spec
          exact (R.hlfGraph_adj_iff hV.1).mp ((hspec ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hv).symm)⟩)
        (fun a ha b hb hab => by
          have h1 := (R.hlfGraph_bip_right hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)).choose_spec
          have h2 := (R.hlfGraph_bip_right hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)).choose_spec
          rw [h1, h2, hab])
        (fun x hx => ⟨Sum.inl x, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hx).2).symm, by
          have hspec := (R.hlfGraph_bip_right hV.1 ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hx).2).symm).choose_spec
          exact Sum.inl.inj hspec.symm⟩)
    rw [← hsum_deg_K]; simp_rw [h1]
    have h1' : ∀ x : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl x) =
        ∑ j : R.J, (if s(Sum.inl x, Sum.inr j) ∈ E then 1 else 0) := fun x => by
      rw [← (R.hlfGraph E).card_neighborFinset_eq_degree, ← Finset.card_filter]
      refine Finset.card_bij (fun v hv => (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hspec := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).choose_spec
          exact (R.hlfGraph_adj_iff hV.1).mp (hspec ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hv)⟩)
        (fun a ha b hb hab => by
          have h1 := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)).choose_spec
          have h2 := (R.hlfGraph_bip_left hV.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)).choose_spec
          rw [h1, h2, hab])
        (fun j hj => ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hj).2), by
          have hspec := (R.hlfGraph_bip_left hV.1 ((R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_filter.mp hj).2)).choose_spec
          exact Sum.inr.inj hspec.symm⟩)
    simp_rw [h1']; exact Finset.sum_comm
  have hE_eq_AF : E.card = (R.hlfAF E).card + (R.m + 1) := by
    rw [← hsum_deg_K]
    have h1 : ∀ x : Option ↥R.K, (R.hlfGraph E).degree (Sum.inl x) = 1 + (if x ∈ R.hlfAF E then 1 else 0) := fun x => by
      have hnot0 : (R.hlfGraph E).degree (Sum.inl x) ≠ 0 := fun h0 => by
        have : x ∈ R.hlfK0 E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hK0] at this; exact Finset.notMem_empty x this
      have hle2 := hV.2.2.1 (Sum.inl x)
      by_cases h2 : (R.hlfGraph E).degree (Sum.inl x) = 2
      · simp [hlfAF, h2]
      · have h1' : (R.hlfGraph E).degree (Sum.inl x) = 1 := by omega
        simp [hlfAF, h1']
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Finset.card_filter, Fintype.card_option, Fintype.card_coe]
    have hfilt : (Finset.univ.filter (fun x : Option ↥R.K => x ∈ R.hlfAF E)) = R.hlfAF E := by ext x; simp
    rw [hfilt]; dsimp only [m]; omega
  have hE_le_2n1 : E.card + 1 ≤ 2 * R.n := by
    rw [← hsum_deg_J, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0)]
    have hrest : ∑ j ∈ Finset.univ.erase u0, (R.hlfGraph E).degree (Sum.inr j) ≤ (R.n - 1) * 2 := by
      calc ∑ j ∈ Finset.univ.erase u0, (R.hlfGraph E).degree (Sum.inr j)
          ≤ ∑ _j ∈ Finset.univ.erase u0, 2 := Finset.sum_le_sum (fun j _ => hV.2.2.1 (Sum.inr j))
        _ = (Finset.univ.erase u0).card * 2 := by simp [Finset.sum_const, smul_eq_mul]
        _ = (R.n - 1) * 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := R.n_ge_two; omega
  have hAF_bound : (R.hlfAF E).card + R.m + 2 ≤ 2 * R.n := by omega
  -- Step 4: Define admissible AF-neighborhood `N0` of `u0` and prove `R.k ≤ N0.card` (using `hminC` when `cDeg E u0 = 1`)!
  let N0 : Finset (Option ↥R.K) :=
    (R.hlfAF E).filter (fun x => R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) ∧ (R.isAType u0 x ∨ R.cDeg E u0 = 0))
  have hN0_ge_k : R.k ≤ N0.card := by
    let Rplus : Finset (Option ↥R.K) := Finset.univ \ R.hlfAF E
    by_cases hc0 : R.cDeg E u0 = 0
    · let fB : {x // x ∈ R.B u0} → Option ↥R.K := fun x => some ⟨x.1, R.B_subset_K u0 x.2⟩
      have hfB_inj : Function.Injective fB := fun a b h => by
        simp only [fB, Option.some.injEq, Subtype.mk.injEq] at h; exact Subtype.ext h
      let allB : Finset (Option ↥R.K) := insert none ((R.B u0).attach.image fB)
      have hallB_card : allB.card = (R.B u0).card + 1 := by
        rw [Finset.card_insert_of_notMem (fun h => by obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h; exact Option.some_ne_none _ h1),
          Finset.card_image_of_injective _ hfB_inj, Finset.card_attach]
      have hallB_sub : allB ⊆ N0 ∪ Rplus.filter (fun x => R.hybridBip.Adj (Sum.inl x) (Sum.inr u0)) := by
        intro x hx
        have hxu0 : R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) := by
          rcases Finset.mem_insert.mp hx with rfl | himg
          · trivial
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg; exact y.2
        by_cases hxA : x ∈ R.hlfAF E
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxu0, Or.inr hc0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩, hxu0⟩)
      have hle := le_trans (Finset.card_le_card hallB_sub) (Finset.card_union_le _ _)
      have hR1 := (R.hlf_low_deg_nbhd hV hmax hK0 hu0deg).1 hc0
      dsimp only [Rplus] at hle
      have hBk := R.k_le_card_B u0; omega
    · have hc1 : R.cDeg E u0 = 1 := by have := hV.2.2.2 u0; omega
      obtain ⟨hu0K2, _, _⟩ := (R.hlf_low_deg_nbhd hV hmax hK0 hu0deg).2 hc1
      -- Show EVERY `A`-type neighbor of `u0` lies in `hlfAF E` (none can lie in `Rplus`, by 3rd tie-breaker `hminC`!)
      have hno_A_in_Rplus : ∀ x ∈ Rplus, ¬R.isAType u0 x := by
        intro x hxR hxA
        have hxu0 : R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) := by
          cases x with | none => trivial | some kx => exact R.A_subset_B u0 hxA
        have hdx1 : (R.hlfGraph E).degree (Sum.inl x) = 1 := by
          have hnot2 : (R.hlfGraph E).degree (Sum.inl x) ≠ 2 := fun h2 =>
            (Finset.mem_sdiff.mp hxR).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          have hnot0 : (R.hlfGraph E).degree (Sum.inl x) ≠ 0 := fun h0 => by
            have : x ∈ R.hlfK0 E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩; rw [hK0] at this; exact Finset.notMem_empty _ this
          have := hV.2.2.1 (Sum.inl x); omega
        obtain ⟨z0, hz0F⟩ := Finset.card_pos.mp (by omega : 0 < R.cDeg E u0)
        obtain ⟨_, hz0u0, hz0C⟩ := Finset.mem_filter.mp hz0F
        cases z0 with
        | none => simp [isCType] at hz0C
        | some kz0 =>
          have hx_ne_kz0 : x ≠ some kz0 := fun h => by subst h; exact (Finset.mem_sdiff.mp hz0C).2 hxA
          have hdu0_eq1 : (R.hlfGraph E).degree (Sum.inr u0) = 1 := by
            have hpos : 1 ≤ (R.hlfGraph E).degree (Sum.inr u0) := by
              rw [← (R.hlfGraph E).card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨Sum.inl (some kz0), (SimpleGraph.mem_neighborFinset _ _ _).mpr ((R.hlfGraph_adj_iff hV.1).mpr hz0u0).symm⟩
            omega
          -- `deg_E(some kz0)` MUST be `2`: if `≤ 1`, then `u0 — some kz0` is isolated from `x`, violating `hmax`!
          have hdkz0_eq2 : (R.hlfGraph E).degree (Sum.inl (some kz0)) = 2 := by
            by_contra hne2
            have hdkz0_le1 : (R.hlfGraph E).degree (Sum.inl (some kz0)) ≤ 1 := by have := hV.2.2.1 (Sum.inl (some kz0)); omega
            have hnr : ¬(R.hlfGraph E).Reachable (Sum.inl x) (Sum.inr u0) := by
              intro ⟨w⟩
              have hstay : ∀ {a b : R.hlfV}, (R.hlfGraph E).Walk a b →
                  (a = Sum.inr u0 ∨ a = Sum.inl (some kz0)) → (b = Sum.inr u0 ∨ b = Sum.inl (some kz0)) := by
                intro a b p; induction p with
                | nil => exact id
                | @cons p1 p2 _ hpq _ ih =>
                  intro hp1; apply ih
                  rcases hp1 with rfl | rfl
                  · by_contra hnot; push Not at hnot
                    have hsub : ({Sum.inl (some kz0), p2} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inr u0) := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl
                      · exact ((R.hlfGraph_adj_iff hV.1).mpr hz0u0).symm
                      · exact hpq
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_pair (Ne.symm hnot.2), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle; omega
                  · by_contra hnot; push Not at hnot
                    have hsub : ({Sum.inr u0, p2} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inl (some kz0)) := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl
                      · exact (R.hlfGraph_adj_iff hV.1).mpr hz0u0
                      · exact hpq
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_pair (Ne.symm hnot.1), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle; omega
              rcases hstay w.reverse (Or.inl rfl) with h | h
              · exact Sum.inl_ne_inr h
              · exact hx_ne_kz0 (Sum.inl.inj h)
            have hnot : s(Sum.inl x, Sum.inr u0) ∉ E := fun hm =>
              hnr (SimpleGraph.Adj.reachable ((R.hlfGraph_adj_iff hV.1).mpr hm))
            obtain ⟨hV', hcard'⟩ := R.hlf_insert_bridge hV hxu0 hnot (by omega) hu0deg hnr (Or.inl hxA)
            have := hmax _ hV'; omega
          -- Swap `s(some kz0, u0) ↦ s(x, u0)`! Preserves `|E|` and `K0 = ∅` and strictly lowers `totalCEdges`!
          have hnot : s(Sum.inl x, Sum.inr u0) ∉ E := fun hm => by
            have hsub : ({Sum.inl (some kz0), Sum.inl x} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inr u0) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hw with rfl | rfl
              · exact Sym2.eq_swap ▸ hz0u0
              · exact Sym2.eq_swap ▸ hm
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair (fun h => hx_ne_kz0 (Sum.inl.inj h).symm), (R.hlfGraph E).card_neighborFinset_eq_degree] at hle; omega
          set E' := insert s(Sum.inr u0, Sum.inl x) (E.erase s(Sum.inr u0, Sum.inl (some kz0)))
          have hE'_eq : E' = insert s(Sum.inl x, Sum.inr u0) (E.erase s(Sum.inl (some kz0), Sum.inr u0)) := by
            dsimp only [E']; congr 1
            · exact Sym2.eq_swap
            · congr 1; exact Sym2.eq_swap
          obtain ⟨hsub', hcard', hdu0', hdkz0', hdx', hother'⟩ :=
            R.hlfGraph_swap_degree hV.1 (Sym2.eq_swap ▸ hz0u0) hxu0.symm
              (fun h => hnot (Sym2.eq_swap ▸ h)) (fun h => hx_ne_kz0 (Sum.inl.inj h).symm)
          change E' ⊆ R.hybridBip.edgeFinset at hsub'
          change E'.card = E.card at hcard'
          change (R.hlfGraph E').degree (Sum.inr u0) = (R.hlfGraph E).degree (Sum.inr u0) at hdu0'
          change (R.hlfGraph E').degree (Sum.inl (some kz0)) + 1 = (R.hlfGraph E).degree (Sum.inl (some kz0)) at hdkz0'
          change (R.hlfGraph E').degree (Sum.inl x) = (R.hlfGraph E).degree (Sum.inl x) + 1 at hdx'
          change ∀ v, v ≠ Sum.inr u0 → v ≠ Sum.inl (some kz0) → v ≠ Sum.inl x →
            (R.hlfGraph E').degree v = (R.hlfGraph E).degree v at hother'
          -- In `E.erase s(u0, some kz0)`, `u0` has degree `0`, so `¬Reachable u0 x` → `E'` is acyclic!
          have hacyc' : (R.hlfGraph E').IsAcyclic := by
            have hacyc_er : (R.hlfGraph (E.erase s(Sum.inr u0, Sum.inl (some kz0)))).IsAcyclic :=
              nucs_isAcyclic_of_le (fun u v huv => (R.hlfGraph_adj_iff hV.1).mpr
                (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mp huv))) hV.2.1
            have hnr : ¬(R.hlfGraph (E.erase s(Sum.inr u0, Sum.inl (some kz0)))).Reachable (Sum.inr u0) (Sum.inl x) := by
              intro ⟨w⟩
              have hstep : ∀ {u v : R.hlfV}, (R.hlfGraph (E.erase s(Sum.inr u0, Sum.inl (some kz0)))).Walk u v →
                  u = Sum.inr u0 → v = Sum.inl x → False := by
                intro u v p; cases p with
                | nil => intro h1 h2; exact Sum.inr_ne_inl (h1.symm.trans h2)
                | @cons _ w2 _ hadj _ =>
                  intro h1 _
                  have hm := (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mp (h1 ▸ hadj)
                  have hne_w2 : w2 ≠ Sum.inl (some kz0) := fun h => (Finset.mem_erase.mp hm).1 (by rw [h])
                  have hsub : ({Sum.inl (some kz0), w2} : Finset R.hlfV) ⊆ (R.hlfGraph E).neighborFinset (Sum.inr u0) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [SimpleGraph.mem_neighborFinset, R.hlfGraph_adj_iff hV.1]; rcases hz with rfl | rfl
                    · exact Sym2.eq_swap ▸ hz0u0
                    · exact Finset.mem_of_mem_erase hm
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_pair hne_w2.symm, (R.hlfGraph E).card_neighborFinset_eq_degree] at hle; omega
              exact hstep w rfl rfl
            exact nucs_isAcyclic_of_add_bridge hacyc_er hnr (fun u v huv hne => by
              rcases Finset.mem_insert.mp ((R.hlfGraph_adj_iff hsub').mp huv) with h1 | h2
              · exact (hne h1).elim
              · exact (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mpr h2)
          have hdeg2' : ∀ v : R.hlfV, (R.hlfGraph E').degree v ≤ 2 := by
            intro v
            by_cases h1 : v = Sum.inr u0
            · rw [h1]; omega
            · by_cases h2 : v = Sum.inl (some kz0)
              · rw [h2]; omega
              · by_cases h3 : v = Sum.inl x
                · rw [h3]; omega
                · rw [hother' v h1 h2 h3]; exact hV.2.2.1 v
          have hcDeg'_u0 : R.cDeg E' u0 = 0 := by
            rw [hE'_eq]
            obtain ⟨_, hins_s⟩ := R.cDeg_insert_edge (E := E.erase s(Sum.inl (some kz0), Sum.inr u0))
              (x := x) (j := u0) (fun h => hnot (Finset.mem_of_mem_erase h))
            obtain ⟨_, her_s⟩ := R.cDeg_erase_edge hz0u0
            have hnotC : ¬R.isCType u0 x := (R.isAType_iff_not_isCType hxu0).mp hxA
            rw [hins_s]; simp only [hnotC, ↓reduceIte, add_zero]
            have hC0 : R.isCType u0 (some kz0) := hz0C
            simp only [hC0, ↓reduceIte] at her_s; omega
          have hcDeg'_other : ∀ j' : R.J, j' ≠ u0 → R.cDeg E' j' = R.cDeg E j' := fun j' hj' => by
            rw [hE'_eq]
            obtain ⟨hins_o, _⟩ := R.cDeg_insert_edge (E := E.erase s(Sum.inl (some kz0), Sum.inr u0))
              (x := x) (j := u0) (fun h => hnot (Finset.mem_of_mem_erase h))
            obtain ⟨her_o, _⟩ := R.cDeg_erase_edge hz0u0
            rw [hins_o j' hj', her_o j' hj']
          have hcDeg' : ∀ j' : R.J, R.cDeg E' j' ≤ 1 := fun j' => by
            by_cases h : j' = u0
            · subst h; omega
            · rw [hcDeg'_other j' h]; exact hV.2.2.2 j'
          have hK0' : R.hlfK0 E' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => by
            have hdw0 : (R.hlfGraph E').degree (Sum.inl w) = 0 := (Finset.mem_filter.mp hw).2
            by_cases h1 : w = some kz0
            · subst h1; omega
            · by_cases h2 : w = x
              · subst h2; omega
              · have heq := hother' (Sum.inl w) Sum.inl_ne_inr (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
                have : w ∈ R.hlfK0 E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                rw [hK0] at this; exact Finset.notMem_empty _ this)
          have htot_lt : R.totalCEdges E' < R.totalCEdges E := by
            dsimp only [totalCEdges]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0)]
            have hsum_eq : ∑ j' ∈ Finset.univ.erase u0, R.cDeg E' j' = ∑ j' ∈ Finset.univ.erase u0, R.cDeg E j' :=
              Finset.sum_congr rfl (fun j' hj' => hcDeg'_other j' (Finset.mem_erase.mp hj').1)
            omega
          have := hminC E' ⟨hsub', hacyc', hdeg2', hcDeg'⟩ hcard' (by rw [hK0', hK0])
          omega
      -- Therefore ALL `1 + |A u0| = k` `A`-type neighbors of `u0` lie in `N0`!
      let fA : {x // x ∈ R.A u0} → Option ↥R.K := fun x => some ⟨x.1, R.A_subset_K u0 x.2⟩
      have hfA_inj : Function.Injective fA := fun a b h => by
        simp only [fA, Option.some.injEq, Subtype.mk.injEq] at h; exact Subtype.ext h
      let allA : Finset (Option ↥R.K) := insert none ((R.A u0).attach.image fA)
      have hallA_card : allA.card = R.k := by
        rw [Finset.card_insert_of_notMem (fun h => by obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h; exact Option.some_ne_none _ h1),
          Finset.card_image_of_injective _ hfA_inj,
          Finset.card_attach, R.card_A_eq_of_isK2 u0 hu0K2]
        have := R.k_ge_four; omega
      have hallA_sub : allA ⊆ N0 := fun x hx => by
        have hxA : R.isAType u0 x := by
          rcases Finset.mem_insert.mp hx with rfl | himg
          · trivial
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg; exact y.2
        have hxu0 : R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) := by
          cases x with | none => trivial | some kx => exact R.A_subset_B u0 hxA
        have hxAF : x ∈ R.hlfAF E := by
          by_contra hnot
          exact hno_A_in_Rplus x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hxA
        exact Finset.mem_filter.mpr ⟨hxAF, hxu0, Or.inl hxA⟩
      rw [← hallA_card]; exact Finset.card_le_card hallA_sub
  exact ⟨E, u0, hV, hmax, hK0, hu0deg, hAF_bound, hN0_ge_k⟩

/-- **HYBRID LINEAR-FOREST 1-SWAP THEOREM (`hybridLF_oneSwap`)**:
In ANY reduced non-traceable nested clique-star graph `R`, there exist:
- `A_K ⊆ R.K` (with `R_K := R.K \ A_K`),
- `W : Finset R.J` with `W.card = R.k`,
- `c : ℕ` (`c = 0` or `c = 1`, representing `1[w₀ ∈ A_F]`),
such that:
1. `R.k ≤ A_K.card + c`,
2. `A_K.card + R.m + 2 + c ≤ 2 * R.n` (so `R.m + R.k + 2 ≤ 2 * R.n`),
3. Every `v ∈ W` satisfies EITHER:
   - `(R.B v ∩ (R.K \ A_K)).card ≤ c` (Case i: `cDeg = 0`), OR
   - `R.isK2 v ∧ (R.A v ∩ (R.K \ A_K)).card ≤ c ∧ ((c = 0 ∨ (R.A v ∩ (R.K \ A_K)).card = 1) → 1 ≤ (R.C v ∩ A_K).card)` (Case ii: `cDeg = 1`)! -/
private lemma hybridLF_oneSwap :
    ∃ (A_K : Finset α) (W : Finset R.J) (c : ℕ),
      A_K ⊆ R.K ∧ W.card = R.k ∧ (c = 0 ∨ c = 1) ∧
      R.k ≤ A_K.card + c ∧
      A_K.card + R.m + 2 + c ≤ 2 * R.n ∧
      ∀ v ∈ W,
        (R.B v ∩ (R.K \ A_K)).card ≤ c ∨
        (R.isK2 v ∧ (R.A v ∩ (R.K \ A_K)).card ≤ c ∧
          ((c = 0 ∨ (R.A v ∩ (R.K \ A_K)).card = 1) → 1 ≤ (R.C v ∩ A_K).card)) := by
  obtain ⟨E, u0, hV, hmax, hK0, hu0deg, hAF_bound, hN0_ge_k⟩ := R.hlf_optimal_N0_ge_k
  let N0 : Finset (Option ↥R.K) :=
    (R.hlfAF E).filter (fun x => R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) ∧ (R.isAType u0 x ∨ R.cDeg E u0 = 0))
  change R.k ≤ N0.card at hN0_ge_k
  -- Step 5: Orient every component path of `F := hlfGraph E` (with `u0`'s component starting at `Sum.inr u0`),
  -- inject `N0` into `R.J` via predecessor `pred`, and apply 1-swap to every `x ∈ N0`!
  let F := R.hlfGraph E
  have hcomp_orient : ∀ c : F.ConnectedComponent,
      ∃ L : List R.hlfV, ∃ hne : L ≠ [],
        L.Nodup ∧ L.IsChain F.Adj ∧
        (∀ v, v ∈ L ↔ F.connectedComponentMk v = c) ∧
        (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
        F.degree (L.head hne) ≤ 1 ∧ F.degree (L.getLast hne) ≤ 1 ∧
        (c = F.connectedComponentMk (Sum.inr u0) → L.head hne = Sum.inr u0) := by
    intro c
    by_cases hc0 : c = F.connectedComponentMk (Sum.inr u0)
    · subst hc0
      obtain ⟨L, hne, hhd, hnd, hch, hmem, hnc, hdl⟩ :=
        nucs_linearForest_component_path_from_endpoint F hV.2.1 hV.2.2.1 hu0deg
      exact ⟨L, hne, hnd, hch, fun v => (hmem v).trans (by
        rw [SimpleGraph.ConnectedComponent.eq]; exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩),
        hnc, by rw [hhd]; exact hu0deg, hdl, fun _ => hhd⟩
    · obtain ⟨v₀, hv₀⟩ := c.exists_rep
      have hv₀' : F.connectedComponentMk v₀ = c := hv₀
      obtain ⟨L, hne, hnd, hch, hmem, hnc, hdh, hdl⟩ := nucs_linearForest_component_path F hV.2.1 hV.2.2.1 v₀
      exact ⟨L, hne, hnd, hch, fun v => (hmem v).trans (by
        rw [← hv₀', SimpleGraph.ConnectedComponent.eq]; exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩),
        hnc, hdh, hdl, fun h => (hc0 h).elim⟩
  let cPath (c : F.ConnectedComponent) := (hcomp_orient c).choose
  have hcNe : ∀ c, cPath c ≠ [] := fun c => (hcomp_orient c).choose_spec.choose
  have hcNd : ∀ c, (cPath c).Nodup := fun c => (hcomp_orient c).choose_spec.choose_spec.1
  have hcMem : ∀ c v, v ∈ cPath c ↔ F.connectedComponentMk v = c := fun c => (hcomp_orient c).choose_spec.choose_spec.2.2.1
  have hcNc : ∀ c (i j : ℕ) (hi : i < (cPath c).length) (hj : j < (cPath c).length),
      F.Adj (cPath c)[i] (cPath c)[j] ↔ i + 1 = j ∨ j + 1 = i := fun c => (hcomp_orient c).choose_spec.choose_spec.2.2.2.1
  have hcDh : ∀ c, F.degree ((cPath c).head (hcNe c)) ≤ 1 := fun c => (hcomp_orient c).choose_spec.choose_spec.2.2.2.2.1
  have hcHd0 : ∀ c, c = F.connectedComponentMk (Sum.inr u0) → (cPath c).head (hcNe c) = Sum.inr u0 :=
    fun c => (hcomp_orient c).choose_spec.choose_spec.2.2.2.2.2.2
  -- For every `x ∈ hlfAF E`, `Sum.inl x` has index `idx > 0` on its component path, and `(cPath c)[idx - 1] = Sum.inr v`!
  have hpred_ex : ∀ x : Option ↥R.K, x ∈ R.hlfAF E →
      let c := F.connectedComponentMk (Sum.inl x)
      ∃ (idx : ℕ) (hidx : idx < (cPath c).length) (v : R.J),
        0 < idx ∧ (cPath c)[idx] = Sum.inl x ∧ (cPath c)[idx - 1]'(by omega) = Sum.inr v ∧
        F.Adj (Sum.inl x) (Sum.inr v) := by
    intro x hxAF
    let c := F.connectedComponentMk (Sum.inl x)
    obtain ⟨idx, hidx, hxeq⟩ := List.mem_iff_getElem.mp ((hcMem c (Sum.inl x)).mpr rfl)
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by omega
      subst this; rw [← List.head_eq_getElem_zero (hcNe c)] at hxeq
      have h1 := hcDh c; rw [hxeq] at h1; have h2 := (Finset.mem_filter.mp hxAF).2; change F.degree (Sum.inl x) = 2 at h2; omega
    have hadj : F.Adj (Sum.inl x) ((cPath c)[idx - 1]'(by omega)) := by
      rw [← hxeq]; exact (hcNc c idx (idx - 1) hidx (by omega)).mpr (Or.inr (by omega))
    obtain ⟨v, hv⟩ := R.hlfGraph_bip_left hV.1 hadj
    exact ⟨idx, hidx, v, hidx_pos, hxeq, hv, hv ▸ hadj⟩
  let predJ (x : Option ↥R.K) : R.J :=
    if h : x ∈ R.hlfAF E then (hpred_ex x h).choose_spec.choose_spec.choose else u0
  -- `predJ` is injective on `hlfAF E`!
  have hpred_inj : Set.InjOn predJ (R.hlfAF E : Set (Option ↥R.K)) := by
    intro x1 hx1 x2 hx2 heq
    have hx1' : x1 ∈ R.hlfAF E := Finset.mem_coe.mp hx1
    have hx2' : x2 ∈ R.hlfAF E := Finset.mem_coe.mp hx2
    simp only [predJ, hx1', hx2', ↓reduceDIte] at heq
    set v := (hpred_ex x1 hx1').choose_spec.choose_spec.choose
    have h1 := (hpred_ex x1 hx1').choose_spec.choose_spec.choose_spec
    have h2 := (hpred_ex x2 hx2').choose_spec.choose_spec.choose_spec
    -- Both `Sum.inl x1` and `Sum.inl x2` are adjacent to `Sum.inr v`, hence in the SAME component `c`!
    have h2adj : F.Adj (Sum.inl x2) (Sum.inr v) := by rw [heq]; exact h2.2.2.2
    have hc_eq : F.connectedComponentMk (Sum.inl x1) = F.connectedComponentMk (Sum.inl x2) :=
      SimpleGraph.ConnectedComponent.eq.mpr ((SimpleGraph.Adj.reachable h1.2.2.2).trans
        (SimpleGraph.Adj.reachable h2adj).symm)
    let c := F.connectedComponentMk (Sum.inl x1)
    set idx1 := (hpred_ex x1 hx1').choose
    set idx2 := (hpred_ex x2 hx2').choose
    have hidx1 : idx1 < (cPath c).length := (hpred_ex x1 hx1').choose_spec.choose
    have hidx2 : idx2 < (cPath c).length := by
      have h0 := (hpred_ex x2 hx2').choose_spec.choose
      dsimp only [c]; rw [hc_eq]; exact h0
    have hpos1 := h1.1; have hpos2 := h2.1
    have hv1 : (cPath c)[idx1 - 1]'(by omega) = Sum.inr v := h1.2.2.1
    have hv2 : (cPath c)[idx2 - 1]'(by omega) = Sum.inr v := by
      have h0 : (cPath (F.connectedComponentMk (Sum.inl x2)))[idx2 - 1]'(by
          have := (hpred_ex x2 hx2').choose_spec.choose; omega) = Sum.inr v :=
        h2.2.2.1.trans (congrArg Sum.inr heq.symm)
      convert h0 using 2; exact congrArg cPath hc_eq
    have heq_sub : idx1 - 1 = idx2 - 1 :=
      (List.Nodup.getElem_inj_iff (hcNd c)).mp (hv1.trans hv2.symm)
    have heq_idx : idx1 = idx2 := by omega
    have hx_eq : (Sum.inl x1 : R.hlfV) = Sum.inl x2 := by
      rw [← h1.2.1]
      have h0 : (cPath c)[idx2]'hidx2 = Sum.inl x2 := by convert h2.2.1 using 2; exact congrArg cPath hc_eq
      rw [← h0]; congr 1
    exact Sum.inl.inj hx_eq
  -- 1-swap for every `x ∈ N0`!
  let Rplus : Finset (Option ↥R.K) := Finset.univ \ R.hlfAF E
  have hpred_prop : ∀ x ∈ N0,
      let v := predJ x
      (Rplus.filter (fun z => R.hybridBip.Adj (Sum.inl z) (Sum.inr v))).card ≤ 1 ∨
      (R.isK2 v ∧ (Rplus.filter (fun z => R.isAType v z)).card ≤ 1 ∧
        (1 ≤ (Rplus.filter (fun z => R.isAType v z)).card → ∃ kx : ↥R.K, some kx ∈ R.hlfAF E ∧ kx.1 ∈ R.C v)) := by
    intro x hxN0
    have hxAF : x ∈ R.hlfAF E := (Finset.mem_filter.mp hxN0).1
    have hxu0_B : R.hybridBip.Adj (Sum.inl x) (Sum.inr u0) := (Finset.mem_filter.mp hxN0).2.1
    have hxCok : R.isAType u0 x ∨ R.cDeg E u0 = 0 := (Finset.mem_filter.mp hxN0).2.2
    have hpred_eq : predJ x = (hpred_ex x hxAF).choose_spec.choose_spec.choose := by simp [predJ, hxAF]
    dsimp only; rw [hpred_eq]
    set c := F.connectedComponentMk (Sum.inl x)
    set idx := (hpred_ex x hxAF).choose
    have hidx : idx < (cPath c).length := (hpred_ex x hxAF).choose_spec.choose
    set v := (hpred_ex x hxAF).choose_spec.choose_spec.choose
    obtain ⟨hidx_pos, hxeq, hveq, hxvF⟩ := (hpred_ex x hxAF).choose_spec.choose_spec.choose_spec
    by_cases hvu0 : v = u0
    · rw [hvu0]
      have hres := R.hlf_low_deg_nbhd hV hmax hK0 hu0deg
      by_cases hc0 : R.cDeg E u0 = 0
      · exact Or.inl (hres.1 hc0)
      · exact Or.inr (hres.2 (by have := hV.2.2.2 u0; omega))
    · -- Swap `s(inl x, inr v) ↦ s(inl x, inr u0)`!
      have hxvE : s(Sum.inl x, Sum.inr v) ∈ E := (R.hlfGraph_adj_iff hV.1).mp hxvF
      have hnot_xu0 : s(Sum.inl x, Sum.inr u0) ∉ E := by
        intro hm
        have hadj := (R.hlfGraph_adj_iff hV.1).mpr hm
        have hc0 : c = F.connectedComponentMk (Sum.inr u0) :=
          SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
        have hL0 : (cPath c)[0]'(List.length_pos_of_ne_nil (hcNe c)) = Sum.inr u0 := by
          rw [← List.head_eq_getElem_zero (hcNe c)]; exact hcHd0 c hc0
        have hstep := (hcNc c idx 0 hidx (List.length_pos_of_ne_nil (hcNe c))).mp (by rw [hxeq, hL0]; exact hadj)
        have hidx1 : idx = 1 := by omega
        have hv0 : (cPath c)[idx - 1]'(by omega) = Sum.inr u0 := by
          have : idx - 1 = 0 := by omega
          simpa [this] using hL0
        exact hvu0 (Sum.inr.inj (hveq.symm.trans hv0))
      set E' := insert s(Sum.inl x, Sum.inr u0) (E.erase s(Sum.inl x, Sum.inr v))
      obtain ⟨hsub', hcard', hdx', hdv', hdu0', hother'⟩ :=
        R.hlfGraph_swap_degree hV.1 hxvE hxu0_B hnot_xu0 (fun h => hvu0 (Sum.inr.inj h))
      change E' ⊆ R.hybridBip.edgeFinset at hsub'
      change E'.card = E.card at hcard'
      change (R.hlfGraph E').degree (Sum.inl x) = (R.hlfGraph E).degree (Sum.inl x) at hdx'
      change (R.hlfGraph E').degree (Sum.inr v) + 1 = (R.hlfGraph E).degree (Sum.inr v) at hdv'
      change (R.hlfGraph E').degree (Sum.inr u0) = (R.hlfGraph E).degree (Sum.inr u0) + 1 at hdu0'
      change ∀ z, z ≠ Sum.inl x → z ≠ Sum.inr v → z ≠ Sum.inr u0 →
        (R.hlfGraph E').degree z = (R.hlfGraph E).degree z at hother'
      have hacyc_er : (R.hlfGraph (E.erase s(Sum.inl x, Sum.inr v))).IsAcyclic :=
        nucs_isAcyclic_of_le (fun a b hab => (R.hlfGraph_adj_iff hV.1).mpr
          (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mp hab))) hV.2.1
      have hnr : ¬(R.hlfGraph (E.erase s(Sum.inl x, Sum.inr v))).Reachable (Sum.inl x) (Sum.inr u0) := by
        by_cases hc0 : c = F.connectedComponentMk (Sum.inr u0)
        · have hL0 : (cPath c)[0]'(List.length_pos_of_ne_nil (hcNe c)) = Sum.inr u0 := by
            rw [← List.head_eq_getElem_zero (hcNe c)]; exact hcHd0 c hc0
          intro hreach
          have hmemL : ∀ z, z ∈ cPath c ↔ ∀ y ∈ cPath c, F.Reachable y z := fun z =>
            ⟨fun hz y hy => SimpleGraph.ConnectedComponent.exact (((hcMem c y).mp hy).trans ((hcMem c z).mp hz).symm),
             fun hall => (hcMem c z).mpr (SimpleGraph.ConnectedComponent.eq.mpr (hall (Sum.inl x) ((hcMem c _).mpr rfl)).symm)⟩
          have hLstep : (cPath c)[idx - 1 + 1]'(by omega) = Sum.inl x := by
            convert hxeq using 2; omega
          have hF' : ∀ a b, (R.hlfGraph (E.erase s(Sum.inl x, Sum.inr v))).Adj a b →
              F.Adj a b ∧ s(a, b) ≠ s((cPath c)[idx - 1]'(by omega), (cPath c)[idx - 1 + 1]'(by omega)) := by
            intro a b hab
            have hm := (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mp hab
            refine ⟨(R.hlfGraph_adj_iff hV.1).mpr (Finset.mem_of_mem_erase hm), fun heq => (Finset.mem_erase.mp hm).1 ?_⟩
            rw [heq, hveq, hLstep, Sym2.eq_swap]
          have hsep := nucs_not_reachable_after_erase_path_edge (hcNd c) hmemL (hcNc c) (i := idx - 1) (by omega) hF' (a := 0) (Nat.zero_le _)
          apply hsep
          change (R.hlfGraph (E.erase s(Sum.inl x, Sum.inr v))).Reachable ((cPath c)[0]'(by omega)) ((cPath c)[idx - 1 + 1]'(by omega))
          rw [hL0, hLstep]; exact hreach.symm
        · intro ⟨p⟩
          have hFr : F.Reachable (Sum.inl x) (Sum.inr u0) :=
            ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab => (R.hlfGraph_adj_iff hV.1).mpr
              (Finset.mem_of_mem_erase ((R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mp hab))))⟩
          exact hc0 (SimpleGraph.ConnectedComponent.eq.mpr hFr)
      have hacyc' : (R.hlfGraph E').IsAcyclic := nucs_isAcyclic_of_add_bridge hacyc_er hnr (fun a b hab hne => by
        rcases Finset.mem_insert.mp ((R.hlfGraph_adj_iff hsub').mp hab) with h1 | h2
        · exact (hne h1).elim
        · exact (R.hlfGraph_adj_iff ((Finset.erase_subset _ _).trans hV.1)).mpr h2)
      have hdeg2' : ∀ z : R.hlfV, (R.hlfGraph E').degree z ≤ 2 := by
        intro z
        by_cases h1 : z = Sum.inl x
        · rw [h1]; have := hV.2.2.1 (Sum.inl x); omega
        · by_cases h2 : z = Sum.inr v
          · rw [h2]; have := hV.2.2.1 (Sum.inr v); omega
          · by_cases h3 : z = Sum.inr u0
            · rw [h3]; omega
            · rw [hother' z h1 h2 h3]; exact hV.2.2.1 z
      have hcDeg' : ∀ j' : R.J, R.cDeg E' j' ≤ 1 := by
        intro j'
        obtain ⟨hins_o, hins_s⟩ := R.cDeg_insert_edge (E := E.erase s(Sum.inl x, Sum.inr v))
          (x := x) (j := u0) (fun h => hnot_xu0 (Finset.mem_of_mem_erase h))
        obtain ⟨her_o, her_s⟩ := R.cDeg_erase_edge hxvE
        by_cases h1 : j' = u0
        · rw [h1, hins_s, her_o u0 (Ne.symm hvu0)]
          rcases hxCok with hA | h0
          · have hnotC : ¬R.isCType u0 x := (R.isAType_iff_not_isCType hxu0_B).mp hA
            simp only [hnotC, ↓reduceIte, add_zero]; exact hV.2.2.2 u0
          · rw [h0]; split_ifs <;> omega
        · rw [hins_o j' h1]
          by_cases h2 : j' = v
          · rw [h2]; have := hV.2.2.2 v; omega
          · rw [her_o j' h2]; exact hV.2.2.2 j'
      have hV' : R.IsValidHLF E' := ⟨hsub', hacyc', hdeg2', hcDeg'⟩
      have hmax' : ∀ E'', R.IsValidHLF E'' → E''.card ≤ E'.card := fun E'' hV'' => hcard'.symm ▸ hmax E'' hV''
      have hdegK_eq : ∀ z : Option ↥R.K, (R.hlfGraph E').degree (Sum.inl z) = (R.hlfGraph E).degree (Sum.inl z) := fun z => by
        by_cases hzx : z = x
        · subst hzx; exact hdx'
        · exact hother' (Sum.inl z) (fun h => hzx (Sum.inl.inj h)) Sum.inl_ne_inr Sum.inl_ne_inr
      have hK0' : R.hlfK0 E' = ∅ := by
        rw [← hK0]; ext z; simp only [hlfK0, Finset.mem_filter, Finset.mem_univ, true_and, hdegK_eq]
      have hAF' : R.hlfAF E' = R.hlfAF E := by
        ext z; simp only [hlfAF, Finset.mem_filter, Finset.mem_univ, true_and, hdegK_eq]
      have hdv1' : (R.hlfGraph E').degree (Sum.inr v) ≤ 1 := by have := hV.2.2.1 (Sum.inr v); omega
      have hres := R.hlf_low_deg_nbhd hV' hmax' hK0' hdv1'
      rw [hAF'] at hres
      by_cases hc0 : R.cDeg E' v = 0
      · exact Or.inl (hres.1 hc0)
      · exact Or.inr (hres.2 (by have := hcDeg' v; omega))
  -- Step 6: Extract `W ⊆ N0.image predJ` of size `R.k`, `A_K`, and `c`, and translate `Rplus` into `R.K \ A_K`!
  have himg_card : (N0.image predJ).card = N0.card :=
    Finset.card_image_of_injOn (hpred_inj.mono (Finset.filter_subset _ _))
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq (by omega : R.k ≤ (N0.image predJ).card)
  let A_K : Finset α := R.K.filter (fun x => ∃ hx : x ∈ R.K, some ⟨x, hx⟩ ∈ R.hlfAF E)
  have hAK_sub : A_K ⊆ R.K := Finset.filter_subset _ _
  let c : ℕ := if (none : Option ↥R.K) ∈ R.hlfAF E then 1 else 0
  have hAF_card : (R.hlfAF E).card = A_K.card + c := by
    have hbij : A_K.card = ((R.hlfAF E).erase none).card := by
      refine Finset.card_bij (fun x hx => some ⟨x, hAK_sub hx⟩)
        (fun x hx => Finset.mem_erase.mpr ⟨Option.some_ne_none _, (Finset.mem_filter.mp hx).2.choose_spec⟩)
        (fun _ _ _ _ h => congrArg Subtype.val (Option.some.inj h)) (fun y hy => ?_)
      cases y with
      | none => exact ((Finset.mem_erase.mp hy).1 rfl).elim
      | some kx => exact ⟨kx.1, Finset.mem_filter.mpr ⟨kx.2, kx.2, (Finset.mem_erase.mp hy).2⟩, rfl⟩
    by_cases hn : (none : Option ↥R.K) ∈ R.hlfAF E
    · simp only [c, hn, ↓reduceIte]; rw [hbij, Finset.card_erase_of_mem hn]
      have : 1 ≤ (R.hlfAF E).card := Finset.card_pos.mpr ⟨none, hn⟩; omega
    · simp only [c, hn, ↓reduceIte, add_zero]; rw [hbij, Finset.erase_eq_of_notMem hn]
  have hN0_le_AF : N0.card ≤ (R.hlfAF E).card := Finset.card_le_card (Finset.filter_subset _ _)
  -- Bijections between `R.B v ∩ (R.K \ A_K)` (resp. `R.A v ∩ (R.K \ A_K)`) and `(Rplus.erase none).filter ...`!
  have hbij_B : ∀ v : R.J, (R.B v ∩ (R.K \ A_K)).card =
      ((Rplus.erase none).filter (fun z => R.hybridBip.Adj (Sum.inl z) (Sum.inr v))).card := fun v => by
    refine Finset.card_bij (fun x hx => some ⟨x, R.B_subset_K v (Finset.mem_inter.mp hx).1⟩)
      (fun x hx => ?_) (fun _ _ _ _ h => congrArg Subtype.val (Option.some.inj h)) (fun z hz => ?_)
    · obtain ⟨hxB, hxSD⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxK, hxNotA⟩ := Finset.mem_sdiff.mp hxSD
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Option.some_ne_none _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hAF => hxNotA (Finset.mem_filter.mpr ⟨hxK, hxK, hAF⟩)⟩⟩, hxB⟩
    · obtain ⟨hzEr, hzv⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzNe, hzR⟩ := Finset.mem_erase.mp hzEr
      cases z with
      | none => exact (hzNe rfl).elim
      | some kx =>
        refine ⟨kx.1, Finset.mem_inter.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨kx.2, fun hA =>
          (Finset.mem_sdiff.mp hzR).2 (Finset.mem_filter.mp hA).2.choose_spec⟩⟩, rfl⟩
  have hbij_A : ∀ v : R.J, (R.A v ∩ (R.K \ A_K)).card =
      ((Rplus.erase none).filter (fun z => R.isAType v z)).card := fun v => by
    refine Finset.card_bij (fun x hx => some ⟨x, R.A_subset_K v (Finset.mem_inter.mp hx).1⟩)
      (fun x hx => ?_) (fun _ _ _ _ h => congrArg Subtype.val (Option.some.inj h)) (fun z hz => ?_)
    · obtain ⟨hxA, hxSD⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxK, hxNotA⟩ := Finset.mem_sdiff.mp hxSD
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Option.some_ne_none _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hAF => hxNotA (Finset.mem_filter.mpr ⟨hxK, hxK, hAF⟩)⟩⟩, hxA⟩
    · obtain ⟨hzEr, hzA⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzNe, hzR⟩ := Finset.mem_erase.mp hzEr
      cases z with
      | none => exact (hzNe rfl).elim
      | some kx =>
        refine ⟨kx.1, Finset.mem_inter.mpr ⟨hzA, Finset.mem_sdiff.mpr ⟨kx.2, fun hA =>
          (Finset.mem_sdiff.mp hzR).2 (Finset.mem_filter.mp hA).2.choose_spec⟩⟩, rfl⟩
  refine ⟨A_K, W, c, hAK_sub, hWcard, by dsimp only [c]; split_ifs <;> simp, by omega, by omega, fun v hv => ?_⟩
  obtain ⟨x, hxN0, rfl⟩ := Finset.mem_image.mp (hWsub hv)
  have hpr := hpred_prop x hxN0
  set v := predJ x
  rcases hpr with hB1 | ⟨hvK2, hA1, hC_of_pos⟩
  · left; rw [hbij_B v]
    by_cases hn : (none : Option ↥R.K) ∈ R.hlfAF E
    · simp only [c, hn, ↓reduceIte]
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) hB1
    · simp only [c, hn, ↓reduceIte]
      have hnone_in : none ∈ Rplus.filter (fun z => R.hybridBip.Adj (Sum.inl z) (Sum.inr v)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩, trivial⟩
      have heq : (Rplus.erase none).filter (fun z => R.hybridBip.Adj (Sum.inl z) (Sum.inr v)) =
          (Rplus.filter (fun z => R.hybridBip.Adj (Sum.inl z) (Sum.inr v))).erase none := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hnone_in]; omega
  · right
    have hA_le_c : (R.A v ∩ (R.K \ A_K)).card ≤ c := by
      rw [hbij_A v]
      by_cases hn : (none : Option ↥R.K) ∈ R.hlfAF E
      · simp only [c, hn, ↓reduceIte]
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))) hA1
      · simp only [c, hn, ↓reduceIte]
        have hnone_in : none ∈ Rplus.filter (fun z => R.isAType v z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩, trivial⟩
        have heq : (Rplus.erase none).filter (fun z => R.isAType v z) =
            (Rplus.filter (fun z => R.isAType v z)).erase none := by
          ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hnone_in]; omega
    refine ⟨hvK2, hA_le_c, fun hor => ?_⟩
    have hpos_Rplus : 1 ≤ (Rplus.filter (fun z => R.isAType v z)).card := by
      rcases hor with hc0 | hAeq1
      · have hn : (none : Option ↥R.K) ∉ R.hlfAF E := by
          by_contra h; simp only [c, h, ↓reduceIte] at hc0; omega
        exact Finset.card_pos.mpr ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩, trivial⟩⟩
      · have hle := Finset.card_le_card (Finset.filter_subset_filter (fun z => R.isAType v z) (Finset.erase_subset none Rplus))
        rw [← hbij_A v] at hle; omega
    obtain ⟨kx, hkxAF, hkxC⟩ := hC_of_pos hpos_Rplus
    exact Finset.card_pos.mpr ⟨kx.1, Finset.mem_inter.mpr ⟨hkxC, Finset.mem_filter.mpr ⟨kx.2, kx.2, hkxAF⟩⟩⟩

end ReducedNCS

/-! ### Section 8: Hybrid Cross-Distance Pointwise Bounds & Pure Integer Contradiction Engine -/

section HybridArithEngine

/-- **Bilinear 4-Corner Minimum Lemma (`nucs_bilinear_min_corners`)**:
Any bilinear function `f(x, y) = p * x * y + q * x + s * y + t` on `[x0, x1] × [y0, y1]`
is bounded below by the minimum of its 4 corner values. -/
private lemma nucs_bilinear_min_corners {x0 x1 y0 y1 x y p q s t M : ℤ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : M ≤ p * x0 * y0 + q * x0 + s * y0 + t)
    (h01 : M ≤ p * x0 * y1 + q * x0 + s * y1 + t)
    (h10 : M ≤ p * x1 * y0 + q * x1 + s * y0 + t)
    (h11 : M ≤ p * x1 * y1 + q * x1 + s * y1 + t) :
    M ≤ p * x * y + q * x + s * y + t := by
  by_cases hx : x0 = x1
  · subst hx
    have hxeq : x0 = x := by linarith
    subst hxeq
    by_cases hy : y0 = y1
    · subst hy; have hyeq : y0 = y := by linarith
      subst hyeq; exact h00
    · have hpos : 0 < y1 - y0 := by omega
      have hlin : (y1 - y0) * (p * x0 * y + q * x0 + s * y + t - M) =
          (y1 - y) * (p * x0 * y0 + q * x0 + s * y0 + t - M) +
          (y - y0) * (p * x0 * y1 + q * x0 + s * y1 + t - M) := by ring
      have hr : 0 ≤ (y1 - y) * (p * x0 * y0 + q * x0 + s * y0 + t - M) +
          (y - y0) * (p * x0 * y1 + q * x0 + s * y1 + t - M) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [hpos, hlin, hr]
  · by_cases hy : y0 = y1
    · subst hy
      have hyeq : y0 = y := by linarith
      subst hyeq
      have hpos : 0 < x1 - x0 := by omega
      have hlin : (x1 - x0) * (p * x * y0 + q * x + s * y0 + t - M) =
          (x1 - x) * (p * x0 * y0 + q * x0 + s * y0 + t - M) +
          (x - x0) * (p * x1 * y0 + q * x1 + s * y0 + t - M) := by ring
      have hr : 0 ≤ (x1 - x) * (p * x0 * y0 + q * x0 + s * y0 + t - M) +
          (x - x0) * (p * x1 * y0 + q * x1 + s * y0 + t - M) :=
        add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      nlinarith only [hpos, hlin, hr]
    · have hpos : 0 < (x1 - x0) * (y1 - y0) := mul_pos (by omega) (by omega)
      have hid : (x1 - x0) * (y1 - y0) * (p * x * y + q * x + s * y + t - M) =
          (x1 - x) * (y1 - y) * (p * x0 * y0 + q * x0 + s * y0 + t - M) +
          (x1 - x) * (y - y0) * (p * x0 * y1 + q * x0 + s * y1 + t - M) +
          (x - x0) * (y1 - y) * (p * x1 * y0 + q * x1 + s * y0 + t - M) +
          (x - x0) * (y - y0) * (p * x1 * y1 + q * x1 + s * y1 + t - M) := by ring
      have h00' : 0 ≤ (x1 - x) * (y1 - y) * (p * x0 * y0 + q * x0 + s * y0 + t - M) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h01' : 0 ≤ (x1 - x) * (y - y0) * (p * x0 * y1 + q * x0 + s * y1 + t - M) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h10' : 0 ≤ (x - x0) * (y1 - y) * (p * x1 * y0 + q * x1 + s * y0 + t - M) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h11' : 0 ≤ (x - x0) * (y - y0) * (p * x1 * y1 + q * x1 + s * y1 + t - M) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith only [hpos, hid, h00', h01', h10', h11']

/-- Exact 3-branch lower bound for `8 * (2 * b^2 - B * b + C)` on `0 ≤ b ≤ R`. -/
private def nucsMin8Quad (B C R : ℤ) : ℤ :=
  if B ≤ 0 then 8 * C
  else if 4 * R ≤ B then 8 * (2 * R * R - B * R + C)
  else 8 * C - B * B

private lemma nucsMin8Quad_le {b B C R : ℤ} (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    nucsMin8Quad B C R ≤ 8 * (2 * b * b - B * b + C) := by
  unfold nucsMin8Quad
  split_ifs with h1 h2
  · have h3 : 0 ≤ -B * b := mul_nonneg (by omega) hb0
    nlinarith only [hb0, h3, sq_nonneg b]
  · have h3 : 0 ≤ (R - b) * (B - 2 * R - 2 * b) := mul_nonneg (by omega) (by omega)
    nlinarith only [h3]
  · nlinarith only [sq_nonneg (4 * b - B)]

private lemma nucs_phi_k_lower {a r k a_u b_u : ℤ}
    (ha0 : 0 ≤ a_u) (haa : a_u ≤ a) (hb0 : 0 ≤ b_u) (hbr : b_u ≤ r)
    (hsum : k ≤ a_u + b_u) (_hrk : k ≤ r) :
    min (8 * a * k) (nucsMin8Quad (r + 3 * k - a) (k * (r + k)) k) ≤
      8 * (a_u * (r - b_u) + (a - a_u) * b_u + k * a_u) := by
  by_cases hbk : k ≤ b_u
  · apply le_trans (min_le_left _ _)
    have h1 : 0 ≤ a_u * (r - b_u) := mul_nonneg ha0 (by omega)
    have h2 : 0 ≤ (a - a_u) * (b_u - k) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1, h2]
  · apply le_trans (min_le_right _ _)
    have hq := nucsMin8Quad_le (b := b_u) (B := r + 3 * k - a) (C := k * (r + k)) (R := k)
      hb0 (by omega)
    have hstep : 0 ≤ (a_u - (k - b_u)) * (r + k - 2 * b_u) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hq, hstep]

private lemma nucs_phi_r_lower {a r k a_u b_u : ℤ}
    (hb0 : 0 ≤ b_u) (hbr : b_u ≤ r) (hsum : k ≤ a_u + b_u) :
    nucsMin8Quad (2 * k + 2 * r - a) (2 * k * r) r ≤
      8 * (a_u * (r - b_u) + (a - a_u) * b_u + r * a_u) := by
  have hq := nucsMin8Quad_le (b := b_u) (B := 2 * k + 2 * r - a) (C := 2 * k * r) (R := r) hb0 hbr
  have hstep : 0 ≤ (a_u - (k - b_u)) * (r - b_u) := mul_nonneg (by omega) (by omega)
  nlinarith only [hq, hstep]

private lemma nucs_psi_k_Z_lower {a r k a_u b_u : ℤ}
    (ha0 : 0 ≤ a_u) (haa : a_u ≤ a) (_hb0 : 0 ≤ b_u) (hbr : b_u ≤ r)
    (hsum : k ≤ a_u + b_u) (_hrk : k ≤ r) (hBge : 4 * k ≤ r + 3 * k - a) :
    8 * a * k + 4 * k ≤ 8 * (a_u * (r - b_u) + (a - a_u) * b_u + k * a_u) + 4 * b_u := by
  by_cases hbk : k ≤ b_u
  · have h1 : 0 ≤ a_u * (r - b_u) := mul_nonneg ha0 (by omega)
    have h2 : 0 ≤ (a - a_u) * (b_u - k) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1, h2, hbk]
  · have hstep : 0 ≤ (a_u - (k - b_u)) * (r + k - 2 * b_u) := mul_nonneg (by omega) (by omega)
    have hrem : 0 ≤ (k - b_u) * (2 * (r + 3 * k - a) - 4 * k - 4 * b_u - 1) :=
      mul_nonneg (by omega) (by omega)
    have hid : 8 * (a_u * (r - b_u) + (a - a_u) * b_u + k * a_u) + 4 * b_u - (8 * a * k + 4 * k) =
        8 * ((a_u - (k - b_u)) * (r + k - 2 * b_u)) +
        4 * ((k - b_u) * (2 * (r + 3 * k - a) - 4 * k - 4 * b_u - 1)) := by ring
    nlinarith only [hstep, hrem, hid]

private lemma nucs_plotkin_d_ge_J2_term {k m δ : ℤ}
    (hk4 : 4 ≤ k) (hδ1 : 1 ≤ δ) (hsle : k - 1 + δ ≤ m) :
    2 * k * (m - k) ≤ 2 * ((k - 1 + δ) * (m - (k - 1 + δ)) + δ * (m - δ)) + (2 * δ - 1) := by
  have hid : 2 * ((k - 1 + δ) * (m - (k - 1 + δ)) + δ * (m - δ)) + (2 * δ - 1) - 2 * k * (m - k) =
      4 * (δ - 1) * (m - k + 1 - δ) + (2 * k - 1) + 2 * (m - k + 1 - δ) := by ring
  have h1 : 0 ≤ (δ - 1) * (m - k + 1 - δ) := mul_nonneg (by omega) (by omega)
  nlinarith only [hk4, hsle, h1, hid]

/-- Pointwise `J₂` lower bound for `φ_k` (`r ≥ k`) on `W`: `v_split - (r - k)`. -/
private lemma nucs_J2_phi_k_W {k e a r c aA bA aC bC : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hc : c = 0 ∨ c = 1) (hrk : k ≤ r)
    (har : a + r = 2 * k + e) (ha_lo : k - c ≤ a) (hr_lo : e + 1 + c ≤ r)
    (hbA0 : 0 ≤ bA) (hbAc : bA ≤ c) (haA_eq : aA = k - 1 - bA)
    (haC0 : 0 ≤ aC) (hbC0 : 0 ≤ bC) (hB_a : aA + aC ≤ a) (hB_r : bA + bC ≤ r)
    (hδ1 : 1 ≤ aC + bC) (haC_req : (c = 0 ∨ bA = 1) → 1 ≤ aC) :
    (r + k) * k - c * (2 * r + k - e - 2) - (r - k) ≤
      (aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC + k * ((aA + aC) + aC) := by
  have hbil : (aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC + k * ((aA + aC) + aC) =
      (-4) * aC * bC + (2 * r + 2 * k - 2 * bA) * aC + (2 * a - 2 * aA) * bC +
      (aA * (r - bA) + (a - aA) * bA + k * aA) := by ring
  rw [hbil]
  by_cases haC1 : 1 ≤ aC
  · refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - aA) (y0 := 0) (y1 := r - bA)
        haC1 (by omega) hbC0 (by omega) ?_ ?_ ?_ ?_
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
  · have haC0' : aC = 0 := by omega
    have hc1 : c = 1 := by
      rcases hc with h | h
      · exfalso; have := haC_req (Or.inl h); omega
      · exact h
    have hbA0' : bA = 0 := by by_contra h; have := haC_req (Or.inr (by omega)); omega
    subst haC0'; subst hc1; subst hbA0'; subst haA_eq
    refine nucs_bilinear_min_corners (x0 := 0) (x1 := 0) (y0 := 1) (y1 := r) le_rfl le_rfl (by omega) (by omega) ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]

/-- Pointwise `J₂` lower bound for `ψ_k = 2 * φ_k + E_R` (`r ≥ k`) on `W`: exact `2 * v_split`! -/
private lemma nucs_J2_psi_k_W {k e a r c aA bA aC bC : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hc : c = 0 ∨ c = 1) (hrk : k ≤ r)
    (har : a + r = 2 * k + e) (ha_lo : k - c ≤ a) (hr_lo : e + 1 + c ≤ r)
    (hbA0 : 0 ≤ bA) (hbAc : bA ≤ c) (haA_eq : aA = k - 1 - bA)
    (haC0 : 0 ≤ aC) (hbC0 : 0 ≤ bC) (hB_a : aA + aC ≤ a) (hB_r : bA + bC ≤ r)
    (hδ1 : 1 ≤ aC + bC) (haC_req : (c = 0 ∨ bA = 1) → 1 ≤ aC) :
    2 * ((r + k) * k - c * (2 * r + k - e - 2)) ≤
      2 * ((aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
           aC * (r - bC) + (a - aC) * bC + k * ((aA + aC) + aC)) + ((bA + bC) + bC) := by
  have hbil : 2 * ((aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC + k * ((aA + aC) + aC)) + ((bA + bC) + bC) =
      (-8) * aC * bC + (4 * r + 4 * k - 4 * bA) * aC + (4 * a - 4 * aA + 2) * bC +
      (2 * (aA * (r - bA) + (a - aA) * bA + k * aA) + bA) := by ring
  rw [hbil]
  by_cases haC1 : 1 ≤ aC
  · refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - aA) (y0 := 0) (y1 := r - bA)
        haC1 (by omega) hbC0 (by omega) ?_ ?_ ?_ ?_
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo, haC1, hB_a])
  · have haC0' : aC = 0 := by omega
    have hc1 : c = 1 := by
      rcases hc with h | h
      · exfalso; have := haC_req (Or.inl h); omega
      · exact h
    have hbA0' : bA = 0 := by by_contra h; have := haC_req (Or.inr (by omega)); omega
    subst haC0'; subst hc1; subst hbA0'; subst haA_eq
    refine nucs_bilinear_min_corners (x0 := 0) (x1 := 0) (y0 := 1) (y1 := r) le_rfl le_rfl (by omega) (by omega) ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hrk, har, ha_lo, hr_lo]

/-- Pointwise `J₂` lower bound for `φ_r` (`1 ≤ r < k`) on `W`: exact `2 * r * k - c * (3 * r - e - 2)`! -/
private lemma nucs_J2_phi_r_W {k e a r c aA bA aC bC : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hc : c = 0 ∨ c = 1) (hr1 : 1 ≤ r) (hrlt : r < k)
    (har : a + r = 2 * k + e) (ha_lo : k - c ≤ a) (hr_lo : e + 1 + c ≤ r)
    (hbA0 : 0 ≤ bA) (hbAc : bA ≤ c) (haA_eq : aA = k - 1 - bA)
    (haC0 : 0 ≤ aC) (hbC0 : 0 ≤ bC) (hB_a : aA + aC ≤ a) (hB_r : bA + bC ≤ r)
    (hδ1 : 1 ≤ aC + bC) (haC_req : (c = 0 ∨ bA = 1) → 1 ≤ aC) :
    2 * r * k - c * (3 * r - e - 2) ≤
      (aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC + r * ((aA + aC) + aC) := by
  have hbil : (aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC + r * ((aA + aC) + aC) =
      (-4) * aC * bC + (4 * r - 2 * bA) * aC + (2 * a - 2 * aA) * bC +
      (aA * (r - bA) + (a - aA) * bA + r * aA) := by ring
  rw [hbil]
  by_cases haC1 : 1 ≤ aC
  · refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - aA) (y0 := 0) (y1 := r - bA)
        haC1 (by omega) hbC0 (by omega) ?_ ?_ ?_ ?_
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
  · have haC0' : aC = 0 := by omega
    have hc1 : c = 1 := by
      rcases hc with h | h
      · exfalso; have := haC_req (Or.inl h); omega
      · exact h
    have hbA0' : bA = 0 := by by_contra h; have := haC_req (Or.inr (by omega)); omega
    subst haC0'; subst hc1; subst hbA0'; subst haA_eq
    refine nucs_bilinear_min_corners (x0 := 0) (x1 := 0) (y0 := 1) (y1 := r) le_rfl le_rfl (by omega) (by omega) ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]

/-- Pointwise `J₂` `μ = 4` lower bound on `W` (`1 ≤ r < k`, Stage 3): `8 * (k * r - c * (2 * r - e - 2))`! -/
private lemma nucs_J2_mu4_W {k e a r c aA bA aC bC : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hc : c = 0 ∨ c = 1) (hr1 : 1 ≤ r) (hrlt : r < k)
    (har : a + r = 2 * k + e) (ha_lo : k - c ≤ a) (hr_lo : e + 1 + c ≤ r)
    (hbA0 : 0 ≤ bA) (hbAc : bA ≤ c) (haA_eq : aA = k - 1 - bA)
    (haC0 : 0 ≤ aC) (hbC0 : 0 ≤ bC) (hB_a : aA + aC ≤ a) (hB_r : bA + bC ≤ r)
    (hδ1 : 1 ≤ aC + bC) (haC_req : (c = 0 ∨ bA = 1) → 1 ≤ aC) :
    8 * (k * r - c * (2 * r - e - 2)) ≤
      8 * ((aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
           aC * (r - bC) + (a - aC) * bC) + 4 * (2 * (aC + bC) - 1) := by
  have hbil : 8 * ((aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
      aC * (r - bC) + (a - aC) * bC) + 4 * (2 * (aC + bC) - 1) =
      (-32) * aC * bC + (16 * r - 16 * bA + 8) * aC + (16 * a - 16 * aA + 8) * bC +
      (8 * (aA * (r - bA) + (a - aA) * bA) - 4) := by ring
  rw [hbil]
  by_cases haC1 : 1 ≤ aC
  · refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - aA) (y0 := 0) (y1 := r - bA)
        haC1 (by omega) hbC0 (by omega) ?_ ?_ ?_ ?_
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
    · rcases hc with rfl | rfl
      · have hb0 : bA = 0 := by omega
        subst hb0; subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]
      · have hb01 : bA = 0 ∨ bA = 1 := by omega
        rcases hb01 with rfl | rfl <;> (subst haA_eq; nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo])
  · have haC0' : aC = 0 := by omega
    have hc1 : c = 1 := by
      rcases hc with h | h
      · exfalso; have := haC_req (Or.inl h); omega
      · exact h
    have hbA0' : bA = 0 := by by_contra h; have := haC_req (Or.inr (by omega)); omega
    subst haC0'; subst hc1; subst hbA0'; subst haA_eq
    refine nucs_bilinear_min_corners (x0 := 0) (x1 := 0) (y0 := 1) (y1 := r) le_rfl le_rfl (by omega) (by omega) ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hr1, hrlt, har, ha_lo, hr_lo]

/-- Pointwise `J₂` bounds on Woodall's `Y` (`A_j ⊆ X`, `|C_j ∩ X| ≥ 1`, `X.card = k + t`, `r' = k + e - t ≥ 1`):
covers Stage 2a (`r' ≥ k` and `r' < k`) AND Stage 2b (`μ = 4`)! -/
private lemma nucs_J2_woodall_Y {k e a r aC bC : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hr1 : 1 ≤ r) (hka : k ≤ a) (har : a + r = 2 * k + e)
    (haC1 : 1 ≤ aC) (hB_a : k - 1 + aC ≤ a) (hbC0 : 0 ≤ bC) (hbCr : bC ≤ r) :
    let cross := (k - 1 + aC) * (r - bC) + (a - (k - 1 + aC)) * bC + aC * (r - bC) + (a - aC) * bC
    (k ≤ r → k * (r + k) - (r - k) ≤ cross + k * ((k - 1 + aC) + aC)) ∧
    (r < k → 2 * k * r ≤ cross + r * ((k - 1 + aC) + aC)) ∧
    (8 * k * r ≤ 8 * cross + 4 * (2 * (aC + bC) - 1)) := by
  refine ⟨fun hrk => ?_, fun hrlt => ?_, ?_⟩
  · have hbil : (k - 1 + aC) * (r - bC) + (a - (k - 1 + aC)) * bC + aC * (r - bC) + (a - aC) * bC +
        k * ((k - 1 + aC) + aC) =
        (-4) * aC * bC + (2 * r + 2 * k) * aC + (2 * a - 2 * k + 2) * bC + ((k - 1) * (r + k)) := by ring
    rw [hbil]
    refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - (k - 1)) (y0 := 0) (y1 := r)
      haC1 (by omega) hbC0 hbCr ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hr1, hka, har, hrk]
  · have hbil : (k - 1 + aC) * (r - bC) + (a - (k - 1 + aC)) * bC + aC * (r - bC) + (a - aC) * bC +
        r * ((k - 1 + aC) + aC) =
        (-4) * aC * bC + (4 * r) * aC + (2 * a - 2 * k + 2) * bC + (2 * (k - 1) * r) := by ring
    rw [hbil]
    refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - (k - 1)) (y0 := 0) (y1 := r)
      haC1 (by omega) hbC0 hbCr ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hr1, hka, har, hrlt]
  · have hbil : 8 * ((k - 1 + aC) * (r - bC) + (a - (k - 1 + aC)) * bC + aC * (r - bC) + (a - aC) * bC) +
        4 * (2 * (aC + bC) - 1) =
        (-32) * aC * bC + (16 * r + 8) * aC + (16 * a - 16 * k + 24) * bC + (8 * (k - 1) * r - 4) := by ring
    rw [hbil]
    refine nucs_bilinear_min_corners (x0 := 1) (x1 := a - (k - 1)) (y0 := 0) (y1 := r)
      haC1 (by omega) hbC0 hbCr ?_ ?_ ?_ ?_
    all_goals nlinarith only [hk4, he0, hr1, hka, har]

/-- Universal `μ = 4` pointwise lower bound for ANY `j ∈ J₂`:
`4 * k * (m - k) - (a - r)^2 ≤ 8 * Cross_G + 4 * (2 * (aC + bC) - 1)`! -/
private lemma nucs_J2_mu4_Z {k m a r aA bA aC bC : ℤ}
    (h2k : 2 * k ≤ m) (har : a + r = m)
    (haA0 : 0 ≤ aA) (hbA0 : 0 ≤ bA) (hA_eq : aA + bA = k - 1)
    (haC0 : 0 ≤ aC) (hbC0 : 0 ≤ bC) (hδ1 : 1 ≤ aC + bC)
    (hB_a : aA + aC ≤ a) (hB_r : bA + bC ≤ r) :
    4 * k * (m - k) - (a - r) ^ 2 ≤
      8 * ((aA + aC) * (r - (bA + bC)) + (a - (aA + aC)) * (bA + bC) +
           aC * (r - bC) + (a - aC) * bC) + 4 * (2 * (aC + bC) - 1) := by
  set aB := aA + aC
  set bB := bA + bC
  set s := aB + bB
  have hs_lo : k ≤ s := by omega
  by_cases hs_le : s ≤ m - k
  · have hCross_B : 4 * s * (m - s) - (a - r) ^ 2 ≤ 8 * (aB * (r - bB) + (a - aB) * bB) := by
      have hid : 8 * (aB * (r - bB) + (a - aB) * bB) - (4 * s * (m - s) - (a - r) ^ 2) =
          (2 * bB - 2 * aB + a - r) ^ 2 := by dsimp [s]; rw [← har]; ring
      nlinarith only [hid, sq_nonneg (2 * bB - 2 * aB + a - r)]
    have hCross_C : 0 ≤ aC * (r - bC) + (a - aC) * bC :=
      add_nonneg (mul_nonneg haC0 (by omega)) (mul_nonneg (by omega) hbC0)
    have hconc : k * (m - k) ≤ s * (m - s) := by
      have hid : s * (m - s) - k * (m - k) = (s - k) * (m - k - s) := by ring
      have hprod : 0 ≤ (s - k) * (m - k - s) := mul_nonneg (by omega) (by omega)
      nlinarith only [hid, hprod]
    nlinarith only [hCross_B, hCross_C, hconc, hδ1]
  · have hδ_ge : m - 2 * k + 2 ≤ aC + bC := by omega
    have hCross_ge_A : aA * (r - bA) + (a - aA) * bA ≤
        aB * (r - bB) + (a - aB) * bB + aC * (r - bC) + (a - aC) * bC := by
      have hid : (aB * (r - bB) + (a - aB) * bB + aC * (r - bC) + (a - aC) * bC) -
          (aA * (r - bA) + (a - aA) * bA) =
          2 * aC * (r - bB) + 2 * bC * (a - aB) := by dsimp [aB, bB]; ring
      have h1 : 0 ≤ aC * (r - bB) := mul_nonneg haC0 (by omega)
      have h2 : 0 ≤ bC * (a - aB) := mul_nonneg hbC0 (by omega)
      nlinarith only [hid, h1, h2]
    have hCross_A : 4 * (k - 1) * (m - (k - 1)) - (a - r) ^ 2 ≤ 8 * (aA * (r - bA) + (a - aA) * bA) := by
      have hid : 8 * (aA * (r - bA) + (a - aA) * bA) - (4 * (k - 1) * (m - (k - 1)) - (a - r) ^ 2) =
          (2 * bA - 2 * aA + a - r) ^ 2 := by rw [← hA_eq, ← har]; ring
      nlinarith only [hid, sq_nonneg (2 * bA - 2 * aA + a - r)]
    have hgap : 4 * k * (m - k) ≤ 4 * (k - 1) * (m - (k - 1)) + 4 * (2 * (aC + bC) - 1) := by
      have hid : 4 * (k - 1) * (m - (k - 1)) + 4 * (2 * (aC + bC) - 1) - 4 * k * (m - k) =
          8 * ((aC + bC) - (m - 2 * k + 2)) + 4 * (m - 2 * k + 2) := by ring
      nlinarith only [hid, hδ_ge, h2k]
    nlinarith only [hCross_ge_A, hCross_A, hgap]

/-- **Plotkin `d ≥ k - 1` Elimination**: for ALL `k ≥ 4`, when `d ≥ k - 1` the hybrid Plotkin
inequality forces `e ≤ 2 * d - 2`. -/
private lemma nucs_arith_plotkin_d_ge {k e d : ℤ}
    (hk4 : 4 ≤ k) (he0 : 0 ≤ e) (hd_ge : k - 1 ≤ d) (he_le : e ≤ 2 * d + 1)
    (hplot : 2 * (2 * k + e - d) * k * (k + e) - (k * d + 2 * k + e) ≤
      (2 * k + e) * (2 * k + e - 1) * k) :
    e ≤ 2 * d - 2 := by
  by_contra hgt
  have hcases : e = 2 * d - 1 ∨ e = 2 * d ∨ e = 2 * d + 1 := by omega
  have hd3 : 3 ≤ d := by omega
  have hk2 : 0 < k * k := by nlinarith only [hk4]
  rcases hcases with rfl | rfl | rfl
  · have hid : 2 * (2 * k + (2 * d - 1) - d) * k * (k + (2 * d - 1)) - (k * d + 2 * k + (2 * d - 1)) -
        (2 * k + (2 * d - 1)) * (2 * k + (2 * d - 1) - 1) * k =
        (d - (k - 1)) * (2 * k * k - k - 2) + (k - 2) * (2 * k * k + k - 1) + 1 := by ring
    have h1 : 0 ≤ (d - (k - 1)) * (2 * k * k - k - 2) :=
      mul_nonneg (by omega) (by nlinarith only [hk4])
    have h2 : 0 < (k - 2) * (2 * k * k + k - 1) :=
      mul_pos (by omega) (by nlinarith only [hk4])
    nlinarith only [hplot, hid, h1, h2]
  · have hid : 2 * (2 * k + 2 * d - d) * k * (k + 2 * d) - (k * d + 2 * k + 2 * d) -
        (2 * k + 2 * d) * (2 * k + 2 * d - 1) * k =
        d * (2 * k * k + k - 2) + 2 * k * (k - 1) := by ring
    have h1 : 0 < d * (2 * k * k + k - 2) := mul_pos (by omega) (by nlinarith only [hk4])
    have h2 : 0 < 2 * k * (k - 1) := mul_pos (by omega) (by omega)
    nlinarith only [hplot, hid, h1, h2]
  · have hid : 2 * (2 * k + (2 * d + 1) - d) * k * (k + (2 * d + 1)) - (k * d + 2 * k + (2 * d + 1)) -
        (2 * k + (2 * d + 1)) * (2 * k + (2 * d + 1) - 1) * k =
        d * (2 * k * k + 3 * k - 2) + (4 * k * k - 1) := by ring
    have h1 : 0 < d * (2 * k * k + 3 * k - 2) := mul_pos (by omega) (by nlinarith only [hk4])
    have h2 : 0 < 4 * k * k - 1 := by nlinarith only [hk4]
    nlinarith only [hplot, hid, h1, h2]

/-- **Lemma 1A (`ψ_k`)**: Rules out `r ≥ k` with `4 * k ≤ k + 2 * r - e` for ALL `k ≥ 4`! -/
private lemma nucs_arith_lemma_1A {k e d r c : ℤ}
    (hk4 : 4 ≤ k) (hc : c = 0 ∨ c = 1) (_he0 : 0 ≤ e) (_hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (hBge : 4 * k ≤ k + 2 * r - e)
    (hd_plot : k - 1 ≤ d → e ≤ 2 * d - 2)
    (hPsi : 8 * k * ((r + k) * k - c * (2 * r + k - e - 2)) +
      (k + e - d) * (8 * (2 * k + e - r) * k + 4 * k) ≤
      8 * (2 * k + e - r) * k * (r + k + 1) + 4 * r * (k + 1)) : False := by
  set u := r - e
  have hu_lo : 1 + c ≤ u := by omega
  have hu_hi : u ≤ k + c := by omega
  have hru : 3 * k ≤ r + u := by omega
  have ha_pos : 0 < 2 * k + e - r := by omega
  have hZpos : 0 < 8 * (2 * k + e - r) * k + 4 * k := by nlinarith only [hk4, ha_pos]
  have hrem : 0 ≤ (r - 2 * d - 2 - c) * (8 * (2 * k + e - r) * k + 4 * k) :=
    mul_nonneg (by omega) (by linarith)
  set v_split := (r + k) * k - c * (2 * r + k - e - 2)
  have hP_le : 16 * k * v_split + (2 * k + r - 2 * u + 2 + c) * (8 * (2 * k - u) * k + 4 * k) -
      16 * (2 * k - u) * k * (r + k + 1) - 8 * r * (k + 1) ≤ 0 := by
    have hid : 2 * (8 * k * v_split + (k + e - d) * (8 * (2 * k + e - r) * k + 4 * k) -
        (8 * (2 * k + e - r) * k * (r + k + 1) + 4 * r * (k + 1))) =
        (16 * k * v_split + (2 * k + r - 2 * u + 2 + c) * (8 * (2 * k - u) * k + 4 * k) -
          16 * (2 * k - u) * k * (r + k + 1) - 8 * r * (k + 1)) +
        (r - 2 * d - 2 - c) * (8 * (2 * k + e - r) * k + 4 * k) := by
      dsimp [v_split, u]; ring
    linarith
  rcases hc with rfl | rfl
  · have hcr : 0 < 8 * k * u - 4 * k - 8 := by nlinarith only [hk4, hu_lo]
    have hlin : (r - (3 * k - u)) * (8 * k * u - 4 * k - 8) ≥ 0 := mul_nonneg (by omega) (by linarith)
    have hid0 : 16 * k * v_split + (2 * k + r - 2 * u + 2 + 0) * (8 * (2 * k - u) * k + 4 * k) -
        16 * (2 * k - u) * k * (r + k + 1) - 8 * r * (k + 1) =
        (r - (3 * k - u)) * (8 * k * u - 4 * k - 8) +
        8 * k * (u - k) ^ 2 + 4 * k * (2 * k * k - k - 4) + u * (8 * k * k - 4 * k + 8) := by
      dsimp [v_split, u]; ring
    have h1 : 0 ≤ 8 * k * (u - k) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    have h2 : 0 < 4 * k * (2 * k * k - k - 4) := mul_pos (by omega) (by nlinarith only [hk4])
    have h3 : 0 < u * (8 * k * k - 4 * k + 8) := mul_pos (by omega) (by nlinarith only [hk4])
    nlinarith only [hP_le, hid0, hlin, h1, h2, h3]
  · by_cases hu2 : u = 2
    · -- `r = e + 2 ≥ 2*d + 3 ⇒ e ≥ 2*d + 1 ⇒ d ≤ k - 2` by `hd_plot`, contradicting `r ≥ 3*k - 2`!
      have hd_lt : d ≤ k - 2 := by
        by_contra hge
        have := hd_plot (by omega); omega
      omega
    · have hu3 : 3 ≤ u := by omega
      have hcr : 0 < 8 * k * u - 20 * k - 8 := by nlinarith only [hk4, hu3]
      have hlin : 0 ≤ (r - (3 * k - u)) * (8 * k * u - 20 * k - 8) := mul_nonneg (by omega) (by linarith)
      have hid1 : 2 * (16 * k * v_split + (2 * k + r - 2 * u + 2 + 1) * (8 * (2 * k - u) * k + 4 * k) -
          16 * (2 * k - u) * k * (r + k + 1) - 8 * r * (k + 1)) =
          2 * ((r - (3 * k - u)) * (8 * k * u - 20 * k - 8)) +
          k * (4 * u - 2 * k - 3) ^ 2 + (28 * k ^ 3 - 116 * k ^ 2 + 31 * k + 16 * u) := by
        dsimp [v_split, u]; ring
      have hsq : 0 ≤ k * (4 * u - 2 * k - 3) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      have hcub : 0 < 28 * k ^ 3 - 116 * k ^ 2 + 31 * k + 16 * u := by
        by_cases hk5 : 5 ≤ k
        · have hpoly : 0 < k * (28 * k ^ 2 - 116 * k + 31) := mul_pos (by omega) (by nlinarith only [hk5])
          nlinarith only [hpoly, hu3]
        · have hk4eq : k = 4 := by omega
          subst hk4eq; omega
      nlinarith only [hP_le, hid1, hlin, hsq, hcub]

/-- **Lemma 1B (`v_split - (r - k)`)**: Rules out `r ≥ k` with `k + 2 * r - e < 4 * k` for ALL `k ≥ 11`! -/
private lemma nucs_arith_lemma_1B {k e d r c : ℤ}
    (hk11 : 11 ≤ k) (hc : c = 0 ∨ c = 1) (_he0 : 0 ≤ e)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (hrk : k ≤ r) (hBlt : k + 2 * r - e < 4 * k)
    (hS1 : 8 * k * ((r + k) * k - c * (2 * r + k - e - 2) - (r - k)) +
      (k + e - d) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2)
      ≤ 8 * (2 * k + e - r) * k * (r + k + 1)) : False := by
  have hmZ_pos : 0 < 8 * k * (r + k) - (k + 2 * r - e) ^ 2 := by
    have hB0 : 0 < k + 2 * r - e := by omega
    have hBsq : (k + 2 * r - e) ^ 2 < (4 * k) ^ 2 := by nlinarith only [hB0, hBlt]
    nlinarith only [hk11, hrk, hBsq]
  set s := r - k
  set A := k + s - e
  have hs0 : 0 ≤ s := by omega
  have hAlo : 1 + c ≤ A := by omega
  have hAhi : A ≤ k + c := by omega
  have hsA : s + A < 2 * k := by omega
  set P1B0 := 2 * A ^ 3 - A ^ 2 * c + 5 * A ^ 2 * k - 2 * A ^ 2 - 20 * A * c * k -
      4 * A * k ^ 2 + 8 * A * k - 20 * c * k ^ 2 + 32 * c * k + 4 * k ^ 3 - 8 * k ^ 2
  have hP1B_le : P1B0 + s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
      4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k - 8 * k) ≤ 0 := by
    have hid : 2 * (8 * k * ((r + k) * k - c * (2 * r + k - e - 2) - (r - k)) +
        (k + e - d) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) -
        8 * (2 * k + e - r) * k * (r + k + 1)) =
        P1B0 + s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
          4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k - 8 * k) +
        (r - 2 * d - 2 - c) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) := by
      dsimp [P1B0, A, s]; ring
    have hrem : 0 ≤ (r - 2 * d - 2 - c) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) :=
      mul_nonneg (by omega) (by linarith)
    linarith
  have hs_nonneg : 0 ≤ s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
      4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k - 8 * k) := by
    refine mul_nonneg hs0 ?_
    have hsq : 0 ≤ (2 * k - A) ^ 2 - s ^ 2 := by
      have : (2 * k - A) ^ 2 - s ^ 2 = (2 * k - A - s) * (2 * k - A + s) := by ring
      rw [this]; exact mul_nonneg (by omega) (by omega)
    rcases hc with rfl | rfl <;> nlinarith only [hk11, hs0, hAlo, hsq, sq_nonneg A]
  have h5P0 : 0 < 5 * P1B0 := by
    have hid5 : 5 * P1B0 = k * (5 * A - 2 * k - 10 * c) ^ 2 +
        5 * A ^ 2 * (2 * A - c - 2) + 40 * A * k +
        16 * k ^ 3 - (140 * c + 40) * k ^ 2 + (160 * c - 100 * c ^ 2) * k := by
      dsimp [P1B0]; ring
    rw [hid5]
    have hsq : 0 ≤ k * (5 * A - 2 * k - 10 * c) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    rcases hc with rfl | rfl
    · have hA1 : 0 ≤ 5 * A ^ 2 * (2 * A - 0 - 2) := mul_nonneg (by nlinarith only [sq_nonneg A]) (by omega)
      have hAk : 0 ≤ 40 * A * k := mul_nonneg (by omega) (by omega)
      have hk3 : 0 < 8 * k ^ 2 * (2 * k - 5) := mul_pos (by nlinarith only [hk11]) (by omega)
      nlinarith only [hsq, hA1, hAk, hk3]
    · have hA2 : 0 ≤ 5 * A ^ 2 * (2 * A - 1 - 2) := mul_nonneg (by nlinarith only [sq_nonneg A]) (by omega)
      have hAk : 80 * k ≤ 40 * A * k := by nlinarith only [hk11, hAlo]
      have hcubic : 0 < 4 * k * (4 * k ^ 2 - 45 * k + 35) :=
        mul_pos (by omega) (by nlinarith only [hk11])
      nlinarith only [hsq, hA2, hAk, hcubic]
  linarith

private lemma nucs_arith_stage1_P1 {k e d r c : ℤ}
    (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hrlt : r < k)
    (hS1 : 8 * k * (2 * r * k - c * (3 * r - e - 2)) +
      (k + e - d) * (16 * k * r - (3 * r - e) ^ 2) ≤ 8 * (2 * k + e - r) * r * (2 * k + 1)) :
    k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0 := by
  have hmZ_pos : 0 < 16 * k * r - (3 * r - e) ^ 2 := by
    have h1 : 0 < 3 * r - e := by omega
    have h2 : 3 * r - e ≤ 3 * r := by omega
    have h3 : (3 * r - e) ^ 2 ≤ 9 * r ^ 2 := by nlinarith only [h1, h2]
    have hr1 : 1 ≤ r := by omega
    nlinarith only [hr1, hrlt, h3]
  have hid : 2 * (8 * k * (2 * r * k - c * (3 * r - e - 2)) +
      (k + e - d) * (16 * k * r - (3 * r - e) ^ 2) - 8 * (2 * k + e - r) * r * (2 * k + 1)) =
      (k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
        (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2) +
      (r - 2 * d - 2 - c) * (16 * k * r - (3 * r - e) ^ 2) := by ring
  have hrem : 0 ≤ (r - 2 * d - 2 - c) * (16 * k * r - (3 * r - e) ^ 2) :=
    mul_nonneg (by omega) (by linarith)
  linarith

private lemma nucs_arith_lemma_2_small_r {k e r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he4 : 4 ≤ e)
    (hr_lo : e + 1 + c ≤ r) (hr_hi : r ≤ 2 * e + 2) (hrlt : r < k)
    (hP1 : k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0) : False := by
  set TermA := 2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)
  set TermB := (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2
  have hTermA_pos : 0 < TermA := by
    have hL : 0 < e + 1 - c := by omega
    have hinterp : (e + 1 - c) * TermA =
        2 * (e + 1 - c) * (r - (e + 1 + c)) * (2 * e + 2 - r) +
        (2 * e + 2 - r) * (2 * (6 * e * (e + 1 + c) - (e + 1 + c) ^ 2 - e ^ 2) -
          16 * c * (2 * (e + 1 + c) - e - 2)) +
        (r - (e + 1 + c)) * (2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * c * (2 * (2 * e + 2) - e - 2)) := by dsimp [TermA]; ring
    have hmid : 0 ≤ 2 * (e + 1 - c) * (r - (e + 1 + c)) * (2 * e + 2 - r) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    rcases hc with rfl | rfl
    · have hv1 : 0 < 2 * (6 * e * (e + 1 + 0) - (e + 1 + 0) ^ 2 - e ^ 2) -
          16 * 0 * (2 * (e + 1 + 0) - e - 2) := by nlinarith only [he4]
      have hv2 : 0 < 2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * 0 * (2 * (2 * e + 2) - e - 2) := by nlinarith only [he4]
      nlinarith only [hL, hinterp, hmid, hr_lo, hr_hi, hv1, hv2]
    · have hv1 : 0 < 2 * (6 * e * (e + 1 + 1) - (e + 1 + 1) ^ 2 - e ^ 2) -
          16 * 1 * (2 * (e + 1 + 1) - e - 2) := by nlinarith only [he4]
      have hv2 : 0 < 2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * 1 * (2 * (2 * e + 2) - e - 2) := by nlinarith only [he4]
      nlinarith only [hL, hinterp, hmid, hr_lo, hr_hi, hv1, hv2]
  by_cases he6 : 6 ≤ e
  · have hstep : (r + 1) * TermA + TermB ≤ 0 := by nlinarith only [hP1, hrlt, hTermA_pos]
    set w := r - (e + 1 + c)
    have hw0 : 0 ≤ w := by omega
    rcases hc with rfl | rfl
    · have hid : (r + 1) * TermA + TermB =
          4 * e ^ 3 + 8 * e ^ 2 + 9 * e + 3 +
          7 * w ^ 3 + w ^ 2 * (9 * e + 17) + w * (8 * e ^ 2 + 18 * e + 13) := by
        dsimp [TermA, TermB, w]; ring
      have he2 : 0 < e ^ 2 := by nlinarith only [he6]
      have he3 : 0 < 4 * e ^ 3 := by nlinarith only [he6, he2]
      have hw3 : 0 ≤ 7 * w ^ 3 := by nlinarith only [hw0, sq_nonneg w]
      have hw2 : 0 ≤ w ^ 2 * (9 * e + 17) := mul_nonneg (sq_nonneg w) (by omega)
      have hw1 : 0 ≤ w * (8 * e ^ 2 + 18 * e + 13) := mul_nonneg hw0 (by nlinarith only [he6])
      nlinarith only [hstep, hid, he6, he3, hw3, hw2, hw1]
    · have hid : (r + 1) * TermA + TermB =
          4 * (e - 6) * (e ^ 2 + 5 * e + 13) + 220 +
          7 * w ^ 3 + w ^ 2 * (9 * e - 3) + w * (8 * (e - 6) * (e + 3) + 48) := by
        dsimp [TermA, TermB, w]; ring
      have h1 : 0 ≤ 4 * (e - 6) * (e ^ 2 + 5 * e + 13) := mul_nonneg (by omega) (by nlinarith only [he6])
      have h2 : 0 ≤ 7 * w ^ 3 := mul_nonneg (by norm_num) (by nlinarith only [hw0, sq_nonneg w])
      have h3 : 0 ≤ w ^ 2 * (9 * e - 3) := mul_nonneg (sq_nonneg w) (by omega)
      have h4 : 0 ≤ w * (8 * (e - 6) * (e + 3) + 48) := mul_nonneg hw0 (by nlinarith only [he6])
      linarith
  · have hstep : 15 * TermA + TermB ≤ 0 := by nlinarith only [hP1, hk15, hTermA_pos]
    have he45 : e = 4 ∨ e = 5 := by omega
    rcases he45 with rfl | rfl
    · rcases hc with rfl | rfl
      · have hr_cases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
      · have hr_cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
    · rcases hc with rfl | rfl
      · have hr_cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
      · have hr_cases : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep

private lemma nucs_arith_lemma_2_bounds {k e d r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hrlt : r < k)
    (hP1 : k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0) :
    2 * r ≤ k + 4 ∧ 4 * d ≤ k ∧ 4 * e ≤ k := by
  set TermA := 2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)
  set TermB := (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2
  have h2r : 2 * r ≤ k + 4 := by
    by_contra hgt
    have hr10 : 10 ≤ r := by omega
    have hk_le : k ≤ 2 * r - 5 := by omega
    by_cases hApos : 0 < TermA
    · by_cases hre : r ≤ 2 * e + 2
      · exact nucs_arith_lemma_2_small_r hk15 hc (by omega) (by omega) hre hrlt hP1
      · have hBpos : 0 < TermB := by
          have h1 : 2 ≤ r - 2 * e - c := by omega
          have h2 : 2 * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 = 16 * r * (r - e) := by ring
          have h3 : (2 : ℤ) * (3 * r - e) ^ 2 ≤ (r - 2 * e - c) * (3 * r - e) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          have h4 : 0 < 16 * r * (r - e) := mul_pos (by omega) (by omega)
          nlinarith only [h2, h3, h4]
        nlinarith only [hP1, hk15, hApos, hBpos]
    · have hstep : (2 * r - 5) * TermA + TermB ≤ 0 := by nlinarith only [hP1, hk_le, hApos]
      rcases hc with rfl | rfl
      · have hid : (2 * r - 5) * TermA + TermB =
            7 * r * (e - 4) ^ 2 + r * (5 * r ^ 2 - 112) + 8 * r * (r - e) +
            e ^ 2 * (2 * r - 2 * e + 8) := by dsimp [TermA, TermB]; ring
        have h1 : 0 ≤ 7 * r * (e - 4) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
        have h2 : 0 < r * (5 * r ^ 2 - 112) := mul_pos (by omega) (by nlinarith only [hr10])
        have h3 : 0 ≤ 8 * r * (r - e) := mul_nonneg (by omega) (by omega)
        have h4 : 0 ≤ e ^ 2 * (2 * r - 2 * e + 8) := mul_nonneg (sq_nonneg _) (by omega)
        linarith
      · by_cases hr10' : r = 10
        · subst hr10'
          have hid10 : (2 * 10 - 5) * TermA + TermB =
              81 * (e - 2) ^ 2 + 2 * e ^ 2 * (8 - e) + (256 - 16 * e) := by
            dsimp [TermA, TermB]; ring
          have he8 : e ≤ 8 := by omega
          have h1 : 0 ≤ 81 * (e - 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
          have h2 : 0 ≤ 2 * e ^ 2 * (8 - e) := mul_nonneg (by nlinarith only [sq_nonneg e]) (by omega)
          linarith
        · have hr11 : 11 ≤ r := by omega
          have hid11 : (2 * r - 5) * TermA + TermB =
              7 * r * (e - 2) ^ 2 + e ^ 2 * (2 * r - 2 * e + 7) + 2 * r * e +
              80 * (r - 2 - e) + r * (5 * r ^ 2 - 65 * r + 116) := by
            dsimp [TermA, TermB]; ring
          have h1 : 0 ≤ 7 * r * (e - 2) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
          have h2 : 0 ≤ e ^ 2 * (2 * r - 2 * e + 7) := mul_nonneg (sq_nonneg _) (by omega)
          have h3 : 0 ≤ 2 * r * e := mul_nonneg (by omega) he0
          have h4 : 0 ≤ 80 * (r - 2 - e) := mul_nonneg (by norm_num) (by omega)
          have h5 : 0 < r * (5 * r ^ 2 - 65 * r + 116) := mul_pos (by omega) (by nlinarith only [hr11])
          linarith
  have h4d : 4 * d ≤ k := by omega
  have h4e : 4 * e ≤ k := by
    by_contra hgt
    exact nucs_arith_lemma_2_small_r hk15 hc (by omega) (by omega) (by omega) hrlt hP1
  exact ⟨h2r, h4d, h4e⟩

private lemma nucs_arith_lemma_3_stage2a {k e d t y : ℤ}
    (hk15 : 15 ≤ k) (he0 : 0 ≤ e) (hd1 : 1 ≤ d) (he_le : e ≤ 2 * d + 1)
    (h4d : 4 * d ≤ k) (h4e : 4 * e ≤ k) (ht_hi : t ≤ k + e - d - 2)
    (hy_lo : 2 * t + 2 + d - e ≤ y)
    (h2a : 16 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2)
      ≤ 8 * (k + t) * (k + e - t) * (2 * k + 1)) : 4 * t ≤ k := by
  set Q := 10 * t * k - 9 * t ^ 2 - k ^ 2 - 4 * e * k + 12 * e * t - 4 * e ^ 2
  set F4 := -10 * t ^ 2 + 4 * k * t + 6 * k ^ 2 + 16 * e * t - 8 * e ^ 2
  have hP2a_le : 2 * (k + e - d - t - 2) * Q + F4 ≤ 0 := by
    have hid : 16 * y * k * (k + e - t) +
        (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2) -
        8 * (k + t) * (k + e - t) * (2 * k + 1) =
        2 * (k + e - d - t - 2) * Q + F4 +
        (y - (2 * t + 2 + d - e)) * (3 * k + 2 * e - 3 * t) ^ 2 := by
      dsimp [Q, F4]; ring
    have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (3 * k + 2 * e - 3 * t) ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    linarith
  by_contra hgt
  have h4t : k < 4 * t := by omega
  set U := k + e - d - 2
  set L := 4 * U - k
  have hL_pos : 0 < L := by omega
  have hQ_pos : 0 < Q := by
    have hidQ : 16 * L * Q =
        9 * L * (4 * t - k) * (4 * U - 4 * t) +
        (4 * U - 4 * t) * ((3 * k - 8 * e) * (5 * k + 8 * e)) +
        (4 * t - k) * (16 * (8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36)) := by
      dsimp [Q, L, U]; ring
    have h1 : 0 ≤ 9 * L * (4 * t - k) * (4 * U - 4 * t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 < (3 * k - 8 * e) * (5 * k + 8 * e) := mul_pos (by omega) (by omega)
    have h3 : 0 < 8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36 := by
      have ha : 0 < d * (8 * k - 9 * d - 36) := mul_pos (by omega) (by omega)
      have hb : 0 ≤ e * (6 * d + 12 - e) := mul_nonneg he0 (by omega)
      linarith
    have h2' : 0 ≤ (4 * U - 4 * t) * ((3 * k - 8 * e) * (5 * k + 8 * e)) :=
      mul_nonneg (by omega) (by linarith)
    have h3' : 0 < (4 * t - k) * (16 * (8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36)) :=
      mul_pos (by omega) (by linarith)
    nlinarith only [hL_pos, hidQ, h1, h2', h3']
  have hF4_pos : 0 < F4 := by
    have hidF : 16 * L * F4 =
        10 * L * (4 * t - k) * (4 * U - 4 * t) +
        (4 * U - 4 * t) * (2 * (51 * k ^ 2 + 32 * e * k - 64 * e ^ 2)) +
        (4 * t - k) * (16 * (16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40)) := by
      dsimp [F4, L, U]; ring
    have h1 : 0 ≤ 10 * L * (4 * t - k) * (4 * U - 4 * t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 < 51 * k ^ 2 + 32 * e * k - 64 * e ^ 2 := by nlinarith only [hk15, he0, h4e]
    have h3 : 0 < 16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40 := by
      have ha : 0 ≤ 2 * e * (2 * d + 4 - e) := mul_nonneg (by omega) (by omega)
      have hb : 0 < d * (16 * k - 10 * d - 40) := mul_pos (by omega) (by omega)
      linarith
    have h2' : 0 ≤ (4 * U - 4 * t) * (2 * (51 * k ^ 2 + 32 * e * k - 64 * e ^ 2)) :=
      mul_nonneg (by omega) (by linarith)
    have h3' : 0 < (4 * t - k) * (16 * (16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40)) :=
      mul_pos (by omega) (by linarith)
    nlinarith only [hL_pos, hidF, h1, h2', h3']
  have hterm1 : 0 ≤ 2 * (k + e - d - t - 2) * Q := mul_nonneg (by omega) (by linarith)
  linarith

/-- **Lemma 4 (Stage 2b with `μ = 4`, i.e., `sl = max 1 (t - e)`)**: forces `t ≤ e ∧ 4 ≤ e` for ALL `k ≥ 15`! -/
private lemma nucs_arith_lemma_4_stage2b {k e d t y : ℤ}
    (hk15 : 15 ≤ k) (he0 : 0 ≤ e) (hd1 : 1 ≤ d) (he_le : e ≤ 2 * d + 1)
    (h4d : 4 * d ≤ k) (h4e : 4 * e ≤ k) (ht0 : 0 ≤ t) (ht_hi : t ≤ k + e - d - 2)
    (hy_lo : 2 * t + 2 + d - e ≤ y)
    (h2a_when_gt : e < t →
      16 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2)
      ≤ 8 * (k + t) * (k + e - t) * (2 * k + 1))
    (h2b : 8 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
      4 * max 1 (t - e) * (k * d + 2 * k + e) ≤ 8 * (k + t) * (k + e - t) * k) :
    t ≤ e ∧ 4 ≤ e := by
  have hte : t ≤ e := by
    by_contra hgt
    have hte' : e < t := by omega
    have h4t : 4 * t ≤ k := nucs_arith_lemma_3_stage2a hk15 he0 hd1 he_le h4d h4e ht_hi hy_lo (h2a_when_gt hte')
    have hmax : max 1 (t - e) = t - e := max_eq_right (by omega)
    rw [hmax] at h2b
    set s := t - e
    have hs1 : 1 ≤ s := by omega
    have hred : k * (8 * k * (e + s + 1) - 2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s)) +
        (2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 + 8 * e * s ^ 2 +
          4 * e * s + 8 * s ^ 3 + 8 * s ^ 2) ≤ 0 := by
      have hid : 8 * y * k * (k + e - t) +
          (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
          4 * (t - e) * (k * d + 2 * k + e) - 8 * (k + t) * (k + e - t) * k =
          k * (8 * k * (e + s + 1) - 2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s)) +
          (2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 + 8 * e * s ^ 2 +
            4 * e * s + 8 * s ^ 3 + 8 * s ^ 2) +
          (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 := by dsimp [s]; ring
      have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      linarith
    have hk0_pos : 0 ≤ 2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 +
        8 * e * s ^ 2 + 4 * e * s + 8 * s ^ 3 + 8 * s ^ 2 := by
      have h1 : 0 ≤ d * e ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      have h2 : 0 ≤ d * e * s := mul_nonneg (mul_nonneg (by omega) he0) (by omega)
      have h3 : 0 ≤ d * s ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      have h4 : 0 ≤ e ^ 2 * s := mul_nonneg (sq_nonneg _) (by omega)
      have h5 : 0 ≤ e * s ^ 2 := mul_nonneg he0 (sq_nonneg _)
      have h6 : 0 ≤ s ^ 3 := by nlinarith only [hs1, sq_nonneg s]
      nlinarith only [h1, h2, h3, h4, h5, h6, sq_nonneg e, sq_nonneg s, mul_nonneg he0 (by omega : 0 ≤ s)]
    have hbr_pos : 0 < 8 * k * (e + s + 1) -
        2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s) := by
      have h1 : 2 * (4 * d * e + 6 * d * s) ≤ 3 * k * (e + s) := by nlinarith only [h4d, hd1, he0, hs1]
      have h2 : 2 * (e ^ 2 + 8 * e * s + 8 * s ^ 2) ≤ 4 * k * (e + s) := by
        have ha : e ^ 2 + 8 * e * s + 8 * s ^ 2 ≤ 8 * (e + s) ^ 2 := by nlinarith only [he0, hs1]
        have hb : 4 * (e + s) ≤ k := by omega
        nlinarith only [ha, hb, he0, hs1]
      have h3 : 2 * (4 * e + 12 * s) ≤ 6 * k := by omega
      nlinarith only [h1, h2, h3, hk15, he0, hs1]
    nlinarith only [hred, hk0_pos, hbr_pos, hk15]
  have he4 : 4 ≤ e := by
    by_contra hlt
    have he3 : e ≤ 3 := by omega
    have hmax : max 1 (t - e) = 1 := max_eq_left (by omega)
    rw [hmax] at h2b
    have hred : 8 * k ^ 2 * (t + 1) - 2 * k * (4 * d * t + e ^ 2 - 8 * e * t - 4 * e + 8 * t ^ 2 + 8 * t) +
        2 * (2 * t - e) ^ 2 * (d - e + t + 1) - 4 * (k * d + 2 * k + e) ≤ 0 := by
      have hid : 8 * y * k * (k + e - t) +
          (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
          4 * 1 * (k * d + 2 * k + e) - 8 * (k + t) * (k + e - t) * k =
          8 * k ^ 2 * (t + 1) - 2 * k * (4 * d * t + e ^ 2 - 8 * e * t - 4 * e + 8 * t ^ 2 + 8 * t) +
          2 * (2 * t - e) ^ 2 * (d - e + t + 1) - 4 * (k * d + 2 * k + e) +
          (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 := by ring
      have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      linarith
    have ht3 : t ≤ 3 := by omega
    have hsq_le : (2 * t - e) ^ 2 ≤ 9 := by
      have hlo : -3 ≤ 2 * t - e := by omega
      have hhi : 2 * t - e ≤ 3 := by omega
      nlinarith only [hlo, hhi]
    have hlow : -36 ≤ 2 * (2 * t - e) ^ 2 * (d - e + t + 1) := by nlinarith only [hsq_le, hd1, he3, ht0]
    have hmid : 0 ≤ 8 * k ^ 2 * t - 2 * k * (4 * d * t + 8 * t ^ 2 + 8 * t) := by
      have h1 : 4 * d * t ≤ k * t := mul_le_mul_of_nonneg_right h4d ht0
      have h2 : 8 * t ^ 2 + 8 * t ≤ 32 * t := by nlinarith only [ht0, ht3]
      have hkt : 0 ≤ k * t := mul_nonneg (by omega) ht0
      nlinarith only [hk15, ht0, h1, h2, hkt]
    have hkd : 4 * (k * d + 2 * k + e) ≤ k ^ 2 + 8 * k + 12 := by nlinarith only [h4d, hk15, he3]
    have he2 : e ^ 2 ≤ 9 := by nlinarith only [he0, he3]
    have hket : 0 ≤ 2 * k * (8 * e * t + 4 * e) := mul_nonneg (by omega) (by nlinarith only [he0, ht0])
    have htop : 1000 < 7 * k ^ 2 - 2 * k * e ^ 2 - 8 * k - 12 := by nlinarith only [hk15, he2]
    nlinarith only [hred, hlow, hmid, hkd, hket, htop]
  exact ⟨hte, he4⟩

/-- **Lemma 5 (Stage 3 with `μ = 4`, i.e., `sl = 1`)**: immediate contradiction for ALL `k ≥ 15`! -/
private lemma nucs_arith_lemma_5_stage3 {k e d r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he4 : 4 ≤ e)
    (hr_lo : 2 * d + 2 + c ≤ r) (hr_ge : 2 * e + 3 ≤ r) (hrlt : r < k)
    (hS3 : 8 * k * (k * r - c * (2 * r - e - 2)) +
      (k + e - d) * (8 * k * r - (2 * r - e) ^ 2) - 4 * (k * d + 2 * k + e)
      ≤ 8 * (2 * k + e - r) * r * k) : False := by
  have hmZ_pos : 0 < 8 * k * r - (2 * r - e) ^ 2 := by
    have h1 : 0 < 2 * r - e := by omega
    have h2 : 2 * r - e ≤ 2 * r := by omega
    have h3 : (2 * r - e) ^ 2 ≤ 4 * r ^ 2 := by nlinarith only [h1, h2]
    nlinarith only [hr_ge, he4, hrlt, h3]
  have hred : k * (2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2)) +
      (r - 2 * e - c - 2) * (2 * r - e) ^ 2 - 8 * (k * d + 2 * k + e) ≤ 0 := by
    have hid : 2 * (8 * k * (k * r - c * (2 * r - e - 2)) +
        (k + e - d) * (8 * k * r - (2 * r - e) ^ 2) - 4 * (k * d + 2 * k + e) -
        8 * (2 * k + e - r) * r * k) =
        k * (2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2)) +
        (r - 2 * e - c - 2) * (2 * r - e) ^ 2 - 8 * (k * d + 2 * k + e) +
        (r - 2 * d - 2 - c) * (8 * k * r - (2 * r - e) ^ 2) := by ring
    have hrem : 0 ≤ (r - 2 * d - 2 - c) * (8 * k * r - (2 * r - e) ^ 2) :=
      mul_nonneg (by omega) (by linarith)
    linarith
  have h2 : 0 ≤ (r - 2 * e - c - 2) * (2 * r - e) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hkd : 8 * (k * d + 2 * k + e) ≤ k * (4 * r + 16) := by
    have h2d : 2 * d ≤ r - 2 := by omega
    have h1 : 8 * k * d ≤ 4 * k * (r - 2) := by nlinarith only [hk15, h2d]
    have h2' : 8 * e ≤ 8 * k := by omega
    nlinarith only [h1, h2']
  have h1 : 0 < 2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2) - (4 * r + 16) := by
    rcases hc with rfl | rfl <;> nlinarith only [he4, hr_ge]
  nlinarith only [hred, h2, hkd, h1, hk15]

/-- **Computable Boolean Checker for `4 ≤ k ≤ 14`** (kernel `decide` ONLY; zero `native_decide`!). -/
private def nucsStage1Ok (k e d c r : ℕ) : Bool :=
  let ki : ℤ := k
  let ei : ℤ := e
  let di : ℤ := d
  let ci : ℤ := c
  let ri : ℤ := r
  let a : ℤ := 2 * ki + ei - ri
  if r < 2 * d + 2 + c then false
  else if a < ki - ci then false
  else if r ≥ k then
    let minW := (ri + ki) * ki - ci * (2 * ri + ki - ei - 2) - (ri - ki)
    let minZ8 := min (8 * a * ki) (nucsMin8Quad (ri + 3 * ki - a) (ki * (ri + ki)) ki)
    decide (8 * ki * minW + (ki + ei - di) * minZ8 ≤ 8 * a * ki * (ri + ki + 1))
  else
    let minW := 2 * ri * ki - ci * (3 * ri - ei - 2)
    let minZ8 := nucsMin8Quad (2 * ki + 2 * ri - a) (2 * ki * ri) ri
    decide (8 * ki * minW + (ki + ei - di) * minZ8 ≤ 8 * a * ri * (2 * ki + 1))

private def nucsStage2Ok (k e d t : ℕ) : Bool :=
  let ki : ℤ := k
  let ei : ℤ := e
  let di : ℤ := d
  let ti : ℤ := t
  let n : ℤ := 2 * ki + ei - di
  let x : ℤ := ki + ti
  let rp : ℤ := ki + ei - ti
  if rp ≤ 0 then false
  else
    let y : ℤ := max 1 (2 * ti + 2 + di - ei)
    if n - 1 < y then false
    else
      let ok2a : Bool :=
        if rp ≥ ki then
          let minW2a := ki * (rp + ki) - (rp - ki)
          let minZ8 := min (8 * x * ki) (nucsMin8Quad (rp + 3 * ki - x) (ki * (rp + ki)) ki)
          decide (8 * y * minW2a + (n - y) * minZ8 ≤ 8 * x * ki * (rp + ki + 1))
        else
          let minZ8 := nucsMin8Quad (2 * ki + 2 * rp - x) (2 * ki * rp) rp
          decide (16 * y * ki * rp + (n - y) * minZ8 ≤ 8 * x * rp * (2 * ki + 1))
      let sl : ℤ := max 1 (ti - ei)
      let ok2b : Bool :=
        decide (8 * y * ki * rp + (n - y) * (4 * ki * (ki + ei) - (2 * ti - ei) ^ 2) -
          4 * sl * (ki * di + 2 * ki + ei) ≤ 8 * x * rp * ki)
      ok2a && ok2b

private def nucsPairSurvives (k e d c r t : ℕ) : Bool :=
  if r < k then
    let ki : ℤ := k
    let ei : ℤ := e
    let di : ℤ := d
    let ci : ℤ := c
    let ri : ℤ := r
    let ti : ℤ := t
    let a : ℤ := 2 * ki + ei - ri
    let sl : ℤ := max 1 (ti - ei)
    let mw := ki * ri - ci * (2 * ri - ei - 2)
    decide (8 * ki * mw + (ki + ei - di) * (8 * ki * ri - (2 * ri - ei) ^ 2) -
      4 * sl * (ki * di + 2 * ki + ei) ≤ 8 * a * ri * ki)
  else true

private def nucsCheckSmallK (k : ℕ) : Bool :=
  let dHi := if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2
  let rHi := if k ≥ 11 then k - 1 else 3 * k - 2
  (List.range (dHi + 1)).all fun d =>
    if d = 0 then true
    else
      let eHi := min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3)
      (List.range (eHi + 1)).all fun e =>
        let s1 := (List.range 2).flatMap fun c =>
          ((List.range (min rHi (k + e + c) + 1)).filter fun r => nucsStage1Ok k e d c r).map (c, ·)
        if s1.isEmpty then true
        else
          let tHi := k + e - d - 2
          let s2 := (List.range (tHi + 1)).filter fun t => nucsStage2Ok k e d t
          s1.all fun p => s2.all fun t => !nucsPairSurvives k e d p.1 p.2 t

private lemma nucsCheckSmallK_4 : nucsCheckSmallK 4 = true := by decide
private lemma nucsCheckSmallK_5 : nucsCheckSmallK 5 = true := by decide
private lemma nucsCheckSmallK_6 : nucsCheckSmallK 6 = true := by decide
private lemma nucsCheckSmallK_7 : nucsCheckSmallK 7 = true := by decide
private lemma nucsCheckSmallK_8 : nucsCheckSmallK 8 = true := by decide
private lemma nucsCheckSmallK_9 : nucsCheckSmallK 9 = true := by decide
private lemma nucsCheckSmallK_10 : nucsCheckSmallK 10 = true := by decide
private lemma nucsCheckSmallK_11 : nucsCheckSmallK 11 = true := by decide
private lemma nucsCheckSmallK_12 : nucsCheckSmallK 12 = true := by decide
private lemma nucsCheckSmallK_13 : nucsCheckSmallK 13 = true := by decide
private lemma nucsCheckSmallK_14 : nucsCheckSmallK 14 = true := by decide

private lemma nucsCheckSmallK_all {k : ℕ} (hk4 : 4 ≤ k) (hk14 : k ≤ 14) :
    nucsCheckSmallK k = true := by
  interval_cases k
  · exact nucsCheckSmallK_4
  · exact nucsCheckSmallK_5
  · exact nucsCheckSmallK_6
  · exact nucsCheckSmallK_7
  · exact nucsCheckSmallK_8
  · exact nucsCheckSmallK_9
  · exact nucsCheckSmallK_10
  · exact nucsCheckSmallK_11
  · exact nucsCheckSmallK_12
  · exact nucsCheckSmallK_13
  · exact nucsCheckSmallK_14

/-- **Master Pure-Integer Contradiction Theorem for Non-Uniform Chordal Clique-Stars (ALL `k ≥ 4`)**. -/
private lemma nucs_arith_false
    {k e d r c t y : ℕ}
    (hk4 : 4 ≤ k) (hc : c = 0 ∨ c = 1) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (_hr_lt_m : r < 2 * k + e)
    (hrp_pos : t < k + e) (ht_hi : t + d + 2 ≤ k + e)
    (hy1 : 1 ≤ y) (hy_lt_n : y + d < 2 * k + e)
    (hy_lo : 2 * t + 2 + d ≤ y + e)
    (hPlot_d : k - 1 ≤ d →
      2 * (2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) * (k : ℤ) * ((k : ℤ) + (e : ℤ)) -
        ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ)) ≤
      (2 * (k : ℤ) + (e : ℤ)) * (2 * (k : ℤ) + (e : ℤ) - 1) * (k : ℤ))
    (hPsi_1A : k ≤ r → 4 * (k : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) + 4 * (k : ℤ)) ≤
      8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1) + 4 * (r : ℤ) * ((k : ℤ) + 1))
    (hS1_ge : k ≤ r →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) - ((r : ℤ) - (k : ℤ))) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        min (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ))
            (nucsMin8Quad ((r : ℤ) + 3 * (k : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                          ((k : ℤ) * ((r : ℤ) + (k : ℤ))) (k : ℤ))
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1))
    (hS1_lt : r < k →
      8 * (k : ℤ) * (2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        nucsMin8Quad (2 * (k : ℤ) + 2 * (r : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                     (2 * (k : ℤ) * (r : ℤ)) (r : ℤ)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (2 * (k : ℤ) + 1))
    (h2a_ge : t ≤ e →
      8 * (y : ℤ) * ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ)) - (((k : ℤ) + (e : ℤ) - (t : ℤ)) - (k : ℤ))) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        min (8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ))
            (nucsMin8Quad (((k : ℤ) + (e : ℤ) - (t : ℤ)) + 3 * (k : ℤ) - ((k : ℤ) + (t : ℤ)))
                          ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ))) (k : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ) + 1))
    (h2a_lt : e < t →
      16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        nucsMin8Quad (2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)))
                     (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) ((k : ℤ) + (e : ℤ) - (t : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1))
    (h2b :
      8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2) -
      4 * max 1 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (k : ℤ))
    (hS3 : r < k →
      8 * (k : ℤ) * ((k : ℤ) * (r : ℤ) - (c : ℤ) * (2 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2) -
      4 * max 1 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ))
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (k : ℤ)) : False := by
  have hcZ : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  have hd_plot : (k : ℤ) - 1 ≤ (d : ℤ) → (e : ℤ) ≤ 2 * (d : ℤ) - 2 := fun hdk =>
    nucs_arith_plotkin_d_ge (by omega) (Int.natCast_nonneg e) hdk (by omega) (hPlot_d (by omega))
  -- Universal Lemma 1A: `r ≥ k → k + 2 * r - e < 4 * k` for ALL `k ≥ 4`!
  have h1A_not : k ≤ r → (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) < 4 * (k : ℤ) := by
    intro hrk; by_contra hge
    exact nucs_arith_lemma_1A (by omega) hcZ (Int.natCast_nonneg e) (by omega)
      (by omega) (by omega) (by omega) (by omega) hd_plot (hPsi_1A hrk (by omega))
  -- Universal simplification of Stage 1 (`r ≥ k`) when `k + 2 * r - e < 4 * k`:
  have hS1_ge_simp : k ≤ r →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) - ((r : ℤ) - (k : ℤ))) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1) := by
    intro hrk
    have hlt := h1A_not hrk
    have h1 := hS1_ge hrk
    set B : ℤ := (r : ℤ) + 3 * (k : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ))
    have hBeq : B = (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) := by dsimp [B]; ring
    have hq_simp : min (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ))
        (nucsMin8Quad B ((k : ℤ) * ((r : ℤ) + (k : ℤ))) (k : ℤ)) =
        8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2 := by
      unfold nucsMin8Quad
      simp only [show ¬(B ≤ 0) by omega, show ¬(4 * (k : ℤ) ≤ B) by omega, ↓reduceIte]
      have hid : 8 * ((k : ℤ) * ((r : ℤ) + (k : ℤ))) - B * B =
          8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2 := by
        rw [hBeq]; ring
      rw [hid]
      refine min_eq_right ?_
      have hdiff : 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) -
          (8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2) =
          (2 * (r : ℤ) - 3 * (k : ℤ) - (e : ℤ)) ^ 2 := by ring
      nlinarith only [hdiff, sq_nonneg (2 * (r : ℤ) - 3 * (k : ℤ) - (e : ℤ))]
    rwa [hq_simp] at h1
  -- Universal simplification of Stage 1 (`r < k`):
  have hS1_lt_simp : r < k →
      8 * (k : ℤ) * (2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (16 * (k : ℤ) * (r : ℤ) - (3 * (r : ℤ) - (e : ℤ)) ^ 2)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (2 * (k : ℤ) + 1) := by
    intro hrlt
    have h1 := hS1_lt hrlt
    have hB_eq : 2 * (k : ℤ) + 2 * (r : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) = 3 * (r : ℤ) - (e : ℤ) := by ring
    rw [hB_eq] at h1
    unfold nucsMin8Quad at h1
    simp only [show ¬(3 * (r : ℤ) - (e : ℤ) ≤ 0) by omega,
      show ¬(4 * (r : ℤ) ≤ 3 * (r : ℤ) - (e : ℤ)) by omega, ↓reduceIte] at h1
    have hid : 8 * (2 * (k : ℤ) * (r : ℤ)) - (3 * (r : ℤ) - (e : ℤ)) * (3 * (r : ℤ) - (e : ℤ)) =
        16 * (k : ℤ) * (r : ℤ) - (3 * (r : ℤ) - (e : ℤ)) ^ 2 := by ring
    rwa [hid] at h1
  -- Universal Lemma 1B: `11 ≤ k → r < k`!
  have hr_lt_of_11 : 11 ≤ k → r < k := by
    intro hk11; by_contra hge
    have hrk : k ≤ r := by omega
    exact nucs_arith_lemma_1B (by omega) hcZ (Int.natCast_nonneg e) (by omega) (by omega) (by omega)
      (by omega) (h1A_not hrk) (hS1_ge_simp hrk)
  -- Split: `15 ≤ k` (100% symbolic) vs `4 ≤ k ≤ 14` (kernel `decide`)!
  by_cases hk15 : 15 ≤ k
  · have hrlt : r < k := hr_lt_of_11 (by omega)
    have hP1 := nucs_arith_stage1_P1 (k := k) (e := e) (d := d) (r := r) (c := c)
      hcZ (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) (hS1_lt_simp hrlt)
    obtain ⟨_, h4d, h4e⟩ := nucs_arith_lemma_2_bounds (k := k) (e := e) (d := d) (r := r) (c := c)
      (by omega) hcZ (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) hP1
    have h2a_simp : (e : ℤ) < (t : ℤ) →
        16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
        (2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (y : ℤ)) *
          (16 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) ^ 2)
        ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1) := by
      intro hte
      have h1 := h2a_lt (by omega)
      have hBeq : 2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)) =
          3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ) := by ring
      rw [hBeq] at h1
      unfold nucsMin8Quad at h1
      simp only [show ¬(3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ) ≤ 0) by omega,
        show ¬(4 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) ≤ 3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) by omega,
        ↓reduceIte] at h1
      have hid : 8 * (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) -
          (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) * (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) =
          16 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) ^ 2 := by ring
      rwa [hid] at h1
    obtain ⟨hte, he4⟩ := nucs_arith_lemma_4_stage2b (k := k) (e := e) (d := d) (t := t) (y := y)
      (by omega) (Int.natCast_nonneg e) (by omega) (by omega) h4d h4e (Int.natCast_nonneg t)
      (by omega) (by omega) h2a_simp h2b
    have hr_ge : 2 * (e : ℤ) + 3 ≤ (r : ℤ) := by
      by_contra hlt
      exact nucs_arith_lemma_2_small_r (k := k) (e := e) (r := r) (c := c)
        (by omega) hcZ he4 (by omega) (by omega) (by omega) hP1
    have hS3' := hS3 hrlt
    rw [max_eq_left (by omega : (t : ℤ) - (e : ℤ) ≤ 1), mul_one] at hS3'
    exact nucs_arith_lemma_5_stage3 (k := k) (e := e) (d := d) (r := r) (c := c)
      (by omega) hcZ he4 (by omega) hr_ge (by omega) hS3'
  · -- Small `4 ≤ k ≤ 14`: deduce bounds on `(d, e, r)`, apply `y`-monotonicity, and invoke `nucsCheckSmallK_all`!
    have hk14 : k ≤ 14 := by omega
    have hr_ub : r ≤ if k ≥ 11 then k - 1 else 3 * k - 2 := by
      split_ifs with hk11
      · have := hr_lt_of_11 hk11; omega
      · by_cases hrk : k ≤ r
        · have := h1A_not hrk; omega
        · omega
    have hd_ub : d ≤ if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2 := by
      split_ifs at hr_ub ⊢ <;> omega
    have he_ub : e ≤ min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3) := by
      split_ifs at hr_ub ⊢ <;> omega
    have hchk := nucsCheckSmallK_all hk4 hk14
    unfold nucsCheckSmallK at hchk
    rw [List.all_eq_true] at hchk
    have hd_in : d ∈ List.range ((if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2) + 1) :=
      List.mem_range.mpr (by omega)
    have hchk_d := hchk d hd_in
    simp only [show ¬(d = 0) by omega, ↓reduceIte, List.all_eq_true] at hchk_d
    have he_in : e ∈ List.range (min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3) + 1) :=
      List.mem_range.mpr (by omega)
    have hchk_e := hchk_d e he_in
    -- Prove `(c, r) ∈ s1`:
    have hS1_ok : nucsStage1Ok k e d c r = true := by
      unfold nucsStage1Ok
      simp only [show ¬(r < 2 * d + 2 + c) by omega,
        show ¬(2 * (k : ℤ) + (e : ℤ) - (r : ℤ) < (k : ℤ) - (c : ℤ)) by omega, ↓reduceIte]
      split_ifs with hrk
      · exact decide_eq_true (hS1_ge hrk)
      · exact decide_eq_true (hS1_lt (by omega))
    set rHi := if k ≥ 11 then k - 1 else 3 * k - 2
    set s1 := (List.range 2).flatMap fun c' =>
      ((List.range (min rHi (k + e + c') + 1)).filter fun r' => nucsStage1Ok k e d c' r').map (c', ·)
    have hcr_in_s1 : (c, r) ∈ s1 := by
      dsimp only [s1]
      rw [List.mem_flatMap]
      refine ⟨c, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hS1_ok⟩, rfl⟩⟩
    have hs1_ne : s1.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hcr_in_s1)
    simp only [show s1.isEmpty = false from hs1_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk_e
    -- Prove `t ∈ s2` using `y`-monotonicity from `yLo := max 1 (2*t + 2 + d - e) ≤ y`!
    set yLo : ℤ := max 1 (2 * (t : ℤ) + 2 + (d : ℤ) - (e : ℤ))
    have hyLo_le_y : yLo ≤ (y : ℤ) := max_le (by omega) (by omega)
    have hS2_ok : nucsStage2Ok k e d t = true := by
      unfold nucsStage2Ok
      simp only [show ¬((k : ℤ) + (e : ℤ) - (t : ℤ) ≤ 0) by omega,
        show ¬(2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - 1 < max 1 (2 * (t : ℤ) + 2 + (d : ℤ) - (e : ℤ))) by omega,
        ↓reduceIte, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · split_ifs with hrpge
        · -- Stage 2a (`r' ≥ k`): `minZ8 ≤ 8 * minW2a` since `x = k + t ≤ 4 * k - 2`!
          apply decide_eq_true
          have h0 := h2a_ge (by omega)
          set x : ℤ := (k : ℤ) + (t : ℤ)
          set rp : ℤ := (k : ℤ) + (e : ℤ) - (t : ℤ)
          set minW2a : ℤ := (k : ℤ) * (rp + (k : ℤ)) - (rp - (k : ℤ))
          set minZ8 : ℤ := min (8 * x * (k : ℤ)) (nucsMin8Quad (rp + 3 * (k : ℤ) - x) ((k : ℤ) * (rp + (k : ℤ))) (k : ℤ))
          have hmono : minZ8 ≤ 8 * minW2a := by
            apply le_trans (min_le_right _ _)
            have hq1 := nucsMin8Quad_le (b := 1) (B := rp + 3 * (k : ℤ) - x)
              (C := (k : ℤ) * (rp + (k : ℤ))) (R := (k : ℤ)) (by norm_num) (by omega)
            have hx_ub : x ≤ 4 * (k : ℤ) - 2 := by
              have : e ≤ 3 * k - 3 := by split_ifs at he_ub <;> omega
              omega
            nlinarith only [hq1, hx_ub]
          have hdiff : 0 ≤ ((y : ℤ) - yLo) * (8 * minW2a - minZ8) := mul_nonneg (by omega) (by linarith)
          change 8 * yLo * minW2a + ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - yLo) * minZ8 ≤
            8 * x * (k : ℤ) * (rp + (k : ℤ) + 1)
          change 8 * (y : ℤ) * minW2a + ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) * minZ8 ≤
            8 * x * (k : ℤ) * (rp + (k : ℤ) + 1) at h0
          nlinarith only [h0, hdiff]
        · -- Stage 2a (`r' < k`): `minZ8 ≤ 16 * k * r'` by `nucsMin8Quad_le` at `b = 0`!
          apply decide_eq_true
          have h0 := h2a_lt (by omega)
          set x : ℤ := (k : ℤ) + (t : ℤ)
          set rp : ℤ := (k : ℤ) + (e : ℤ) - (t : ℤ)
          set minZ8 : ℤ := nucsMin8Quad (2 * (k : ℤ) + 2 * rp - x) (2 * (k : ℤ) * rp) rp
          have hmono : minZ8 ≤ 16 * (k : ℤ) * rp := by
            have hq0 := nucsMin8Quad_le (b := 0) (B := 2 * (k : ℤ) + 2 * rp - x)
              (C := 2 * (k : ℤ) * rp) (R := rp) le_rfl (by omega)
            linarith
          have hdiff : 0 ≤ ((y : ℤ) - yLo) * (16 * (k : ℤ) * rp - minZ8) := mul_nonneg (by omega) (by linarith)
          change 16 * yLo * (k : ℤ) * rp + ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - yLo) * minZ8 ≤
            8 * x * rp * (2 * (k : ℤ) + 1)
          change 16 * (y : ℤ) * (k : ℤ) * rp + ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) * minZ8 ≤
            8 * x * rp * (2 * (k : ℤ) + 1) at h0
          nlinarith only [h0, hdiff]
      · -- Stage 2b: coeff of `y` is `(2*k + e - 2*t)^2 ≥ 0`!
        apply decide_eq_true
        have hid : (8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
            ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) * (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2)) -
            (8 * yLo * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
            ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - yLo) * (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2)) =
            ((y : ℤ) - yLo) * (2 * (k : ℤ) + (e : ℤ) - 2 * (t : ℤ)) ^ 2 := by ring
        have hdiff : 0 ≤ ((y : ℤ) - yLo) * (2 * (k : ℤ) + (e : ℤ) - 2 * (t : ℤ)) ^ 2 :=
          mul_nonneg (by omega) (sq_nonneg _)
        change 8 * yLo * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
          ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - yLo) * (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2) -
          4 * max 1 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ)) ≤
          8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (k : ℤ)
        linarith
    have ht_in_s2 : t ∈ (List.range ((k + e - d - 2) + 1)).filter fun t' => nucsStage2Ok k e d t' :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hS2_ok⟩
    have hcontra := hchk_e (c, r) hcr_in_s1
    have hcontra' := hcontra t ht_in_s2
    have hpair : nucsPairSurvives k e d c r t = true := by
      unfold nucsPairSurvives
      split_ifs with hrlt
      · exact decide_eq_true (hS3 hrlt)
      · rfl
    simp [hpair] at hcontra'

end HybridArithEngine

namespace ReducedNCS

variable {α : Type*} [Fintype α] [DecidableEq α]
private noncomputable local instance (R : ReducedNCS α) : Fintype R.J := Fintype.ofFinite _
variable (R : ReducedNCS α)
include R

private lemma card_B_inter_split (j : R.J) (S : Finset α) :
    (R.A j ∩ S).card + (R.C j ∩ S).card = (R.B j ∩ S).card := by
  have hdisj : Disjoint (R.A j ∩ S) (R.C j ∩ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, C, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxA, hxS⟩ | ⟨⟨hxB, _⟩, hxS⟩)
    · exact ⟨R.A_subset_B j hxA, hxS⟩
    · exact ⟨hxB, hxS⟩
  · rintro ⟨hxB, hxS⟩
    by_cases hxA : x ∈ R.A j
    · exact Or.inl ⟨hxA, hxS⟩
    · exact Or.inr ⟨⟨hxB, hxA⟩, hxS⟩

private lemma card_sub_partition {F A_K : Finset α} (hFK : F ⊆ R.K) (_hAK : A_K ⊆ R.K) :
    (F ∩ A_K).card + (F ∩ (R.K \ A_K)).card = F.card := by
  have hdisj : Disjoint (F ∩ A_K) (F ∩ (R.K \ A_K)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
  · intro hF
    by_cases hxA : x ∈ A_K
    · exact Or.inl ⟨hF, hxA⟩
    · exact Or.inr ⟨hF, hFK hF, hxA⟩

private lemma int_cross_phi_sum_le {A_K R_K : Finset α}
    (hAK : A_K ⊆ R.K) (hRK : R_K ⊆ R.K) (hdisj : Disjoint A_K R_K) (wA wR : ℕ) :
    ∑ j : R.J,
      (((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
       ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
       ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
       ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
       (wA : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ)) +
       (wR : ℤ) * (((R.B j ∩ R_K).card : ℤ) + ((R.C j ∩ R_K).card : ℤ))) ≤
      (A_K.card : ℤ) * (R_K.card : ℤ) * (R.k : ℤ) +
      (wA : ℤ) * (A_K.card : ℤ) * ((R.k : ℤ) + 1) +
      (wR : ℤ) * (R_K.card : ℤ) * ((R.k : ℤ) + 1) := by
  have hnat := R.cross_phi_sum_le hAK hRK hdisj wA wR
  have hint : ((∑ j : R.J, (crossVal (R.B j) A_K R_K + crossVal (R.C j) A_K R_K +
      wA * ((R.B j ∩ A_K).card + (R.C j ∩ A_K).card) +
      wR * ((R.B j ∩ R_K).card + (R.C j ∩ R_K).card)) : ℕ) : ℤ) ≤
      ((A_K.card * R_K.card * R.k + wA * A_K.card * (R.k + 1) + wR * R_K.card * (R.k + 1) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  push_cast at hint
  convert hint using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [crossVal]
  have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
  have hBR : (R.B j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
  have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
  have hCR : (R.C j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
  push_cast [Nat.cast_sub hBA, Nat.cast_sub hBR, Nat.cast_sub hCA, Nat.cast_sub hCR]
  ring

private lemma int_deg_sum_le {S : Finset α} (hSK : S ⊆ R.K) :
    ∑ j : R.J, (((R.B j ∩ S).card : ℤ) + ((R.C j ∩ S).card : ℤ)) ≤ (S.card : ℤ) * ((R.k : ℤ) + 1) := by
  have h := R.int_cross_phi_sum_le hSK (Finset.empty_subset _) (Finset.disjoint_empty_right _) 1 0
  simpa using h

private lemma int_excess_sum_le :
    ∑ j : R.J, (((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (R.k : ℤ)) ≤
      (R.m : ℤ) * ((R.k : ℤ) + 1) - (R.n : ℤ) * (R.k : ℤ) := by
  have hnat := Int.ofNat_le.mpr R.spider_sum_le
  push_cast at hnat
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ∑ j : R.J, (((R.B j).card : ℤ) + ((R.C j).card : ℤ)) - (R.n : ℤ) * (R.k : ℤ) ≤ _
  linarith

private lemma plotkin_d_ge_bound
    (hJ1_le : ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ R.m - R.k) :
    2 * (R.n : ℤ) * (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) -
      ((R.m : ℤ) * ((R.k : ℤ) + 1) - (R.n : ℤ) * (R.k : ℤ)) ≤
      (R.m : ℤ) * ((R.m : ℤ) - 1) * (R.k : ℤ) := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hplot_int : 2 * ∑ j : R.J, (((R.B j).card : ℤ) * ((R.m : ℤ) - ((R.B j).card : ℤ)) +
      ((R.C j).card : ℤ) * ((R.m : ℤ) - ((R.C j).card : ℤ))) ≤
      (R.m : ℤ) * ((R.m : ℤ) - 1) * (R.k : ℤ) := by
    have hnat := Int.ofNat_le.mpr R.plotkin_sum_le
    push_cast [Nat.cast_sub (show 1 ≤ R.m by omega)] at hnat
    have heq : 2 * ∑ j : R.J, (((R.B j).card : ℤ) * ((R.m : ℤ) - ((R.B j).card : ℤ)) +
        ((R.C j).card : ℤ) * ((R.m : ℤ) - ((R.C j).card : ℤ))) =
        2 * ∑ j : R.J, (((R.B j).card : ℤ) * (((R.m - (R.B j).card : ℕ) : ℤ)) +
        ((R.C j).card : ℤ) * (((R.m - (R.C j).card : ℕ) : ℤ))) := by
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hBm : (R.B j).card ≤ R.m := Finset.card_le_card (R.B_subset_K j)
      have hCm : (R.C j).card ≤ R.m := Finset.card_le_card (R.C_subset_K j)
      rw [Nat.cast_sub hBm, Nat.cast_sub hCm]
    rw [heq]; exact hnat
  have hex := R.int_excess_sum_le
  have hterm : ∀ j : R.J, 2 * (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) ≤
      2 * (((R.B j).card : ℤ) * ((R.m : ℤ) - ((R.B j).card : ℤ)) +
           ((R.C j).card : ℤ) * ((R.m : ℤ) - ((R.C j).card : ℤ))) +
      (((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (R.k : ℤ)) := fun j => by
    by_cases hjK2 : R.isK2 j
    · have hAeq := R.card_A_eq_of_isK2 j hjK2
      have hCpos := R.card_C_pos_of_isK2 j hjK2
      have hAC := R.card_A_add_card_C j
      have hBm : (R.B j).card ≤ R.m := Finset.card_le_card (R.B_subset_K j)
      have hBeq : ((R.B j).card : ℤ) = (R.k : ℤ) - 1 + ((R.C j).card : ℤ) := by omega
      have h1 := nucs_plotkin_d_ge_J2_term (k := R.k) (m := R.m) (δ := (R.C j).card)
        (by omega) (by omega) (by omega)
      rw [hBeq]; linarith
    · have hC0 : (R.C j).card = 0 := by rw [R.C_eq_empty_of_not_isK2 j hjK2]; simp
      have hBk := R.k_le_card_B j
      have hBhi := hJ1_le j hjK2
      have hid : ((R.B j).card : ℤ) * ((R.m : ℤ) - ((R.B j).card : ℤ)) -
          (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) =
          (((R.B j).card : ℤ) - (R.k : ℤ)) * ((R.m : ℤ) - (R.k : ℤ) - ((R.B j).card : ℤ)) := by ring
      have hprod : 0 ≤ (((R.B j).card : ℤ) - (R.k : ℤ)) * ((R.m : ℤ) - (R.k : ℤ) - ((R.B j).card : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      rw [hC0]; push_cast; linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change (R.n : ℤ) * (2 * (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ))) ≤ _ at hsum
  linarith

private lemma stage_phi_k_bound {A_K : Finset α} (hAK : A_K ⊆ R.K)
    (W : Finset R.J) (hrk : R.k ≤ (R.K \ A_K).card) {minW : ℤ}
    (hWlb : ∀ j ∈ W,
      let R_K := R.K \ A_K
      let aB : ℤ := (R.B j ∩ A_K).card
      let bB : ℤ := (R.B j ∩ R_K).card
      let aC : ℤ := (R.C j ∩ A_K).card
      let bC : ℤ := (R.C j ∩ R_K).card
      minW ≤ aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB +
             aC * ((R_K.card : ℤ) - bC) + ((A_K.card : ℤ) - aC) * bC + (R.k : ℤ) * (aB + aC)) :
    let a : ℤ := A_K.card
    let r : ℤ := (R.K \ A_K).card
    8 * (W.card : ℤ) * minW + ((R.n : ℤ) - (W.card : ℤ)) *
      min (8 * a * (R.k : ℤ)) (nucsMin8Quad (r + 3 * (R.k : ℤ) - a) ((R.k : ℤ) * (r + (R.k : ℤ))) (R.k : ℤ)) ≤
      8 * a * (R.k : ℤ) * (r + (R.k : ℤ) + 1) := by
  set R_K := R.K \ A_K
  have hsum := R.int_cross_phi_sum_le hAK Finset.sdiff_subset Finset.disjoint_sdiff R.k 0
  let f : R.J → ℤ := fun j =>
    ((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
    ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
    (R.k : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ))
  have hsum' : ∑ j : R.J, f j ≤ (A_K.card : ℤ) * (R_K.card : ℤ) * (R.k : ℤ) + (R.k : ℤ) * (A_K.card : ℤ) * ((R.k : ℤ) + 1) := by
    simpa [f] using hsum
  let Z := Finset.univ \ W
  have hsplit : ∑ j : R.J, f j = ∑ j ∈ W, f j + ∑ j ∈ Z, f j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ W)]
  have hWsum : (W.card : ℤ) * minW ≤ ∑ j ∈ W, f j := by
    calc (W.card : ℤ) * minW = ∑ _j ∈ W, minW := by simp
      _ ≤ ∑ j ∈ W, f j := Finset.sum_le_sum hWlb
  set mZ := min (8 * (A_K.card : ℤ) * (R.k : ℤ))
    (nucsMin8Quad ((R_K.card : ℤ) + 3 * (R.k : ℤ) - (A_K.card : ℤ)) ((R.k : ℤ) * ((R_K.card : ℤ) + (R.k : ℤ))) (R.k : ℤ))
  have hZsum : (Z.card : ℤ) * mZ ≤ 8 * ∑ j ∈ Z, f j := by
    rw [Finset.mul_sum]
    calc (Z.card : ℤ) * mZ = ∑ _j ∈ Z, mZ := by simp
      _ ≤ ∑ j ∈ Z, 8 * f j := Finset.sum_le_sum fun j _ => by
        have hpart : (R.B j ∩ A_K).card + (R.B j ∩ R_K).card = (R.B j).card := R.card_sub_partition (R.B_subset_K j) hAK
        have hBk := R.k_le_card_B j
        have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hlow := nucs_phi_k_lower (a := A_K.card) (r := R_K.card) (k := R.k)
          (a_u := (R.B j ∩ A_K).card) (b_u := (R.B j ∩ R_K).card)
          (Int.natCast_nonneg _) (Int.ofNat_le.mpr hBA) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hBR)
          (by omega) (Int.ofNat_le.mpr hrk)
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
            (R.k : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        dsimp only [f]
        linarith
  have hZcard : (Z.card : ℤ) = (R.n : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = R.n - W.card := by
      simpa [Z, n, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    have h2 : W.card ≤ R.n := by simpa [n] using Finset.card_le_univ W
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  linarith

private lemma stage_psi_k_bound {A_K : Finset α} (hAK : A_K ⊆ R.K)
    (W : Finset R.J) (hrk : R.k ≤ (R.K \ A_K).card)
    (hBge : 4 * (R.k : ℤ) ≤ ((R.K \ A_K).card : ℤ) + 3 * (R.k : ℤ) - (A_K.card : ℤ)) {minW2 : ℤ}
    (hWlb : ∀ j ∈ W,
      let R_K := R.K \ A_K
      let aB : ℤ := (R.B j ∩ A_K).card
      let bB : ℤ := (R.B j ∩ R_K).card
      let aC : ℤ := (R.C j ∩ A_K).card
      let bC : ℤ := (R.C j ∩ R_K).card
      minW2 ≤ 2 * (aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB +
                   aC * ((R_K.card : ℤ) - bC) + ((A_K.card : ℤ) - aC) * bC + (R.k : ℤ) * (aB + aC)) +
              (bB + bC)) :
    let a : ℤ := A_K.card
    let r : ℤ := (R.K \ A_K).card
    4 * (W.card : ℤ) * minW2 + ((R.n : ℤ) - (W.card : ℤ)) * (8 * a * (R.k : ℤ) + 4 * (R.k : ℤ)) ≤
      8 * a * (R.k : ℤ) * (r + (R.k : ℤ) + 1) + 4 * r * ((R.k : ℤ) + 1) := by
  set R_K := R.K \ A_K
  have hphi := R.int_cross_phi_sum_le hAK Finset.sdiff_subset Finset.disjoint_sdiff R.k 0
  have hdeg := R.int_deg_sum_le (S := R_K) Finset.sdiff_subset
  let f : R.J → ℤ := fun j =>
    2 * (((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
         ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
         ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
         ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
         (R.k : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ))) +
    (((R.B j ∩ R_K).card : ℤ) + ((R.C j ∩ R_K).card : ℤ))
  have hsum' : ∑ j : R.J, f j ≤ 2 * (A_K.card : ℤ) * (R.k : ℤ) * ((R_K.card : ℤ) + (R.k : ℤ) + 1) +
      (R_K.card : ℤ) * ((R.k : ℤ) + 1) := by
    have hphi' : ∑ j : R.J,
        (((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
         ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
         ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
         ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
         (R.k : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ))) ≤
        (A_K.card : ℤ) * (R_K.card : ℤ) * (R.k : ℤ) + (R.k : ℤ) * (A_K.card : ℤ) * ((R.k : ℤ) + 1) := by
      simpa using hphi
    have hsplit_sum : ∑ j : R.J, f j =
        2 * ∑ j : R.J,
          (((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
           ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
           ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
           ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
           (R.k : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ))) +
        ∑ j : R.J, (((R.B j ∩ R_K).card : ℤ) + ((R.C j ∩ R_K).card : ℤ)) := by
      dsimp only [f]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_sum]; linarith
  let Z := Finset.univ \ W
  have hsplit : ∑ j : R.J, f j = ∑ j ∈ W, f j + ∑ j ∈ Z, f j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ W)]
  have hWsum : (W.card : ℤ) * minW2 ≤ ∑ j ∈ W, f j := by
    calc (W.card : ℤ) * minW2 = ∑ _j ∈ W, minW2 := by simp
      _ ≤ ∑ j ∈ W, f j := Finset.sum_le_sum hWlb
  have hZsum : (Z.card : ℤ) * (8 * (A_K.card : ℤ) * (R.k : ℤ) + 4 * (R.k : ℤ)) ≤ 4 * ∑ j ∈ Z, f j := by
    rw [Finset.mul_sum]
    calc (Z.card : ℤ) * (8 * (A_K.card : ℤ) * (R.k : ℤ) + 4 * (R.k : ℤ)) =
          ∑ _j ∈ Z, (8 * (A_K.card : ℤ) * (R.k : ℤ) + 4 * (R.k : ℤ)) := by simp
      _ ≤ ∑ j ∈ Z, 4 * f j := Finset.sum_le_sum fun j _ => by
        have hpart : (R.B j ∩ A_K).card + (R.B j ∩ R_K).card = (R.B j).card := R.card_sub_partition (R.B_subset_K j) hAK
        have hBk := R.k_le_card_B j
        have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hlow := nucs_psi_k_Z_lower (a := A_K.card) (r := R_K.card) (k := R.k)
          (a_u := (R.B j ∩ A_K).card) (b_u := (R.B j ∩ R_K).card)
          (Int.natCast_nonneg _) (Int.ofNat_le.mpr hBA) (Int.natCast_nonneg _) (Int.ofNat_le.mpr hBR)
          (by omega) (Int.ofNat_le.mpr hrk) hBge
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
            (R.k : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        have hCRnn : (0 : ℤ) ≤ ((R.C j ∩ R_K).card : ℤ) := Int.natCast_nonneg _
        dsimp only [f]
        linarith
  have hZcard : (Z.card : ℤ) = (R.n : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = R.n - W.card := by
      simpa [Z, n, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    have h2 : W.card ≤ R.n := by simpa [n] using Finset.card_le_univ W
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  linarith

private lemma stage_phi_r_bound {A_K : Finset α} (hAK : A_K ⊆ R.K)
    (W : Finset R.J) {minW : ℤ}
    (hWlb : ∀ j ∈ W,
      let R_K := R.K \ A_K
      let aB : ℤ := (R.B j ∩ A_K).card
      let bB : ℤ := (R.B j ∩ R_K).card
      let aC : ℤ := (R.C j ∩ A_K).card
      let bC : ℤ := (R.C j ∩ R_K).card
      minW ≤ aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB +
             aC * ((R_K.card : ℤ) - bC) + ((A_K.card : ℤ) - aC) * bC + (R_K.card : ℤ) * (aB + aC)) :
    let a : ℤ := A_K.card
    let r : ℤ := (R.K \ A_K).card
    8 * (W.card : ℤ) * minW + ((R.n : ℤ) - (W.card : ℤ)) *
      nucsMin8Quad (2 * (R.k : ℤ) + 2 * r - a) (2 * (R.k : ℤ) * r) r ≤
      8 * a * r * (2 * (R.k : ℤ) + 1) := by
  set R_K := R.K \ A_K
  have hsum := R.int_cross_phi_sum_le hAK Finset.sdiff_subset Finset.disjoint_sdiff R_K.card 0
  let f : R.J → ℤ := fun j =>
    ((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
    ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
    (R_K.card : ℤ) * (((R.B j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ))
  have hsum' : ∑ j : R.J, f j ≤ (A_K.card : ℤ) * (R_K.card : ℤ) * (R.k : ℤ) + (R_K.card : ℤ) * (A_K.card : ℤ) * ((R.k : ℤ) + 1) := by
    simpa [f] using hsum
  let Z := Finset.univ \ W
  have hsplit : ∑ j : R.J, f j = ∑ j ∈ W, f j + ∑ j ∈ Z, f j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ W)]
  have hWsum : (W.card : ℤ) * minW ≤ ∑ j ∈ W, f j := by
    calc (W.card : ℤ) * minW = ∑ _j ∈ W, minW := by simp
      _ ≤ ∑ j ∈ W, f j := Finset.sum_le_sum hWlb
  set mZ := nucsMin8Quad (2 * (R.k : ℤ) + 2 * (R_K.card : ℤ) - (A_K.card : ℤ)) (2 * (R.k : ℤ) * (R_K.card : ℤ)) (R_K.card : ℤ)
  have hZsum : (Z.card : ℤ) * mZ ≤ 8 * ∑ j ∈ Z, f j := by
    rw [Finset.mul_sum]
    calc (Z.card : ℤ) * mZ = ∑ _j ∈ Z, mZ := by simp
      _ ≤ ∑ j ∈ Z, 8 * f j := Finset.sum_le_sum fun j _ => by
        have hpart : (R.B j ∩ A_K).card + (R.B j ∩ R_K).card = (R.B j).card := R.card_sub_partition (R.B_subset_K j) hAK
        have hBk := R.k_le_card_B j
        have hBR : (R.B j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
        have hlow := nucs_phi_r_lower (a := A_K.card) (r := R_K.card) (k := R.k)
          (a_u := (R.B j ∩ A_K).card) (b_u := (R.B j ∩ R_K).card)
          (Int.natCast_nonneg _) (Int.ofNat_le.mpr hBR) (by omega)
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ) +
            (R_K.card : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        dsimp only [f]
        linarith
  have hZcard : (Z.card : ℤ) = (R.n : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = R.n - W.card := by
      simpa [Z, n, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    have h2 : W.card ≤ R.n := by simpa [n] using Finset.card_le_univ W
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  linarith

/-- Universal `μ = 4` Concave-Chord Cross-Distance Wrapper (used for BOTH Stage 2b and Stage 3!). -/
private lemma stage_mu4_concave_bound {A_K : Finset α} (hAK : A_K ⊆ R.K)
    (W : Finset R.J) {D : ℕ} (hJ1_D : ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ D)
    {minW8 : ℤ}
    (hWlb : ∀ j ∈ W,
      let R_K := R.K \ A_K
      let aB : ℤ := (R.B j ∩ A_K).card
      let bB : ℤ := (R.B j ∩ R_K).card
      let aC : ℤ := (R.C j ∩ A_K).card
      let bC : ℤ := (R.C j ∩ R_K).card
      minW8 ≤ 8 * (aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB +
                   aC * ((R_K.card : ℤ) - bC) + ((A_K.card : ℤ) - aC) * bC) +
              4 * (((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (R.k : ℤ))) :
    let a : ℤ := A_K.card
    let r : ℤ := (R.K \ A_K).card
    (W.card : ℤ) * minW8 + ((R.n : ℤ) - (W.card : ℤ)) * (4 * (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) - (a - r) ^ 2) -
      4 * max 1 ((D : ℤ) + (R.k : ℤ) - (R.m : ℤ)) * ((R.m : ℤ) * ((R.k : ℤ) + 1) - (R.n : ℤ) * (R.k : ℤ)) ≤
      8 * a * r * (R.k : ℤ) := by
  set R_K := R.K \ A_K
  have hAR_card : (A_K.card : ℤ) + (R_K.card : ℤ) = (R.m : ℤ) := by
    have h1 : A_K.card + R_K.card = R.m := by
      simpa [R_K, m] using Finset.card_union_of_disjoint Finset.disjoint_sdiff |>.symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset hAK))
    omega
  have hcross := R.int_cross_phi_sum_le hAK Finset.sdiff_subset Finset.disjoint_sdiff 0 0
  let f : R.J → ℤ := fun j =>
    ((R.B j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.B j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.B j ∩ A_K).card : ℤ)) * ((R.B j ∩ R_K).card : ℤ) +
    ((R.C j ∩ A_K).card : ℤ) * ((R_K.card : ℤ) - ((R.C j ∩ R_K).card : ℤ)) +
    ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ R_K).card : ℤ)
  have hcross' : ∑ j : R.J, f j ≤ (A_K.card : ℤ) * (R_K.card : ℤ) * (R.k : ℤ) := by
    simpa [f] using hcross
  let ex : R.J → ℤ := fun j => ((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (R.k : ℤ)
  have hex_nn : ∀ j : R.J, 0 ≤ ex j := fun j => by
    have := R.k_le_card_B j; dsimp only [ex]; omega
  set sl : ℤ := max 1 ((D : ℤ) + (R.k : ℤ) - (R.m : ℤ))
  have hsl1 : 1 ≤ sl := le_max_left 1 _
  have hslD : (D : ℤ) + (R.k : ℤ) - (R.m : ℤ) ≤ sl := le_max_right 1 _
  have hWpt : ∀ j ∈ W, minW8 - 4 * sl * ex j ≤ 8 * f j := fun j hj => by
    have h1 := hWlb j hj
    have h2 : 4 * ex j ≤ 4 * sl * ex j := by
      have := mul_le_mul_of_nonneg_right hsl1 (hex_nn j); linarith
    dsimp only [f, ex] at h1 ⊢; linarith
  let Z := Finset.univ \ W
  have hZpt : ∀ j ∈ Z, 4 * (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) - ((A_K.card : ℤ) - (R_K.card : ℤ)) ^ 2 -
      4 * sl * ex j ≤ 8 * f j := fun j _ => by
    by_cases hjK2 : R.isK2 j
    · have hAeq := R.card_A_eq_of_isK2 j hjK2
      have hCpos := R.card_C_pos_of_isK2 j hjK2
      have hAC := R.card_A_add_card_C j
      have hpartA : (R.A j ∩ A_K).card + (R.A j ∩ R_K).card = (R.A j).card := R.card_sub_partition (R.A_subset_K j) hAK
      have hpartC : (R.C j ∩ A_K).card + (R.C j ∩ R_K).card = (R.C j).card := R.card_sub_partition (R.C_subset_K j) hAK
      have hspA := R.card_B_inter_split j A_K
      have hspR := R.card_B_inter_split j R_K
      have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
      have hBR : (R.B j ∩ R_K).card ≤ R_K.card := Finset.card_le_card Finset.inter_subset_right
      have hk4 := R.k_ge_four
      have h2k := R.two_mul_k_le_m
      have hmu := nucs_J2_mu4_Z (k := R.k) (m := R.m) (a := A_K.card) (r := R_K.card)
        (aA := (R.A j ∩ A_K).card) (bA := (R.A j ∩ R_K).card)
        (aC := (R.C j ∩ A_K).card) (bC := (R.C j ∩ R_K).card)
        (by omega) hAR_card (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
      have haB_eq : ((R.B j ∩ A_K).card : ℤ) = ((R.A j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ) := by omega
      have hbB_eq : ((R.B j ∩ R_K).card : ℤ) = ((R.A j ∩ R_K).card : ℤ) + ((R.C j ∩ R_K).card : ℤ) := by omega
      have hex_eq : ex j = 2 * (((R.C j ∩ A_K).card : ℤ) + ((R.C j ∩ R_K).card : ℤ)) - 1 := by
        dsimp only [ex]; omega
      have h2 : 4 * ex j ≤ 4 * sl * ex j := by
        have := mul_le_mul_of_nonneg_right hsl1 (hex_nn j); linarith
      dsimp only [f]; rw [haB_eq, hbB_eq, hex_eq]; rw [hex_eq] at h2; linarith
    · have hC0 : R.C j = ∅ := R.C_eq_empty_of_not_isK2 j hjK2
      have hpartB : (R.B j ∩ A_K).card + (R.B j ∩ R_K).card = (R.B j).card := R.card_sub_partition (R.B_subset_K j) hAK
      have hBk := R.k_le_card_B j
      have hBD := hJ1_D j hjK2
      set aB : ℤ := ((R.B j ∩ A_K).card : ℤ)
      set bB : ℤ := ((R.B j ∩ R_K).card : ℤ)
      set sB : ℤ := ((R.B j).card : ℤ)
      have hs_eq : aB + bB = sB := by omega
      have hex_eq : ex j = sB - (R.k : ℤ) := by simp [ex, hC0, sB]
      have hf_eq : f j = aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB := by
        simp [f, hC0, aB, bB]
      have hid1 : 8 * (aB * ((R_K.card : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB) =
          4 * sB * ((R.m : ℤ) - sB) - ((A_K.card : ℤ) - (R_K.card : ℤ)) ^ 2 +
          (2 * bB - 2 * aB + (A_K.card : ℤ) - (R_K.card : ℤ)) ^ 2 := by
        rw [← hs_eq, ← hAR_card]; ring
      have hid2 : sB * ((R.m : ℤ) - sB) = (R.k : ℤ) * ((R.m : ℤ) - (R.k : ℤ)) -
          ((D : ℤ) + (R.k : ℤ) - (R.m : ℤ)) * (sB - (R.k : ℤ)) + (sB - (R.k : ℤ)) * ((D : ℤ) - sB) := by ring
      have hsq : 0 ≤ (2 * bB - 2 * aB + (A_K.card : ℤ) - (R_K.card : ℤ)) ^ 2 := sq_nonneg _
      have hprod : 0 ≤ (sB - (R.k : ℤ)) * ((D : ℤ) - sB) := mul_nonneg (by omega) (by omega)
      have hlin : ((D : ℤ) + (R.k : ℤ) - (R.m : ℤ)) * (sB - (R.k : ℤ)) ≤ sl * (sB - (R.k : ℤ)) :=
        mul_le_mul_of_nonneg_right hslD (by omega)
      rw [hf_eq, hex_eq]; linarith
  have hWsum := Finset.sum_le_sum hWpt
  have hZsum := Finset.sum_le_sum hZpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hWsum hZsum
  have hsplit_f : ∑ j : R.J, f j = ∑ j ∈ W, f j + ∑ j ∈ Z, f j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ W)]
  have hsplit_ex : ∑ j : R.J, ex j = ∑ j ∈ W, ex j + ∑ j ∈ Z, ex j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ W)]
  have hex_ub : 4 * sl * ∑ j : R.J, ex j ≤ 4 * sl * ((R.m : ℤ) * ((R.k : ℤ) + 1) - (R.n : ℤ) * (R.k : ℤ)) :=
    mul_le_mul_of_nonneg_left R.int_excess_sum_le (by linarith)
  have hZcard : (Z.card : ℤ) = (R.n : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = R.n - W.card := by
      simpa [Z, n, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    have h2 : W.card ≤ R.n := by simpa [n] using Finset.card_le_univ W
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  have hsplit_ex_mul : 4 * sl * ∑ j : R.J, ex j = 4 * sl * ∑ j ∈ W, ex j + 4 * sl * ∑ j ∈ Z, ex j := by
    rw [hsplit_ex]; ring
  linarith

private lemma false_of_reduced_stage1
    {A_K : Finset α} {W : Finset R.J} {c : ℕ}
    (hAK : A_K ⊆ R.K) (hWcard : W.card = R.k) (hc : c = 0 ∨ c = 1)
    (hk_ac : R.k ≤ A_K.card + c) (hAF_bnd : A_K.card + R.m + 2 + c ≤ 2 * R.n)
    (hWprop : ∀ v ∈ W,
      (R.B v ∩ (R.K \ A_K)).card ≤ c ∨
      (R.isK2 v ∧ (R.A v ∩ (R.K \ A_K)).card ≤ c ∧
        ((c = 0 ∨ (R.A v ∩ (R.K \ A_K)).card = 1) → 1 ≤ (R.C v ∩ A_K).card))) :
    let k := R.k
    let e := R.m - 2 * R.k
    let d := R.m - R.n
    let r := (R.K \ A_K).card
    (k ≤ r → 4 * (k : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) + 4 * (k : ℤ)) ≤
      8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1) + 4 * (r : ℤ) * ((k : ℤ) + 1)) ∧
    (k ≤ r →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) - ((r : ℤ) - (k : ℤ))) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        min (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ))
            (nucsMin8Quad ((r : ℤ) + 3 * (k : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                          ((k : ℤ) * ((r : ℤ) + (k : ℤ))) (k : ℤ)) ≤
      8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1)) ∧
    (r < k →
      8 * (k : ℤ) * (2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        nucsMin8Quad (2 * (k : ℤ) + 2 * (r : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                     (2 * (k : ℤ) * (r : ℤ)) (r : ℤ) ≤
      8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (2 * (k : ℤ) + 1)) := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hnm := R.n_lt_m
  have hplot_basic := R.plotkin_basic.1
  set k := R.k
  set e := R.m - 2 * R.k
  set d := R.m - R.n
  set r := (R.K \ A_K).card
  have ha_eq : A_K.card = 2 * k + e - r := by
    have h1 : A_K.card + r = R.m := by
      simpa [r, m] using Finset.card_union_of_disjoint Finset.disjoint_sdiff |>.symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset hAK))
    omega
  have hcZ : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_⟩
  · -- Stage 1 `ψ_k` (`k ≤ r`, `4*k ≤ k + 2*r - e`):
    intro hrk hBge
    have hBge' : 4 * (R.k : ℤ) ≤ ((R.K \ A_K).card : ℤ) + 3 * (R.k : ℤ) - (A_K.card : ℤ) := by omega
    have h := R.stage_psi_k_bound hAK W hrk hBge'
      (minW2 := 2 * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2))) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hAK
      have hBk := R.k_le_card_B j
      rcases hWprop j hj with hB_le_c | ⟨hjK2, hA_le_c, hC_req⟩
      · have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((r : ℤ) - ((R.C j ∩ (R.K \ A_K)).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ (R.K \ A_K)).card : ℤ) +
            (k : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        set aB : ℤ := ((R.B j ∩ A_K).card : ℤ)
        set bB : ℤ := ((R.B j ∩ (R.K \ A_K)).card : ℤ)
        have hb01 : bB = 0 ∨ bB = 1 := by omega
        have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
        have hB1 : ((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) ≤
            aB * ((r : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB + (k : ℤ) * aB := by
          rcases hb01 with hb0 | hb1
          · rw [hb0]; rcases hcZ with hc0 | hc1
            · rw [hc0]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
            · rw [hc1]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega,
                show (e : ℤ) + 2 ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
          · have hc1 : (c : ℤ) = 1 := by omega
            rw [hb1, hc1, haZ]
            nlinarith only [show (k : ℤ) - 1 ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
        have hRnn : (0 : ℤ) ≤ bB + ((R.C j ∩ (R.K \ A_K)).card : ℤ) := by omega
        dsimp only; linarith
      · have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hCpos := R.card_C_pos_of_isK2 j hjK2
        have hpartA := R.card_sub_partition (R.A_subset_K j) hAK
        have hpartC := R.card_sub_partition (R.C_subset_K j) hAK
        have hspA := R.card_B_inter_split j A_K
        have hspR := R.card_B_inter_split j (R.K \ A_K)
        have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have haB_eq : ((R.B j ∩ A_K).card : ℤ) = ((R.A j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ A_K)).card : ℤ) = ((R.A j ∩ (R.K \ A_K)).card : ℤ) + ((R.C j ∩ (R.K \ A_K)).card : ℤ) := by omega
        have hpsi := nucs_J2_psi_k_W (k := k) (e := e) (a := A_K.card) (r := r) (c := c)
          (aA := (R.A j ∩ A_K).card) (bA := (R.A j ∩ (R.K \ A_K)).card)
          (aC := (R.C j ∩ A_K).card) (bC := (R.C j ∩ (R.K \ A_K)).card)
          (by omega) (Int.natCast_nonneg e) hcZ (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by omega) (by omega) (by omega)
          (fun hor => by have := hC_req (by rcases hor with h0 | h1 <;> [left; right] <;> omega); omega)
        dsimp only; rw [haB_eq, hbB_eq]; exact hpsi)
    have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
    have hnZ : (R.n : ℤ) - (W.card : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    have hWZ : (W.card : ℤ) = (k : ℤ) := by omega
    dsimp only at h; change _ at h; rw [haZ, hnZ, hWZ] at h
    linarith
  · -- Stage 1 `φ_k` (`k ≤ r`):
    intro hrk
    have h := R.stage_phi_k_bound hAK W hrk
      (minW := ((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) - ((r : ℤ) - (k : ℤ))) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hAK
      have hBk := R.k_le_card_B j
      rcases hWprop j hj with hB_le_c | ⟨hjK2, hA_le_c, hC_req⟩
      · have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((r : ℤ) - ((R.C j ∩ (R.K \ A_K)).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ (R.K \ A_K)).card : ℤ) +
            (k : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        set aB : ℤ := ((R.B j ∩ A_K).card : ℤ)
        set bB : ℤ := ((R.B j ∩ (R.K \ A_K)).card : ℤ)
        have hb01 : bB = 0 ∨ bB = 1 := by omega
        have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
        have hB1 : ((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) ≤
            aB * ((r : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB + (k : ℤ) * aB := by
          rcases hb01 with hb0 | hb1
          · rw [hb0]; rcases hcZ with hc0 | hc1
            · rw [hc0]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
            · rw [hc1]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega,
                show (e : ℤ) + 2 ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
          · have hc1 : (c : ℤ) = 1 := by omega
            rw [hb1, hc1, haZ]
            nlinarith only [show (k : ℤ) - 1 ≤ aB by omega, show (k : ℤ) ≤ (r : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega]
        dsimp only; linarith [show (0 : ℤ) ≤ (r : ℤ) - (k : ℤ) by omega]
      · have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hCpos := R.card_C_pos_of_isK2 j hjK2
        have hpartA := R.card_sub_partition (R.A_subset_K j) hAK
        have hpartC := R.card_sub_partition (R.C_subset_K j) hAK
        have hspA := R.card_B_inter_split j A_K
        have hspR := R.card_B_inter_split j (R.K \ A_K)
        have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have haB_eq : ((R.B j ∩ A_K).card : ℤ) = ((R.A j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ A_K)).card : ℤ) = ((R.A j ∩ (R.K \ A_K)).card : ℤ) + ((R.C j ∩ (R.K \ A_K)).card : ℤ) := by omega
        have hphi := nucs_J2_phi_k_W (k := k) (e := e) (a := A_K.card) (r := r) (c := c)
          (aA := (R.A j ∩ A_K).card) (bA := (R.A j ∩ (R.K \ A_K)).card)
          (aC := (R.C j ∩ A_K).card) (bC := (R.C j ∩ (R.K \ A_K)).card)
          (by omega) (Int.natCast_nonneg e) hcZ (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by omega) (by omega) (by omega)
          (fun hor => by have := hC_req (by rcases hor with h0 | h1 <;> [left; right] <;> omega); omega)
        dsimp only; rw [haB_eq, hbB_eq]; exact hphi)
    have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
    have hnZ : (R.n : ℤ) - (W.card : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    have hWZ : (W.card : ℤ) = (k : ℤ) := by omega
    dsimp only at h; rw [haZ, hnZ, hWZ] at h; exact h
  · -- Stage 1 `φ_r` (`r < k`):
    intro hrlt
    have h := R.stage_phi_r_bound hAK W
      (minW := 2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hAK
      have hBk := R.k_le_card_B j
      rcases hWprop j hj with hB_le_c | ⟨hjK2, hA_le_c, hC_req⟩
      · have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hCR : (R.C j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((r : ℤ) - ((R.C j ∩ (R.K \ A_K)).card : ℤ)) +
            ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ (R.K \ A_K)).card : ℤ) +
            (r : ℤ) * ((R.C j ∩ A_K).card : ℤ) :=
          add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        set aB : ℤ := ((R.B j ∩ A_K).card : ℤ)
        set bB : ℤ := ((R.B j ∩ (R.K \ A_K)).card : ℤ)
        have hb01 : bB = 0 ∨ bB = 1 := by omega
        have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
        have hB1 : 2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2) ≤
            aB * ((r : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB + (r : ℤ) * aB := by
          rcases hb01 with hb0 | hb1
          · rw [hb0]; rcases hcZ with hc0 | hc1
            · rw [hc0]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (1 : ℤ) ≤ (r : ℤ) by omega]
            · rw [hc1]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (1 : ℤ) ≤ (r : ℤ) by omega, show (e : ℤ) + 2 ≤ (r : ℤ) by omega]
          · have hc1 : (c : ℤ) = 1 := by omega
            rw [hb1, hc1, haZ]
            nlinarith only [show (k : ℤ) - 1 ≤ aB by omega, show (2 : ℤ) ≤ (r : ℤ) by omega]
        dsimp only; linarith
      · have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hCpos := R.card_C_pos_of_isK2 j hjK2
        have hpartA := R.card_sub_partition (R.A_subset_K j) hAK
        have hpartC := R.card_sub_partition (R.C_subset_K j) hAK
        have hspA := R.card_B_inter_split j A_K
        have hspR := R.card_B_inter_split j (R.K \ A_K)
        have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
        have haB_eq : ((R.B j ∩ A_K).card : ℤ) = ((R.A j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ A_K)).card : ℤ) = ((R.A j ∩ (R.K \ A_K)).card : ℤ) + ((R.C j ∩ (R.K \ A_K)).card : ℤ) := by omega
        have hphi := nucs_J2_phi_r_W (k := k) (e := e) (a := A_K.card) (r := r) (c := c)
          (aA := (R.A j ∩ A_K).card) (bA := (R.A j ∩ (R.K \ A_K)).card)
          (aC := (R.C j ∩ A_K).card) (bC := (R.C j ∩ (R.K \ A_K)).card)
          (by omega) (Int.natCast_nonneg e) hcZ (by omega) (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by omega) (by omega) (by omega)
          (fun hor => by have := hC_req (by rcases hor with h0 | h1 <;> [left; right] <;> omega); omega)
        dsimp only; rw [haB_eq, hbB_eq]; exact hphi)
    have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
    have hnZ : (R.n : ℤ) - (W.card : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    have hWZ : (W.card : ℤ) = (k : ℤ) := by omega
    dsimp only at h; rw [haZ, hnZ, hWZ] at h; exact h

private lemma false_of_reduced_stage2
    {Y : Finset R.J} {X : Finset α}
    (hXK : X ⊆ R.K) (hXk : R.k ≤ X.card) (hXm : X.card < R.m)
    (hJ1_X : ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ X.card)
    (hYprop : ∀ j ∈ Y, (¬R.isK2 j → R.B j ⊆ X) ∧ (R.isK2 j → R.A j ⊆ X ∧ 1 ≤ (R.C j ∩ X).card)) :
    let k := R.k
    let e := R.m - 2 * R.k
    let d := R.m - R.n
    let t := X.card - R.k
    let y := Y.card
    (t ≤ e →
      8 * (y : ℤ) * ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ)) - (((k : ℤ) + (e : ℤ) - (t : ℤ)) - (k : ℤ))) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        min (8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ))
            (nucsMin8Quad (((k : ℤ) + (e : ℤ) - (t : ℤ)) + 3 * (k : ℤ) - ((k : ℤ) + (t : ℤ)))
                          ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ))) (k : ℤ)) ≤
      8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ) + 1)) ∧
    (e < t →
      16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        nucsMin8Quad (2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)))
                     (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) ((k : ℤ) + (e : ℤ) - (t : ℤ)) ≤
      8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1)) ∧
    (8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) * (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2) -
      4 * max 1 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ)) ≤
      8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (k : ℤ)) := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hnm := R.n_lt_m
  set k := R.k
  set e := R.m - 2 * R.k
  set d := R.m - R.n
  set t := X.card - R.k
  set y := Y.card
  have hrp_eq : (R.K \ X).card = k + e - t := by
    have h1 : X.card + (R.K \ X).card = R.m := by
      simpa [m] using Finset.card_union_of_disjoint Finset.disjoint_sdiff |>.symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset hXK))
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Stage 2a (`t ≤ e`, i.e., `r' ≥ k`):
    intro hte
    have hrp_ge : R.k ≤ (R.K \ X).card := by omega
    have h := R.stage_phi_k_bound hXK Y hrp_ge
      (minW := (k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ)) - (((k : ℤ) + (e : ℤ) - (t : ℤ)) - (k : ℤ))) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hXK
      have hBk := R.k_le_card_B j
      by_cases hjK2 : R.isK2 j
      · obtain ⟨hAX, hCX⟩ := (hYprop j hj).2 hjK2
        have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hpartA := R.card_sub_partition (R.A_subset_K j) hXK
        have hspA := R.card_B_inter_split j X
        have hspR := R.card_B_inter_split j (R.K \ X)
        have hBA : (R.B j ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ X)).card ≤ (R.K \ X).card := Finset.card_le_card Finset.inter_subset_right
        have hAX_card : (R.A j ∩ X).card = k - 1 := by rw [Finset.inter_eq_left.mpr hAX]; exact hAeq
        have hAR_card : (R.A j ∩ (R.K \ X)).card = 0 := by omega
        have haB_eq : ((R.B j ∩ X).card : ℤ) = (k : ℤ) - 1 + ((R.C j ∩ X).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ X)).card : ℤ) = ((R.C j ∩ (R.K \ X)).card : ℤ) := by omega
        have hwood := (nucs_J2_woodall_Y (k := k) (e := e) (a := X.card) (r := (R.K \ X).card)
          (aC := (R.C j ∩ X).card) (bC := (R.C j ∩ (R.K \ X)).card)
          (by omega) (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega)).1 (by omega)
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; rw [haB_eq, hbB_eq]; rw [hrpZ] at hwood ⊢; exact hwood
      · have hBX := (hYprop j hj).1 hjK2
        have hC0 : R.C j = ∅ := R.C_eq_empty_of_not_isK2 j hjK2
        have hBX_card : (R.B j ∩ X).card = (R.B j).card := by rw [Finset.inter_eq_left.mpr hBX]
        have hBR0 : (R.B j ∩ (R.K \ X)).card = 0 := by omega
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; simp only [hC0, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, hBX_card, hBR0,
          sub_zero, mul_zero, add_zero, zero_mul]
        rw [hrpZ]
        nlinarith only [show (k : ℤ) ≤ ((R.B j).card : ℤ) by omega, show (k : ℤ) ≤ (k : ℤ) + (e : ℤ) - (t : ℤ) by omega, show (4 : ℤ) ≤ (k : ℤ) by omega])
    have hxZ : (X.card : ℤ) = (k : ℤ) + (t : ℤ) := by omega
    have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
    have hnZ : (R.n : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    dsimp only at h; rw [hxZ, hrpZ, hnZ] at h; exact h
  · -- Stage 2a (`e < t`, i.e., `r' < k`):
    intro het
    have h := R.stage_phi_r_bound hXK Y (minW := 2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hXK
      have hBk := R.k_le_card_B j
      by_cases hjK2 : R.isK2 j
      · obtain ⟨hAX, hCX⟩ := (hYprop j hj).2 hjK2
        have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hpartA := R.card_sub_partition (R.A_subset_K j) hXK
        have hspA := R.card_B_inter_split j X
        have hspR := R.card_B_inter_split j (R.K \ X)
        have hBA : (R.B j ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ X)).card ≤ (R.K \ X).card := Finset.card_le_card Finset.inter_subset_right
        have hAX_card : (R.A j ∩ X).card = k - 1 := by rw [Finset.inter_eq_left.mpr hAX]; exact hAeq
        have hAR_card : (R.A j ∩ (R.K \ X)).card = 0 := by omega
        have haB_eq : ((R.B j ∩ X).card : ℤ) = (k : ℤ) - 1 + ((R.C j ∩ X).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ X)).card : ℤ) = ((R.C j ∩ (R.K \ X)).card : ℤ) := by omega
        have hwood := (nucs_J2_woodall_Y (k := k) (e := e) (a := X.card) (r := (R.K \ X).card)
          (aC := (R.C j ∩ X).card) (bC := (R.C j ∩ (R.K \ X)).card)
          (by omega) (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega)).2.1 (by omega)
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; rw [haB_eq, hbB_eq]; rw [hrpZ] at hwood ⊢; exact hwood
      · have hBX := (hYprop j hj).1 hjK2
        have hC0 : R.C j = ∅ := R.C_eq_empty_of_not_isK2 j hjK2
        have hBX_card : (R.B j ∩ X).card = (R.B j).card := by rw [Finset.inter_eq_left.mpr hBX]
        have hBR0 : (R.B j ∩ (R.K \ X)).card = 0 := by omega
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; simp only [hC0, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, hBX_card, hBR0,
          sub_zero, mul_zero, add_zero, zero_mul]
        rw [hrpZ]
        nlinarith only [show (k : ℤ) ≤ ((R.B j).card : ℤ) by omega, show (1 : ℤ) ≤ (k : ℤ) + (e : ℤ) - (t : ℤ) by omega])
    have hxZ : (X.card : ℤ) = (k : ℤ) + (t : ℤ) := by omega
    have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
    have hnZ : (R.n : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    dsimp only at h; rw [hxZ, hrpZ, hnZ] at h; linarith
  · -- Stage 2b (`μ = 4` concave-chord on `(X, K \ X)` with `D = X.card`):
    have h := R.stage_mu4_concave_bound hXK Y hJ1_X
      (minW8 := 8 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) (fun j hj => by
      have hpartB := R.card_sub_partition (R.B_subset_K j) hXK
      have hBk := R.k_le_card_B j
      by_cases hjK2 : R.isK2 j
      · obtain ⟨hAX, hCX⟩ := (hYprop j hj).2 hjK2
        have hAeq := R.card_A_eq_of_isK2 j hjK2
        have hAC := R.card_A_add_card_C j
        have hpartA := R.card_sub_partition (R.A_subset_K j) hXK
        have hpartC := R.card_sub_partition (R.C_subset_K j) hXK
        have hspA := R.card_B_inter_split j X
        have hspR := R.card_B_inter_split j (R.K \ X)
        have hBA : (R.B j ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
        have hBR : (R.B j ∩ (R.K \ X)).card ≤ (R.K \ X).card := Finset.card_le_card Finset.inter_subset_right
        have hAX_card : (R.A j ∩ X).card = k - 1 := by rw [Finset.inter_eq_left.mpr hAX]; exact hAeq
        have hAR_card : (R.A j ∩ (R.K \ X)).card = 0 := by omega
        have haB_eq : ((R.B j ∩ X).card : ℤ) = (k : ℤ) - 1 + ((R.C j ∩ X).card : ℤ) := by omega
        have hbB_eq : ((R.B j ∩ (R.K \ X)).card : ℤ) = ((R.C j ∩ (R.K \ X)).card : ℤ) := by omega
        have hex_eq : ((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (k : ℤ) =
            2 * (((R.C j ∩ X).card : ℤ) + ((R.C j ∩ (R.K \ X)).card : ℤ)) - 1 := by omega
        have hwood := (nucs_J2_woodall_Y (k := k) (e := e) (a := X.card) (r := (R.K \ X).card)
          (aC := (R.C j ∩ X).card) (bC := (R.C j ∩ (R.K \ X)).card)
          (by omega) (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) (by omega)
          (Int.natCast_nonneg _) (by omega)).2.2
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; rw [haB_eq, hbB_eq, hex_eq]; rw [hrpZ] at hwood ⊢; exact hwood
      · have hBX := (hYprop j hj).1 hjK2
        have hC0 : R.C j = ∅ := R.C_eq_empty_of_not_isK2 j hjK2
        have hBX_card : (R.B j ∩ X).card = (R.B j).card := by rw [Finset.inter_eq_left.mpr hBX]
        have hBR0 : (R.B j ∩ (R.K \ X)).card = 0 := by omega
        have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
        dsimp only; simp only [hC0, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, hBX_card, hBR0,
          sub_zero, mul_zero, add_zero, zero_mul]
        rw [hrpZ]
        nlinarith only [show (k : ℤ) ≤ ((R.B j).card : ℤ) by omega, show (1 : ℤ) ≤ (k : ℤ) + (e : ℤ) - (t : ℤ) by omega])
    have hxZ : (X.card : ℤ) = (k : ℤ) + (t : ℤ) := by omega
    have hrpZ : ((R.K \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by omega
    have hmZ : (R.m : ℤ) = 2 * (k : ℤ) + (e : ℤ) := by omega
    have hnZ : (R.n : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    dsimp only at h; rw [hxZ, hrpZ, hmZ, hnZ] at h
    have hid1 : (k : ℤ) + (t : ℤ) + (k : ℤ) - (2 * (k : ℤ) + (e : ℤ)) = (t : ℤ) - (e : ℤ) := by ring
    have hid2 : (2 * (k : ℤ) + (e : ℤ)) * ((k : ℤ) + 1) - (2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) * (k : ℤ) =
        (k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ) := by ring
    have hid3 : 4 * (k : ℤ) * (2 * (k : ℤ) + (e : ℤ) - (k : ℤ)) - ((k : ℤ) + (t : ℤ) - ((k : ℤ) + (e : ℤ) - (t : ℤ))) ^ 2 =
        4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2 := by ring
    rw [hid1, hid2, hid3] at h; linarith

private lemma false_of_reduced_stage3
    {A_K : Finset α} {W : Finset R.J} {c : ℕ} {X : Finset α}
    (hAK : A_K ⊆ R.K) (hWcard : W.card = R.k) (hc : c = 0 ∨ c = 1)
    (hk_ac : R.k ≤ A_K.card + c) (hAF_bnd : A_K.card + R.m + 2 + c ≤ 2 * R.n)
    (hWprop : ∀ v ∈ W,
      (R.B v ∩ (R.K \ A_K)).card ≤ c ∨
      (R.isK2 v ∧ (R.A v ∩ (R.K \ A_K)).card ≤ c ∧
        ((c = 0 ∨ (R.A v ∩ (R.K \ A_K)).card = 1) → 1 ≤ (R.C v ∩ A_K).card)))
    (hXk : R.k ≤ X.card) (hJ1_X : ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ X.card)
    (hrlt : (R.K \ A_K).card < R.k) :
    let k := R.k
    let e := R.m - 2 * R.k
    let d := R.m - R.n
    let r := (R.K \ A_K).card
    let t := X.card - R.k
    8 * (k : ℤ) * ((k : ℤ) * (r : ℤ) - (c : ℤ) * (2 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2) -
      4 * max 1 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ)) ≤
      8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (k : ℤ) := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hnm := R.n_lt_m
  have hplot_basic := R.plotkin_basic.1
  set k := R.k
  set e := R.m - 2 * R.k
  set d := R.m - R.n
  set r := (R.K \ A_K).card
  set t := X.card - R.k
  have ha_eq : A_K.card = 2 * k + e - r := by
    have h1 : A_K.card + r = R.m := by
      simpa [r, m] using Finset.card_union_of_disjoint Finset.disjoint_sdiff |>.symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset hAK))
    omega
  have hcZ : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  have h := R.stage_mu4_concave_bound hAK W hJ1_X
    (minW8 := 8 * ((k : ℤ) * (r : ℤ) - (c : ℤ) * (2 * (r : ℤ) - (e : ℤ) - 2))) (fun j hj => by
    have hpartB := R.card_sub_partition (R.B_subset_K j) hAK
    have hBk := R.k_le_card_B j
    rcases hWprop j hj with hB_le_c | ⟨hjK2, hA_le_c, hC_req⟩
    · have hCA : (R.C j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
      have hCR : (R.C j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
      have hCnn : 0 ≤ ((R.C j ∩ A_K).card : ℤ) * ((r : ℤ) - ((R.C j ∩ (R.K \ A_K)).card : ℤ)) +
          ((A_K.card : ℤ) - ((R.C j ∩ A_K).card : ℤ)) * ((R.C j ∩ (R.K \ A_K)).card : ℤ) :=
        add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega)) (mul_nonneg (by omega) (Int.natCast_nonneg _))
      have hex_nn : 0 ≤ ((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (k : ℤ) := by omega
      set aB : ℤ := ((R.B j ∩ A_K).card : ℤ)
      set bB : ℤ := ((R.B j ∩ (R.K \ A_K)).card : ℤ)
      have hb01 : bB = 0 ∨ bB = 1 := by omega
      have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
      have hB1 : (k : ℤ) * (r : ℤ) - (c : ℤ) * (2 * (r : ℤ) - (e : ℤ) - 2) ≤
          aB * ((r : ℤ) - bB) + ((A_K.card : ℤ) - aB) * bB := by
        rcases hb01 with hb0 | hb1
        · rw [hb0]; rcases hcZ with hc0 | hc1
          · rw [hc0]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (1 : ℤ) ≤ (r : ℤ) by omega]
          · rw [hc1]; nlinarith only [show (k : ℤ) ≤ aB by omega, show (1 : ℤ) ≤ (r : ℤ) by omega, show (e : ℤ) + 2 ≤ (r : ℤ) by omega]
        · have hc1 : (c : ℤ) = 1 := by omega
          rw [hb1, hc1, haZ]
          nlinarith only [show (k : ℤ) - 1 ≤ aB by omega, show (2 : ℤ) ≤ (r : ℤ) by omega]
      dsimp only; linarith
    · have hAeq := R.card_A_eq_of_isK2 j hjK2
      have hCpos := R.card_C_pos_of_isK2 j hjK2
      have hAC := R.card_A_add_card_C j
      have hpartA := R.card_sub_partition (R.A_subset_K j) hAK
      have hpartC := R.card_sub_partition (R.C_subset_K j) hAK
      have hspA := R.card_B_inter_split j A_K
      have hspR := R.card_B_inter_split j (R.K \ A_K)
      have hBA : (R.B j ∩ A_K).card ≤ A_K.card := Finset.card_le_card Finset.inter_subset_right
      have hBR : (R.B j ∩ (R.K \ A_K)).card ≤ r := Finset.card_le_card Finset.inter_subset_right
      have haB_eq : ((R.B j ∩ A_K).card : ℤ) = ((R.A j ∩ A_K).card : ℤ) + ((R.C j ∩ A_K).card : ℤ) := by omega
      have hbB_eq : ((R.B j ∩ (R.K \ A_K)).card : ℤ) = ((R.A j ∩ (R.K \ A_K)).card : ℤ) + ((R.C j ∩ (R.K \ A_K)).card : ℤ) := by omega
      have hex_eq : ((R.B j).card : ℤ) + ((R.C j).card : ℤ) - (k : ℤ) =
          2 * (((R.C j ∩ A_K).card : ℤ) + ((R.C j ∩ (R.K \ A_K)).card : ℤ)) - 1 := by omega
      have hmu := nucs_J2_mu4_W (k := k) (e := e) (a := A_K.card) (r := r) (c := c)
        (aA := (R.A j ∩ A_K).card) (bA := (R.A j ∩ (R.K \ A_K)).card)
        (aC := (R.C j ∩ A_K).card) (bC := (R.C j ∩ (R.K \ A_K)).card)
        (by omega) (Int.natCast_nonneg e) hcZ (by omega) (by omega) (by omega) (by omega) (by omega)
        (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by omega) (by omega) (by omega)
        (fun hor => by have := hC_req (by rcases hor with h0 | h1 <;> [left; right] <;> omega); omega)
      dsimp only; rw [haB_eq, hbB_eq, hex_eq]; exact hmu)
  have haZ : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by omega
  have hmZ : (R.m : ℤ) = 2 * (k : ℤ) + (e : ℤ) := by omega
  have hnZ : (R.n : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
  have hxZ : (X.card : ℤ) = (k : ℤ) + (t : ℤ) := by omega
  have hWZ : (W.card : ℤ) = (k : ℤ) := by omega
  dsimp only at h; rw [haZ, hmZ, hnZ, hxZ, hWZ] at h
  have hid1 : (k : ℤ) + (t : ℤ) + (k : ℤ) - (2 * (k : ℤ) + (e : ℤ)) = (t : ℤ) - (e : ℤ) := by ring
  have hid2 : (2 * (k : ℤ) + (e : ℤ)) * ((k : ℤ) + 1) - (2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) * (k : ℤ) =
      (k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ) := by ring
  have hid3 : 4 * (k : ℤ) * (2 * (k : ℤ) + (e : ℤ) - (k : ℤ)) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ) - (r : ℤ)) ^ 2 =
      8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2 := by ring
  have hid4 : (2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
  rw [hid1, hid2, hid3, hid4] at h; linarith

/-- **COMPLETE REDUCTION CONTRADICTION (`ReducedNCS.false_of_reduced`)**:
NO vertex-minimal reduced non-traceable nested clique-star graph `R` can exist! -/
private lemma false_of_reduced : False := by
  have hk4 := R.k_ge_four
  have h2k := R.two_mul_k_le_m
  have hnm := R.n_lt_m
  have hplot_basic := R.plotkin_basic.1
  obtain ⟨A_K, W, c, hAK, hWcard, hc, hk_ac, hAF_bnd, hWprop⟩ := R.hybridLF_oneSwap
  obtain ⟨Y, X, hXK, hY1, hYn, hXk, hXn2, hXm, hWood, hJ1_X, hYprop⟩ := R.woodall_extraction
  set k := R.k
  set e := R.m - 2 * R.k
  set d := R.m - R.n
  set r := (R.K \ A_K).card
  set t := X.card - R.k
  set y := Y.card
  have ha_eq : A_K.card = 2 * k + e - r := by
    have h1 : A_K.card + r = R.m := by
      simpa [r, m] using Finset.card_union_of_disjoint Finset.disjoint_sdiff |>.symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset hAK))
    omega
  obtain ⟨hPsi_1A, hPhi_1k, hPhi_1r⟩ := R.false_of_reduced_stage1 hAK hWcard hc hk_ac hAF_bnd hWprop
  obtain ⟨hPhi_2a_ge, hPhi_2a_lt, hMu4_2b⟩ := R.false_of_reduced_stage2 hXK hXk hXm hJ1_X hYprop
  refine nucs_arith_false (k := k) (e := e) (d := d) (r := r) (c := c) (t := t) (y := y)
    hk4 hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hY1 (by omega) (by omega) ?_ hPsi_1A hPhi_1k hPhi_1r hPhi_2a_ge hPhi_2a_lt hMu4_2b
    (fun hrlt => R.false_of_reduced_stage3 hAK hWcard hc hk_ac hAF_bnd hWprop hXk hJ1_X hrlt)
  intro hdk
  have hJ1_mk : ∀ j : R.J, ¬R.isK2 j → (R.B j).card ≤ R.m - R.k := fun j hj =>
    le_trans (hJ1_X j hj) (by omega)
  have h := R.plotkin_d_ge_bound hJ1_mk
  have hmZ : (R.m : ℤ) = 2 * (k : ℤ) + (e : ℤ) := by omega
  have hnZ : (R.n : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
  rw [hmZ, hnZ] at h
  convert h using 1; ring

end ReducedNCS

end ReducedForm

@[expose] public section

/-! ### Section 9: Master Headline Theorems — Complete All-`κ` Non-Uniform Chordal Clique-Star Resolution -/

/-- **COMPLETE ALL-`κ` NESTED CLIQUE-STAR RESOLUTION OF WOWII CONJECTURE 199
(`nestedCliqueStar_wow199_complete`)**:
For **every** vertex connectivity `κ(G) ≥ 1`, every finite connected nontrivial graph `G` admitting
a clique `K` whose complementary components are cliques with nested neighborhoods in `K`, and
satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, has a Hamiltonian path!

Strictly generalizes both `split_wow199_complete` (`WOW199.SplitComplete`) and
`uniformCliqueStar_wow199_complete` (`WOW199.BipartiteAndChordal`), allowing arbitrary clique
component sizes `|D_j| ≥ 1` and arbitrary non-uniform nested attachments `B_j ⊇ A_j ⊇ ...`. -/
theorem nestedCliqueStar_wow199_complete
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hNCS : IsNestedCliqueStar G K) :
    HasHamiltonianPath G := by
  suffices h : ∀ (N : ℕ) {β : Type _} [Fintype β] [DecidableEq β] [Nontrivial β]
      (H : SimpleGraph β) (K' : Finset β),
      Fintype.card β = N → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      IsNestedCliqueStar H K' → HasHamiltonianPath H from
    h (Fintype.card α) G K rfl hconn hκ hNCS
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro β _ _ _ H K' hcard hconn' hκ' hNCS'
    classical
    -- Step 1: Close `κ(H) ≤ 3` using the unconditional `κ = 1, 2, 3` theorems!
    by_cases hk3 : vertexConnectivity H ≤ 3
    · by_cases hk1 : vertexConnectivity H ≤ 1
      · exact largestInducedTreeSize_le_three_traceable H hconn' (by omega)
      · by_cases hk2 : vertexConnectivity H ≤ 2
        · by_cases hclaw : IsClawFree H
          · exact clawFree_p5Free_hasHamiltonianPath H (by omega) hclaw
              (isP5Free_of_tree_le_four (by omega))
          · unfold IsClawFree at hclaw
            push Not at hclaw
            obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
            exact inducedClaw_traceable H (by omega) (by omega)
              ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
        · exact largestInducedTreeSize_le_five_traceable H (by omega) (by omega)
    have hk4 : 4 ≤ vertexConnectivity H := by omega
    have htree : largestInducedTreeSize H ≤ vertexConnectivity H + 2 := by omega
    -- Step 2: Close `c(H - K') ≤ 1` directly (`nucs_traceable_of_card_comp_le_one`)!
    let Hc := H.induce ((K' : Set β)ᶜ)
    let _ : Fintype Hc.ConnectedComponent := Fintype.ofFinite _
    by_cases hsep : Fintype.card Hc.ConnectedComponent ≤ 1
    · exact nucs_traceable_of_card_comp_le_one hconn' hNCS'.1 hNCS'.2.1 hsep
    have hsep2 : 2 ≤ Fintype.card Hc.ConnectedComponent := by omega
    -- Helper: deleting a single vertex `w : β` leaves `Fintype.card β - 1 ≥ 2` vertices!
    have hcard_ge3 : 3 ≤ Fintype.card β := by
      have hne_c : 1 < Fintype.card Hc.ConnectedComponent := by omega
      obtain ⟨c1, c2, hc12⟩ := Fintype.exists_pair_of_one_lt_card hne_c
      obtain ⟨u1, hu1⟩ := c1.exists_rep
      obtain ⟨u2, hu2⟩ := c2.exists_rep
      have hu12 : u1.1 ≠ u2.1 := fun h => hc12 (by rw [← hu1, ← hu2]; congr 1; exact Subtype.ext h)
      -- Connected graph with `≥ 2` components outside `K'` must have `K'.Nonempty`!
      have hKne : K'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨p⟩ := hconn' u1.1 u2.1
        have hp_compl : ∀ v ∈ p.support, v ∈ (K' : Set β)ᶜ := fun v _ => by simp [hemp]
        have hreach : Hc.Reachable u1 u2 := ⟨p.induce ((K' : Set β)ᶜ) hp_compl⟩
        exact hc12 (by rw [← hu1, ← hu2]; exact SimpleGraph.ConnectedComponent.eq.mpr hreach)
      obtain ⟨x0, hx0K⟩ := hKne
      have hsub : ({x0, u1.1, u2.1} : Finset β) ⊆ Finset.univ := Finset.subset_univ _
      have h1 : x0 ≠ u1.1 := fun h => u1.2 (h ▸ hx0K)
      have h2 : x0 ≠ u2.1 := fun h => u2.2 (h ▸ hx0K)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair hu12, Finset.card_univ] at hle
      omega
    have hdel_card : ∀ w : β, Fintype.card ↥(({w}ᶜ : Set β)) = Fintype.card β - 1 := fun w => by
      rw [Fintype.card_of_subtype (Finset.univ.erase w) (fun z => by simp),
        Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    -- Step 3: If any component of `H - K'` has size `≥ 3`, apply `chordalStar_K2_reduction_step` + IH!
    by_cases hbig : ∃ c : Hc.ConnectedComponent,
        3 ≤ (Finset.univ.filter (fun v : β => ∃ hv : v ∉ K', Hc.connectedComponentMk ⟨v, hv⟩ = c)).card
    · obtain ⟨c, hc⟩ := hbig
      obtain ⟨w, _, hconnS, hκS, htreeS, hNCSS, hlift⟩ :=
        chordalStar_K2_reduction_step H hconn' K' hNCS' hsep2 c hc
      have hNT_S : Nontrivial ↥(({w}ᶜ : Set β)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [hdel_card w]; omega)
      exact hlift (ih (Fintype.card ↥(({w}ᶜ : Set β))) (by rw [hdel_card w]; omega)
        (H.induce ({w}ᶜ : Set β)) (Finset.univ.filter (fun v => v.1 ∈ K')) rfl
        hconnS (by omega) hNCSS)
    push Not at hbig
    -- Step 4: If any `K₂`-component `{u, v}` (`N_K(v) ⊆ N_K(u)`) has `κ(H) ≤ |N_K(v)|`, apply `chordalStar_caseA_collapse` + IH!
    by_cases hcaseA : ∃ (c : Hc.ConnectedComponent) (u v : β),
        u ≠ v ∧
        Finset.univ.filter (fun z : β => ∃ hz : z ∉ K', Hc.connectedComponentMk ⟨z, hz⟩ = c) = {u, v} ∧
        (∀ x ∈ K', H.Adj x v → H.Adj x u) ∧
        vertexConnectivity H ≤ (K'.filter (H.Adj v)).card
    · obtain ⟨c, u, v, huv, hDc, hsub, hAv⟩ := hcaseA
      obtain ⟨hconnS, hκS, htreeS, hNCSS, hlift⟩ :=
        chordalStar_caseA_collapse H hconn' K' hNCS' hsep2 c huv hDc hsub hAv
      have hNT_S : Nontrivial ↥(({u}ᶜ : Set β)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [hdel_card u]; omega)
      exact hlift (ih (Fintype.card ↥(({u}ᶜ : Set β))) (by rw [hdel_card u]; omega)
        (H.induce ({u}ᶜ : Set β)) (Finset.univ.filter (fun z => z.1 ∈ K')) rfl
        hconnS (by omega) hNCSS)
    push Not at hcaseA
    -- Step 5: Otherwise `H` is a vertex-minimal `ReducedNCS`, contradicting `ReducedNCS.false_of_reduced`!
    by_contra hnoHam
    let R : ReducedNCS β := {
      G := H
      K := K'
      hNT := ‹Nontrivial β›
      hconn := hconn'
      hNCS := hNCS'
      hk_ge := hk4
      htree := htree
      hsize2 := fun c => by have := hbig c; dsimp only [Hc] at this; omega
      hstrictK2 := fun c u v huv hDc hsub => hcaseA c u v huv hDc hsub
      hsep := by simpa [Nat.card_eq_fintype_card] using hsep2
      hnoHam := hnoHam
      hmin := fun S KS hS2 hSlt hSconn hSκ hSNCS => by
        have hScard : Fintype.card ↥(S : Set β) = S.card :=
          Fintype.card_of_subtype S (fun _ => Finset.mem_coe)
        have hNT_S : Nontrivial ↥(S : Set β) :=
          Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact ih S.card (by omega) (H.induce (S : Set β)) KS hScard hSconn hSκ hSNCS
    }
    exact R.false_of_reduced

/-- **COMPLETE ALL-`κ` `C₄`-FREE CLIQUE-STAR RESOLUTION OF WOWII CONJECTURE 199
(`c4FreeCliqueStar_wow199_complete`)**:
Every finite connected nontrivial `C₄`-free graph `G` with a clique `K` whose complementary
components are cliques, and satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
has a Hamiltonian path! -/
theorem c4FreeCliqueStar_wow199_complete
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α)
    (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    (hc4 : IsC4Free G) :
    HasHamiltonianPath G :=
  nestedCliqueStar_wow199_complete G hconn hκ K
    (isNestedCliqueStar_of_isC4Free hKclique hcomp_clique hc4)

/-- **COMPLETE ALL-`κ` CHORDAL CLIQUE-STAR RESOLUTION OF WOWII CONJECTURE 199
(`chordalCliqueStar_wow199_complete`)**:
Every finite connected nontrivial chordal graph `G` with a clique `K` whose complementary
components are cliques, and satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
has a Hamiltonian path! -/
theorem chordalCliqueStar_wow199_complete
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α)
    (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    (hch : IsChordal G) :
    HasHamiltonianPath G :=
  nestedCliqueStar_wow199_complete G hconn hκ K
    (isNestedCliqueStar_of_isChordal hKclique hcomp_clique hch)

end

end WOW199
