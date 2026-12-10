/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.SplitComplete

/-!
# All-`κ` Non-Split Resolutions: Bipartite Graphs, Clique-Separator Quotients, and Uniform Clique-Star Chordal Graphs

This module proves two complete all-`κ` (`κ(G) ≥ 1`) non-split resolutions of Written on the
Wall II Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G → HasHamiltonianPath G`),
together with universal clique-separator quotient and heredity theorems valid for all general graphs:

1. **All-`κ` Bipartite Resolution (`bipartite_wow199_hamiltonian`, `bipartite_wow199_complete`)**:
   Every finite connected bipartite graph `G = (A, B)` (`|V| > 1`) with `tree(G) - 2 ≤ κ(G)` has
   a Hamiltonian path (and is Hamiltonian whenever `|A| = |B| ≥ 2`).
   Proof: Universal Toughness forces `|A| - 1 ≤ |B| ≤ |A| + 1`; shortest chordless even paths
   forbid disjoint neighborhoods inside `A`; non-adjacency in `A` tightens the Plotkin
   symmetric-difference bound to `≤ k - 1`, forcing `min(|A|, |B|) < 2k`; and Bondy–Chvátal
   bipartite closure (`bipartite_chvatal_hamiltonian`) finishes both the balanced (`|A| = |B|`)
   and unbalanced (`|B| = |A| + 1`, via apex padding) regimes.

2. **Universal Clique-Separator Quotient, Heredity, & Uniform Clique-Star Chordal Resolution
   (`cliqueSeparator_quotient_traceable`, `cliqueSeparator_piece_wow199`,
   `uniformCliqueStar_wow199_complete`)**:
   For **any** finite connected WOWII #199 graph `G` and **any** clique separator `K`:
   - Contracting each connected component of `G - K` to a single vertex produces a connected
     split graph `cliqueQuotGraph G K` with `tree ≤ tree(G)` and `κ ≥ κ(G)`, which is therefore
     **always traceable** by `split_wow199_complete`.
   - Every piece `G[K ∪ D]` (for a component `D` of `G - K`) inherits `tree ≤ tree(G)` and
     `κ ≥ κ(G)` (hence WOWII #199).
   - Expanding each component vertex of a quotient Hamiltonian path immediately proves WOWII #199
     for **all** uniform clique-star chordal graphs (every component of `G - K` is a clique with
     uniform neighborhood in `K`) across all `κ(G) ≥ 1`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: All-`κ` Bipartite Resolution -/

/-- `G` is bipartite with bipartition `(A, B)`: disjoint independent sets covering `Finset.univ`. -/
def IsBipartitePartition {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (A B : Finset α) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧
    G.IsIndepSet (A : Set α) ∧ G.IsIndepSet (B : Set α)

section Bipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma IsBipartitePartition.symm {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) : IsBipartitePartition G B A :=
  ⟨hB.1.symm, by rw [Finset.union_comm]; exact hB.2.1, hB.2.2.2, hB.2.2.1⟩

private lemma IsBipartitePartition.mem_A_or_B {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (v : α) : v ∈ A ∨ v ∈ B := by
  have : v ∈ A ∪ B := by rw [hB.2.1]; exact Finset.mem_univ v
  exact Finset.mem_union.mp this

private lemma IsBipartitePartition.adj_mem_B {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) {x y : α} (hx : x ∈ A) (hadj : G.Adj x y) : y ∈ B := by
  rcases hB.mem_A_or_B y with hyA | hyB
  · exact (hB.2.2.1 hx hyA (G.ne_of_adj hadj) hadj).elim
  · exact hyB

private lemma IsBipartitePartition.adj_mem_A {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) {x y : α} (hx : x ∈ B) (hadj : G.Adj x y) : y ∈ A :=
  hB.symm.adj_mem_B hx hadj

private lemma bipartite_deg_le_tree {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {x : α} (_hx : x ∈ A) :
    open scoped Classical in (B.filter (G.Adj x)).card ≤ k + 1 := by
  classical
  set N := B.filter (G.Adj x)
  have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
  have hT : (G.induce ((insert x N : Finset α) : Set α)).IsTree := by
    have hdisj : Disjoint N {x} := Finset.disjoint_singleton_right.mpr hxN
    have h1 := isTree_induce_union_leaves (isTree_induce_singleton G x)
      (Finset.mem_singleton_self x) hdisj
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun v _ w hw _ => Finset.mem_singleton.mp hw)
      (hB.2.2.2.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
    rwa [Finset.singleton_union] at h1
  have hcard : (insert x N).card ≤ largestInducedTreeSize G := card_le_largestInducedTreeSize hT
  rw [Finset.card_insert_of_notMem hxN] at hcard
  omega

private lemma bipartite_kappa_le_deg {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hA2 : 2 ≤ A.card) {x : α} (hx : x ∈ A) :
    open scoped Classical in vertexConnectivity G ≤ (B.filter (G.Adj x)).card := by
  classical
  set S := B.filter (G.Adj x)
  by_contra hlt
  have hlt' : S.card < vertexConnectivity G := by omega
  have hconnS : (G.induce ((S : Set α)ᶜ)).Connected :=
    connected_induce_compl_of_card_lt_vertexConnectivity hlt'
  have hxnotS : x ∉ S := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
  obtain ⟨y, hyA, hyx⟩ : ∃ y ∈ A, y ≠ x := by
    have hne : (A.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
  have hynotS : y ∉ S := fun h =>
    Finset.disjoint_left.mp hB.1 hyA (Finset.mem_filter.mp h).1
  have hreach := hconnS.preconnected ⟨x, hxnotS⟩ ⟨y, hynotS⟩
  obtain ⟨w⟩ := hreach
  cases w with
  | nil => exact hyx rfl
  | @cons _ z _ hxz _ =>
    have hzB : z.1 ∈ B := hB.adj_mem_B hx hxz
    exact z.2 (Finset.mem_filter.mpr ⟨hzB, hxz⟩)

private lemma bipartite_part_balance [Nontrivial α] {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    B.card ≤ A.card + 1 := by
  classical
  have hut := (universal_toughness G hconn hκ A).1
  let H := G.induce ((A : Set α)ᶜ)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hB_compl : ∀ b ∈ B, b ∉ A := fun b hb hA => Finset.disjoint_left.mp hB.1 hA hb
  let f : B → H.ConnectedComponent := fun b => H.connectedComponentMk ⟨b.1, hB_compl b.1 b.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hreach : H.Reachable ⟨b₁, hB_compl b₁ hb₁⟩ ⟨b₂, hB_compl b₂ hb₂⟩ :=
      SimpleGraph.ConnectedComponent.exact heq
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => exact Subtype.ext rfl
    | @cons _ z _ hbz _ =>
      have hzB : z.1 ∈ B := by
        rcases hB.mem_A_or_B z.1 with hzA | hzB
        · exact (z.2 hzA).elim
        · exact hzB
      exact (hB.2.2.2 hb₁ hzB (G.ne_of_adj hbz) hbz).elim
  have hcardB : Fintype.card B ≤ Fintype.card H.ConnectedComponent :=
    Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe] at hcardB
  change Nat.card H.ConnectedComponent ≤ A.card + 1 at hut
  rw [Nat.card_eq_fintype_card] at hut
  omega

omit [Fintype α] [DecidableEq α] in
private lemma bip_isChain_take {R : α → α → Prop} :
    ∀ {L : List α} (n : ℕ), L.IsChain R → (L.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [_], _ + 1, _ => by simp
  | a :: b :: t, n + 1, h => by
    cases n with
    | zero => exact List.IsChain.singleton a
    | succ m =>
      have hab := (List.isChain_cons_cons.mp h).1
      have htail := bip_isChain_take (m + 1) (List.isChain_cons_cons.mp h).2
      exact List.isChain_cons_cons.mpr ⟨hab, htail⟩

omit [Fintype α] [DecidableEq α] in
private lemma bip_isChain_drop {R : α → α → Prop} :
    ∀ {L : List α} (n : ℕ), L.IsChain R → (L.drop n).IsChain R
  | L, 0, h => h
  | [], _ + 1, _ => List.IsChain.nil
  | _ :: t, n + 1, h => by
    cases t with
    | nil => simp
    | cons b t' => exact bip_isChain_drop n (List.isChain_cons_cons.mp h).2

omit [Fintype α] [DecidableEq α] in
private lemma bip_isChain_getElem_succ {R : α → α → Prop} {L : List α} (h : L.IsChain R)
    (i : ℕ) (hi : i + 1 < L.length) : R (L[i]'(by omega)) L[i + 1] :=
  List.isChain_iff_getElem.mp h i hi

omit [Fintype α] in
private lemma bip_not_nodup_indices :
    ∀ {L : List α}, ¬L.Nodup →
      ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j]
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    by_cases hat : a ∈ t
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hat
      exact ⟨0, j + 1, by simp, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, rfl⟩
    · have ht : ¬t.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hat, hnd⟩)
      obtain ⟨i, j, hi, hj, hij, heq⟩ := bip_not_nodup_indices ht
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, heq⟩

omit [Fintype α] [DecidableEq α] in
private lemma walk_isChain_support {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v), p.support.IsChain G.Adj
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
      refine ⟨hb ▸ hadj, hp ▸ walk_isChain_support p'⟩

omit [Fintype α] in
/-- Minimum-length `G.Adj`-chain between `x` and `y` in a connected graph. -/
private lemma exists_shortest_chain_xy {G : SimpleGraph α} (hconn : G.Connected) (x y : α) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ L.head hL = x ∧ L.getLast hL = y ∧
      (∀ (L' : List α) (hL' : L' ≠ []),
        L'.IsChain G.Adj → L'.head hL' = x → L'.getLast hL' = y → L.length ≤ L'.length) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬G.Adj L[i] L[j]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (L : List α) (hL : L ≠ []), L.length = n ∧ L.IsChain G.Adj ∧ L.head hL = x ∧ L.getLast hL = y
  have hEx : ∃ n, Good n := by
    obtain ⟨p⟩ := hconn.preconnected x y
    exact ⟨p.support.length, p.support, p.support_ne_nil, rfl, walk_isChain_support p,
      p.head_support, p.getLast_support⟩
  let n₀ := Nat.find hEx
  obtain ⟨L, hL, hlen, hch, hhead, hlast⟩ := Nat.find_spec hEx
  have hmin : ∀ m < n₀, ¬Good m := fun m hm => Nat.find_min hEx hm
  have hmin_all : ∀ (L' : List α) (hL' : L' ≠ []),
      L'.IsChain G.Adj → L'.head hL' = x → L'.getLast hL' = y → L.length ≤ L'.length := by
    intro L' hL' hch' hh' hl'
    rw [hlen]
    exact Nat.find_min' hEx ⟨L', hL', rfl, hch', hh', hl'⟩
  have hsplice : ∀ (k j : ℕ) (hk : 0 < k) (hkj : k ≤ j) (hj : j < L.length),
      G.Adj (L[k - 1]'(by omega)) (L[j]'hj) →
      Good ((L.take k ++ L.drop j).length) := by
    intro k j hk hkj hj hadj
    let L1 := L.take k
    let L2 := L.drop j
    have hL1len : L1.length = k := by simp [L1, List.length_take]; omega
    have hL2len : L2.length = L.length - j := List.length_drop
    have hL1ne : L1 ≠ [] := by intro h; simp [h] at hL1len; omega
    have hL2ne : L2 ≠ [] := by intro h; simp [h] at hL2len; omega
    have hL12ne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne L2
    have hL1last : L1.getLast hL1ne = L[k - 1]'(by omega) := by
      rw [List.getLast_eq_getElem hL1ne]; simp only [hL1len, L1, List.getElem_take]
    have hL2head : L2.head hL2ne = L[j]'hj := by
      rw [List.head_eq_getElem_zero hL2ne]; simp only [L2, List.getElem_drop, Nat.add_zero]
    have hch12 : (L1 ++ L2).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨bip_isChain_take k hch, bip_isChain_drop j hch, fun a ha b hb => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hL1ne] at ha
      rw [Option.mem_def, List.head?_eq_some_head hL2ne] at hb
      rw [← Option.some.inj ha, ← Option.some.inj hb, hL1last, hL2head]
      exact hadj
    have hhead12 : (L1 ++ L2).head hL12ne = x := by
      rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero hL1ne, ← hhead,
        List.head_eq_getElem_zero hL]
      simp [L1]
    have hlast12 : (L1 ++ L2).getLast hL12ne = y := by
      have h1 : (L1 ++ L2).getLast hL12ne = L2.getLast hL2ne := by simp [hL2ne]
      rw [h1, List.getLast_eq_getElem hL2ne, ← hlast, List.getLast_eq_getElem hL]
      simp only [hL2len, L2, List.getElem_drop]; congr 1; omega
    exact ⟨L1 ++ L2, hL12ne, rfl, hch12, hhead12, hlast12⟩
  have hnd : L.Nodup := by
    by_contra hnot
    obtain ⟨i, j, hi, hj, hij, heq⟩ := bip_not_nodup_indices hnot
    cases i with
    | zero =>
      let L' := L.drop j
      have hL'len : L'.length = L.length - j := List.length_drop
      have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
      have hL'head : L'.head hL'ne = x := by
        rw [List.head_eq_getElem_zero hL'ne, ← hhead, List.head_eq_getElem_zero hL]
        simp only [L', List.getElem_drop, Nat.add_zero]; exact heq.symm
      have hL'last : L'.getLast hL'ne = y := by
        rw [List.getLast_eq_getElem hL'ne, ← hlast, List.getLast_eq_getElem hL]
        simp only [L', List.getElem_drop, List.length_drop]; congr 1; omega
      exact hmin L'.length (by omega) ⟨L', hL'ne, rfl, bip_isChain_drop j hch, hL'head, hL'last⟩
    | succ i' =>
      have hadj : G.Adj (L[i']'(by omega)) (L[j]'hj) := by
        rw [← heq]; exact bip_isChain_getElem_succ hch i' hi
      have hgood := hsplice (i' + 1) j (by omega) (by omega) hj hadj
      have hlt : (L.take (i' + 1) ++ L.drop j).length < n₀ := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      exact hmin _ hlt hgood
  have hnc : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬G.Adj L[i] L[j] := by
    intro i j hi hj hij hadj
    have hgood := hsplice (i + 1) j (by omega) (by omega) hj hadj
    have hlt : (L.take (i + 1) ++ L.drop j).length < n₀ := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    exact hmin _ hlt hgood
  exact ⟨L, hL, hnd, hch, hhead, hlast, hmin_all, hnc⟩

/-- Shortest path in a connected bipartite graph shows every two vertices in `A` share a neighbor
in `B` whenever `2 ≤ k` and every `z ∈ A` has degree `≥ k`. -/
private lemma bipartite_inter_nonempty {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    {k : ℕ} (_hk2 : 2 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hdegA : open scoped Classical in ∀ z ∈ A, k ≤ (B.filter (G.Adj z)).card)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    open scoped Classical in ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj y))).Nonempty := by
  classical
  by_contra hdisj_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj_empty
  have hdisj_xy : Disjoint (B.filter (G.Adj x)) (B.filter (G.Adj y)) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hdisj_empty
  obtain ⟨L, hLne, hnd, hch, hhead, hlast, hminL, hnc⟩ := exists_shortest_chain_xy hconn x y
  have hL0 : L[0]'(List.length_pos_of_ne_nil hLne) = x := by
    rw [← List.head_eq_getElem_zero hLne]; exact hhead
  have hLlast : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hLne; omega) = y := by
    rw [← List.getLast_eq_getElem hLne]; exact hlast
  have hparity : ∀ (i : ℕ) (hi : i < L.length),
      (i % 2 = 0 → L[i] ∈ A) ∧ (i % 2 = 1 → L[i] ∈ B) := by
    intro i
    induction i with
    | zero =>
      intro hi; refine ⟨fun _ => hL0 ▸ hx, fun h => by omega⟩
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hadj := bip_isChain_getElem_succ hch i hi
      constructor
      · intro hev
        exact hB.adj_mem_A (hprev.2 (by omega)) hadj
      · intro hodd
        exact hB.adj_mem_B (hprev.1 (by omega)) hadj
  have hlen_odd : L.length % 2 = 1 := by
    have hpos := List.length_pos_of_ne_nil hLne
    by_contra hne
    have hyB : y ∈ B := hLlast ▸ (hparity (L.length - 1) (by omega)).2 (by omega)
    exact Finset.disjoint_left.mp hB.1 hy hyB
  have hlen5 : 5 ≤ L.length := by
    have hpos := List.length_pos_of_ne_nil hLne
    by_contra hlt
    have hcases : L.length = 1 ∨ L.length = 3 := by omega
    rcases hcases with h1 | h3
    · have : x = y := by rw [← hL0, ← hLlast]; congr 1; omega
      exact hxy this
    · have h1B : L[1]'(by omega) ∈ B := (hparity 1 (by omega)).2 (by omega)
      have h01 : G.Adj x (L[1]'(by omega)) := by
        rw [← hL0]; exact bip_isChain_getElem_succ hch 0 (by omega)
      have h12 : G.Adj (L[1]'(by omega)) y := by
        have := bip_isChain_getElem_succ hch 1 (by omega)
        rwa [show (L[2]'(by omega)) = y by rw [← hLlast]; congr 1; omega] at this
      have hmem : L[1]'(by omega) ∈ (B.filter (G.Adj x)) ∩ (B.filter (G.Adj y)) :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨h1B, h01⟩,
          Finset.mem_filter.mpr ⟨h1B, h12.symm⟩⟩
      exact Finset.disjoint_left.mp hdisj_xy
        (Finset.mem_inter.mp hmem).1 (Finset.mem_inter.mp hmem).2
  set r := (L.length - 1) / 2
  have hlen_eq : L.length = 2 * r + 1 := by omega
  have hr2 : 2 ≤ r := by omega
  set w₁ := L[2]'(by omega)
  set w₂ := L[2 * r - 2]'(by omega)
  have hw₁A : w₁ ∈ A := (hparity 2 (by omega)).1 (by omega)
  have hx_no_far : ∀ u ∈ B.filter (G.Adj x), ∀ (j : ℕ) (hj : j < L.length),
      4 ≤ j → ¬G.Adj u L[j] := by
    intro u hu j hj hj4 hadj
    let L' := x :: u :: L.drop j
    have hdrop_ne : L.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    have hL'ne : L' ≠ [] := List.cons_ne_nil _ _
    have hch' : L'.IsChain G.Adj := by
      refine List.isChain_cons_cons.mpr ⟨(Finset.mem_filter.mp hu).2, ?_⟩
      cases hdj : L.drop j with
      | nil => exact (hdrop_ne hdj).elim
      | cons a t =>
        have ha : a = L[j]'hj := by
          have := congrArg List.head? hdj
          simp [List.head?_drop, List.getElem?_eq_getElem hj] at this
          exact this.symm
        rw [List.isChain_cons_cons]
        refine ⟨ha ▸ hadj, ?_⟩
        rw [← hdj]; exact bip_isChain_drop j hch
    have hlast' : L'.getLast hL'ne = y := by
      have h1 : L'.getLast hL'ne = (L.drop j).getLast hdrop_ne := by simp [L', hdrop_ne]
      rw [h1, List.getLast_eq_getElem hdrop_ne, ← hlast, List.getLast_eq_getElem hLne]
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have hge := hminL L' hL'ne hch' rfl hlast'
    have hlen' : L'.length = 2 + (L.length - j) := by simp [L', List.length_drop]; omega
    omega
  have hy_no_far : ∀ v ∈ B.filter (G.Adj y), ∀ (j : ℕ) (hj : j < L.length),
      j + 4 ≤ 2 * r → ¬G.Adj v L[j] := by
    intro v hv j hj hj4 hadj
    let L' := L.take (j + 1) ++ [v, y]
    have htake_ne : L.take (j + 1) ≠ [] := by
      intro h
      rcases List.take_eq_nil_iff.mp h with h0 | hnil
      · omega
      · exact hLne hnil
    have hL'ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
    have hch' : L'.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨bip_isChain_take (j + 1) hch,
        List.isChain_cons_cons.mpr ⟨(Finset.mem_filter.mp hv).2.symm, List.IsChain.singleton y⟩,
        fun a ha b hb => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast htake_ne] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      have hal : (L.take (j + 1)).getLast htake_ne = L[j]'hj := by
        rw [List.getLast_eq_getElem htake_ne]
        have htl : (L.take (j + 1)).length = j + 1 := by simp [List.length_take]; omega
        simp only [htl, List.getElem_take, Nat.add_sub_cancel]
      rw [← Option.some.inj ha, ← hb, hal]
      exact hadj.symm
    have hhead' : L'.head hL'ne = x := by
      rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero htake_ne, ← hL0]
      simp
    have hlast' : L'.getLast hL'ne = y := by simp [L']
    have hge := hminL L' hL'ne hch' hhead' hlast'
    have hlen' : L'.length = j + 3 := by simp [L', List.length_take]; omega
    omega
  let Px := (B.filter (G.Adj x)) \ (B.filter (G.Adj w₁))
  let Py := (B.filter (G.Adj y)) \ (B.filter (G.Adj w₂))
  have hLtree : (G.induce ((L.toFinset : Finset α) : Set α)).IsTree :=
    isTree_induce_of_chordless_chain L hLne hnd hch hnc
  have hPx_disj_L : Disjoint Px L.toFinset := by
    rw [Finset.disjoint_left]
    intro u hu huL
    have huB : u ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
    have hux : G.Adj x u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    have hunw1 : ¬G.Adj w₁ u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huB, h⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp huL)
    by_cases hj0 : j = 0
    · subst hj0; exact G.loopless.irrefl _ (hL0 ▸ hux)
    · by_cases hj1 : j = 1
      · subst hj1
        exact hunw1 (bip_isChain_getElem_succ hch 1 (by omega)).symm
      · exact hnc 0 j (by omega) hj (by omega) (hL0.symm ▸ hux)
  have hPx_uniq : ∀ u ∈ Px, ∀ w ∈ L.toFinset, G.Adj u w → w = x := by
    intro u hu w hw huw
    have huBx : u ∈ B.filter (G.Adj x) := (Finset.mem_sdiff.mp hu).1
    have huB : u ∈ B := (Finset.mem_filter.mp huBx).1
    have hunw1 : ¬G.Adj w₁ u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huB, h⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
    have hjeven : j % 2 = 0 := by
      by_contra hodd
      exact hB.2.2.2 huB ((hparity j hj).2 (by omega)) (G.ne_of_adj huw) huw
    by_cases hj0 : j = 0
    · subst hj0; exact hL0
    · by_cases hj2 : j = 2
      · subst hj2; exact (hunw1 huw.symm).elim
      · exact (hx_no_far u huBx j hj (by omega) huw).elim
  have hT1a : (G.induce ((L.toFinset ∪ Px : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hLtree (List.mem_toFinset.mpr (hL0 ▸ List.getElem_mem _))
      hPx_disj_L (fun u hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2)
      hPx_uniq (hB.2.2.2.mono (by intro u hu; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1))
  have hPy_disj : Disjoint Py (L.toFinset ∪ Px) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, (hdisj_xy.mono Finset.sdiff_subset Finset.sdiff_subset).symm⟩
    rw [Finset.disjoint_left]
    intro v hv hvL
    have hvBy : v ∈ B.filter (G.Adj y) := (Finset.mem_sdiff.mp hv).1
    have hvB : v ∈ B := (Finset.mem_filter.mp hvBy).1
    have hvy : G.Adj y v := (Finset.mem_filter.mp hvBy).2
    have hvnw2 : ¬G.Adj w₂ v := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvB, h⟩)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvL)
    by_cases hjlast : j = 2 * r
    · subst hjlast
      exact G.loopless.irrefl _ ((show L[2 * r]'(by omega) = y by rw [← hLlast]; congr 1; omega) ▸ hvy)
    · by_cases hjprev : j = 2 * r - 1
      · subst hjprev
        have hstep := bip_isChain_getElem_succ hch (2 * r - 2) (by omega)
        have hstep' : G.Adj w₂ (L[2 * r - 1]'(by omega)) := by
          convert hstep using 2; omega
        exact hvnw2 hstep'
      · exact hnc j (2 * r) hj (by omega) (by omega)
          ((show L[2 * r]'(by omega) = y by rw [← hLlast]; congr 1; omega).symm ▸ hvy.symm)
  have hPy_uniq : ∀ v ∈ Py, ∀ w ∈ L.toFinset ∪ Px, G.Adj v w → w = y := by
    intro v hv w hw hvw
    have hvBy : v ∈ B.filter (G.Adj y) := (Finset.mem_sdiff.mp hv).1
    have hvB : v ∈ B := (Finset.mem_filter.mp hvBy).1
    have hvnw2 : ¬G.Adj w₂ v := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvB, h⟩)
    rcases Finset.mem_union.mp hw with hwL | hwPx
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwL)
      have hjeven : j % 2 = 0 := by
        by_contra hodd
        exact hB.2.2.2 hvB ((hparity j hj).2 (by omega)) (G.ne_of_adj hvw) hvw
      by_cases hjlast : j = 2 * r
      · subst hjlast; rw [← hLlast]; congr 1; omega
      · by_cases hjprev2 : j = 2 * r - 2
        · subst hjprev2; exact (hvnw2 hvw.symm).elim
        · exact (hy_no_far v hvBy j hj (by omega) hvw).elim
    · have hwB : w ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwPx).1).1
      exact (hB.2.2.2 hvB hwB (G.ne_of_adj hvw) hvw).elim
  have hT1 : (G.induce ((L.toFinset ∪ Px ∪ Py : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hT1a
      (Finset.mem_union_left _ (List.mem_toFinset.mpr (hLlast ▸ List.getElem_mem _)))
      hPy_disj (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2)
      hPy_uniq (hB.2.2.2.mono (by intro v hv; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1))
  have hT1_card : (2 * r + 1) + Px.card + Py.card ≤ k + 2 := by
    have hle := card_le_largestInducedTreeSize hT1
    rw [Finset.card_union_of_disjoint hPy_disj.symm,
      Finset.card_union_of_disjoint hPx_disj_L.symm,
      List.toFinset_card_of_nodup hnd, hlen_eq] at hle
    omega
  have hPx_split : Px.card + ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))).card =
      (B.filter (G.Adj x)).card := Finset.card_sdiff_add_card_inter _ _
  have hPy_split : Py.card + ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))).card =
      (B.filter (G.Adj y)).card := Finset.card_sdiff_add_card_inter _ _
  have hdx : k ≤ (B.filter (G.Adj x)).card := hdegA x hx
  have hdy : k ≤ (B.filter (G.Adj y)).card := hdegA y hy
  by_cases hr2eq : r = 2
  · have hw_eq : w₂ = w₁ := by dsimp only [w₁, w₂]; congr 1; omega
    have hdisj_int : Disjoint ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁)))
        ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))) :=
      hdisj_xy.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))) ∪
        ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))) ⊆ B.filter (G.Adj w₁) := by
      rw [hw_eq]
      exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hsum_int : ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))).card +
        ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))).card ≤ k + 1 := by
      calc _ = (((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))) ∪
              ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂)))).card :=
            (Finset.card_union_of_disjoint hdisj_int).symm
        _ ≤ (B.filter (G.Adj w₁)).card := Finset.card_le_card hsub
        _ ≤ k + 1 := bipartite_deg_le_tree hB htree hw₁A
    omega
  · have hr3 : 3 ≤ r := by omega
    let L' := (L.drop 2).take (2 * r - 3)
    have hL'len : L'.length = 2 * r - 3 := by
      simp [L', List.length_take, List.length_drop, hlen_eq]; omega
    have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
    have hL'get : ∀ (i : ℕ) (hi : i < L'.length), L'[i] = L[i + 2]'(by omega) := by
      intro i hi
      simp only [L', List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hL'nd : L'.Nodup :=
      (hnd.sublist (List.drop_sublist 2 L)).sublist (List.take_sublist (2 * r - 3) _)
    have hL'ch : L'.IsChain G.Adj := bip_isChain_take (2 * r - 3) (bip_isChain_drop 2 hch)
    have hL'nc : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length),
        i + 1 < j → ¬G.Adj L'[i] L'[j] := by
      intro i j hi hj hij
      rw [hL'get i hi, hL'get j hj]
      exact hnc (i + 2) (j + 2) (by omega) (by omega) (by omega)
    have hL'tree : (G.induce ((L'.toFinset : Finset α) : Set α)).IsTree :=
      isTree_induce_of_chordless_chain L' hL'ne hL'nd hL'ch hL'nc
    have hw1_mem_L' : w₁ ∈ L'.toFinset := by
      rw [List.mem_toFinset]
      have h0 : L'[0]'(by omega) = w₁ := by rw [hL'get 0 (by omega)]
      exact h0 ▸ List.getElem_mem _
    have hw2_mem_L' : w₂ ∈ L'.toFinset := by
      rw [List.mem_toFinset]
      have hl : L'[2 * r - 4]'(by omega) = w₂ := by
        rw [hL'get (2 * r - 4) (by omega)]; dsimp only [w₂]; congr 1; omega
      exact hl ▸ List.getElem_mem _
    let S₁ := ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))).erase (L[1]'(by omega))
    let S₂ := ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))).erase (L[2 * r - 1]'(by omega))
    have hS1_disj : Disjoint S₁ L'.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu huL'
      have huBx : u ∈ B.filter (G.Adj x) :=
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp huL')
      rw [hL'get j hj] at huBx
      exact hnc 0 (j + 2) (by omega) (by omega) (by omega)
        (hL0.symm ▸ (Finset.mem_filter.mp huBx).2)
    have hS1_uniq : ∀ u ∈ S₁, ∀ w ∈ L'.toFinset, G.Adj u w → w = w₁ := by
      intro u hu w hw huw
      have huBx : u ∈ B.filter (G.Adj x) :=
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).1
      have huB : u ∈ B := (Finset.mem_filter.mp huBx).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
      rw [hL'get j hj] at huw ⊢
      have hjeven : (j + 2) % 2 = 0 := by
        by_contra hodd
        exact hB.2.2.2 huB ((hparity (j + 2) (by omega)).2 (by omega)) (G.ne_of_adj huw) huw
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · exact (hx_no_far u huBx (j + 2) (by omega) (by omega) huw).elim
    have hT2a : (G.induce ((L'.toFinset ∪ S₁ : Finset α) : Set α)).IsTree :=
      isTree_induce_union_leaves hL'tree hw1_mem_L' hS1_disj
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).2).2)
        hS1_uniq
        (hB.2.2.2.mono (by intro u hu; exact (Finset.mem_filter.mp
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).1).1))
    have hS2_disj : Disjoint S₂ (L'.toFinset ∪ S₁) := by
      rw [Finset.disjoint_union_right]
      refine ⟨?_, (hdisj_xy.mono (Finset.Subset.trans (Finset.erase_subset _ _) Finset.inter_subset_left)
        (Finset.Subset.trans (Finset.erase_subset _ _) Finset.inter_subset_left)).symm⟩
      rw [Finset.disjoint_left]
      intro v hv hvL'
      have hvBy : v ∈ B.filter (G.Adj y) :=
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvL')
      rw [hL'get j hj] at hvBy
      exact hnc (j + 2) (2 * r) (by omega) (by omega) (by omega)
        ((show L[2 * r]'(by omega) = y by rw [← hLlast]; congr 1; omega).symm ▸
          (Finset.mem_filter.mp hvBy).2.symm)
    have hS2_uniq : ∀ v ∈ S₂, ∀ w ∈ L'.toFinset ∪ S₁, G.Adj v w → w = w₂ := by
      intro v hv w hw hvw
      have hvBy : v ∈ B.filter (G.Adj y) :=
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).1
      have hvB : v ∈ B := (Finset.mem_filter.mp hvBy).1
      rcases Finset.mem_union.mp hw with hwL' | hwS1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwL')
        rw [hL'get j hj] at hvw ⊢
        have hjeven : (j + 2) % 2 = 0 := by
          by_contra hodd
          exact hB.2.2.2 hvB ((hparity (j + 2) (by omega)).2 (by omega)) (G.ne_of_adj hvw) hvw
        by_cases hjend : j = 2 * r - 4
        · subst hjend; dsimp only [w₂]; congr 1; omega
        · exact (hy_no_far v hvBy (j + 2) (by omega) (by omega) hvw).elim
      · have hwB : w ∈ B :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hwS1)).1).1
        exact (hB.2.2.2 hvB hwB (G.ne_of_adj hvw) hvw).elim
    have hT2 : (G.induce ((L'.toFinset ∪ S₁ ∪ S₂ : Finset α) : Set α)).IsTree :=
      isTree_induce_union_leaves hT2a (Finset.mem_union_left _ hw2_mem_L') hS2_disj
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2).2)
        hS2_uniq
        (hB.2.2.2.mono (by intro v hv; exact (Finset.mem_filter.mp
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).1).1))
    have hT2_card : (2 * r - 3) + S₁.card + S₂.card ≤ k + 2 := by
      have hle := card_le_largestInducedTreeSize hT2
      rw [Finset.card_union_of_disjoint hS2_disj.symm,
        Finset.card_union_of_disjoint hS1_disj.symm,
        List.toFinset_card_of_nodup hL'nd, hL'len] at hle
      omega
    have hS1_card : ((B.filter (G.Adj x)) ∩ (B.filter (G.Adj w₁))).card - 1 ≤ S₁.card :=
      Finset.pred_card_le_card_erase
    have hS2_card : ((B.filter (G.Adj y)) ∩ (B.filter (G.Adj w₂))).card - 1 ≤ S₂.card :=
      Finset.pred_card_le_card_erase
    omega

/-- For any two distinct vertices `x, y ∈ A` in a bipartite WOWII #199 graph (`k ≥ 2`), their
symmetric difference in `B` has size `≤ k - 1`. -/
private lemma bipartite_symmDiff_le {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    {k : ℕ} (hk2 : 2 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hdegA : open scoped Classical in ∀ z ∈ A, k ≤ (B.filter (G.Adj z)).card)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    open scoped Classical in
    ((B.filter (G.Adj x)) \ (B.filter (G.Adj y))).card +
      ((B.filter (G.Adj y)) \ (B.filter (G.Adj x))).card ≤ k - 1 := by
  classical
  obtain ⟨b₀, hb₀⟩ := bipartite_inter_nonempty hB hconn hk2 htree hdegA hx hy hxy
  have hb₀x : G.Adj x b₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₀).1).2
  have hb₀y : G.Adj y b₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₀).2).2
  have hb₀B : b₀ ∈ B := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₀).1).1
  have hxb₀ : x ≠ b₀ := G.ne_of_adj hb₀x
  have hyb₀ : y ≠ b₀ := G.ne_of_adj hb₀y
  have hnxy : ¬G.Adj x y := fun h => hB.2.2.1 hx hy hxy h
  let L3 : List α := [x, b₀, y]
  have hL3nd : L3.Nodup := by simp [L3, hxy, hxb₀, hyb₀.symm]
  have hL3ch : L3.IsChain G.Adj := by simp [L3, hb₀x, hb₀y.symm]
  have hL3nc : ∀ (i j : ℕ) (hi : i < L3.length) (hj : j < L3.length),
      i + 1 < j → ¬G.Adj L3[i] L3[j] := by
    intro i j hi hj hij
    have hi0 : i = 0 := by simp [L3] at hi hj; omega
    have hj2 : j = 2 := by simp [L3] at hi hj; omega
    subst hi0; subst hj2; exact hnxy
  have hT0 : (G.induce ((L3.toFinset : Finset α) : Set α)).IsTree :=
    isTree_induce_of_chordless_chain L3 (by simp [L3]) hL3nd hL3ch hL3nc
  set Sx := (B.filter (G.Adj x)) \ (B.filter (G.Adj y))
  set Sy := (B.filter (G.Adj y)) \ (B.filter (G.Adj x))
  have hSx_disj : Disjoint Sx L3.toFinset := by
    rw [Finset.disjoint_left]
    intro u hu huL
    have huBx := (Finset.mem_sdiff.mp hu).1
    have huB : u ∈ B := (Finset.mem_filter.mp huBx).1
    have huny : ¬G.Adj y u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huB, h⟩)
    rw [List.mem_toFinset] at huL
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at huL
    rcases huL with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hB.1 hx huB
    · exact huny hb₀y
    · exact Finset.disjoint_left.mp hB.1 hy huB
  have hSx_uniq : ∀ u ∈ Sx, ∀ w ∈ L3.toFinset, G.Adj u w → w = x := by
    intro u hu w hw huw
    have huB : u ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
    have huny : ¬G.Adj y u := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huB, h⟩)
    rw [List.mem_toFinset] at hw
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact (hB.2.2.2 huB hb₀B (G.ne_of_adj huw) huw).elim
    · exact (huny huw.symm).elim
  have hT1 : (G.induce ((L3.toFinset ∪ Sx : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hT0 (by simp [L3]) hSx_disj
      (fun u hu => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2) hSx_uniq
      (hB.2.2.2.mono (by intro u hu; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1))
  have hSy_disj : Disjoint Sy (L3.toFinset ∪ Sx) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvL
      have hvB : v ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
      have hvnx : ¬G.Adj x v := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvB, h⟩)
      rw [List.mem_toFinset] at hvL
      simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hvL
      rcases hvL with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hB.1 hx hvB
      · exact hvnx hb₀x
      · exact Finset.disjoint_left.mp hB.1 hy hvB
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
  have hSy_uniq : ∀ v ∈ Sy, ∀ w ∈ L3.toFinset ∪ Sx, G.Adj v w → w = y := by
    intro v hv w hw hvw
    have hvB : v ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    have hvnx : ¬G.Adj x v := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvB, h⟩)
    rcases Finset.mem_union.mp hw with hwL | hwSx
    · rw [List.mem_toFinset] at hwL
      simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with rfl | rfl | rfl
      · exact (hvnx hvw.symm).elim
      · exact (hB.2.2.2 hvB hb₀B (G.ne_of_adj hvw) hvw).elim
      · rfl
    · have hwB : w ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwSx).1).1
      exact (hB.2.2.2 hvB hwB (G.ne_of_adj hvw) hvw).elim
  have hT2 : (G.induce ((L3.toFinset ∪ Sx ∪ Sy : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hT1 (Finset.mem_union_left _ (by simp [L3])) hSy_disj
      (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2) hSy_uniq
      (hB.2.2.2.mono (by intro v hv; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1))
  have hle := card_le_largestInducedTreeSize hT2
  rw [Finset.card_union_of_disjoint hSy_disj.symm,
    Finset.card_union_of_disjoint hSx_disj.symm,
    List.toFinset_card_of_nodup hL3nd] at hle
  simp only [L3, List.length_cons, List.length_nil] at hle
  omega

/-- Plotkin double-counting on `A × A` with symmetric difference `≤ k - 1` forces `|A| < 2 * k`. -/
private lemma bipartite_card_lt_two_mul {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    {k : ℕ} (hk2 : 2 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hAB : A.card ≤ B.card)
    (hdegA : open scoped Classical in ∀ x ∈ A, k ≤ (B.filter (G.Adj x)).card)
    (hdegB : open scoped Classical in ∀ u ∈ B, k ≤ (A.filter (G.Adj u)).card) :
    A.card < 2 * k := by
  classical
  by_contra hge
  push Not at hge
  set m := A.card
  set n := B.card
  have hdouble :
      2 * ∑ u ∈ B, (A.filter (G.Adj u)).card * (m - (A.filter (G.Adj u)).card) =
      ∑ x ∈ A, ∑ y ∈ A,
        (((B.filter (G.Adj x)) \ (B.filter (G.Adj y))).card +
         ((B.filter (G.Adj y)) \ (B.filter (G.Adj x))).card) := by
    have hterm : ∀ x ∈ A, ∀ y ∈ A,
        ((B.filter (G.Adj x)) \ (B.filter (G.Adj y))).card +
        ((B.filter (G.Adj y)) \ (B.filter (G.Adj x))).card =
        ∑ u ∈ B, ((if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) +
                  (if G.Adj y u ∧ ¬G.Adj x u then 1 else 0)) := by
      intro x _ y _
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext u; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
      · rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext u; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    calc 2 * ∑ u ∈ B, (A.filter (G.Adj u)).card * (m - (A.filter (G.Adj u)).card)
        = ∑ u ∈ B, ((A.filter (G.Adj u)).card * (A.filter (fun x => ¬G.Adj u x)).card +
            (A.filter (G.Adj u)).card * (A.filter (fun x => ¬G.Adj u x)).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have hcomp : (A.filter (G.Adj u)).card + (A.filter (fun x => ¬G.Adj u x)).card = m :=
            Finset.card_filter_add_card_filter_not (G.Adj u)
          have hsub : m - (A.filter (G.Adj u)).card = (A.filter (fun x => ¬G.Adj u x)).card := by omega
          rw [hsub]; ring
      _ = ∑ u ∈ B, ∑ x ∈ A, ∑ y ∈ A,
            ((if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) +
             (if G.Adj y u ∧ ¬G.Adj x u then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have h1 : (A.filter (G.Adj u)).card * (A.filter (fun x => ¬G.Adj u x)).card =
              ∑ x ∈ A, ∑ y ∈ A, if G.Adj x u ∧ ¬G.Adj y u then 1 else 0 := by
            trans (∑ x ∈ A, if G.Adj x u then (A.filter (fun y => ¬G.Adj y u)).card else 0)
            · have h2 : ∑ x ∈ A, (if G.Adj x u then (A.filter (fun y => ¬G.Adj y u)).card else 0) =
                  (A.filter (fun x => G.Adj x u)).card * (A.filter (fun y => ¬G.Adj y u)).card := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              rw [h2]
              congr 1 <;> (congr 1; ext z; simp only [Finset.mem_filter, SimpleGraph.adj_comm])
            · refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hxu : G.Adj x u
              · simp only [hxu, ↓reduceIte, true_and, Finset.sum_boole, Nat.cast_id]
              · simp [hxu]
          have h2 : (A.filter (G.Adj u)).card * (A.filter (fun x => ¬G.Adj u x)).card =
              ∑ x ∈ A, ∑ y ∈ A, if G.Adj y u ∧ ¬G.Adj x u then 1 else 0 := by
            rw [h1, Finset.sum_comm]
          rw [congrArg₂ (· + ·) h1 h2]
          simp only [Finset.sum_add_distrib]
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ u ∈ B,
            ((if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) +
             (if G.Adj y u ∧ ¬G.Adj x u then 1 else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ x ∈ A, ∑ y ∈ A,
            (((B.filter (G.Adj x)) \ (B.filter (G.Adj y))).card +
             ((B.filter (G.Adj y)) \ (B.filter (G.Adj x))).card) := by
          refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => (hterm x hx y hy).symm))
  have hupper :
      ∑ x ∈ A, ∑ y ∈ A,
        (((B.filter (G.Adj x)) \ (B.filter (G.Adj y))).card +
         ((B.filter (G.Adj y)) \ (B.filter (G.Adj x))).card) ≤ m * (m - 1) * (k - 1) := by
    calc _ ≤ ∑ x ∈ A, ∑ y ∈ A, (if x = y then 0 else k - 1) := by
          refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [hxy, ↓reduceIte]
            exact bipartite_symmDiff_le hB hconn hk2 htree hdegA hx hy hxy
      _ = ∑ x ∈ A, (m - 1) * (k - 1) := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [← Finset.sum_filter_ne_zero]
          have heq : A.filter (fun y => (if x = y then 0 else k - 1) ≠ 0) = A.erase x := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy, Ne.symm hxy, show k - 1 ≠ 0 by omega]
          rw [heq]
          trans ∑ _y ∈ A.erase x, (k - 1)
          · refine Finset.sum_congr rfl (fun y hy => ?_)
            have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
            simp [hne]
          · simp [Finset.card_erase_of_mem hx, m]
      _ = m * (m - 1) * (k - 1) := by simp [m, Nat.mul_assoc]
  have hlower :
      n * (k * (m - k) - 1) ≤
      ∑ u ∈ B, (A.filter (G.Adj u)).card * (m - (A.filter (G.Adj u)).card) := by
    calc n * (k * (m - k) - 1) = ∑ _u ∈ B, (k * (m - k) - 1) := by simp [n]
      _ ≤ ∑ u ∈ B, (A.filter (G.Adj u)).card * (m - (A.filter (G.Adj u)).card) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hlo : k ≤ (A.filter (G.Adj u)).card := hdegB u hu
          have hhi : (A.filter (G.Adj u)).card ≤ k + 1 :=
            bipartite_deg_le_tree hB.symm htree hu
          have hcases : (A.filter (G.Adj u)).card = k ∨ (A.filter (G.Adj u)).card = k + 1 := by omega
          rcases hcases with hd | hd
          · rw [hd]; omega
          · rw [hd]
            have h1 : (k + 1) * (m - (k + 1)) + 1 ≥ k * (m - k) := by
              zify [show k ≤ m by omega, show k + 1 ≤ m by omega]
              nlinarith
            omega
  have hcomb : 2 * m * (k * (m - k) - 1) ≤ m * (m - 1) * (k - 1) := by
    calc 2 * m * (k * (m - k) - 1) ≤ 2 * n * (k * (m - k) - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hAB)
      _ = 2 * (n * (k * (m - k) - 1)) := by ring
      _ ≤ 2 * ∑ u ∈ B, (A.filter (G.Adj u)).card * (m - (A.filter (G.Adj u)).card) :=
          Nat.mul_le_mul_left 2 hlower
      _ ≤ m * (m - 1) * (k - 1) := by rw [hdouble]; exact hupper
  have hcomb' : 2 * (k * (m - k) - 1) ≤ (m - 1) * (k - 1) := by
    have hmul : m * (2 * (k * (m - k) - 1)) ≤ m * ((m - 1) * (k - 1)) := by
      calc m * (2 * (k * (m - k) - 1)) = 2 * m * (k * (m - k) - 1) := by ring
        _ ≤ m * (m - 1) * (k - 1) := hcomb
        _ = m * ((m - 1) * (k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hkm1 : 1 ≤ k * (m - k) := by
    have : 2 ≤ m - k := by omega
    nlinarith
  zify [show k ≤ m by omega, show 1 ≤ m by omega, show 1 ≤ k by omega, hkm1] at hcomb'
  nlinarith

/-- Convert a balanced bipartite Hamiltonian cycle on `(A, B)` (`|A| = |B| = m ≥ 2`) into
`G.IsHamiltonian` and `HasHamiltonianPath G`. -/
private lemma isHamiltonian_of_bipHamCycle {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) {m : ℕ} (hm2 : 2 ≤ m)
    (hham : HasBipHamCycle m (X := ↥A) (Y := ↥B) (fun x y => G.Adj x.1 y.1)) :
    G.IsHamiltonian ∧ HasHamiltonianPath G := by
  classical
  obtain ⟨f, g, hcyc⟩ := hham
  have hpos : 0 < 2 * m := by omega
  let seq : Fin (2 * m) → α := fun i =>
    if i.1 % 2 = 0 then (f ⟨i.1 / 2, by omega⟩).1 else (g ⟨i.1 / 2, by omega⟩).1
  let L : List α := List.ofFn seq
  have hLlen : L.length = 2 * m := List.length_ofFn
  have hLne : L ≠ [] := by intro h; simp [h] at hLlen; omega
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceIte] at hij
      have hdiv := congrArg Fin.val (f.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
    · simp only [seq, hi, hj, ↓reduceIte] at hij
      exact (Finset.disjoint_left.mp hB.1 (f _).2 (hij ▸ (g _).2)).elim
    · simp only [seq, hi, hj, ↓reduceIte] at hij
      exact (Finset.disjoint_left.mp hB.1 (f _).2 (hij.symm ▸ (g _).2)).elim
    · simp only [seq, hi, hj, ↓reduceIte] at hij
      have hdiv := congrArg Fin.val (g.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
  have hLnd : L.Nodup := List.nodup_ofFn.mpr hseq_inj
  have hLcov : ∀ v : α, v ∈ L := by
    intro v
    rw [List.mem_ofFn]
    rcases hB.mem_A_or_B v with hvA | hvB
    · let idx := f.symm ⟨v, hvA⟩
      refine ⟨⟨2 * idx.1, by omega⟩, ?_⟩
      simp only [seq, show (2 * idx.1) % 2 = 0 by omega, ↓reduceIte]
      have hfin : (⟨(2 * idx.1) / 2, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]; exact congrArg Subtype.val (f.apply_symm_apply ⟨v, hvA⟩)
    · let idx := g.symm ⟨v, hvB⟩
      refine ⟨⟨2 * idx.1 + 1, by omega⟩, ?_⟩
      simp only [seq, show ¬((2 * idx.1 + 1) % 2 = 0) by omega, ↓reduceIte]
      have hfin : (⟨(2 * idx.1 + 1) / 2, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]; exact congrArg Subtype.val (g.apply_symm_apply ⟨v, hvB⟩)
  have hLch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hLlen] at hi
    simp only [L, List.getElem_ofFn]
    by_cases hev : i % 2 = 0
    · simp only [seq, hev, show ¬((i + 1) % 2 = 0) by omega, ↓reduceIte]
      have hq : (⟨(i + 1) / 2, by omega⟩ : Fin m) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hq]; exact (hcyc ⟨i / 2, by omega⟩).1
    · simp only [seq, hev, show (i + 1) % 2 = 0 by omega, ↓reduceIte]
      have hnxt : (⟨(i + 1) / 2, by omega⟩ : Fin m) = finNext ⟨i / 2, by omega⟩ := by
        apply Fin.ext; dsimp [finNext]
        have hlt : i / 2 + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hnxt]; exact (hcyc ⟨i / 2, by omega⟩).2.symm
  have : Nonempty α := ⟨seq ⟨0, hpos⟩⟩
  have hpath : HasHamiltonianPath G := hasHamiltonianPath_of_chain L hLnd hLch hLcov
  have hhamG : G.IsHamiltonian := by
    have hhead_eq : L.head hLne = (f ⟨0, by omega⟩).1 := by
      rw [List.head_eq_getElem_zero hLne]; simp [L, seq]
    have hlast_eq : L.getLast hLne = (g ⟨m - 1, by omega⟩).1 := by
      rw [List.getLast_eq_getElem hLne]
      simp only [L, List.getElem_ofFn, hLlen, seq, show ¬((2 * m - 1) % 2 = 0) by omega, ↓reduceIte]
      exact congrArg (fun idx => (g idx).1) (Fin.ext (by dsimp; omega))
    have hclose : G.Adj (L.getLast hLne) (L.head hLne) := by
      rw [hhead_eq, hlast_eq]
      have hnxt : finNext (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp [finNext]
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      have h2 := (hcyc ⟨m - 1, by omega⟩).2
      rw [hnxt] at h2
      exact h2.symm
    have hcard3 : 3 ≤ Fintype.card α := by
      have h1 : L.toFinset.card = Fintype.card α := by
        have hEq : L.toFinset = Finset.univ := by ext v; simp [hLcov v]
        rw [hEq, Finset.card_univ]
      rw [List.toFinset_card_of_nodup hLnd, hLlen] at h1
      omega
    exact isHamiltonian_of_cycleList hcard3 L hLne hLnd hLch hLcov hclose
  exact ⟨hhamG, hpath⟩

/-- **All-`κ` Balanced Bipartite Hamiltonicity (`bipartite_wow199_hamiltonian`)**:
Every finite connected balanced bipartite graph `G = (A, B)` with `|A| = |B| ≥ 2` satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` is **Hamiltonian**. -/
theorem bipartite_wow199_hamiltonian [Nontrivial α]
    (G : SimpleGraph α) {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbal : A.card = B.card) (hA2 : 2 ≤ A.card) :
    G.IsHamiltonian := by
  classical
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  by_cases hk2 : 2 ≤ k
  · have hdegA : ∀ x ∈ A, k ≤ (B.filter (G.Adj x)).card :=
      fun x hx => bipartite_kappa_le_deg hB hA2 hx
    have hdegB : ∀ u ∈ B, k ≤ (A.filter (G.Adj u)).card :=
      fun u hu => bipartite_kappa_le_deg hB.symm (by omega) hu
    have hAlt : A.card < 2 * k :=
      bipartite_card_lt_two_mul hB hconn hk2 htree (by omega) hdegA hdegB
    set m := A.card
    have hXcard : Fintype.card ↥A = m := Fintype.card_coe A
    have hYcard : Fintype.card ↥B = m := by rw [Fintype.card_coe, ← hbal]
    let Rel : ↥A → ↥B → Prop := fun x y => G.Adj x.1 y.1
    have hdegX : ∀ x : ↥A, k ≤ (Finset.univ.filter (fun y : ↥B => Rel x y)).card := by
      intro x
      have heq : (Finset.univ.filter (fun y : ↥B => Rel x y)).card = (B.filter (G.Adj x.1)).card := by
        refine Finset.card_bij (fun y _ => y.1) (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      rw [heq]; exact hdegA x.1 x.2
    have hdegY : ∀ y : ↥B, k ≤ (Finset.univ.filter (fun x : ↥A => Rel x y)).card := by
      intro y
      have heq : (Finset.univ.filter (fun x : ↥A => Rel x y)).card = (A.filter (G.Adj y.1)).card := by
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.symm⟩, rfl⟩)
      rw [heq]; exact hdegB y.1 y.2
    have hbip := bipartite_chvatal_hamiltonian (m := m) hA2 hXcard hYcard Rel (by
      intro r q hrm hqm hrq ⟨hXge, hYge⟩
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : ↥A =>
        (Finset.univ.filter (fun y : ↥B => Rel x y)).card ≤ r)).card)
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ↥B =>
        (Finset.univ.filter (fun x : ↥A => Rel x y)).card ≤ q)).card)
      have hr : k ≤ r := le_trans (hdegX x0) (Finset.mem_filter.mp hx0).2
      have hq : k ≤ q := le_trans (hdegY y0) (Finset.mem_filter.mp hy0).2
      omega)
    exact (isHamiltonian_of_bipHamCycle hB hA2 hbip).1
  · -- `k = 1`, `tree(G) ≤ 3`: `G` is `P₄`-free and `K_{1,3}`-free, forcing `G ≅ K_{2,2} = C₄`.
    have htree3 : largestInducedTreeSize G ≤ 3 := by omega
    have hall : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
      intro x hx y hy
      by_contra hna
      obtain ⟨L, hLne, hnd, hch, hhead, hlast, _, hnc⟩ := exists_shortest_chain_xy hconn x y
      have hL0 : L[0]'(List.length_pos_of_ne_nil hLne) = x := by
        rw [← List.head_eq_getElem_zero hLne]; exact hhead
      have hLlast : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hLne; omega) = y := by
        rw [← List.getLast_eq_getElem hLne]; exact hlast
      have hparity : ∀ (i : ℕ) (hi : i < L.length),
          (i % 2 = 0 → L[i] ∈ A) ∧ (i % 2 = 1 → L[i] ∈ B) := by
        intro i; induction i with
        | zero => intro _; exact ⟨fun _ => hL0 ▸ hx, fun h => by omega⟩
        | succ i ih =>
          intro hi; have hp := ih (by omega); have hadj := bip_isChain_getElem_succ hch i hi
          exact ⟨fun _ => hB.adj_mem_A (hp.2 (by omega)) hadj,
                 fun _ => hB.adj_mem_B (hp.1 (by omega)) hadj⟩
      have hlen_even : L.length % 2 = 0 := by
        have hpos := List.length_pos_of_ne_nil hLne
        by_contra hodd
        exact Finset.disjoint_left.mp hB.1 (hLlast ▸ (hparity (L.length - 1) (by omega)).1 (by omega)) hy
      have hlen4 : 4 ≤ L.length := by
        have hpos := List.length_pos_of_ne_nil hLne
        by_contra hlt
        have h2 : L.length = 2 := by omega
        have hadj01 := bip_isChain_getElem_succ hch 0 (by omega)
        rw [hL0, show L[1]'(by omega) = y by rw [← hLlast]; congr 1; omega] at hadj01
        exact hna hadj01
      have hle := card_le_largestInducedTreeSize (isTree_induce_of_chordless_chain L hLne hnd hch hnc)
      rw [List.toFinset_card_of_nodup hnd] at hle
      omega
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBeq_filt : B.filter (G.Adj a₀) = B := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall a₀ ha₀ b
    have hBle2 : B.card ≤ 2 := by
      have := bipartite_deg_le_tree hB (k := 1) (by omega) ha₀
      rw [hBeq_filt] at this; omega
    have hAeq2 : A.card = 2 := by omega
    have hBeq2 : B.card = 2 := by omega
    have hXcard : Fintype.card ↥A = 2 := by rw [Fintype.card_coe, hAeq2]
    have hYcard : Fintype.card ↥B = 2 := by rw [Fintype.card_coe, hBeq2]
    have hbip : HasBipHamCycle 2 (X := ↥A) (Y := ↥B) (fun x y => G.Adj x.1 y.1) :=
      ⟨(Fintype.equivFinOfCardEq hXcard).symm, (Fintype.equivFinOfCardEq hYcard).symm,
        fun i => ⟨hall _ ((Fintype.equivFinOfCardEq hXcard).symm i).2 _
                    ((Fintype.equivFinOfCardEq hYcard).symm i).2,
                  hall _ ((Fintype.equivFinOfCardEq hXcard).symm (finNext i)).2 _
                    ((Fintype.equivFinOfCardEq hYcard).symm i).2⟩⟩
    exact (isHamiltonian_of_bipHamCycle hB (by omega) hbip).1

/-- Convert a padded bipartite Hamiltonian cycle on `(Option A, B)` (`|A| + 1 = |B| = m ≥ 2`)
into a Hamiltonian path of `G`. -/
private lemma hasHamiltonianPath_of_padded_bipHamCycle {G : SimpleGraph α} {A B : Finset α}
    (hB : IsBipartitePartition G A B) {m : ℕ} (hm2 : 2 ≤ m)
    (hham : HasBipHamCycle m (X := Option ↥A) (Y := ↥B)
      (fun x y => match x with | none => True | some ax => G.Adj ax.1 y.1)) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨f, g, hcyc⟩ := hham
  have hm_pos : 0 < m := by omega
  let i0 : Fin m := f.symm none
  let rot : Fin m → Fin m := fun j => ⟨(i0.1 + j.1) % m, Nat.mod_lt _ hm_pos⟩
  let rotInv : Fin m → Fin m := fun j => ⟨(j.1 + m - i0.1) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_left : Function.LeftInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    set v := (i0.1 + j.1) % m
    by_cases hij : i0.1 + j.1 < m
    · have hv : v = i0.1 + j.1 := Nat.mod_eq_of_lt hij
      rw [hv, show i0.1 + j.1 + m - i0.1 = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hv : v = i0.1 + j.1 - m := by
        have h1 : i0.1 + j.1 = (i0.1 + j.1 - m) + m := by omega
        calc v = ((i0.1 + j.1 - m) + m) % m := by rw [← h1]
          _ = (i0.1 + j.1 - m) % m := Nat.add_mod_right _ m
          _ = i0.1 + j.1 - m := Nat.mod_eq_of_lt (by omega)
      rw [hv, show i0.1 + j.1 - m + m - i0.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hrot_right : Function.RightInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    rw [Nat.add_mod_mod, show i0.1 + (j.1 + m - i0.1) = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  let eR : Fin m ≃ Fin m := ⟨rot, rotInv, hrot_left, hrot_right⟩
  let f' : Fin m ≃ Option ↥A := eR.trans f
  let g' : Fin m ≃ ↥B := eR.trans g
  have hf'0 : f' ⟨0, hm_pos⟩ = none := by
    have h0 : rot ⟨0, hm_pos⟩ = i0 := Fin.ext (by simp [rot, Nat.mod_eq_of_lt i0.2])
    change f (rot ⟨0, hm_pos⟩) = none
    rw [h0, Equiv.apply_symm_apply]
  have hcyc' : IsBipHamCycle (fun (x : Option ↥A) (y : ↥B) =>
      match x with | none => True | some ax => G.Adj ax.1 y.1) f' g' := by
    intro j
    have h1 := hcyc (rot j)
    have hrot_next : rot (finNext j) = finNext (rot j) := by
      apply Fin.ext; dsimp [rot, finNext]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    refine ⟨h1.1, ?_⟩
    change (match f (rot (finNext j)) with | none => True | some ax => G.Adj ax.1 (g (rot j)).1)
    rw [hrot_next]
    exact h1.2
  have hf'_some : ∀ j : Fin m, 0 < j.1 → ∃ ax : ↥A, f' j = some ax := by
    intro j hj
    cases hfj : f' j with
    | some ax => exact ⟨ax, rfl⟩
    | none =>
      have : j = ⟨0, hm_pos⟩ := f'.injective (hfj.trans hf'0.symm)
      have hv := congrArg Fin.val this; dsimp at hv; omega
  let seq : Fin (2 * m - 1) → α := fun i =>
    if hi : i.1 % 2 = 0 then (g' ⟨i.1 / 2, by omega⟩).1
    else (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.1
  let L : List α := List.ofFn seq
  have hseq_odd : ∀ (i : Fin (2 * m - 1)) (hodd : i.1 % 2 ≠ 0),
      f' ⟨i.1 / 2 + 1, by omega⟩ = some ⟨seq i, by
        simp only [seq, hodd, ↓reduceDIte]
        exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2⟩ := by
    intro i hodd
    simp only [seq, hodd, ↓reduceDIte]
    exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose_spec
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have hdiv := congrArg Fin.val (g'.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
    · have hiB : seq i ∈ B := by simp only [seq, hi, ↓reduceDIte]; exact (g' _).2
      have hjA : seq j ∈ A := by
        simp only [seq, hj, ↓reduceDIte]; exact (hf'_some ⟨j.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2
      exact (Finset.disjoint_left.mp hB.1 (hij ▸ hjA) hiB).elim
    · have hiA : seq i ∈ A := by
        simp only [seq, hi, ↓reduceDIte]; exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2
      have hjB : seq j ∈ B := by simp only [seq, hj, ↓reduceDIte]; exact (g' _).2
      exact (Finset.disjoint_left.mp hB.1 (hij ▸ hiA) hjB).elim
    · have h1 := hseq_odd i hi
      have h2 := hseq_odd j hj
      have hf_eq : f' ⟨i.1 / 2 + 1, by omega⟩ = f' ⟨j.1 / 2 + 1, by omega⟩ := by
        rw [h1, h2]
        exact congrArg some (Subtype.ext hij)
      have hdiv := congrArg Fin.val (f'.injective hf_eq)
      dsimp at hdiv; apply Fin.ext; omega
  have hLnd : L.Nodup := List.nodup_ofFn.mpr hseq_inj
  have hLcov : ∀ v : α, v ∈ L := by
    intro v
    rw [List.mem_ofFn]
    rcases hB.mem_A_or_B v with hvA | hvB
    · let idx := f'.symm (some ⟨v, hvA⟩)
      have hidx_pos : 0 < idx.1 := by
        by_contra h0
        have heq0 : idx = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
        have hnone : f' idx = none := heq0 ▸ hf'0
        have hsome : f' idx = some ⟨v, hvA⟩ := f'.apply_symm_apply _
        rw [hsome] at hnone; cases hnone
      refine ⟨⟨2 * idx.1 - 1, by omega⟩, ?_⟩
      have hodd : (2 * idx.1 - 1) % 2 ≠ 0 := by omega
      have hf_idx := hseq_odd ⟨2 * idx.1 - 1, by omega⟩ hodd
      have hfin : (⟨(2 * idx.1 - 1) / 2 + 1, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      have hf_idx2 := (congrArg f' hfin.symm).trans hf_idx
      rw [f'.apply_symm_apply] at hf_idx2
      exact (congrArg Subtype.val (Option.some.inj hf_idx2)).symm
    · let idx := g'.symm ⟨v, hvB⟩
      refine ⟨⟨2 * idx.1, by omega⟩, ?_⟩
      simp only [seq, show (2 * idx.1) % 2 = 0 by omega, ↓reduceDIte]
      have hfin : (⟨(2 * idx.1) / 2, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]; exact congrArg Subtype.val (g'.apply_symm_apply ⟨v, hvB⟩)
  have hLch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [L, List.getElem_ofFn]
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      have hf1 := hseq_odd ⟨i + 1, by omega⟩ hodd
      have h2 := (hcyc' ⟨i / 2, by omega⟩).2
      have hnxt : finNext (⟨i / 2, by omega⟩ : Fin m) = ⟨(i + 1) / 2 + 1, by omega⟩ := by
        apply Fin.ext; dsimp [finNext]
        have hlt : i / 2 + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hnxt, hf1] at h2
      have hgi : seq ⟨i, by omega⟩ = (g' ⟨i / 2, by omega⟩).1 := by
        simp only [seq, hev, ↓reduceDIte]
      rw [hgi]; exact h2.symm
    · have hev1 : (i + 1) % 2 = 0 := by omega
      have hf1 := hseq_odd ⟨i, by omega⟩ hev
      have h1 := (hcyc' ⟨i / 2 + 1, by omega⟩).1
      rw [hf1] at h1
      have hgi1 : seq ⟨i + 1, by omega⟩ = (g' ⟨i / 2 + 1, by omega⟩).1 := by
        simp only [seq, hev1, ↓reduceDIte]
        exact congrArg (fun idx => (g' idx).1) (Fin.ext (by dsimp; omega))
      rw [hgi1]; exact h1
  have : Nonempty α := ⟨seq ⟨0, by omega⟩⟩
  exact hasHamiltonianPath_of_chain L hLnd hLch hLcov

/-- **COMPLETE ALL-`κ` BIPARTITE RESOLUTION OF WOWII CONJECTURE 199 (`bipartite_wow199_complete`)**:
For **every** `κ(G) ≥ 1`, every finite connected bipartite graph `G = (A, B)` on `|V| > 1` vertices
satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path! -/
theorem bipartite_wow199_complete [Nontrivial α]
    (G : SimpleGraph α) {A B : Finset α}
    (hB : IsBipartitePartition G A B) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  suffices hwlog : ∀ (A' B' : Finset α), IsBipartitePartition G A' B' → A'.card ≤ B'.card →
      HasHamiltonianPath G by
    by_cases hle : A.card ≤ B.card
    · exact hwlog A B hB hle
    · exact hwlog B A hB.symm (by omega)
  intro A' B' hB' hle
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  by_cases hk2 : 2 ≤ k
  · have htree : largestInducedTreeSize G ≤ k + 2 := by omega
    have hbal_ub : B'.card ≤ A'.card + 1 := bipartite_part_balance hB' hconn hκ
    have hA2 : 2 ≤ A'.card := by
      by_contra hlt
      have hcard_tot : Fintype.card α = A'.card + B'.card := by
        rw [← Finset.card_univ, ← hB'.2.1, Finset.card_union_of_disjoint hB'.1]
      have hcard3 : 3 ≤ Fintype.card α := by
        have := vertexConnectivity_le_card_sub_one G; omega
      have hB2 : 2 ≤ B'.card := by omega
      have hcut : vertexConnectivity G ≤ A'.card := by
        have hnc : ¬(G.induce ((A' : Set α)ᶜ)).Connected := by
          intro hc
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B'.card)
          have h1 : b1 ∉ A' := fun h => Finset.disjoint_left.mp hB'.1 h hb1
          have h2 : b2 ∉ A' := fun h => Finset.disjoint_left.mp hB'.1 h hb2
          obtain ⟨w⟩ := hc.preconnected ⟨b1, h1⟩ ⟨b2, h2⟩
          cases w with
          | nil => exact hb12 rfl
          | @cons _ z _ hbz _ =>
            have hzB : z.1 ∈ B' := by
              rcases hB'.mem_A_or_B z.1 with hzA | hzB
              · exact (z.2 hzA).elim
              · exact hzB
            exact hB'.2.2.2 hb1 hzB (G.ne_of_adj hbz) hbz
        have hnot1 : ¬Fintype.card α ≤ 1 := by omega
        unfold vertexConnectivity; simp only [hnot1, ↓reduceIte]
        exact Nat.sInf_le ⟨A', rfl, Or.inl hnc⟩
      omega
    have hB2 : 2 ≤ B'.card := by omega
    have hdegA : ∀ x ∈ A', k ≤ (B'.filter (G.Adj x)).card :=
      fun x hx => bipartite_kappa_le_deg hB' hA2 hx
    have hdegB : ∀ u ∈ B', k ≤ (A'.filter (G.Adj u)).card :=
      fun u hu => bipartite_kappa_le_deg hB'.symm hB2 hu
    have hAlt : A'.card < 2 * k :=
      bipartite_card_lt_two_mul hB' hconn hk2 htree hle hdegA hdegB
    by_cases heq : A'.card = B'.card
    · have hXcard : Fintype.card ↥A' = A'.card := Fintype.card_coe A'
      have hYcard : Fintype.card ↥B' = A'.card := by rw [Fintype.card_coe, ← heq]
      let Rel : ↥A' → ↥B' → Prop := fun x y => G.Adj x.1 y.1
      have hbip := bipartite_chvatal_hamiltonian (m := A'.card) hA2 hXcard hYcard Rel (by
        intro r q hrm hqm hrq ⟨hXge, hYge⟩
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : ↥A' =>
          (Finset.univ.filter (fun y : ↥B' => Rel x y)).card ≤ r)).card)
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ↥B' =>
          (Finset.univ.filter (fun x : ↥A' => Rel x y)).card ≤ q)).card)
        have hdx : k ≤ (Finset.univ.filter (fun y : ↥B' => Rel x0 y)).card := by
          have heq' : (Finset.univ.filter (fun y : ↥B' => Rel x0 y)).card = (B'.filter (G.Adj x0.1)).card := by
            refine Finset.card_bij (fun y _ => y.1) (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
          rw [heq']; exact hdegA x0.1 x0.2
        have hdy : k ≤ (Finset.univ.filter (fun x : ↥A' => Rel x y0)).card := by
          have heq' : (Finset.univ.filter (fun x : ↥A' => Rel x y0)).card = (A'.filter (G.Adj y0.1)).card := by
            refine Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.symm⟩, rfl⟩)
          rw [heq']; exact hdegB y0.1 y0.2
        have := (Finset.mem_filter.mp hx0).2
        have := (Finset.mem_filter.mp hy0).2
        omega)
      exact (isHamiltonian_of_bipHamCycle hB' hA2 hbip).2
    · have hBeq : B'.card = A'.card + 1 := by omega
      set m' := B'.card
      have hm'le : m' ≤ 2 * k := by omega
      have hXcard : Fintype.card (Option ↥A') = m' := by
        rw [Fintype.card_option, Fintype.card_coe]; omega
      have hYcard : Fintype.card ↥B' = m' := Fintype.card_coe B'
      let Rel : Option ↥A' → ↥B' → Prop := fun x y =>
        match x with | none => True | some ax => G.Adj ax.1 y.1
      have hdegX : ∀ x : Option ↥A', k ≤ (Finset.univ.filter (fun y : ↥B' => Rel x y)).card := by
        intro x
        cases x with
        | none =>
          obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
          refine le_trans ?_ (Finset.card_le_card (s := (Finset.univ : Finset ↥B')) ?_)
          · rw [Finset.card_univ, Fintype.card_coe]
            exact le_trans (hdegA a0 ha0) (Finset.card_le_card (Finset.filter_subset _ _))
          · intro y _
            exact (@Finset.mem_filter _ (fun y : ↥B' => Rel none y)
              (fun y => Classical.propDecidable (Rel none y)) Finset.univ y).mpr
              ⟨Finset.mem_univ y, trivial⟩
        | some ax =>
          have heq' : (Finset.univ.filter (fun y : ↥B' => Rel (some ax) y)).card = (B'.filter (G.Adj ax.1)).card := by
            refine Finset.card_bij (fun y _ => y.1) (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
          rw [heq']; exact hdegA ax.1 ax.2
      have hdegY : ∀ y : ↥B', k + 1 ≤ (Finset.univ.filter (fun x : Option ↥A' => Rel x y)).card := by
        intro y
        have heq' : (Finset.univ.filter (fun x : Option ↥A' => Rel x y)).card =
            (A'.filter (G.Adj y.1)).card + 1 := by
          set S := Finset.univ.filter (fun x : Option ↥A' => Rel x y)
          have hnone : (none : Option ↥A') ∈ S := by simp [S, Rel]
          have hcard_er : (S.erase none).card = (A'.filter (G.Adj y.1)).card := by
            refine Finset.card_bij (fun x _ => match x with | none => y.1 | some ax => ax.1)
              (fun x hx => by
                cases x with
                | none => exact ((Finset.ne_of_mem_erase hx) rfl).elim
                | some ax =>
                  exact Finset.mem_filter.mpr ⟨ax.2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2.symm⟩)
              (fun x₁ hx₁ x₂ hx₂ h => by
                cases x₁ with
                | none => exact ((Finset.ne_of_mem_erase hx₁) rfl).elim
                | some a₁ =>
                  cases x₂ with
                  | none => exact ((Finset.ne_of_mem_erase hx₂) rfl).elim
                  | some a₂ => exact congrArg some (Subtype.ext h))
              (fun a ha => ⟨some ⟨a, (Finset.mem_filter.mp ha).1⟩,
                Finset.mem_erase.mpr ⟨Option.some_ne_none _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.symm⟩⟩, rfl⟩)
          have := Finset.card_erase_add_one hnone
          omega
        have := hdegB y.1 y.2
        omega
      have hbip := bipartite_chvatal_hamiltonian (m := m') (by omega) hXcard hYcard Rel (by
        intro r q hrm hqm hrq ⟨hXge, hYge⟩
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun x : Option ↥A' =>
          (Finset.univ.filter (fun y : ↥B' => Rel x y)).card ≤ r)).card)
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ↥B' =>
          (Finset.univ.filter (fun x : Option ↥A' => Rel x y)).card ≤ q)).card)
        have hr : k ≤ r := le_trans (hdegX x0) (Finset.mem_filter.mp hx0).2
        have hq : k + 1 ≤ q := le_trans (hdegY y0) (Finset.mem_filter.mp hy0).2
        omega)
      exact hasHamiltonianPath_of_padded_bipHamCycle hB' (by omega) hbip
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)

end Bipartite

/-! ### Section 2: Universal Clique-Separator Quotient, Heredity, & Uniform Clique-Star Chordal Resolution -/

section CliqueSeparator

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **clique-separator split quotient** `cliqueQuotGraph G K` on `K ⊕ (G - K).ConnectedComponent`:
`Sum.inl x` (`x : K`) form a clique, `Sum.inr c` (`c : (G - K).ConnectedComponent`) form an
independent set, and `Sum.inl x ~ Sum.inr c` iff `adjComp G K x.1 c`. -/
def cliqueQuotGraph (G : SimpleGraph α) (K : Finset α) :
    SimpleGraph (↥K ⊕ (G.induce ((K : Set α)ᶜ)).ConnectedComponent) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y
    | Sum.inl x, Sum.inr c => adjComp G K x.1 c
    | Sum.inr c, Sum.inl x => adjComp G K x.1 c
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by cases u <;> first | exact h rfl | exact h⟩

omit [Fintype α] in
private lemma cliqueQuotGraph_isSplit (G : SimpleGraph α) (K : Finset α)
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    [DecidableEq (G.induce ((K : Set α)ᶜ)).ConnectedComponent] :
    let H := G.induce ((K : Set α)ᶜ)
    IsSplitGraph (cliqueQuotGraph G K)
      (Finset.univ.image (Sum.inl : ↥K → ↥K ⊕ H.ConnectedComponent))
      (Finset.univ.image (Sum.inr : H.ConnectedComponent → ↥K ⊕ H.ConnectedComponent)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨c, _, h⟩ := Finset.mem_image.mp hv2
    cases h
  · ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    cases v with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr c => exact Or.inr ⟨c, rfl⟩
  · intro u hu v hv huv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact fun h => huv (congrArg Sum.inl h)
  · intro u hu v hv _
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact id

omit [Fintype α] in
private lemma exists_adj_of_connected_comp {G : SimpleGraph α} (hconn : G.Connected)
    {K : Finset α} (hKne : K.Nonempty)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent) :
    ∃ x : ↥K, adjComp G K x.1 c := by
  let H := G.induce ((K : Set α)ᶜ)
  obtain ⟨v, hv⟩ := Quot.exists_rep c
  obtain ⟨k0, hk0⟩ := hKne
  obtain ⟨p⟩ := hconn.preconnected v.1 k0
  have haux : ∀ {a b : α} (w : G.Walk a b) (ha : a ∉ K), b ∈ K →
      ∃ (u : ↥((K : Set α)ᶜ)) (x : ↥K), H.Reachable ⟨a, ha⟩ u ∧ G.Adj u.1 x.1 := by
    intro a b w
    induction w with
    | nil => intro ha hb; exact (ha hb).elim
    | @cons a₁ a₂ b₁ hadj w' ih =>
      intro ha₁ hb₁
      by_cases ha₂ : a₂ ∈ K
      · exact ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, SimpleGraph.Reachable.refl _, hadj⟩
      · obtain ⟨u, x, hreach, hux⟩ := ih ha₂ hb₁
        have hstep : H.Adj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ := hadj
        exact ⟨u, x, hstep.reachable.trans hreach, hux⟩
  obtain ⟨u, x, hreach, hux⟩ := haux p v.2 hk0
  refine ⟨x, u, ?_, hux.symm⟩
  have hv' : H.connectedComponentMk v = c := hv
  rw [← hv', SimpleGraph.ConnectedComponent.eq]
  exact hreach.symm

omit [Fintype α] in
private lemma cliqueQuotGraph_connected {G : SimpleGraph α} (hconn : G.Connected)
    {K : Finset α} (hKne : K.Nonempty) :
    (cliqueQuotGraph G K).Connected := by
  obtain ⟨k0, hk0⟩ := hKne
  refine { preconnected := fun u v => ?_, nonempty := ⟨Sum.inl ⟨k0, hk0⟩⟩ }
  have hto0 : ∀ z, (cliqueQuotGraph G K).Reachable z (Sum.inl ⟨k0, hk0⟩) := by
    intro z
    cases z with
    | inl x =>
      by_cases h : x = ⟨k0, hk0⟩
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    | inr c =>
      obtain ⟨x, hx⟩ := exists_adj_of_connected_comp hconn ⟨k0, hk0⟩ c
      have h1 : (cliqueQuotGraph G K).Adj (Sum.inr c) (Sum.inl x) := hx
      have h2 : (cliqueQuotGraph G K).Reachable (Sum.inl x) (Sum.inl ⟨k0, hk0⟩) := by
        by_cases h : x = ⟨k0, hk0⟩
        · subst h; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable h
      exact h1.reachable.trans h2
  exact (hto0 u).trans (hto0 v).symm

/-- Every induced tree in `cliqueQuotGraph G K` lifts to an induced tree of the same order in `G`. -/
lemma cliqueQuotGraph_tree_le [Nonempty α] {G : SimpleGraph α} {K : Finset α}
    [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    [DecidableEq (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hKclique : G.IsClique (K : Set α)) :
    largestInducedTreeSize (cliqueQuotGraph G K) ≤ largestInducedTreeSize G := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  let Q := cliqueQuotGraph G K
  have hne : ( {n : ℕ | ∃ s : Finset (↥K ⊕ H.ConnectedComponent),
      s.card = n ∧ (Q.induce (s : Set _)).IsTree} ).Nonempty := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    let q₀ : ↥K ⊕ H.ConnectedComponent :=
      if hv : v₀ ∈ K then Sum.inl ⟨v₀, hv⟩ else Sum.inr (H.connectedComponentMk ⟨v₀, hv⟩)
    exact ⟨1, {q₀}, Finset.card_singleton q₀, isTree_induce_singleton Q q₀⟩
  unfold largestInducedTreeSize
  refine csSup_le hne ?_
  rintro n ⟨T, rfl, hT⟩
  change T.card ≤ largestInducedTreeSize G
  let TK : Finset ↥K := Finset.univ.filter (fun x => Sum.inl x ∈ T)
  let TC : Finset H.ConnectedComponent := Finset.univ.filter (fun c => Sum.inr c ∈ T)
  have hTcard : T.card = TK.card + TC.card := by
    have hsplit : T = TK.image Sum.inl ∪ TC.image Sum.inr := by
      ext z; cases z <;> simp [TK, TC]
    have hdisj : Disjoint (TK.image Sum.inl) (TC.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      cases h
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  -- `TK` is a clique in `Q`, so `TK.card ≤ 2` (no triangle in an induced tree!).
  have hTK_le2 : TK.card ≤ 2 := by
    by_contra h3
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :
        ∃ x ∈ TK, ∃ y ∈ TK, ∃ z ∈ TK, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < TK.card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < (TK.erase x).card)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
        0 < ((TK.erase x).erase y).card)
      exact ⟨x, hx, y, Finset.mem_of_mem_erase hy, z,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
        (Finset.ne_of_mem_erase hy).symm,
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)).symm,
        (Finset.ne_of_mem_erase hz).symm⟩
    have hxT : Sum.inl x ∈ T := (Finset.mem_filter.mp hx).2
    have hyT : Sum.inl y ∈ T := (Finset.mem_filter.mp hy).2
    have hzT : Sum.inl z ∈ T := (Finset.mem_filter.mp hz).2
    let a : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inl x, hxT⟩
    let b : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inl y, hyT⟩
    let c : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inl z, hzT⟩
    have hab : (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj a b := hxy
    have hbc : (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj b c := hyz
    have hca : (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj c a := hxz.symm
    let cyc : (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Walk a a :=
      Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
    have hcyc : cyc.IsCycle := by
      refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
      · rw [Walk.isTrail_def]
        simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, a, b, c,
          Subtype.mk.injEq, Sum.inl.injEq]
        have hxy' : y ≠ x := hxy.symm
        have hyz' : z ≠ y := hyz.symm
        have hxz' : z ≠ x := hxz.symm
        tauto
      · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, a, b, c,
          Subtype.mk.injEq, Sum.inl.injEq]
        have hxy' : y ≠ x := hxy.symm
        have hyz' : z ≠ y := hyz.symm
        have hxz' : z ≠ x := hxz.symm
        tauto
    exact hT.isAcyclic cyc hcyc
  -- Helper: distinct components in `H` have no `G`-edge between their representatives.
  have hcomp_no_edge : ∀ (u v : ↥((K : Set α)ᶜ)),
      H.connectedComponentMk u ≠ H.connectedComponentMk v → ¬G.Adj u.1 v.1 := by
    intro u v hne hadj
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj))
  have hTK_cases : TK.card = 0 ∨ TK.card = 1 ∨ TK.card = 2 := by omega
  rcases hTK_cases with h0 | h1 | h2
  · -- `TK = ∅`: `T ⊆ Sum.inr '' TC` is independent and connected, so `T.card ≤ 1`.
    have hT_le1 : T.card ≤ 1 := by
      by_contra h2
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      obtain ⟨w⟩ := hT.1.preconnected ⟨u, hu⟩ ⟨v, hv⟩
      cases w with
      | nil => exact huv rfl
      | @cons _ z _ huz _ =>
        cases hu_eq : u with
        | inl x =>
          have : x ∈ TK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq ▸ hu⟩
          have : 0 < TK.card := Finset.card_pos.mpr ⟨x, this⟩
          omega
        | inr c1 =>
          cases hz_eq : z.1 with
          | inl y =>
            have : y ∈ TK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_eq ▸ z.2⟩
            have : 0 < TK.card := Finset.card_pos.mpr ⟨y, this⟩
            omega
          | inr c2 =>
            change Q.Adj u z.1 at huz
            rw [hu_eq, hz_eq] at huz
            exact huz
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    have h1 : 1 ≤ largestInducedTreeSize G := by
      have := card_le_largestInducedTreeSize (isTree_induce_singleton G v₀)
      simpa using this
    omega
  · -- `TK = {x}`: every `c ∈ TC` is adjacent to `x` in `Q`, lifting to a star tree in `G`!
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hxTK : x ∈ TK := hx_eq ▸ Finset.mem_singleton_self x
    have hxT : Sum.inl x ∈ T := (Finset.mem_filter.mp hxTK).2
    have hTC_adj : ∀ c ∈ TC, adjComp G K x.1 c := by
      intro c hc
      have hcT : Sum.inr c ∈ T := (Finset.mem_filter.mp hc).2
      obtain ⟨w⟩ := hT.1.preconnected ⟨Sum.inr c, hcT⟩ ⟨Sum.inl x, hxT⟩
      cases w with
      | @cons _ z _ hcz _ =>
        cases hz_eq : z.1 with
        | inr c2 =>
          change Q.Adj (Sum.inr c) z.1 at hcz
          rw [hz_eq] at hcz; exact hcz.elim
        | inl y =>
          have hyTK : y ∈ TK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_eq ▸ z.2⟩
          rw [hx_eq, Finset.mem_singleton] at hyTK
          subst hyTK
          change Q.Adj (Sum.inr c) z.1 at hcz
          rw [hz_eq] at hcz; exact hcz
    -- Choose a representative `rep c : ↥((K : Set α)ᶜ)` in component `c` adjacent to `x.1`.
    let rep : ∀ c : H.ConnectedComponent, c ∈ TC → ↥((K : Set α)ᶜ) :=
      fun c hc => (hTC_adj c hc).choose
    have hrep_comp : ∀ c (hc : c ∈ TC), H.connectedComponentMk (rep c hc) = c :=
      fun c hc => (hTC_adj c hc).choose_spec.1
    have hrep_adj : ∀ c (hc : c ∈ TC), G.Adj x.1 (rep c hc).1 :=
      fun c hc => (hTC_adj c hc).choose_spec.2
    let L : Finset α := TC.attach.image (fun c => (rep c.1 c.2).1)
    have hL_inj : Set.InjOn (fun c : {c // c ∈ TC} => (rep c.1 c.2).1) (TC.attach : Set _) := by
      intro c₁ _ c₂ _ heq
      have hsub : rep c₁.1 c₁.2 = rep c₂.1 c₂.2 := Subtype.ext heq
      have hc_eq : c₁.1 = c₂.1 := by rw [← hrep_comp c₁.1 c₁.2, ← hrep_comp c₂.1 c₂.2, hsub]
      exact Subtype.ext hc_eq
    have hLcard : L.card = TC.card := by
      rw [Finset.card_image_of_injOn hL_inj, Finset.card_attach]
    have hx_notL : x.1 ∉ L := by
      intro hxL
      obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hxL
      exact (rep c.1 c.2).2 (heq ▸ x.2)
    have hLind : G.IsIndepSet (L : Set α) := by
      intro u hu v hv huv hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hcne : c₁.1 ≠ c₂.1 := fun h => huv (by
        have : c₁ = c₂ := Subtype.ext h; subst this; rfl)
      exact hcomp_no_edge (rep c₁.1 c₁.2) (rep c₂.1 c₂.2)
        (by rw [hrep_comp c₁.1 c₁.2, hrep_comp c₂.1 c₂.2]; exact hcne) hadj
    have hTstar : (G.induce ((insert x.1 L : Finset α) : Set α)).IsTree := by
      have h1 := isTree_induce_union_leaves (isTree_induce_singleton G x.1)
        (Finset.mem_singleton_self x.1) (Finset.disjoint_singleton_right.mpr hx_notL)
        (fun v hv => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv; exact hrep_adj c.1 c.2)
        (fun _ _ w hw _ => Finset.mem_singleton.mp hw) hLind
      rwa [Finset.singleton_union] at h1
    have hle := card_le_largestInducedTreeSize hTstar
    rw [Finset.card_insert_of_notMem hx_notL, hLcard] at hle
    omega
  · -- `TK = {x, y}` (`x ≠ y`): lift to a double-star tree `{x.1, y.1} ∪ Lx ∪ Ly` in `G`!
    obtain ⟨x, y, hxy, hTK_eq⟩ := Finset.card_eq_two.mp h2
    have hxTK : x ∈ TK := hTK_eq ▸ Finset.mem_insert_self x {y}
    have hyTK : y ∈ TK := hTK_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxT : Sum.inl x ∈ T := (Finset.mem_filter.mp hxTK).2
    have hyT : Sum.inl y ∈ T := (Finset.mem_filter.mp hyTK).2
    have hxy_G : G.Adj x.1 y.1 := hKclique x.2 y.2 (fun h => hxy (Subtype.ext h))
    -- Every `c ∈ TC` is adjacent to EXACTLY ONE of `x` and `y` in `Q`!
    have hTC_or : ∀ c ∈ TC, adjComp G K x.1 c ∨ adjComp G K y.1 c := by
      intro c hc
      have hcT : Sum.inr c ∈ T := (Finset.mem_filter.mp hc).2
      obtain ⟨w⟩ := hT.1.preconnected ⟨Sum.inr c, hcT⟩ ⟨Sum.inl x, hxT⟩
      cases w with
      | @cons _ z _ hcz _ =>
        cases hz_eq : z.1 with
        | inr c2 =>
          change Q.Adj (Sum.inr c) z.1 at hcz; rw [hz_eq] at hcz; exact hcz.elim
        | inl u =>
          have huTK : u ∈ TK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_eq ▸ z.2⟩
          rw [hTK_eq, Finset.mem_insert, Finset.mem_singleton] at huTK
          change Q.Adj (Sum.inr c) z.1 at hcz; rw [hz_eq] at hcz
          rcases huTK with rfl | rfl
          · exact Or.inl hcz
          · exact Or.inr hcz
    have hTC_not_both : ∀ c ∈ TC, ¬(adjComp G K x.1 c ∧ adjComp G K y.1 c) := by
      intro c hc ⟨hxc, hyc⟩
      have hcT : Sum.inr c ∈ T := (Finset.mem_filter.mp hc).2
      let a : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inl x, hxT⟩
      let b : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inl y, hyT⟩
      let d : ↥(T : Set (↥K ⊕ H.ConnectedComponent)) := ⟨Sum.inr c, hcT⟩
      let cyc : (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Walk a a :=
        Walk.cons (show (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj a b from hxy)
          (Walk.cons (show (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj b d from hyc)
            (Walk.cons (show (Q.induce (T : Set (↥K ⊕ H.ConnectedComponent))).Adj d a from hxc) Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
        · rw [Walk.isTrail_def]
          simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, a, b, d,
            Subtype.mk.injEq, Sum.inl.injEq, reduceCtorEq]
          tauto
        · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, a, b, d,
            Subtype.mk.injEq, Sum.inl.injEq, reduceCtorEq]
          have hxy' : y ≠ x := hxy.symm
          tauto
      exact hT.isAcyclic cyc hcyc
    let TCx := TC.filter (fun c => adjComp G K x.1 c)
    let TCy := TC.filter (fun c => adjComp G K y.1 c)
    have hTC_disj : Disjoint TCx TCy := by
      rw [Finset.disjoint_left]; intro c h1 h2
      exact hTC_not_both c (Finset.mem_filter.mp h1).1
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hTC_union : TCx ∪ TCy = TC := by
      ext c; simp only [TCx, TCy, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hc => (hTC_or c hc).elim (fun h => Or.inl ⟨hc, h⟩) (fun h => Or.inr ⟨hc, h⟩)⟩
    let rx : ∀ c : H.ConnectedComponent, c ∈ TCx → ↥((K : Set α)ᶜ) :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose
    let ry : ∀ c : H.ConnectedComponent, c ∈ TCy → ↥((K : Set α)ᶜ) :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose
    have hrx_comp : ∀ c (hc : c ∈ TCx), H.connectedComponentMk (rx c hc) = c :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose_spec.1
    have hrx_adj : ∀ c (hc : c ∈ TCx), G.Adj x.1 (rx c hc).1 :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose_spec.2
    have hry_comp : ∀ c (hc : c ∈ TCy), H.connectedComponentMk (ry c hc) = c :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose_spec.1
    have hry_adj : ∀ c (hc : c ∈ TCy), G.Adj y.1 (ry c hc).1 :=
      fun c hc => (Finset.mem_filter.mp hc).2.choose_spec.2
    let Lx : Finset α := TCx.attach.image (fun c => (rx c.1 c.2).1)
    let Ly : Finset α := TCy.attach.image (fun c => (ry c.1 c.2).1)
    have hLx_card : Lx.card = TCx.card := by
      rw [Finset.card_image_of_injOn (fun c₁ _ c₂ _ heq => Subtype.ext (by
        rw [← hrx_comp c₁.1 c₁.2, ← hrx_comp c₂.1 c₂.2, Subtype.ext heq])), Finset.card_attach]
    have hLy_card : Ly.card = TCy.card := by
      rw [Finset.card_image_of_injOn (fun c₁ _ c₂ _ heq => Subtype.ext (by
        rw [← hry_comp c₁.1 c₁.2, ← hry_comp c₂.1 c₂.2, Subtype.ext heq])), Finset.card_attach]
    have hT0 : (G.induce (({x.1, y.1} : Finset α) : Set α)).IsTree := by
      have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      have h1 := isTree_induce_of_chordless_chain (G := G) [x.1, y.1] (by simp)
        (by simp [hxy_val]) (by simp [hxy_G]) (by intro i j hi hj hij; simp at hi hj; omega)
      have hEq : ([x.1, y.1].toFinset : Finset α) = {x.1, y.1} := by ext v; simp
      rwa [hEq] at h1
    have hLx_disj : Disjoint Lx ({x.1, y.1} : Finset α) := by
      rw [Finset.disjoint_left]; intro u hu hxy_mem
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_mem
      rcases hxy_mem with h | h
      · exact (rx c.1 c.2).2 (h ▸ x.2)
      · exact (rx c.1 c.2).2 (h ▸ y.2)
    have hLx_uniq : ∀ u ∈ Lx, ∀ w ∈ ({x.1, y.1} : Finset α), G.Adj u w → w = x.1 := by
      intro u hu w hw huw
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rfl
      · exfalso
        exact hTC_not_both c.1 (Finset.mem_filter.mp c.2).1
          ⟨(Finset.mem_filter.mp c.2).2, ⟨rx c.1 c.2, hrx_comp c.1 c.2, huw.symm⟩⟩
    have hLx_ind : G.IsIndepSet (Lx : Set α) := by
      intro u hu v hv huv hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hcomp_no_edge _ _ (by
        rw [hrx_comp c₁.1 c₁.2, hrx_comp c₂.1 c₂.2]; intro h; exact huv (by have : c₁ = c₂ := Subtype.ext h; subst this; rfl)) hadj
    have hT1 : (G.induce ((({x.1, y.1} : Finset α) ∪ Lx : Finset α) : Set α)).IsTree :=
      isTree_induce_union_leaves hT0 (Finset.mem_insert_self x.1 _) hLx_disj
        (fun u hu => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu; exact hrx_adj c.1 c.2)
        hLx_uniq hLx_ind
    have hLy_disj : Disjoint Ly (({x.1, y.1} : Finset α) ∪ Lx) := by
      rw [Finset.disjoint_union_right]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]; intro v hv hmem
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact (ry c.1 c.2).2 (h ▸ x.2)
        · exact (ry c.1 c.2).2 (h ▸ y.2)
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp hv2
        have hc_eq : c₁.1 = c₂.1 := by
          rw [← hry_comp c₁.1 c₁.2, ← hrx_comp c₂.1 c₂.2, Subtype.ext heq]
        exact Finset.disjoint_left.mp hTC_disj (hc_eq ▸ c₂.2) c₁.2
    have hLy_uniq : ∀ v ∈ Ly, ∀ w ∈ ({x.1, y.1} : Finset α) ∪ Lx, G.Adj v w → w = y.1 := by
      intro v hv w hw hvw
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hv
      rcases Finset.mem_union.mp hw with hwxy | hwLx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hwxy
        rcases hwxy with rfl | rfl
        · exfalso
          exact hTC_not_both c₁.1 (Finset.mem_filter.mp c₁.2).1
            ⟨⟨ry c₁.1 c₁.2, hry_comp c₁.1 c₁.2, hvw.symm⟩, (Finset.mem_filter.mp c₁.2).2⟩
        · rfl
      · obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hwLx
        have hcne : c₁.1 ≠ c₂.1 := fun h =>
          Finset.disjoint_left.mp hTC_disj (h ▸ c₂.2) c₁.2
        exact (hcomp_no_edge _ _ (by rw [hry_comp c₁.1 c₁.2, hrx_comp c₂.1 c₂.2]; exact hcne) hvw).elim
    have hLy_ind : G.IsIndepSet (Ly : Set α) := by
      intro u hu v hv huv hadj
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hcomp_no_edge _ _ (by
        rw [hry_comp c₁.1 c₁.2, hry_comp c₂.1 c₂.2]; intro h; exact huv (by have : c₁ = c₂ := Subtype.ext h; subst this; rfl)) hadj
    have hT2 : (G.induce ((({x.1, y.1} : Finset α) ∪ Lx ∪ Ly : Finset α) : Set α)).IsTree :=
      isTree_induce_union_leaves hT1 (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y.1)))
        hLy_disj (fun v hv => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv; exact hry_adj c.1 c.2)
        hLy_uniq hLy_ind
    have hle := card_le_largestInducedTreeSize hT2
    rw [Finset.card_union_of_disjoint hLy_disj.symm,
      Finset.card_union_of_disjoint hLx_disj.symm,
      Finset.card_pair (fun h => hxy (Subtype.ext h)), hLx_card, hLy_card] at hle
    have hTC_sum : TCx.card + TCy.card = TC.card := by
      rw [← Finset.card_union_of_disjoint hTC_disj, hTC_union]
    omega

/-- For any clique separator `K` (`2 ≤ c(G - K)`), the quotient split graph `cliqueQuotGraph G K`
preserves or increases vertex connectivity: `vertexConnectivity G ≤ vertexConnectivity (cliqueQuotGraph G K)`. -/
lemma cliqueQuotGraph_kappa_ge [Nontrivial α] {G : SimpleGraph α} (_hconn : G.Connected)
    {K : Finset α} [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G ≤ vertexConnectivity (cliqueQuotGraph G K) := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  let Q := cliqueQuotGraph G K
  change 2 ≤ Fintype.card H.ConnectedComponent at hsep
  have hK_cut : vertexConnectivity G ≤ K.card := by
    have hnc : ¬H.Connected := by
      intro hc
      have hsub : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
        obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
        exact SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected u v)
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    have hnot1 : ¬Fintype.card α ≤ 1 := by
      have := Fintype.one_lt_card (α := α); omega
    unfold vertexConnectivity; simp only [hnot1, ↓reduceIte]
    exact Nat.sInf_le ⟨K, rfl, Or.inl hnc⟩
  have hQcard : Fintype.card (↥K ⊕ H.ConnectedComponent) = K.card + Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_sum, Fintype.card_coe]
  have : Nontrivial (↥K ⊕ H.ConnectedComponent) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  have hle_max : vertexConnectivity G ≤ Fintype.card (↥K ⊕ H.ConnectedComponent) - 1 := by omega
  refine card_le_vertexConnectivity_of_forall_connected hle_max (fun S hSlt => ?_)
  set SK : Finset α := K.filter (fun x => ∃ hx : x ∈ K, Sum.inl ⟨x, hx⟩ ∈ S)
  have hSK_le : SK.card ≤ S.card := by
    have hcard_eq : SK.card = (Finset.univ.filter (fun x : ↥K => Sum.inl x ∈ S)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩)
        (fun x hx => by
          obtain ⟨hxK, _, hmem⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [hcard_eq]
    calc (Finset.univ.filter (fun x : ↥K => Sum.inl x ∈ S)).card
        = ((Finset.univ.filter (fun x : ↥K => Sum.inl x ∈ S)).image Sum.inl).card :=
          (Finset.card_image_of_injective _ Sum.inl_injective).symm
      _ ≤ S.card := Finset.card_le_card (fun z hz => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact (Finset.mem_filter.mp hx).2)
  have hSK_sub : SK ⊆ K := Finset.filter_subset _ _
  have hSK_lt : SK.card < K.card := by omega
  obtain ⟨k0, hk0K, hk0notSK⟩ : ∃ x ∈ K, x ∉ SK := by
    have hne : (K \ SK).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hSK_sub]; omega)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hk0notS : Sum.inl ⟨k0, hk0K⟩ ∉ S := fun h => hk0notSK (Finset.mem_filter.mpr ⟨hk0K, hk0K, h⟩)
  -- Every vertex in `Q - S` reaches `Sum.inl ⟨k0, hk0K⟩`!
  refine { preconnected := fun u v => ?_, nonempty := ⟨⟨Sum.inl ⟨k0, hk0K⟩, hk0notS⟩⟩ }
  have hto0 : ∀ z : ↥((S : Set (↥K ⊕ H.ConnectedComponent))ᶜ),
      (Q.induce ((S : Set (↥K ⊕ H.ConnectedComponent))ᶜ)).Reachable z ⟨Sum.inl ⟨k0, hk0K⟩, hk0notS⟩ := by
    intro z
    cases hz : z.1 with
    | inl x =>
      by_cases hxk : x = ⟨k0, hk0K⟩
      · have : z = ⟨Sum.inl ⟨k0, hk0K⟩, hk0notS⟩ := Subtype.ext (hz.trans (congrArg Sum.inl hxk))
        rw [this]
      · exact SimpleGraph.Adj.reachable (show Q.Adj z.1 (Sum.inl ⟨k0, hk0K⟩) by rw [hz]; exact hxk)
    | inr c =>
      -- Since `SK.card < vertexConnectivity G`, `G - SK` is connected, so component `c` has an edge to `K \ SK`!
      have hconnSK : (G.induce ((SK : Set α)ᶜ)).Connected :=
        connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
      obtain ⟨w0, hw0⟩ := Quot.exists_rep c
      have hw0notSK : w0.1 ∉ SK := fun h => w0.2 (Finset.mem_filter.mp h).1
      obtain ⟨p⟩ := hconnSK.preconnected ⟨w0.1, hw0notSK⟩ ⟨k0, hk0notSK⟩
      -- Walk in `G - SK` from `w0.1 ∉ K` to `k0 ∈ K`: take first vertex in `K` (which lies in `K \ SK`)!
      have haux : ∀ {a b : ↥((SK : Set α)ᶜ)} (w : (G.induce ((SK : Set α)ᶜ)).Walk a b)
          (haK : a.1 ∉ K), b.1 ∈ K →
          ∃ (u : ↥((K : Set α)ᶜ)) (x : ↥K), x.1 ∉ SK ∧ H.Reachable ⟨a.1, haK⟩ u ∧ G.Adj u.1 x.1 := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact (ha hb).elim
        | @cons a₁ a₂ b₁ hadj w' ih =>
          intro ha₁ hb₁
          by_cases ha₂ : a₂.1 ∈ K
          · exact ⟨⟨a₁.1, ha₁⟩, ⟨a₂.1, ha₂⟩, a₂.2, SimpleGraph.Reachable.refl _, hadj⟩
          · obtain ⟨u, x, hxnot, hreach, hux⟩ := ih ha₂ hb₁
            have hstep : H.Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := hadj
            exact ⟨u, x, hxnot, hstep.reachable.trans hreach, hux⟩
      obtain ⟨u, x, hxnotSK, hreach, hux⟩ := haux p w0.2 hk0K
      have hxnotS : Sum.inl x ∉ S := fun h => hxnotSK (Finset.mem_filter.mpr ⟨x.2, x.2, h⟩)
      have hw0' : H.connectedComponentMk w0 = c := hw0
      have hadj_c_x : adjComp G K x.1 c := ⟨u, by
        rw [← hw0', SimpleGraph.ConnectedComponent.eq]; exact hreach.symm, hux.symm⟩
      have hstep1 : (Q.induce ((S : Set (↥K ⊕ H.ConnectedComponent))ᶜ)).Adj z ⟨Sum.inl x, hxnotS⟩ := by
        change Q.Adj z.1 (Sum.inl x); rw [hz]; exact hadj_c_x
      have hstep2 : (Q.induce ((S : Set (↥K ⊕ H.ConnectedComponent))ᶜ)).Reachable
          ⟨Sum.inl x, hxnotS⟩ ⟨Sum.inl ⟨k0, hk0K⟩, hk0notS⟩ := by
        by_cases hxk : x = ⟨k0, hk0K⟩
        · have : (⟨Sum.inl x, hxnotS⟩ : ↥((S : Set (↥K ⊕ H.ConnectedComponent))ᶜ)) =
              ⟨Sum.inl ⟨k0, hk0K⟩, hk0notS⟩ := Subtype.ext (congrArg Sum.inl hxk)
          rw [this]
        · exact SimpleGraph.Adj.reachable (show Q.Adj (Sum.inl x) (Sum.inl ⟨k0, hk0K⟩) from hxk)
      exact hstep1.reachable.trans hstep2
  exact (hto0 u).trans (hto0 v).symm

/-- **UNIVERSAL CLIQUE-SEPARATOR QUOTIENT TRACEABILITY (`cliqueSeparator_quotient_traceable`)**:
For **every** finite connected graph `G` (`|V| > 1`) satisfying WOWII Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) and **every** clique separator `K`
(`G.IsClique K` and `2 ≤ c(G - K)`), the split quotient `cliqueQuotGraph G K` **always has a
Hamiltonian path** (for all `κ(G) ≥ 1`)! -/
theorem cliqueSeparator_quotient_traceable [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) [Fintype (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    [DecidableEq (G.induce ((K : Set α)ᶜ)).ConnectedComponent]
    (hKclique : G.IsClique (K : Set α))
    (hsep : 2 ≤ Fintype.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent) :
    HasHamiltonianPath (cliqueQuotGraph G K) := by
  classical
  have : Nontrivial (↥K ⊕ (G.induce ((K : Set α)ᶜ)).ConnectedComponent) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_sum]
    omega
  have hKne : K.Nonempty := by
    have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
    have hKge : vertexConnectivity G ≤ K.card := by
      have hnc : ¬(G.induce ((K : Set α)ᶜ)).Connected := by
        intro hc
        have hsub : Subsingleton (G.induce ((K : Set α)ᶜ)).ConnectedComponent := by
          refine ⟨fun c₁ c₂ => ?_⟩
          obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
          obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
          exact SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected u v)
        have := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      have hnot1 : ¬Fintype.card α ≤ 1 := by
        have := Fintype.one_lt_card (α := α); omega
      unfold vertexConnectivity; simp only [hnot1, ↓reduceIte]
      exact Nat.sInf_le ⟨K, rfl, Or.inl hnc⟩
    exact Finset.card_pos.mp (by omega)
  have hQsplit := cliqueQuotGraph_isSplit G K
  have hQconn := cliqueQuotGraph_connected hconn hKne
  have hQtree : largestInducedTreeSize (cliqueQuotGraph G K) ≤ largestInducedTreeSize G :=
    cliqueQuotGraph_tree_le hKclique
  have hQκ : vertexConnectivity G ≤ vertexConnectivity (cliqueQuotGraph G K) :=
    cliqueQuotGraph_kappa_ge hconn hsep
  exact split_wow199_complete (cliqueQuotGraph G K) hQsplit hQconn (by omega)

/-- **UNIVERSAL CLIQUE-SEPARATOR HEREDITY (`cliqueSeparator_piece_wow199`)**:
For **any** finite connected WOWII #199 graph `G`, **any** clique separator `K`, and **any**
connected component `c` of `G - K`, the induced piece `G_c := G.induce (K ∪ c)` is connected
and inherits `tree(G_c) ≤ tree(G)` and `κ(G) ≤ κ(G_c)` (hence WOWII #199; nontriviality also
follows from `1 ≤ κ(G) ≤ κ(G_c)`)! -/
theorem cliqueSeparator_piece_wow199 [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hKclique : G.IsClique (K : Set α))
    (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent) :
    open scoped Classical in
    let H := G.induce ((K : Set α)ᶜ)
    let P : Set α := {v : α | v ∈ K ∨ ∃ hv : v ∉ K, H.connectedComponentMk ⟨v, hv⟩ = c}
    (G.induce P).Connected ∧
      largestInducedTreeSize (G.induce P) ≤ largestInducedTreeSize G ∧
      vertexConnectivity G ≤ vertexConnectivity (G.induce P) ∧
      largestInducedTreeSize (G.induce P) - 2 ≤ vertexConnectivity (G.induce P) := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  change 2 ≤ Nat.card H.ConnectedComponent at hsep
  rw [Nat.card_eq_fintype_card] at hsep
  let P : Set α := {v : α | v ∈ K ∨ ∃ hv : v ∉ K, H.connectedComponentMk ⟨v, hv⟩ = c}
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  have hKge : vertexConnectivity G ≤ K.card := by
    have hnc : ¬H.Connected := by
      intro hc
      have hsub : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
        obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
        exact SimpleGraph.ConnectedComponent.eq.mpr (hc.preconnected u v)
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    have hnot1 : ¬Fintype.card α ≤ 1 := by have := Fintype.one_lt_card (α := α); omega
    unfold vertexConnectivity; simp only [hnot1, ↓reduceIte]
    exact Nat.sInf_le ⟨K, rfl, Or.inl hnc⟩
  obtain ⟨v_c, hv_c⟩ := Quot.exists_rep c
  have hPcard : K.card + 1 ≤ Fintype.card ↥P := by
    have hsub : insert v_c.1 K ⊆ P.toFinset := by
      intro x hx
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxK
      · exact Or.inr ⟨v_c.2, hv_c⟩
      · exact Or.inl hxK
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem v_c.2, Set.toFinset_card] at hle
    exact hle
  have hPconn : (G.induce P).Connected := by
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0⟩ := exists_adj_of_connected_comp hconn hKne c
    obtain ⟨u0, hu0c, hx0u0⟩ := hx0
    have hx0P : x0.1 ∈ P := Or.inl x0.2
    refine { preconnected := fun a b => ?_, nonempty := ⟨⟨x0.1, hx0P⟩⟩ }
    have hto0 : ∀ z : ↥P, (G.induce P).Reachable z ⟨x0.1, hx0P⟩ := by
      intro z
      rcases z.2 with hzK | ⟨hznotK, hzc⟩
      · by_cases hzx : z.1 = x0.1
        · have : z = ⟨x0.1, hx0P⟩ := Subtype.ext hzx; rw [this]
        · exact SimpleGraph.Adj.reachable (hKclique hzK x0.2 hzx)
      · have hreachH : H.Reachable ⟨z.1, hznotK⟩ u0 :=
          SimpleGraph.ConnectedComponent.exact (hzc.trans hu0c.symm)
        obtain ⟨w⟩ := hreachH
        have hlift : ∀ {p q : ↥((K : Set α)ᶜ)} (wp : H.Walk p q)
            (hp : H.connectedComponentMk p = c),
            (G.induce P).Reachable ⟨p.1, Or.inr ⟨p.2, hp⟩⟩ ⟨q.1, Or.inr ⟨q.2, by
              rw [← hp]; exact SimpleGraph.ConnectedComponent.eq.mpr wp.reachable.symm⟩⟩ := by
          intro p q wp
          induction wp with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons p₁ p₂ q₁ hadj wp' ih =>
            intro hp₁
            have hp₂ : H.connectedComponentMk p₂ = c := by
              rw [← hp₁]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
            have hstep : (G.induce P).Adj ⟨p₁.1, Or.inr ⟨p₁.2, hp₁⟩⟩ ⟨p₂.1, Or.inr ⟨p₂.2, hp₂⟩⟩ := hadj
            exact hstep.reachable.trans (ih hp₂)
        have h1 := hlift w hzc
        have hstep : (G.induce P).Adj ⟨u0.1, Or.inr ⟨u0.2, hu0c⟩⟩ ⟨x0.1, hx0P⟩ := hx0u0.symm
        exact h1.trans hstep.reachable
    exact (hto0 a).trans (hto0 b).symm
  have hPtree : largestInducedTreeSize (G.induce P) ≤ largestInducedTreeSize G :=
    largestInducedTreeSize_induce_le G P
  have hPκ : vertexConnectivity G ≤ vertexConnectivity (G.induce P) := by
    have : Nontrivial ↥P := by
      rw [← Fintype.one_lt_card_iff_nontrivial]; omega
    have hle_max : vertexConnectivity G ≤ Fintype.card ↥P - 1 := by omega
    refine card_le_vertexConnectivity_of_forall_connected hle_max (fun S hSlt => ?_)
    let SG : Finset α := S.image Subtype.val
    have hSG_card : SG.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    have hconnSG : (G.induce ((SG : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
    -- Pick a surviving vertex `k0 ∈ K \ SG`!
    obtain ⟨k0, hk0K, hk0notSG⟩ : ∃ x ∈ K, x ∉ SG := by
      have hne : (K \ SG).Nonempty := Finset.card_pos.mp (by
        have h1 : (K \ SG).card + (K ∩ SG).card = K.card := Finset.card_sdiff_add_card_inter K SG
        have h2 : (K ∩ SG).card ≤ SG.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have hk0P : k0 ∈ P := Or.inl hk0K
    have hk0notS : (⟨k0, hk0P⟩ : ↥P) ∉ S := fun h => hk0notSG (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    refine { preconnected := fun u v => ?_, nonempty := ⟨⟨⟨k0, hk0P⟩, hk0notS⟩⟩ }
    have hto0 : ∀ z : ↥((S : Set ↥P)ᶜ),
        ((G.induce P).induce ((S : Set ↥P)ᶜ)).Reachable z ⟨⟨k0, hk0P⟩, hk0notS⟩ := by
      intro z
      rcases z.1.2 with hzK | ⟨hznotK, hzc⟩
      · by_cases hzk : z.1.1 = k0
        · have : z = ⟨⟨k0, hk0P⟩, hk0notS⟩ := Subtype.ext (Subtype.ext hzk); rw [this]
        · exact SimpleGraph.Adj.reachable (hKclique hzK hk0K hzk)
      · have hznotSG : z.1.1 ∉ SG := fun h => by
          obtain ⟨w, hwS, heq⟩ := Finset.mem_image.mp h
          exact z.2 (Subtype.ext heq ▸ hwS)
        obtain ⟨p⟩ := hconnSG.preconnected ⟨z.1.1, hznotSG⟩ ⟨k0, hk0notSG⟩
        -- Take first vertex on `p` in `K` (it stays inside component `c` until hitting `K \ SG`!).
        have haux : ∀ {a b : ↥((SG : Set α)ᶜ)} (wp : (G.induce ((SG : Set α)ᶜ)).Walk a b),
            (haK : a.1 ∉ K) → (hcK : H.connectedComponentMk ⟨a.1, haK⟩ = c) → b.1 ∈ K →
            ∃ (x : ↥P) (hxnotS : x ∉ S), x.1 ∈ K ∧
              ((G.induce P).induce ((S : Set ↥P)ᶜ)).Reachable
                ⟨⟨a.1, Or.inr ⟨haK, hcK⟩⟩, fun h => a.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                ⟨x, hxnotS⟩ := by
          intro a b wp
          induction wp with
          | nil => intro ha _ hb; exact (ha hb).elim
          | @cons a₁ a₂ b₁ hadj wp' ih =>
            intro ha₁ hc₁ hb₁
            by_cases ha₂ : a₂.1 ∈ K
            · have ha₂notS : (⟨a₂.1, Or.inl ha₂⟩ : ↥P) ∉ S :=
                fun h => a₂.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
              exact ⟨⟨a₂.1, Or.inl ha₂⟩, ha₂notS, ha₂,
                SimpleGraph.Adj.reachable hadj⟩
            · have hc₂ : H.connectedComponentMk ⟨a₂.1, ha₂⟩ = c := by
                rw [← hc₁]
                exact SimpleGraph.ConnectedComponent.eq.mpr
                  (SimpleGraph.Adj.reachable (show H.Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from hadj)).symm
              obtain ⟨x, hxnotS, hxK, hreach⟩ := ih ha₂ hc₂ hb₁
              have hstep : ((G.induce P).induce ((S : Set ↥P)ᶜ)).Adj
                  ⟨⟨a₁.1, Or.inr ⟨ha₁, hc₁⟩⟩, fun h => a₁.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                  ⟨⟨a₂.1, Or.inr ⟨ha₂, hc₂⟩⟩, fun h => a₂.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := hadj
              exact ⟨x, hxnotS, hxK, hstep.reachable.trans hreach⟩
        obtain ⟨x, hxnotS, hxK, hreach1⟩ := haux p hznotK hzc hk0K
        have hreach2 : ((G.induce P).induce ((S : Set ↥P)ᶜ)).Reachable ⟨x, hxnotS⟩ ⟨⟨k0, hk0P⟩, hk0notS⟩ := by
          by_cases hxk : x.1 = k0
          · have : (⟨x, hxnotS⟩ : ↥((S : Set ↥P)ᶜ)) = ⟨⟨k0, hk0P⟩, hk0notS⟩ :=
              Subtype.ext (Subtype.ext hxk)
            rw [this]
          · exact SimpleGraph.Adj.reachable (hKclique hxK hk0K hxk)
        exact hreach1.trans hreach2
    exact (hto0 u).trans (hto0 v).symm
  refine ⟨hPconn, hPtree, hPκ, ?_⟩
  change largestInducedTreeSize (G.induce P) - 2 ≤ vertexConnectivity (G.induce P)
  omega

/-- **COMPLETE ALL-`κ` UNIFORM CLIQUE-STAR CHORDAL RESOLUTION (`uniformCliqueStar_wow199_complete`)**:
Every finite connected graph `G` (`|V| > 1`) with `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
admitting a clique `K` such that every connected component `D` of `G - K` is a clique whose vertices
share a uniform neighborhood in `K` (strictly generalizing all split graphs, where every `D` is a
singleton!) has a Hamiltonian path for **all `κ(G) ≥ 1`**. -/
theorem uniformCliqueStar_wow199_complete [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hKclique : G.IsClique (K : Set α))
    (hcomp_clique : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1)
    (hcomp_unif : ∀ u v : ↥((K : Set α)ᶜ),
      (G.induce ((K : Set α)ᶜ)).Reachable u v →
      ∀ x ∈ K, G.Adj x u.1 ↔ G.Adj x v.1) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((K : Set α)ᶜ)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- Helper: any clique finset `S` admits a `Nodup`, `G.Adj`-chain listing all its elements.
  have hclique_chain : ∀ (S : Finset α), G.IsClique (S : Set α) →
      S.toList.Nodup ∧ S.toList.IsChain G.Adj := by
    intro S hS
    refine ⟨S.nodup_toList, ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have h1 : S.toList[i]'(by omega) ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
    have h2 : S.toList[i + 1] ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
    have hne : S.toList[i]'(by omega) ≠ S.toList[i + 1] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff S.nodup_toList).mp heq
      omega
    exact hS h1 h2 hne
  -- Case split on the number of components of `G - K`: `0`, `1`, or `≥ 2`.
  by_cases hsep : 2 ≤ Fintype.card H.ConnectedComponent
  · -- `≥ 2` components: expand a Hamiltonian path of the split quotient `cliqueQuotGraph G K`!
    obtain ⟨qa, qb, pq, hpq⟩ := cliqueSeparator_quotient_traceable G hconn hκ K hKclique hsep
    let LQ := pq.support
    have hLQ_nd : LQ.Nodup := by
      rw [List.nodup_iff_count_le_one]; intro z
      have h1 : LQ.count z = 1 := by convert hpq z
      omega
    have hLQ_ch : LQ.IsChain (cliqueQuotGraph G K).Adj := walk_isChain_support pq
    have hLQ_cov : ∀ z, z ∈ LQ := fun z => List.count_pos_iff.mp (by
      have h1 : LQ.count z = 1 := by convert hpq z
      omega)
    let compFin (c : H.ConnectedComponent) : Finset α :=
      Finset.univ.filter (fun v => ∃ hv : v ∉ K, H.connectedComponentMk ⟨v, hv⟩ = c)
    have hcomp_ne : ∀ c, (compFin c).toList ≠ [] := by
      intro c hnil
      obtain ⟨u, hu⟩ := Quot.exists_rep c
      have hmem : u.1 ∈ (compFin c).toList := by
        rw [Finset.mem_toList]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩
      rw [hnil] at hmem; cases hmem
    have hcomp_clq : ∀ c, G.IsClique ((compFin c : Finset α) : Set α) := by
      intro c a ha b hb hab
      obtain ⟨_, haK, hac⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨_, hbK, hbc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hreach : H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
        SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
      exact hcomp_clique ⟨a, haK⟩ ⟨b, hbK⟩ hreach (fun h => hab (congrArg Subtype.val h))
    let expand : ↥K ⊕ H.ConnectedComponent → List α := fun z =>
      match z with
      | Sum.inl x => [x.1]
      | Sum.inr c => (compFin c).toList
    have hexp_ne : ∀ z, expand z ≠ [] := by
      intro z; cases z with
      | inl x => exact List.cons_ne_nil _ _
      | inr c => exact hcomp_ne c
    have hexp_nd : ∀ z, (expand z).Nodup := by
      intro z; cases z with
      | inl x => exact List.nodup_singleton _
      | inr c => exact (compFin c).nodup_toList
    have hexp_ch : ∀ z, (expand z).IsChain G.Adj := by
      intro z; cases z with
      | inl x => exact List.IsChain.singleton _
      | inr c => exact (hclique_chain (compFin c) (hcomp_clq c)).2
    have hexp_disj : ∀ z₁ z₂, z₁ ≠ z₂ → List.Disjoint (expand z₁) (expand z₂) := by
      intro z₁ z₂ hne v hv1 hv2
      cases z₁ with
      | inl x₁ =>
        have hvx : v = x₁.1 := List.mem_singleton.mp hv1
        cases z₂ with
        | inl x₂ => exact hne (congrArg Sum.inl (Subtype.ext (hvx.symm.trans (List.mem_singleton.mp hv2))))
        | inr c₂ =>
          have ⟨_, hvK, _⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hv2)
          exact hvK (hvx ▸ x₁.2)
      | inr c₁ =>
        have ⟨_, hvK1, hvc1⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hv1)
        cases z₂ with
        | inl x₂ => exact hvK1 ((List.mem_singleton.mp hv2) ▸ x₂.2)
        | inr c₂ =>
          have ⟨_, hvK2, hvc2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hv2)
          exact hne (congrArg Sum.inr (hvc1.symm.trans hvc2))
    have hexp_adj : ∀ z₁ z₂, (cliqueQuotGraph G K).Adj z₁ z₂ →
        G.Adj ((expand z₁).getLast (hexp_ne z₁)) ((expand z₂).head (hexp_ne z₂)) := by
      intro z₁ z₂ hadj
      cases z₁ with
      | inl x₁ =>
        cases z₂ with
        | inl x₂ => exact hKclique x₁.2 x₂.2 (fun h => hadj (Subtype.ext h))
        | inr c₂ =>
          obtain ⟨u, huc, hxu⟩ := hadj
          have hmem : (expand (Sum.inr c₂)).head (hexp_ne (Sum.inr c₂)) ∈ compFin c₂ :=
            Finset.mem_toList.mp (List.head_mem _)
          obtain ⟨_, hvK, hvc⟩ := Finset.mem_filter.mp hmem
          have hreach : H.Reachable u ⟨_, hvK⟩ :=
            SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm)
          exact (hcomp_unif u ⟨_, hvK⟩ hreach x₁.1 x₁.2).mp hxu
      | inr c₁ =>
        cases z₂ with
        | inl x₂ =>
          obtain ⟨u, huc, hxu⟩ := hadj
          have hmem : (expand (Sum.inr c₁)).getLast (hexp_ne (Sum.inr c₁)) ∈ compFin c₁ :=
            Finset.mem_toList.mp (List.getLast_mem _)
          obtain ⟨_, hvK, hvc⟩ := Finset.mem_filter.mp hmem
          have hreach : H.Reachable u ⟨_, hvK⟩ :=
            SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm)
          exact ((hcomp_unif u ⟨_, hvK⟩ hreach x₂.1 x₂.2).mp hxu).symm
        | inr c₂ => exact hadj.elim
    -- Flatten `LQ.flatMap expand`!
    let L : List α := LQ.flatMap expand
    have hL_nd : L.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun z _ => hexp_nd z, ?_⟩
      exact hLQ_nd.imp (fun hne => hexp_disj _ _ hne)
    have hL_cov : ∀ v : α, v ∈ L := by
      intro v
      rw [List.mem_flatMap]
      by_cases hvK : v ∈ K
      · exact ⟨Sum.inl ⟨v, hvK⟩, hLQ_cov _, List.mem_singleton_self v⟩
      · refine ⟨Sum.inr (H.connectedComponentMk ⟨v, hvK⟩), hLQ_cov _, ?_⟩
        rw [Finset.mem_toList]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, rfl⟩
    have hL_ch : L.IsChain G.Adj := by
      have haux : ∀ (M : List (↥K ⊕ H.ConnectedComponent)),
          M.IsChain (cliqueQuotGraph G K).Adj → (M.flatMap expand).IsChain G.Adj := by
        intro M
        induction M with
        | nil => intro _; exact List.IsChain.nil
        | cons z₁ t ih =>
          intro hch
          cases t with
          | nil => simpa using hexp_ch z₁
          | cons z₂ t' =>
            have h12 := (List.isChain_cons_cons.mp hch).1
            have ht := ih (List.isChain_cons_cons.mp hch).2
            change (expand z₁ ++ (expand z₂ ++ t'.flatMap expand)).IsChain G.Adj
            rw [List.isChain_append]
            refine ⟨hexp_ch z₁, ht, fun a ha b hb => ?_⟩
            rw [Option.mem_def, List.getLast?_eq_some_getLast (hexp_ne z₁)] at ha
            have ht_ne : expand z₂ ++ t'.flatMap expand ≠ [] :=
              List.append_ne_nil_of_left_ne_nil (hexp_ne z₂) _
            rw [Option.mem_def, List.head?_eq_some_head ht_ne] at hb
            have hhead_eq : (expand z₂ ++ t'.flatMap expand).head ht_ne =
                (expand z₂).head (hexp_ne z₂) := List.head_append_of_ne_nil (hexp_ne z₂)
            rw [← Option.some.inj ha, ← Option.some.inj hb, hhead_eq]
            exact hexp_adj z₁ z₂ h12
      exact haux LQ hLQ_ch
    exact hasHamiltonianPath_of_chain L hL_nd hL_ch hL_cov
  · -- `0` or `1` component of `G - K`: `G` is either a single clique or two cliques joined by an edge!
    by_cases h0 : Fintype.card H.ConnectedComponent = 0
    · have hKuniv : K = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        by_contra hvK
        have hpos : 0 < Fintype.card H.ConnectedComponent :=
          Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk ⟨v, hvK⟩⟩
        omega
      have ⟨hnd, hch⟩ := hclique_chain K hKclique
      exact hasHamiltonianPath_of_chain K.toList hnd hch (fun v => by
        rw [Finset.mem_toList, hKuniv]; exact Finset.mem_univ v)
    · have h1 : Fintype.card H.ConnectedComponent = 1 := by omega
      let D : Finset α := Finset.univ \ K
      have hDne : D.Nonempty := by
        obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
        obtain ⟨u, _⟩ := Quot.exists_rep c
        exact ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      have hDclq : G.IsClique (D : Set α) := by
        intro a ha b hb hab
        have haK : a ∉ K := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
        have hbK : b ∉ K := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2
        have hsub : Subsingleton H.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hreach : H.Reachable ⟨a, haK⟩ ⟨b, hbK⟩ :=
          SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
        exact hcomp_clique ⟨a, haK⟩ ⟨b, hbK⟩ hreach (fun h => hab (congrArg Subtype.val h))
      by_cases hKemp : K = ∅
      · have hDuniv : D = Finset.univ := by simp [D, hKemp]
        have ⟨hnd, hch⟩ := hclique_chain D hDclq
        exact hasHamiltonianPath_of_chain D.toList hnd hch (fun v => by
          rw [Finset.mem_toList, hDuniv]; exact Finset.mem_univ v)
      · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKemp
        obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card H.ConnectedComponent)
        obtain ⟨x0, u0, _, hx0u0⟩ := exists_adj_of_connected_comp hconn hKne c
        -- Put `x0` at the end of `K` and `u0.1` at the start of `D`!
        let LK := (K.erase x0.1).toList ++ [x0.1]
        let LD := u0.1 :: (D.erase u0.1).toList
        have hu0D : u0.1 ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u0.2⟩
        have hLK_nd : LK.Nodup := by
          rw [List.nodup_append]
          refine ⟨(K.erase x0.1).nodup_toList, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; exact Finset.ne_of_mem_erase (Finset.mem_toList.mp ha)
        have hLD_nd : LD.Nodup := by
          rw [List.nodup_cons]
          exact ⟨fun h => (Finset.ne_of_mem_erase (Finset.mem_toList.mp h)) rfl, (D.erase u0.1).nodup_toList⟩
        have hLK_ch : LK.IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨(hclique_chain _ (hKclique.subset (Finset.erase_subset _ _))).2,
            List.IsChain.singleton _, fun a ha b hb => ?_⟩
          rw [Option.mem_def] at ha hb
          have haK : a ∈ K.erase x0.1 := Finset.mem_toList.mp (List.mem_of_getLast? ha)
          have hbx : b = x0.1 := by simpa using hb.symm
          rw [hbx]
          exact hKclique (Finset.mem_of_mem_erase haK) x0.2 (Finset.ne_of_mem_erase haK)
        have hLD_ch : LD.IsChain G.Adj := by
          dsimp only [LD]
          cases hd : (D.erase u0.1).toList with
          | nil => exact List.IsChain.singleton _
          | cons d₁ dt =>
            rw [List.isChain_cons_cons]
            have hd₁D : d₁ ∈ D.erase u0.1 := Finset.mem_toList.mp (hd ▸ List.mem_cons_self ..)
            refine ⟨hDclq hu0D (Finset.mem_of_mem_erase hd₁D) (Finset.ne_of_mem_erase hd₁D).symm, ?_⟩
            rw [← hd]; exact (hclique_chain _ (hDclq.subset (Finset.erase_subset _ _))).2
        have hL_nd : (LK ++ LD).Nodup := by
          rw [List.nodup_append]
          refine ⟨hLK_nd, hLD_nd, fun a ha b hb heq => ?_⟩
          subst heq
          have haK : a ∈ K := by
            simp only [LK, List.mem_append, Finset.mem_toList, List.mem_singleton] at ha
            rcases ha with h | rfl
            · exact Finset.mem_of_mem_erase h
            · exact x0.2
          have haD : a ∈ D := by
            simp only [LD, List.mem_cons, Finset.mem_toList] at hb
            rcases hb with rfl | h
            · exact hu0D
            · exact Finset.mem_of_mem_erase h
          exact (Finset.mem_sdiff.mp haD).2 haK
        have hL_ch : (LK ++ LD).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hLK_ch, hLD_ch, fun a ha b hb => ?_⟩
          have hax : a = x0.1 := by
            have := Option.mem_def.mp ha
            simp [LK] at this; exact this.symm
          have hbu : b = u0.1 := by
            have := Option.mem_def.mp hb
            simp [LD] at this; exact this.symm
          rw [hax, hbu]; exact hx0u0
        have hL_cov : ∀ v : α, v ∈ LK ++ LD := by
          intro v
          rw [List.mem_append]
          by_cases hvK : v ∈ K
          · left; simp only [LK, List.mem_append, Finset.mem_toList, List.mem_singleton]
            by_cases hvx : v = x0.1
            · exact Or.inr hvx
            · exact Or.inl (Finset.mem_erase.mpr ⟨hvx, hvK⟩)
          · right; simp only [LD, List.mem_cons, Finset.mem_toList]
            by_cases hvu : v = u0.1
            · exact Or.inl hvu
            · exact Or.inr (Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvK⟩⟩)
        exact hasHamiltonianPath_of_chain (LK ++ LD) hL_nd hL_ch hL_cov

end CliqueSeparator

end WOW199
