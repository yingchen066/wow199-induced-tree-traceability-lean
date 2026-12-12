/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Universal Toughness for WOWII Conjecture 199 (All `κ ≥ 1`, Arbitrary Separators `S`)

This file removes the clique restriction from `WOW199.cliqueSeparator_toughness` and proves:

1. **`componentNeighborhood_bounds`** (*Sharpened Universal Disjoint-Neighborhood Bound*):
   In any connected finite graph `G` with `largestInducedTreeSize G ≤ k + 2` (`k ≥ 1`) and any
   vertex subset `S`, letting `M(x) = compNbhd G S x` be the set of connected components of `G - S`
   adjacent to `x`, if every `z ∈ S` has `(M z).card ≤ m`, then:
   - for `x ≠ y` in `S` with `G.Adj x y ∨ (M x ∩ M y).Nonempty`,
     `(M x \ M y).card + (M y \ M x).card ≤ k` (and `≤ k - 1` if `¬G.Adj x y`), and
   - for `x ≠ y` in `S` with `Disjoint (M x) (M y)`,
     `(M x).card + (M y).card ≤ (k - 1) + m` (and hence `≤ 2 * k` since `m ≤ k + 1`).

2. **`universal_toughness`**:
   For every connected finite graph `G` (`|V| ≥ 2`) with
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, and **every** vertex subset `S : Finset α`
   (with arbitrary induced subgraph `G[S]`):
   - `c(G - S) ≤ |S| + 1`, and
   - if `S.Nonempty` and `s₊ < κ(G) ∨ 2 * κ(G) ≤ s₊` (where `s₊` is the number of `x ∈ S` touching
     `κ(G) + 1` components of `G - S`), then `c(G - S) ≤ |S|` (1-toughness).

3. **`universal_toughness_odd_kappa`** (*Sharp Odd-`κ` Parity Toughness*):
   For odd `κ(G)` and nonempty `S`, whenever `2 * κ(G)^2 - κ(G) + 1 < s₊ * (κ(G) + 1)`
   (at `κ = 1`: `s₊ ≥ 2`; at `κ = 3`: `s₊ ≥ 5`), we also obtain `c(G - S) ≤ |S|`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Component-Neighborhood Definitions -/

/-- A vertex `x` is adjacent to a connected component `C` of `G - S`. -/
def adjComp {α : Type*} (G : SimpleGraph α) (S : Finset α)
    (x : α) (C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  ∃ v : ↥((S : Set α)ᶜ), (G.induce ((S : Set α)ᶜ)).connectedComponentMk v = C ∧ G.Adj x v.1

/-- The finset of connected components of `G - S` adjacent to `x`. -/
noncomputable def compNbhd {α : Type*} [Fintype α]
    (G : SimpleGraph α) (S : Finset α) (x : α) :
    Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  open scoped Classical in
  haveI : Finite (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (G.induce ((S : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  haveI : Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  Finset.univ.filter (fun C => adjComp G S x C)

@[simp]
lemma mem_compNbhd {α : Type*} [Fintype α]
    {G : SimpleGraph α} {S : Finset α} {x : α}
    {C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} :
    C ∈ compNbhd G S x ↔ adjComp G S x C := by
  classical
  simp [compNbhd]

/-! ### List-Chain Helpers & Minimum-Length Chordless Chain Extraction -/

private lemma isChain_map_of_imp {β γ : Type*} {R : β → β → Prop} {Q : γ → γ → Prop}
    (f : β → γ) (hf : ∀ a b, R a b → Q (f a) (f b)) :
    ∀ {L : List β}, L.IsChain R → (L.map f).IsChain Q
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hf a b (List.isChain_cons_cons.mp h).1,
      isChain_map_of_imp f hf (List.isChain_cons_cons.mp h).2⟩

private lemma isChain_take {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [_], _ + 1, _ => by simp
  | a :: b :: t, n + 1, h => by
    cases n with
    | zero => simp
    | succ n' =>
      simp only [List.take_succ_cons]
      rw [List.isChain_cons_cons]
      exact ⟨(List.isChain_cons_cons.mp h).1,
        isChain_take (n' + 1) (List.isChain_cons_cons.mp h).2⟩

private lemma isChain_drop {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.drop n).IsChain R
  | [], _, _ => by simp
  | L, 0, h => by simpa using h
  | [_], _ + 1, _ => by simp
  | _ :: b :: t, n + 1, h => by
    simp only [List.drop_succ_cons]
    exact isChain_drop n (List.isChain_cons_cons.mp h).2

private lemma isChain_getElem_succ {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β}, L.IsChain R → ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, h, 0, _ => (List.isChain_cons_cons.mp h).1
  | _ :: b :: t, h, i + 1, hi =>
    isChain_getElem_succ (List.isChain_cons_cons.mp h).2 i (Nat.lt_of_succ_lt_succ hi)

private lemma list_not_nodup_exists_indices {β : Type*} :
    ∀ {L : List β}, ¬L.Nodup →
      ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j]
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    by_cases hat : a ∈ t
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hat
      exact ⟨0, j + 1, by simp, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, rfl⟩
    · have ht : ¬t.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hat, hnd⟩)
      obtain ⟨i, j, hi, hj, hij, heq⟩ := list_not_nodup_exists_indices ht
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, heq⟩

/-- Generic minimum-length chordless chain extractor. -/
private lemma exists_min_chordless_chain {β : Type*}
    (R : β → β → Prop) (PStart PEnd PVert : β → Prop)
    (hEx : ∃ (L : List β) (hL : L ≠ []),
      L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v) :
    ∃ (L : List β) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧
      (∀ v ∈ L, PVert v) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬R L[i] L[j]) ∧
      (∀ (i : ℕ) (hi : i < L.length), 0 < i → ¬PStart L[i]) ∧
      (∀ (i : ℕ) (hi : i < L.length), i + 1 < L.length → ¬PEnd L[i]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (L : List β) (hL : L ≠ []),
      L.length = n ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v
  have hGood_ex : ∃ n, Good n := by
    obtain ⟨L, hL, hch, hs, he, hv⟩ := hEx
    exact ⟨L.length, L, hL, rfl, hch, hs, he, hv⟩
  let n₀ := Nat.find hGood_ex
  obtain ⟨L, hL, hlen, hch, hs, he, hv⟩ := Nat.find_spec hGood_ex
  have hmin : ∀ m < n₀, ¬Good m := fun m hm => Nat.find_min hGood_ex hm
  have hsplice_chain : ∀ (k j : ℕ) (hk : 0 < k) (hkj : k ≤ j) (hj : j < L.length),
      R (L[k - 1]'(by omega)) (L[j]'hj) →
      Good ((L.take k ++ L.drop j).length) := by
    intro k j hk hkj hj hR
    let L1 := L.take k
    let L2 := L.drop j
    have hL1len : L1.length = k := by simp [L1, List.length_take]; omega
    have hL2len : L2.length = L.length - j := List.length_drop
    have hL1ne : L1 ≠ [] := by intro h; simp [h] at hL1len; omega
    have hL2ne : L2 ≠ [] := by intro h; simp [h] at hL2len; omega
    have hL12ne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne L2
    have hL1last : L1.getLast hL1ne = L[k - 1]'(by omega) := by
      rw [List.getLast_eq_getElem hL1ne]
      simp only [hL1len, L1, List.getElem_take]
    have hL2head : L2.head hL2ne = L[j]'hj := by
      rw [List.head_eq_getElem_zero hL2ne]
      simp only [L2, List.getElem_drop, Nat.add_zero]
    have hch12 : (L1 ++ L2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨isChain_take k hch, isChain_drop j hch, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hL1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hL2ne] at hy
      rw [← Option.some.inj hx, ← Option.some.inj hy, hL1last, hL2head]
      exact hR
    have hhead12 : (L1 ++ L2).head hL12ne = L.head hL := by
      rw [List.head_append_of_ne_nil hL1ne, List.head_eq_getElem_zero hL1ne,
        List.head_eq_getElem_zero hL]
      simp [L1]
    have hlast12 : (L1 ++ L2).getLast hL12ne = L.getLast hL := by
      have h1 : (L1 ++ L2).getLast hL12ne = L2.getLast hL2ne := by simp [hL2ne]
      rw [h1, List.getLast_eq_getElem hL2ne, List.getLast_eq_getElem hL]
      simp only [hL2len, L2, List.getElem_drop]
      congr 1; omega
    refine ⟨L1 ++ L2, hL12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ he, fun v hmem => ?_⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hv v (List.mem_of_mem_take h1)
    · exact hv v (List.mem_of_mem_drop h2)
  have hnd : L.Nodup := by
    by_contra hnot
    obtain ⟨i, j, hi, hj, hij, heq⟩ := list_not_nodup_exists_indices hnot
    cases i with
    | zero =>
      let L' := L.drop j
      have hL'len : L'.length = L.length - j := List.length_drop
      have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
      have hL'head : L'.head hL'ne = L.head hL := by
        rw [List.head_eq_getElem_zero hL'ne, List.head_eq_getElem_zero hL]
        simp only [L', List.getElem_drop, Nat.add_zero]
        exact heq.symm
      have hL'last : L'.getLast hL'ne = L.getLast hL := by
        rw [List.getLast_eq_getElem hL'ne, List.getLast_eq_getElem hL]
        simp only [L', List.getElem_drop, List.length_drop]
        congr 1; omega
      have hgood : Good L'.length :=
        ⟨L', hL'ne, rfl, isChain_drop j hch, hL'head ▸ hs, hL'last ▸ he,
          fun v hmem => hv v (List.mem_of_mem_drop hmem)⟩
      exact hmin L'.length (by omega) hgood
    | succ i' =>
      have hR : R (L[i']'(by omega)) (L[j]'hj) := by
        rw [← heq]; exact isChain_getElem_succ hch i' hi
      have hgood := hsplice_chain (i' + 1) j (by omega) (by omega) hj hR
      have hlt : (L.take (i' + 1) ++ L.drop j).length < n₀ := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      exact hmin _ hlt hgood
  have hnc : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬R L[i] L[j] := by
    intro i j hi hj hij hR
    have hgood := hsplice_chain (i + 1) j (by omega) (by omega) hj hR
    have hlt : (L.take (i + 1) ++ L.drop j).length < n₀ := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    exact hmin _ hlt hgood
  have hnoStart : ∀ (i : ℕ) (hi : i < L.length), 0 < i → ¬PStart L[i] := by
    intro i hi hi0 hsi
    let L' := L.drop i
    have hL'len : L'.length = L.length - i := List.length_drop
    have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
    have hL'head : L'.head hL'ne = L[i] := by
      rw [List.head_eq_getElem_zero hL'ne]; simp [L']
    have hL'last : L'.getLast hL'ne = L.getLast hL := by
      rw [List.getLast_eq_getElem hL'ne, List.getLast_eq_getElem hL]
      simp only [L', List.getElem_drop, List.length_drop]; congr 1; omega
    have hgood : Good L'.length :=
      ⟨L', hL'ne, rfl, isChain_drop i hch, hL'head ▸ hsi, hL'last ▸ he,
        fun v hmem => hv v (List.mem_of_mem_drop hmem)⟩
    exact hmin L'.length (by omega) hgood
  have hnoEnd : ∀ (i : ℕ) (hi : i < L.length), i + 1 < L.length → ¬PEnd L[i] := by
    intro i hi hilt hei
    let L' := L.take (i + 1)
    have hL'len : L'.length = i + 1 := by simp [L', List.length_take]; omega
    have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len
    have hL'head : L'.head hL'ne = L.head hL := by
      rw [List.head_eq_getElem_zero hL'ne, List.head_eq_getElem_zero hL]; simp [L']
    have hL'last : L'.getLast hL'ne = L[i] := by
      rw [List.getLast_eq_getElem hL'ne]
      simp only [hL'len, L', List.getElem_take, Nat.add_sub_cancel]
    have hgood : Good L'.length :=
      ⟨L', hL'ne, rfl, isChain_take (i + 1) hch, hL'head ▸ hs, hL'last ▸ hei,
        fun v hmem => hv v (List.mem_of_mem_take hmem)⟩
    exact hmin L'.length (by omega) hgood
  exact ⟨L, hL, hnd, hch, hs, he, hv, hnc, hnoStart, hnoEnd⟩

/-! ### Reusable Induced-Tree Builders: Chordless Paths and Leaf Attachment -/

/-- A nonempty `Nodup` list forming a chordless chain in `G` induces a tree. -/
lemma isTree_induce_of_chordless_chain {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} :
    ∀ (L : List α), L ≠ [] → L.Nodup → L.IsChain G.Adj →
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬G.Adj L[i] L[j]) →
      (G.induce ((L.toFinset : Finset α) : Set α)).IsTree
  | [], hne, _, _, _ => (hne rfl).elim
  | [a], _, _, _, _ => by
    have heq : ([a].toFinset : Finset α) = {a} := by ext x; simp
    rw [heq]
    exact isTree_induce_singleton G a
  | a :: b :: t, _, hnd, hch, hnc => by
    have hnd_tail : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_tail : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch_tail : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    have hnc_tail : ∀ (i j : ℕ) (hi : i < (b :: t).length) (hj : j < (b :: t).length),
        i + 1 < j → ¬G.Adj (b :: t)[i] (b :: t)[j] := by
      intro i j hi hj hij
      exact hnc (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
    have hT_tail := isTree_induce_of_chordless_chain (b :: t) (List.cons_ne_nil b t)
      hnd_tail hch_tail hnc_tail
    have hmem_b : b ∈ (b :: t).toFinset := by simp
    have ha_not_fin : a ∉ (b :: t).toFinset := by simpa using ha_not_tail
    have huniq : ∀ ⦃c : α⦄, c ∈ (b :: t).toFinset → G.Adj a c → c = b := by
      intro c hc hac
      have hcL : c ∈ b :: t := List.mem_toFinset.mp hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcL
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        exact hnc 0 (j' + 2) (by simp) (Nat.succ_lt_succ hj) (by omega) hac
    have hT := isTree_induce_insert_of_unique_adj hT_tail ha_not_fin hmem_b hab huniq
    have heq : (a :: b :: t).toFinset = insert a (b :: t).toFinset := List.toFinset_cons
    rw [heq]
    exact hT

/-- Attaching an independent set of private leaves `L` solely to a single vertex `u ∈ T`
preserves being an induced tree. -/
lemma isTree_induce_union_leaves {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {T L : Finset α} {u : α}
    (hT : (G.induce (T : Set α)).IsTree)
    (hu : u ∈ T) (hdisj : Disjoint L T)
    (hLu : ∀ v ∈ L, G.Adj u v)
    (hLuniq : ∀ v ∈ L, ∀ w ∈ T, G.Adj v w → w = u)
    (hLind : G.IsIndepSet (L : Set α)) :
    (G.induce ((T ∪ L : Finset α) : Set α)).IsTree := by
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty]
    exact hT
  | @insert a s has ih =>
    have hdisj_s : Disjoint s T := hdisj.mono_left (Finset.subset_insert a s)
    have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have hT_prev : (G.induce ((T ∪ s : Finset α) : Set α)).IsTree :=
      ih hdisj_s (fun v hv => hLu v (Finset.mem_insert_of_mem hv))
        (fun v hv => hLuniq v (Finset.mem_insert_of_mem hv))
        (hLind.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
    have ha_not : a ∉ T ∪ s := by simp [haT, has]
    have hT_ins := isTree_induce_insert_of_unique_adj hT_prev ha_not
      (Finset.mem_union_left s hu) (hLu a (Finset.mem_insert_self a s)).symm (by
        intro w hw haw
        rcases Finset.mem_union.mp hw with hwT | hws
        · exact hLuniq a (Finset.mem_insert_self a s) w hwT haw
        · exfalso
          exact hLind (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hws)
            (fun h => has (h ▸ hws)) haw)
    have heq : insert a (T ∪ s) = T ∪ insert a s := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    rwa [heq] at hT_ins

/-- Extract a minimum-length chordless path inside a connected component `C` of `G - S`
connecting a neighbor of `x` to a neighbor of `y`. -/
private lemma exists_shortest_path_in_comp
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {x y : α}
    (hx : adjComp G S x C) (hy : adjComp G S y C) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 1 < j → ¬G.Adj P[i] P[j]) ∧
      (∀ v ∈ P, ∃ hv : v ∈ ((S : Set α)ᶜ),
        (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) ∧
      G.Adj x (P.head hP) ∧
      G.Adj y (P.getLast hP) ∧
      (∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬G.Adj x P[i]) ∧
      (∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬G.Adj y P[i]) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have hEx : ∃ (L : List ↥((S : Set α)ᶜ)) (hL : L ≠ []),
      L.IsChain H.Adj ∧ G.Adj x (L.head hL).1 ∧ G.Adj y (L.getLast hL).1 ∧
      ∀ v ∈ L, H.connectedComponentMk v = C := by
    obtain ⟨u, huC, hxu⟩ := hx
    obtain ⟨w, hwC, hyw⟩ := hy
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (huC.trans hwC.symm)
    refine ⟨p.support, p.support_ne_nil, p.isChain_adj_support, ?_, ?_, ?_⟩
    · simpa [SimpleGraph.Walk.head_support] using hxu
    · simpa [SimpleGraph.Walk.getLast_support] using hyw
    · intro z hz
      rw [← huC]
      exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm
  obtain ⟨L, hL, hLnd, hLch, hLs, hLe, hLv, hLnc, hLnoS, hLnoE⟩ :=
    exists_min_chordless_chain H.Adj (fun v => G.Adj x v.1) (fun v => G.Adj y v.1)
      (fun v => H.connectedComponentMk v = C) hEx
  let P : List α := L.map Subtype.val
  have hP : P ≠ [] := by intro h; exact hL (List.map_eq_nil_iff.mp h)
  refine ⟨P, hP, hLnd.map Subtype.val_injective, isChain_map_of_imp Subtype.val (fun _ _ h => h) hLch,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    have hi' : i < L.length := by simpa [P] using hi
    have hj' : j < L.length := by simpa [P] using hj
    have hget_i : P[i] = L[i].1 := by simp [P]
    have hget_j : P[j] = L[j].1 := by simp [P]
    rw [hget_i, hget_j]
    exact hLnc i j hi' hj' hij
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    exact ⟨z.2, hLv z hz⟩
  · have : P.head hP = (L.head hL).1 := by
      rw [List.head_eq_getElem_zero hP, List.head_eq_getElem_zero hL]; simp [P]
    rw [this]; exact hLs
  · have : P.getLast hP = (L.getLast hL).1 := by
      rw [List.getLast_eq_getElem hP, List.getLast_eq_getElem hL]; simp [P]
    rw [this]; exact hLe
  · intro i hi hi0
    have hi' : i < L.length := by simpa [P] using hi
    have hget_i : P[i] = L[i].1 := by simp [P]
    rw [hget_i]
    exact hLnoS i hi' hi0
  · intro i hi hilt
    have hi' : i < L.length := by simpa [P] using hi
    have hilt' : i + 1 < L.length := by simpa [P] using hilt
    have hget_i : P[i] = L[i].1 := by simp [P]
    rw [hget_i]
    exact hLnoE i hi' hilt'

/-- Expand a nonempty `Nodup` chordless chain `W` of vertices in `S` into a chordless `G`-chain `P`
starting at `W.head`, ending at `W.getLast`, of length `≥ W.length`, whose vertices outside `S`
all lie in components touching consecutive pairs of `W`. -/
lemma expand_aux_chain
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (W : List α) (hWne : W ≠ []) (hWS : ∀ w ∈ W, w ∈ S) (hWnd : W.Nodup)
    (hWstep : ∀ (i : ℕ) (hi : i + 1 < W.length),
      G.Adj W[i] W[i + 1] ∨ ∃ C, adjComp G S W[i] C ∧ adjComp G S W[i + 1] C)
    (hWnc : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i + 1 < j →
      ¬G.Adj W[i] W[j] ∧ ∀ C, ¬(adjComp G S W[i] C ∧ adjComp G S W[j] C)) :
    ∃ (P : List α) (hPne : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 1 < j → ¬G.Adj P[i] P[j]) ∧
      W.length ≤ P.length ∧
      P.head hPne = W.head hWne ∧
      P.getLast hPne = W.getLast hWne ∧
      (∀ v ∈ P, v ∈ W ∨ ∃ (hv : v ∈ ((S : Set α)ᶜ)) (t : ℕ) (ht : t + 1 < W.length),
        let C := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩
        adjComp G S W[t] C ∧ adjComp G S W[t + 1] C) ∧
      (W.length = 2 → ¬G.Adj (W.head hWne) (W.getLast hWne) → 3 ≤ P.length) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  induction W with
  | nil => exact (hWne rfl).elim
  | cons a tail ih =>
    cases tail with
    | nil =>
      refine ⟨[a], List.cons_ne_nil a [], List.nodup_singleton a, List.isChain_singleton a,
        ?_, le_rfl, rfl, rfl, ?_, by simp⟩
      · intro i j hi hj hij; simp at hi hj; omega
      · intro v hv; left; exact hv
    | cons b rest =>
      have htail_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
      have htail_S : ∀ w ∈ b :: rest, w ∈ S := fun w hw => hWS w (List.mem_cons_of_mem a hw)
      have htail_nd : (b :: rest).Nodup := (List.nodup_cons.mp hWnd).2
      have ha_not_tail : a ∉ b :: rest := (List.nodup_cons.mp hWnd).1
      have htail_step : ∀ (i : ℕ) (hi : i + 1 < (b :: rest).length),
          G.Adj (b :: rest)[i] (b :: rest)[i + 1] ∨
            ∃ C, adjComp G S (b :: rest)[i] C ∧ adjComp G S (b :: rest)[i + 1] C := by
        intro i hi
        exact hWstep (i + 1) (Nat.succ_lt_succ hi)
      have htail_nc : ∀ (i j : ℕ) (hi : i < (b :: rest).length) (hj : j < (b :: rest).length),
          i + 1 < j →
          ¬G.Adj (b :: rest)[i] (b :: rest)[j] ∧
            ∀ C, ¬(adjComp G S (b :: rest)[i] C ∧ adjComp G S (b :: rest)[j] C) := by
        intro i j hi hj hij
        exact hWnc (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
      obtain ⟨P', hP'ne, hP'nd, hP'ch, hP'nc, hP'len, hP'head, hP'last, hP'mem, _⟩ :=
        ih htail_ne htail_S htail_nd htail_step htail_nc
      have hP'0 : P'[0]'(List.length_pos_of_ne_nil hP'ne) = b := by
        rw [← List.head_eq_getElem_zero hP'ne]; exact hP'head
      have ha_no_P'_gt0 : ∀ (j : ℕ) (hj : j < P'.length), 0 < j → ¬G.Adj a P'[j] := by
        intro j hj hj0 haj
        have hmem := hP'mem P'[j] (List.getElem_mem hj)
        rcases hmem with hW' | ⟨hv, t, ht, _, hCt1⟩
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hW'
          cases idx with
          | zero =>
            have heq : P'[j] = P'[0]'(List.length_pos_of_ne_nil hP'ne) := by
              rw [hP'0]; exact hget.symm
            have := (List.Nodup.getElem_inj_iff hP'nd).mp heq
            omega
          | succ idx' =>
            have hnc := (hWnc 0 (idx' + 2) (by simp) (Nat.succ_lt_succ hidx) (by omega)).1
            exact hnc (by simpa [hget] using haj)
        · have haC : adjComp G S a (H.connectedComponentMk ⟨P'[j], hv⟩) :=
            ⟨⟨P'[j], hv⟩, rfl, haj⟩
          have hnc := (hWnc 0 (t + 2) (by simp) (Nat.succ_lt_succ ht) (by omega)).2
            (H.connectedComponentMk ⟨P'[j], hv⟩)
          exact hnc ⟨haC, hCt1⟩
      have ha_not_P' : a ∉ P' := by
        intro haP'
        rcases hP'mem a haP' with haT | ⟨hv, _, _, _, _⟩
        · exact ha_not_tail haT
        · exact hv (hWS a (List.mem_cons_self ..))
      by_cases hab : G.Adj a b
      · let P := a :: P'
        have hPne : P ≠ [] := List.cons_ne_nil a P'
        have hPch : P.IsChain G.Adj := by
          cases hP'eq : P' with
          | nil => exact (hP'ne hP'eq).elim
          | cons p0 ps =>
            have hp0 : p0 = b := by
              have := hP'head
              simp [hP'eq] at this
              exact this
            dsimp only [P]
            rw [hP'eq, List.isChain_cons_cons]
            exact ⟨hp0 ▸ hab, hP'eq ▸ hP'ch⟩
        have hPnc : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
            i + 1 < j → ¬G.Adj P[i] P[j] := by
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              exact ha_no_P'_gt0 j' (Nat.lt_of_succ_lt_succ hj) (by omega)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hP'nc i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
        refine ⟨P, hPne, List.nodup_cons.mpr ⟨ha_not_P', hP'nd⟩, hPch, hPnc,
          ?_, rfl, ?_, ?_, ?_⟩
        · simp only [P, List.length_cons] at hP'len ⊢
          omega
        · simp [P, List.getLast_cons hP'ne, hP'last]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hvP'
          · left; exact List.mem_cons_self ..
          · rcases hP'mem v hvP' with hW' | ⟨hvS, t, ht, hCt, hCt1⟩
            · left; exact List.mem_cons_of_mem a hW'
            · right; exact ⟨hvS, t + 1, Nat.succ_lt_succ ht, hCt, hCt1⟩
        · intro hlen hnadj
          have hrest : rest = [] := by simp at hlen; exact hlen
          subst hrest
          exact (hnadj hab).elim
      · have hC0_ex : ∃ C, adjComp G S a C ∧ adjComp G S b C := by
          rcases hWstep 0 (by simp) with hadj | hC
          · exact (hab hadj).elim
          · exact hC
        obtain ⟨C₀, haC₀, hbC₀⟩ := hC0_ex
        obtain ⟨Q, hQne, hQnd, hQch, hQnc, hQinC, haQhead, hbQlast, hQnoA, hQnoB⟩ :=
          exists_shortest_path_in_comp G S C₀ haC₀ hbC₀
        have hQ_not_S : ∀ q ∈ Q, q ∉ S := fun q hq => (hQinC q hq).choose
        have hQ_disj_P' : ∀ q ∈ Q, q ∉ P' := by
          intro q hq hqP'
          rcases hP'mem q hqP' with hqW | ⟨hv, t, ht, _, hCt1⟩
          · exact hQ_not_S q hq (htail_S q hqW)
          · obtain ⟨hvq, hmkq⟩ := hQinC q hq
            have hCeq : H.connectedComponentMk ⟨q, hv⟩ = C₀ := by
              have : (⟨q, hv⟩ : ↥((S : Set α)ᶜ)) = ⟨q, hvq⟩ := Subtype.ext rfl
              rw [this]; exact hmkq
            rw [hCeq] at hCt1
            exact (hWnc 0 (t + 2) (by simp) (Nat.succ_lt_succ ht) (by omega)).2 C₀ ⟨haC₀, hCt1⟩
        have hQ_no_P'_gt0 : ∀ q ∈ Q, ∀ (j : ℕ) (hj : j < P'.length), 0 < j → ¬G.Adj q P'[j] := by
          intro q hq j hj hj0 hqPj
          obtain ⟨hvq, hmkq⟩ := hQinC q hq
          rcases hP'mem P'[j] (List.getElem_mem hj) with hW' | ⟨hv, t, ht, _, hCt1⟩
          · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hW'
            cases idx with
            | zero =>
              have heq : P'[j] = P'[0]'(List.length_pos_of_ne_nil hP'ne) := by
                rw [hP'0]; exact hget.symm
              have := (List.Nodup.getElem_inj_iff hP'nd).mp heq
              omega
            | succ idx' =>
              have hC_idx : adjComp G S ((a :: b :: rest)[idx' + 2]'(Nat.succ_lt_succ hidx)) C₀ := by
                refine ⟨⟨q, hvq⟩, hmkq, ?_⟩
                simpa [hget] using hqPj.symm
              exact (hWnc 0 (idx' + 2) (by simp) (Nat.succ_lt_succ hidx) (by omega)).2 C₀
                ⟨haC₀, hC_idx⟩
          · have hCeq : C₀ = H.connectedComponentMk ⟨P'[j], hv⟩ := by
              rw [← hmkq]
              exact SimpleGraph.ConnectedComponent.eq.mpr
                (show H.Adj ⟨q, hvq⟩ ⟨P'[j], hv⟩ from hqPj).reachable
            rw [← hCeq] at hCt1
            exact (hWnc 0 (t + 2) (by simp) (Nat.succ_lt_succ ht) (by omega)).2 C₀ ⟨haC₀, hCt1⟩
        let P : List α := a :: (Q ++ P')
        have hPne : P ≠ [] := List.cons_ne_nil a _
        have ha_not_Q : a ∉ Q := fun haQ => hQ_not_S a haQ (hWS a (List.mem_cons_self ..))
        have hQP'_nd : (Q ++ P').Nodup :=
          List.nodup_append.mpr ⟨hQnd, hP'nd, fun q hq p hp heq => hQ_disj_P' q hq (heq ▸ hp)⟩
        have hPnd : P.Nodup := List.nodup_cons.mpr ⟨by simp [ha_not_Q, ha_not_P'], hQP'_nd⟩
        have hQP'_ch : (Q ++ P').IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hQch, hP'ch, ?_⟩
          intro x hx y hy
          rw [Option.mem_def, List.getLast?_eq_some_getLast hQne] at hx
          rw [Option.mem_def, List.head?_eq_some_head hP'ne] at hy
          rw [← Option.some.inj hx, ← Option.some.inj hy, hP'head]
          exact hbQlast.symm
        have hPch : P.IsChain G.Adj := by
          cases hQeq : Q with
          | nil => exact (hQne hQeq).elim
          | cons q0 qs =>
            dsimp only [P]
            rw [hQeq, List.cons_append, List.isChain_cons_cons]
            refine ⟨?_, ?_⟩
            · have : q0 = Q.head hQne := by simp [hQeq]
              rwa [this]
            · simpa [hQeq] using hQP'_ch
        have hPnc : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
            i + 1 < j → ¬G.Adj P[i] P[j] := by
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have hj'_lt : j' < (Q ++ P').length := Nat.lt_of_succ_lt_succ hj
              change ¬G.Adj a (Q ++ P')[j']
              by_cases hltQ : j' < Q.length
              · rw [List.getElem_append_left hltQ]
                exact hQnoA j' hltQ (by omega)
              · rw [List.getElem_append_right (Nat.not_lt.mp hltQ)]
                have hidx : j' - Q.length < P'.length := by simp at hj'_lt; omega
                by_cases h0 : j' - Q.length = 0
                · simp only [h0, hP'0]
                  exact hab
                · exact ha_no_P'_gt0 (j' - Q.length) hidx (by omega)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              have hi'_lt : i' < (Q ++ P').length := Nat.lt_of_succ_lt_succ hi
              have hj'_lt : j' < (Q ++ P').length := Nat.lt_of_succ_lt_succ hj
              change ¬G.Adj (Q ++ P')[i'] (Q ++ P')[j']
              by_cases hiQ : i' < Q.length
              · rw [List.getElem_append_left hiQ]
                by_cases hjQ : j' < Q.length
                · rw [List.getElem_append_left hjQ]
                  exact hQnc i' j' hiQ hjQ (by omega)
                · rw [List.getElem_append_right (Nat.not_lt.mp hjQ)]
                  have hidx : j' - Q.length < P'.length := by simp at hj'_lt; omega
                  by_cases h0 : j' - Q.length = 0
                  · simp only [h0, hP'0]
                    intro hadj
                    exact hQnoB i' hiQ (by omega) hadj.symm
                  · exact hQ_no_P'_gt0 Q[i'] (List.getElem_mem hiQ) (j' - Q.length) hidx (by omega)
              · rw [List.getElem_append_right (Nat.not_lt.mp hiQ)]
                have hjQ : ¬j' < Q.length := by omega
                rw [List.getElem_append_right (Nat.not_lt.mp hjQ)]
                exact hP'nc (i' - Q.length) (j' - Q.length) (by simp at hi'_lt; omega)
                  (by simp at hj'_lt; omega) (by omega)
        have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
        refine ⟨P, hPne, hPnd, hPch, hPnc, ?_, rfl, ?_, ?_, ?_⟩
        · simp only [P, List.length_cons, List.length_append] at *
          omega
        · have hQP'_ne : Q ++ P' ≠ [] := List.append_ne_nil_of_right_ne_nil Q hP'ne
          have hlast_QP' : (Q ++ P').getLast hQP'_ne = P'.getLast hP'ne := by simp [hP'ne]
          dsimp only [P]
          rw [List.getLast_cons hQP'_ne, hlast_QP', hP'last]
          simp [List.getLast_cons htail_ne]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hvQP'
          · left; exact List.mem_cons_self ..
          · rcases List.mem_append.mp hvQP' with hvQ | hvP'
            · right
              obtain ⟨hvS, hmk⟩ := hQinC v hvQ
              refine ⟨hvS, 0, by simp, ?_, ?_⟩
              · change adjComp G S a _; rw [hmk]; exact haC₀
              · change adjComp G S b _; rw [hmk]; exact hbC₀
            · rcases hP'mem v hvP' with hW' | ⟨hvS, t, ht, hCt, hCt1⟩
              · left; exact List.mem_cons_of_mem a hW'
              · right; exact ⟨hvS, t + 1, Nat.succ_lt_succ ht, hCt, hCt1⟩
        · intro _ _
          have hP'len1 : 1 ≤ P'.length := List.length_pos_of_ne_nil hP'ne
          simp only [P, List.length_cons, List.length_append]
          omega

/-- Attach two disjoint sets of private component-leaves to the two ends of an expanded chain `W`,
obtaining the induced-tree size lower bound `W.length + Lx.card + Ly.card ≤ largestInducedTreeSize G`. -/
lemma chain_with_end_leaves_le_tree
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (W : List α) (hWne : W ≠ []) (hWS : ∀ w ∈ W, w ∈ S) (hWnd : W.Nodup)
    (hWstep : ∀ (i : ℕ) (hi : i + 1 < W.length),
      G.Adj W[i] W[i + 1] ∨ ∃ C, adjComp G S W[i] C ∧ adjComp G S W[i + 1] C)
    (hWnc : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i + 1 < j →
      ¬G.Adj W[i] W[j] ∧ ∀ C, ¬(adjComp G S W[i] C ∧ adjComp G S W[j] C))
    (Lx Ly : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hdisjL : Disjoint Lx Ly)
    (hLx_head : ∀ C ∈ Lx, adjComp G S (W.head hWne) C)
    (hLx_other : ∀ C ∈ Lx, ∀ (i : ℕ) (hi : i < W.length), 0 < i → ¬adjComp G S W[i] C)
    (hLy_last : ∀ C ∈ Ly, adjComp G S (W.getLast hWne) C)
    (hLy_other : ∀ C ∈ Ly, ∀ (i : ℕ) (hi : i < W.length), i + 1 < W.length → ¬adjComp G S W[i] C) :
    (W.length + Lx.card + Ly.card ≤ largestInducedTreeSize G) ∧
      (W.length = 2 → ¬G.Adj (W.head hWne) (W.getLast hWne) →
        3 + Lx.card + Ly.card ≤ largestInducedTreeSize G) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hcomp_sep : ∀ (v w : ↥((S : Set α)ᶜ)),
      H.connectedComponentMk v ≠ H.connectedComponentMk w → v.1 ≠ w.1 ∧ ¬G.Adj v.1 w.1 := by
    intro v w hne
    refine ⟨fun heq => hne (congrArg H.connectedComponentMk (Subtype.ext heq)), fun hadj => ?_⟩
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj v w from hadj).reachable)
  obtain ⟨P, hPne, hPnd, hPch, hPnc, hPlen, hPhead, hPlast, hPmem, hPlen3⟩ :=
    expand_aux_chain G S W hWne hWS hWnd hWstep hWnc
  let x := W.head hWne
  let y := W.getLast hWne
  let repX (C : Comp) : α := if hC : adjComp G S x C then hC.choose.1 else x
  let repY (C : Comp) : α := if hC : adjComp G S y C then hC.choose.1 else y
  have hrepX : ∀ {C : Comp}, C ∈ Lx →
      ∃ v : ↥((S : Set α)ᶜ), repX C = v.1 ∧ H.connectedComponentMk v = C ∧ G.Adj x v.1 := by
    intro C hC
    have hadj : adjComp G S x C := hLx_head C hC
    exact ⟨hadj.choose, by simp [repX, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
  have hrepY : ∀ {C : Comp}, C ∈ Ly →
      ∃ v : ↥((S : Set α)ᶜ), repY C = v.1 ∧ H.connectedComponentMk v = C ∧ G.Adj y v.1 := by
    intro C hC
    have hadj : adjComp G S y C := hLy_last C hC
    exact ⟨hadj.choose, by simp [repY, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
  let A : Finset α := Lx.image repX
  let B : Finset α := Ly.image repY
  have hinjX : Set.InjOn repX (Lx : Set Comp) := by
    intro C₁ hC₁ C₂ hC₂ heq
    by_contra hne
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepX hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
  have hinjY : Set.InjOn repY (Ly : Set Comp) := by
    intro C₁ hC₁ C₂ hC₂ heq
    by_contra hne
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepY hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
  have hAcard : A.card = Lx.card := Finset.card_image_of_injOn hinjX
  have hBcard : B.card = Ly.card := Finset.card_image_of_injOn hinjY
  have hA_disj_P : Disjoint A P.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha haP
    obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hr, hmk, _⟩ := hrepX hCL
    rcases hPmem (repX C) (List.mem_toFinset.mp haP) with hW | ⟨hv, t, ht, _, hCt1⟩
    · exact v.2 (hr ▸ hWS _ hW)
    · have hCeq : H.connectedComponentMk ⟨repX C, hv⟩ = C := by
        have : (⟨repX C, hv⟩ : ↥((S : Set α)ᶜ)) = v := Subtype.ext hr
        rw [this]; exact hmk
      rw [hCeq] at hCt1
      exact hLx_other C hCL (t + 1) ht (by omega) hCt1
  have hA_uniq : ∀ a ∈ A, ∀ w ∈ P.toFinset, G.Adj a w → w = x := by
    intro a ha w hw haw
    obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hr, hmk, _⟩ := hrepX hCL
    rcases hPmem w (List.mem_toFinset.mp hw) with hW | ⟨hv, t, ht, _, hCt1⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hW
      cases i with
      | zero => exact (List.head_eq_getElem_zero hWne).symm
      | succ i' =>
        exfalso
        exact hLx_other C hCL (i' + 1) hi (by omega) ⟨v, hmk, by rw [← hr]; exact haw.symm⟩
    · exfalso
      have hvw : G.Adj v.1 w := by rw [← hr]; exact haw
      have hCeq : C = H.connectedComponentMk ⟨w, hv⟩ := by
        rw [← hmk]
        exact SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj v ⟨w, hv⟩ from hvw).reachable
      rw [← hCeq] at hCt1
      exact hLx_other C hCL (t + 1) ht (by omega) hCt1
  have hA_ind : G.IsIndepSet (A : Set α) := by
    intro a ha b hb hne hadj
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hCne : C₁ ≠ C₂ := fun h => hne (congrArg repX h)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepX hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
  have hB_disj_P : Disjoint B P.toFinset := by
    rw [Finset.disjoint_left]
    intro b hb hbP
    obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hr, hmk, _⟩ := hrepY hCL
    rcases hPmem (repY C) (List.mem_toFinset.mp hbP) with hW | ⟨hv, t, ht, hCt, _⟩
    · exact v.2 (hr ▸ hWS _ hW)
    · have hCeq : H.connectedComponentMk ⟨repY C, hv⟩ = C := by
        have : (⟨repY C, hv⟩ : ↥((S : Set α)ᶜ)) = v := Subtype.ext hr
        rw [this]; exact hmk
      rw [hCeq] at hCt
      exact hLy_other C hCL t (by omega) ht hCt
  have hB_disj_A : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro b hbB hbA
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hbB
    obtain ⟨C₂, hC₂, heq⟩ := Finset.mem_image.mp hbA
    have hCne : C₁ ≠ C₂ := fun h => Finset.disjoint_right.mp hdisjL hC₁ (h ▸ hC₂)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).1 (hr₁.symm.trans (heq.symm.trans hr₂))
  have hB_no_A : ∀ b ∈ B, ∀ a ∈ A, ¬G.Adj b a := by
    intro b hb a ha hba
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp ha
    have hCne : C₁ ≠ C₂ := fun h => Finset.disjoint_right.mp hdisjL hC₁ (h ▸ hC₂)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 (by rw [← hr₁, ← hr₂]; exact hba)
  have hB_uniq : ∀ b ∈ B, ∀ w ∈ P.toFinset ∪ A, G.Adj b w → w = y := by
    intro b hb w hw hbw
    rcases Finset.mem_union.mp hw with hwP | hwA
    · obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hr, hmk, _⟩ := hrepY hCL
      rcases hPmem w (List.mem_toFinset.mp hwP) with hW | ⟨hv, t, ht, hCt, _⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hW
        by_cases hil : i + 1 < W.length
        · exfalso
          exact hLy_other C hCL i hi hil ⟨v, hmk, by rw [← hr]; exact hbw.symm⟩
        · have hi_eq : i = W.length - 1 := by omega
          subst hi_eq
          exact (List.getLast_eq_getElem hWne).symm
      · exfalso
        have hvw : G.Adj v.1 w := by rw [← hr]; exact hbw
        have hCeq : C = H.connectedComponentMk ⟨w, hv⟩ := by
          rw [← hmk]
          exact SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj v ⟨w, hv⟩ from hvw).reachable
        rw [← hCeq] at hCt
        exact hLy_other C hCL t (by omega) ht hCt
    · exact (hB_no_A b hb w hwA hbw).elim
  have hB_ind : G.IsIndepSet (B : Set α) := by
    intro a ha b hb hne hadj
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hCne : C₁ ≠ C₂ := fun h => hne (congrArg repY h)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hC₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepY hC₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
  have hT_P : (G.induce ((P.toFinset : Finset α) : Set α)).IsTree :=
    isTree_induce_of_chordless_chain P hPne hPnd hPch hPnc
  have hxP : x ∈ P.toFinset := by
    rw [List.mem_toFinset]; dsimp only [x]; rw [← hPhead]; exact List.head_mem hPne
  have hyP : y ∈ P.toFinset := by
    rw [List.mem_toFinset]; dsimp only [y]; rw [← hPlast]; exact List.getLast_mem hPne
  have hT_PA : (G.induce (((P.toFinset ∪ A : Finset α)) : Set α)).IsTree :=
    isTree_induce_union_leaves hT_P hxP hA_disj_P (fun a ha => by
      obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hr, _, hadj⟩ := hrepX hCL
      rw [hr]; exact hadj) hA_uniq hA_ind
  have hT_PAB : (G.induce ((((P.toFinset ∪ A) ∪ B : Finset α)) : Set α)).IsTree :=
    isTree_induce_union_leaves hT_PA (Finset.mem_union_left A hyP)
      (Finset.disjoint_union_right.mpr ⟨hB_disj_P, hB_disj_A⟩)
      (fun b hb => by
        obtain ⟨C, hCL, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨v, hr, _, hadj⟩ := hrepY hCL
        rw [hr]; exact hadj)
      hB_uniq hB_ind
  have hle := card_le_largestInducedTreeSize hT_PAB
  have hcard : ((P.toFinset ∪ A) ∪ B).card = P.length + Lx.card + Ly.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hB_disj_P, hB_disj_A⟩).symm,
      Finset.card_union_of_disjoint hA_disj_P.symm, List.toFinset_card_of_nodup hPnd, hAcard, hBcard]
  rw [hcard] at hle
  exact ⟨by omega, fun hlen2 hnadj => by have := hPlen3 hlen2 hnadj; omega⟩

/-! ### Auxiliary Algebra Helpers -/

private lemma nat_shortfall_bound {k sp c : ℕ} (_hc : c ≤ sp) :
    k * (sp - c) ≤ c * (sp - c) + sp * (k - c) := by
  by_cases h : k ≤ c
  · have h1 : k * (sp - c) ≤ c * (sp - c) := Nat.mul_le_mul_right (sp - c) h
    omega
  · have hlt : c ≤ k := by omega
    have hsplit : k * (sp - c) = c * (sp - c) + (k - c) * (sp - c) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hlt]
    have hle : (k - c) * (sp - c) ≤ (k - c) * sp := Nat.mul_le_mul_left (k - c) (Nat.sub_le sp c)
    rw [hsplit, Nat.mul_comm sp (k - c)]
    omega

private lemma card_filter_add_card_filter_not' {β : Type*} (t : Finset β) (p : β → Prop)
    [DecidablePred p] :
    (t.filter p).card + (t.filter (fun x => ¬p x)).card = t.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ t, ((if p x then 1 else 0) + (if ¬p x then 1 else 0))
      = ∑ _x ∈ t, 1 := Finset.sum_congr rfl (fun x _ => by split_ifs <;> omega)
    _ = t.card := by simp

/-! ### Sharpened Universal Disjoint-Neighborhood Bound (All `k ≥ 1`) -/

/-- Lower bound on the size of a tree built along a chordless chain
with private sets of columns at its two ends. -/
def BranchChainBound {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (V : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ) : Prop :=
  ∀ (W : List α) (hWne : W ≠ []) (_hWS : ∀ w ∈ W, w ∈ S) (_hWnd : W.Nodup)
    (_hWstep : ∀ (i : ℕ) (hi : i + 1 < W.length),
      G.Adj W[i] W[i + 1] ∨ ∃ C, adjComp G S W[i] C ∧ adjComp G S W[i + 1] C)
    (_hWnc : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i + 1 < j →
      ¬G.Adj W[i] W[j] ∧ ∀ C, ¬(adjComp G S W[i] C ∧ adjComp G S W[j] C))
    (Lx Ly : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (_hdisjL : Disjoint Lx Ly)
    (_hLx_head : ∀ C ∈ Lx, adjComp G S (W.head hWne) C)
    (_hLx_other : ∀ C ∈ Lx, ∀ (i : ℕ) (hi : i < W.length), 0 < i → ¬adjComp G S W[i] C)
    (_hLy_last : ∀ C ∈ Ly, adjComp G S (W.getLast hWne) C)
    (_hLy_other : ∀ C ∈ Ly, ∀ (i : ℕ) (hi : i < W.length), i + 1 < W.length → ¬adjComp G S W[i] C),
    (W.length + V Lx + V Ly ≤ largestInducedTreeSize G) ∧
      (W.length = 2 → ¬G.Adj (W.head hWne) (W.getLast hWne) →
        3 + V Lx + V Ly ≤ largestInducedTreeSize G)

open scoped Classical in
/-- The shortest-row-chain argument works for any additive measure of
components if private columns can be attached with that measure. -/
theorem componentNeighborhood_measure
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected)
    {k m : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α)
    (V : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hmono : ∀ {A B}, A ⊆ B → V A ≤ V B)
    (hadd : ∀ {A B}, Disjoint A B → V (A ∪ B) = V A + V B)
    (hsplit : ∀ A B, V (A ∩ B) + V (A \ B) = V A)
    (hchain : BranchChainBound G S V)
    (hMmax : ∀ z ∈ S, V (compNbhd G S z) ≤ m) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ∨ (compNbhd G S x ∩ compNbhd G S y).Nonempty) →
      V (compNbhd G S x \ compNbhd G S y) + V (compNbhd G S y \ compNbhd G S x) ≤ k) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → (compNbhd G S x ∩ compNbhd G S y).Nonempty →
      V (compNbhd G S x \ compNbhd G S y) + V (compNbhd G S y \ compNbhd G S x) ≤ k - 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (compNbhd G S x) (compNbhd G S y) →
      V (compNbhd G S x) + V (compNbhd G S y) ≤ (k - 1) + m ∧
      (m = k + 1 → V (compNbhd G S x) = k + 1 → V (compNbhd G S y) + 1 = k →
        ∃ z ∈ S, V (compNbhd G S z) = k + 1 ∧ ¬ Disjoint (compNbhd G S z) (compNbhd G S y))) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let M (x : α) := compNbhd G S x
  -- Part 1 & 2: Symmetric-difference bound for adjacent or intersecting pairs `x, y ∈ S`.
  have hsymm_pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ∨ (M x ∩ M y).Nonempty) →
      V (M x \ M y) + V (M y \ M x) ≤ k ∧
      (¬G.Adj x y → V (M x \ M y) + V (M y \ M x) ≤ k - 1) := by
    intro x hx y hy hxy_ne hstep
    let W : List α := [x, y]
    have hWne : W ≠ [] := List.cons_ne_nil x [y]
    have hWS : ∀ w ∈ W, w ∈ S := by
      intro w hw; simp [W] at hw; rcases hw with rfl | rfl <;> assumption
    have hWnd : W.Nodup := by simp [W, hxy_ne]
    have hWstep : ∀ (i : ℕ) (hi : i + 1 < W.length),
        G.Adj W[i] W[i + 1] ∨ ∃ C, adjComp G S W[i] C ∧ adjComp G S W[i + 1] C := by
      intro i hi
      have hi0 : i = 0 := by simp [W] at hi; omega
      subst hi0
      rcases hstep with hadj | ⟨C, hC⟩
      · exact Or.inl hadj
      · exact Or.inr ⟨C, mem_compNbhd.mp (Finset.mem_inter.mp hC).1,
          mem_compNbhd.mp (Finset.mem_inter.mp hC).2⟩
    have hWnc : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i + 1 < j →
        ¬G.Adj W[i] W[j] ∧ ∀ C, ¬(adjComp G S W[i] C ∧ adjComp G S W[j] C) := by
      intro i j hi hj hij; simp [W] at hi hj; omega
    have hdisj : Disjoint (M x \ M y) (M y \ M x) := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      exact (Finset.mem_sdiff.mp hC1).2 (Finset.mem_sdiff.mp hC2).1
    obtain ⟨hb1, hb2⟩ := hchain W hWne hWS hWnd
      hWstep hWnc (M x \ M y) (M y \ M x) hdisj
      (fun C hC => mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1)
      (fun C hC i hi hi0 => by
        have hi1 : i = 1 := by simp [W] at hi; omega
        subst hi1
        exact fun h => (Finset.mem_sdiff.mp hC).2 (mem_compNbhd.mpr h))
      (fun C hC => mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1)
      (fun C hC i hi hilt => by
        have hi0 : i = 0 := by simp [W] at hilt; omega
        subst hi0
        exact fun h => (Finset.mem_sdiff.mp hC).2 (mem_compNbhd.mpr h))
    have hWlen2 : W.length = 2 := rfl
    have hWhead_eq : W.head hWne = x := rfl
    have hWlast_eq : W.getLast hWne = y := rfl
    rw [hWlen2] at hb1
    exact ⟨by omega, fun hnadj => by
      have h3 := hb2 hWlen2 (by rw [hWhead_eq, hWlast_eq]; exact hnadj)
      omega⟩
  -- Part 3: Auxiliary graph `AuxH` on `S`.
  let AuxH : SimpleGraph {x : α // x ∈ S} :=
    { Adj := fun a b => a ≠ b ∧ (G.Adj a.1 b.1 ∨ (M a.1 ∩ M b.1).Nonempty)
      symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun ⟨C, hC⟩ =>
        Or.inr ⟨C, by rw [Finset.inter_comm]; exact hC⟩)⟩⟩
      loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ }
  -- Prove `AuxH` is connected via strong induction on `G`-walk length.
  have hAux_reach : ∀ (a b : {x : α // x ∈ S}), AuxH.Reachable a b := by
    have haux_ind : ∀ (n : ℕ) {u v : α} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v),
        p.length ≤ n → AuxH.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro n
      induction n with
      | zero =>
        intro u v hu hv p hlen
        have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
        have heq : u = v := SimpleGraph.Walk.eq_of_length_eq_zero hp0
        subst heq; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro u v hu hv p hlen
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u d v had p' =>
          by_cases hdS : d ∈ S
          · have hr_tail : AuxH.Reachable ⟨d, hdS⟩ ⟨v, hv⟩ := ih hdS hv p' (by simp at hlen; omega)
            have hadjAux : AuxH.Adj ⟨u, hu⟩ ⟨d, hdS⟩ :=
              ⟨fun h => had.ne (congrArg Subtype.val h), Or.inl had⟩
            exact hadjAux.reachable.trans hr_tail
          · have hex_first : ∀ {z w : α} (q : G.Walk z w) (_hw : w ∈ S) (hz : z ∉ S),
                ∃ (s' : {x : α // x ∈ S}) (q' : G.Walk s'.1 w) (v_last : ↥((S : Set α)ᶜ)),
                  q'.length ≤ q.length ∧
                  H.Reachable ⟨z, hz⟩ v_last ∧
                  G.Adj v_last.1 s'.1 := by
              intro z w q
              induction q with
              | nil => intro hw hz; exact (hz hw).elim
              | @cons z x w hzx q_rest ihq =>
                intro hw hzS
                by_cases hxS : x ∈ S
                · exact ⟨⟨x, hxS⟩, q_rest, ⟨z, hzS⟩, by simp, SimpleGraph.Reachable.refl _, hzx⟩
                · obtain ⟨s', q', v_last, hq'len, hreach, hadj_last⟩ := ihq hw hxS
                  have hzxH : H.Adj ⟨z, hzS⟩ ⟨x, hxS⟩ := hzx
                  exact ⟨s', q', v_last, by simp; omega, hzxH.reachable.trans hreach, hadj_last⟩
            obtain ⟨s', q', v_last, hq'len, hreach_d, hadj_last⟩ := hex_first p' hv hdS
            have hC_eq : H.connectedComponentMk ⟨d, hdS⟩ = H.connectedComponentMk v_last :=
              SimpleGraph.ConnectedComponent.eq.mpr hreach_d
            have hCa : adjComp G S u (H.connectedComponentMk ⟨d, hdS⟩) := ⟨⟨d, hdS⟩, rfl, had⟩
            have hCs' : adjComp G S s'.1 (H.connectedComponentMk ⟨d, hdS⟩) :=
              ⟨v_last, hC_eq.symm, hadj_last.symm⟩
            have hr_tail : AuxH.Reachable s' ⟨v, hv⟩ := ih s'.2 hv q' (by simp at hlen; omega)
            by_cases hus' : (⟨u, hu⟩ : {x : α // x ∈ S}) = s'
            · exact hus' ▸ hr_tail
            · have hadjAux : AuxH.Adj ⟨u, hu⟩ s' :=
                ⟨hus', Or.inr ⟨H.connectedComponentMk ⟨d, hdS⟩,
                  Finset.mem_inter.mpr ⟨mem_compNbhd.mpr hCa, mem_compNbhd.mpr hCs'⟩⟩⟩
              exact hadjAux.reachable.trans hr_tail
    intro a b
    obtain ⟨p⟩ := hG a.1 b.1
    exact haux_ind p.length a.2 b.2 p le_rfl
  refine ⟨fun x hx y hy hne hstep => (hsymm_pair x hx y hy hne hstep).1,
    fun x hx y hy hne hnadj hinter => (hsymm_pair x hx y hy hne (Or.inr hinter)).2 hnadj, ?_⟩
  intro x hx y hy hxy_ne hdisj_xy
  -- Extract a minimum-length chordless chain in `AuxH` from `⟨x, hx⟩` to `⟨y, hy⟩`.
  have hExAux : ∃ (L : List {z : α // z ∈ S}) (hL : L ≠ []),
      L.IsChain AuxH.Adj ∧ L.head hL = ⟨x, hx⟩ ∧ L.getLast hL = ⟨y, hy⟩ ∧ ∀ _ ∈ L, True := by
    obtain ⟨q⟩ := hAux_reach ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨q.support, q.support_ne_nil, q.isChain_adj_support,
      by simp [SimpleGraph.Walk.head_support], by simp [SimpleGraph.Walk.getLast_support],
      fun _ _ => trivial⟩
  obtain ⟨L, hLne, hLnd, hLch, hLhead, hLlast, _, hLnc, _, _⟩ :=
    exists_min_chordless_chain AuxH.Adj (· = ⟨x, hx⟩) (· = ⟨y, hy⟩) (fun _ => True) hExAux
  let W : List α := L.map Subtype.val
  have hWne : W ≠ [] := by intro h; exact hLne (List.map_eq_nil_iff.mp h)
  have hWhead : W.head hWne = x := by
    have : W.head hWne = (L.head hLne).1 := by
      rw [List.head_eq_getElem_zero hWne, List.head_eq_getElem_zero hLne]; simp [W]
    rw [this, hLhead]
  have hWlast : W.getLast hWne = y := by
    have : W.getLast hWne = (L.getLast hLne).1 := by
      rw [List.getLast_eq_getElem hWne, List.getLast_eq_getElem hLne]; simp [W]
    rw [this, hLlast]
  have hWS : ∀ w ∈ W, w ∈ S := by
    intro w hw; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw; exact z.2
  have hWnd : W.Nodup := hLnd.map Subtype.val_injective
  have hW2 : 2 ≤ W.length := by
    have hpos : 1 ≤ W.length := List.length_pos_of_ne_nil hWne
    by_contra hlt
    have hlen1 : W.length = 1 := by omega
    have h0 : W.head hWne = W.getLast hWne := by
      rw [List.head_eq_getElem_zero hWne, List.getLast_eq_getElem hWne]
      congr 1; omega
    exact hxy_ne (hWhead.symm.trans (h0.trans hWlast))
  set r := W.length - 1
  have hr_pos : 1 ≤ r := by omega
  have hWlen : W.length = r + 1 := by omega
  have hW0_eq : W[0]'(by omega) = x := by rw [← List.head_eq_getElem_zero hWne, hWhead]
  have hWr_eq : W[r]'(by omega) = y := by
    simpa [r] using (List.getLast_eq_getElem hWne).symm.trans hWlast
  have hWstep : ∀ (i : ℕ) (hi : i + 1 < W.length),
      G.Adj W[i] W[i + 1] ∨ ∃ C, adjComp G S W[i] C ∧ adjComp G S W[i + 1] C := by
    intro i hi
    have hiL : i + 1 < L.length := by simpa [W] using hi
    have hadj := isChain_getElem_succ hLch i hiL
    have hg1 : W[i] = L[i].1 := by simp [W]
    have hg2 : W[i + 1] = L[i + 1].1 := by simp [W]
    rw [hg1, hg2]
    rcases hadj.2 with hGadj | ⟨C, hC⟩
    · exact Or.inl hGadj
    · exact Or.inr ⟨C, mem_compNbhd.mp (Finset.mem_inter.mp hC).1,
        mem_compNbhd.mp (Finset.mem_inter.mp hC).2⟩
  have hWnc : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length), i + 1 < j →
      ¬G.Adj W[i] W[j] ∧ ∀ C, ¬(adjComp G S W[i] C ∧ adjComp G S W[j] C) := by
    intro i j hi hj hij
    have hiL : i < L.length := by simpa [W] using hi
    have hjL : j < L.length := by simpa [W] using hj
    have hnotAux := hLnc i j hiL hjL hij
    have hne_ij : L[i] ≠ L[j] := fun heq => by
      have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    have hg1 : W[i] = L[i].1 := by simp [W]
    have hg2 : W[j] = L[j].1 := by simp [W]
    rw [hg1, hg2]
    refine ⟨fun hGadj => hnotAux ⟨hne_ij, Or.inl hGadj⟩, fun C ⟨hCi, hCj⟩ =>
      hnotAux ⟨hne_ij, Or.inr ⟨C, Finset.mem_inter.mpr ⟨mem_compNbhd.mpr hCi, mem_compNbhd.mpr hCj⟩⟩⟩⟩
  have hxm : V (M x) ≤ m := hMmax x hx
  have hym : V (M y) ≤ m := hMmax y hy
  by_cases hr1 : r = 1
  · have hW1_eq : W[1]'(by omega) = y := by
      have : r = 1 := hr1
      simpa [this] using hWr_eq
    have hxy_adj : G.Adj x y := by
      rcases hWstep 0 (by omega) with hGadj | ⟨C, hC0, hC1⟩
      · rwa [hW0_eq, hW1_eq] at hGadj
      · exfalso
        rw [hW0_eq] at hC0; rw [hW1_eq] at hC1
        exact Finset.disjoint_left.mp hdisj_xy (mem_compNbhd.mpr hC0) (mem_compNbhd.mpr hC1)
    have hsd := (hsymm_pair x hx y hy hxy_ne (Or.inl hxy_adj)).1
    have hs1 : M x \ M y = M x := Finset.sdiff_eq_self_of_disjoint hdisj_xy
    have hs2 : M y \ M x = M y := Finset.sdiff_eq_self_of_disjoint hdisj_xy.symm
    rw [hs1, hs2] at hsd
    show V (M x) + V (M y) ≤ k - 1 + m ∧
      (m = k + 1 → V (M x) = k + 1 → V (M y) + 1 = k →
        ∃ z ∈ S, V (M z) = k + 1 ∧ ¬ Disjoint (M z) (M y))
    exact ⟨by omega, fun _ _ _ => by omega⟩
  have hr2 : 2 ≤ r := by omega
  have h1_lt : 1 < W.length := by omega
  have hr1_lt : r - 1 < W.length := by omega
  let w1 := W[1]
  let wr1 := W[r - 1]
  have hLx_disj_Ly : Disjoint (M x \ M w1) (M y \ M wr1) :=
    hdisj_xy.mono Finset.sdiff_subset Finset.sdiff_subset
  have hstep1_tree := (hchain W hWne hWS hWnd
    hWstep hWnc (M x \ M w1) (M y \ M wr1) hLx_disj_Ly
    (fun C hC => by rw [hWhead]; exact mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1)
    (fun C hC i hi hi0 => by
      by_cases hi1 : i = 1
      · subst hi1
        exact fun h => (Finset.mem_sdiff.mp hC).2 (mem_compNbhd.mpr h)
      · intro hCi
        have hC0 : adjComp G S (W[0]'(by omega)) C := by
          rw [hW0_eq]; exact mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1
        exact (hWnc 0 i (by omega) hi (by omega)).2 C ⟨hC0, hCi⟩)
    (fun C hC => by rw [hWlast]; exact mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1)
    (fun C hC i hi hilt => by
      by_cases hir1 : i = r - 1
      · subst hir1
        exact fun h => (Finset.mem_sdiff.mp hC).2 (mem_compNbhd.mpr h)
      · intro hCi
        have hCr : adjComp G S (W[r]'(by omega)) C := by
          rw [hWr_eq]; exact mem_compNbhd.mp (Finset.mem_sdiff.mp hC).1
        exact (hWnc i r hi (by omega) (by omega)).2 C ⟨hCi, hCr⟩)).1
  have hstep1 : r + 1 + V (M x \ M w1) + V (M y \ M wr1) ≤ k + 2 := by
    rw [hWlen] at hstep1_tree; omega
  have hsplit_x : V (M x) = V (M x \ M w1) + V (M x ∩ M w1) := by
    rw [add_comm]; exact (hsplit (M x) (M w1)).symm
  have hsplit_y : V (M y) = V (M y \ M wr1) + V (M y ∩ M wr1) := by
    rw [add_comm]; exact (hsplit (M y) (M wr1)).symm
  show V (M x) + V (M y) ≤ k - 1 + m ∧
      (m = k + 1 → V (M x) = k + 1 → V (M y) + 1 = k →
        ∃ z ∈ S, V (M z) = k + 1 ∧ ¬ Disjoint (M z) (M y))
  by_cases hreq2 : r = 2
  · have hw_eq : wr1 = w1 := by simp only [wr1, w1, hreq2]
    rw [hw_eq] at hsplit_y hstep1
    have hdisj_AB : Disjoint (M x ∩ M w1) (M y ∩ M w1) :=
      hdisj_xy.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : (M x ∩ M w1) ∪ (M y ∩ M w1) ⊆ M w1 :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hAB_le : V (M x ∩ M w1) + V (M y ∩ M w1) ≤ V (M w1) := by
      rw [← hadd hdisj_AB]
      exact hmono hsub
    have hw1_m : V (M w1) ≤ m := hMmax w1 (hWS w1 (List.getElem_mem h1_lt))
    refine ⟨by omega, fun hm hdx hdy => ?_⟩
    refine ⟨w1, hWS w1 (List.getElem_mem h1_lt), by omega, ?_⟩
    intro hd
    have he : W[2]'(by omega) = y := by simpa [hreq2] using hWr_eq
    have hadj : G.Adj w1 y := by
      rcases hWstep 1 (by omega) with ha | ⟨C, hc, hc'⟩
      · rwa [he] at ha
      · rw [he] at hc'
        exact (Finset.disjoint_left.mp hd (mem_compNbhd.mpr hc)
          (mem_compNbhd.mpr hc')).elim
    have hh := (hsymm_pair w1 (hWS _ (List.getElem_mem h1_lt)) y hy hadj.ne
      (Or.inl hadj)).1
    rw [Finset.sdiff_eq_self_of_disjoint hd, Finset.sdiff_eq_self_of_disjoint hd.symm] at hh
    omega
  by_cases hreq3 : r = 3
  · have hw1_mem : w1 ∈ S := hWS w1 (List.getElem_mem h1_lt)
    have hwr1_mem : wr1 ∈ S := hWS wr1 (List.getElem_mem hr1_lt)
    have hw1_ne_wr1 : w1 ≠ wr1 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hWnd).mp heq
      omega
    have hsubA : M x ∩ M w1 ⊆ M w1 \ M wr1 := by
      intro C hC
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hC).2, fun hCwr1 => ?_⟩
      have hC0 : adjComp G S (W[0]'(by omega)) C := by
        rw [hW0_eq]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).1
      exact (hWnc 0 (r - 1) (by omega) hr1_lt (by omega)).2 C ⟨hC0, mem_compNbhd.mp hCwr1⟩
    have hsubB : M y ∩ M wr1 ⊆ M wr1 \ M w1 := by
      intro C hC
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hC).2, fun hCw1 => ?_⟩
      have hCr : adjComp G S (W[r]'(by omega)) C := by
        rw [hWr_eq]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).1
      exact (hWnc 1 r h1_lt (by omega) (by omega)).2 C ⟨mem_compNbhd.mp hCw1, hCr⟩
    have hstep12 : G.Adj w1 wr1 ∨ (M w1 ∩ M wr1).Nonempty := by
      have hst := hWstep 1 (by omega)
      have heq_idx : r - 1 = 2 := by omega
      have hwr1_eq : wr1 = W[2]'(by omega) := by simp only [wr1, heq_idx]
      rw [hwr1_eq]
      rcases hst with hGadj | ⟨C, hC1, hC2⟩
      · exact Or.inl hGadj
      · exact Or.inr ⟨C, Finset.mem_inter.mpr ⟨mem_compNbhd.mpr hC1, mem_compNbhd.mpr hC2⟩⟩
    have hAB_le : V (M x ∩ M w1) + V (M y ∩ M wr1) ≤ k := by
      have h1 := hmono hsubA
      have h2 := hmono hsubB
      have h3 := (hsymm_pair w1 hw1_mem wr1 hwr1_mem hw1_ne_wr1 hstep12).1
      omega
    exact ⟨by omega, fun _ _ _ => by omega⟩
  -- Subcase `r ≥ 4`: interior slice `W' = W[1 .. r-1]`!
  have hr4 : 4 ≤ r := by omega
  let W' : List α := (W.drop 1).take (r - 1)
  have hW'len : W'.length = r - 1 := by
    simp only [W', List.length_take, List.length_drop, hWlen]; omega
  have hW'ne : W' ≠ [] := by intro h; simp [h] at hW'len; omega
  have hW'get : ∀ (i : ℕ) (hi : i < W'.length), W'[i] = W[i + 1]'(by omega) := by
    intro i hi
    simp only [W', List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hW'head : W'.head hW'ne = w1 := by
    rw [List.head_eq_getElem_zero hW'ne, hW'get 0 (by omega)]
  have hW'last : W'.getLast hW'ne = wr1 := by
    rw [List.getLast_eq_getElem hW'ne, hW'get (W'.length - 1) (by omega)]
    congr 1; omega
  have hW'S : ∀ w ∈ W', w ∈ S := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [hW'get i hi]
    exact hWS _ (List.getElem_mem (by omega))
  have hW'nd : W'.Nodup := (hWnd.drop).take
  have hW'step : ∀ (i : ℕ) (hi : i + 1 < W'.length),
      G.Adj W'[i] W'[i + 1] ∨ ∃ C, adjComp G S W'[i] C ∧ adjComp G S W'[i + 1] C := by
    intro i hi
    rw [hW'get i (by omega), hW'get (i + 1) hi]
    exact hWstep (i + 1) (by omega)
  have hW'nc : ∀ (i j : ℕ) (hi : i < W'.length) (hj : j < W'.length), i + 1 < j →
      ¬G.Adj W'[i] W'[j] ∧ ∀ C, ¬(adjComp G S W'[i] C ∧ adjComp G S W'[j] C) := by
    intro i j hi hj hij
    rw [hW'get i hi, hW'get j hj]
    exact hWnc (i + 1) (j + 1) (by omega) (by omega) (by omega)
  have hdisj_AB : Disjoint (M x ∩ M w1) (M y ∩ M wr1) :=
    hdisj_xy.mono Finset.inter_subset_left Finset.inter_subset_left
  have hstep2_tree := (hchain W' hW'ne hW'S hW'nd
    hW'step hW'nc (M x ∩ M w1) (M y ∩ M wr1) hdisj_AB
    (fun C hC => by rw [hW'head]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).2)
    (fun C hC i hi hi0 hCi => by
      rw [hW'get i hi] at hCi
      have hC0 : adjComp G S (W[0]'(by omega)) C := by
        rw [hW0_eq]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).1
      exact (hWnc 0 (i + 1) (by omega) (by omega) (by omega)).2 C ⟨hC0, hCi⟩)
    (fun C hC => by rw [hW'last]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).2)
    (fun C hC i hi hilt hCi => by
      rw [hW'get i hi] at hCi
      have hCr : adjComp G S (W[r]'(by omega)) C := by
        rw [hWr_eq]; exact mem_compNbhd.mp (Finset.mem_inter.mp hC).1
      exact (hWnc (i + 1) r (by omega) (by omega) (by omega)).2 C ⟨hCi, hCr⟩)).1
  rw [hW'len] at hstep2_tree
  exact ⟨by omega, fun _ _ _ => by omega⟩

/-- **Universal Disjoint-Neighborhood Bound**:
In any connected finite graph `G` with `largestInducedTreeSize G ≤ k + 2` (`k ≥ 1`) and any vertex
subset `S : Finset α`, let `M(x) = compNbhd G S x`.
1. If `G.Adj x y ∨ (M x ∩ M y).Nonempty`, then `(M x \ M y).card + (M y \ M x).card ≤ k`.
2. If `¬G.Adj x y` and `(M x ∩ M y).Nonempty`, then `(M x \ M y).card + (M y \ M x).card ≤ k - 1`.
3. If `Disjoint (M x) (M y)` and every `z ∈ S` has `(M z).card ≤ m`, then
   `(M x).card + (M y).card ≤ (k - 1) + m`. For sizes `k+1,k-1` with `m=k+1`,
   some row of size `k+1` must meet the second row. -/
theorem componentNeighborhood_bounds_with_bridge
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected)
    {k m : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α)
    (hMmax : ∀ z ∈ S, (compNbhd G S z).card ≤ m) :
    open scoped Classical in
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ∨ (compNbhd G S x ∩ compNbhd G S y).Nonempty) →
      (compNbhd G S x \ compNbhd G S y).card + (compNbhd G S y \ compNbhd G S x).card ≤ k) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → (compNbhd G S x ∩ compNbhd G S y).Nonempty →
      (compNbhd G S x \ compNbhd G S y).card + (compNbhd G S y \ compNbhd G S x).card ≤ k - 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (compNbhd G S x) (compNbhd G S y) →
      (compNbhd G S x).card + (compNbhd G S y).card ≤ (k - 1) + m ∧
      (m = k + 1 → (compNbhd G S x).card = k + 1 → (compNbhd G S y).card + 1 = k →
        ∃ z ∈ S, (compNbhd G S z).card = k + 1 ∧ ¬ Disjoint (compNbhd G S z) (compNbhd G S y))) := by
  classical
  exact componentNeighborhood_measure G hG hk1 htree S Finset.card
    (fun h => Finset.card_le_card h) (fun h => Finset.card_union_of_disjoint h)
    Finset.card_inter_add_card_sdiff (chain_with_end_leaves_le_tree G S) hMmax

/-- Symmetric difference and disjoint-pair bounds, without the equality witness. -/
theorem componentNeighborhood_bounds
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected)
    {k m : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α)
    (hMmax : ∀ z ∈ S, (compNbhd G S z).card ≤ m) :
    open scoped Classical in
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ∨ (compNbhd G S x ∩ compNbhd G S y).Nonempty) →
      (compNbhd G S x \ compNbhd G S y).card + (compNbhd G S y \ compNbhd G S x).card ≤ k) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → (compNbhd G S x ∩ compNbhd G S y).Nonempty →
      (compNbhd G S x \ compNbhd G S y).card + (compNbhd G S y \ compNbhd G S x).card ≤ k - 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (compNbhd G S x) (compNbhd G S y) →
      (compNbhd G S x).card + (compNbhd G S y).card ≤ (k - 1) + m) := by
  obtain ⟨h₁, h₂, h₃⟩ := componentNeighborhood_bounds_with_bridge G hG hk1 htree S hMmax
  exact ⟨h₁, h₂, fun x hx y hy hn hd => (h₃ x hx y hy hn hd).1⟩

/-! ### Main Theorem: Universal Toughness (All `κ ≥ 1`, Arbitrary Separators `S`) -/

private theorem universal_toughness_core
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) :
    let k := vertexConnectivity G
    let sPlus := (S.filter (fun x => (compNbhd G S x).card = k + 1)).card
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      (S.Nonempty → (sPlus < k ∨ 2 * k ≤ sPlus) →
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card) ∧
      (S.Nonempty → k % 2 = 1 → 2 * k * k - k + 1 < sPlus * (k + 1) →
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card) := by
  classical
  set k := vertexConnectivity G
  set s := S.card
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected h
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  set u := Nat.card Comp
  have hfinComp : Finite Comp := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype Comp := Fintype.ofFinite Comp
  have hcardComp : Fintype.card Comp = u := (Nat.card_eq_fintype_card (α := Comp)).symm
  let N_S (C : Comp) : Finset α := S.filter (fun x => adjComp G S x C)
  let d (C : Comp) : ℕ := (N_S C).card
  let M (x : α) : Finset Comp := compNbhd G S x
  have hM_card_eq : ∀ x : α, (M x).card = (Finset.univ.filter (fun C => adjComp G S x C)).card := by
    intro x
    exact congrArg Finset.card (Finset.ext fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_compNbhd)
  by_cases hu : u ≤ 1
  · refine ⟨by omega, fun hSne _ => ?_, fun hSne _ _ => ?_⟩
    · have hs1 : 1 ≤ s := Finset.Nonempty.card_pos hSne; omega
    · have hs1 : 1 ≤ s := Finset.Nonempty.card_pos hSne; omega
  have hu2 : 2 ≤ u := by omega
  have hcomp_sep : ∀ (v w : ↥((S : Set α)ᶜ)),
      H.connectedComponentMk v ≠ H.connectedComponentMk w → v.1 ≠ w.1 ∧ ¬G.Adj v.1 w.1 := by
    intro v w hne
    refine ⟨fun heq => hne (congrArg H.connectedComponentMk (Subtype.ext heq)), fun hadj => ?_⟩
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj v w from hadj).reachable)
  -- Step 1: Connectivity bound `∀ C : Comp, k ≤ d C`.
  have hd_ge : ∀ C : Comp, k ≤ d C := by
    intro C
    have hnt : Nontrivial Comp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C', hC'ne⟩ := exists_ne C
    obtain ⟨v, hv⟩ := Quot.exists_rep C
    obtain ⟨v', hv'⟩ := Quot.exists_rep C'
    change H.connectedComponentMk v = C at hv
    change H.connectedComponentMk v' = C' at hv'
    let T : Finset α := N_S C
    have hTS : T ⊆ S := Finset.filter_subset _ S
    have hvT : v.1 ∈ ((T : Set α)ᶜ) := fun hmem => v.2 (hTS hmem)
    have hv'T : v'.1 ∈ ((T : Set α)ᶜ) := fun hmem => v'.2 (hTS hmem)
    have hnc : ¬(G.induce ((T : Set α)ᶜ)).Connected := by
      intro hconn
      obtain ⟨p⟩ := hconn ⟨v.1, hvT⟩ ⟨v'.1, hv'T⟩
      have hwalk_stay : ∀ {a b : ↥((T : Set α)ᶜ)},
          (G.induce ((T : Set α)ᶜ)).Walk a b →
          ∀ (ha : a.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨a.1, ha⟩ = C →
          ∃ (hb : b.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨b.1, hb⟩ = C := by
        intro a b q
        induction q with
        | nil => intro ha hCa; exact ⟨ha, hCa⟩
        | @cons a b' b hadj q' ih =>
          intro ha hCa
          have hb'S : b'.1 ∈ ((S : Set α)ᶜ) := by
            intro hb'inS
            exact b'.2 (Finset.mem_filter.mpr ⟨hb'inS, ⟨⟨a.1, ha⟩, hCa, hadj.symm⟩⟩)
          have hCb' : H.connectedComponentMk ⟨b'.1, hb'S⟩ = C := by
            rw [← hCa]
            exact (SimpleGraph.ConnectedComponent.eq.mpr
              (show H.Adj ⟨a.1, ha⟩ ⟨b'.1, hb'S⟩ from hadj).reachable).symm
          exact ih hb'S hCb'
      obtain ⟨hv'S, hCv'⟩ := hwalk_stay p v.2 hv
      have heq : (⟨v'.1, hv'S⟩ : ↥((S : Set α)ᶜ)) = v' := Subtype.ext rfl
      rw [heq, hv'] at hCv'
      exact hC'ne hCv'
    exact vertexConnectivity_le_of_not_connected_compl hnc
  -- Step 2: Star bound `∀ x ∈ S, (M x).card ≤ k + 1`.
  have hM_le : ∀ x ∈ S, (M x).card ≤ k + 1 := by
    intro x _hx
    let rep (C : Comp) : α := if hC : adjComp G S x C then hC.choose.1 else x
    have hrep_spec : ∀ {C : Comp}, C ∈ M x →
        ∃ v : ↥((S : Set α)ᶜ), rep C = v.1 ∧ H.connectedComponentMk v = C ∧ G.Adj x v.1 := by
      intro C hC
      have hadj : adjComp G S x C := mem_compNbhd.mp hC
      exact ⟨hadj.choose, by simp [rep, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
    have hinj : Set.InjOn rep (M x : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec hC₁
      obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec hC₂
      exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
    let I : Finset α := (M x).image rep
    have hIcard : I.card = (M x).card := Finset.card_image_of_injOn hinj
    have hstar := card_add_one_le_largestInducedTreeSize_of_star x I
      (fun a ha => by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hr, _, hadj⟩ := hrep_spec hC; rw [hr]; exact hadj)
      (fun a ha b hb hne hadj => by
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hCne : C₁ ≠ C₂ := fun h => hne (congrArg rep h)
        obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec hC₁
        obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec hC₂
        exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2
          (by rw [← hr₁, ← hr₂]; exact hadj))
    omega
  -- Split `S` into `S_plus` and `S_minus`.
  let S_plus : Finset α := S.filter (fun x => (M x).card = k + 1)
  let S_minus : Finset α := S.filter (fun x => ¬((M x).card = k + 1))
  set sp := S_plus.card
  set sm := S_minus.card
  have hsp_add_sm : sp + sm = s := card_filter_add_card_filter_not' S (fun x => (M x).card = k + 1)
  have hsum_d_eq : ∑ C : Comp, d C = ∑ x ∈ S, (M x).card := by
    calc ∑ C : Comp, d C
        = ∑ C : Comp, ∑ x ∈ S, (if adjComp G S x C then 1 else 0) := by
          congr 1; ext C; exact Finset.card_filter _ S
      _ = ∑ x ∈ S, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, (M x).card := by
          congr 1; ext x; rw [hM_card_eq, Finset.card_filter]
  have hsum_star_split : u * k ≤ s * k + sp := by
    have h1 : u * k ≤ ∑ C : Comp, d C := by
      calc u * k = ∑ _C : Comp, k := by simp [hcardComp]
        _ ≤ ∑ C : Comp, d C := Finset.sum_le_sum (fun C _ => hd_ge C)
    have h2 : ∑ x ∈ S, (M x).card = ∑ x ∈ S_plus, (M x).card + ∑ x ∈ S_minus, (M x).card :=
      (Finset.sum_filter_add_sum_filter_not S (fun x => (M x).card = k + 1) (fun x => (M x).card)).symm
    have h3 : ∑ x ∈ S_plus, (M x).card = sp * (k + 1) := by
      calc ∑ x ∈ S_plus, (M x).card
          = ∑ _x ∈ S_plus, (k + 1) := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = sp * (k + 1) := by simp [sp]
    have h4 : ∑ x ∈ S_minus, (M x).card ≤ sm * k := by
      calc ∑ x ∈ S_minus, (M x).card
          ≤ ∑ _x ∈ S_minus, k := Finset.sum_le_sum (fun x hx => by
            have hxS := (Finset.mem_filter.mp hx).1
            have hxne := (Finset.mem_filter.mp hx).2
            have hle := hM_le x hxS
            omega)
        _ = sm * k := by simp [sm]
    rw [hsum_d_eq, h2, h3] at h1
    have h5 : sp * (k + 1) + sm * k = s * k + sp := by
      calc sp * (k + 1) + sm * k = (sp * k + sp * 1) + sm * k := by rw [Nat.mul_add]
        _ = (sp * k + sm * k) + sp := by omega
        _ = (sp + sm) * k + sp := by rw [Nat.add_mul]
        _ = s * k + sp := by rw [hsp_add_sm]
    omega
  -- Plotkin shortfall bound parameterized by the pairwise symmetric-difference cap `D` on `S_plus`!
  have hcase_quad : ∀ D : ℕ, 1 ≤ sp →
      (∀ x ∈ S_plus, ∀ y ∈ S_plus, x ≠ y → (M x \ M y).card + (M y \ M x).card ≤ D) →
      2 * (u * (k * sp)) ≤ sp * (sp - 1) * D + 2 * (k * (sp * (k + 1))) + 2 * (sp * (sm * k)) := by
    intro D hsp1 hdbl_D
    let cp (C : Comp) : ℕ := (S_plus.filter (fun x => adjComp G S x C)).card
    let cm (C : Comp) : ℕ := (S_minus.filter (fun x => adjComp G S x C)).card
    have hcp_le : ∀ C : Comp, cp C ≤ sp := fun C => Finset.card_le_card (Finset.filter_subset _ S_plus)
    have hcp_add_cm : ∀ C : Comp, cp C + cm C = d C := by
      intro C
      have hdisj_pm : Disjoint (S_plus.filter (fun x => adjComp G S x C))
          (S_minus.filter (fun x => adjComp G S x C)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
      rw [← Finset.card_union_of_disjoint hdisj_pm]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, S_plus, S_minus, N_S]
      by_cases hM : (M x).card = k + 1 <;> simp [hM]
    have hsum_cp : ∑ C : Comp, cp C = sp * (k + 1) := by
      calc ∑ C : Comp, cp C
          = ∑ C : Comp, ∑ x ∈ S_plus, (if adjComp G S x C then 1 else 0) := by
            congr 1; ext C; exact Finset.card_filter _ S_plus
        _ = ∑ x ∈ S_plus, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ S_plus, (M x).card := by
            congr 1; ext x; rw [hM_card_eq, Finset.card_filter]
        _ = ∑ _x ∈ S_plus, (k + 1) := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = sp * (k + 1) := by simp [sp]
    have hsum_cm_le : ∑ C : Comp, cm C ≤ sm * k := by
      calc ∑ C : Comp, cm C
          = ∑ C : Comp, ∑ x ∈ S_minus, (if adjComp G S x C then 1 else 0) := by
            congr 1; ext C; exact Finset.card_filter _ S_minus
        _ = ∑ x ∈ S_minus, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ S_minus, (M x).card := by
            congr 1; ext x; rw [hM_card_eq, Finset.card_filter]
        _ ≤ ∑ _x ∈ S_minus, k := Finset.sum_le_sum (fun x hx => by
            have hxS := (Finset.mem_filter.mp hx).1
            have hxne := (Finset.mem_filter.mp hx).2
            have hle := hM_le x hxS; omega)
        _ = sm * k := by simp [sm]
    have hsum_shortfall : ∑ C : Comp, (k - cp C) ≤ sm * k := by
      calc ∑ C : Comp, (k - cp C)
          ≤ ∑ C : Comp, cm C := Finset.sum_le_sum (fun C _ => by
            have := hd_ge C; have := hcp_add_cm C; omega)
        _ ≤ sm * k := hsum_cm_le
    have hsum_sdiff_plus :
        ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M x \ M y).card = ∑ C : Comp, cp C * (sp - cp C) := by
      have h1 : ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M x \ M y).card =
          ∑ x ∈ S_plus, ∑ y ∈ S_plus, ∑ C : Comp, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0) := by
        congr 1; ext x; congr 1; ext y
        have hfilt : M x \ M y = Finset.univ.filter (fun C => adjComp G S x C ∧ ¬adjComp G S y C) := by
          ext C
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨mem_compNbhd.mp h1, fun h => h2 (mem_compNbhd.mpr h)⟩,
            fun ⟨h1, h2⟩ => ⟨mem_compNbhd.mpr h1, fun h => h2 (mem_compNbhd.mp h)⟩⟩
        rw [hfilt, Finset.card_filter]
      rw [h1]
      have h2 : ∑ x ∈ S_plus, ∑ y ∈ S_plus, ∑ C : Comp, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0) =
          ∑ C : Comp, ∑ x ∈ S_plus, ∑ y ∈ S_plus, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0) := by
        trans (∑ x ∈ S_plus, ∑ C : Comp, ∑ y ∈ S_plus, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0))
        · congr 1; ext x; exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [h2]
      congr 1; ext C
      have hcomp_card : (S_plus.filter (fun y => ¬adjComp G S y C)).card = sp - cp C := by
        have hadd := card_filter_add_card_filter_not' S_plus (fun y => adjComp G S y C)
        have : cp C = (S_plus.filter (fun y => adjComp G S y C)).card := rfl
        omega
      calc ∑ x ∈ S_plus, ∑ y ∈ S_plus, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0)
          = ∑ x ∈ S_plus, (if adjComp G S x C then (S_plus.filter (fun y => ¬adjComp G S y C)).card else 0) := by
            congr 1; ext x
            by_cases hxC : adjComp G S x C
            · simp only [hxC, true_and, ↓reduceIte]
              exact (Finset.card_filter _ S_plus).symm
            · simp [hxC]
        _ = ∑ x ∈ S_plus.filter (fun x => adjComp G S x C), (sp - cp C) := by
            rw [hcomp_card]
            exact (Finset.sum_filter (s := S_plus) (p := fun x => adjComp G S x C)
              (f := fun _ => sp - cp C)).symm
        _ = cp C * (sp - cp C) := by simp [cp]
    have hsum_dbl_plus : 2 * ∑ C : Comp, cp C * (sp - cp C) ≤ sp * (sp - 1) * D := by
      have hlhs : 2 * ∑ C : Comp, cp C * (sp - cp C) =
          ∑ x ∈ S_plus, ∑ y ∈ S_plus.erase x, ((M x \ M y).card + (M y \ M x).card) := by
        have hsymm : ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M y \ M x).card =
            ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M x \ M y).card := Finset.sum_comm
        have herase : ∀ x ∈ S_plus,
            ∑ y ∈ S_plus.erase x, ((M x \ M y).card + (M y \ M x).card) =
              ∑ y ∈ S_plus, ((M x \ M y).card + (M y \ M x).card) := by
          intro x hx
          rw [← Finset.add_sum_erase S_plus (fun y => (M x \ M y).card + (M y \ M x).card) hx]
          simp
        calc 2 * ∑ C : Comp, cp C * (sp - cp C)
            = ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M x \ M y).card +
              ∑ x ∈ S_plus, ∑ y ∈ S_plus, (M y \ M x).card := by rw [← hsum_sdiff_plus, hsymm, two_mul]
          _ = ∑ x ∈ S_plus, ∑ y ∈ S_plus, ((M x \ M y).card + (M y \ M x).card) := by
              rw [← Finset.sum_add_distrib]
              congr 1; ext x; rw [← Finset.sum_add_distrib]
          _ = ∑ x ∈ S_plus, ∑ y ∈ S_plus.erase x, ((M x \ M y).card + (M y \ M x).card) :=
              Finset.sum_congr rfl (fun x hx => (herase x hx).symm)
      rw [hlhs]
      calc ∑ x ∈ S_plus, ∑ y ∈ S_plus.erase x, ((M x \ M y).card + (M y \ M x).card)
          ≤ ∑ x ∈ S_plus, ∑ _y ∈ S_plus.erase x, D :=
            Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy =>
              hdbl_D x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm))
        _ = ∑ x ∈ S_plus, (sp - 1) * D := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [Finset.card_erase_of_mem hx, sp]
        _ = sp * (sp - 1) * D := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    have hsum_quad :
        u * (k * sp) ≤ ∑ C : Comp, cp C * (sp - cp C) + k * ∑ C : Comp, cp C +
          sp * ∑ C : Comp, (k - cp C) := by
      have hstep : ∀ C : Comp,
          k * sp ≤ cp C * (sp - cp C) + k * cp C + sp * (k - cp C) := by
        intro C
        have h1 := nat_shortfall_bound (k := k) (hcp_le C)
        have h2 : k * (sp - cp C) + k * cp C = k * sp := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (hcp_le C)]
        omega
      calc u * (k * sp) = ∑ _C : Comp, (k * sp) := by simp [hcardComp]
        _ ≤ ∑ C : Comp, (cp C * (sp - cp C) + k * cp C + sp * (k - cp C)) :=
            Finset.sum_le_sum (fun C _ => hstep C)
        _ = ∑ C : Comp, cp C * (sp - cp C) + k * ∑ C : Comp, cp C +
            sp * ∑ C : Comp, (k - cp C) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : 2 * (u * (k * sp)) ≤
        2 * ∑ C : Comp, cp C * (sp - cp C) + 2 * (k * (sp * (k + 1))) + 2 * (sp * (sm * k)) := by
      rw [hsum_cp] at hsum_quad
      have := Nat.mul_le_mul_left sp hsum_shortfall
      omega
    omega
  have hdbl_plus_k : ∀ x ∈ S_plus, ∀ y ∈ S_plus, x ≠ y → (M x \ M y).card + (M y \ M x).card ≤ k := by
    obtain ⟨hsymm_all, _, hdisj_bound⟩ := componentNeighborhood_bounds G h hk1 htree S hM_le
    intro x hx y hy hxy_ne
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hxcard : (M x).card = k + 1 := (Finset.mem_filter.mp hx).2
    have hycard : (M y).card = k + 1 := (Finset.mem_filter.mp hy).2
    have hinter : (M x ∩ M y).Nonempty := by
      by_contra hnot
      have hdisj : Disjoint (M x) (M y) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      have hb : (M x).card + (M y).card ≤ k - 1 + (k + 1) :=
        hdisj_bound x hxS y hyS hxy_ne hdisj
      omega
    exact hsymm_all x hxS y hyS hxy_ne (Or.inr hinter)
  -- Case `2 * k ≤ sp`: Prove `u ≤ s` via `hcase_quad k`.
  have hcase_large : 2 * k ≤ sp → u ≤ s := by
    intro hsp2k
    have hB := hcase_quad k (by omega) hdbl_plus_k
    have h2u : 2 * u * (k * sp) ≤ (2 * s + 2 * k + 1 - sp) * (k * sp) := by
      have hC1 : sp * (sp - 1) * k = (sp - 1) * (k * sp) := by
        rw [Nat.mul_comm sp (sp - 1), Nat.mul_assoc, Nat.mul_comm sp k]
      have hC2 : 2 * (k * (sp * (k + 1))) = (2 * (k + 1)) * (k * sp) := by
        rw [Nat.mul_comm sp (k + 1), ← Nat.mul_assoc k (k + 1) sp, Nat.mul_comm k (k + 1),
          Nat.mul_assoc (k + 1) k sp, ← Nat.mul_assoc 2 (k + 1) (k * sp)]
      have hC3 : 2 * (sp * (sm * k)) = (2 * sm) * (k * sp) := by
        rw [Nat.mul_comm sm k, ← Nat.mul_assoc sp k sm, Nat.mul_comm (sp * k) sm,
          Nat.mul_comm sp k, ← Nat.mul_assoc 2 sm (k * sp)]
      have hC : sp * (sp - 1) * k + 2 * (k * (sp * (k + 1))) + 2 * (sp * (sm * k)) =
          (sp - 1 + 2 * (k + 1) + 2 * sm) * (k * sp) := by
        rw [hC1, hC2, hC3, ← Nat.add_mul, ← Nat.add_mul]
      have hD : sp - 1 + 2 * (k + 1) + 2 * sm = 2 * s + 2 * k + 1 - sp := by omega
      rw [hC, hD] at hB
      simpa [Nat.mul_assoc] using hB
    have hks_pos : 0 < k * sp := Nat.mul_pos (by omega) (by omega)
    have hle_u : 2 * u ≤ 2 * s + 2 * k + 1 - sp := Nat.le_of_mul_le_mul_right h2u hks_pos
    omega
  -- Case odd `k` and `2 * k * k - k + 1 < sp * (k + 1)`: parity upgrades `D = k` to `D = k - 1`!
  have hcase_odd : k % 2 = 1 → 2 * k * k - k + 1 < sp * (k + 1) → u ≤ s := by
    intro hk_odd hsp_odd
    have hsp1 : 1 ≤ sp := by
      by_contra h0
      have hsp0 : sp = 0 := by omega
      rw [hsp0, zero_mul] at hsp_odd
      omega
    have hdbl_odd : ∀ x ∈ S_plus, ∀ y ∈ S_plus, x ≠ y → (M x \ M y).card + (M y \ M x).card ≤ k - 1 := by
      intro x hx y hy hxy_ne
      have hle := hdbl_plus_k x hx y hy hxy_ne
      have hxcard : (M x).card = k + 1 := (Finset.mem_filter.mp hx).2
      have hycard : (M y).card = k + 1 := (Finset.mem_filter.mp hy).2
      have h1 : (M x \ M y).card + (M x ∩ M y).card = (M x).card :=
        Finset.card_sdiff_add_card_inter (M x) (M y)
      have h2 : (M y \ M x).card + (M y ∩ M x).card = (M y).card :=
        Finset.card_sdiff_add_card_inter (M y) (M x)
      have h3 : (M x ∩ M y).card = (M y ∩ M x).card := congrArg Finset.card (Finset.inter_comm _ _)
      omega
    have hB := hcase_quad (k - 1) hsp1 hdbl_odd
    have hfactor : sp * (sp - 1) * (k - 1) + 2 * (k * (sp * (k + 1))) + 2 * (sp * (sm * k)) =
        sp * ((sp - 1) * (k - 1) + 2 * k * (k + 1) + 2 * sm * k) := by
      have h1 : sp * (sp - 1) * (k - 1) = sp * ((sp - 1) * (k - 1)) := Nat.mul_assoc _ _ _
      have h2 : 2 * (k * (sp * (k + 1))) = sp * (2 * k * (k + 1)) := by
        rw [Nat.mul_left_comm k sp (k + 1), Nat.mul_left_comm 2 sp (k * (k + 1)), Nat.mul_assoc 2 k (k + 1)]
      have h3 : 2 * (sp * (sm * k)) = sp * (2 * sm * k) := by
        rw [Nat.mul_left_comm 2 sp (sm * k), Nat.mul_assoc 2 sm k]
      rw [h1, h2, h3, ← Nat.mul_add, ← Nat.mul_add]
    have hident :
        ((sp - 1) * (k - 1) + 2 * k * (k + 1) + 2 * sm * k) + (sp * (k + 1) + (k - 1)) =
          2 * s * k + 2 * k * k + 2 * k := by
      have hstep1 : (sp - 1) * (k - 1) + (k - 1) = sp * (k - 1) := by
        conv_rhs => rw [show sp = (sp - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      have hstep2 : sp * (k - 1) + sp * (k + 1) = 2 * sp * k := by
        rw [← Nat.mul_add, show (k - 1) + (k + 1) = 2 * k by omega,
          ← Nat.mul_assoc, Nat.mul_comm sp 2]
      have hstep3 : 2 * sp * k + 2 * sm * k = 2 * s * k := by
        rw [← Nat.add_mul, ← Nat.mul_add, hsp_add_sm]
      have hstep4 : 2 * k * (k + 1) = 2 * k * k + 2 * k := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hsp_gt : 2 * k * k < sp * (k + 1) + (k - 1) := by
      have hk_le : k ≤ 2 * k * k := by
        calc k = 1 * k := (Nat.one_mul k).symm
          _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hinner_lt : (sp - 1) * (k - 1) + 2 * k * (k + 1) + 2 * sm * k < 2 * (s + 1) * k := by
      have h2sk : 2 * (s + 1) * k = 2 * s * k + 2 * k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
    have hmul_lt : u * (2 * (k * sp)) < (s + 1) * (2 * (k * sp)) := by
      have hlhs : u * (2 * (k * sp)) = 2 * (u * (k * sp)) := by
        rw [Nat.mul_left_comm]
      have hrhs : (s + 1) * (2 * (k * sp)) = sp * (2 * (s + 1) * k) := by
        rw [Nat.mul_left_comm (s + 1) 2 (k * sp), Nat.mul_comm k sp,
          ← Nat.mul_assoc 2 (s + 1) (sp * k), Nat.mul_left_comm (2 * (s + 1)) sp k]
      rw [hlhs, hrhs]
      calc 2 * (u * (k * sp))
          ≤ sp * ((sp - 1) * (k - 1) + 2 * k * (k + 1) + 2 * sm * k) := hfactor ▸ hB
        _ < sp * (2 * (s + 1) * k) := Nat.mul_lt_mul_of_pos_left hinner_lt (by omega)
    have hult : u < s + 1 := Nat.lt_of_mul_lt_mul_right hmul_lt
    omega
  refine ⟨?_, fun _ hcond => ?_, fun _ hk_odd hsp_odd => hcase_odd hk_odd hsp_odd⟩
  · by_cases hsp2k : 2 * k ≤ sp
    · have := hcase_large hsp2k; omega
    · have hlt : u * k < (s + 2) * k := by
        calc u * k ≤ s * k + sp := hsum_star_split
          _ < s * k + 2 * k := by omega
          _ = (s + 2) * k := by rw [Nat.add_mul]
      have : u < s + 2 := Nat.lt_of_mul_lt_mul_right hlt
      omega
  · rcases hcond with hsp_lt | hsp2k
    · change sp < k at hsp_lt
      have hlt : u * k < (s + 1) * k := by
        calc u * k ≤ s * k + sp := hsum_star_split
          _ < s * k + k := by omega
          _ = (s + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      have : u < s + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · exact hcase_large hsp2k

/-- **Universal Toughness for WOWII Conjecture 199 (All `κ ≥ 1`, Arbitrary Separator `S`)**:
In any connected finite simple graph `G` (`|V| ≥ 2`) with
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, for **every** vertex subset `S : Finset α`
(with arbitrary induced subgraph `G[S]`, NOT necessarily a clique!):
1. `c(G - S) ≤ |S| + 1`, and
2. if `S.Nonempty` and `s₊ < κ(G) ∨ 2 * κ(G) ≤ s₊` (where `s₊` is the number of vertices in `S`
   adjacent to `κ(G) + 1` components of `G - S`), then `c(G - S) ≤ |S|` (1-toughness). -/
theorem universal_toughness
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) :
    let sPlus := (S.filter (fun x => (compNbhd G S x).card = vertexConnectivity G + 1)).card
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      (S.Nonempty → (sPlus < vertexConnectivity G ∨ 2 * vertexConnectivity G ≤ sPlus) →
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card) :=
  let hc := universal_toughness_core G h hκ S
  ⟨hc.1, hc.2.1⟩

/-- **Sharp Odd-`κ` Parity Toughness**:
When `κ = vertexConnectivity G` is **odd** (e.g. `κ = 1, 3, 5, ...`), the pairwise symmetric
difference on `S₊` is even and hence `≤ κ - 1` rather than `≤ κ`. Plugging `D = κ - 1` into the
Plotkin shortfall identity yields `1`-toughness `c(G - S) ≤ |S|` whenever
`2 * κ² - κ + 1 < s₊ * (κ + 1)`.
In particular, at `κ = 3`, `s₊ ≥ 5` ALWAYS forces `c(G - S) ≤ |S|` (sharp since `B₄,₅ = K₄,₅ - M₄`
has `s₊ = 4, c = 5 = |S| + 1`). -/
theorem universal_toughness_odd_kappa
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk_odd : vertexConnectivity G % 2 = 1)
    (S : Finset α) (hSne : S.Nonempty)
    (hsp : 2 * vertexConnectivity G * vertexConnectivity G - vertexConnectivity G + 1 <
      (S.filter (fun x => (compNbhd G S x).card = vertexConnectivity G + 1)).card *
        (vertexConnectivity G + 1)) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card :=
  (universal_toughness_core G h hκ S).2.2 hSne hk_odd hsp

end WOW199
