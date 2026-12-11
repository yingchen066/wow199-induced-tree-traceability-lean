/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import WOW199.Defs
public import WOW199.ChvatalErdos
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.UniversalToughness
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.BipartiteAndChordal
public import WOW199.NonUniformChordalStar
public import WOW199.GeneralOrder2k6
public import WOW199.BigalkeJung
public import WOW199.IntervalAndCograph
public import WOW199.UniversalPlotkinAndBlowup
public import WOW199.K3Main

/-!
# Stage 6 General Chordal Closure for WOWII Conjecture 199 (All `κ ≥ 1`)

This module extends the Stage 5 chordal clique-star, interval, and tree clique-blowup resolutions
to **arbitrary-diameter general chordal graphs** across all `κ(G) ≥ 1`, formalizing three zero-gap
all-`κ` theorem suites:

## Suite A: Chordal Scattering-1 & Non-Adjacent Component Structure
- `chordal_nonAdj_common_comp_le_one`: In any chordal graph `G`, non-adjacent distinct vertices
  `x ≠ y` share at most `1` common component of `G - S` (`|M_S(x) ∩ M_S(y)| ≤ 1`).
- `chordal_nonAdj_touching_sum_le`: In any chordal WOWII #199 graph `G`, non-adjacent `x ≠ y ∈ S`
  sharing a component of `G - S` satisfy `|M_S(x) △ M_S(y)| ≤ κ - 1` and `|M_S(x)| + |M_S(y)| ≤ κ + 1`.
- `chordal_scattering_one_small_cut_structure`: Full 5-part structural classification of every small
  scattering-1 cut `S` (`1 ≤ |S| < 2κ`, `c(G - S) = |S| + 1`) in a chordal WOWII #199 graph.
- `chordal_scattering_one_le_3k_div_2_isCliqueStar` and
  `chordal_scattering_one_le_3k_div_2_traceable`: Every connected chordal WOWII #199 graph having
  any scattering-1 cut `S` with `2 * |S| ≤ 3 * κ` is a chordal clique-star and has a Hamiltonian path.

## Suite B: Universal Branch-Weight Bound & General Chordal Reductions
- `compBranchWeight` and `universal_branch_weight_bound`: For **every** general WOWII #199 graph
  `G` (no chordality or connectedness needed), `∑ c ∈ compNbhd G S x, compBranchWeight G S x c ≤ κ + 1`.
- `pendant_star_branch_weight_ge`: For any pendant star component `{v₀} ∪ W` touched at `v₀` by `x`,
  `W.card + 1 ≤ 2 * compBranchWeight G S x c`.
- `IsSimplicial` and `chordal_twin_simplicial_reduction` (`R1`): Adjacent simplicial twins preserve
  connectedness, `κ`, `tree`, chordality, and lift `HasHamiltonianPath`.
- `chordal_simplicial_indep_of_no_twins`, `chordal_simplicial_peeling_heredity`, and
  `chordal_simplicial_peeling_traceable_iff`: Twin-free simplicial peeling core heredity and exact
  slot-assignment traceability equivalence.
- `chordal_clique_supported_vertex_deletion` (`R2`): Clique-supported vertex deletion lifting.
- `HasUniversalPass`, `chordal_universal_component_contraction` (`R3_SUPER`), and
  `hasUniversalPass_of_Cfull_ended_hamPath`: Universal component contraction preserving `κ`, `tree`,
  chordality, and lifting `HasHamiltonianPath`.
- `starReplaceGraph` and `chordal_min_cut_star_replacement` (`R3_MULTI`): Replacing a twin-free
  pendant star `K_{1, r}` (`r ≥ 3`) on a minimum clique cut `|K| = κ` with `r - 1` universal leaves
  via Hall's Marriage Theorem.
- `ChordalContractible` and `chordal_inductively_contractible_wow199_complete`: Master inductive
  closure combining all Stage 5 base classes, Suite A, Suite C, and reductions `R1`, `R2`,
  `R3_SUPER`, `R3_MULTI`.

## Suite C: Hall SDR Path-Cover Interleaving on a Clique Separator
- `pathCoverEndNbhd`, `clique_hall_pathCover_traceable`,
  `clique_hall_pathCover_traceable_of_hall`, and `clique_hall_pathCover_traceable_of_deg_ge`:
  Interleaving `p ≥ 1` vertex-disjoint paths covering `G - K` across a clique separator `K`
  whenever the `2p - 2` internal transition endpoint neighborhoods admit an injective SDR into `K`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Shared Combinatorial, Chain, Chordality, and Isomorphism Helpers -/

section SharedHelpers

private lemma cgc_isChain_take {β : Type*} {R : β → β → Prop} :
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
        cgc_isChain_take (n' + 1) (List.isChain_cons_cons.mp h).2⟩

private lemma cgc_isChain_drop {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.drop n).IsChain R
  | [], _, _ => by simp
  | L, 0, h => by simpa using h
  | [_], _ + 1, _ => by simp
  | _ :: b :: t, n + 1, h => by
    simp only [List.drop_succ_cons]
    exact cgc_isChain_drop n (List.isChain_cons_cons.mp h).2

private lemma cgc_isChain_map_of_imp {β γ : Type*} {R : β → β → Prop} {Q : γ → γ → Prop}
    (f : β → γ) (hf : ∀ a b, R a b → Q (f a) (f b)) :
    ∀ {L : List β}, L.IsChain R → (L.map f).IsChain Q
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hf a b (List.isChain_cons_cons.mp h).1,
      cgc_isChain_map_of_imp f hf (List.isChain_cons_cons.mp h).2⟩

private lemma cgc_isChain_append {β : Type*} {R : β → β → Prop} {L₁ L₂ : List β}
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

private lemma cgc_isChain_reverse {β : Type*} {R : β → β → Prop}
    (hsym : ∀ a b, R a b → R b a) {L : List β} (h : L.IsChain R) :
    L.reverse.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have hlt : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hstep := h (L.length - 1 - (i + 1)) hlt
  have hget : L[L.length - 1 - (i + 1) + 1]'hlt = L[L.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [hget] at hstep
  exact hsym _ _ hstep

private lemma cgc_not_nodup_indices {β : Type*} :
    ∀ {L : List β}, ¬ L.Nodup →
      ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j]
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    by_cases hat : a ∈ t
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hat
      exact ⟨0, j + 1, by simp, Nat.succ_lt_succ hj, Nat.zero_lt_succ j, rfl⟩
    · have ht : ¬ t.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hat, hnd⟩)
      obtain ⟨i, j, hi, hj, hij, heq⟩ := cgc_not_nodup_indices ht
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, heq⟩

/-- Generic minimum-length chordless chain extractor. -/
private lemma cgc_exists_min_chordless_chain {β : Type*}
    (R : β → β → Prop) (PStart PEnd PVert : β → Prop)
    (hEx : ∃ (L : List β) (hL : L ≠ []),
      L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v) :
    ∃ (L : List β) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧
      (∀ v ∈ L, PVert v) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ R L[i] L[j]) ∧
      (∀ (i : ℕ) (hi : i < L.length), 0 < i → ¬ PStart L[i]) ∧
      (∀ (i : ℕ) (hi : i < L.length), i + 1 < L.length → ¬ PEnd L[i]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (L : List β) (hL : L ≠ []),
      L.length = n ∧ L.IsChain R ∧ PStart (L.head hL) ∧ PEnd (L.getLast hL) ∧ ∀ v ∈ L, PVert v
  have hGood_ex : ∃ n, Good n := by
    obtain ⟨L, hL, hch, hs, he, hv⟩ := hEx
    exact ⟨L.length, L, hL, rfl, hch, hs, he, hv⟩
  let n₀ := Nat.find hGood_ex
  obtain ⟨L, hL, hlen, hch, hs, he, hv⟩ := Nat.find_spec hGood_ex
  have hmin : ∀ m < n₀, ¬ Good m := fun m hm => Nat.find_min hGood_ex hm
  have hsplice : ∀ (k j : ℕ) (hk : 0 < k) (hkj : k ≤ j) (hj : j < L.length),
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
    have hch12 : (L1 ++ L2).IsChain R :=
      cgc_isChain_append (cgc_isChain_take k hch) (cgc_isChain_drop j hch) (fun _ _ => by
        rw [hL1last, hL2head]; exact hR)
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
    obtain ⟨i, j, hi, hj, hij, heq⟩ := cgc_not_nodup_indices hnot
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
      exact hmin L'.length (by omega)
        ⟨L', hL'ne, rfl, cgc_isChain_drop j hch, hL'head ▸ hs, hL'last ▸ he,
          fun v hmem => hv v (List.mem_of_mem_drop hmem)⟩
    | succ i' =>
      have hR : R (L[i']'(by omega)) (L[j]'hj) := by
        rw [← heq]; exact List.isChain_iff_getElem.mp hch i' hi
      have hgood := hsplice (i' + 1) j (by omega) (by omega) hj hR
      have hlt : (L.take (i' + 1) ++ L.drop j).length < n₀ := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      exact hmin _ hlt hgood
  have hnc : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ R L[i] L[j] := by
    intro i j hi hj hij hR
    have hgood := hsplice (i + 1) j (by omega) (by omega) hj hR
    have hlt : (L.take (i + 1) ++ L.drop j).length < n₀ := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    exact hmin _ hlt hgood
  have hnoStart : ∀ (i : ℕ) (hi : i < L.length), 0 < i → ¬ PStart L[i] := by
    intro i hi hi0 hsi
    let L' := L.drop i
    have hL'len : L'.length = L.length - i := List.length_drop
    have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len; omega
    have hL'head : L'.head hL'ne = L[i] := by
      rw [List.head_eq_getElem_zero hL'ne]; simp [L']
    have hL'last : L'.getLast hL'ne = L.getLast hL := by
      rw [List.getLast_eq_getElem hL'ne, List.getLast_eq_getElem hL]
      simp only [L', List.getElem_drop, List.length_drop]; congr 1; omega
    exact hmin L'.length (by omega)
      ⟨L', hL'ne, rfl, cgc_isChain_drop i hch, hL'head ▸ hsi, hL'last ▸ he,
        fun v hmem => hv v (List.mem_of_mem_drop hmem)⟩
  have hnoEnd : ∀ (i : ℕ) (hi : i < L.length), i + 1 < L.length → ¬ PEnd L[i] := by
    intro i hi hilt hei
    let L' := L.take (i + 1)
    have hL'len : L'.length = i + 1 := by simp [L', List.length_take]; omega
    have hL'ne : L' ≠ [] := by intro h; simp [h] at hL'len
    have hL'head : L'.head hL'ne = L.head hL := by
      rw [List.head_eq_getElem_zero hL'ne, List.head_eq_getElem_zero hL]; simp [L']
    have hL'last : L'.getLast hL'ne = L[i] := by
      rw [List.getLast_eq_getElem hL'ne]
      simp only [hL'len, L', List.getElem_take, Nat.add_sub_cancel]
    exact hmin L'.length (by omega)
      ⟨L', hL'ne, rfl, cgc_isChain_take (i + 1) hch, hL'head ▸ hs, hL'last ▸ hei,
        fun v hmem => hv v (List.mem_of_mem_take hmem)⟩
  exact ⟨L, hL, hnd, hch, hs, he, hv, hnc, hnoStart, hnoEnd⟩

/-- Extract a minimum-length chordless path inside component `C` of `G - S` from `N(x)` to `N(y)`. -/
private lemma cgc_exists_shortest_path_in_comp {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (C : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {x y : α} (hx : adjComp G S x C) (hy : adjComp G S y C) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 1 < j → ¬ G.Adj P[i] P[j]) ∧
      (∀ v ∈ P, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) ∧
      G.Adj x (P.head hP) ∧
      G.Adj y (P.getLast hP) ∧
      (∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬ G.Adj x P[i]) ∧
      (∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬ G.Adj y P[i]) := by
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
    cgc_exists_min_chordless_chain H.Adj (fun v => G.Adj x v.1) (fun v => G.Adj y v.1)
      (fun v => H.connectedComponentMk v = C) hEx
  let P : List α := L.map Subtype.val
  have hP : P ≠ [] := fun h => hL (List.map_eq_nil_iff.mp h)
  refine ⟨P, hP, hLnd.map Subtype.val_injective, cgc_isChain_map_of_imp Subtype.val (fun _ _ h => h) hLch,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    have hi' : i < L.length := by simpa [P] using hi
    have hj' : j < L.length := by simpa [P] using hj
    simp only [P, List.getElem_map]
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
    simpa [P] using hLnoS i hi' hi0
  · intro i hi hilt
    have hi' : i < L.length := by simpa [P] using hi
    have hilt' : i + 1 < L.length := by simpa [P] using hilt
    simpa [P] using hLnoE i hi' hilt'

/-- Chordality is hereditary under taking induced subgraphs. -/
private lemma cgc_isChordal_induce {α : Type*} {G : SimpleGraph α} (hch : IsChordal G) (S : Set α) :
    IsChordal (G.induce S) := by
  intro L hlen hnd hchain hclose
  let L' : List α := L.map Subtype.val
  have hlen' : 4 ≤ L'.length := by simpa [L'] using hlen
  have hnd' : L'.Nodup := hnd.map Subtype.val_injective
  have hchain' : L'.IsChain G.Adj := cgc_isChain_map_of_imp Subtype.val (fun _ _ h => h) hchain
  have hclose' : ∀ h : L' ≠ [], G.Adj (L'.getLast h) (L'.head h) := by
    intro h
    have hL : L ≠ [] := fun h0 => h (by simp [L', h0])
    have hgl : L'.getLast h = (L.getLast hL).1 := by
      rw [List.getLast_eq_getElem h, List.getLast_eq_getElem hL]; simp [L']
    have hhd : L'.head h = (L.head hL).1 := by
      rw [List.head_eq_getElem_zero h, List.head_eq_getElem_zero hL]; simp [L']
    rw [hgl, hhd]
    exact hclose hL
  obtain ⟨i, j, hi, hj, hij, hwrap, hadj⟩ := hch L' hlen' hnd' hchain' hclose'
  have hiL : i < L.length := by simpa [L'] using hi
  have hjL : j < L.length := by simpa [L'] using hj
  refine ⟨i, j, hiL, hjL, hij, by simpa [L'] using hwrap, ?_⟩
  simpa [L'] using hadj

/-- Extract a `Nodup` `G.Adj`-chain covering all vertices from `HasHamiltonianPath G`. -/
private lemma cgc_hamPath_to_chain {β : Type*} [DecidableEq β] {G : SimpleGraph β}
    (hham : HasHamiltonianPath G) :
    ∃ L : List β, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : β, v ∈ L := by
  obtain ⟨_, _, p, hp⟩ := hham
  refine ⟨p.support, p.support_ne_nil, ?_, p.isChain_adj_support, fun v => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro z
    have h1 : p.support.count z = 1 := by convert hp z
    omega
  · rw [← List.count_pos_iff]
    have h1 : p.support.count v = 1 := by convert hp v
    omega

/-- Extract a `G`-chain covering a set `S` from `HasHamiltonianPath (G.induce S)`. -/
private lemma cgc_hamPath_induce_to_chain {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Set α} (hham : HasHamiltonianPath (G.induce S)) :
    ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : α, v ∈ L ↔ v ∈ S := by
  obtain ⟨M, hMne, hMnd, hMch, hMcov⟩ := cgc_hamPath_to_chain hham
  let L := M.map Subtype.val
  refine ⟨L, fun h => hMne (List.map_eq_nil_iff.mp h), hMnd.map Subtype.val_injective,
    cgc_isChain_map_of_imp Subtype.val (fun _ _ h => h) hMch, fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact x.2
  · intro hvS
    exact List.mem_map.mpr ⟨⟨v, hvS⟩, hMcov ⟨v, hvS⟩, rfl⟩

/-- Any clique finset `S` gives a `Nodup` `G.Adj`-chain `S.toList`. -/
private lemma cgc_clique_toList_chain {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (hS : G.IsClique (S : Set α)) :
    S.toList.Nodup ∧ S.toList.IsChain G.Adj := by
  refine ⟨S.nodup_toList, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  have h1 : S.toList[i]'(by omega) ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
  have h2 : S.toList[i + 1] ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
  have hne : S.toList[i]'(by omega) ≠ S.toList[i + 1] := fun heq => by
    have := (List.Nodup.getElem_inj_iff S.nodup_toList).mp heq; omega
  exact hS h1 h2 hne

/-- `L.flatMap f` is `Nodup` when `L` is `Nodup`, each `f x` is `Nodup`, and distinct elements of
`L` map to disjoint lists. -/
private lemma cgc_nodup_flatMap {β γ : Type*} {L : List β} {f : β → List γ}
    (hL : L.Nodup) (hf : ∀ x ∈ L, (f x).Nodup)
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons]
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hL).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hL).2
    refine List.nodup_append.mpr ⟨hf a (List.mem_cons_self ..),
      ih ht_nd (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      fun z hza w hwt heq => ?_⟩
    subst heq
    obtain ⟨b, hbt, hzb⟩ := List.mem_flatMap.mp hwt
    have hab : a ≠ b := fun h => ha_not_t (h ▸ hbt)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hab z hza hzb

/-- `L.flatMap f` is an `R`-chain when each `f x` is a nonempty `R`-chain and consecutive elements
of `L` bridge `getLast (f L[i])` to `head (f L[i+1])`. -/
private lemma cgc_isChain_flatMap {β γ : Type*} {R : γ → γ → Prop}
    {L : List β} {f : β → List γ}
    (hne : ∀ x ∈ L, f x ≠ [])
    (hch : ∀ x ∈ L, (f x).IsChain R)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length),
      R ((f (L[i]'(by omega))).getLast (hne _ (List.getElem_mem _)))
        ((f L[i + 1]).head (hne _ (List.getElem_mem _)))) :
    (L.flatMap f).IsChain R := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons]
    have ha_ch := hch a (List.mem_cons_self ..)
    have ht_ch := ih (fun x hx => hne x (List.mem_cons_of_mem a hx))
      (fun x hx => hch x (List.mem_cons_of_mem a hx))
      (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi))
    refine cgc_isChain_append ha_ch ht_ch (fun hane htne => ?_)
    cases t with
    | nil => simp at htne
    | cons b t' =>
      have hb_ne : f b ≠ [] := hne b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      have hhead : ((b :: t').flatMap f).head htne = (f b).head hb_ne := by
        simp only [List.flatMap_cons]
        exact List.head_append_of_ne_nil hb_ne
      rw [hhead]
      simpa using hstep 0 (by simp)

/-- Transfer `HasHamiltonianPath` along a graph isomorphism. -/
private lemma cgc_hasHamiltonianPath_of_iso {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H)
    (hH : HasHamiltonianPath H) : HasHamiltonianPath G := by
  obtain ⟨L, hLne, hLnd, hLch, hLcov⟩ := cgc_hamPath_to_chain hH
  have hneα : Nonempty α := ⟨e.symm (L.head hLne)⟩
  let M : List α := L.map e.symm
  refine hasHamiltonianPath_of_chain M (hLnd.map e.symm.injective)
    (cgc_isChain_map_of_imp e.symm (fun _ _ hadj => e.symm.map_rel_iff.mpr hadj) hLch)
    (fun v => List.mem_map.mpr ⟨e v, hLcov (e v), e.symm_apply_apply v⟩)

/-- Monotonicity of `vertexConnectivity` along a graph isomorphism. -/
private lemma cgc_vertexConnectivity_le_of_iso {γ δ : Type*} [Fintype γ] [Fintype δ]
    {G₁ : SimpleGraph γ} {G₂ : SimpleGraph δ} (f : G₁ ≃g G₂) :
    vertexConnectivity G₁ ≤ vertexConnectivity G₂ := by
  classical
  have hc : Fintype.card γ = Fintype.card δ := Fintype.card_congr f.toEquiv
  unfold vertexConnectivity
  rw [hc]
  split_ifs with h1
  · exact le_rfl
  · have : Nontrivial δ := Fintype.one_lt_card_iff_nontrivial.mp (not_le.mp h1)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty δ)
    have hne : {k | ∃ S : Finset δ, S.card = k ∧
        (¬(G₂.induce ((S : Set δ)ᶜ)).Connected ∨ S.card = Fintype.card δ - 1)}.Nonempty :=
      ⟨Fintype.card δ - 1, Finset.univ.erase v₀, by simp, Or.inr (by simp)⟩
    obtain ⟨S, hSc, hS⟩ := Nat.sInf_mem hne
    rw [← hSc]
    let S' : Finset γ := S.map f.symm.toEquiv.toEmbedding
    have hS'c : S'.card = S.card := Finset.card_map _
    refine Nat.sInf_le ⟨S', hS'c, ?_⟩
    rcases hS with hdisc | hfull
    · left
      intro hconn'
      let iso : G₁.induce ((S' : Set γ)ᶜ) ≃g G₂.induce ((S : Set δ)ᶜ) :=
        { toFun := fun u => ⟨f u.1, fun huS => u.2 (by
            simp only [Finset.mem_coe, S', Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨f u.1, huS, f.symm_apply_apply u.1⟩)⟩
          invFun := fun v => ⟨f.symm v.1, fun hvS' => v.2 (by
            simp only [Finset.mem_coe, S', Finset.mem_map, Equiv.coe_toEmbedding] at hvS'
            obtain ⟨w, hwS, hwf⟩ := hvS'
            have : w = v.1 := f.symm.injective hwf
            exact this ▸ hwS)⟩
          left_inv := fun u => Subtype.ext (f.symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext (f.apply_symm_apply v.1)
          map_rel_iff' := fun {a b} => f.map_rel_iff }
      exact hdisc (iso.connected_iff.mp hconn')
    · right; omega

/-- Transfer `vertexConnectivity` along a graph isomorphism. -/
private lemma cgc_vertexConnectivity_eq_of_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    vertexConnectivity G = vertexConnectivity H :=
  le_antisymm (cgc_vertexConnectivity_le_of_iso e) (cgc_vertexConnectivity_le_of_iso e.symm)

/-- Monotonicity of `largestInducedTreeSize` along a graph isomorphism. -/
private lemma cgc_largestInducedTreeSize_le_of_iso {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    {G₁ : SimpleGraph γ} {G₂ : SimpleGraph δ} (f : G₁ ≃g G₂) :
    largestInducedTreeSize G₁ ≤ largestInducedTreeSize G₂ := by
  classical
  unfold largestInducedTreeSize
  by_cases hne : {n | ∃ s : Finset γ, s.card = n ∧ (G₁.induce (s : Set γ)).IsTree}.Nonempty
  · apply csSup_le hne
    rintro n ⟨s, rfl, hs⟩
    let t : Finset δ := s.map f.toEquiv.toEmbedding
    have hcard : t.card = s.card := Finset.card_map _
    have ht : (G₂.induce (t : Set δ)).IsTree := by
      let iso : G₁.induce (s : Set γ) ≃g G₂.induce (t : Set δ) :=
        { toFun := fun u => ⟨f u.1, by
            change f u.1 ∈ t
            exact Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
          invFun := fun v => ⟨f.symm v.1, by
            obtain ⟨w, hws, hwf⟩ := Finset.mem_map.mp v.2
            have : f.symm v.1 = w := by rw [← hwf]; exact f.symm_apply_apply w
            exact this ▸ hws⟩
          left_inv := fun u => Subtype.ext (f.symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext (f.apply_symm_apply v.1)
          map_rel_iff' := fun {a b} => f.map_rel_iff }
      exact ⟨iso.connected_iff.mp hs.connected, fun v c hc =>
        hs.isAcyclic _ ((Walk.isCycle_map_iff_of_injective (f := iso.symm.toHom)
          iso.symm.injective).mpr hc)⟩
    rw [← hcard]
    exact card_le_largestInducedTreeSize ht
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Transfer `largestInducedTreeSize` along a graph isomorphism. -/
private lemma cgc_largestInducedTreeSize_eq_of_iso {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    largestInducedTreeSize G = largestInducedTreeSize H :=
  le_antisymm (cgc_largestInducedTreeSize_le_of_iso e)
    (cgc_largestInducedTreeSize_le_of_iso e.symm)

/-- Full WOWII #199 resolution for `κ(G) ≤ 3` (assembled from `ChvatalErdos`, `ClawFreeP5Free`,
`ClawTraceable`, and `K3Main`). -/
private lemma cgc_wow199_of_kappa_le_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ3 : vertexConnectivity G ≤ 3) :
    HasHamiltonianPath G := by
  by_cases h1 : vertexConnectivity G ≤ 1
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
  · by_cases h2 : vertexConnectivity G ≤ 2
    · have ht4 : largestInducedTreeSize G ≤ 4 := by omega
      by_cases hclaw : IsClawFree G
      · exact clawFree_p5Free_hasHamiltonianPath G (by omega) hclaw (isP5Free_of_tree_le_four ht4)
      · unfold IsClawFree at hclaw
        push Not at hclaw
        obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
        exact inducedClaw_traceable G (by omega) ht4
          ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
    · exact largestInducedTreeSize_le_five_traceable G (by omega) (by omega)

end SharedHelpers

/-! ### Section 1 (Suite A): Chordal Scattering-1 & Non-Adjacent Component Structure -/

section SuiteA

/-- **Lemma A1 (`chordal_nonAdj_common_comp_le_one`)**:
In any finite chordal graph `G`, any two distinct non-adjacent vertices `x ≠ y` share at most one
common connected component of `G - S` (`|M_S(x) ∩ M_S(y)| ≤ 1`). -/
theorem chordal_nonAdj_common_comp_le_one
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hch : IsChordal G)
    (S : Finset α) {x y : α} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    open scoped Classical in
    ((compNbhd G S x) ∩ (compNbhd G S y)).card ≤ 1 := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  -- If `z ∉ S`, then `compNbhd G S z` has size ≤ 1 (only the component of `z`).
  have hnotS_le_one : ∀ z : α, z ∉ S → (compNbhd G S z).card ≤ 1 := by
    intro z hzS
    have hsub : compNbhd G S z ⊆ {H.connectedComponentMk ⟨z, hzS⟩} := by
      intro c hc
      rw [Finset.mem_singleton]
      obtain ⟨v, hvc, hzv⟩ := mem_compNbhd.mp hc
      rw [← hvc]
      exact SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj v ⟨z, hzS⟩ from hzv.symm).reachable
    exact (Finset.card_le_card hsub).trans (by simp)
  by_cases hxS : x ∈ S
  · by_cases hyS : y ∈ S
    · by_contra hgt
      have h1lt : 1 < ((compNbhd G S x) ∩ (compNbhd G S y)).card := by omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp h1lt
      have hx₁ : adjComp G S x c₁ := mem_compNbhd.mp (Finset.mem_inter.mp hc₁).1
      have hy₁ : adjComp G S y c₁ := mem_compNbhd.mp (Finset.mem_inter.mp hc₁).2
      have hx₂ : adjComp G S x c₂ := mem_compNbhd.mp (Finset.mem_inter.mp hc₂).1
      have hy₂ : adjComp G S y c₂ := mem_compNbhd.mp (Finset.mem_inter.mp hc₂).2
      obtain ⟨P₁, hP₁ne, hP₁nd, hP₁ch, hP₁nc, hP₁in, hxP₁h, hyP₁l, hP₁noX, hP₁noY⟩ :=
        cgc_exists_shortest_path_in_comp G S c₁ hx₁ hy₁
      obtain ⟨P₂, hP₂ne, hP₂nd, hP₂ch, hP₂nc, hP₂in, hxP₂h, hyP₂l, hP₂noX, hP₂noY⟩ :=
        cgc_exists_shortest_path_in_comp G S c₂ hx₂ hy₂
      have hno_cross : ∀ u ∈ P₁, ∀ v ∈ P₂, u ≠ v ∧ ¬ G.Adj u v := by
        intro u hu v hv
        obtain ⟨huS, huc₁⟩ := hP₁in u hu
        obtain ⟨hvS, hvc₂⟩ := hP₂in v hv
        refine ⟨fun heq => hcne (huc₁.symm.trans (by
            have : (⟨u, huS⟩ : ↥((S : Set α)ᶜ)) = ⟨v, hvS⟩ := Subtype.ext heq
            rw [this]; exact hvc₂)),
          fun hadj => hcne (huc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
            (show H.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj).reachable).trans hvc₂))⟩
      let Q₂ := P₂.reverse
      have hQ₂ne : Q₂ ≠ [] := by simp [Q₂, hP₂ne]
      have hQ₂nd : Q₂.Nodup := List.nodup_reverse.mpr hP₂nd
      have hQ₂ch : Q₂.IsChain G.Adj := cgc_isChain_reverse (fun _ _ h => h.symm) hP₂ch
      have hQ₂len : Q₂.length = P₂.length := List.length_reverse
      have hQ₂head : Q₂.head hQ₂ne = P₂.getLast hP₂ne := by
        rw [List.head_eq_getElem_zero hQ₂ne, List.getLast_eq_getElem hP₂ne]
        simp [Q₂]
      have hQ₂last : Q₂.getLast hQ₂ne = P₂.head hP₂ne := by
        rw [List.getLast_eq_getElem hQ₂ne, List.head_eq_getElem_zero hP₂ne]
        simp only [Q₂, List.length_reverse, List.getElem_reverse]
        have hpos : 0 < P₂.length := List.length_pos_of_ne_nil hP₂ne
        congr 1; omega
      -- Build the cycle `L := x :: (P₁ ++ (y :: Q₂))`.
      let L : List α := x :: (P₁ ++ (y :: Q₂))
      have hP₁pos : 1 ≤ P₁.length := List.length_pos_of_ne_nil hP₁ne
      have hP₂pos : 1 ≤ P₂.length := List.length_pos_of_ne_nil hP₂ne
      have hLlen : L.length = 2 + P₁.length + P₂.length := by
        simp [L, Q₂]; omega
      have hL4 : 4 ≤ L.length := by omega
      have hx_not_P₁ : x ∉ P₁ := fun hx1 => (hP₁in x hx1).1 hxS
      have hx_not_Q₂ : x ∉ Q₂ := fun hx2 => (hP₂in x (List.mem_reverse.mp hx2)).1 hxS
      have hy_not_P₁ : y ∉ P₁ := fun hy1 => (hP₁in y hy1).1 hyS
      have hy_not_Q₂ : y ∉ Q₂ := fun hy2 => (hP₂in y (List.mem_reverse.mp hy2)).1 hyS
      have hLnd : L.Nodup := by
        dsimp only [L]
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hP₁nd,
          List.nodup_cons.mpr ⟨hy_not_Q₂, hQ₂nd⟩, fun u hu v hv heq => ?_⟩⟩
        · simp [hx_not_P₁, hxy, hx_not_Q₂]
        · subst heq
          rcases List.mem_cons.mp hv with rfl | huQ₂
          · exact hy_not_P₁ hu
          · exact (hno_cross u hu u (List.mem_reverse.mp huQ₂)).1 rfl
      have hyQ₂_ch : (y :: Q₂).IsChain G.Adj := by
        cases hQeq : Q₂ with
        | nil => exact (hQ₂ne hQeq).elim
        | cons q0 qs =>
          rw [List.isChain_cons_cons]
          have hq0 : q0 = P₂.getLast hP₂ne := by
            have := hQ₂head; simp [hQeq] at this; exact this
          exact ⟨hq0 ▸ hyP₂l, hQeq ▸ hQ₂ch⟩
      have hP₁yQ₂_ch : (P₁ ++ (y :: Q₂)).IsChain G.Adj :=
        cgc_isChain_append hP₁ch hyQ₂_ch (fun _ _ => by simp [hyP₁l.symm])
      have hLch : L.IsChain G.Adj := by
        cases hP1eq : P₁ with
        | nil => exact (hP₁ne hP1eq).elim
        | cons p0 ps =>
          dsimp only [L]
          rw [hP1eq, List.cons_append, List.isChain_cons_cons]
          have hp0 : p0 = P₁.head hP₁ne := by simp [hP1eq]
          exact ⟨hp0 ▸ hxP₁h, by simpa [hP1eq] using hP₁yQ₂_ch⟩
      have hLclose : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
        intro h
        have hhd : L.head h = x := rfl
        have hgl : L.getLast h = P₂.head hP₂ne := by
          have hne1 : P₁ ++ (y :: Q₂) ≠ [] := by simp
          dsimp only [L]
          rw [List.getLast_cons hne1, List.getLast_append_right (List.cons_ne_nil y Q₂),
            List.getLast_cons hQ₂ne, hQ₂last]
        rw [hhd, hgl]
        exact hxP₂h.symm
      -- Apply chordality of `G` to obtain a chord `(i, j)` of `L`.
      obtain ⟨i, j, hi, hj, hij, hwrap, hadj⟩ := hch L hL4 hLnd hLch hLclose
      -- Helper to decode `L[k]` into its 4 segments: `0`, `1..P₁.length`, `1+P₁.length`, `> 1+P₁.length`.
      have hget_0 : L[0]'(by omega) = x := rfl
      have hget_P1 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ P₁.length),
          L[k]'(by omega) = P₁[k - 1]'(by omega) := by
        intro k hk1 hk2
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        change (P₁ ++ (y :: Q₂))[k']'(by simp; omega) = P₁[k']'(by omega)
        rw [List.getElem_append_left (by omega)]
      have hget_y : L[1 + P₁.length]'(by omega) = y := by
        have hstep : L[1 + P₁.length]'(by omega) = L[P₁.length + 1]'(by omega) := by
          congr 1; omega
        rw [hstep]
        change (P₁ ++ (y :: Q₂))[P₁.length]'(by simp) = y
        rw [List.getElem_append_right (le_refl _)]
        simp
      have hget_P2 : ∀ (k : ℕ) (hk1 : 1 + P₁.length < k) (hk2 : k < L.length),
          L[k]'hk2 = P₂[L.length - 1 - k]'(by omega) := by
        intro k hk1 hk2
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        change (P₁ ++ (y :: Q₂))[k']'(by simp; omega) = P₂[L.length - 1 - (k' + 1)]'(by omega)
        rw [List.getElem_append_right (by omega)]
        have hpos : 0 < k' - P₁.length := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' - P₁.length ≠ 0)
        have hstep : (y :: Q₂)[k' - P₁.length]'(by simp [Q₂]; omega) = Q₂[m]'(by simp [Q₂]; omega) := by
          simp [hm]
        rw [hstep]
        simp only [Q₂, List.getElem_reverse]
        congr 1; omega
      -- Case split on the segment of `i` and `j`.
      by_cases hi0 : i = 0
      · subst hi0
        rw [hget_0] at hadj
        by_cases hj1 : j ≤ P₁.length
        · rw [hget_P1 j (by omega) hj1] at hadj
          exact hP₁noX (j - 1) (by omega) (by omega) hadj
        · by_cases hjy : j = 1 + P₁.length
          · subst hjy
            rw [hget_y] at hadj
            exact hnadj hadj
          · rw [hget_P2 j (by omega) hj] at hadj
            have hlt : 0 < L.length - 1 - j := by
              by_contra h0
              have : j + 1 = L.length := by omega
              exact hwrap ⟨rfl, this⟩
            exact hP₂noX (L.length - 1 - j) (by omega) hlt hadj
      · by_cases hi1 : i ≤ P₁.length
        · rw [hget_P1 i (by omega) hi1] at hadj
          by_cases hj1 : j ≤ P₁.length
          · rw [hget_P1 j (by omega) hj1] at hadj
            exact hP₁nc (i - 1) (j - 1) (by omega) (by omega) (by omega) hadj
          · by_cases hjy : j = 1 + P₁.length
            · subst hjy
              rw [hget_y] at hadj
              exact hP₁noY (i - 1) (by omega) (by omega) hadj.symm
            · rw [hget_P2 j (by omega) hj] at hadj
              exact (hno_cross (P₁[i - 1]'(by omega)) (List.getElem_mem _)
                (P₂[L.length - 1 - j]'(by omega)) (List.getElem_mem _)).2 hadj
        · by_cases hiy : i = 1 + P₁.length
          · subst hiy
            rw [hget_y, hget_P2 j (by omega) hj] at hadj
            exact hP₂noY (L.length - 1 - j) (by omega) (by omega) hadj
          · rw [hget_P2 i (by omega) hi, hget_P2 j (by omega) hj] at hadj
            exact hP₂nc (L.length - 1 - j) (L.length - 1 - i) (by omega) (by omega) (by omega)
              hadj.symm
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (hnotS_le_one y hyS)
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (hnotS_le_one x hxS)

/-- **Lemma A2 (`chordal_nonAdj_touching_sum_le`)**:
In any chordal WOWII #199 graph `G`, if distinct non-adjacent `x ≠ y ∈ S` share at least one
common component of `G - S`, then `|M_S(x) △ M_S(y)| ≤ κ - 1` and `|M_S(x)| + |M_S(y)| ≤ κ + 1`. -/
theorem chordal_nonAdj_touching_sum_le
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hch : IsChordal G)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    open scoped Classical in
    ((compNbhd G S x) ∩ (compNbhd G S y)).Nonempty →
    ((compNbhd G S x) \ (compNbhd G S y)).card +
      ((compNbhd G S y) \ (compNbhd G S x)).card ≤ vertexConnectivity G - 1 ∧
    (compNbhd G S x).card + (compNbhd G S y).card ≤ vertexConnectivity G + 1 := by
  classical
  intro hinter
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  let Mx := compNbhd G S x
  let My := compNbhd G S y
  have hinter_le1 : (Mx ∩ My).card ≤ 1 := chordal_nonAdj_common_comp_le_one hch S hxy hnadj
  have hinter_ge1 : 1 ≤ (Mx ∩ My).card := Finset.card_pos.mpr hinter
  have hinter_eq1 : (Mx ∩ My).card = 1 := by omega
  obtain ⟨c₀, hc₀⟩ := hinter
  have hx0 : adjComp G S x c₀ := mem_compNbhd.mp (Finset.mem_inter.mp hc₀).1
  have hy0 : adjComp G S y c₀ := mem_compNbhd.mp (Finset.mem_inter.mp hc₀).2
  obtain ⟨P₀, hP₀ne, hP₀nd, hP₀ch, hP₀nc, hP₀in, hxP₀h, hyP₀l, hP₀noX, hP₀noY⟩ :=
    cgc_exists_shortest_path_in_comp G S c₀ hx0 hy0
  -- Build the chordless path `Q := x :: (P₀ ++ [y])`.
  let Q : List α := x :: (P₀ ++ [y])
  have hQne : Q ≠ [] := List.cons_ne_nil x _
  have hx_not_P₀ : x ∉ P₀ := fun h => (hP₀in x h).1 hx
  have hy_not_P₀ : y ∉ P₀ := fun h => (hP₀in y h).1 hy
  have hQnd : Q.Nodup := by
    dsimp only [Q]
    refine List.nodup_cons.mpr ⟨by simp [hx_not_P₀, hxy],
      List.nodup_append.mpr ⟨hP₀nd, List.nodup_singleton y, fun u hu v hv heq => ?_⟩⟩
    rw [List.mem_singleton.mp hv] at heq
    exact hy_not_P₀ (heq ▸ hu)
  have hP₀y_ch : (P₀ ++ [y]).IsChain G.Adj :=
    cgc_isChain_append hP₀ch (List.isChain_singleton y) (fun _ _ => by simp [hyP₀l.symm])
  have hQch : Q.IsChain G.Adj := by
    cases hPeq : P₀ with
    | nil => exact (hP₀ne hPeq).elim
    | cons p0 ps =>
      dsimp only [Q]
      rw [hPeq, List.cons_append, List.isChain_cons_cons]
      have hp0 : p0 = P₀.head hP₀ne := by simp [hPeq]
      exact ⟨hp0 ▸ hxP₀h, by simpa [hPeq] using hP₀y_ch⟩
  have hQlen : Q.length = P₀.length + 2 := by simp [Q]
  have hQnc : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 1 < j → ¬ G.Adj Q[i] Q[j] := by
    intro i j hi hj hij
    have hget_P0 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ P₀.length),
        Q[k]'(by omega) = P₀[k - 1]'(by omega) := by
      intro k hk1 hk2
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change (P₀ ++ [y])[k']'(by simp; omega) = P₀[k']'(by omega)
      rw [List.getElem_append_left (by omega)]
    have hget_y : Q[P₀.length + 1]'(by omega) = y := by
      change (P₀ ++ [y])[P₀.length]'(by simp) = y
      rw [List.getElem_append_right (le_refl _)]; simp
    cases i with
    | zero =>
      change ¬ G.Adj x Q[j]
      by_cases hj1 : j ≤ P₀.length
      · rw [hget_P0 j (by omega) hj1]
        exact hP₀noX (j - 1) (by omega) (by omega)
      · have hjy : j = P₀.length + 1 := by omega
        subst hjy
        rw [hget_y]
        exact hnadj
    | succ i' =>
      have hi1 : i' + 1 ≤ P₀.length := by omega
      rw [hget_P0 (i' + 1) (by omega) hi1]
      by_cases hj1 : j ≤ P₀.length
      · rw [hget_P0 j (by omega) hj1]
        exact hP₀nc i' (j - 1) (by omega) (by omega) (by omega)
      · have hjy : j = P₀.length + 1 := by omega
        subst hjy
        rw [hget_y]
        intro hadj
        exact hP₀noY i' (by omega) (by omega) hadj.symm
  have hT_Q : (G.induce (Q.toFinset : Set α)).IsTree :=
    isTree_induce_of_chordless_chain Q hQne hQnd hQch hQnc
  -- Pick private component representatives for `Mx \ My` and `My \ Mx`.
  have hcomp_sep : ∀ (u v : ↥((S : Set α)ᶜ)),
      H.connectedComponentMk u ≠ H.connectedComponentMk v → u.1 ≠ v.1 ∧ ¬ G.Adj u.1 v.1 := by
    intro u v hne
    refine ⟨fun heq => hne (congrArg H.connectedComponentMk (Subtype.ext heq)), fun hadj =>
      hne (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj u v from hadj).reachable)⟩
  let repX (c : Comp) : α := if hc : adjComp G S x c then hc.choose.1 else x
  let repY (c : Comp) : α := if hc : adjComp G S y c then hc.choose.1 else y
  have hrepX : ∀ {c : Comp}, c ∈ Mx \ My →
      ∃ v : ↥((S : Set α)ᶜ), repX c = v.1 ∧ H.connectedComponentMk v = c ∧ G.Adj x v.1 := by
    intro c hc
    have hadj : adjComp G S x c := mem_compNbhd.mp (Finset.mem_sdiff.mp hc).1
    exact ⟨hadj.choose, by simp [repX, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
  have hrepY : ∀ {c : Comp}, c ∈ My \ Mx →
      ∃ v : ↥((S : Set α)ᶜ), repY c = v.1 ∧ H.connectedComponentMk v = c ∧ G.Adj y v.1 := by
    intro c hc
    have hadj : adjComp G S y c := mem_compNbhd.mp (Finset.mem_sdiff.mp hc).1
    exact ⟨hadj.choose, by simp [repY, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
  let Lx : Finset α := (Mx \ My).image repX
  let Ly : Finset α := (My \ Mx).image repY
  have hinjX : Set.InjOn repX ((Mx \ My : Finset Comp) : Set Comp) := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepX hc₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hc₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
  have hinjY : Set.InjOn repY ((My \ Mx : Finset Comp) : Set Comp) := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hc₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepY hc₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
  have hLx_card : Lx.card = (Mx \ My).card := Finset.card_image_of_injOn hinjX
  have hLy_card : Ly.card = (My \ Mx).card := Finset.card_image_of_injOn hinjY
  have hc₀_not_X : ∀ c ∈ Mx \ My, c ≠ c₀ := fun c hc heq =>
    (Finset.mem_sdiff.mp hc).2 (heq ▸ (Finset.mem_inter.mp hc₀).2)
  have hc₀_not_Y : ∀ c ∈ My \ Mx, c ≠ c₀ := fun c hc heq =>
    (Finset.mem_sdiff.mp hc).2 (heq ▸ (Finset.mem_inter.mp hc₀).1)
  have hLx_disj_Q : Disjoint Lx Q.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha haQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hr, hmk, _⟩ := hrepX hc
    have haQ' := List.mem_toFinset.mp haQ
    simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at haQ'
    rcases haQ' with heq | hP | heq
    · exact v.2 (hr.symm.trans heq ▸ hx)
    · obtain ⟨haS, hamk⟩ := hP₀in _ hP
      have : H.connectedComponentMk v = c₀ := by
        rw [← hamk]; congr 1; exact Subtype.ext hr.symm
      exact hc₀_not_X c hc (hmk.symm.trans this)
    · exact v.2 (hr.symm.trans heq ▸ hy)
  have hLx_uniq : ∀ a ∈ Lx, ∀ w ∈ Q.toFinset, G.Adj a w → w = x := by
    intro a ha w hw haw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hr, hmk, _⟩ := hrepX hc
    have hwQ := List.mem_toFinset.mp hw
    simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwQ
    rcases hwQ with rfl | hP | rfl
    · rfl
    · exfalso
      obtain ⟨hwS, hwmk⟩ := hP₀in w hP
      exact (hcomp_sep v ⟨w, hwS⟩ (by rw [hmk, hwmk]; exact hc₀_not_X c hc)).2 (hr ▸ haw)
    · exfalso
      exact (Finset.mem_sdiff.mp hc).2 (mem_compNbhd.mpr ⟨v, hmk, (hr ▸ haw).symm⟩)
  have hLx_ind : G.IsIndepSet (Lx : Set α) := by
    intro a ha b hb hne hadj
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg repX h)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepX hc₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepX hc₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hcne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
  have hT_QLx : (G.induce ((Q.toFinset ∪ Lx : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hT_Q (List.mem_toFinset.mpr (by simp [Q])) hLx_disj_Q
      (fun a ha => by obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨v, hr, _, hxv⟩ := hrepX hc; exact hr.symm ▸ hxv)
      hLx_uniq hLx_ind
  have hLy_disj_QLx : Disjoint Ly (Q.toFinset ∪ Lx) := by
    rw [Finset.disjoint_left]
    intro b hb hbQL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hr, hmk, _⟩ := hrepY hc
    rcases Finset.mem_union.mp hbQL with hbQ | hbLx
    · have hbQ' := List.mem_toFinset.mp hbQ
      simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hbQ'
      rcases hbQ' with heq | hP | heq
      · exact v.2 (hr.symm.trans heq ▸ hx)
      · obtain ⟨hbS, hbmk⟩ := hP₀in _ hP
        have : H.connectedComponentMk v = c₀ := by
          rw [← hbmk]; congr 1; exact Subtype.ext hr.symm
        exact hc₀_not_Y c hc (hmk.symm.trans this)
      · exact v.2 (hr.symm.trans heq ▸ hy)
    · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp hbLx
      obtain ⟨v', hr', hmk', _⟩ := hrepX hc'
      have hcne : c ≠ c' := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ (Finset.mem_sdiff.mp hc').1)
      exact (hcomp_sep v v' (by rw [hmk, hmk']; exact hcne)).1 (hr.symm.trans (heq.symm.trans hr'))
  have hLy_uniq : ∀ b ∈ Ly, ∀ w ∈ Q.toFinset ∪ Lx, G.Adj b w → w = y := by
    intro b hb w hw hbw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hr, hmk, _⟩ := hrepY hc
    rcases Finset.mem_union.mp hw with hwQ | hwLx
    · have hwQ' := List.mem_toFinset.mp hwQ
      simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwQ'
      rcases hwQ' with rfl | hP | rfl
      · exfalso
        exact (Finset.mem_sdiff.mp hc).2 (mem_compNbhd.mpr ⟨v, hmk, (hr ▸ hbw).symm⟩)
      · exfalso
        obtain ⟨hwS, hwmk⟩ := hP₀in w hP
        exact (hcomp_sep v ⟨w, hwS⟩ (by rw [hmk, hwmk]; exact hc₀_not_Y c hc)).2 (hr ▸ hbw)
      · rfl
    · exfalso
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hwLx
      obtain ⟨v', hr', hmk', _⟩ := hrepX hc'
      have hcne : c ≠ c' := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ (Finset.mem_sdiff.mp hc').1)
      exact (hcomp_sep v v' (by rw [hmk, hmk']; exact hcne)).2 (by rw [← hr, ← hr']; exact hbw)
  have hLy_ind : G.IsIndepSet (Ly : Set α) := by
    intro a ha b hb hne hadj
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg repY h)
    obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrepY hc₁
    obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrepY hc₂
    exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hcne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
  have hT_all : (G.induce (((Q.toFinset ∪ Lx) ∪ Ly : Finset α) : Set α)).IsTree :=
    isTree_induce_union_leaves hT_QLx
      (Finset.mem_union_left Lx (List.mem_toFinset.mpr (by simp [Q])))
      hLy_disj_QLx
      (fun b hb => by obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb; obtain ⟨v, hr, _, hyv⟩ := hrepY hc; exact hr.symm ▸ hyv)
      hLy_uniq hLy_ind
  have htree_le : ((Q.toFinset ∪ Lx) ∪ Ly).card ≤ largestInducedTreeSize G :=
    card_le_largestInducedTreeSize hT_all
  have hQcard : Q.toFinset.card = Q.length := List.toFinset_card_of_nodup hQnd
  have hP₀pos : 1 ≤ P₀.length := List.length_pos_of_ne_nil hP₀ne
  have hUcard : ((Q.toFinset ∪ Lx) ∪ Ly).card = Q.length + (Mx \ My).card + (My \ Mx).card := by
    rw [Finset.card_union_of_disjoint hLy_disj_QLx.symm,
      Finset.card_union_of_disjoint hLx_disj_Q.symm, hQcard, hLx_card, hLy_card]
  have hsymm : (Mx \ My).card + (My \ Mx).card ≤ vertexConnectivity G - 1 := by omega
  have h1 : (Mx \ My).card + (Mx ∩ My).card = Mx.card := Finset.card_sdiff_add_card_inter Mx My
  have h2 : (My \ Mx).card + (My ∩ Mx).card = My.card := Finset.card_sdiff_add_card_inter My Mx
  have h3 : (My ∩ Mx).card = (Mx ∩ My).card := congrArg Finset.card (Finset.inter_comm My Mx)
  exact ⟨hsymm, by dsimp only [Mx, My] at h1 h2 h3 hinter_eq1 hsymm; omega⟩

/-- Helper: every component `c` of `G - S` has at least `κ(G)` neighbors in `S` whenever
`2 ≤ c(G - S)`. -/
private lemma cgc_kappa_le_comp_deg {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    open scoped Classical in
    vertexConnectivity G ≤ (S.filter (fun x => adjComp G S x c)).card := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]; exact hsep
  obtain ⟨c', hc'ne⟩ : ∃ c' : H.ConnectedComponent, c' ≠ c := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  obtain ⟨⟨v₀, hv₀S⟩, hv₀c⟩ := Quot.exists_rep c
  obtain ⟨⟨v₁, hv₁S⟩, hv₁c⟩ := Quot.exists_rep c'
  let N : Finset α := S.filter (fun x => adjComp G S x c)
  refine vertexConnectivity_le_of_not_connected_compl (S := N) (fun hNconn => ?_)
  have hv₀N : v₀ ∉ N := fun h => hv₀S (Finset.mem_filter.mp h).1
  have hv₁N : v₁ ∉ N := fun h => hv₁S (Finset.mem_filter.mp h).1
  obtain ⟨w⟩ := hNconn.preconnected ⟨v₀, hv₀N⟩ ⟨v₁, hv₁N⟩
  have hstay : ∀ {a b : ↥((N : Set α)ᶜ)} (p : (G.induce ((N : Set α)ᶜ)).Walk a b),
      (∃ ha : a.1 ∉ S, H.connectedComponentMk ⟨a.1, ha⟩ = c) →
      (∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = c) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a z b haz _ ih =>
      rintro ⟨haS, hac⟩
      apply ih
      have hzS : z.1 ∉ S := fun hz =>
        z.2 (Finset.mem_filter.mpr ⟨hz, ⟨a.1, haS⟩, hac, haz.symm⟩)
      have hstep : H.Adj ⟨a.1, haS⟩ ⟨z.1, hzS⟩ := haz
      exact ⟨hzS, (SimpleGraph.ConnectedComponent.sound hstep.reachable).symm.trans hac⟩
  obtain ⟨_, h1c⟩ := hstay w ⟨hv₀S, hv₀c⟩
  exact hc'ne (hv₁c.symm.trans h1c)

/-- Helper: star bound `|compNbhd G S x| ≤ κ(G) + 1` in any WOWII #199 graph. -/
private lemma cgc_compNbhd_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) {x : α} (hxS : x ∈ S) :
    (compNbhd G S x).card ≤ vertexConnectivity G + 1 := by
  have := nonClique_component_nbhd_bound G hκ S x hxS
  omega

/-- Helper: double-counting `k * c(G - S) ≤ ∑ x ∈ S, |compNbhd G S x|` when `2 ≤ c(G - S)`. -/
private lemma cgc_double_count_compNbhd {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (S : Finset α)
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    vertexConnectivity G * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      ∑ x ∈ S, (compNbhd G S x).card := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum_eq : ∑ x ∈ S, (compNbhd G S x).card =
      ∑ c : H.ConnectedComponent, (S.filter (fun x => adjComp G S x c)).card := by
    have h1 : ∀ x ∈ S, (compNbhd G S x).card =
        ∑ c : H.ConnectedComponent, if adjComp G S x c then 1 else 0 := by
      intro x _
      rw [Finset.sum_boole, Nat.cast_id]
      rfl
    have h2 : ∀ c : H.ConnectedComponent, (S.filter (fun x => adjComp G S x c)).card =
        ∑ x ∈ S, if adjComp G S x c then 1 else 0 := by
      intro c; rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => (h2 c).symm)
  rw [hsum_eq, Nat.card_eq_fintype_card]
  calc vertexConnectivity G * Fintype.card H.ConnectedComponent
      = ∑ _c : H.ConnectedComponent, vertexConnectivity G := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ c : H.ConnectedComponent, (S.filter (fun x => adjComp G S x c)).card :=
          Finset.sum_le_sum (fun c _ => cgc_kappa_le_comp_deg G S hsep c)

/-- Helper: exact component count after erasing one vertex `v ∈ S`:
`c(G - (S.erase v)) = (c(G - S) - |compNbhd G S v|) + 1`. -/
private lemma cgc_comp_card_erase {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) {v : α} (hvS : v ∈ S) :
    Nat.card (G.induce (((S.erase v : Finset α) : Set α)ᶜ)).ConnectedComponent =
      (Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent - (compNbhd G S v).card) + 1 := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let A := S.erase v
  let HA := G.induce ((A : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Finite HA.ConnectedComponent := Finite.of_surjective HA.connectedComponentMk Quot.exists_rep
  let _ : Fintype HA.ConnectedComponent := Fintype.ofFinite _
  have hvA : v ∉ A := Finset.notMem_erase v S
  have hsubA : ∀ u : α, u ∉ S → u ∉ A := fun u hu hA => hu (Finset.mem_of_mem_erase hA)
  let Rest : Finset H.ConnectedComponent := Finset.univ \ compNbhd G S v
  -- Any walk in `HA` starting in a component `c ∈ Rest` stays inside `c`!
  have hstay : ∀ (c : H.ConnectedComponent), c ∈ Rest →
      ∀ {a b : ↥((A : Set α)ᶜ)} (p : HA.Walk a b),
      (∃ ha : a.1 ∉ S, H.connectedComponentMk ⟨a.1, ha⟩ = c) →
      (∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = c) := by
    intro c hc a b p
    have hnot_adj : ¬ adjComp G S v c := by
      intro h; exact (Finset.mem_sdiff.mp hc).2 (mem_compNbhd.mpr h)
    induction p with
    | nil => exact id
    | @cons a z b haz _ ih =>
      rintro ⟨haS, hac⟩
      apply ih
      have hzv : z.1 ≠ v := fun heq => hnot_adj ⟨⟨a.1, haS⟩, hac, heq ▸ haz.symm⟩
      have hzS : z.1 ∉ S := fun hz => z.2 (Finset.mem_erase.mpr ⟨hzv, hz⟩)
      have hstep : H.Adj ⟨a.1, haS⟩ ⟨z.1, hzS⟩ := haz
      exact ⟨hzS, (SimpleGraph.ConnectedComponent.sound hstep.reachable).symm.trans hac⟩
  -- Define the bijection `f : ↥Rest ⊕ Unit → HA.ConnectedComponent`.
  let f : ↥Rest ⊕ Unit → HA.ConnectedComponent := fun x =>
    match x with
    | Sum.inl c =>
      let u := (Quot.exists_rep c.1).choose
      HA.connectedComponentMk ⟨u.1, hsubA u.1 u.2⟩
    | Sum.inr () => HA.connectedComponentMk ⟨v, hvA⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    cases x₁ with
    | inl c₁ =>
      cases x₂ with
      | inl c₂ =>
        let u₁ := (Quot.exists_rep c₁.1).choose
        have hu₁ : H.connectedComponentMk u₁ = c₁.1 := (Quot.exists_rep c₁.1).choose_spec
        let u₂ := (Quot.exists_rep c₂.1).choose
        have hu₂ : H.connectedComponentMk u₂ = c₂.1 := (Quot.exists_rep c₂.1).choose_spec
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
        obtain ⟨hu₂S', hu₂c₁⟩ := hstay c₁.1 c₁.2 p ⟨u₁.2, hu₁⟩
        have hc_eq : c₁.1 = c₂.1 := by
          rw [← hu₂, ← hu₂c₁]
        exact congrArg Sum.inl (Subtype.ext hc_eq)
      | inr _ =>
        let u₁ := (Quot.exists_rep c₁.1).choose
        have hu₁ : H.connectedComponentMk u₁ = c₁.1 := (Quot.exists_rep c₁.1).choose_spec
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
        obtain ⟨hvnotS, _⟩ := hstay c₁.1 c₁.2 p ⟨u₁.2, hu₁⟩
        exact (hvnotS hvS).elim
    | inr _ =>
      cases x₂ with
      | inl c₂ =>
        let u₂ := (Quot.exists_rep c₂.1).choose
        have hu₂ : H.connectedComponentMk u₂ = c₂.1 := (Quot.exists_rep c₂.1).choose_spec
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq.symm
        obtain ⟨hvnotS, _⟩ := hstay c₂.1 c₂.2 p ⟨u₂.2, hu₂⟩
        exact (hvnotS hvS).elim
      | inr _ => rfl
  have hf_surj : Function.Surjective f := by
    intro d
    obtain ⟨⟨z, hzA⟩, rfl⟩ := Quot.exists_rep d
    by_cases hzv : z = v
    · refine ⟨Sum.inr (), ?_⟩
      exact congrArg HA.connectedComponentMk (Subtype.ext hzv.symm)
    · have hzS : z ∉ S := fun hz => hzA (Finset.mem_erase.mpr ⟨hzv, hz⟩)
      let c := H.connectedComponentMk ⟨z, hzS⟩
      by_cases hcM : c ∈ compNbhd G S v
      · refine ⟨Sum.inr (), ?_⟩
        obtain ⟨u, huc, hvu⟩ := mem_compNbhd.mp hcM
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact huc
        let incl : H →g HA := ⟨fun w => ⟨w.1, hsubA w.1 w.2⟩, fun h => h⟩
        have hreach1 : HA.Reachable ⟨v, hvA⟩ ⟨u.1, hsubA u.1 u.2⟩ :=
          Adj.reachable (G := HA) hvu
        have hreach2 : HA.Reachable ⟨u.1, hsubA u.1 u.2⟩ ⟨z, hzA⟩ := ⟨p.map incl⟩
        exact SimpleGraph.ConnectedComponent.sound (hreach1.trans hreach2)
      · have hcRest : c ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcM⟩
        refine ⟨Sum.inl ⟨c, hcRest⟩, ?_⟩
        dsimp only [f]
        let u := (Quot.exists_rep c).choose
        have hu : H.connectedComponentMk u = c := (Quot.exists_rep c).choose_spec
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hu
        let incl : H →g HA := ⟨fun w => ⟨w.1, hsubA w.1 w.2⟩, fun h => h⟩
        exact SimpleGraph.ConnectedComponent.sound ⟨p.map incl⟩
  have hbij := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  change Nat.card HA.ConnectedComponent = (Nat.card H.ConnectedComponent - (compNbhd G S v).card) + 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr hbij]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit, Rest,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- **Lemma A3 (`chordal_scattering_one_small_cut_structure`)**:
Full 5-part structural classification of any small scattering-1 cut `S` (`1 ≤ |S| < 2κ`,
`c(G - S) = |S| + 1`) in a connected chordal WOWII #199 graph `G`. -/
theorem chordal_scattering_one_small_cut_structure
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hSne : S.Nonempty)
    (hSlt : S.card < 2 * vertexConnectivity G)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    open scoped Classical in
    let k := vertexConnectivity G
    let Splus := S.filter (fun x => (compNbhd G S x).card = k + 1)
    -- (1) Every component of G - S is a clique
    (∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
      G.IsClique {v : α | ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}) ∧
    -- (2) Non-adjacent vertices in S have DISJOINT component neighborhoods
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y → Disjoint (compNbhd G S x) (compNbhd G S y)) ∧
    -- (3) For every component c of G - S, its attachment N_S(c) is a CLIQUE in S
    (∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
      G.IsClique ((S.filter (fun x => adjComp G S x c) : Finset α) : Set α)) ∧
    -- (4) Splus is a CLIQUE of size ≥ k
    (G.IsClique (Splus : Set α) ∧ k ≤ Splus.card) ∧
    -- (5) Every v ∈ S missing some x ∈ Splus touches Splus, has 3 ≤ |M_S(v)| ≤ min (k - 1) (|S| - k),
    --     and satisfies |M_S(v)| + 1 ≤ 2 * |M_S(z) ∩ M_S(v)| for every z ∈ N_S(v) ∩ Splus
    (∀ v ∈ S, (∃ x ∈ Splus, v ≠ x ∧ ¬ G.Adj v x) →
      (∃ z ∈ Splus, G.Adj v z) ∧
      3 ≤ (compNbhd G S v).card ∧
      (compNbhd G S v).card ≤ k - 1 ∧
      (compNbhd G S v).card ≤ S.card - k ∧
      ∀ z ∈ Splus, G.Adj v z →
        (compNbhd G S v).card + 1 ≤ 2 * ((compNbhd G S z) ∩ (compNbhd G S v)).card) := by
  classical
  set k := vertexConnectivity G with hk_def
  set Splus := S.filter (fun x => (compNbhd G S x).card = k + 1) with hSp_def
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have htightH : Nat.card H.ConnectedComponent = S.card + 1 := htight
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by omega
  have hcardComp : Fintype.card H.ConnectedComponent = S.card + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact htightH
  -- (1) Every component of G - S is a clique
  have h1 : ∀ c : H.ConnectedComponent,
      G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c} :=
    scattering_one_small_cut_all_cliques G hconn hκ S hSne hSlt htight
  -- (2) Non-adjacent vertices in S have disjoint component neighborhoods
  have h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y → Disjoint (compNbhd G S x) (compNbhd G S y) := by
    intro x hx y hy hxy hnadj
    by_contra hndisj
    have hinter : ((compNbhd G S x) ∩ (compNbhd G S y)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt Finset.disjoint_iff_inter_eq_empty.mpr hndisj)
    have hsum_xy : (compNbhd G S x).card + (compNbhd G S y).card ≤ k + 1 :=
      (chordal_nonAdj_touching_sum_le hch hκ S hx hy hxy hnadj hinter).2
    have hdc := cgc_double_count_compNbhd G S hsep
    rw [htight, ← hk_def] at hdc
    have hS2 : ({x, y} : Finset α) ⊆ S := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · exact Finset.mem_singleton.mp hz' ▸ hy
    have hsplit : ∑ z ∈ S, (compNbhd G S z).card =
        (compNbhd G S x).card + (compNbhd G S y).card +
          ∑ z ∈ S \ {x, y}, (compNbhd G S z).card := by
      rw [← Finset.sum_sdiff hS2, add_comm, Finset.sum_pair hxy]
    have hrest : ∑ z ∈ S \ {x, y}, (compNbhd G S z).card ≤ (S.card - 2) * (k + 1) := by
      calc ∑ z ∈ S \ {x, y}, (compNbhd G S z).card
          ≤ ∑ _z ∈ S \ {x, y}, (k + 1) :=
            Finset.sum_le_sum (fun z hz => cgc_compNbhd_card_le G hκ S (Finset.mem_sdiff.mp hz).1)
        _ = (S \ {x, y}).card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (S.card - 2) * (k + 1) := by rw [Finset.card_sdiff_of_subset hS2, Finset.card_pair hxy]
    have hS2ge : 2 ≤ S.card := by
      have := Finset.card_le_card hS2; rw [Finset.card_pair hxy] at this; exact this
    have hbound : k * (S.card + 1) ≤ (S.card - 1) * (k + 1) := by
      have hsub1 : (S.card - 2) * (k + 1) + (k + 1) = (S.card - 1) * (k + 1) := by
        rw [show S.card - 1 = (S.card - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have h1' : k * (S.card + 1) = k * S.card + k := by ring
    have h2' : (S.card - 1) * (k + 1) + (k + 1) = S.card * k + S.card := by
      have : (S.card - 1) + 1 = S.card := by omega
      calc (S.card - 1) * (k + 1) + (k + 1) = ((S.card - 1) + 1) * (k + 1) := by ring
        _ = S.card * (k + 1) := by rw [this]
        _ = S.card * k + S.card := by ring
    nlinarith
  -- (3) For every component c of G - S, N_S(c) is a clique
  have h3 : ∀ c : H.ConnectedComponent,
      G.IsClique ((S.filter (fun x => adjComp G S x c) : Finset α) : Set α) := by
    intro c x hx y hy hxy
    have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have hxc := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyS := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hyc := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    by_contra hnadj
    exact Finset.disjoint_left.mp (h2 x hxS y hyS hxy hnadj) (mem_compNbhd.mpr hxc) (mem_compNbhd.mpr hyc)
  -- (4) Splus is a clique of size ≥ k
  have h4_card : k ≤ Splus.card := by
    by_contra hlt
    have hut := (universal_toughness G hconn hκ S).2 hSne
    rw [← hk_def, ← hSp_def] at hut
    have := hut (Or.inl (by omega))
    omega
  have h4_clq : G.IsClique (Splus : Set α) := by
    intro x hx y hy hxy
    have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have hxcard := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyS := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hycard := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    by_contra hnadj
    have hdisj := h2 x hxS y hyS hxy hnadj
    have hle := Finset.card_le_univ (compNbhd G S x ∪ compNbhd G S y)
    rw [Finset.card_union_of_disjoint hdisj, hxcard, hycard, hcardComp] at hle
    omega
  -- (5) Structure of vertices `v ∈ S` missing some `x ∈ Splus`
  have h5 : ∀ v ∈ S, (∃ x ∈ Splus, v ≠ x ∧ ¬ G.Adj v x) →
      (∃ z ∈ Splus, G.Adj v z) ∧
      3 ≤ (compNbhd G S v).card ∧
      (compNbhd G S v).card ≤ k - 1 ∧
      (compNbhd G S v).card ≤ S.card - k ∧
      ∀ z ∈ Splus, G.Adj v z →
        (compNbhd G S v).card + 1 ≤ 2 * ((compNbhd G S z) ∩ (compNbhd G S v)).card := by
    intro v hvS ⟨x, hxSp, hvx, hnvx⟩
    have hxS : x ∈ S := (Finset.mem_filter.mp hxSp).1
    have hxcard : (compNbhd G S x).card = k + 1 := (Finset.mem_filter.mp hxSp).2
    have hdisj_vx : Disjoint (compNbhd G S v) (compNbhd G S x) := h2 v hvS x hxS hvx hnvx
    have hMv_le_Sk : (compNbhd G S v).card ≤ S.card - k := by
      have hle := Finset.card_le_univ (compNbhd G S v ∪ compNbhd G S x)
      rw [Finset.card_union_of_disjoint hdisj_vx, hxcard, hcardComp] at hle
      omega
    -- Lower bound `3 ≤ |compNbhd G S v|` via erasing `v` from `S`
    have hMv_ge3 : 3 ≤ (compNbhd G S v).card := by
      let A := S.erase v
      have hAne : A.Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hvx.symm, hxS⟩⟩
      have hAcard : A.card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hcA : Nat.card (G.induce ((A : Set α)ᶜ)).ConnectedComponent =
          (S.card + 1 - (compNbhd G S v).card) + 1 := by
        have hraw := cgc_comp_card_erase G S hvS
        rw [htight] at hraw
        exact hraw
      have hutA := (universal_toughness G hconn hκ A).1
      have hMv_ge2 : 2 ≤ (compNbhd G S v).card := by
        by_contra hlt; omega
      by_contra hlt3
      have hMv_eq2 : (compNbhd G S v).card = 2 := by omega
      have hAtight : Nat.card (G.induce ((A : Set α)ᶜ)).ConnectedComponent = A.card + 1 := by omega
      have hAlt : A.card < 2 * vertexConnectivity G := by rw [← hk_def]; omega
      have hAclq := scattering_one_small_cut_all_cliques G hconn hκ A hAne hAlt hAtight
      -- Pick the two distinct components `c₁ ≠ c₂` in `compNbhd G S v`
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < (compNbhd G S v).card)
      obtain ⟨u₁, hu₁c, hvu₁⟩ := mem_compNbhd.mp hc₁
      obtain ⟨u₂, hu₂c, hvu₂⟩ := mem_compNbhd.mp hc₂
      have hvA : v ∉ A := Finset.notMem_erase v S
      have hu₁A : u₁.1 ∉ A := fun h => u₁.2 (Finset.mem_of_mem_erase h)
      have hu₂A : u₂.1 ∉ A := fun h => u₂.2 (Finset.mem_of_mem_erase h)
      let HA := G.induce ((A : Set α)ᶜ)
      let dv := HA.connectedComponentMk ⟨v, hvA⟩
      have hu₁_dv : HA.connectedComponentMk ⟨u₁.1, hu₁A⟩ = dv :=
        SimpleGraph.ConnectedComponent.sound (Adj.reachable (G := HA) hvu₁.symm)
      have hu₂_dv : HA.connectedComponentMk ⟨u₂.1, hu₂A⟩ = dv :=
        SimpleGraph.ConnectedComponent.sound (Adj.reachable (G := HA) hvu₂.symm)
      have hu₁₂_ne : u₁.1 ≠ u₂.1 := fun heq => hcne (hu₁c.symm.trans (by
        have : u₁ = u₂ := Subtype.ext heq; rw [this]; exact hu₂c))
      have hu₁₂_adj : G.Adj u₁.1 u₂.1 := hAclq dv ⟨hu₁A, hu₁_dv⟩ ⟨hu₂A, hu₂_dv⟩ hu₁₂_ne
      exact hcne (hu₁c.symm.trans ((SimpleGraph.ConnectedComponent.sound
        (Adj.reachable (G := H) hu₁₂_adj)).trans hu₂c))
    -- Existence of `z ∈ Splus` adjacent to `v`
    have hex_z : ∃ z ∈ Splus, G.Adj v z := by
      by_contra hno
      push Not at hno
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (compNbhd G S v).card)
      have hsub : S.filter (fun u => adjComp G S u c) ⊆ S \ Splus := by
        intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have huc := (Finset.mem_filter.mp hu).2
        refine Finset.mem_sdiff.mpr ⟨huS, fun huSp => ?_⟩
        have hvu_ne : v ≠ u := fun heq => by
          have : v ∈ Splus := heq ▸ huSp
          exact hnvx (h4_clq this hxSp hvx)
        exact Finset.disjoint_left.mp (h2 v hvS u huS hvu_ne (hno u huSp)) hc (mem_compNbhd.mpr huc)
      have hdeg : k ≤ (S.filter (fun u => adjComp G S u c)).card :=
        cgc_kappa_le_comp_deg G S hsep c
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), ← hSp_def] at hle
      omega
    -- Branch bound `|M_S(v)| + 1 ≤ 2 * |M_S(z) ∩ M_S(v)|` for every `z ∈ Splus` adjacent to `v`
    have hbranch : ∀ z ∈ Splus, G.Adj v z →
        (compNbhd G S v).card + 1 ≤ 2 * ((compNbhd G S z) ∩ (compNbhd G S v)).card := by
      intro z hzSp hvz
      have hzS : z ∈ S := (Finset.mem_filter.mp hzSp).1
      have hzcard : (compNbhd G S z).card = k + 1 := (Finset.mem_filter.mp hzSp).2
      have hcb := (componentNeighborhood_bounds G hconn hk1 (by omega) S
        (fun w hw => cgc_compNbhd_card_le G hκ S hw)).1 z hzS v hvS hvz.ne.symm (Or.inl hvz.symm)
      have ha := Finset.card_sdiff_add_card_inter (compNbhd G S z) (compNbhd G S v)
      have hb := Finset.card_sdiff_add_card_inter (compNbhd G S v) (compNbhd G S z)
      have hc := congrArg Finset.card (Finset.inter_comm (compNbhd G S v) (compNbhd G S z))
      omega
    -- Upper bound `|compNbhd G S v| ≤ k - 1` using induced `P₃` (`v - z - x`) + private leaves
    have hMv_le_km1 : (compNbhd G S v).card ≤ k - 1 := by
      obtain ⟨z, hzSp, hvz⟩ := hex_z
      have hzS : z ∈ S := (Finset.mem_filter.mp hzSp).1
      have hzcard : (compNbhd G S z).card = k + 1 := (Finset.mem_filter.mp hzSp).2
      have hzx_ne : z ≠ x := fun heq => hnvx (heq ▸ hvz)
      have hzx_adj : G.Adj z x := h4_clq hzSp hxSp hzx_ne
      let Q : List α := [v, z, x]
      have hQnd : Q.Nodup := by simp [Q, hvz.ne, hvx, hzx_ne]
      have hQch : Q.IsChain G.Adj := by simp [Q, hvz, hzx_adj]
      have hQnc : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 1 < j → ¬ G.Adj Q[i] Q[j] := by
        intro i j hi hj hij
        simp only [Q, List.length_cons, List.length_nil] at hi hj
        have : i = 0 ∧ j = 2 := by omega
        rcases this with ⟨rfl, rfl⟩
        exact hnvx
      have hT_Q : (G.induce (Q.toFinset : Set α)).IsTree :=
        isTree_induce_of_chordless_chain Q (List.cons_ne_nil _ _) hQnd hQch hQnc
      have hcomp_sep : ∀ (u w : ↥((S : Set α)ᶜ)),
          H.connectedComponentMk u ≠ H.connectedComponentMk w → u.1 ≠ w.1 ∧ ¬ G.Adj u.1 w.1 := by
        intro u w hne
        refine ⟨fun heq => hne (congrArg H.connectedComponentMk (Subtype.ext heq)), fun hadj =>
          hne (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj u w from hadj).reachable)⟩
      let Mv := compNbhd G S v
      let Mx := compNbhd G S x
      let Mz := compNbhd G S z
      let repV (c : H.ConnectedComponent) : α := if hc : adjComp G S v c then hc.choose.1 else v
      let repX (c : H.ConnectedComponent) : α := if hc : adjComp G S x c then hc.choose.1 else x
      have hrepV : ∀ {c}, c ∈ Mv \ Mz →
          ∃ u : ↥((S : Set α)ᶜ), repV c = u.1 ∧ H.connectedComponentMk u = c ∧ G.Adj v u.1 := by
        intro c hc
        have hadj : adjComp G S v c := mem_compNbhd.mp (Finset.mem_sdiff.mp hc).1
        exact ⟨hadj.choose, by simp [repV, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
      have hrepX : ∀ {c}, c ∈ Mx \ Mz →
          ∃ u : ↥((S : Set α)ᶜ), repX c = u.1 ∧ H.connectedComponentMk u = c ∧ G.Adj x u.1 := by
        intro c hc
        have hadj : adjComp G S x c := mem_compNbhd.mp (Finset.mem_sdiff.mp hc).1
        exact ⟨hadj.choose, by simp [repX, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
      let Lv : Finset α := (Mv \ Mz).image repV
      let Lx : Finset α := (Mx \ Mz).image repX
      have hinjV : Set.InjOn repV ((Mv \ Mz : Finset _) : Set _) := by
        intro c₁ hc₁ c₂ hc₂ heq; by_contra hne
        obtain ⟨u₁, hr₁, hmk₁, _⟩ := hrepV hc₁
        obtain ⟨u₂, hr₂, hmk₂, _⟩ := hrepV hc₂
        exact (hcomp_sep u₁ u₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
      have hinjX : Set.InjOn repX ((Mx \ Mz : Finset _) : Set _) := by
        intro c₁ hc₁ c₂ hc₂ heq; by_contra hne
        obtain ⟨u₁, hr₁, hmk₁, _⟩ := hrepX hc₁
        obtain ⟨u₂, hr₂, hmk₂, _⟩ := hrepX hc₂
        exact (hcomp_sep u₁ u₂ (by rw [hmk₁, hmk₂]; exact hne)).1 (hr₁.symm.trans (heq.trans hr₂))
      have hLv_card : Lv.card = (Mv \ Mz).card := Finset.card_image_of_injOn hinjV
      have hLx_card : Lx.card = (Mx \ Mz).card := Finset.card_image_of_injOn hinjX
      have hLv_disj_Q : Disjoint Lv Q.toFinset := by
        rw [Finset.disjoint_left]; intro a ha haQ
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hr, _, _⟩ := hrepV hc
        have haQ' := List.mem_toFinset.mp haQ
        simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at haQ'
        rcases haQ' with h | h | h
        · exact u.2 (hr.symm.trans h ▸ hvS)
        · exact u.2 (hr.symm.trans h ▸ hzS)
        · exact u.2 (hr.symm.trans h ▸ hxS)
      have hLv_uniq : ∀ a ∈ Lv, ∀ w ∈ Q.toFinset, G.Adj a w → w = v := by
        intro a ha w hw haw
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hr, hmk, _⟩ := hrepV hc
        have hwQ := List.mem_toFinset.mp hw
        simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hwQ
        rcases hwQ with rfl | rfl | rfl
        · rfl
        · exact ((Finset.mem_sdiff.mp hc).2 (mem_compNbhd.mpr ⟨u, hmk, (hr ▸ haw).symm⟩)).elim
        · exact (Finset.disjoint_left.mp hdisj_vx (Finset.mem_sdiff.mp hc).1
            (mem_compNbhd.mpr ⟨u, hmk, (hr ▸ haw).symm⟩)).elim
      have hLv_ind : G.IsIndepSet (Lv : Set α) := by
        intro a ha b hb hne hadj
        obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hcne : c₁ ≠ c₂ := fun h => hne (congrArg repV h)
        obtain ⟨u₁, hr₁, hmk₁, _⟩ := hrepV hc₁
        obtain ⟨u₂, hr₂, hmk₂, _⟩ := hrepV hc₂
        exact (hcomp_sep u₁ u₂ (by rw [hmk₁, hmk₂]; exact hcne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
      have hT_QLv : (G.induce ((Q.toFinset ∪ Lv : Finset α) : Set α)).IsTree :=
        isTree_induce_union_leaves hT_Q (List.mem_toFinset.mpr (by simp [Q])) hLv_disj_Q
          (fun a ha => by obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨u, hr, _, hvu⟩ := hrepV hc; exact hr.symm ▸ hvu)
          hLv_uniq hLv_ind
      have hLx_disj_QLv : Disjoint Lx (Q.toFinset ∪ Lv) := by
        rw [Finset.disjoint_left]; intro a ha haQL
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hr, hmk, _⟩ := hrepX hc
        rcases Finset.mem_union.mp haQL with haQ | haLv
        · have haQ' := List.mem_toFinset.mp haQ
          simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at haQ'
          rcases haQ' with h | h | h
          · exact u.2 (hr.symm.trans h ▸ hvS)
          · exact u.2 (hr.symm.trans h ▸ hzS)
          · exact u.2 (hr.symm.trans h ▸ hxS)
        · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp haLv
          obtain ⟨u', hr', hmk', _⟩ := hrepV hc'
          have hcne : c ≠ c' := fun h => Finset.disjoint_right.mp hdisj_vx
            (Finset.mem_sdiff.mp hc).1 (h ▸ (Finset.mem_sdiff.mp hc').1)
          exact (hcomp_sep u u' (by rw [hmk, hmk']; exact hcne)).1 (hr.symm.trans (heq.symm.trans hr'))
      have hLx_uniq : ∀ a ∈ Lx, ∀ w ∈ Q.toFinset ∪ Lv, G.Adj a w → w = x := by
        intro a ha w hw haw
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hr, hmk, _⟩ := hrepX hc
        rcases Finset.mem_union.mp hw with hwQ | hwLv
        · have hwQ' := List.mem_toFinset.mp hwQ
          simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hwQ'
          rcases hwQ' with rfl | rfl | rfl
          · exact (Finset.disjoint_right.mp hdisj_vx (Finset.mem_sdiff.mp hc).1
              (mem_compNbhd.mpr ⟨u, hmk, (hr ▸ haw).symm⟩)).elim
          · exact ((Finset.mem_sdiff.mp hc).2 (mem_compNbhd.mpr ⟨u, hmk, (hr ▸ haw).symm⟩)).elim
          · rfl
        · exfalso
          obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hwLv
          obtain ⟨u', hr', hmk', _⟩ := hrepV hc'
          have hcne : c ≠ c' := fun h => Finset.disjoint_right.mp hdisj_vx
            (Finset.mem_sdiff.mp hc).1 (h ▸ (Finset.mem_sdiff.mp hc').1)
          exact (hcomp_sep u u' (by rw [hmk, hmk']; exact hcne)).2 (by rw [← hr, ← hr']; exact haw)
      have hLx_ind : G.IsIndepSet (Lx : Set α) := by
        intro a ha b hb hne hadj
        obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hcne : c₁ ≠ c₂ := fun h => hne (congrArg repX h)
        obtain ⟨u₁, hr₁, hmk₁, _⟩ := hrepX hc₁
        obtain ⟨u₂, hr₂, hmk₂, _⟩ := hrepX hc₂
        exact (hcomp_sep u₁ u₂ (by rw [hmk₁, hmk₂]; exact hcne)).2 (by rw [← hr₁, ← hr₂]; exact hadj)
      have hT_all : (G.induce (((Q.toFinset ∪ Lv) ∪ Lx : Finset α) : Set α)).IsTree :=
        isTree_induce_union_leaves hT_QLv
          (Finset.mem_union_left Lv (List.mem_toFinset.mpr (by simp [Q])))
          hLx_disj_QLv
          (fun a ha => by obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨u, hr, _, hxu⟩ := hrepX hc; exact hr.symm ▸ hxu)
          hLx_uniq hLx_ind
      have htree_le := card_le_largestInducedTreeSize hT_all
      rw [Finset.card_union_of_disjoint hLx_disj_QLv.symm,
        Finset.card_union_of_disjoint hLv_disj_Q.symm,
        List.toFinset_card_of_nodup hQnd, hLv_card, hLx_card] at htree_le
      have hQlen3 : Q.length = 3 := rfl
      have hsdiff_sum : (Mv \ Mz).card + (Mx \ Mz).card ≤ k - 1 := by omega
      -- Since `Disjoint Mv Mx`, `Mv ∩ Mz ⊆ Mz \ Mx`, and `|Mz \ Mx| = |Mx \ Mz|` (as `|Mz| = |Mx| = k + 1`).
      have hsub_inter : Mv ∩ Mz ⊆ Mz \ Mx := by
        intro c hc
        have hcMv := (Finset.mem_inter.mp hc).1
        have hcMz := (Finset.mem_inter.mp hc).2
        exact Finset.mem_sdiff.mpr ⟨hcMz, Finset.disjoint_left.mp hdisj_vx hcMv⟩
      have hcard_inter_le := Finset.card_le_card hsub_inter
      have h1' := Finset.card_sdiff_add_card_inter Mz Mx
      have h2' := Finset.card_sdiff_add_card_inter Mx Mz
      have h3' := congrArg Finset.card (Finset.inter_comm Mz Mx)
      have h4' := Finset.card_sdiff_add_card_inter Mv Mz
      omega
    exact ⟨hex_z, hMv_ge3, hMv_le_km1, hMv_le_Sk, hbranch⟩
  exact ⟨h1, h2, h3, ⟨h4_clq, h4_card⟩, h5⟩

/-- **Theorem A4a (`chordal_scattering_one_le_3k_div_2_isCliqueStar`)**:
In any connected chordal WOWII #199 graph `G`, every scattering-1 cut `S` with
`2 * S.card ≤ 3 * vertexConnectivity G` is a clique, and every component of `G - S` is a clique. -/
theorem chordal_scattering_one_le_3k_div_2_isCliqueStar
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hSne : S.Nonempty)
    (hSle : 2 * S.card ≤ 3 * vertexConnectivity G)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    G.IsClique (S : Set α) ∧
      ∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
        G.IsClique {v : α | ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c} := by
  classical
  set k := vertexConnectivity G with hk_def
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have hSlt : S.card < 2 * k := by omega
  have hstr := chordal_scattering_one_small_cut_structure G hch hconn hκ S hSne hSlt htight
  refine ⟨?_, hstr.1⟩
  intro u hu v hv huv
  by_contra hnadj
  have hdisj := hstr.2.1 u hu v hv huv hnadj
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcardComp : Fintype.card H.ConnectedComponent = S.card + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact htight
  have hsum_uv : (compNbhd G S u).card + (compNbhd G S v).card ≤ S.card + 1 := by
    have hle := Finset.card_le_univ (compNbhd G S u ∪ compNbhd G S v)
    rw [Finset.card_union_of_disjoint hdisj, hcardComp] at hle
    exact hle
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hdc := cgc_double_count_compNbhd G S (by omega)
  rw [htight, ← hk_def] at hdc
  have huvS : ({u, v} : Finset α) ⊆ S := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hu
    · exact Finset.mem_singleton.mp hz' ▸ hv
  have hS2ge : 2 ≤ S.card := by
    have := Finset.card_le_card huvS; rw [Finset.card_pair huv] at this; exact this
  have hsplit : ∑ z ∈ S, (compNbhd G S z).card =
      (compNbhd G S u).card + (compNbhd G S v).card +
        ∑ z ∈ S \ {u, v}, (compNbhd G S z).card := by
    rw [← Finset.sum_sdiff huvS, add_comm, Finset.sum_pair huv]
  have hrest : ∑ z ∈ S \ {u, v}, (compNbhd G S z).card ≤ (S.card - 2) * (k + 1) := by
    calc ∑ z ∈ S \ {u, v}, (compNbhd G S z).card
        ≤ ∑ _z ∈ S \ {u, v}, (k + 1) :=
          Finset.sum_le_sum (fun z hz => cgc_compNbhd_card_le G hκ S (Finset.mem_sdiff.mp hz).1)
      _ = (S \ {u, v}).card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (S.card - 2) * (k + 1) := by rw [Finset.card_sdiff_of_subset huvS, Finset.card_pair huv]
  have hcalc : (S.card - 2) * (k + 1) + 2 * (k + 1) = S.card * k + S.card := by
    have : (S.card - 2) + 2 = S.card := by omega
    calc (S.card - 2) * (k + 1) + 2 * (k + 1) = ((S.card - 2) + 2) * (k + 1) := by ring
      _ = S.card * (k + 1) := by rw [this]
      _ = S.card * k + S.card := by ring
  nlinarith

/-- **Theorem A4b (`chordal_scattering_one_le_3k_div_2_traceable`)**:
For **all `κ ≥ 1`**, every connected chordal WOWII #199 graph having ANY scattering-1 cut `S`
with `2 * S.card ≤ 3 * vertexConnectivity G` has a Hamiltonian path! -/
theorem chordal_scattering_one_le_3k_div_2_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hSne : S.Nonempty)
    (hSle : 2 * S.card ≤ 3 * vertexConnectivity G)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    HasHamiltonianPath G := by
  obtain ⟨hSclq, hcomp_clq⟩ :=
    chordal_scattering_one_le_3k_div_2_isCliqueStar G hch hconn hκ S hSne hSle htight
  refine chordalCliqueStar_wow199_complete G hconn hκ S hSclq (fun u v hreach huv => ?_) hch
  let c := (G.induce ((S : Set α)ᶜ)).connectedComponentMk u
  exact hcomp_clq c ⟨u.2, rfl⟩ ⟨v.2, (SimpleGraph.ConnectedComponent.sound hreach).symm⟩
    (fun h => huv (Subtype.ext h))

end SuiteA

/-! ### Section 2 (Suite B, Part 1): Universal Branch-Weight Bound -/

section SuiteB_BranchWeight

/-- Maximum size of a subset `T` inside component `c` of `G - S` such that `G[{x} ∪ T]` is an
induced tree. -/
noncomputable def compBranchWeight {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (x : α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : ℕ :=
  sSup {n : ℕ | ∃ T : Finset α, T.card = n ∧
    (∀ v ∈ T, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c) ∧
    (G.induce ((insert x T : Finset α) : Set α)).IsTree}

/-- **Theorem B1a (`universal_branch_weight_bound`)**:
For **every** finite graph `G` satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
(requiring neither chordality nor connectedness), every `S : Finset α`, and every `x ∈ S`:
`∑ c ∈ compNbhd G S x, compBranchWeight G S x c ≤ vertexConnectivity G + 1`. -/
theorem universal_branch_weight_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (x : α) (hxS : x ∈ S) :
    ∑ c ∈ compNbhd G S x, compBranchWeight G S x c ≤ vertexConnectivity G + 1 := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let M : Finset H.ConnectedComponent := compNbhd G S x
  -- For each `c ∈ M`, the sSup is attained by some finset `T c ⊆ c`.
  have hex_T : ∀ c : H.ConnectedComponent, c ∈ M →
      ∃ T : Finset α, T.card = compBranchWeight G S x c ∧
        (∀ v ∈ T, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
        (G.induce ((insert x T : Finset α) : Set α)).IsTree := by
    intro c hcM
    obtain ⟨u, huc, hxu⟩ := mem_compNbhd.mp hcM
    let Wset : Set ℕ := {n : ℕ | ∃ T : Finset α, T.card = n ∧
      (∀ v ∈ T, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
      (G.induce ((insert x T : Finset α) : Set α)).IsTree}
    have hWne : Wset.Nonempty := by
      refine ⟨1, {u.1}, Finset.card_singleton u.1, ?_, ?_⟩
      · intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨u.2, huc⟩
      · exact isTree_induce_star x {u.1} (fun v hv => Finset.mem_singleton.mp hv ▸ hxu)
          (by intro a ha b hb hne; rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim)
    have hWbdd : BddAbove Wset := ⟨Fintype.card α, fun n ⟨T, hTc, _⟩ => hTc ▸ Finset.card_le_univ T⟩
    exact Nat.sSup_mem hWne hWbdd
  let T : H.ConnectedComponent → Finset α := fun c => if hc : c ∈ M then (hex_T c hc).choose else ∅
  have hT_spec : ∀ c (hc : c ∈ M),
      (T c).card = compBranchWeight G S x c ∧
      (∀ v ∈ T c, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
      (G.induce ((insert x (T c) : Finset α) : Set α)).IsTree := by
    intro c hc
    have hTeq : T c = (hex_T c hc).choose := by simp [T, hc]
    rw [hTeq]
    exact (hex_T c hc).choose_spec
  let U : Finset α := insert x (M.biUnion T)
  have hx_not_biU : x ∉ M.biUnion T := by
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨c, hcM, hxc⟩
    exact (hT_spec c hcM).2.1 x hxc |>.1 hxS
  have hT_disj : Set.PairwiseDisjoint (M : Set H.ConnectedComponent) T := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
    obtain ⟨_, h1c⟩ := (hT_spec c₁ hc₁).2.1 v hv1
    obtain ⟨_, h2c⟩ := (hT_spec c₂ hc₂).2.1 v hv2
    exact hne (h1c.symm.trans h2c)
  have hno_cross : ∀ {c₁ c₂} (hc₁ : c₁ ∈ M) (hc₂ : c₂ ∈ M), c₁ ≠ c₂ →
      ∀ v₁ ∈ T c₁, ∀ v₂ ∈ T c₂, ¬ G.Adj v₁ v₂ := by
    intro c₁ c₂ hc₁ hc₂ hne v₁ hv₁ v₂ hv₂ hadj
    obtain ⟨h1S, h1c⟩ := (hT_spec c₁ hc₁).2.1 v₁ hv₁
    obtain ⟨h2S, h2c⟩ := (hT_spec c₂ hc₂).2.1 v₂ hv₂
    exact hne (h1c.symm.trans ((SimpleGraph.ConnectedComponent.sound
      (Adj.reachable (G := H) (u := ⟨v₁, h1S⟩) (v := ⟨v₂, h2S⟩) hadj)).trans h2c))
  have hUcard : U.card = 1 + ∑ c ∈ M, compBranchWeight G S x c := by
    rw [Finset.card_insert_of_notMem hx_not_biU, Finset.card_biUnion hT_disj,
      Finset.sum_congr rfl (fun c hc => (hT_spec c hc).1), add_comm]
  -- Prove `GU := G.induce (U : Set α)` is a tree.
  let GU := G.induce (U : Set α)
  have hxU : x ∈ U := Finset.mem_insert_self x _
  have hGU_conn : GU.Connected := by
    refine ⟨fun a b => ?_⟩
    have hto_x : ∀ y : ↥(U : Set α), GU.Reachable y ⟨x, hxU⟩ := by
      intro y
      rcases Finset.mem_insert.mp y.2 with hyx | hybi
      · exact (Subtype.ext hyx : y = ⟨x, hxU⟩) ▸ Reachable.refl _
      · rcases Finset.mem_biUnion.mp hybi with ⟨c, hcM, hyc⟩
        have hTc_tree := (hT_spec c hcM).2.2
        obtain ⟨p⟩ := hTc_tree.connected ⟨y.1, Finset.mem_insert_of_mem hyc⟩
          ⟨x, Finset.mem_insert_self x (T c)⟩
        let incl : G.induce ((insert x (T c) : Finset α) : Set α) →g GU :=
          { toFun := fun z => ⟨z.1, by
              rcases Finset.mem_insert.mp z.2 with hzx | hzc
              · rw [hzx]; exact hxU
              · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hcM, hzc⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map incl⟩
    exact (hto_x a).trans (hto_x b).symm
  have hGU_acyc : GU.IsAcyclic := by
    intro a p hp
    -- Helper: any neighbor in `GU` of a vertex in `T c` lies in `insert x (T c)`.
    have hnb_block : ∀ (c : H.ConnectedComponent) (hcM : c ∈ M) (u v : ↥(U : Set α)),
        u.1 ∈ T c → GU.Adj u v → v.1 ∈ insert x (T c) := by
      intro c hcM u v hu huv
      rcases Finset.mem_insert.mp v.2 with hvx | hvbi
      · rw [hvx]; exact Finset.mem_insert_self x _
      · rcases Finset.mem_biUnion.mp hvbi with ⟨c', hc'M, hvc'⟩
        by_cases hcc' : c = c'
        · exact Finset.mem_insert_of_mem (hcc' ▸ hvc')
        · exact (hno_cross hcM hc'M hcc' u.1 hu v.1 hvc' huv).elim
    -- Helper: pull a cycle lying in `insert x (T c)` into the tree `G.induce (insert x (T c))`.
    have hcontra_block : ∀ (c : H.ConnectedComponent) (hcM : c ∈ M) {u₀ : ↥(U : Set α)}
        (q : GU.Walk u₀ u₀), q.IsCycle → (∀ w ∈ q.support, w.1 ∈ insert x (T c)) → False := by
      intro c hcM u₀ q hq hq_in
      let e : GU ↪g G := SimpleGraph.Embedding.induce (U : Set α)
      let q_G : G.Walk (e u₀) (e u₀) := q.map e.toHom
      have hq_G_cyc : q_G.IsCycle := (Walk.isCycle_map_iff_of_injective e.injective).mpr hq
      have hq_G_mem : ∀ w ∈ q_G.support, w ∈ ((insert x (T c) : Finset α) : Set α) := by
        intro w hw
        dsimp only [q_G] at hw
        rw [Walk.support_map] at hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        exact hq_in z hz
      let q_Tc := q_G.induce ((insert x (T c) : Finset α) : Set α) hq_G_mem
      have hq_Tc_cyc : q_Tc.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) ((insert x (T c) : Finset α) : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) ((insert x (T c) : Finset α) : Set α)).injective).mp
        rw [show q_Tc.map _ = q_G from Walk.map_induce q_G hq_G_mem]
        exact hq_G_cyc
      exact (hT_spec c hcM).2.2.isAcyclic _ hq_Tc_cyc
    let x₀ : ↥(U : Set α) := ⟨x, hxU⟩
    by_cases hxp : x₀ ∈ p.support
    · let q := p.rotate x₀ hxp
      have hq : q.IsCycle := hp.rotate hxp
      cases hqeq : q with
      | nil => have := hq.three_le_length; simp [hqeq] at this
      | @cons _ w₁ _ hxw₁ r =>
        have hw₁_ne : w₁.1 ≠ x := (G.ne_of_adj hxw₁).symm
        have hw₁_bi : w₁.1 ∈ M.biUnion T := (Finset.mem_insert.mp w₁.2).resolve_left hw₁_ne
        obtain ⟨c₁, hc₁M, hw₁c₁⟩ := Finset.mem_biUnion.mp hw₁_bi
        have hr_nd : r.support.Nodup := by
          have htail := hq.support_nodup
          rw [hqeq, Walk.support_cons, List.tail_cons] at htail
          exact htail
        -- Prove every vertex of `r` lies in `insert x (T c₁)` by induction on `r`.
        have hstay_r : ∀ {u y : ↥(U : Set α)} (s : GU.Walk u y),
            y = x₀ → s.support.Nodup → u.1 ∈ T c₁ → ∀ w ∈ s.support, w.1 ∈ insert x (T c₁) := by
          intro u y s
          induction s with
          | nil =>
            intro hy _ hu
            subst hy
            exact ((hT_spec c₁ hc₁M).2.1 x hu |>.1 hxS).elim
          | @cons u v y huv s' ih =>
            intro hy hnd hu w hw
            have hv_in : v.1 ∈ insert x (T c₁) := hnb_block c₁ hc₁M u v hu huv
            rw [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hws'
            · exact Finset.mem_insert_of_mem hu
            · rcases Finset.mem_insert.mp hv_in with hvx | hvc₁
              · -- `v = x₀ = y`, so `s'` starts and ends at `x₀` with `Nodup` support, hence `s' = nil`!
                have hv_eq : v = y := (Subtype.ext hvx).trans hy.symm
                cases s' with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hws'
                  rw [hws', hvx]; exact Finset.mem_insert_self x _
                | @cons _ v₂ _ _ s'' =>
                  exfalso
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  have hs'_nd := hnd.2
                  rw [Walk.support_cons, List.nodup_cons] at hs'_nd
                  exact hs'_nd.1 (hv_eq ▸ Walk.end_mem_support s'')
              · rw [Walk.support_cons, List.nodup_cons] at hnd
                exact ih hy hnd.2 hvc₁ w hws'
        refine hcontra_block c₁ hc₁M q hq (fun w hw => ?_)
        rw [hqeq, Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwr
        · exact Finset.mem_insert_self x _
        · exact hstay_r r rfl hr_nd hw₁c₁ w hwr
    · -- `x₀ ∉ p.support`, so `a ∈ T c₁` and the whole cycle `p` stays inside `T c₁`.
      have ha_ne : a.1 ≠ x := fun h => hxp ((Subtype.ext h : a = x₀) ▸ Walk.start_mem_support p)
      have ha_bi : a.1 ∈ M.biUnion T := (Finset.mem_insert.mp a.2).resolve_left ha_ne
      obtain ⟨c₁, hc₁M, hac₁⟩ := Finset.mem_biUnion.mp ha_bi
      have hstay_avoid : ∀ {u v : ↥(U : Set α)} (s : GU.Walk u v),
          x₀ ∉ s.support → u.1 ∈ T c₁ → ∀ w ∈ s.support, w.1 ∈ T c₁ := by
        intro u v s
        induction s with
        | nil => intro _ hu w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
        | @cons u z _ huz s' ih =>
          intro hnx hu w hw
          have hz_in : z.1 ∈ insert x (T c₁) := hnb_block c₁ hc₁M u z hu huz
          have hz_ne : z.1 ≠ x := fun h =>
            hnx (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u ((Subtype.ext h : z = x₀) ▸ Walk.start_mem_support s'))
          have hzc₁ : z.1 ∈ T c₁ := (Finset.mem_insert.mp hz_in).resolve_left hz_ne
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hws'
          · exact hu
          · exact ih (fun h => hnx (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u h)) hzc₁ w hws'
      exact hcontra_block c₁ hc₁M p hp (fun w hw => Finset.mem_insert_of_mem (hstay_avoid p hxp hac₁ w hw))
  have htree_le : U.card ≤ largestInducedTreeSize G := card_le_largestInducedTreeSize ⟨hGU_conn, hGU_acyc⟩
  have hUcard' : U.card = 1 + ∑ c ∈ compNbhd G S x, compBranchWeight G S x c := hUcard
  omega

/-- **Theorem B1b (`pendant_star_branch_weight_ge`)**:
If component `c` of `G - S` is a star `{v₀} ∪ W` (`v₀ ∉ W`, `W` independent, every `w ∈ W`
adjacent to `v₀`) and `x ∈ S` is adjacent to `v₀`, then `W.card + 1 ≤ 2 * compBranchWeight G S x c`. -/
theorem pendant_star_branch_weight_ge
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) {x : α} (hxS : x ∈ S)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {v₀ : α} {W : Finset α}
    (hv₀W : v₀ ∉ W)
    (hD_eq : ∀ v, v ∈ insert v₀ W ↔
      ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
    (hWind : G.IsIndepSet (W : Set α))
    (hWv₀ : ∀ w ∈ W, G.Adj w v₀)
    (hxv₀ : G.Adj x v₀) :
    W.card + 1 ≤ 2 * compBranchWeight G S x c := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let Wset : Set ℕ := {n : ℕ | ∃ T : Finset α, T.card = n ∧
    (∀ v ∈ T, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
    (G.induce ((insert x T : Finset α) : Set α)).IsTree}
  have hbdd : BddAbove Wset := ⟨Fintype.card α, fun n ⟨T, hTc, _⟩ => hTc ▸ Finset.card_le_univ T⟩
  let T₁ : Finset α := W.filter (G.Adj x)
  let T₂ : Finset α := insert v₀ (W.filter (fun w => ¬ G.Adj x w))
  have hT₁_le : T₁.card ≤ compBranchWeight G S x c := by
    apply le_csSup hbdd
    refine ⟨T₁, rfl, fun v hv => (hD_eq v).mp (Finset.mem_insert_of_mem (Finset.mem_filter.mp hv).1), ?_⟩
    exact isTree_induce_star x T₁ (fun v hv => (Finset.mem_filter.mp hv).2)
      (hWind.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
  have hT₂_le : T₂.card ≤ compBranchWeight G S x c := by
    apply le_csSup hbdd
    refine ⟨T₂, rfl, fun v hv => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hv with hv0 | hvw
      · rw [hv0]; exact (hD_eq v₀).mp (Finset.mem_insert_self v₀ W)
      · exact (hD_eq v).mp (Finset.mem_insert_of_mem (Finset.mem_filter.mp hvw).1)
    · have hstar : (G.induce (T₂ : Set α)).IsTree :=
        isTree_induce_star v₀ (W.filter (fun w => ¬ G.Adj x w))
          (fun w hw => (hWv₀ w (Finset.mem_filter.mp hw).1).symm)
          (hWind.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))
      have hx_not_T₂ : x ∉ T₂ := by
        intro hxT₂
        have : x ∈ insert v₀ W := by
          rcases Finset.mem_insert.mp hxT₂ with hxv | hxw
          · rw [hxv]; exact Finset.mem_insert_self v₀ W
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hxw).1
        exact ((hD_eq x).mp this).1 hxS
      exact isTree_induce_insert_of_unique_adj hstar hx_not_T₂ (Finset.mem_insert_self v₀ _) hxv₀ (by
        intro b hb hxb
        rcases Finset.mem_insert.mp hb with rfl | hbw
        · rfl
        · exact ((Finset.mem_filter.mp hbw).2 hxb).elim)
  have hv₀_not_fil : v₀ ∉ W.filter (fun w => ¬ G.Adj x w) := fun h => hv₀W (Finset.mem_filter.mp h).1
  have hT₂_card : T₂.card = 1 + (W.filter (fun w => ¬ G.Adj x w)).card := by
    rw [Finset.card_insert_of_notMem hv₀_not_fil]; omega
  have hpart : T₁.card + (W.filter (fun w => ¬ G.Adj x w)).card = W.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h hn => hn h))]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  omega

end SuiteB_BranchWeight

/-! ### Section 3 (Suite B, Part 2): General Chordal Reductions (`R1`, Peeling, `R2`, `R3_SUPER`, `R3_MULTI`) -/

section SuiteB_Reductions

/-- A vertex `w` is **simplicial** in `G` if its open neighborhood is a clique. -/
def IsSimplicial {α : Type*} (G : SimpleGraph α) (w : α) : Prop :=
  ∀ a b : α, G.Adj w a → G.Adj w b → a ≠ b → G.Adj a b

/-- Batch deletion of an independent set `I` of simplicial vertices preserves connectedness and
keeps vertex connectivity `≥ k` whenever `1 ≤ k ≤ κ(G)` and `k + 1 ≤ |V \ I|`. -/
private lemma cgc_delete_indep_simplicial_connected_kappa
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hIsimp : ∀ w ∈ I, IsSimplicial G w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ vertexConnectivity G)
    (hcard_rem : k + 1 ≤ (Finset.univ \ I).card) :
    (G.induce ((I : Set α)ᶜ)).Connected ∧
      k ≤ vertexConnectivity (G.induce ((I : Set α)ᶜ)) := by
  classical
  have hcard_compl : Fintype.card ↥((I : Set α)ᶜ) = (Finset.univ \ I).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ I) (fun z => by simp)]
  have : Nontrivial ↥((I : Set α)ᶜ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Shortcut lemma: any walk in `G - S` between vertices outside `I` can bypass all vertices in `I`.
  have hshortcut : ∀ (S : Finset α) (a b : α) (haS : a ∉ S) (hbS : b ∉ S)
      (haI : a ∉ I) (hbI : b ∉ I),
      (G.induce ((S : Set α)ᶜ)).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ →
      (G.induce ((I ∪ S : Finset α) : Set α)ᶜ).Reachable
        ⟨a, fun h => (Finset.mem_union.mp h).elim haI haS⟩
        ⟨b, fun h => (Finset.mem_union.mp h).elim hbI hbS⟩ := by
    intro S a b haS hbS haI hbI hreach
    obtain ⟨p⟩ := hreach
    have haux : ∀ (n : ℕ) {x y : ↥((S : Set α)ᶜ)} (q : (G.induce ((S : Set α)ᶜ)).Walk x y),
        q.length ≤ n → q.IsPath → (hxI : x.1 ∉ I) → (hyI : y.1 ∉ I) →
        (G.induce ((I ∪ S : Finset α) : Set α)ᶜ).Reachable
          ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxI x.2⟩
          ⟨y.1, fun h => (Finset.mem_union.mp h).elim hyI y.2⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y q hlen hp hxI hyI
        cases q with
        | nil => exact Reachable.refl _
        | @cons _ x₂ _ hadj q' =>
          by_cases hx₂I : x₂.1 ∈ I
          · cases q' with
            | nil => exact (hyI hx₂I).elim
            | @cons _ x₃ _ hadj2 q'' =>
              have hx₃I : x₃.1 ∉ I := fun h => hIind hx₂I h (G.ne_of_adj hadj2) hadj2
              have hx₁₃ : x.1 ≠ x₃.1 := by
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                intro heq
                exact hnd.1 (Or.inr ((Subtype.ext heq : x = x₃) ▸ Walk.start_mem_support q''))
              have hjump : G.Adj x.1 x₃.1 := hIsimp x₂.1 hx₂I x.1 x₃.1 hadj.symm hadj2 hx₁₃
              have hlen'' : q''.length ≤ n - 2 := by simp at hlen; omega
              have hlt : n - 2 < n := by simp at hlen; omega
              exact (Adj.reachable (G := G.induce ((I ∪ S : Finset α) : Set α)ᶜ)
                  (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxI x.2⟩)
                  (v := ⟨x₃.1, fun h => (Finset.mem_union.mp h).elim hx₃I x₃.2⟩) hjump).trans
                (ih (n - 2) hlt q'' hlen'' hp.of_cons.of_cons hx₃I hyI)
          · have hlen' : q'.length ≤ n - 1 := by simp at hlen; omega
            have hlt : n - 1 < n := by simp at hlen; omega
            exact (Adj.reachable (G := G.induce ((I ∪ S : Finset α) : Set α)ᶜ)
                (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxI x.2⟩)
                (v := ⟨x₂.1, fun h => (Finset.mem_union.mp h).elim hx₂I x₂.2⟩) hadj).trans
              (ih (n - 1) hlt q' hlen' hp.of_cons hx₂I hyI)
    exact haux p.toPath.1.length p.toPath.1 le_rfl p.toPath.2 haI hbI
  have hconn' : (G.induce ((I : Set α)ᶜ)).Connected := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ I).card)
    have hv₀I : v₀ ∉ I := (Finset.mem_sdiff.mp hv₀).2
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨v₀, hv₀I⟩⟩ }
    have hG : (G.induce ((∅ : Finset α) : Set α)ᶜ).Reachable ⟨x.1, by simp⟩ ⟨y.1, by simp⟩ := by
      obtain ⟨p⟩ := hconn.preconnected x.1 y.1
      let f : G →g G.induce ((∅ : Finset α) : Set α)ᶜ := ⟨fun z => ⟨z, by simp⟩, fun h => h⟩
      exact ⟨p.map f⟩
    obtain ⟨q⟩ := hshortcut ∅ x.1 y.1 (by simp) (by simp) x.2 y.2 hG
    let g : G.induce ((I ∪ (∅ : Finset α) : Finset α) : Set α)ᶜ →g G.induce ((I : Set α)ᶜ) :=
      ⟨fun z => ⟨z.1, by simpa using z.2⟩, fun h => h⟩
    exact ⟨q.map g⟩
  refine ⟨hconn', card_le_vertexConnectivity_of_forall_connected (by omega) (fun S hSlt => ?_)⟩
  let SG : Finset α := S.image Subtype.val
  have hSG_card : SG.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hconnSG : (G.induce ((SG : Set α)ᶜ)).Connected :=
    connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
  have hdisj_ISG : Disjoint I SG := Finset.disjoint_right.mpr (fun v hv => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact u.2)
  have hne_compl : ((Finset.univ \ I) \ SG).Nonempty := Finset.card_pos.mp (by
    have hsub : SG ⊆ Finset.univ \ I := fun v hv => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
    rw [Finset.card_sdiff_of_subset hsub]; omega)
  obtain ⟨v₀, hv₀⟩ := hne_compl
  have hv₀I : v₀ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv₀).1).2
  have hv₀notS : (⟨v₀, hv₀I⟩ : ↥((I : Set α)ᶜ)) ∉ S := fun h =>
    (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨⟨v₀, hv₀I⟩, hv₀notS⟩⟩ }
  have hxnotSG : x.1.1 ∉ SG := fun h => by
    obtain ⟨z, hzS, heq⟩ := Finset.mem_image.mp h; exact x.2 (Subtype.ext heq ▸ hzS)
  have hynotSG : y.1.1 ∉ SG := fun h => by
    obtain ⟨z, hzS, heq⟩ := Finset.mem_image.mp h; exact y.2 (Subtype.ext heq ▸ hzS)
  obtain ⟨q⟩ := hshortcut SG x.1.1 y.1.1 hxnotSG hynotSG x.1.2 y.1.2
    (hconnSG.preconnected ⟨x.1.1, hxnotSG⟩ ⟨y.1.1, hynotSG⟩)
  let g : G.induce ((I ∪ SG : Finset α) : Set α)ᶜ →g
      (G.induce ((I : Set α)ᶜ)).induce ((S : Set ↥((I : Set α)ᶜ))ᶜ) :=
    { toFun := fun z =>
        have hzI : z.1 ∉ I := fun h => z.2 (Finset.mem_union_left SG h)
        have hzS : (⟨z.1, hzI⟩ : ↥((I : Set α)ᶜ)) ∉ S := fun h =>
          z.2 (Finset.mem_union_right I (Finset.mem_image.mpr ⟨⟨z.1, hzI⟩, h, rfl⟩))
        ⟨⟨z.1, hzI⟩, hzS⟩
      map_rel' := fun h => h }
  exact ⟨q.map g⟩

/-- **Theorem B2a (`chordal_twin_simplicial_reduction` — Reduction `R1`)**:
Deleting one vertex `w₁` of an adjacent pair of simplicial vertices (`w₁ ~ w₂`) preserves
connectedness, `κ`, `tree`, chordality, and lifts `HasHamiltonianPath`. -/
theorem chordal_twin_simplicial_reduction
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hnot_clq : vertexConnectivity G ≤ Fintype.card α - 2)
    {w₁ w₂ : α} (hne : w₁ ≠ w₂) (hadj : G.Adj w₁ w₂)
    (hsimp₁ : IsSimplicial G w₁) (hsimp₂ : IsSimplicial G w₂) :
    let S : Set α := ({w₁}ᶜ : Set α)
    (G.induce S).Connected ∧
    vertexConnectivity G ≤ vertexConnectivity (G.induce S) ∧
    largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G ∧
    (IsChordal G → IsChordal (G.induce S)) ∧
    (HasHamiltonianPath (G.induce S) → HasHamiltonianPath G) := by
  classical
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  -- True-twin equivalence on vertices other than `w₁, w₂`
  have htwin : ∀ z : α, z ≠ w₁ → z ≠ w₂ → (G.Adj w₁ z ↔ G.Adj w₂ z) := by
    intro z hz₁ hz₂
    exact ⟨fun h => hsimp₁ w₂ z hadj h hz₂.symm, fun h => hsimp₂ w₁ z hadj.symm h hz₁.symm⟩
  -- Connectedness and `κ` via batch simplicial deletion on `{w₁}`
  have hcard_rem : vertexConnectivity G + 1 ≤ (Finset.univ \ ({w₁} : Finset α)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
    omega
  have hdel := cgc_delete_indep_simplicial_connected_kappa hconn {w₁}
    (by intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim)
    (fun w hw => (Finset.mem_singleton.mp hw) ▸ hsimp₁) hk1 le_rfl hcard_rem
  have heq_set : (({w₁} : Finset α) : Set α)ᶜ = ({w₁}ᶜ : Set α) := by simp
  have hconn' : (G.induce ({w₁}ᶜ : Set α)).Connected := heq_set ▸ hdel.1
  have hκ' : vertexConnectivity G ≤ vertexConnectivity (G.induce ({w₁}ᶜ : Set α)) := by
    let iso : G.induce (({w₁} : Finset α) : Set α)ᶜ ≃g G.induce ({w₁}ᶜ : Set α) :=
      { toFun := fun u => ⟨u.1, by simpa using u.2⟩
        invFun := fun u => ⟨u.1, by simp [u.2]⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    rw [← cgc_vertexConnectivity_eq_of_iso iso]
    exact hdel.2
  refine ⟨hconn', hκ', largestInducedTreeSize_induce_le G _, fun hch => cgc_isChordal_induce hch _,
    fun hham => ?_⟩
  obtain ⟨L, _, hLnd, hLch, hLcov⟩ := cgc_hamPath_induce_to_chain hham
  have hw₁_notL : w₁ ∉ L := fun h => ((hLcov w₁).mp h) rfl
  have hw₂_inL : w₂ ∈ L := (hLcov w₂).mpr hne.symm
  obtain ⟨P, Q, hLeq⟩ := List.append_of_mem hw₂_inL
  have hPnd : P.Nodup := (List.nodup_append.mp (hLeq ▸ hLnd)).1
  have hw₂Q_nd : (w₂ :: Q).Nodup := (List.nodup_append.mp (hLeq ▸ hLnd)).2.1
  have hdisjPQ : ∀ a ∈ P, ∀ b ∈ w₂ :: Q, a ≠ b := (List.nodup_append.mp (hLeq ▸ hLnd)).2.2
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hLch)).1
  have hw₂Q_ch : (w₂ :: Q).IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hLch)).2.1
  have hw₁_notP : w₁ ∉ P := fun h => hw₁_notL (hLeq ▸ List.mem_append_left _ h)
  have hw₁_notQ : w₁ ∉ w₂ :: Q := fun h => hw₁_notL (hLeq ▸ List.mem_append_right _ h)
  let L' : List α := P ++ (w₁ :: w₂ :: Q)
  have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hPnd, List.nodup_cons.mpr ⟨hw₁_notQ, hw₂Q_nd⟩,
    fun a ha b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact fun heq => hw₁_notP (heq ▸ ha)
      · exact hdisjPQ a ha b hb'⟩
  have hw₁w₂Q_ch : (w₁ :: w₂ :: Q).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨hadj, hw₂Q_ch⟩
  have hL'ch : L'.IsChain G.Adj := cgc_isChain_append hPch hw₁w₂Q_ch (fun hPne _ => by
    have hx_w₂ : G.Adj (P.getLast hPne) w₂ :=
      (List.isChain_append.mp (hLeq ▸ hLch)).2.2 (P.getLast hPne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPne]) w₂ (by simp)
    have hx_ne1 : P.getLast hPne ≠ w₁ := fun h => hw₁_notP (h ▸ List.getLast_mem hPne)
    have hx_ne2 : P.getLast hPne ≠ w₂ := hx_w₂.ne
    exact ((htwin (P.getLast hPne) hx_ne1 hx_ne2).mpr hx_w₂.symm).symm)
  exact hasHamiltonianPath_of_chain L' hL'nd hL'ch (fun v => by
    by_cases hv : v = w₁
    · subst hv; simp [L']
    · have hvL : v ∈ P ++ w₂ :: Q := hLeq ▸ (hLcov v).mpr hv
      simp only [L', List.mem_append, List.mem_cons] at hvL ⊢
      tauto)

/-- **Corollary B2b (`chordal_simplicial_indep_of_no_twins`)**:
If `G` has no adjacent pair of simplicial vertices, then the set of all simplicial vertices is
an independent set. -/
theorem chordal_simplicial_indep_of_no_twins
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hno_twins : ∀ u v : α, u ≠ v → IsSimplicial G u → IsSimplicial G v → ¬ G.Adj u v) :
    open scoped Classical in
    G.IsIndepSet ((Finset.univ.filter (IsSimplicial G) : Finset α) : Set α) := by
  classical
  intro u hu v hv hne
  exact hno_twins u v hne (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2

/-- **Corollary B2c (`chordal_simplicial_peeling_heredity`)**:
In any connected graph `G` with no adjacent simplicial vertices, peeling away all simplicial
vertices `I₀` to obtain the core `S₀ := univ \ I₀` (assuming `κ(G) + 1 ≤ |S₀|`) preserves
connectedness, `κ(G) ≤ κ(G[S₀])`, `tree(G[S₀]) ≤ tree(G)`, and chordality. -/
theorem chordal_simplicial_peeling_heredity
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hno_twins : ∀ u v : α, u ≠ v → IsSimplicial G u → IsSimplicial G v → ¬ G.Adj u v) :
    open scoped Classical in
    let I₀ := Finset.univ.filter (IsSimplicial G)
    let S₀ := Finset.univ \ I₀
    vertexConnectivity G + 1 ≤ S₀.card →
    (G.induce (S₀ : Set α)).Connected ∧
    vertexConnectivity G ≤ vertexConnectivity (G.induce (S₀ : Set α)) ∧
    largestInducedTreeSize (G.induce (S₀ : Set α)) ≤ largestInducedTreeSize G ∧
    (IsChordal G → IsChordal (G.induce (S₀ : Set α))) := by
  classical
  dsimp only
  intro hS₀_card
  let I₀ := Finset.univ.filter (IsSimplicial G)
  let S₀ := Finset.univ \ I₀
  have hIind : G.IsIndepSet (I₀ : Set α) := chordal_simplicial_indep_of_no_twins G hno_twins
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  have hdel := cgc_delete_indep_simplicial_connected_kappa hconn I₀ hIind
    (fun w hw => (Finset.mem_filter.mp hw).2) hk1 le_rfl hS₀_card
  let iso : G.induce ((I₀ : Set α)ᶜ) ≃g G.induce (S₀ : Set α) :=
    { toFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
      invFun := fun u => ⟨u.1, by
        have := Finset.mem_sdiff.mp (Finset.mem_coe.mp u.2); exact this.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨iso.connected_iff.mp hdel.1, ?_, largestInducedTreeSize_induce_le G _,
    fun hch => cgc_isChordal_induce hch _⟩
  rw [← cgc_vertexConnectivity_eq_of_iso iso]
  exact hdel.2

/-- **Corollary B2d (`chordal_simplicial_peeling_traceable_iff`)**:
Exact traceability equivalence for twin-free simplicial peeling: `HasHamiltonianPath G` holds iff
`G[S₀]` has a Hamiltonian chain `P₀` together with an injective slot assignment `φ : ↥I₀ → Fin (P₀.length + 1)`
placing each simplicial vertex `w ∈ I₀` at a valid endpoint or internal edge of `P₀`. -/
theorem chordal_simplicial_peeling_traceable_iff
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hno_twins : ∀ u v : α, u ≠ v → IsSimplicial G u → IsSimplicial G v → ¬ G.Adj u v) :
    open scoped Classical in
    let I₀ := Finset.univ.filter (IsSimplicial G)
    let S₀ := Finset.univ \ I₀
    S₀.Nonempty →
    (HasHamiltonianPath G ↔
      ∃ (P₀ : List α) (hP₀_ne : P₀ ≠ []),
        P₀.Nodup ∧ P₀.IsChain G.Adj ∧ (∀ v : α, v ∈ P₀ ↔ v ∈ S₀) ∧
        ∃ φ : ↥I₀ → Fin (P₀.length + 1),
          Function.Injective φ ∧
          ∀ w : ↥I₀,
            if h0 : (φ w).1 = 0 then G.Adj w.1 (P₀.head hP₀_ne)
            else if hlast : (φ w).1 = P₀.length then G.Adj (P₀.getLast hP₀_ne) w.1
            else G.Adj (P₀[(φ w).1 - 1]'(by omega)) w.1 ∧ G.Adj w.1 (P₀[(φ w).1]'(by omega))) := by
  classical
  dsimp only
  intro hS₀_ne
  let I₀ := Finset.univ.filter (IsSimplicial G)
  let S₀ := Finset.univ \ I₀
  have hIind : G.IsIndepSet (I₀ : Set α) := chordal_simplicial_indep_of_no_twins G hno_twins
  have hmem_S₀ : ∀ v : α, v ∈ S₀ ↔ v ∉ I₀ := fun v => by simp [S₀]
  constructor
  · -- `(→)` Bypass all `w ∈ I₀` along a Hamiltonian chain `L` of `G`.
    intro hham
    obtain ⟨L, hLne, hLnd, hLch, hLcov⟩ := cgc_hamPath_to_chain hham
    let P₀ : List α := L.filter (fun v => decide (v ∈ S₀))
    have hP₀_mem : ∀ v : α, v ∈ P₀ ↔ v ∈ S₀ := fun v => by
      simp [P₀, hLcov v]
    have hP₀_ne : P₀ ≠ [] := by
      obtain ⟨s, hs⟩ := hS₀_ne
      exact List.ne_nil_of_mem ((hP₀_mem s).mpr hs)
    have hP₀_nd : P₀.Nodup := hLnd.filter _
    -- Prove `(M.filter (· ∈ S₀)).IsChain G.Adj` for every `Nodup` `G.Adj`-chain `M`.
    have hfilter_chain : ∀ (n : ℕ) (M : List α), M.length ≤ n → M.Nodup → M.IsChain G.Adj →
        (M.filter (fun v => decide (v ∈ S₀))).IsChain G.Adj := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hlen hnd hch
        cases M with
        | nil => simp
        | cons a t =>
          by_cases haS : a ∈ S₀
          · cases t with
            | nil => simp [haS]
            | cons b t' =>
              have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
              have hbt_ch : (b :: t').IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
              have hbt_nd : (b :: t').Nodup := (List.nodup_cons.mp hnd).2
              by_cases hbS : b ∈ S₀
              · rw [List.filter_cons_of_pos (by simp [haS]), List.filter_cons_of_pos (by simp [hbS]),
                  List.isChain_cons_cons]
                refine ⟨hab, ?_⟩
                have hrec := ih (n - 1) (by simp only [List.length_cons] at hlen; omega) (b :: t')
                  (by simp only [List.length_cons] at hlen ⊢; omega) hbt_nd hbt_ch
                rwa [List.filter_cons_of_pos (by simp [hbS])] at hrec
              · have hbI : b ∈ I₀ := by simpa [hmem_S₀] using hbS
                cases t' with
                | nil => simp [haS, hbS]
                | cons c t'' =>
                  have hbc : G.Adj b c := (List.isChain_cons_cons.mp hbt_ch).1
                  have hct_ch : (c :: t'').IsChain G.Adj := (List.isChain_cons_cons.mp hbt_ch).2
                  have hct_nd : (c :: t'').Nodup := (List.nodup_cons.mp hbt_nd).2
                  have hcS : c ∈ S₀ := by
                    rw [hmem_S₀]; intro hcI
                    exact hIind hbI hcI hbc.ne hbc
                  have hac_ne : a ≠ c := by
                    have ha_not := (List.nodup_cons.mp hnd).1
                    intro heq; exact ha_not (heq ▸ List.mem_cons_of_mem b (List.mem_cons_self ..))
                  have hac : G.Adj a c :=
                    (Finset.mem_filter.mp hbI).2 a c hab.symm hbc hac_ne
                  rw [List.filter_cons_of_pos (by simp [haS]), List.filter_cons_of_neg (by simp [hbS]),
                    List.filter_cons_of_pos (by simp [hcS]), List.isChain_cons_cons]
                  refine ⟨hac, ?_⟩
                  have hrec := ih (n - 2) (by simp only [List.length_cons] at hlen; omega) (c :: t'')
                    (by simp only [List.length_cons] at hlen ⊢; omega) hct_nd hct_ch
                  rwa [List.filter_cons_of_pos (by simp [hcS])] at hrec
          · rw [List.filter_cons_of_neg (by simp [haS])]
            exact ih (n - 1) (by simp at hlen; omega) t (by simp at hlen; omega)
              (List.nodup_cons.mp hnd).2 (List.IsChain.tail hch)
    have hP₀_ch : P₀.IsChain G.Adj := hfilter_chain L.length L le_rfl hLnd hLch
    -- Index of each vertex in `L`.
    have hex_idx : ∀ v : α, ∃ i : ℕ, ∃ hi : i < L.length, L[i]'hi = v :=
      fun v => List.getElem_of_mem (hLcov v)
    let idx (v : α) : ℕ := (hex_idx v).choose
    have hidx_lt : ∀ v : α, idx v < L.length := fun v => (hex_idx v).choose_spec.choose
    have hidx_get : ∀ v : α, L[idx v]'(hidx_lt v) = v := fun v => (hex_idx v).choose_spec.choose_spec
    -- Decomposition of `P₀` around `w ∈ I₀`: `P₀ = A_w ++ B_w`.
    have hsplit_P₀ : ∀ w : ↥I₀,
        P₀ = (L.take (idx w.1)).filter (fun v => decide (v ∈ S₀)) ++
             (L.drop (idx w.1 + 1)).filter (fun v => decide (v ∈ S₀)) := by
      intro w
      have hwS : w.1 ∉ S₀ := fun h => (hmem_S₀ w.1).mp h w.2
      have hLsplit : L = L.take (idx w.1) ++ w.1 :: L.drop (idx w.1 + 1) := by
        have h0 := List.cons_getElem_drop_succ (h := hidx_lt w.1)
        rw [hidx_get w.1] at h0
        rw [h0, List.take_append_drop]
      dsimp only [P₀]
      conv_lhs => rw [hLsplit]
      rw [List.filter_append, List.filter_cons_of_neg (by simp [hwS])]
    let φ : ↥I₀ → Fin (P₀.length + 1) := fun w =>
      ⟨((L.take (idx w.1)).filter (fun v => decide (v ∈ S₀))).length, by
        have hlen := congrArg List.length (hsplit_P₀ w)
        rw [List.length_append] at hlen; omega⟩
    -- Prove `φ` is injective: between any two `w₁, w₂ ∈ I₀` in `L`, there lies an element of `S₀`.
    have hφ_inj : Function.Injective φ := by
      intro w₁ w₂ heq
      by_contra hne
      have hne_val : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
      have hidx_ne : idx w₁.1 ≠ idx w₂.1 := fun h => hne_val (by
        rw [← hidx_get w₁.1, ← hidx_get w₂.1]; simp [h])
      have hmono : ∀ a b : ↥I₀, idx a.1 < idx b.1 → (φ a).1 < (φ b).1 := by
        intro a b hab
        have hstep_lt : idx a.1 + 1 < L.length := by have := hidx_lt b.1; omega
        have hadj_next : G.Adj a.1 (L[idx a.1 + 1]'hstep_lt) := by
          have := List.isChain_iff_getElem.mp hLch (idx a.1) hstep_lt
          rwa [hidx_get a.1] at this
        have hnext_S : L[idx a.1 + 1]'hstep_lt ∈ S₀ := by
          rw [hmem_S₀]; intro hI
          exact hIind a.2 hI hadj_next.ne hadj_next
        have hne_ab : idx a.1 + 1 ≠ idx b.1 := fun h => by
          have : L[idx a.1 + 1]'hstep_lt = b.1 := by rw [← hidx_get b.1]; simp [h]
          exact (hmem_S₀ b.1).mp (this ▸ hnext_S) b.2
        have hle_take : idx a.1 + 2 ≤ idx b.1 := by omega
        -- `L.take (idx b.1) = L.take (idx a.1) ++ [a.1, L[idx a.1 + 1]] ++ ...`
        have htake_eq : L.take (idx b.1) = L.take (idx a.1) ++
            ((L.drop (idx a.1)).take (idx b.1 - idx a.1)) := by
          rw [← List.take_add, Nat.add_sub_cancel' (by omega)]
        have hmid_mem : L[idx a.1 + 1]'hstep_lt ∈ (L.drop (idx a.1)).take (idx b.1 - idx a.1) := by
          have h1 : 1 < ((L.drop (idx a.1)).take (idx b.1 - idx a.1)).length := by
            simp [List.length_take, List.length_drop]; have := hidx_lt b.1; omega
          have hget : ((L.drop (idx a.1)).take (idx b.1 - idx a.1))[1]'h1 = L[idx a.1 + 1]'hstep_lt := by
            simp [List.getElem_take, List.getElem_drop]
          rw [← hget]; exact List.getElem_mem h1
        have hmid_pos : 0 < (((L.drop (idx a.1)).take (idx b.1 - idx a.1)).filter
            (fun v => decide (v ∈ S₀))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hmid_mem, by simp [hnext_S]⟩)
        change ((L.take (idx a.1)).filter _).length < ((L.take (idx b.1)).filter _).length
        rw [htake_eq, List.filter_append, List.length_append]
        omega
      rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have := hmono w₁ w₂ hlt; rw [heq] at this; omega
      · have := hmono w₂ w₁ hgt; rw [heq] at this; omega
    -- Prove slot adjacency for every `w : ↥I₀`.
    refine ⟨P₀, hP₀_ne, hP₀_nd, hP₀_ch, hP₀_mem, φ, hφ_inj, fun w => ?_⟩
    set A := (L.take (idx w.1)).filter (fun v => decide (v ∈ S₀)) with hA_def
    set B := (L.drop (idx w.1 + 1)).filter (fun v => decide (v ∈ S₀)) with hB_def
    have hAB : P₀ = A ++ B := hsplit_P₀ w
    have hφw : (φ w).1 = A.length := rfl
    -- Helper: if `idx w.1 > 0`, then `L[idx w.1 - 1] ∈ S₀` and `A` ends with it.
    have hprev_S : ∀ hpos : 0 < idx w.1,
        L[idx w.1 - 1]'(by have := hidx_lt w.1; omega) ∈ S₀ ∧
        G.Adj (L[idx w.1 - 1]'(by have := hidx_lt w.1; omega)) w.1 ∧
        ∃ hAne : A ≠ [], A.getLast hAne = L[idx w.1 - 1]'(by have := hidx_lt w.1; omega) := by
      intro hpos
      have hstep : G.Adj (L[idx w.1 - 1]'(by have := hidx_lt w.1; omega)) w.1 := by
        have h1 := List.isChain_iff_getElem.mp hLch (idx w.1 - 1) (by have := hidx_lt w.1; omega)
        have h2 : L[idx w.1 - 1 + 1]'(by have := hidx_lt w.1; omega) = w.1 := by
          convert hidx_get w.1 using 2; omega
        rwa [h2] at h1
      have hS : L[idx w.1 - 1]'(by have := hidx_lt w.1; omega) ∈ S₀ := by
        rw [hmem_S₀]; intro hI; exact hIind hI w.2 hstep.ne hstep
      have htake_split : L.take (idx w.1) = L.take (idx w.1 - 1) ++ [L[idx w.1 - 1]'(by have := hidx_lt w.1; omega)] := by
        have h := List.take_succ_eq_append_getElem (l := L) (i := idx w.1 - 1) (by have := hidx_lt w.1; omega)
        have heq_idx : idx w.1 - 1 + 1 = idx w.1 := by omega
        rwa [heq_idx] at h
      have hAeq : A = (L.take (idx w.1 - 1)).filter (fun v => decide (v ∈ S₀)) ++
          [L[idx w.1 - 1]'(by have := hidx_lt w.1; omega)] := by
        rw [hA_def, htake_split, List.filter_append, List.filter_cons_of_pos (by simp [hS]), List.filter_nil]
      refine ⟨hS, hstep, ?_, ?_⟩
      · rw [hAeq]; simp
      · simp [hAeq]
    -- Helper: if `idx w.1 + 1 < L.length`, then `L[idx w.1 + 1] ∈ S₀` and `B` starts with it.
    have hnext_S : ∀ hlt : idx w.1 + 1 < L.length,
        L[idx w.1 + 1]'hlt ∈ S₀ ∧
        G.Adj w.1 (L[idx w.1 + 1]'hlt) ∧
        ∃ hBne : B ≠ [], B.head hBne = L[idx w.1 + 1]'hlt := by
      intro hlt
      have hstep : G.Adj w.1 (L[idx w.1 + 1]'hlt) := by
        have h1 := List.isChain_iff_getElem.mp hLch (idx w.1) hlt
        rwa [hidx_get w.1] at h1
      have hS : L[idx w.1 + 1]'hlt ∈ S₀ := by
        rw [hmem_S₀]; intro hI; exact hIind w.2 hI hstep.ne hstep
      have hdrop_split : L.drop (idx w.1 + 1) = L[idx w.1 + 1]'hlt :: L.drop (idx w.1 + 2) :=
        List.drop_eq_getElem_cons hlt
      have hBeq : B = L[idx w.1 + 1]'hlt :: (L.drop (idx w.1 + 2)).filter (fun v => decide (v ∈ S₀)) := by
        rw [hB_def, hdrop_split, List.filter_cons_of_pos (by simp [hS])]
      exact ⟨hS, hstep, by rw [hBeq]; exact List.cons_ne_nil _ _, by simp [hBeq]⟩
    split_ifs with h0 hlast
    · -- `A.length = 0`, so `A = []`, `P₀ = B ≠ []`, `idx w.1 + 1 < L.length`.
      have hA_nil : A = [] := List.eq_nil_of_length_eq_zero h0
      have hP₀_eqB : P₀ = B := by rw [hAB, hA_nil, List.nil_append]
      have hlt : idx w.1 + 1 < L.length := by
        by_contra hge
        have hB_nil : B = [] := by
          rw [hB_def, List.drop_eq_nil_of_le (by omega), List.filter_nil]
        exact hP₀_ne (hP₀_eqB.trans hB_nil)
      obtain ⟨_, hstep, hBne, hBhead⟩ := hnext_S hlt
      have : P₀.head hP₀_ne = B.head hBne := by simp [hP₀_eqB]
      rw [this, hBhead]; exact hstep
    · -- `A.length = P₀.length`, so `B = []`, `P₀ = A ≠ []`, `0 < idx w.1`.
      have hB_nil : B = [] := by
        have hlen := congrArg List.length hAB
        rw [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hP₀_eqA : P₀ = A := by rw [hAB, hB_nil, List.append_nil]
      have hpos : 0 < idx w.1 := by
        by_contra h0'
        have hA_nil : A = [] := by
          have hz : idx w.1 = 0 := by omega
          rw [hA_def, hz, List.take_zero, List.filter_nil]
        exact hP₀_ne (hP₀_eqA.trans hA_nil)
      obtain ⟨_, hstep, hAne, hAlast⟩ := hprev_S hpos
      have : P₀.getLast hP₀_ne = A.getLast hAne := by simp [hP₀_eqA]
      rw [this, hAlast]; exact hstep
    · -- `0 < A.length < P₀.length`, so both `A ≠ []` and `B ≠ []`.
      have hAne : A ≠ [] := fun h => h0 (by simp [hφw, h])
      have hBne : B ≠ [] := fun h => by
        have hlen := congrArg List.length hAB
        rw [h, List.append_nil] at hlen
        exact hlast hlen.symm
      have hpos : 0 < idx w.1 := by
        by_contra h0'
        have hz : idx w.1 = 0 := by omega
        exact hAne (by rw [hA_def, hz, List.take_zero, List.filter_nil])
      have hlt : idx w.1 + 1 < L.length := by
        by_contra hge
        exact hBne (by rw [hB_def, List.drop_eq_nil_of_le (by omega), List.filter_nil])
      obtain ⟨_, hstep1, _, hAlast⟩ := hprev_S hpos
      obtain ⟨_, hstep2, _, hBhead⟩ := hnext_S hlt
      have hget1 : P₀[(φ w).1 - 1]'(by omega) = A.getLast hAne := by
        rw [List.getLast_eq_getElem hAne]
        simp only [hAB, hφw]
        exact List.getElem_append_left (by have := List.length_pos_of_ne_nil hAne; omega)
      have hget2 : P₀[(φ w).1]'(by omega) = B.head hBne := by
        rw [List.head_eq_getElem_zero hBne]
        simp only [hAB, hφw, List.getElem_append_right (le_refl _), Nat.sub_self]
      rw [hget1, hAlast, hget2, hBhead]
      exact ⟨hstep1, hstep2⟩
  · -- `(←)` Interleave each `w ∈ I₀` into slot `φ w` of `P₀`.
    rintro ⟨P₀, hP₀_ne, hP₀_nd, hP₀_ch, hP₀_mem, φ, hφ_inj, hslot⟩
    let m := P₀.length
    have hm1 : 1 ≤ m := List.length_pos_of_ne_nil hP₀_ne
    let slotOpt (k : Fin (m + 1)) : List α :=
      if h : ∃ w : ↥I₀, φ w = k then [h.choose.1] else []
    have hslotOpt_mem : ∀ (k : Fin (m + 1)) (v : α),
        v ∈ slotOpt k ↔ ∃ w : ↥I₀, φ w = k ∧ w.1 = v := by
      intro k v
      dsimp only [slotOpt]
      split_ifs with h
      · rw [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨h.choose, h.choose_spec, rfl⟩
        · rintro ⟨w, hwk, rfl⟩; exact congrArg Subtype.val (hφ_inj (h.choose_spec.trans hwk.symm)).symm
      · simp only [List.not_mem_nil, false_iff, not_exists, not_and]
        intro w hwk; exact (h ⟨w, hwk⟩).elim
    have hslotOpt_nd : ∀ k, (slotOpt k).Nodup := fun k => by
      dsimp only [slotOpt]; split_ifs <;> simp
    let block (i : Fin m) : List α := P₀[i.1]'i.2 :: slotOpt ⟨i.1 + 1, by omega⟩
    have hblock_ne : ∀ i : Fin m, block i ≠ [] := fun i => List.cons_ne_nil _ _
    have hblock_nd : ∀ i : Fin m, (block i).Nodup := fun i => by
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, hslotOpt_nd _⟩
      obtain ⟨w, _, hw_eq⟩ := (hslotOpt_mem _ _).mp hmem
      have hS : P₀[i.1]'i.2 ∈ S₀ := (hP₀_mem _).mp (List.getElem_mem i.2)
      exact (hmem_S₀ _).mp hS (hw_eq ▸ w.2)
    have hblock_ch : ∀ i : Fin m, (block i).IsChain G.Adj := by
      intro i
      dsimp only [block, slotOpt]
      split_ifs with h
      · rw [List.isChain_cons_cons]
        refine ⟨?_, List.isChain_singleton _⟩
        have hsw := hslot h.choose
        have hne0 : (φ h.choose).1 ≠ 0 := by rw [h.choose_spec]; simp
        rw [dite_eq_right hne0] at hsw
        split_ifs at hsw with hlast
        · have hi_last : i.1 = m - 1 := by rw [h.choose_spec] at hlast; dsimp at hlast; omega
          rw [List.getLast_eq_getElem hP₀_ne] at hsw
          convert hsw using 2
        · have hidx_eq : (φ h.choose).1 - 1 = i.1 := by rw [h.choose_spec]; simp
          convert hsw.1 using 2; exact hidx_eq.symm
      · exact List.isChain_singleton _
    let M : List α := (List.finRange m).flatMap block
    have hM_ch : M.IsChain G.Adj := by
      refine cgc_isChain_flatMap (fun i _ => hblock_ne i) (fun i _ => hblock_ch i) (fun idx hidx => ?_)
      simp only [List.length_finRange] at hidx
      have hget0 : (List.finRange m)[idx]'(by simp; omega) = ⟨idx, by omega⟩ := by simp
      have hget1 : (List.finRange m)[idx + 1]'(by simp; omega) = ⟨idx + 1, by omega⟩ := by simp
      simp only [hget0, hget1]
      change G.Adj ((block ⟨idx, by omega⟩).getLast (hblock_ne _)) (P₀[idx + 1]'hidx)
      dsimp only [block, slotOpt]
      split_ifs with h
      · simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        have hsw := hslot h.choose
        have hne0 : (φ h.choose).1 ≠ 0 := by rw [h.choose_spec]; simp
        have hnelast : (φ h.choose).1 ≠ P₀.length := by rw [h.choose_spec]; dsimp; omega
        rw [dite_eq_right hne0, dite_eq_right hnelast] at hsw
        have hidx_eq : (φ h.choose).1 = idx + 1 := by rw [h.choose_spec]
        convert hsw.2 using 2; exact hidx_eq.symm
      · simp only [List.getLast_singleton]
        exact List.isChain_iff_getElem.mp hP₀_ch idx hidx
    let L : List α := slotOpt ⟨0, by omega⟩ ++ M
    have hM_ne : M ≠ [] := by
      intro hM0
      have h0mem : P₀[0]'(by omega) ∈ M :=
        List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, List.mem_cons_self ..⟩
      simp [hM0] at h0mem
    have hM_head : M.head hM_ne = P₀.head hP₀_ne := by
      have hfr : List.finRange m = ⟨0, by omega⟩ :: (List.finRange m).tail := by
        cases hEq : List.finRange m with
        | nil =>
          have := congrArg List.length hEq; simp at this; omega
        | cons x xs =>
          have hx0 : x = ⟨0, by omega⟩ := by
            have h0 := congrArg (fun l => l[0]?) hEq
            simp [List.getElem?_eq_getElem (by simp; omega : 0 < (List.finRange m).length)] at h0
            exact h0.symm
          simp [hx0]
      have hMeq : M = block ⟨0, by omega⟩ ++ ((List.finRange m).tail).flatMap block := by
        dsimp only [M]; conv_lhs => rw [hfr]; rw [List.flatMap_cons]
      have hhd : M.head hM_ne = (block ⟨0, by omega⟩).head (hblock_ne _) := by
        conv_lhs => simp only [hMeq]
        exact List.head_append_of_ne_nil (hblock_ne _)
      rw [hhd, List.head_eq_getElem_zero hP₀_ne]
      rfl
    have hL_ch : L.IsChain G.Adj := cgc_isChain_append (by dsimp only [slotOpt]; split_ifs <;> simp) hM_ch (fun h0ne hMne => by
      dsimp only [slotOpt] at h0ne ⊢
      split_ifs at h0ne ⊢ with h
      · rw [List.getLast_singleton, hM_head]
        have hsw := hslot h.choose
        have heq0 : (φ h.choose).1 = 0 := by rw [h.choose_spec]
        rw [dite_eq_left heq0] at hsw
        exact hsw
      · exact (h0ne rfl).elim)
    have hM_nd : M.Nodup := cgc_nodup_flatMap (List.nodup_finRange m) (fun i _ => hblock_nd i) (by
      intro i _ j _ hij z hzi hzj
      rcases List.mem_cons.mp hzi with rfl | hzi' <;> rcases List.mem_cons.mp hzj with hzj0 | hzj'
      · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hP₀_nd).mp hzj0))
      · obtain ⟨w, _, hw⟩ := (hslotOpt_mem _ _).mp hzj'
        exact (hmem_S₀ _).mp ((hP₀_mem _).mp (List.getElem_mem i.2)) (hw ▸ w.2)
      · obtain ⟨w, _, hw⟩ := (hslotOpt_mem _ _).mp hzi'
        exact (hmem_S₀ _).mp ((hP₀_mem _).mp (List.getElem_mem j.2)) (hzj0 ▸ hw ▸ w.2)
      · obtain ⟨w₁, hw₁k, hw₁v⟩ := (hslotOpt_mem _ _).mp hzi'
        obtain ⟨w₂, hw₂k, hw₂v⟩ := (hslotOpt_mem _ _).mp hzj'
        have hw_eq : w₁ = w₂ := Subtype.ext (hw₁v.trans hw₂v.symm)
        have hk_eq := hw₁k.symm.trans (hw_eq ▸ hw₂k)
        have hval := congrArg Fin.val hk_eq
        exact hij (Fin.ext (by dsimp at hval; omega)))
    have hL_nd : L.Nodup := List.nodup_append.mpr ⟨hslotOpt_nd _, hM_nd, fun a ha b hb heq => by
      subst heq
      obtain ⟨w₁, hw₁k, hw₁v⟩ := (hslotOpt_mem _ _).mp ha
      obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
      rcases List.mem_cons.mp hbi with rfl | hbi'
      · exact (hmem_S₀ _).mp ((hP₀_mem _).mp (List.getElem_mem i.2)) (hw₁v ▸ w₁.2)
      · obtain ⟨w₂, hw₂k, hw₂v⟩ := (hslotOpt_mem _ _).mp hbi'
        have hw_eq : w₁ = w₂ := Subtype.ext (hw₁v.trans hw₂v.symm)
        have hk_eq := hw₁k.symm.trans (hw_eq ▸ hw₂k)
        have hval := congrArg Fin.val hk_eq
        dsimp at hval; omega⟩
    have hneα : Nonempty α := by obtain ⟨s, _⟩ := hS₀_ne; exact ⟨s⟩
    refine hasHamiltonianPath_of_chain L hL_nd hL_ch (fun v => ?_)
    by_cases hvS : v ∈ S₀
    · rw [List.mem_append]; right
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hP₀_mem v).mpr hvS)
      exact List.mem_flatMap.mpr ⟨⟨i, hi⟩, List.mem_finRange _, List.mem_cons_self ..⟩
    · have hvI : v ∈ I₀ := by simpa [hmem_S₀] using hvS
      let w : ↥I₀ := ⟨v, hvI⟩
      rw [List.mem_append]
      by_cases h0 : (φ w).1 = 0
      · left
        exact (hslotOpt_mem ⟨0, by omega⟩ v).mpr ⟨w, Fin.ext h0, rfl⟩
      · right
        refine List.mem_flatMap.mpr ⟨⟨(φ w).1 - 1, by omega⟩, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
        exact (hslotOpt_mem ⟨(φ w).1 - 1 + 1, by omega⟩ v).mpr ⟨w, Fin.ext (by dsimp; omega), rfl⟩

/-- **Dirac's Minimum-Cut Clique Lemma (`chordal_min_cut_isClique`)**:
In any connected chordal graph `G`, every minimum vertex cut `S` (`S.card = vertexConnectivity G`,
`G - S` disconnected) is a clique. -/
theorem chordal_min_cut_isClique
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G)
    (S : Finset α) (hSmin : S.card = vertexConnectivity G)
    (hdisc : ¬ (G.induce ((S : Set α)ᶜ)).Connected) :
    G.IsClique (S : Set α) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  have hS_lt_card : S.card < Fintype.card α := by
    have h1 := Fintype.one_lt_card (α := α)
    have h2 := vertexConnectivity_le_card_sub_one G
    omega
  have hneH : Nonempty ↥((S : Set α)ᶜ) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega : 0 < (Finset.univ \ S).card)
    exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩⟩
  have hnot_pre : ¬ H.Preconnected := fun hp => hdisc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₁, u₂, hnreach⟩ := hnot_pre
  let c₁ := H.connectedComponentMk u₁
  let c₂ := H.connectedComponentMk u₂
  have hcne : c₁ ≠ c₂ := fun h => hnreach (SimpleGraph.ConnectedComponent.exact h)
  -- Every `x ∈ S` must touch every component `c` of `G - S` (otherwise `S.erase x` already disconnects `G`).
  have hall_touch : ∀ x ∈ S, ∀ c : H.ConnectedComponent, adjComp G S x c := by
    intro x hx c
    by_contra hno
    let A := S.erase x
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    have hconnA : (G.induce ((A : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (by rw [Finset.card_erase_of_mem hx]; omega)
    obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
    have hv₀A : v₀.1 ∉ A := fun h => v₀.2 (Finset.mem_of_mem_erase h)
    have hxA : x ∉ A := Finset.notMem_erase x S
    obtain ⟨p⟩ := hconnA.preconnected ⟨v₀.1, hv₀A⟩ ⟨x, hxA⟩
    have hstay : ∀ {a b : ↥((A : Set α)ᶜ)} (q : (G.induce ((A : Set α)ᶜ)).Walk a b),
        (∃ ha : a.1 ∉ S, H.connectedComponentMk ⟨a.1, ha⟩ = c) →
        (∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = c) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a z b haz _ ih =>
        rintro ⟨haS, hac⟩
        apply ih
        have hzx : z.1 ≠ x := fun heq => hno ⟨⟨a.1, haS⟩, hac, heq ▸ haz.symm⟩
        have hzS : z.1 ∉ S := fun hz => z.2 (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        exact ⟨hzS, (SimpleGraph.ConnectedComponent.sound (Adj.reachable (G := H) (u := ⟨a.1, haS⟩) (v := ⟨z.1, hzS⟩) haz)).symm.trans hac⟩
    exact (hstay p ⟨v₀.2, hv₀⟩).1 hx
  intro x hx y hy hxy
  by_contra hnadj
  have h1 := chordal_nonAdj_common_comp_le_one hch S hxy hnadj
  have hsub : ({c₁, c₂} : Finset H.ConnectedComponent) ⊆ compNbhd G S x ∩ compNbhd G S y := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.mem_inter.mpr ⟨mem_compNbhd.mpr (hall_touch x hx c₁), mem_compNbhd.mpr (hall_touch y hy c₁)⟩
    · rw [Finset.mem_singleton.mp hc']
      exact Finset.mem_inter.mpr ⟨mem_compNbhd.mpr (hall_touch x hx c₂), mem_compNbhd.mpr (hall_touch y hy c₂)⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hcne] at h2
  omega

/-- **Theorem B3 (`chordal_clique_supported_vertex_deletion` — Reduction `R2`)**:
If `B` is a clique containing `c` and `w ∉ B` is adjacent to `c` with `N_G(w) ⊆ B`, then any
Hamiltonian path of `G - c` lifts to a Hamiltonian path of `G` (for `|V| ≥ 3`). -/
theorem chordal_clique_supported_vertex_deletion
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (B : Finset α) (hBclq : G.IsClique (B : Set α))
    {c w : α} (hcB : c ∈ B) (hwB : w ∉ B)
    (hcw : G.Adj c w) (hw_sub : ∀ z : α, G.Adj w z → z ∈ B)
    (hcard3 : 3 ≤ Fintype.card α) :
    HasHamiltonianPath (G.induce ({c}ᶜ : Set α)) → HasHamiltonianPath G := by
  classical
  intro hham
  obtain ⟨L, _, hLnd, hLch, hLcov⟩ := cgc_hamPath_induce_to_chain hham
  have hneα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hc_notL : c ∉ L := fun h => ((hLcov c).mp h) rfl
  have hwc : w ≠ c := fun h => hwB (h ▸ hcB)
  have hwL : w ∈ L := (hLcov w).mpr hwc
  have hLlen2 : 2 ≤ L.length := by
    have hsub : Finset.univ.erase c ⊆ L.toFinset := fun v hv =>
      List.mem_toFinset.mpr ((hLcov v).mpr (Finset.mem_erase.mp hv).1)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      List.toFinset_card_of_nodup hLnd] at hle
    omega
  obtain ⟨P, Q, hLeq⟩ := List.append_of_mem hwL
  have hPnd : P.Nodup := (List.nodup_append.mp (hLeq ▸ hLnd)).1
  have hwQnd : (w :: Q).Nodup := (List.nodup_append.mp (hLeq ▸ hLnd)).2.1
  have hdisjPQ : ∀ a ∈ P, ∀ b ∈ w :: Q, a ≠ b := (List.nodup_append.mp (hLeq ▸ hLnd)).2.2
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hLch)).1
  have hwQch : (w :: Q).IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hLch)).2.1
  have hc_notP : c ∉ P := fun h => hc_notL (hLeq ▸ List.mem_append_left _ h)
  have hc_notQ : c ∉ w :: Q := fun h => hc_notL (hLeq ▸ List.mem_append_right _ h)
  cases Q with
  | cons y Q' =>
    have hwy : G.Adj w y := (List.isChain_cons_cons.mp hwQch).1
    have hyQ'_ch : (y :: Q').IsChain G.Adj := (List.isChain_cons_cons.mp hwQch).2
    have hyB : y ∈ B := hw_sub y hwy
    have hcy_ne : c ≠ y := fun h => hc_notQ (h ▸ List.mem_cons_of_mem w (List.mem_cons_self ..))
    have hcy : G.Adj c y := hBclq hcB hyB hcy_ne
    let L' : List α := P ++ (w :: c :: y :: Q')
    have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hPnd,
      List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact hwc rfl
          · exact (List.nodup_cons.mp hwQnd).1 h',
        List.nodup_cons.mpr ⟨fun h => hc_notQ (List.mem_cons_of_mem w h),
          (List.nodup_cons.mp hwQnd).2⟩⟩,
      fun a ha b hb => by
        rcases List.mem_cons.mp hb with hbw | hb1
        · exact hdisjPQ a ha b (hbw ▸ List.mem_cons_self ..)
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · exact fun heq => hc_notP (heq ▸ ha)
          · exact hdisjPQ a ha b (List.mem_cons_of_mem w hb2)⟩
    have htail_ch : (w :: c :: y :: Q').IsChain G.Adj :=
      List.isChain_cons_cons.mpr ⟨hcw.symm, List.isChain_cons_cons.mpr ⟨hcy, hyQ'_ch⟩⟩
    have hL'ch : L'.IsChain G.Adj := cgc_isChain_append hPch htail_ch (fun hPne _ =>
      (List.isChain_append.mp (hLeq ▸ hLch)).2.2 (P.getLast hPne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPne]) w (by simp))
    exact hasHamiltonianPath_of_chain L' hL'nd hL'ch (fun v => by
      by_cases hvc : v = c
      · subst hvc; simp [L']
      · have hvL : v ∈ P ++ w :: y :: Q' := hLeq ▸ (hLcov v).mpr hvc
        simp only [L', List.mem_append, List.mem_cons] at hvL ⊢; tauto)
  | nil =>
    have hPne : P ≠ [] := by
      intro hP0; rw [hP0, List.nil_append] at hLeq; rw [hLeq] at hLlen2; simp at hLlen2
    have hPw : G.Adj (P.getLast hPne) w :=
      (List.isChain_append.mp (hLeq ▸ hLch)).2.2 (P.getLast hPne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPne]) w (by simp)
    have hPB : P.getLast hPne ∈ B := hw_sub (P.getLast hPne) hPw.symm
    have hPc_ne : P.getLast hPne ≠ c := fun h => hc_notP (h ▸ List.getLast_mem hPne)
    have hPc : G.Adj (P.getLast hPne) c := hBclq hPB hcB hPc_ne
    let L' : List α := P ++ [c, w]
    have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hPnd,
      List.nodup_cons.mpr ⟨fun h => hwc (List.mem_singleton.mp h).symm, List.nodup_singleton w⟩,
      fun a ha b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hbc | hbw
        · exact fun heq => hc_notP (hbc ▸ heq ▸ ha)
        · exact hdisjPQ a ha b (hbw ▸ List.mem_cons_self ..)⟩
    have hL'ch : L'.IsChain G.Adj := cgc_isChain_append hPch
      (List.isChain_cons_cons.mpr ⟨hcw, List.isChain_singleton w⟩) (fun _ _ => hPc)
    exact hasHamiltonianPath_of_chain L' hL'nd hL'ch (fun v => by
      by_cases hvc : v = c
      · subst hvc; simp [L']
      · have hvL : v ∈ P ++ [w] := hLeq ▸ (hLcov v).mpr hvc
        simp only [L', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvL ⊢; tauto)

/-- Component `D` of `G - K` has the `K_D`-universal Hamiltonian pass property if:
(1) for every `a ∈ K_D`, `G[D]` has a Hamiltonian chain starting at a neighbor of `a`, and
(2) for every distinct `a ≠ b ∈ K_D`, `G[D]` has a Hamiltonian chain starting at a neighbor of `a`
and ending at a neighbor of `b`. -/
def HasUniversalPass {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K_D D : Finset α) : Prop :=
  (∀ a ∈ K_D, ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧
    (∀ v, v ∈ L ↔ v ∈ D) ∧ G.Adj a (L.head hL)) ∧
  (∀ a ∈ K_D, ∀ b ∈ K_D, a ≠ b → ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧
    (∀ v, v ∈ L ↔ v ∈ D) ∧ G.Adj a (L.head hL) ∧ G.Adj (L.getLast hL) b)

/-- **Corollary B4b (`hasUniversalPass_of_Cfull_ended_hamPath`)**:
If `G[D]` has a Hamiltonian chain whose both endpoints are adjacent to all of `K_D`, then
`HasUniversalPass G K_D D` holds immediately. -/
theorem hasUniversalPass_of_Cfull_ended_hamPath
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K_D D : Finset α)
    (L : List α) (hL : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hcov : ∀ v, v ∈ L ↔ v ∈ D)
    (hhead_full : ∀ x ∈ K_D, G.Adj x (L.head hL))
    (hlast_full : ∀ x ∈ K_D, G.Adj x (L.getLast hL)) :
    HasUniversalPass G K_D D :=
  ⟨fun a ha => ⟨L, hL, hnd, hch, hcov, hhead_full a ha⟩,
   fun a ha b hb _ => ⟨L, hL, hnd, hch, hcov, hhead_full a ha, (hlast_full b hb).symm⟩⟩

/-- **Bonus Corollary (`hasUniversalPass_of_pendant_split_twoHall`)**:
A pendant split component `D = C ∪ W` (`Disjoint C W`, `C` clique fully joined to `K_D`, `C`
nonempty, `W` independent) satisfying the 2-Hall condition `∀ S ⊆ W, 2 * S.card ≤ |N_C(S)|`
automatically satisfies `HasUniversalPass G K_D D` via Mathlib's Hall Marriage Theorem! -/
theorem hasUniversalPass_of_pendant_split_twoHall
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (K_D C W : Finset α)
    (hdisj : Disjoint C W) (hCne : C.Nonempty)
    (hCclq : G.IsClique (C : Set α))
    (hCfull : ∀ u ∈ C, ∀ x ∈ K_D, G.Adj x u)
    (h2Hall : open scoped Classical in ∀ S ⊆ W,
      2 * S.card ≤ (C.filter (fun u => ∃ w ∈ S, G.Adj u w)).card) :
    HasUniversalPass G K_D (C ∪ W) := by
  classical
  by_cases hW0 : W = ∅
  · subst hW0
    rw [Finset.union_empty]
    obtain ⟨hnd, hch⟩ := cgc_clique_toList_chain C hCclq
    have hne : C.toList ≠ [] := fun h => by
      obtain ⟨u, hu⟩ := hCne; exact List.not_mem_nil (h ▸ Finset.mem_toList.mpr hu)
    refine hasUniversalPass_of_Cfull_ended_hamPath G K_D C C.toList hne hnd hch
      (fun v => Finset.mem_toList)
      (fun x hx => hCfull _ (Finset.mem_toList.mp (List.head_mem hne)) x hx)
      (fun x hx => hCfull _ (Finset.mem_toList.mp (List.getLast_mem hne)) x hx)
  · -- Apply Hall's theorem to `t : Bool × ↥W → Finset α`, `t (_, w) := C.filter (G.Adj w.1)`.
    let t : Bool × ↥W → Finset α := fun p => C.filter (G.Adj p.2.1)
    have hHall : ∀ s : Finset (Bool × ↥W), s.card ≤ (s.biUnion t).card := by
      intro s
      let S : Finset α := s.image (fun p => p.2.1)
      have hSW : S ⊆ W := fun v hv => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv; exact p.2.2
      have hcard_s : s.card ≤ 2 * S.card := by
        have hsub : s ⊆ (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter (fun w : ↥W => w.1 ∈ S)) := by
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ p.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
        have hfil_card : (Finset.univ.filter (fun w : ↥W => w.1 ∈ S)).card = S.card := by
          refine Finset.card_bij (fun w _ => w.1) (fun w hw => (Finset.mem_filter.mp hw).2)
            (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hSW hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        omega
      have hbi_eq : s.biUnion t = C.filter (fun u => ∃ w ∈ S, G.Adj u w) := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, t, S, Finset.mem_image]
        constructor
        · rintro ⟨p, hp, huC, hpu⟩
          exact ⟨huC, p.2.1, ⟨p, hp, rfl⟩, hpu.symm⟩
        · rintro ⟨huC, _, ⟨p, hp, rfl⟩, hup⟩
          exact ⟨p, hp, huC, hup.symm⟩
      rw [hbi_eq]
      exact hcard_s.trans (h2Hall S hSW)
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hfC : ∀ p, f p ∈ C := fun p => (Finset.mem_filter.mp (hf_mem p)).1
    have hfAdj : ∀ p, G.Adj p.2.1 (f p) := fun p => (Finset.mem_filter.mp (hf_mem p)).2
    let Cused : Finset α := Finset.univ.image f
    let Crem : List α := (C \ Cused).toList
    let block (w : ↥W) : List α := [f (false, w), w.1, f (true, w)]
    let WL : List ↥W := (Finset.univ : Finset ↥W).toList
    have hWL_ne : WL ≠ [] := by
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ ⟨w, hw⟩))
    let M : List α := WL.flatMap block
    have hM_ne : M ≠ [] := by
      intro h0
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      have : w ∈ M := List.mem_flatMap.mpr ⟨⟨w, hw⟩, Finset.mem_toList.mpr (Finset.mem_univ _), by simp [block]⟩
      simp [h0] at this
    have hM_nd : M.Nodup := cgc_nodup_flatMap (Finset.nodup_toList _) (fun w _ => by
      have h1 : f (false, w) ≠ w.1 := fun h => Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w.2)
      have h2 : f (true, w) ≠ w.1 := fun h => Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w.2)
      have h3 : f (false, w) ≠ f (true, w) := fun h => by have := hf_inj h; simp at this
      simp [block, h1, h2.symm, h3]) (by
      intro w₁ _ w₂ _ hne z hz₁ hz₂
      simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
      rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
      · exact hne (congrArg Prod.snd (hf_inj h))
      · exact Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w₂.2)
      · have := hf_inj h; simp at this
      · exact Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w₁.2)
      · exact hne (Subtype.ext h)
      · exact Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w₁.2)
      · have := hf_inj h; simp at this
      · exact Finset.disjoint_left.mp hdisj (hfC _) (h ▸ w₂.2)
      · exact hne (congrArg Prod.snd (hf_inj h)))
    have hM_ch : M.IsChain G.Adj := cgc_isChain_flatMap (fun w _ => List.cons_ne_nil _ _)
      (fun w _ => by simp [block, (hfAdj (false, w)).symm, hfAdj (true, w)]) (fun i hi => by
        have hne : WL[i]'(by omega) ≠ WL[i + 1] := fun h => by
          have := (List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp h; omega
        have hfne : f (true, WL[i]'(by omega)) ≠ f (false, WL[i + 1]) := fun h => by
          have := hf_inj h; simp at this
        exact hCclq (hfC _) (hfC _) hfne)
    let L : List α := M ++ Crem
    have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hM_ne Crem
    have hCrem_nd_ch := cgc_clique_toList_chain (C \ Cused) (hCclq.subset Finset.sdiff_subset)
    have hL_nd : L.Nodup := List.nodup_append.mpr ⟨hM_nd, hCrem_nd_ch.1, fun a ha b hb heq => by
      subst heq
      have hb_sdiff := Finset.mem_toList.mp hb
      have hbC := (Finset.mem_sdiff.mp hb_sdiff).1
      have hbnot := (Finset.mem_sdiff.mp hb_sdiff).2
      obtain ⟨w, _, haw⟩ := List.mem_flatMap.mp ha
      simp only [block, List.mem_cons, List.not_mem_nil, or_false] at haw
      rcases haw with rfl | rfl | rfl
      · exact hbnot (Finset.mem_image.mpr ⟨(false, w), Finset.mem_univ _, rfl⟩)
      · exact Finset.disjoint_left.mp hdisj hbC w.2
      · exact hbnot (Finset.mem_image.mpr ⟨(true, w), Finset.mem_univ _, rfl⟩)⟩
    have hM_last_C : M.getLast hM_ne ∈ C ∧ M.getLast hM_ne ∈ Cused := by
      have hlast_eq : M.getLast hM_ne = (block (WL.getLast hWL_ne)).getLast (List.cons_ne_nil _ _) := by
        have hWL_split : WL = WL.dropLast ++ [WL.getLast hWL_ne] := (List.dropLast_append_getLast hWL_ne).symm
        have hMeq : M = (WL.dropLast).flatMap block ++ block (WL.getLast hWL_ne) := by
          dsimp only [M]; conv_lhs => rw [hWL_split]; simp [List.flatMap_append]
        have h1 : M.getLast hM_ne = ((WL.dropLast).flatMap block ++ block (WL.getLast hWL_ne)).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by simp [hMeq]
        rw [h1, List.getLast_append_right (List.cons_ne_nil _ _)]
      rw [hlast_eq]
      exact ⟨hfC _, Finset.mem_image.mpr ⟨(true, WL.getLast hWL_ne), Finset.mem_univ _, rfl⟩⟩
    have hM_head_C : M.head hM_ne ∈ C := by
      have hWL_split : WL = WL.head hWL_ne :: WL.tail := (List.cons_head_tail hWL_ne).symm
      have hMeq : M = block (WL.head hWL_ne) ++ WL.tail.flatMap block := by
        dsimp only [M]; conv_lhs => rw [hWL_split]; rw [List.flatMap_cons]
      have h1 : M.head hM_ne = (block (WL.head hWL_ne)).head (List.cons_ne_nil _ _) := by
        conv_lhs => simp only [hMeq]
        exact List.head_append_of_ne_nil (List.cons_ne_nil _ _)
      rw [h1]; exact hfC _
    have hL_ch : L.IsChain G.Adj := cgc_isChain_append hM_ch hCrem_nd_ch.2 (fun _ hCne => by
      have hhd_sdiff := Finset.mem_toList.mp (List.head_mem hCne)
      exact hCclq hM_last_C.1 (Finset.mem_sdiff.mp hhd_sdiff).1
        (fun h => (Finset.mem_sdiff.mp hhd_sdiff).2 (h ▸ hM_last_C.2)))
    have hL_cov : ∀ v, v ∈ L ↔ v ∈ C ∪ W := by
      intro v; constructor
      · intro hv
        rcases List.mem_append.mp hv with hvM | hvR
        · obtain ⟨w, _, hvw⟩ := List.mem_flatMap.mp hvM
          simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hvw
          rcases hvw with rfl | rfl | rfl
          · exact Finset.mem_union_left W (hfC _)
          · exact Finset.mem_union_right C w.2
          · exact Finset.mem_union_left W (hfC _)
        · exact Finset.mem_union_left W (Finset.mem_sdiff.mp (Finset.mem_toList.mp hvR)).1
      · intro hv
        rw [List.mem_append]
        rcases Finset.mem_union.mp hv with hvC | hvW
        · by_cases hvU : v ∈ Cused
          · left
            obtain ⟨⟨b, w⟩, _, rfl⟩ := Finset.mem_image.mp hvU
            refine List.mem_flatMap.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), ?_⟩
            cases b <;> simp [block]
          · right; exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hvC, hvU⟩)
        · left
          exact List.mem_flatMap.mpr ⟨⟨v, hvW⟩, Finset.mem_toList.mpr (Finset.mem_univ _), by simp [block]⟩
    refine hasUniversalPass_of_Cfull_ended_hamPath G K_D (C ∪ W) L hL_ne hL_nd hL_ch hL_cov
      (fun x hx => ?_) (fun x hx => ?_)
    · have : L.head hL_ne = M.head hM_ne := List.head_append_of_ne_nil hM_ne
      rw [this]; exact hCfull _ hM_head_C x hx
    · by_cases hR : Crem = []
      · have hL_eq : L = M := by simp [L, hR]
        have : L.getLast hL_ne = M.getLast hM_ne := by simp [hL_eq]
        rw [this]; exact hCfull _ hM_last_C.1 x hx
      · have : L.getLast hL_ne = Crem.getLast hR := List.getLast_append_right hR
        rw [this]; exact hCfull _ (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getLast_mem hR))).1 x hx

/-- **Theorem B4 (`chordal_universal_component_contraction` — Reduction `R3_SUPER`)**:
Contracting a component `D` (`|D| ≥ 2`) of `G - K` (where `K` is a clique separating `G`) to a
single `K_D`-universal representative `c₀ ∈ D` strictly decreases the graph order while preserving
connectedness, `κ`, `tree`, chordality, and lifting `HasHamiltonianPath` whenever `HasUniversalPass G K_D D`. -/
theorem chordal_universal_component_contraction
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (D : Finset α)
    (hD_eq : ∀ v, v ∈ D ↔ ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
    (hD2 : 2 ≤ D.card)
    (K_D : Finset α)
    (hKD_eq : open scoped Classical in K_D = K.filter (fun x => ∃ u ∈ D, G.Adj x u))
    {c₀ : α} (hc₀D : c₀ ∈ D) (hc₀_full : ∀ x ∈ K_D, G.Adj x c₀)
    (hpass : HasUniversalPass G K_D D) :
    let V' : Set α := {v : α | v ∉ D ∨ v = c₀}
    Fintype.card ↥V' < Fintype.card α ∧
    (G.induce V').Connected ∧
    vertexConnectivity G ≤ vertexConnectivity (G.induce V') ∧
    largestInducedTreeSize (G.induce V') ≤ largestInducedTreeSize G ∧
    (IsChordal G → IsChordal (G.induce V')) ∧
    (HasHamiltonianPath (G.induce V') → HasHamiltonianPath G) := by
  classical
  let V' : Set α := {v : α | v ∉ D ∨ v = c₀}
  let V'fin : Finset α := insert c₀ (Finset.univ \ D)
  have hV'_eq : ∀ v : α, v ∈ V'fin ↔ v ∈ V' := fun v => by
    simp only [V', V'fin, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcard_V' : Fintype.card ↥V' = V'fin.card := Fintype.card_of_subtype V'fin hV'_eq
  have hlt_card : Fintype.card ↥V' < Fintype.card α := by
    rw [hcard_V']
    have hc₀_not : c₀ ∉ Finset.univ \ D := fun h => (Finset.mem_sdiff.mp h).2 hc₀D
    rw [Finset.card_insert_of_notMem hc₀_not, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ]
    have hD_le : D.card ≤ Fintype.card α := Finset.card_le_univ D
    omega
  -- Every neighbor of a vertex in `D` lying outside `D` belongs to `K_D`.
  have hborder : ∀ u ∈ D, ∀ w : α, w ∉ D → G.Adj u w → w ∈ K_D := by
    intro u hu w hw huw
    obtain ⟨huK, huc⟩ := (hD_eq u).mp hu
    have hwK : w ∈ K := by
      by_contra hwK
      have hreach : (G.induce ((K : Set α)ᶜ)).Reachable ⟨u, huK⟩ ⟨w, hwK⟩ :=
        Adj.reachable (G := G.induce ((K : Set α)ᶜ)) huw
      exact hw ((hD_eq w).mpr ⟨hwK, (SimpleGraph.ConnectedComponent.sound hreach).symm.trans huc⟩)
    rw [hKD_eq]
    exact Finset.mem_filter.mpr ⟨hwK, u, hu, huw.symm⟩
  -- `K_D` is a subset of `K` (hence disjoint from `D` and contained in `V'`).
  have hKD_sub_K : K_D ⊆ K := by rw [hKD_eq]; exact Finset.filter_subset _ _
  have hKD_disj_D : Disjoint K_D D := Finset.disjoint_right.mpr (fun v hv hvKD =>
    ((hD_eq v).mp hv).1 (hKD_sub_K hvKD))
  -- `κ(G) ≤ K_D.card` and `K_D.card + 2 ≤ |V'|`.
  let H := G.induce ((K : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hKD_ge_k : vertexConnectivity G ≤ K_D.card := by
    have h1 := cgc_kappa_le_comp_deg G K hsep c
    have hEq : K_D = K.filter (fun x => adjComp G K x c) := by
      rw [hKD_eq]; ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hxK, u, huD, hxu⟩
        obtain ⟨huK, huc⟩ := (hD_eq u).mp huD
        exact ⟨hxK, ⟨u, huK⟩, huc, hxu⟩
      · rintro ⟨hxK, ⟨u, huK⟩, huc, hxu⟩
        exact ⟨hxK, u, (hD_eq u).mpr ⟨huK, huc⟩, hxu⟩
    rw [hEq]; exact h1
  obtain ⟨c', hc'ne⟩ : ∃ c' : H.ConnectedComponent, c' ≠ c := by
    have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card]; exact hsep
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  obtain ⟨⟨v', hv'K⟩, hv'c'⟩ := Quot.exists_rep c'
  have hv'D : v' ∉ D := fun h => hc'ne (hv'c'.symm.trans ((hD_eq v').mp h).2)
  have hv'KD : v' ∉ K_D := fun h => hv'K (hKD_sub_K h)
  have hcard_V'_ge : K_D.card + 2 ≤ Fintype.card ↥V' := by
    rw [hcard_V']
    have hsub : insert c₀ (insert v' K_D) ⊆ V'fin := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzc₀ | hz1
      · rw [hzc₀]; exact Finset.mem_insert_self c₀ _
      · rcases Finset.mem_insert.mp hz1 with hzv' | hzKD
        · rw [hzv']; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv'D⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            Finset.disjoint_left.mp hKD_disj_D hzKD⟩)
    have hle := Finset.card_le_card hsub
    have hc₀_not1 : c₀ ∉ insert v' K_D := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv'D (h ▸ hc₀D), fun h => Finset.disjoint_right.mp hKD_disj_D hc₀D h⟩
    rw [Finset.card_insert_of_notMem hc₀_not1, Finset.card_insert_of_notMem hv'KD] at hle
    omega
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  have : Nontrivial ↥V' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Shortcut lemma: any walk in `G - SG` between vertices outside `D` can bypass all of `D` via clique `K_D`.
  have hshortcut_D : ∀ (SG : Finset α) (a b : α) (haSG : a ∉ SG) (hbSG : b ∉ SG)
      (haD : a ∉ D) (hbD : b ∉ D),
      (G.induce ((SG : Set α)ᶜ)).Reachable ⟨a, haSG⟩ ⟨b, hbSG⟩ →
      (G.induce ((D ∪ SG : Finset α) : Set α)ᶜ).Reachable
        ⟨a, fun h => (Finset.mem_union.mp h).elim haD haSG⟩
        ⟨b, fun h => (Finset.mem_union.mp h).elim hbD hbSG⟩ := by
    intro SG a b haSG hbSG haD hbD hreach
    obtain ⟨p⟩ := hreach
    have haux : ∀ (n : ℕ) {x y : ↥((SG : Set α)ᶜ)} (q : (G.induce ((SG : Set α)ᶜ)).Walk x y),
        q.length ≤ n → (hxD : x.1 ∉ D) → (hyD : y.1 ∉ D) →
        (G.induce ((D ∪ SG : Finset α) : Set α)ᶜ).Reachable
          ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩
          ⟨y.1, fun h => (Finset.mem_union.mp h).elim hyD y.2⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y q hlen hxD hyD
        cases q with
        | nil => exact Reachable.refl _
        | @cons _ z _ hxz q' =>
          by_cases hzD : z.1 ∈ D
          · -- `x ∉ D` and `z ∈ D`, so `x ∈ K_D`. Walk along `q'` to the first exit `w ∉ D`.
            have hxKD : x.1 ∈ K_D := hborder z.1 hzD x.1 hxD hxz.symm
            have hexit : ∀ {u y' : ↥((SG : Set α)ᶜ)} (r : (G.induce ((SG : Set α)ᶜ)).Walk u y'),
                y'.1 ∉ D → u.1 ∈ D → ∃ (w : ↥((SG : Set α)ᶜ)) (hwD : w.1 ∉ D)
                  (r' : (G.induce ((SG : Set α)ᶜ)).Walk w y'),
                  w.1 ∈ K_D ∧ r'.length < r.length := by
              intro u y' r
              induction r with
              | nil => intro hy' huD; exact (hy' huD).elim
              | @cons u v y' huv r₁ ihr =>
                intro hy' huD
                by_cases hvD : v.1 ∈ D
                · obtain ⟨w, hwD, r', hwKD, hr'lt⟩ := ihr hy' hvD
                  exact ⟨w, hwD, r', hwKD, by simp; omega⟩
                · exact ⟨v, hvD, r₁, hborder u.1 huD v.1 hvD huv, by simp⟩
            obtain ⟨w, hwD, r', hwKD, hr'lt⟩ := hexit q' hyD hzD
            have hrec := ih r'.length (by simp at hlen; omega) r' le_rfl hwD hyD
            by_cases hxw : x.1 = w.1
            · have heq : (⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩ : ↥((D ∪ SG : Finset α) : Set α)ᶜ) =
                  ⟨w.1, fun h => (Finset.mem_union.mp h).elim hwD w.2⟩ := Subtype.ext hxw
              exact heq ▸ hrec
            · have hadj_xw : G.Adj x.1 w.1 := hKclq (hKD_sub_K hxKD) (hKD_sub_K hwKD) hxw
              exact (Adj.reachable (G := G.induce ((D ∪ SG : Finset α) : Set α)ᶜ)
                (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩)
                (v := ⟨w.1, fun h => (Finset.mem_union.mp h).elim hwD w.2⟩) hadj_xw).trans hrec
          · have hlen' : q'.length ≤ n - 1 := by simp at hlen; omega
            have hlt : n - 1 < n := by simp at hlen; omega
            exact (Adj.reachable (G := G.induce ((D ∪ SG : Finset α) : Set α)ᶜ)
                (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩)
                (v := ⟨z.1, fun h => (Finset.mem_union.mp h).elim hzD z.2⟩) hxz).trans
              (ih (n - 1) hlt q' hlen' hzD hyD)
    exact haux p.length p le_rfl haD hbD
  -- Show `(G.induce V') - S` is connected for all `S` with `S.card < κ(G)` (and `S = ∅` gives `Connected`).
  have hcut_conn : ∀ (S : Finset ↥V'), S.card < vertexConnectivity G →
      ((G.induce V').induce ((S : Set ↥V')ᶜ)).Connected := by
    intro S hSlt
    let SG : Finset α := S.image Subtype.val
    have hSG_card : SG.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    have hconnSG : (G.induce ((SG : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
    have hKD_rem : (K_D \ SG).Nonempty := Finset.card_pos.mp (by
      have hle : (K_D ∩ SG).card ≤ SG.card := Finset.card_le_card Finset.inter_subset_right
      have h1 := Finset.card_sdiff_add_card_inter K_D SG
      omega)
    obtain ⟨x₀, hx₀⟩ := hKD_rem
    have hx₀KD : x₀ ∈ K_D := (Finset.mem_sdiff.mp hx₀).1
    have hx₀SG : x₀ ∉ SG := (Finset.mem_sdiff.mp hx₀).2
    have hx₀D : x₀ ∉ D := Finset.disjoint_left.mp hKD_disj_D hx₀KD
    have hx₀V' : x₀ ∈ V' := Or.inl hx₀D
    have hx₀S : (⟨x₀, hx₀V'⟩ : ↥V') ∉ S := fun h => hx₀SG (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    let base : ↥((S : Set ↥V')ᶜ) := ⟨⟨x₀, hx₀V'⟩, hx₀S⟩
    refine { preconnected := fun a b => ?_, nonempty := ⟨base⟩ }
    have hto_base : ∀ u : ↥((S : Set ↥V')ᶜ),
        ((G.induce V').induce ((S : Set ↥V')ᶜ)).Reachable u base := by
      intro u
      have huSG : u.1.1 ∉ SG := fun h => by
        obtain ⟨z, hzS, heq⟩ := Finset.mem_image.mp h; exact u.2 (Subtype.ext heq ▸ hzS)
      rcases u.1.2 with huD | huc₀
      · obtain ⟨q⟩ := hshortcut_D SG u.1.1 x₀ huSG hx₀SG huD hx₀D
          (hconnSG.preconnected ⟨u.1.1, huSG⟩ ⟨x₀, hx₀SG⟩)
        let g : G.induce ((D ∪ SG : Finset α) : Set α)ᶜ →g (G.induce V').induce ((S : Set ↥V')ᶜ) :=
          { toFun := fun z =>
              have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_union_left SG h)
              have hzS : (⟨z.1, Or.inl hzD⟩ : ↥V') ∉ S := fun h =>
                z.2 (Finset.mem_union_right D (Finset.mem_image.mpr ⟨⟨z.1, Or.inl hzD⟩, h, rfl⟩))
              ⟨⟨z.1, Or.inl hzD⟩, hzS⟩
            map_rel' := fun h => h }
        exact ⟨q.map g⟩
      · have hadj : ((G.induce V').induce ((S : Set ↥V')ᶜ)).Adj u base := by
          change G.Adj u.1.1 x₀; rw [huc₀]; exact (hc₀_full x₀ hx₀KD).symm
        exact Adj.reachable hadj
    exact (hto_base a).trans (hto_base b).symm
  have hconn' : (G.induce V').Connected := by
    have h0 := hcut_conn ∅ (by simp; omega)
    let iso : (G.induce V').induce (((∅ : Finset ↥V') : Set ↥V')ᶜ) ≃g G.induce V' :=
      { toFun := fun u => u.1, invFun := fun u => ⟨u, by simp⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mp h0
  have hκ' : vertexConnectivity G ≤ vertexConnectivity (G.induce V') :=
    card_le_vertexConnectivity_of_forall_connected (by omega) hcut_conn
  -- Lift `HasHamiltonianPath (G.induce V')` to `HasHamiltonianPath G`.
  refine ⟨hlt_card, hconn', hκ', largestInducedTreeSize_induce_le G V',
    fun hch => cgc_isChordal_induce hch V', fun hham => ?_⟩
  obtain ⟨L', _, hL'nd, hL'ch, hL'cov⟩ := cgc_hamPath_induce_to_chain hham
  have hc₀_inL' : c₀ ∈ L' := (hL'cov c₀).mpr (Or.inr rfl)
  obtain ⟨P, Q, hLeq⟩ := List.append_of_mem hc₀_inL'
  have hPnd : P.Nodup := (List.nodup_append.mp (hLeq ▸ hL'nd)).1
  have hc₀Q_nd : (c₀ :: Q).Nodup := (List.nodup_append.mp (hLeq ▸ hL'nd)).2.1
  have hQnd : Q.Nodup := (List.nodup_cons.mp hc₀Q_nd).2
  have hc₀_notQ : c₀ ∉ Q := (List.nodup_cons.mp hc₀Q_nd).1
  have hdisjPQ : ∀ a ∈ P, ∀ b ∈ c₀ :: Q, a ≠ b := (List.nodup_append.mp (hLeq ▸ hL'nd)).2.2
  have hc₀_notP : c₀ ∉ P := fun h => hdisjPQ c₀ h c₀ (List.mem_cons_self ..) rfl
  have hPch : P.IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hL'ch)).1
  have hc₀Q_ch : (c₀ :: Q).IsChain G.Adj := (List.isChain_append.mp (hLeq ▸ hL'ch)).2.1
  have hQch : Q.IsChain G.Adj := List.IsChain.tail hc₀Q_ch
  have hP_notD : ∀ u ∈ P, u ∉ D := fun u hu =>
    ((hL'cov u).mp (hLeq ▸ List.mem_append_left _ hu)).resolve_right (fun h => hc₀_notP (h ▸ hu))
  have hQ_notD : ∀ u ∈ Q, u ∉ D := fun u hu =>
    ((hL'cov u).mp (hLeq ▸ List.mem_append_right _ (List.mem_cons_of_mem c₀ hu))).resolve_right
      (fun h => hc₀_notQ (h ▸ hu))
  -- Helper: splice a valid chain `M` covering `D` into `P ++ M ++ Q`.
  have hfinish : ∀ (M : List α) (hMne : M ≠ []), M.Nodup → M.IsChain G.Adj →
      (∀ v, v ∈ M ↔ v ∈ D) →
      (∀ hPne : P ≠ [], G.Adj (P.getLast hPne) (M.head hMne)) →
      (∀ hQne : Q ≠ [], G.Adj (M.getLast hMne) (Q.head hQne)) →
      HasHamiltonianPath G := by
    intro M hMne hMnd hMch hMcov hPM hMQ
    let L := P ++ M ++ Q
    have hPM_nd : (P ++ M).Nodup := List.nodup_append.mpr ⟨hPnd, hMnd, fun a ha b hb heq =>
      hP_notD a ha ((hMcov b).mp hb |> fun hbD => heq ▸ hbD)⟩
    have hL_nd : L.Nodup := List.nodup_append.mpr ⟨hPM_nd, hQnd, fun a ha b hb heq => by
      subst heq
      rcases List.mem_append.mp ha with haP | haM
      · exact hdisjPQ a haP a (List.mem_cons_of_mem c₀ hb) rfl
      · exact hQ_notD a hb ((hMcov a).mp haM)⟩
    have hPM_ch : (P ++ M).IsChain G.Adj := cgc_isChain_append hPch hMch (fun hPne _ => hPM hPne)
    have hL_ch : L.IsChain G.Adj := cgc_isChain_append hPM_ch hQch (fun hPMne hQne => by
      rw [List.getLast_append_right hMne]; exact hMQ hQne)
    exact hasHamiltonianPath_of_chain L hL_nd hL_ch (fun v => by
      simp only [L, List.mem_append]
      by_cases hvD : v ∈ D
      · exact Or.inl (Or.inr ((hMcov v).mpr hvD))
      · have hvL' : v ∈ P ++ c₀ :: Q := hLeq ▸ (hL'cov v).mpr (Or.inl hvD)
        rcases List.mem_append.mp hvL' with hvP | hvQ
        · exact Or.inl (Or.inl hvP)
        · rcases List.mem_cons.mp hvQ with rfl | hvQ'
          · exact (hvD hc₀D).elim
          · exact Or.inr hvQ')
  -- Case split on whether `P` and `Q` are empty.
  by_cases hPnil : P = []
  · by_cases hQnil : Q = []
    · exfalso
      have hv'L' : v' ∈ L' := (hL'cov v').mpr (Or.inl hv'D)
      rw [hLeq, hPnil, hQnil] at hv'L'
      simp only [List.nil_append, List.mem_singleton] at hv'L'
      exact hv'D (hv'L' ▸ hc₀D)
    · have hb_adj : G.Adj c₀ (Q.head hQnil) := by
        cases Q with
        | nil => exact (hQnil rfl).elim
        | cons b Q' => exact (List.isChain_cons_cons.mp hc₀Q_ch).1
      have hbKD : Q.head hQnil ∈ K_D := hborder c₀ hc₀D _ (hQ_notD _ (List.head_mem hQnil)) hb_adj
      obtain ⟨M, hMne, hMnd, hMch, hMcov, hMhead⟩ := hpass.1 (Q.head hQnil) hbKD
      have hMr_ne : M.reverse ≠ [] := by simp [hMne]
      refine hfinish M.reverse hMr_ne (List.nodup_reverse.mpr hMnd)
        (cgc_isChain_reverse (fun _ _ h => h.symm) hMch)
        (fun v => by rw [List.mem_reverse]; exact hMcov v)
        (fun hPne => (hPne hPnil).elim) (fun _ => ?_)
      have hgl : M.reverse.getLast hMr_ne = M.head hMne := by
        rw [List.getLast_eq_getElem hMr_ne, List.head_eq_getElem_zero hMne]
        simp only [List.length_reverse, List.getElem_reverse]
        have hpos : 0 < M.length := List.length_pos_of_ne_nil hMne
        congr 1; omega
      rw [hgl]; exact hMhead.symm
  · by_cases hQnil : Q = []
    · have ha_adj : G.Adj (P.getLast hPnil) c₀ :=
        (List.isChain_append.mp (hLeq ▸ hL'ch)).2.2 (P.getLast hPnil)
          (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPnil]) c₀ (by simp)
      have haKD : P.getLast hPnil ∈ K_D :=
        hborder c₀ hc₀D _ (hP_notD _ (List.getLast_mem hPnil)) ha_adj.symm
      obtain ⟨M, hMne, hMnd, hMch, hMcov, hMhead⟩ := hpass.1 (P.getLast hPnil) haKD
      exact hfinish M hMne hMnd hMch hMcov (fun _ => hMhead) (fun hQne => (hQne hQnil).elim)
    · have ha_adj : G.Adj (P.getLast hPnil) c₀ :=
        (List.isChain_append.mp (hLeq ▸ hL'ch)).2.2 (P.getLast hPnil)
          (by rw [Option.mem_def, List.getLast?_eq_some_getLast hPnil]) c₀ (by simp)
      have hb_adj : G.Adj c₀ (Q.head hQnil) := by
        cases Q with
        | nil => exact (hQnil rfl).elim
        | cons b Q' => exact (List.isChain_cons_cons.mp hc₀Q_ch).1
      have haKD : P.getLast hPnil ∈ K_D :=
        hborder c₀ hc₀D _ (hP_notD _ (List.getLast_mem hPnil)) ha_adj.symm
      have hbKD : Q.head hQnil ∈ K_D :=
        hborder c₀ hc₀D _ (hQ_notD _ (List.head_mem hQnil)) hb_adj
      have hab_ne : P.getLast hPnil ≠ Q.head hQnil :=
        hdisjPQ _ (List.getLast_mem hPnil) _ (List.mem_cons_of_mem c₀ (List.head_mem hQnil))
      obtain ⟨M, hMne, hMnd, hMch, hMcov, hMhead, hMlast⟩ :=
        hpass.2 (P.getLast hPnil) haKD (Q.head hQnil) hbKD hab_ne
      exact hfinish M hMne hMnd hMch hMcov (fun _ => hMhead) (fun _ => hMlast)

/-- Vertex-replacement graph for Reduction `R3_MULTI`: delete the pendant star `D := insert v₀ W`
and attach `W.card - 1` fresh universal simplicial leaves to clique `K`. -/
def starReplaceGraph {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K : Finset α) (v₀ : α) (W : Finset α) :
    SimpleGraph (↥(((insert v₀ W : Finset α) : Set α)ᶜ) ⊕ Fin (W.card - 1)) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr _ => x.1 ∈ K
    | Sum.inr _, Sum.inl y => y.1 ∈ K
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl x => exact G.loopless.irrefl x.1 h
    | inr _ => exact h⟩

/-- Core properties of `starReplaceGraph` for Reduction `R3_MULTI` (used both by
`chordal_min_cut_star_replacement` and `ChordalContractible`). -/
private lemma cgc_starReplaceGraph_props
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (hKmin : K.card = vertexConnectivity G)
    (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (v₀ : α) (W : Finset α) (hW3 : 3 ≤ W.card)
    (hv₀W : v₀ ∉ W)
    (hD_eq : ∀ v, v ∈ insert v₀ W ↔
      ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
    (hWind : G.IsIndepSet (W : Set α))
    (hWv₀ : ∀ w ∈ W, G.Adj w v₀)
    (hno_twin : open scoped Classical in
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → K.filter (G.Adj w₁) ≠ K.filter (G.Adj w₂)) :
    let β := ↥(((insert v₀ W : Finset α) : Set α)ᶜ) ⊕ Fin (W.card - 1)
    let G' := starReplaceGraph G K v₀ W
    Nontrivial β ∧
    Fintype.card β < Fintype.card α ∧
    IsChordal G' ∧
    G'.Connected ∧
    vertexConnectivity G ≤ vertexConnectivity G' ∧
    largestInducedTreeSize G' ≤ largestInducedTreeSize G ∧
    (HasHamiltonianPath G' → HasHamiltonianPath G) := by
  classical
  set D : Finset α := insert v₀ W
  set p : ℕ := W.card - 1
  let β := ↥((D : Set α)ᶜ) ⊕ Fin p
  let G' : SimpleGraph β := starReplaceGraph G K v₀ W
  have hp2 : 2 ≤ p := by omega
  have hDcard : D.card = W.card + 1 := Finset.card_insert_of_notMem hv₀W
  have hcard_compl : Fintype.card ↥((D : Set α)ᶜ) = Fintype.card α - D.card := by
    rw [Fintype.card_of_subtype (Finset.univ \ D) (fun z => by simp),
      Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  have hcard_β : Fintype.card β = Fintype.card α - 2 := by
    dsimp only [β]
    rw [Fintype.card_sum, Fintype.card_fin, hcard_compl]
    have hDle : D.card ≤ Fintype.card α := Finset.card_le_univ D
    omega
  have hntβ : Nontrivial β :=
    ⟨Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, fun h => by
      have := congrArg Fin.val (Sum.inr.inj h); simp at this⟩
  have hlt_card : Fintype.card β < Fintype.card α := by
    have hDle : D.card ≤ Fintype.card α := Finset.card_le_univ D
    omega
  -- Basic structural facts about `K`, `D`, and `W`.
  have hK_disj_D : Disjoint K D := Finset.disjoint_right.mpr (fun v hv hvK => ((hD_eq v).mp hv).1 hvK)
  have hborder : ∀ u ∈ D, ∀ w : α, w ∉ D → G.Adj u w → w ∈ K := by
    intro u hu w hw huw
    obtain ⟨huK, huc⟩ := (hD_eq u).mp hu
    by_contra hwK
    exact hw ((hD_eq w).mpr ⟨hwK, (SimpleGraph.ConnectedComponent.sound
      (Adj.reachable (G := G.induce ((K : Set α)ᶜ)) (u := ⟨u, huK⟩) (v := ⟨w, hwK⟩) huw)).symm.trans huc⟩)
  let H := G.induce ((K : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨c', hc'ne⟩ : ∃ c' : H.ConnectedComponent, c' ≠ c := by
    have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card]; exact hsep
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  obtain ⟨⟨v', hv'K⟩, hv'c'⟩ := Quot.exists_rep c'
  have hv'D : v' ∉ D := fun h => hc'ne (hv'c'.symm.trans ((hD_eq v').mp h).2)
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  -- Every `w ∈ W` misses AT MOST ONE vertex of `K`, and every `x ∈ K` is missed by AT MOST ONE `w ∈ W`!
  have hw_miss_le1 : ∀ w ∈ W, (K \ K.filter (G.Adj w)).card ≤ 1 := by
    intro w hw
    let Nw : Finset α := insert v₀ (K.filter (G.Adj w))
    have hNw_sep : ¬ (G.induce ((Nw : Set α)ᶜ)).Connected := by
      intro hNw_conn
      have hwNw : w ∉ Nw := by
        simp only [Nw, Finset.mem_insert, Finset.mem_filter, not_or]
        exact ⟨fun h => hv₀W (h ▸ hw), fun h => G.loopless.irrefl w h.2⟩
      have hv'Nw : v' ∉ Nw := by
        simp only [Nw, Finset.mem_insert, Finset.mem_filter, not_or]
        exact ⟨fun h => hv'D (h ▸ Finset.mem_insert_self v₀ W), fun h => hv'K h.1⟩
      obtain ⟨q⟩ := hNw_conn.preconnected ⟨w, hwNw⟩ ⟨v', hv'Nw⟩
      cases q with
      | nil => exact hv'D (Finset.mem_insert_of_mem hw)
      | @cons _ z _ hwz _ =>
        by_cases hzD : z.1 ∈ D
        · rcases Finset.mem_insert.mp hzD with hzv₀ | hzW
          · exact z.2 (hzv₀ ▸ Finset.mem_insert_self v₀ _)
          · exact hWind hw hzW (G.ne_of_adj hwz) hwz
        · have hzK : z.1 ∈ K := hborder w (Finset.mem_insert_of_mem hw) z.1 hzD hwz
          exact z.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzK, hwz⟩))
    have hkle : vertexConnectivity G ≤ Nw.card := vertexConnectivity_le_of_not_connected_compl hNw_sep
    have hv₀_not : v₀ ∉ K.filter (G.Adj w) := fun h =>
      Finset.disjoint_left.mp hK_disj_D (Finset.mem_filter.mp h).1 (Finset.mem_insert_self v₀ W)
    rw [Finset.card_insert_of_notMem hv₀_not] at hkle
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    omega
  have hx_miss_le1 : ∀ x ∈ K, (W.filter (fun w => ¬ G.Adj x w)).card ≤ 1 := by
    intro x hxK
    by_contra hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (W.filter (fun w => ¬ G.Adj x w)).card)
    have hw₁W := (Finset.mem_filter.mp hw₁).1
    have hnx1 : ¬ G.Adj x w₁ := (Finset.mem_filter.mp hw₁).2
    have hw₂W := (Finset.mem_filter.mp hw₂).1
    have hnx2 : ¬ G.Adj x w₂ := (Finset.mem_filter.mp hw₂).2
    have hm1 : K \ K.filter (G.Adj w₁) = {x} := by
      have hsub : {x} ⊆ K \ K.filter (G.Adj w₁) := Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨hxK, fun h => hnx1 (Finset.mem_filter.mp h).2.symm⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hw_miss_le1 w₁ hw₁W)).symm
    have hm2 : K \ K.filter (G.Adj w₂) = {x} := by
      have hsub : {x} ⊆ K \ K.filter (G.Adj w₂) := Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨hxK, fun h => hnx2 (Finset.mem_filter.mp h).2.symm⟩)
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hw_miss_le1 w₂ hw₂W)).symm
    have heq_fil : K.filter (G.Adj w₁) = K.filter (G.Adj w₂) := by
      ext z; constructor <;> intro hz
      · have hzK := (Finset.mem_filter.mp hz).1
        have hzx : z ≠ x := fun h => hnx1 (h ▸ (Finset.mem_filter.mp hz).2.symm)
        by_contra hz2
        have : z ∈ K \ K.filter (G.Adj w₂) := Finset.mem_sdiff.mpr ⟨hzK, hz2⟩
        rw [hm2, Finset.mem_singleton] at this; exact hzx this
      · have hzK := (Finset.mem_filter.mp hz).1
        have hzx : z ≠ x := fun h => hnx2 (h ▸ (Finset.mem_filter.mp hz).2.symm)
        by_contra hz1
        have : z ∈ K \ K.filter (G.Adj w₁) := Finset.mem_sdiff.mpr ⟨hzK, hz1⟩
        rw [hm1, Finset.mem_singleton] at this; exact hzx this
    exact hno_twin w₁ hw₁W w₂ hw₂W hne heq_fil
  -- (1) Chordality of `G'`
  have hch' : IsChordal G' := by
    intro L hL4 hLnd hLch hLclose
    by_cases hex_inr : ∃ (k : ℕ) (hk : k < L.length) (j : Fin p), L[k]'hk = Sum.inr j
    · obtain ⟨k, hk, j, hkj⟩ := hex_inr
      -- Neighbors of `L[k] = Sum.inr j` on the cycle `L` lie in `K`, hence are adjacent (giving a chord)!
      by_cases hk0 : k = 0
      · subst hk0
        have h01 : G'.Adj (L[0]'hk) (L[1]'(by omega)) := List.isChain_iff_getElem.mp hLch 0 (by omega)
        have hlast0 : G'.Adj (L[L.length - 1]'(by omega)) (L[0]'hk) := by
          have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
          simpa [List.getLast_eq_getElem hLne, List.head_eq_getElem_zero hLne] using hLclose hLne
        rw [hkj] at h01 hlast0
        cases h1 : L[1]'(by omega) with
        | inr _ => rw [h1] at h01; exact False.elim h01
        | inl u₁ =>
          cases h2 : L[L.length - 1]'(by omega) with
          | inr _ => rw [h2] at hlast0; exact False.elim hlast0
          | inl u₂ =>
            rw [h1] at h01; rw [h2] at hlast0
            have hu12 : u₁.1 ≠ u₂.1 := fun heq => by
              have hEq : L[1]'(by omega) = L[L.length - 1]'(by omega) := by rw [h1, h2, Subtype.ext heq]
              have := (List.Nodup.getElem_inj_iff hLnd).mp hEq; omega
            refine ⟨1, L.length - 1, by omega, by omega, by omega, by omega, ?_⟩
            rw [h1, h2]; exact hKclq h01 hlast0 hu12
      · by_cases hklast : k + 1 = L.length
        · have hprev : G'.Adj (L[k - 1]'(by omega)) (L[k]'hk) := by
            have := List.isChain_iff_getElem.mp hLch (k - 1) (by omega)
            have hidx : L[k - 1 + 1]'(by omega) = L[k]'hk := by congr 1; omega
            rwa [hidx] at this
          have hnext : G'.Adj (L[k]'hk) (L[0]'(by omega)) := by
            have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hgl : L.getLast hLne = L[k]'hk := by rw [List.getLast_eq_getElem hLne]; congr 1; omega
            have hhd : L.head hLne = L[0]'(by omega) := List.head_eq_getElem_zero hLne
            rw [← hgl, ← hhd]; exact hLclose hLne
          rw [hkj] at hprev hnext
          cases h1 : L[0]'(by omega) with
          | inr _ => rw [h1] at hnext; exact False.elim hnext
          | inl u₁ =>
            cases h2 : L[k - 1]'(by omega) with
            | inr _ => rw [h2] at hprev; exact False.elim hprev
            | inl u₂ =>
              rw [h1] at hnext; rw [h2] at hprev
              have hu12 : u₁.1 ≠ u₂.1 := fun heq => by
                have hEq : L[0]'(by omega) = L[k - 1]'(by omega) := by rw [h1, h2, Subtype.ext heq]
                have := (List.Nodup.getElem_inj_iff hLnd).mp hEq; omega
              refine ⟨0, k - 1, by omega, by omega, by omega, by omega, ?_⟩
              rw [h1, h2]; exact hKclq hnext hprev hu12
        · have hprev : G'.Adj (L[k - 1]'(by omega)) (L[k]'hk) := by
            have := List.isChain_iff_getElem.mp hLch (k - 1) (by omega)
            have hidx : L[k - 1 + 1]'(by omega) = L[k]'hk := by congr 1; omega
            rwa [hidx] at this
          have hnext : G'.Adj (L[k]'hk) (L[k + 1]'(by omega)) :=
            List.isChain_iff_getElem.mp hLch k (by omega)
          rw [hkj] at hprev hnext
          cases h1 : L[k - 1]'(by omega) with
          | inr _ => rw [h1] at hprev; exact False.elim hprev
          | inl u₁ =>
            cases h2 : L[k + 1]'(by omega) with
            | inr _ => rw [h2] at hnext; exact False.elim hnext
            | inl u₂ =>
              rw [h1] at hprev; rw [h2] at hnext
              have hu12 : u₁.1 ≠ u₂.1 := fun heq => by
                have hEq : L[k - 1]'(by omega) = L[k + 1]'(by omega) := by rw [h1, h2, Subtype.ext heq]
                have := (List.Nodup.getElem_inj_iff hLnd).mp hEq; omega
              refine ⟨k - 1, k + 1, by omega, by omega, by omega, by omega, ?_⟩
              rw [h1, h2]; exact hKclq hprev hnext hu12
    · -- All vertices of `L` are `Sum.inl _`: project into `G`.
      push Not at hex_inr
      let proj (b : β) : α := match b with | Sum.inl u => u.1 | Sum.inr _ => v₀
      have hinl : ∀ (k : ℕ) (hk : k < L.length), ∃ u : ↥((D : Set α)ᶜ), L[k]'hk = Sum.inl u := by
        intro k hk
        cases h : L[k]'hk with
        | inl u => exact ⟨u, rfl⟩
        | inr j => exact (hex_inr k hk j h).elim
      let LG : List α := L.map proj
      have hLG4 : 4 ≤ LG.length := by simpa [LG] using hL4
      have hLGnd : LG.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [LG, List.length_map] at hi hj
        simp only [LG, List.getElem_map] at heq
        obtain ⟨u₁, hu₁⟩ := hinl i hi
        obtain ⟨u₂, hu₂⟩ := hinl j hj
        rw [hu₁, hu₂] at heq
        have hEq : L[i]'hi = L[j]'hj := by rw [hu₁, hu₂, Subtype.ext heq]
        exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hEq)
      have hLGch : LG.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        simp only [LG, List.length_map] at hi
        simp only [LG, List.getElem_map]
        obtain ⟨u₁, hu₁⟩ := hinl i (by omega)
        obtain ⟨u₂, hu₂⟩ := hinl (i + 1) hi
        have hadj := List.isChain_iff_getElem.mp hLch i hi
        rw [hu₁, hu₂] at hadj ⊢
        exact hadj
      have hLGclose : ∀ h : LG ≠ [], G.Adj (LG.getLast h) (LG.head h) := by
        intro h
        have hLne : L ≠ [] := fun h0 => h (by simp [LG, h0])
        rw [List.getLast_eq_getElem h, List.head_eq_getElem_zero h]
        simp only [LG, List.length_map, List.getElem_map]
        obtain ⟨u₁, hu₁⟩ := hinl (L.length - 1) (by omega)
        obtain ⟨u₂, hu₂⟩ := hinl 0 (by omega)
        have hcl := hLclose hLne
        rw [List.getLast_eq_getElem hLne, List.head_eq_getElem_zero hLne, hu₁, hu₂] at hcl
        rw [hu₁, hu₂]; exact hcl
      obtain ⟨i, j, hi, hj, hij, hwrap, hadj⟩ := hch LG hLG4 hLGnd hLGch hLGclose
      have hiL : i < L.length := by simpa [LG] using hi
      have hjL : j < L.length := by simpa [LG] using hj
      obtain ⟨u₁, hu₁⟩ := hinl i hiL
      obtain ⟨u₂, hu₂⟩ := hinl j hjL
      simp only [LG, List.getElem_map, hu₁, hu₂] at hadj
      refine ⟨i, j, hiL, hjL, hij, by simpa [LG] using hwrap, ?_⟩
      rw [hu₁, hu₂]; exact hadj
  -- (2) Connectedness and `κ(G) ≤ κ(G')` (same clique-bypass shortcut on `D`).
  have hshortcut_D : ∀ (SG : Finset α) (a b : α) (haSG : a ∉ SG) (hbSG : b ∉ SG)
      (haD : a ∉ D) (hbD : b ∉ D),
      (G.induce ((SG : Set α)ᶜ)).Reachable ⟨a, haSG⟩ ⟨b, hbSG⟩ →
      (G.induce ((D ∪ SG : Finset α) : Set α)ᶜ).Reachable
        ⟨a, fun h => (Finset.mem_union.mp h).elim haD haSG⟩
        ⟨b, fun h => (Finset.mem_union.mp h).elim hbD hbSG⟩ := by
    intro SG a b haSG hbSG haD hbD hreach
    obtain ⟨q⟩ := hreach
    have haux : ∀ (n : ℕ) {x y : ↥((SG : Set α)ᶜ)} (r : (G.induce ((SG : Set α)ᶜ)).Walk x y),
        r.length ≤ n → (hxD : x.1 ∉ D) → (hyD : y.1 ∉ D) →
        (G.induce ((D ∪ SG : Finset α) : Set α)ᶜ).Reachable
          ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩
          ⟨y.1, fun h => (Finset.mem_union.mp h).elim hyD y.2⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x y r hlen hxD hyD
        cases r with
        | nil => exact Reachable.refl _
        | @cons _ z _ hxz r' =>
          by_cases hzD : z.1 ∈ D
          · have hxK : x.1 ∈ K := hborder z.1 hzD x.1 hxD hxz.symm
            have hexit : ∀ {u y' : ↥((SG : Set α)ᶜ)} (s : (G.induce ((SG : Set α)ᶜ)).Walk u y'),
                y'.1 ∉ D → u.1 ∈ D → ∃ (w : ↥((SG : Set α)ᶜ)) (hwD : w.1 ∉ D)
                  (s' : (G.induce ((SG : Set α)ᶜ)).Walk w y'),
                  w.1 ∈ K ∧ s'.length < s.length := by
              intro u y' s
              induction s with
              | nil => intro hy' huD; exact (hy' huD).elim
              | @cons u v y' huv s₁ ihs =>
                intro hy' huD
                by_cases hvD : v.1 ∈ D
                · obtain ⟨w, hwD, s', hwK, hs'lt⟩ := ihs hy' hvD
                  exact ⟨w, hwD, s', hwK, by simp; omega⟩
                · exact ⟨v, hvD, s₁, hborder u.1 huD v.1 hvD huv, by simp⟩
            obtain ⟨w, hwD, s', hwK, hs'lt⟩ := hexit r' hyD hzD
            have hrec := ih s'.length (by simp at hlen; omega) s' le_rfl hwD hyD
            by_cases hxw : x.1 = w.1
            · have heq : (⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩ : ↥((D ∪ SG : Finset α) : Set α)ᶜ) =
                  ⟨w.1, fun h => (Finset.mem_union.mp h).elim hwD w.2⟩ := Subtype.ext hxw
              exact heq ▸ hrec
            · exact (Adj.reachable (G := G.induce ((D ∪ SG : Finset α) : Set α)ᶜ)
                (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩)
                (v := ⟨w.1, fun h => (Finset.mem_union.mp h).elim hwD w.2⟩) (hKclq hxK hwK hxw)).trans hrec
          · exact (Adj.reachable (G := G.induce ((D ∪ SG : Finset α) : Set α)ᶜ)
              (u := ⟨x.1, fun h => (Finset.mem_union.mp h).elim hxD x.2⟩)
              (v := ⟨z.1, fun h => (Finset.mem_union.mp h).elim hzD z.2⟩) hxz).trans
              (ih (n - 1) (by simp at hlen; omega) r' (by simp at hlen; omega) hzD hyD)
    exact haux q.length q le_rfl haD hbD
  have hcut_conn : ∀ (S : Finset β), S.card < vertexConnectivity G →
      (G'.induce ((S : Set β)ᶜ)).Connected := by
    intro S hSlt
    let SG : Finset α := Finset.univ.filter (fun v : α => ∃ hv : v ∉ D, Sum.inl ⟨v, hv⟩ ∈ S)
    have hSG_le : SG.card ≤ S.card := by
      have hsub : SG.image (fun v => if h : v ∉ D then Sum.inl ⟨v, h⟩ else Sum.inr ⟨0, by omega⟩) ⊆ S := by
        intro b hb
        obtain ⟨v, hvSG, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hvD, hvS⟩ := (Finset.mem_filter.mp hvSG).2
        simp only [hvD]; exact hvS
      have hinj : Set.InjOn (fun v : α => if h : v ∉ D then (Sum.inl ⟨v, h⟩ : β) else Sum.inr ⟨0, by omega⟩) (SG : Set α) := by
        intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨h1, _⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
        obtain ⟨h2, _⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
        simp only [h1, h2] at heq
        exact congrArg Subtype.val (Sum.inl.inj heq)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hconnSG : (G.induce ((SG : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
    have hK_rem : (K \ SG).Nonempty := Finset.card_pos.mp (by
      have hle : (K ∩ SG).card ≤ SG.card := Finset.card_le_card Finset.inter_subset_right
      have h1 := Finset.card_sdiff_add_card_inter K SG
      omega)
    obtain ⟨x₀, hx₀⟩ := hK_rem
    have hx₀K : x₀ ∈ K := (Finset.mem_sdiff.mp hx₀).1
    have hx₀SG : x₀ ∉ SG := (Finset.mem_sdiff.mp hx₀).2
    have hx₀D : x₀ ∉ D := Finset.disjoint_left.mp hK_disj_D hx₀K
    have hx₀S : (Sum.inl ⟨x₀, hx₀D⟩ : β) ∉ S := fun h =>
      hx₀SG (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀D, h⟩)
    let base : ↥((S : Set β)ᶜ) := ⟨Sum.inl ⟨x₀, hx₀D⟩, hx₀S⟩
    refine { preconnected := fun a b => ?_, nonempty := ⟨base⟩ }
    have hto_base : ∀ u : ↥((S : Set β)ᶜ), (G'.induce ((S : Set β)ᶜ)).Reachable u base := by
      intro u
      rcases u with ⟨u_val, huS⟩
      cases u_val with
      | inl x =>
        have hxSG : x.1 ∉ SG := fun h => by
          obtain ⟨hxD', hmem⟩ := (Finset.mem_filter.mp h).2; exact huS hmem
        obtain ⟨q⟩ := hshortcut_D SG x.1 x₀ hxSG hx₀SG x.2 hx₀D
          (hconnSG.preconnected ⟨x.1, hxSG⟩ ⟨x₀, hx₀SG⟩)
        let g : G.induce ((D ∪ SG : Finset α) : Set α)ᶜ →g G'.induce ((S : Set β)ᶜ) :=
          { toFun := fun z =>
              have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_union_left SG h)
              have hzS : (Sum.inl ⟨z.1, hzD⟩ : β) ∉ S := fun h =>
                z.2 (Finset.mem_union_right D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzD, h⟩))
              ⟨Sum.inl ⟨z.1, hzD⟩, hzS⟩
            map_rel' := fun h => h }
        exact ⟨q.map g⟩
      | inr j =>
        exact Adj.reachable (G := G'.induce ((S : Set β)ᶜ)) (show G'.Adj (Sum.inr j) (Sum.inl ⟨x₀, hx₀D⟩) from hx₀K)
    exact (hto_base a).trans (hto_base b).symm
  have hconn' : G'.Connected := by
    have h0 := hcut_conn ∅ (by simp; omega)
    let iso : G'.induce (((∅ : Finset β) : Set β)ᶜ) ≃g G' :=
      { toFun := fun u => u.1, invFun := fun u => ⟨u, by simp⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mp h0
  have hcard_β_ge : vertexConnectivity G ≤ Fintype.card β - 1 := by
    have hsub : insert v' K ⊆ Finset.univ \ D := by
      intro z hz; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzK
      · exact hv'D
      · exact Finset.disjoint_left.mp hK_disj_D hzK
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv'K, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ] at hle
    omega
  have hκ' : vertexConnectivity G ≤ vertexConnectivity G' :=
    card_le_vertexConnectivity_of_forall_connected hcard_β_ge hcut_conn
  -- (3) `largestInducedTreeSize G' ≤ largestInducedTreeSize G`
  have htree' : largestInducedTreeSize G' ≤ largestInducedTreeSize G := by
    conv_lhs => unfold largestInducedTreeSize
    by_cases hne : {n | ∃ T' : Finset β, T'.card = n ∧ (G'.induce (T' : Set β)).IsTree}.Nonempty
    · apply csSup_le hne
      rintro n ⟨T', rfl, hT'⟩
      let TL : Finset α := Finset.univ.filter (fun v : α => ∃ hv : v ∉ D, Sum.inl ⟨v, hv⟩ ∈ T')
      let TR : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => Sum.inr j ∈ T')
      have hT'_card : T'.card = TL.card + TR.card := by
        let fL : ↥TL → β := fun u => Sum.inl ⟨u.1, (Finset.mem_filter.mp u.2).2.choose⟩
        let fR : ↥TR → β := fun j => Sum.inr j.1
        have hbij : T'.card = (TL.card + TR.card) := by
          rw [← Fintype.card_coe T', ← Fintype.card_coe TL, ← Fintype.card_coe TR, ← Fintype.card_sum]
          refine Fintype.card_congr
            { toFun := fun x => match hx : x.1 with
                | Sum.inl u => Sum.inl ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hx ▸ x.2⟩⟩
                | Sum.inr j => Sum.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩⟩
              invFun := fun y => match y with
                | Sum.inl u => ⟨Sum.inl ⟨u.1, (Finset.mem_filter.mp u.2).2.choose⟩, (Finset.mem_filter.mp u.2).2.choose_spec⟩
                | Sum.inr j => ⟨Sum.inr j.1, (Finset.mem_filter.mp j.2).2⟩
              left_inv := fun ⟨x, hx⟩ => by cases x <;> rfl
              right_inv := fun y => by cases y <;> rfl }
        exact hbij
      by_cases hTR0 : TR = ∅
      · -- No `Sum.inr` vertex in `T'`: `G'[T'] ≃g G[TL]`.
        have hTL_tree : (G.induce (TL : Set α)).IsTree := by
          let iso : G'.induce (T' : Set β) ≃g G.induce (TL : Set α) :=
            { toFun := fun x => match hx : x.1 with
                | Sum.inl u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hx ▸ x.2⟩⟩
                | Sum.inr j =>
                  ((Finset.eq_empty_iff_forall_notMem.mp hTR0 j)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ x.2⟩)).elim
              invFun := fun u => ⟨Sum.inl ⟨u.1, (Finset.mem_filter.mp u.2).2.choose⟩,
                (Finset.mem_filter.mp u.2).2.choose_spec⟩
              left_inv := fun ⟨x, hx⟩ => by
                cases x with
                | inl u => rfl
                | inr j => exact ((Finset.eq_empty_iff_forall_notMem.mp hTR0 j)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)).elim
              right_inv := fun _ => rfl
              map_rel_iff' := fun {a b} => by
                rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
                cases a with
                | inr j => exact ((Finset.eq_empty_iff_forall_notMem.mp hTR0 j)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).elim
                | inl u =>
                  cases b with
                  | inr j => exact ((Finset.eq_empty_iff_forall_notMem.mp hTR0 j)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim
                  | inl v => exact Iff.rfl }
          exact ⟨iso.connected_iff.mp hT'.connected, fun v c hc =>
            hT'.isAcyclic _ ((Walk.isCycle_map_iff_of_injective (f := iso.symm.toHom) iso.symm.injective).mpr hc)⟩
        have hle := card_le_largestInducedTreeSize hTL_tree
        rw [hT'_card, hTR0, Finset.card_empty, add_zero]
        exact hle
      · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTR0
        have hj₀T' : (Sum.inr j₀ : β) ∈ T' := (Finset.mem_filter.mp hj₀).2
        by_cases hK0 : (TL ∩ K).card = 0
        · -- No vertex of `K` in `TL`, so `Sum.inr j₀` is isolated in `G'[T']`, hence `T'.card = 1`.
          have hT'_sub : T' ⊆ {Sum.inr j₀} := by
            intro z hz
            rw [Finset.mem_singleton]
            obtain ⟨q⟩ := hT'.connected ⟨Sum.inr j₀, hj₀T'⟩ ⟨z, hz⟩
            cases q with
            | nil => rfl
            | @cons _ y _ hadj _ =>
              exfalso
              cases hy : y.1 with
              | inr _ => change G'.Adj (Sum.inr j₀) y.1 at hadj; rw [hy] at hadj; exact hadj
              | inl u =>
                have huK : u.1 ∈ K := by change G'.Adj (Sum.inr j₀) y.1 at hadj; rw [hy] at hadj; exact hadj
                have huTL : u.1 ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hy ▸ y.2⟩
                have := Finset.card_pos.mpr ⟨u.1, Finset.mem_inter.mpr ⟨huTL, huK⟩⟩
                omega
          have hT'1 : T'.card ≤ 1 := (Finset.card_le_card hT'_sub).trans (by simp)
          have h1le : 1 ≤ largestInducedTreeSize G := by
            simpa using card_le_largestInducedTreeSize (isTree_induce_singleton G v₀)
          omega
        · by_cases hK2 : 2 ≤ (TL ∩ K).card
          · -- Triangle `Sum.inr j₀ - Sum.inl x₁ - Sum.inl x₂` contradicts `hT'.isAcyclic`!
            exfalso
            obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < (TL ∩ K).card)
            have hx₁TL := (Finset.mem_inter.mp hx₁).1
            have hx₁K := (Finset.mem_inter.mp hx₁).2
            have hx₂TL := (Finset.mem_inter.mp hx₂).1
            have hx₂K := (Finset.mem_inter.mp hx₂).2
            let u₁ : ↥(T' : Set β) := ⟨Sum.inl ⟨x₁, (Finset.mem_filter.mp hx₁TL).2.choose⟩, (Finset.mem_filter.mp hx₁TL).2.choose_spec⟩
            let u₂ : ↥(T' : Set β) := ⟨Sum.inl ⟨x₂, (Finset.mem_filter.mp hx₂TL).2.choose⟩, (Finset.mem_filter.mp hx₂TL).2.choose_spec⟩
            let w₀ : ↥(T' : Set β) := ⟨Sum.inr j₀, hj₀T'⟩
            have h12 : (G'.induce (T' : Set β)).Adj u₁ u₂ := hKclq hx₁K hx₂K hxne
            have h20 : (G'.induce (T' : Set β)).Adj u₂ w₀ := hx₂K
            have h01 : (G'.induce (T' : Set β)).Adj w₀ u₁ := hx₁K
            let cyc := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
            have hcyc : cyc.IsCycle := by
              refine Walk.IsCycle.mk ⟨?_, by simp [cyc]⟩ ?_
              · rw [Walk.isTrail_def]
                simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
                refine ⟨?_, ?_⟩
                · rintro (heq | heq)
                  · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [w₀, u₁, u₂] at h
                  · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
                    · simp [w₀, u₂] at h
                    · exact hxne (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h)))
                · intro heq
                  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [w₀, u₁, u₂] at h
              · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                  List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
                refine ⟨?_, ?_⟩
                · rintro (h | h)
                  · exact hxne (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h)))
                  · simp [u₁, w₀] at h
                · intro h; simp [u₂, w₀] at h
            exact hT'.isAcyclic cyc hcyc
          · -- `(TL ∩ K).card = 1`, say `TL ∩ K = {x}`.
            have hK1 : (TL ∩ K).card = 1 := by omega
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hK1
            have hx_mem : x ∈ TL ∩ K := by rw [hx_eq]; exact Finset.mem_singleton_self x
            have hxTL : x ∈ TL := (Finset.mem_inter.mp hx_mem).1
            have hxK : x ∈ K := (Finset.mem_inter.mp hx_mem).2
            -- `G.induce TL` is a tree!
            have hTL_tree : (G.induce (TL : Set α)).IsTree := by
              have : Nonempty ↥(TL : Set α) := ⟨⟨x, hxTL⟩⟩
              constructor
              · refine ⟨fun a b => ?_⟩
                let a' : ↥(T' : Set β) := ⟨Sum.inl ⟨a.1, (Finset.mem_filter.mp a.2).2.choose⟩, (Finset.mem_filter.mp a.2).2.choose_spec⟩
                let b' : ↥(T' : Set β) := ⟨Sum.inl ⟨b.1, (Finset.mem_filter.mp b.2).2.choose⟩, (Finset.mem_filter.mp b.2).2.choose_spec⟩
                obtain ⟨q⟩ := hT'.connected a' b'
                let qp := q.toPath
                -- A simple path between `Sum.inl` endpoints cannot visit any `Sum.inr j` (its unique neighbor in `T'` is `x`)!
                have hno_inr : ∀ z ∈ qp.1.support, ∃ u : ↥((D : Set α)ᶜ), z.1 = Sum.inl u := by
                  intro z hz
                  cases hz1 : z.1 with
                  | inl u => exact ⟨u, rfl⟩
                  | inr j =>
                    exfalso
                    have hnd := qp.2.support_nodup
                    have hne_a : z ≠ a' := fun h => by have := congrArg Subtype.val h; simp [hz1, a'] at this
                    have hne_b : z ≠ b' := fun h => by have := congrArg Subtype.val h; simp [hz1, b'] at this
                    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hz
                    have hk0 : 0 < k := by
                      by_contra h0; have : k = 0 := by omega
                      subst this; rw [← List.head_eq_getElem_zero qp.1.support_ne_nil, Walk.head_support] at hget
                      exact hne_a hget.symm
                    have hklt : k + 1 < qp.1.support.length := by
                      by_contra hge
                      have : k = qp.1.support.length - 1 := by omega
                      subst this; rw [← List.getLast_eq_getElem qp.1.support_ne_nil, Walk.getLast_support] at hget
                      exact hne_b hget.symm
                    have hch_q := qp.1.isChain_adj_support
                    have hadj1 : (G'.induce (T' : Set β)).Adj (qp.1.support[k - 1]'(by omega)) z := by
                      have h1 := List.isChain_iff_getElem.mp hch_q (k - 1) (by omega)
                      have h2 : qp.1.support[k - 1 + 1]'(by omega) = z := by rw [← hget]; congr 1; omega
                      rwa [h2] at h1
                    have hadj2 : (G'.induce (T' : Set β)).Adj z (qp.1.support[k + 1]'hklt) := by
                      have h1 := List.isChain_iff_getElem.mp hch_q k hklt
                      rwa [hget] at h1
                    have hnb_eq_x : ∀ w : ↥(T' : Set β), (G'.induce (T' : Set β)).Adj z w → w.1 = Sum.inl ⟨x, (Finset.mem_filter.mp hxTL).2.choose⟩ := by
                      intro w hzw
                      cases hw1 : w.1 with
                      | inr _ => change G'.Adj z.1 w.1 at hzw; rw [hz1, hw1] at hzw; exact hzw.elim
                      | inl u =>
                        have huK : u.1 ∈ K := by change G'.Adj z.1 w.1 at hzw; rw [hz1, hw1] at hzw; exact hzw
                        have huTL : u.1 ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hw1 ▸ w.2⟩
                        have hux : u.1 = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_inter.mpr ⟨huTL, huK⟩)
                        exact congrArg Sum.inl (Subtype.ext hux)
                    have heq_nb : qp.1.support[k - 1]'(by omega) = qp.1.support[k + 1]'hklt :=
                      Subtype.ext ((hnb_eq_x _ hadj1.symm).trans (hnb_eq_x _ hadj2).symm)
                    have := (List.Nodup.getElem_inj_iff hnd).mp heq_nb
                    omega
                -- Map `qp.1` to `G.induce TL`.
                have hwalk_TL : ∀ {u v : ↥(T' : Set β)} (r : (G'.induce (T' : Set β)).Walk u v),
                    (∀ z ∈ r.support, ∃ w : ↥((D : Set α)ᶜ), z.1 = Sum.inl w) →
                    ∀ (au : ↥(TL : Set α)) (bv : ↥(TL : Set α)),
                      u.1 = Sum.inl ⟨au.1, (Finset.mem_filter.mp au.2).2.choose⟩ →
                      v.1 = Sum.inl ⟨bv.1, (Finset.mem_filter.mp bv.2).2.choose⟩ →
                      (G.induce (TL : Set α)).Reachable au bv := by
                  intro u v r
                  induction r with
                  | nil =>
                    intro _ au bv hu hv
                    have h1 := Sum.inl.inj (hu.symm.trans hv)
                    have : au = bv := Subtype.ext (congrArg (Subtype.val : ↥((D : Set α)ᶜ) → α) h1)
                    exact this ▸ Reachable.refl _
                  | @cons u w v huw r' ihr =>
                    intro hall au bv hu hv
                    obtain ⟨w', hw'⟩ := hall w (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u (Walk.start_mem_support r'))
                    have hw'TL : w'.1 ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w'.2, hw' ▸ w.2⟩
                    have hstep : (G.induce (TL : Set α)).Adj au ⟨w'.1, hw'TL⟩ := by
                      change G'.Adj u.1 w.1 at huw; rw [hu, hw'] at huw; exact huw
                    exact (Adj.reachable hstep).trans
                      (ihr (fun z hz => hall z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u hz))
                        ⟨w'.1, hw'TL⟩ bv hw' hv)
                exact hwalk_TL qp.1 hno_inr a b rfl rfl
              · intro v cyc hcyc
                let incl : G.induce (TL : Set α) ↪g G'.induce (T' : Set β) :=
                  { toFun := fun u => ⟨Sum.inl ⟨u.1, (Finset.mem_filter.mp u.2).2.choose⟩, (Finset.mem_filter.mp u.2).2.choose_spec⟩
                    inj' := fun u₁ u₂ h => by
                      have h1 := congrArg Subtype.val h
                      dsimp at h1
                      have h2 := Sum.inl.inj h1
                      exact Subtype.ext (congrArg (Subtype.val : ↥((D : Set α)ᶜ) → α) h2)
                    map_rel_iff' := Iff.rfl }
                exact hT'.isAcyclic _ ((Walk.isCycle_map_iff_of_injective (f := incl.toHom) incl.injective).mpr hcyc)
            -- Attach `Lx := W.filter (G.Adj x)` to `x ∈ TL`!
            let Lx : Finset α := W.filter (G.Adj x)
            have hLx_card : p ≤ Lx.card := by
              have hmiss := hx_miss_le1 x hxK
              have hpart : Lx.card + (W.filter (fun w => ¬ G.Adj x w)).card = W.card := by
                rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h hn => hn h))]
                congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              omega
            have hLx_disj : Disjoint Lx TL := Finset.disjoint_left.mpr (fun w hw hwTL =>
              (Finset.mem_filter.mp hwTL).2.choose (Finset.mem_insert_of_mem (Finset.mem_filter.mp hw).1))
            have hT_all : (G.induce ((TL ∪ Lx : Finset α) : Set α)).IsTree :=
              isTree_induce_union_leaves hTL_tree hxTL hLx_disj
                (fun w hw => (Finset.mem_filter.mp hw).2)
                (fun w hw u hu hwu => by
                  have huD : u ∉ D := (Finset.mem_filter.mp hu).2.choose
                  have huK : u ∈ K := hborder w (Finset.mem_insert_of_mem (Finset.mem_filter.mp hw).1) u huD hwu
                  exact Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_inter.mpr ⟨hu, huK⟩))
                (hWind.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))
            have hle := card_le_largestInducedTreeSize hT_all
            rw [Finset.card_union_of_disjoint hLx_disj.symm] at hle
            have hTR_le_p : TR.card ≤ p := by
              simpa [Fintype.card_fin] using Finset.card_le_univ TR
            omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  -- (4) Hamiltonian path lifting via Mathlib Hall's Marriage Theorem!
  refine ⟨hntβ, hlt_card, hch', hconn', hκ', htree', fun hham' => ?_⟩
  obtain ⟨L', _, hL'nd, hL'ch, hL'cov⟩ := cgc_hamPath_to_chain hham'
  have hL'len : L'.length = Fintype.card β := by
    rw [← List.toFinset_card_of_nodup hL'nd]
    have : L'.toFinset = Finset.univ := by ext b; simp [hL'cov b]
    rw [this, Finset.card_univ]
  have hL'len2 : 2 ≤ L'.length := by rw [hL'len]; exact Fintype.one_lt_card
  -- Index of every `Sum.inr j` in `L'`, and its predecessor/successor neighbors in `K`.
  have hex_pos : ∀ j : Fin p, ∃ i : ℕ, ∃ hi : i < L'.length, L'[i]'hi = Sum.inr j :=
    fun j => List.getElem_of_mem (hL'cov (Sum.inr j))
  let pos (j : Fin p) : ℕ := (hex_pos j).choose
  have hpos_lt : ∀ j : Fin p, pos j < L'.length := fun j => (hex_pos j).choose_spec.choose
  have hpos_get : ∀ j : Fin p, L'[pos j]'(hpos_lt j) = Sum.inr j := fun j => (hex_pos j).choose_spec.choose_spec
  let predOpt (j : Fin p) : Option α :=
    if h : 0 < pos j then
      match L'[pos j - 1]'(by have := hpos_lt j; omega) with
      | Sum.inl u => some u.1
      | Sum.inr _ => none
    else none
  let succOpt (j : Fin p) : Option α :=
    if h : pos j + 1 < L'.length then
      match L'[pos j + 1]'h with
      | Sum.inl u => some u.1
      | Sum.inr _ => none
    else none
  have hpred_mem_K : ∀ j a, predOpt j = some a → a ∈ K := by
    intro j a ha
    dsimp only [predOpt] at ha
    split_ifs at ha with hpos
    · have hadj : G'.Adj (L'[pos j - 1]'(by have := hpos_lt j; omega)) (Sum.inr j) := by
        have h1 := List.isChain_iff_getElem.mp hL'ch (pos j - 1) (by have := hpos_lt j; omega)
        have h2 : L'[pos j - 1 + 1]'(by have := hpos_lt j; omega) = Sum.inr j := by
          rw [← hpos_get j]; congr 1; omega
        rwa [h2] at h1
      cases hprev : L'[pos j - 1]'(by have := hpos_lt j; omega) with
      | inr _ => rw [hprev] at ha; simp at ha
      | inl u =>
        rw [hprev] at ha hadj
        have : u.1 = a := Option.some.inj ha
        exact this ▸ hadj
  have hsucc_mem_K : ∀ j b, succOpt j = some b → b ∈ K := by
    intro j b hb
    dsimp only [succOpt] at hb
    split_ifs at hb with hlt
    · have hadj : G'.Adj (Sum.inr j) (L'[pos j + 1]'hlt) := by
        have h1 := List.isChain_iff_getElem.mp hL'ch (pos j) hlt
        rwa [hpos_get j] at h1
      cases hnext : L'[pos j + 1]'hlt with
      | inr _ => rw [hnext] at hb; simp at hb
      | inl u =>
        rw [hnext] at hb hadj
        have : u.1 = b := Option.some.inj hb
        exact this ▸ hadj
  have hpred_succ_ne : ∀ j a b, predOpt j = some a → succOpt j = some b → a ≠ b := by
    intro j a b ha hb heq
    dsimp only [predOpt] at ha; dsimp only [succOpt] at hb
    split_ifs at ha with hpos; split_ifs at hb with hlt
    cases h1 : L'[pos j - 1]'(by have := hpos_lt j; omega) with
    | inr _ => rw [h1] at ha; simp at ha
    | inl u₁ =>
      cases h2 : L'[pos j + 1]'hlt with
      | inr _ => rw [h2] at hb; simp at hb
      | inl u₂ =>
        rw [h1] at ha; rw [h2] at hb
        have hu12 : u₁ = u₂ := Subtype.ext ((Option.some.inj ha).trans (heq.trans (Option.some.inj hb).symm))
        have hEq : L'[pos j - 1]'(by have := hpos_lt j; omega) = L'[pos j + 1]'hlt := by rw [h1, h2, hu12]
        have := (List.Nodup.getElem_inj_iff hL'nd).mp hEq; omega
  -- Build Hall matching on `J_rest := univ.erase j₀` (`|J_rest| = p - 1 = W.card - 2`).
  let j₀ : Fin p := ⟨0, by omega⟩
  let J_rest : Finset (Fin p) := Finset.univ.erase j₀
  have hJrest_card : J_rest.card = W.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
  let Compat (j : ↥J_rest) : Finset α := W.filter (fun w =>
    (∀ a, predOpt j.1 = some a → G.Adj a w) ∧ (∀ b, succOpt j.1 = some b → G.Adj w b))
  have hCompat_card : ∀ j : ↥J_rest, W.card - 2 ≤ (Compat j).card := by
    intro j
    let BadA : Finset α := match predOpt j.1 with
      | none => ∅
      | some a => W.filter (fun w => ¬ G.Adj a w)
    let BadB : Finset α := match succOpt j.1 with
      | none => ∅
      | some b => W.filter (fun w => ¬ G.Adj b w)
    have hBadA_le : BadA.card ≤ 1 := by
      dsimp only [BadA]
      cases h : predOpt j.1 with
      | none => simp
      | some a => exact hx_miss_le1 a (hpred_mem_K j.1 a h)
    have hBadB_le : BadB.card ≤ 1 := by
      dsimp only [BadB]
      cases h : succOpt j.1 with
      | none => simp
      | some b => exact hx_miss_le1 b (hsucc_mem_K j.1 b h)
    have hsub : W \ (BadA ∪ BadB) ⊆ Compat j := by
      intro w hw
      have hwW := (Finset.mem_sdiff.mp hw).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      refine Finset.mem_filter.mpr ⟨hwW, fun a ha => ?_, fun b hb => ?_⟩
      · by_contra hn
        exact hnot (Finset.mem_union_left BadB (by dsimp only [BadA]; rw [ha]; exact Finset.mem_filter.mpr ⟨hwW, hn⟩))
      · by_contra hn
        exact hnot (Finset.mem_union_right BadA (by dsimp only [BadB]; rw [hb]; exact Finset.mem_filter.mpr ⟨hwW, fun h => hn h.symm⟩))
    have hle := Finset.card_le_card hsub
    have hsdiff := Finset.card_sdiff_add_card_inter W (BadA ∪ BadB)
    have hinter_le : (W ∩ (BadA ∪ BadB)).card ≤ BadA.card + BadB.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
    omega
  have hHall : ∀ s : Finset ↥J_rest, s.card ≤ (s.biUnion Compat).card := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      have h1 : s.card ≤ W.card - 2 := by
        calc s.card ≤ Fintype.card ↥J_rest := Finset.card_le_univ s
          _ = J_rest.card := Fintype.card_coe J_rest
          _ = W.card - 2 := hJrest_card
      exact h1.trans ((hCompat_card j).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem Compat hj)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨ψ, hψ_inj, hψ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Compat).mp hHall
  have hψW : ∀ j : ↥J_rest, ψ j ∈ W := fun j => (Finset.mem_filter.mp (hψ_mem j)).1
  -- Remaining two leaves `w_a ≠ w_b` of `W \ image ψ` handle `j₀` via the 3-vertex path `[w_a, v₀, w_b]` or `[w_b, v₀, w_a]`!
  let Wrem : Finset α := W \ Finset.univ.image ψ
  have hWrem_card : Wrem.card = 2 := by
    have hsub : Finset.univ.image ψ ⊆ W := fun v hv => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hψW j
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hψ_inj,
      Finset.card_univ, Fintype.card_coe, hJrest_card]
    omega
  obtain ⟨wa, wb, hwab, hWrem_eq⟩ := Finset.card_eq_two.mp hWrem_card
  have hwaW : wa ∈ W := (Finset.mem_sdiff.mp (hWrem_eq ▸ Finset.mem_insert_self wa {wb})).1
  have hwbW : wb ∈ W := (Finset.mem_sdiff.mp (hWrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self wb))).1
  have hwa_not_ψ : ∀ j : ↥J_rest, ψ j ≠ wa := fun j h =>
    (Finset.mem_sdiff.mp (hWrem_eq ▸ Finset.mem_insert_self wa {wb})).2
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
  have hwb_not_ψ : ∀ j : ↥J_rest, ψ j ≠ wb := fun j h =>
    (Finset.mem_sdiff.mp (hWrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self wb))).2
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
  -- Claim 1: choose orientation `M₀` of `{wa, v₀, wb}` matching `predOpt j₀` and `succOpt j₀`.
  have hex_M₀ : ∃ (M₀ : List α) (hM₀_ne : M₀ ≠ []), (M₀ = [wa, v₀, wb] ∨ M₀ = [wb, v₀, wa]) ∧
      (∀ a, predOpt j₀ = some a → G.Adj a (M₀.head hM₀_ne)) ∧
      (∀ b, succOpt j₀ = some b → G.Adj (M₀.getLast hM₀_ne) b) := by
    -- Helper: at least one of `wa, wb` is adjacent to any `x ∈ K`.
    have hor_adj : ∀ x ∈ K, G.Adj x wa ∨ G.Adj x wb := by
      intro x hxK
      by_contra hboth; push Not at hboth
      have hsub : ({wa, wb} : Finset α) ⊆ W.filter (fun w => ¬ G.Adj x w) := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨hwaW, hboth.1⟩
        · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_filter.mpr ⟨hwbW, hboth.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hwab] at hle
      have := hx_miss_le1 x hxK; omega
    -- Helper: if `w ∈ W` misses `x ∈ K`, then `w` is adjacent to every other `y ∈ K` (`y ≠ x`).
    have hother_adj : ∀ w ∈ W, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ G.Adj x w → G.Adj y w := by
      intro w hw x hxK y hyK hxy hnxw
      by_contra hnyw
      have hsub : ({x, y} : Finset α) ⊆ K \ K.filter (G.Adj w) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_sdiff.mpr ⟨hxK, fun h => hnxw (Finset.mem_filter.mp h).2.symm⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_sdiff.mpr ⟨hyK, fun h => hnyw (Finset.mem_filter.mp h).2.symm⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hxy] at hle
      have := hw_miss_le1 w hw; omega
    cases hp0 : predOpt j₀ with
    | none =>
      cases hs0 : succOpt j₀ with
      | none => exact ⟨[wa, v₀, wb], List.cons_ne_nil _ _, Or.inl rfl, by simp, by simp⟩
      | some b =>
        rcases hor_adj b (hsucc_mem_K j₀ b hs0) with hba | hbb
        · exact ⟨[wb, v₀, wa], List.cons_ne_nil _ _, Or.inr rfl, by simp, fun b' hb' => by
            have := Option.some.inj hb'; subst this; exact hba.symm⟩
        · exact ⟨[wa, v₀, wb], List.cons_ne_nil _ _, Or.inl rfl, by simp, fun b' hb' => by
            have := Option.some.inj hb'; subst this; exact hbb.symm⟩
    | some a =>
      cases hs0 : succOpt j₀ with
      | none =>
        rcases hor_adj a (hpred_mem_K j₀ a hp0) with haa | hab
        · exact ⟨[wa, v₀, wb], List.cons_ne_nil _ _, Or.inl rfl, fun a' ha' => by
            have := Option.some.inj ha'; subst this; exact haa, by simp⟩
        · exact ⟨[wb, v₀, wa], List.cons_ne_nil _ _, Or.inr rfl, fun a' ha' => by
            have := Option.some.inj ha'; subst this; exact hab, by simp⟩
      | some b =>
        have haK := hpred_mem_K j₀ a hp0
        have hbK := hsucc_mem_K j₀ b hs0
        have hab_ne := hpred_succ_ne j₀ a b hp0 hs0
        by_cases h1 : G.Adj a wa ∧ G.Adj wb b
        · exact ⟨[wa, v₀, wb], List.cons_ne_nil _ _, Or.inl rfl,
            fun a' ha' => by rw [← Option.some.inj ha']; exact h1.1,
            fun b' hb' => by rw [← Option.some.inj hb']; exact h1.2⟩
        · refine ⟨[wb, v₀, wa], List.cons_ne_nil _ _, Or.inr rfl,
            fun a' ha' => ?_, fun b' hb' => ?_⟩
          · rw [← Option.some.inj ha']
            by_cases haa : G.Adj a wa
            · have hnb : ¬ G.Adj b wb := fun h => h1 ⟨haa, h.symm⟩
              exact hother_adj wb hwbW b hbK a haK hab_ne.symm hnb
            · exact (hor_adj a haK).resolve_left haa
          · rw [← Option.some.inj hb']
            by_cases haa : G.Adj a wa
            · have hnb : ¬ G.Adj b wb := fun h => h1 ⟨haa, h.symm⟩
              exact ((hor_adj b hbK).resolve_right hnb).symm
            · exact (hother_adj wa hwaW a haK b hbK hab_ne haa).symm
  obtain ⟨M₀, hM₀_ne, hM₀_cases, hM₀_pred, hM₀_succ⟩ := hex_M₀
  have hM₀_nd : M₀.Nodup := by
    have hv₀a : v₀ ≠ wa := fun h => hv₀W (h ▸ hwaW)
    have hv₀b : v₀ ≠ wb := fun h => hv₀W (h ▸ hwbW)
    rcases hM₀_cases with rfl | rfl <;> simp [hwab, hwab.symm, hv₀a, hv₀a.symm, hv₀b, hv₀b.symm]
  have hM₀_ch : M₀.IsChain G.Adj := by
    rcases hM₀_cases with rfl | rfl
    · simp [hWv₀ wa hwaW, (hWv₀ wb hwbW).symm]
    · simp [hWv₀ wb hwbW, (hWv₀ wa hwaW).symm]
  have hM₀_mem : ∀ z, z ∈ M₀ ↔ z = wa ∨ z = v₀ ∨ z = wb := by
    intro z
    rcases hM₀_cases with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  -- Expand `L'` via `flatMap`!
  let expand (b : β) : List α :=
    match b with
    | Sum.inl u => [u.1]
    | Sum.inr j =>
      if hj : j = j₀ then M₀
      else [ψ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩]
  have hexp_ne : ∀ b, expand b ≠ [] := fun b => by
    cases b with
    | inl u => exact List.cons_ne_nil _ _
    | inr j => dsimp only [expand]; split_ifs; exact hM₀_ne; exact List.cons_ne_nil _ _
  have hexp_nd : ∀ b, (expand b).Nodup := fun b => by
    cases b with
    | inl u => exact List.nodup_singleton _
    | inr j => dsimp only [expand]; split_ifs; exact hM₀_nd; exact List.nodup_singleton _
  have hexp_ch : ∀ b, (expand b).IsChain G.Adj := fun b => by
    cases b with
    | inl u => exact List.isChain_singleton _
    | inr j => dsimp only [expand]; split_ifs; exact hM₀_ch; exact List.isChain_singleton _
  let L : List α := L'.flatMap expand
  have hL_nd : L.Nodup := cgc_nodup_flatMap hL'nd (fun b _ => hexp_nd b) (by
    intro b₁ _ b₂ _ hne z hz₁ hz₂
    cases b₁ with
    | inl u₁ =>
      rw [List.mem_singleton.mp hz₁] at hz₂
      cases b₂ with
      | inl u₂ => exact hne (congrArg Sum.inl (Subtype.ext (List.mem_singleton.mp hz₂)))
      | inr j₂ =>
        dsimp only [expand] at hz₂
        split_ifs at hz₂
        · rcases (hM₀_mem u₁.1).mp hz₂ with h | h | h
          · exact u₁.2 (h ▸ Finset.mem_insert_of_mem hwaW)
          · exact u₁.2 (h ▸ Finset.mem_insert_self v₀ W)
          · exact u₁.2 (h ▸ Finset.mem_insert_of_mem hwbW)
        · exact u₁.2 ((List.mem_singleton.mp hz₂) ▸ Finset.mem_insert_of_mem (hψW _))
    | inr j₁ =>
      cases b₂ with
      | inl u₂ =>
        rw [List.mem_singleton.mp hz₂] at hz₁
        dsimp only [expand] at hz₁
        split_ifs at hz₁
        · rcases (hM₀_mem u₂.1).mp hz₁ with h | h | h
          · exact u₂.2 (h ▸ Finset.mem_insert_of_mem hwaW)
          · exact u₂.2 (h ▸ Finset.mem_insert_self v₀ W)
          · exact u₂.2 (h ▸ Finset.mem_insert_of_mem hwbW)
        · exact u₂.2 ((List.mem_singleton.mp hz₁) ▸ Finset.mem_insert_of_mem (hψW _))
      | inr j₂ =>
        have hjne : j₁ ≠ j₂ := fun h => hne (congrArg Sum.inr h)
        dsimp only [expand] at hz₁ hz₂
        split_ifs at hz₁ hz₂ with h1 h2
        · exact hjne (h1.trans h2.symm)
        · rw [List.mem_singleton.mp hz₂] at hz₁
          rcases (hM₀_mem _).mp hz₁ with h | h | h
          · exact hwa_not_ψ _ h
          · exact hv₀W (h ▸ hψW _)
          · exact hwb_not_ψ _ h
        · rw [List.mem_singleton.mp hz₁] at hz₂
          rcases (hM₀_mem _).mp hz₂ with h | h | h
          · exact hwa_not_ψ _ h
          · exact hv₀W (h ▸ hψW _)
          · exact hwb_not_ψ _ h
        · have heq := (List.mem_singleton.mp hz₁).symm.trans (List.mem_singleton.mp hz₂)
          exact hjne (congrArg Subtype.val (hψ_inj heq)))
  have hL_ch : L.IsChain G.Adj := cgc_isChain_flatMap (fun b _ => hexp_ne b) (fun b _ => hexp_ch b) (by
    intro i hi
    have hstep : G'.Adj (L'[i]'(by omega)) (L'[i + 1]'hi) := List.isChain_iff_getElem.mp hL'ch i hi
    cases h1 : L'[i]'(by omega) with
    | inl u =>
      cases h2 : L'[i + 1]'hi with
      | inl v =>
        rw [h1, h2] at hstep; exact hstep
      | inr j =>
        have hpos_eq : pos j = i + 1 := (List.Nodup.getElem_inj_iff hL'nd).mp ((hpos_get j).trans h2.symm)
        have hpred_eq : predOpt j = some u.1 := by
          dsimp only [predOpt]
          have hpos0 : 0 < pos j := by omega
          simp only [hpos0, ↓reduceDIte]
          have hidx : L'[pos j - 1]'(by omega) = Sum.inl u := by
            rw [← h1]; congr 1; omega
          rw [hidx]
        dsimp only [expand]
        split_ifs with hj0
        · subst hj0; exact hM₀_pred u.1 hpred_eq
        · exact (Finset.mem_filter.mp (hψ_mem ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩)).2.1 u.1 hpred_eq
    | inr j =>
      cases h2 : L'[i + 1]'hi with
      | inr _ => rw [h1, h2] at hstep; exact hstep.elim
      | inl v =>
        have hpos_eq : pos j = i := (List.Nodup.getElem_inj_iff hL'nd).mp ((hpos_get j).trans h1.symm)
        have hsucc_eq : succOpt j = some v.1 := by
          dsimp only [succOpt]
          have hlt : pos j + 1 < L'.length := by omega
          simp only [hlt, ↓reduceDIte]
          have hidx : L'[pos j + 1]'hlt = Sum.inl v := by
            rw [← h2]; congr 1; omega
          rw [hidx]
        dsimp only [expand]
        split_ifs with hj0
        · subst hj0; exact hM₀_succ v.1 hsucc_eq
        · exact (Finset.mem_filter.mp (hψ_mem ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩)).2.2 v.1 hsucc_eq)
  refine hasHamiltonianPath_of_chain L hL_nd hL_ch (fun v => ?_)
  by_cases hvD : v ∈ D
  · rcases Finset.mem_insert.mp hvD with rfl | hvW
    · refine List.mem_flatMap.mpr ⟨Sum.inr j₀, hL'cov _, ?_⟩
      simp [expand, hM₀_mem]
    · by_cases hv_img : v ∈ Finset.univ.image ψ
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv_img
        have hj0 : j.1 ≠ j₀ := (Finset.mem_erase.mp j.2).1
        refine List.mem_flatMap.mpr ⟨Sum.inr j.1, hL'cov _, ?_⟩
        simp only [expand, hj0, ↓reduceDIte, List.mem_singleton]
      · have hv_rem : v ∈ Wrem := Finset.mem_sdiff.mpr ⟨hvW, hv_img⟩
        rw [hWrem_eq, Finset.mem_insert, Finset.mem_singleton] at hv_rem
        refine List.mem_flatMap.mpr ⟨Sum.inr j₀, hL'cov _, ?_⟩
        simp only [expand, ↓reduceDIte, hM₀_mem]
        rcases hv_rem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
  · exact List.mem_flatMap.mpr ⟨Sum.inl ⟨v, hvD⟩, hL'cov _, List.mem_singleton.mpr rfl⟩

/-- **Theorem B5 (`chordal_min_cut_star_replacement` — Reduction `R3_MULTI`)**:
Replacing a twin-free pendant star `K_{1, r}` (`r ≥ 3`) attached to a minimum clique cut `|K| = κ`
with `r - 1` fresh universal simplicial leaves produces a strictly smaller connected chordal graph
`G'` with `κ(G) ≤ κ(G')`, `tree(G') ≤ tree(G)`, and `HasHamiltonianPath G' → HasHamiltonianPath G`. -/
theorem chordal_min_cut_star_replacement
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (_hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (hKmin : K.card = vertexConnectivity G)
    (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
    (v₀ : α) (W : Finset α) (hW3 : 3 ≤ W.card)
    (hv₀W : v₀ ∉ W)
    (hD_eq : ∀ v, v ∈ insert v₀ W ↔
      ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
    (_hv₀K : ∀ x ∈ K, G.Adj x v₀)
    (hWind : G.IsIndepSet (W : Set α))
    (hWv₀ : ∀ w ∈ W, G.Adj w v₀)
    (hno_twin : open scoped Classical in
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → K.filter (G.Adj w₁) ≠ K.filter (G.Adj w₂)) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β) (G' : SimpleGraph β),
      Fintype.card β < Fintype.card α ∧
      IsChordal G' ∧ G'.Connected ∧
      vertexConnectivity G ≤ vertexConnectivity G' ∧
      largestInducedTreeSize G' ≤ largestInducedTreeSize G ∧
      (HasHamiltonianPath G' → HasHamiltonianPath G) := by
  classical
  obtain ⟨hnt, hlt, hch', hconn', hκ', htree', hlift⟩ :=
    cgc_starReplaceGraph_props G hch hconn K hKclq hKmin hsep c v₀ W hW3 hv₀W hD_eq hWind hWv₀ hno_twin
  exact ⟨_, inferInstance, inferInstance, hnt, starReplaceGraph G K v₀ W,
    hlt, hch', hconn', hκ', htree', hlift⟩

end SuiteB_Reductions

/-! ### Section 4 (Suite C): Hall SDR Path-Cover Interleaving on a Clique Separator -/

section SuiteC_PathCoverHall

/-- Endpoint neighborhood in clique `K` for the `2 * p - 2` internal transition slots of a
`p`-path cover `Q : Fin p → List α` of `G - K`:
- even slot `2 * i` (`0 ≤ i < p - 1`) is `N_K((Q i).getLast)`,
- odd slot `2 * i + 1` (`0 ≤ i < p - 1`) is `N_K((Q (i + 1)).head)`. -/
noncomputable def pathCoverEndNbhd {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K : Finset α)
    {p : ℕ} (Q : Fin p → List α) (hQ_ne : ∀ i : Fin p, Q i ≠ [])
    (t : Fin (2 * p - 2)) : Finset α :=
  open scoped Classical in
  if t.1 % 2 = 0 then
    K.filter (G.Adj ((Q ⟨t.1 / 2, by omega⟩).getLast (hQ_ne _)))
  else
    K.filter (G.Adj ((Q ⟨t.1 / 2 + 1, by omega⟩).head (hQ_ne _)))

/-- **Theorem C1 (`clique_hall_pathCover_traceable`)**:
If `K` is a clique in `G` and `G - K` is partitioned into `p ≥ 1` vertex-disjoint `G.Adj`-chains
`Q 0, ..., Q (p - 1)` whose `2 * p - 2` internal transition endpoint neighborhoods in `K` admit an
injective System of Distinct Representatives (SDR) into `K` (plus an attachment edge from
`(Q 0).getLast` to `K` in the degenerate case `p = 1 ∧ K.Nonempty`), then `HasHamiltonianPath G`. -/
theorem clique_hall_pathCover_traceable
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (p : ℕ) (hp : 1 ≤ p)
    (Q : Fin p → List α)
    (hQ_ne : ∀ i : Fin p, Q i ≠ [])
    (hQ_nd : ∀ i : Fin p, (Q i).Nodup)
    (hQ_ch : ∀ i : Fin p, (Q i).IsChain G.Adj)
    (hQ_disj_K : ∀ i : Fin p, ∀ v ∈ Q i, v ∉ K)
    (hQ_pair_disj : ∀ i j : Fin p, i ≠ j → ∀ v, v ∈ Q i → v ∉ Q j)
    (hQ_cov : ∀ v : α, v ∉ K → ∃ i : Fin p, v ∈ Q i)
    (hp1 : p = 1 → K.Nonempty → ∃ x ∈ K, G.Adj ((Q ⟨0, by omega⟩).getLast (hQ_ne _)) x)
    (hsdr : ∃ f : Fin (2 * p - 2) → α, Function.Injective f ∧
      ∀ t : Fin (2 * p - 2), f t ∈ pathCoverEndNbhd G K Q hQ_ne t) :
    HasHamiltonianPath G := by
  classical
  have hneα : Nonempty α := ⟨(Q ⟨0, by omega⟩).head (hQ_ne _)⟩
  by_cases hp_eq1 : p = 1
  · -- Degenerate case `p = 1`: chain `Q 0` with `K` (if `K` is nonempty).
    by_cases hK0 : K = ∅
    · refine hasHamiltonianPath_of_chain (Q ⟨0, by omega⟩) (hQ_nd _) (hQ_ch _) (fun v => ?_)
      obtain ⟨i, hi⟩ := hQ_cov v (by simp [hK0])
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact hi0 ▸ hi
    · obtain ⟨x, hxK, hbx⟩ := hp1 hp_eq1 (Finset.nonempty_iff_ne_empty.mpr hK0)
      let Krest := (K.erase x).toList
      obtain ⟨hKr_nd, hKr_ch⟩ := cgc_clique_toList_chain (K.erase x) (hKclq.subset (Finset.erase_subset x K))
      let Kchain : List α := x :: Krest
      have hKchain_nd : Kchain.Nodup := List.nodup_cons.mpr
        ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, hKr_nd⟩
      have hKchain_ch : Kchain.IsChain G.Adj := by
        cases hEq : Krest with
        | nil => dsimp only [Kchain]; rw [hEq]; exact List.isChain_singleton x
        | cons y ys =>
          dsimp only [Kchain]; rw [hEq, List.isChain_cons_cons]
          have hy : y ∈ K.erase x := Finset.mem_toList.mp (by change y ∈ Krest; rw [hEq]; exact List.mem_cons_self ..)
          exact ⟨hKclq hxK (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm, hEq ▸ hKr_ch⟩
      let L : List α := Q ⟨0, by omega⟩ ++ Kchain
      have hL_nd : L.Nodup := List.nodup_append.mpr ⟨hQ_nd _, hKchain_nd, fun a ha b hb heq => by
        subst heq
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hQ_disj_K _ a ha hxK
        · exact hQ_disj_K _ a ha (Finset.mem_of_mem_erase (Finset.mem_toList.mp hb'))⟩
      have hL_ch : L.IsChain G.Adj := cgc_isChain_append (hQ_ch _) hKchain_ch (fun _ _ => hbx)
      refine hasHamiltonianPath_of_chain L hL_nd hL_ch (fun v => ?_)
      rw [List.mem_append]
      by_cases hvK : v ∈ K
      · right
        by_cases hvx : v = x
        · subst hvx; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hvx, hvK⟩))
      · left
        obtain ⟨i, hi⟩ := hQ_cov v hvK
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        exact hi0 ▸ hi
  · -- Main case `p ≥ 2`: interleave `Q 0, ..., Q (p - 1)` using the SDR `f : Fin (2 * p - 2) ↪ K`.
    have hp2 : 2 ≤ p := by omega
    obtain ⟨f, hf_inj, hf_mem⟩ := hsdr
    have hf_K : ∀ t : Fin (2 * p - 2), f t ∈ K := by
      intro t
      have ht := hf_mem t
      unfold pathCoverEndNbhd at ht
      split_ifs at ht <;> exact (Finset.mem_filter.mp ht).1
    have hf_even : ∀ (i : ℕ) (hi : i + 1 < p),
        G.Adj ((Q ⟨i, by omega⟩).getLast (hQ_ne _)) (f ⟨2 * i, by omega⟩) := by
      intro i hi
      have ht := hf_mem ⟨2 * i, by omega⟩
      unfold pathCoverEndNbhd at ht
      have hev : (2 * i) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte] at ht
      have h1 := (Finset.mem_filter.mp ht).2
      have hdiv : (⟨(2 * i) / 2, by omega⟩ : Fin p) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      convert h1 using 2
      exact congrArg Q hdiv.symm
    have hf_odd : ∀ (i : ℕ) (hi : i + 1 < p),
        G.Adj (f ⟨2 * i + 1, by omega⟩) ((Q ⟨i + 1, by omega⟩).head (hQ_ne _)) := by
      intro i hi
      have ht := hf_mem ⟨2 * i + 1, by omega⟩
      unfold pathCoverEndNbhd at ht
      have hodd : ¬ (2 * i + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte] at ht
      have h1 := (Finset.mem_filter.mp ht).2
      have hdiv : (⟨(2 * i + 1) / 2 + 1, by omega⟩ : Fin p) = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      refine (?_ : G.Adj ((Q ⟨i + 1, by omega⟩).head (hQ_ne _)) (f ⟨2 * i + 1, by omega⟩)).symm
      convert h1 using 2
      exact congrArg Q hdiv.symm
    let Kused : Finset α := Finset.univ.image f
    let Krem : List α := (K \ Kused).toList
    obtain ⟨hKrem_nd, hKrem_ch⟩ := cgc_clique_toList_chain (K \ Kused) (hKclq.subset Finset.sdiff_subset)
    have hKrem_mem : ∀ v, v ∈ Krem ↔ v ∈ K ∧ ∀ t : Fin (2 * p - 2), f t ≠ v := by
      intro v
      simp only [Krem, Finset.mem_toList, Finset.mem_sdiff, Kused, Finset.mem_image, Finset.mem_univ,
        true_and, not_exists]
    -- Piece `i` for each `i : Fin p`:
    -- `i = 0`: `Q 0 ++ f 0 :: Krem`,
    -- `0 < i < p - 1`: `f (2i - 1) :: (Q i ++ [f (2i)])`,
    -- `i = p - 1`: `f (2i - 1) :: Q i`.
    let piece (i : Fin p) : List α :=
      if h0 : i.1 = 0 then
        Q i ++ (f ⟨0, by omega⟩ :: Krem)
      else if hlast : i.1 + 1 = p then
        f ⟨2 * i.1 - 1, by omega⟩ :: Q i
      else
        f ⟨2 * i.1 - 1, by omega⟩ :: (Q i ++ [f ⟨2 * i.1, by omega⟩])
    have hpiece_ne : ∀ i : Fin p, piece i ≠ [] := by
      intro i; dsimp only [piece]
      split_ifs
      · exact List.append_ne_nil_of_left_ne_nil (hQ_ne i) _
      · exact List.cons_ne_nil _ _
      · exact List.cons_ne_nil _ _
    have hpiece_mem : ∀ (i : Fin p) (v : α), v ∈ piece i →
        v ∈ Q i ∨
        (i.1 = 0 ∧ v ∈ Krem) ∨
        (∃ t : Fin (2 * p - 2), (t.1 + 1) / 2 = i.1 ∧ f t = v) := by
      intro i v hv
      dsimp only [piece] at hv
      split_ifs at hv with h0 hlast
      · rcases List.mem_append.mp hv with hvQ | hvRest
        · exact Or.inl hvQ
        · rcases List.mem_cons.mp hvRest with rfl | hvKr
          · exact Or.inr (Or.inr ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩)
          · exact Or.inr (Or.inl ⟨h0, hvKr⟩)
      · rcases List.mem_cons.mp hv with rfl | hvQ
        · exact Or.inr (Or.inr ⟨⟨2 * i.1 - 1, by omega⟩, by dsimp; omega, rfl⟩)
        · exact Or.inl hvQ
      · rcases List.mem_cons.mp hv with rfl | hvRest
        · exact Or.inr (Or.inr ⟨⟨2 * i.1 - 1, by omega⟩, by dsimp; omega, rfl⟩)
        · rcases List.mem_append.mp hvRest with hvQ | hvf
          · exact Or.inl hvQ
          · rw [List.mem_singleton.mp hvf]
            exact Or.inr (Or.inr ⟨⟨2 * i.1, by omega⟩, by dsimp; omega, rfl⟩)
    have hpiece_nd : ∀ i : Fin p, (piece i).Nodup := by
      intro i; dsimp only [piece]
      split_ifs with h0 hlast
      · refine List.nodup_append.mpr ⟨hQ_nd i,
          List.nodup_cons.mpr ⟨fun h => ((hKrem_mem _).mp h).2 ⟨0, by omega⟩ rfl, hKrem_nd⟩,
          fun a ha b hb heq => ?_⟩
        subst heq
        rcases List.mem_cons.mp hb with rfl | hKr
        · exact hQ_disj_K i _ ha (hf_K _)
        · exact hQ_disj_K i a ha ((hKrem_mem a).mp hKr).1
      · exact List.nodup_cons.mpr ⟨fun h => hQ_disj_K i _ h (hf_K _), hQ_nd i⟩
      · refine List.nodup_cons.mpr ⟨fun h => ?_,
          List.nodup_append.mpr ⟨hQ_nd i, List.nodup_singleton _, fun a ha b hb heq => by
            rw [List.mem_singleton.mp hb] at heq
            exact hQ_disj_K i a ha (heq ▸ hf_K _)⟩⟩
        rcases List.mem_append.mp h with hQ | hsing
        · exact hQ_disj_K i _ hQ (hf_K _)
        · have heq := hf_inj (List.mem_singleton.mp hsing)
          have hval := congrArg Fin.val heq
          dsimp at hval; omega
    have hpiece_ch : ∀ i : Fin p, (piece i).IsChain G.Adj := by
      intro i; dsimp only [piece]
      split_ifs with h0 hlast
      · have hf0_Kr : (f ⟨0, by omega⟩ :: Krem).IsChain G.Adj := by
          cases hEq : Krem with
          | nil => exact List.isChain_singleton _
          | cons y ys =>
            rw [List.isChain_cons_cons]
            have hy : y ∈ Krem := by rw [hEq]; exact List.mem_cons_self ..
            exact ⟨hKclq (hf_K _) ((hKrem_mem y).mp hy).1 (((hKrem_mem y).mp hy).2 _), hEq ▸ hKrem_ch⟩
        refine cgc_isChain_append (hQ_ch i) hf0_Kr (fun _ _ => ?_)
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        simpa [hi0] using hf_even 0 (by omega)
      · cases hQeq : Q i with
        | nil => exact (hQ_ne i hQeq).elim
        | cons a rest =>
          rw [List.isChain_cons_cons]
          refine ⟨?_, hQeq ▸ hQ_ch i⟩
          have ha : a = (Q i).head (hQ_ne i) := by simp [hQeq]
          rw [ha]
          have hodd := hf_odd (i.1 - 1) (by omega)
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
          have ht_eq : (⟨2 * (i.1 - 1) + 1, by omega⟩ : Fin (2 * p - 2)) = ⟨2 * i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hi_eq, ht_eq] at hodd
      · have hQtail_ch : (Q i ++ [f ⟨2 * i.1, by omega⟩]).IsChain G.Adj :=
          cgc_isChain_append (hQ_ch i) (List.isChain_singleton _) (fun _ _ => by
            simpa using hf_even i.1 (by omega))
        cases hQeq : Q i with
        | nil => exact (hQ_ne i hQeq).elim
        | cons a rest =>
          rw [List.cons_append, List.isChain_cons_cons]
          refine ⟨?_, by simpa [hQeq] using hQtail_ch⟩
          have ha : a = (Q i).head (hQ_ne i) := by simp [hQeq]
          rw [ha]
          have hodd := hf_odd (i.1 - 1) (by omega)
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
          have ht_eq : (⟨2 * (i.1 - 1) + 1, by omega⟩ : Fin (2 * p - 2)) = ⟨2 * i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hi_eq, ht_eq] at hodd
    let L : List α := (List.finRange p).flatMap piece
    have hL_nd : L.Nodup := cgc_nodup_flatMap (List.nodup_finRange p) (fun i _ => hpiece_nd i) (by
      intro i _ j _ hij v hvi hvj
      rcases hpiece_mem i v hvi with hQi | ⟨hi0, hKr⟩ | ⟨t₁, ht₁, hft₁⟩ <;>
      rcases hpiece_mem j v hvj with hQj | ⟨hj0, hKr2⟩ | ⟨t₂, ht₂, hft₂⟩
      · exact hQ_pair_disj i j hij v hQi hQj
      · exact hQ_disj_K i v hQi ((hKrem_mem v).mp hKr2).1
      · exact hQ_disj_K i v hQi (hft₂ ▸ hf_K t₂)
      · exact hQ_disj_K j v hQj ((hKrem_mem v).mp hKr).1
      · exact hij (Fin.ext (hi0.trans hj0.symm))
      · exact ((hKrem_mem v).mp hKr).2 t₂ hft₂
      · exact hQ_disj_K j v hQj (hft₁ ▸ hf_K t₁)
      · exact ((hKrem_mem v).mp hKr2).2 t₁ hft₁
      · have ht_eq : t₁ = t₂ := hf_inj (hft₁.trans hft₂.symm)
        exact hij (Fin.ext (ht₁.symm.trans (ht_eq ▸ ht₂))))
    have hL_ch : L.IsChain G.Adj := cgc_isChain_flatMap (fun i _ => hpiece_ne i) (fun i _ => hpiece_ch i) (by
      intro k hk
      simp only [List.length_finRange] at hk
      have hget0 : (List.finRange p)[k]'(by simp; omega) = ⟨k, by omega⟩ := by simp
      have hget1 : (List.finRange p)[k + 1]'(by simp; omega) = ⟨k + 1, hk⟩ := by simp
      simp only [hget0, hget1]
      -- Head of `piece ⟨k + 1, hk⟩` is always `f ⟨2 * k + 1, _⟩`.
      have hhead1 : (piece ⟨k + 1, hk⟩).head (hpiece_ne _) = f ⟨2 * k + 1, by omega⟩ := by
        dsimp only [piece]
        have hne0 : ¬ (k + 1 = 0) := by omega
        simp only [hne0, ↓reduceDIte]
        split_ifs
        · simp only [List.head_cons]; congr 1
        · simp only [List.head_cons]; congr 1
      rw [hhead1]
      -- Last element of `piece ⟨k, _⟩` is either in `Krem` or equals `f ⟨2 * k, _⟩`, both in `K` and `≠ f ⟨2 * k + 1, _⟩`!
      by_cases hk0 : k = 0
      · subst hk0
        have hgl0 : (piece ⟨0, by omega⟩).getLast (hpiece_ne _) =
            (f ⟨0, by omega⟩ :: Krem).getLast (List.cons_ne_nil _ _) := by
          dsimp only [piece]; simp only [↓reduceDIte]
          exact List.getLast_append_right (List.cons_ne_nil _ _)
        rw [hgl0]
        by_cases hKr0 : Krem = []
        · simp only [hKr0, List.getLast_singleton]
          refine hKclq (hf_K _) (hf_K _) (fun heq => ?_)
          have := congrArg Fin.val (hf_inj heq); simp at this
        · rw [List.getLast_cons hKr0]
          have hmem := (hKrem_mem _).mp (List.getLast_mem hKr0)
          exact hKclq hmem.1 (hf_K _) (fun heq => hmem.2 _ heq.symm)
      · have hglk : (piece ⟨k, by omega⟩).getLast (hpiece_ne _) = f ⟨2 * k, by omega⟩ := by
          dsimp only [piece]
          have hnotlast : ¬ (k + 1 = p) := by omega
          simp only [hk0, hnotlast, ↓reduceDIte]
          rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
            List.getLast_append_right (List.cons_ne_nil _ _), List.getLast_singleton]
        rw [hglk]
        refine hKclq (hf_K _) (hf_K _) (fun heq => ?_)
        have := congrArg Fin.val (hf_inj heq); dsimp at this; omega)
    refine hasHamiltonianPath_of_chain L hL_nd hL_ch (fun v => ?_)
    by_cases hvK : v ∈ K
    · by_cases hv_used : v ∈ Kused
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv_used
        let i : Fin p := ⟨(t.1 + 1) / 2, by omega⟩
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
        dsimp only [piece]
        split_ifs with h0 hlast
        · have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by dsimp [i] at h0; change t.1 = 0; omega)
          rw [ht0]; exact List.mem_append_right _ (List.mem_cons_self ..)
        · have ht_eq : t = ⟨2 * i.1 - 1, by omega⟩ := Fin.ext (by have := t.2; dsimp [i] at hlast ⊢; omega)
          rw [ht_eq]; exact List.mem_cons_self ..
        · by_cases hodd : t.1 % 2 = 1
          · have ht_eq : t = ⟨2 * i.1 - 1, by omega⟩ := Fin.ext (by dsimp [i] at h0 ⊢; omega)
            rw [ht_eq]; exact List.mem_cons_self ..
          · have ht_eq : t = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            rw [ht_eq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
      · refine List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
        dsimp only [piece]; simp only [↓reduceDIte]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hvK, hv_used⟩)))
    · obtain ⟨i, hvi⟩ := hQ_cov v hvK
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      dsimp only [piece]
      split_ifs
      · exact List.mem_append_left _ hvi
      · exact List.mem_cons_of_mem _ hvi
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hvi)

/-- **Corollary C1b (`clique_hall_pathCover_traceable_of_hall`)**:
Hall's Marriage Theorem corollary for `clique_hall_pathCover_traceable`: whenever the `2 * p - 2`
endpoint neighborhoods in clique `K` satisfy Hall's condition `∀ s, |s| ≤ |⋃_{t ∈ s} N_K(t)|`,
`G` has a Hamiltonian path! -/
theorem clique_hall_pathCover_traceable_of_hall
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (p : ℕ) (hp : 1 ≤ p)
    (Q : Fin p → List α)
    (hQ_ne : ∀ i : Fin p, Q i ≠ [])
    (hQ_nd : ∀ i : Fin p, (Q i).Nodup)
    (hQ_ch : ∀ i : Fin p, (Q i).IsChain G.Adj)
    (hQ_disj_K : ∀ i : Fin p, ∀ v ∈ Q i, v ∉ K)
    (hQ_pair_disj : ∀ i j : Fin p, i ≠ j → ∀ v, v ∈ Q i → v ∉ Q j)
    (hQ_cov : ∀ v : α, v ∉ K → ∃ i : Fin p, v ∈ Q i)
    (hp1 : p = 1 → K.Nonempty → ∃ x ∈ K, G.Adj ((Q ⟨0, by omega⟩).getLast (hQ_ne _)) x)
    (hHall : ∀ s : Finset (Fin (2 * p - 2)),
      s.card ≤ (s.biUnion (pathCoverEndNbhd G K Q hQ_ne)).card) :
    HasHamiltonianPath G :=
  clique_hall_pathCover_traceable G K hKclq p hp Q hQ_ne hQ_nd hQ_ch hQ_disj_K hQ_pair_disj
    hQ_cov hp1 ((Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp hHall)

/-- **Corollary C1c (`clique_hall_pathCover_traceable_of_deg_ge`)**:
Immediate degree corollary of `clique_hall_pathCover_traceable_of_hall`: whenever every internal
transition endpoint of the `p`-path cover of `G - K` has at least `2 * p - 2` neighbors in clique
`K` (e.g. `Double-K14-Split` and `Triple-K14-Split`), `G` has a Hamiltonian path! -/
theorem clique_hall_pathCover_traceable_of_deg_ge
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (K : Finset α) (hKclq : G.IsClique (K : Set α))
    (p : ℕ) (hp : 1 ≤ p)
    (Q : Fin p → List α)
    (hQ_ne : ∀ i : Fin p, Q i ≠ [])
    (hQ_nd : ∀ i : Fin p, (Q i).Nodup)
    (hQ_ch : ∀ i : Fin p, (Q i).IsChain G.Adj)
    (hQ_disj_K : ∀ i : Fin p, ∀ v ∈ Q i, v ∉ K)
    (hQ_pair_disj : ∀ i j : Fin p, i ≠ j → ∀ v, v ∈ Q i → v ∉ Q j)
    (hQ_cov : ∀ v : α, v ∉ K → ∃ i : Fin p, v ∈ Q i)
    (hp1 : p = 1 → K.Nonempty → ∃ x ∈ K, G.Adj ((Q ⟨0, by omega⟩).getLast (hQ_ne _)) x)
    (hdeg : ∀ t : Fin (2 * p - 2), 2 * p - 2 ≤ (pathCoverEndNbhd G K Q hQ_ne t).card) :
    HasHamiltonianPath G := by
  refine clique_hall_pathCover_traceable_of_hall G K hKclq p hp Q hQ_ne hQ_nd hQ_ch
    hQ_disj_K hQ_pair_disj hQ_cov hp1 (fun s => ?_)
  by_cases hs : s.Nonempty
  · obtain ⟨t, ht⟩ := hs
    calc s.card ≤ Fintype.card (Fin (2 * p - 2)) := Finset.card_le_univ s
      _ = 2 * p - 2 := Fintype.card_fin _
      _ ≤ (pathCoverEndNbhd G K Q hQ_ne t).card := hdeg t
      _ ≤ (s.biUnion (pathCoverEndNbhd G K Q hQ_ne)).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem _ ht)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

end SuiteC_PathCoverHall

/-! ### Section 5 (Suite B, Master Closure): Inductively Contractible General Chordal Closure -/

section MasterClosure

/-- Inductive closure `ChordalContractible G` combining all Stage 5 base classes (`κ ≤ 3`,
`|V| ≤ 2κ + 6`, `α ≤ κ + 2`, universal vertex, chordal clique-star, interval graph, tree
clique-blowup), Suite A (`2 * |S| ≤ 3 * κ` scattering-1 cut), Suite C (`clique_hall_pathCover`),
and the recursive general-chordal reductions `R1` (twin-simplicial collapse), `R2`
(clique-supported vertex deletion), `R3_SUPER` (universal component contraction), and
`R3_MULTI` (min-cut pendant-star replacement). -/
inductive ChordalContractible.{u} :
    ∀ {α : Type u} [Fintype α] [DecidableEq α], SimpleGraph α → Prop
  | base_kappa_le_three {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (h : vertexConnectivity G ≤ 3) : ChordalContractible G
  | base_card_le_2k6 {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (h : Fintype.card α ≤ 2 * vertexConnectivity G + 6) : ChordalContractible G
  | base_alpha_le_k2 {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (h : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 2) :
      ChordalContractible G
  | base_universal {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (h : ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v) : ChordalContractible G
  | base_cliqueStar {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (K : Finset α) (hKclq : G.IsClique (K : Set α))
      (hcomp_clq : ∀ u v : ↥((K : Set α)ᶜ),
        (G.induce ((K : Set α)ᶜ)).Reachable u v → u ≠ v → G.Adj u.1 v.1) :
      ChordalContractible G
  | base_interval {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (l r : α → ℤ) (hrep : IsIntervalRep G l r) : ChordalContractible G
  | base_treeBlowup {α β : Type u} [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β] [Nontrivial β] (G : SimpleGraph α)
      (T : SimpleGraph β) (hT : T.IsTree) (w : β → ℕ) (hw : ∀ v, 1 ≤ w v)
      (hiso : Nonempty (G ≃g cliqueBlowup T w)) : ChordalContractible G
  | base_scattering_le_3k_div_2 {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (S : Finset α) (hSne : S.Nonempty)
      (hSle : 2 * S.card ≤ 3 * vertexConnectivity G)
      (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
      ChordalContractible G
  | base_clique_hall_pathCover {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (K : Finset α) (hKclq : G.IsClique (K : Set α))
      (p : ℕ) (hp : 1 ≤ p) (Q : Fin p → List α)
      (hQ_ne : ∀ i : Fin p, Q i ≠ [])
      (hQ_nd : ∀ i : Fin p, (Q i).Nodup)
      (hQ_ch : ∀ i : Fin p, (Q i).IsChain G.Adj)
      (hQ_disj_K : ∀ i : Fin p, ∀ v ∈ Q i, v ∉ K)
      (hQ_pair_disj : ∀ i j : Fin p, i ≠ j → ∀ v, v ∈ Q i → v ∉ Q j)
      (hQ_cov : ∀ v : α, v ∉ K → ∃ i : Fin p, v ∈ Q i)
      (hp1 : p = 1 → K.Nonempty → ∃ x ∈ K, G.Adj ((Q ⟨0, by omega⟩).getLast (hQ_ne _)) x)
      (hsdr : ∃ f : Fin (2 * p - 2) → α, Function.Injective f ∧
        ∀ t : Fin (2 * p - 2), f t ∈ pathCoverEndNbhd G K Q hQ_ne t) :
      ChordalContractible G
  | step_R1_twin {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (hnot_clq : vertexConnectivity G ≤ Fintype.card α - 2)
      (w₁ w₂ : α) (hne : w₁ ≠ w₂) (hadj : G.Adj w₁ w₂)
      (hsimp₁ : IsSimplicial G w₁) (hsimp₂ : IsSimplicial G w₂)
      (hsub : ChordalContractible (G.induce ({w₁}ᶜ : Set α))) :
      ChordalContractible G
  | step_R2_clique_supported {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (B : Finset α) (hBclq : G.IsClique (B : Set α))
      (c w : α) (hcB : c ∈ B) (hwB : w ∉ B)
      (hcw : G.Adj c w) (hw_sub : ∀ z : α, G.Adj w z → z ∈ B)
      (hcard3 : 3 ≤ Fintype.card α)
      (hconn' : (G.induce ({c}ᶜ : Set α)).Connected)
      (hκ' : vertexConnectivity G ≤ vertexConnectivity (G.induce ({c}ᶜ : Set α)))
      (hsub : ChordalContractible (G.induce ({c}ᶜ : Set α))) :
      ChordalContractible G
  | step_R3_super {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (K : Finset α) (hKclq : G.IsClique (K : Set α))
      (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
      (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
      (D : Finset α)
      (hD_eq : ∀ v, v ∈ D ↔ ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
      (hD2 : 2 ≤ D.card)
      (K_D : Finset α)
      (hKD_eq : open scoped Classical in K_D = K.filter (fun x => ∃ u ∈ D, G.Adj x u))
      (c₀ : α) (hc₀D : c₀ ∈ D) (hc₀_full : ∀ x ∈ K_D, G.Adj x c₀)
      (hpass : HasUniversalPass G K_D D)
      (hsub : ChordalContractible (G.induce {v : α | v ∉ D ∨ v = c₀})) :
      ChordalContractible G
  | step_R3_multi {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (K : Finset α) (hKclq : G.IsClique (K : Set α))
      (hKmin : K.card = vertexConnectivity G)
      (hsep : 2 ≤ Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
      (c : (G.induce ((K : Set α)ᶜ)).ConnectedComponent)
      (v₀ : α) (W : Finset α) (hW3 : 3 ≤ W.card) (hv₀W : v₀ ∉ W)
      (hD_eq : ∀ v, v ∈ insert v₀ W ↔
        ∃ hv : v ∉ K, (G.induce ((K : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c)
      (hWind : G.IsIndepSet (W : Set α))
      (hWv₀ : ∀ w ∈ W, G.Adj w v₀)
      (hno_twin : open scoped Classical in
        ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → K.filter (G.Adj w₁) ≠ K.filter (G.Adj w₂))
      (hsub : ChordalContractible (starReplaceGraph G K v₀ W)) :
      ChordalContractible G

private lemma cgc_nontrivial_of_one_le_kappa {β : Type*} [Fintype β] {G : SimpleGraph β}
    (h1 : 1 ≤ vertexConnectivity G) : Nontrivial β := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  by_contra hle
  have h0 : vertexConnectivity G = 0 := by simp [vertexConnectivity, not_lt.mp hle]
  omega

/-- **Theorem B6 (`chordal_inductively_contractible_wow199_complete`)**:
Every finite connected nontrivial chordal WOWII #199 graph (`largestInducedTreeSize G - 2 ≤ κ(G)`)
lying in the inductive reduction closure `ChordalContractible G` has a Hamiltonian path across all
`κ(G) ≥ 1`! -/
theorem chordal_inductively_contractible_wow199_complete
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hch : IsChordal G) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcontract : ChordalContractible G) :
    HasHamiltonianPath G := by
  have hmain : ∀ {γ : Type u} [Fintype γ] [DecidableEq γ] (H : SimpleGraph γ),
      ChordalContractible H → Nontrivial γ → IsChordal H → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H := by
    intro γ _ _ H hc
    induction hc with
    | base_kappa_le_three G h =>
      intro hnt _ hconn hκ
      exact cgc_wow199_of_kappa_le_three G hconn hκ h
    | base_card_le_2k6 G h =>
      intro hnt _ hconn hκ
      exact wow199_traceable_of_card_le_two_kappa_add_six G hconn hκ h
    | base_alpha_le_k2 G h =>
      intro hnt _ hconn hκ
      by_cases h1 : vertexConnectivity G ≤ 1
      · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
      · exact wow199_traceable_of_alpha_le_kappa_add_two G (by omega) hκ h
    | base_universal G h =>
      intro hnt _ _ hκ
      exact conjecture199_of_universal_vertex G h hκ
    | base_cliqueStar G K hKclq hcomp_clq =>
      intro hnt hch hconn hκ
      exact chordalCliqueStar_wow199_complete G hconn hκ K hKclq hcomp_clq hch
    | base_interval G l r hrep =>
      intro hnt _ hconn hκ
      exact interval_wow199_complete G hconn hκ l r hrep
    | base_treeBlowup G T hT w hw hiso =>
      intro _ _ _ hκ
      obtain ⟨e⟩ := hiso
      have hκ_b : largestInducedTreeSize (cliqueBlowup T w) - 2 ≤
          vertexConnectivity (cliqueBlowup T w) := by
        rw [← cgc_largestInducedTreeSize_eq_of_iso e, ← cgc_vertexConnectivity_eq_of_iso e]
        exact hκ
      exact cgc_hasHamiltonianPath_of_iso e (tree_cliqueBlowup_wow199_complete T hT w hw hκ_b)
    | base_scattering_le_3k_div_2 G S hSne hSle htight =>
      intro hnt hch hconn hκ
      exact chordal_scattering_one_le_3k_div_2_traceable G hch hconn hκ S hSne hSle htight
    | base_clique_hall_pathCover G K hKclq p hp Q hQ_ne hQ_nd hQ_ch hQ_disj_K hQ_pair_disj hQ_cov hp1 hsdr =>
      intro _ _ _ _
      exact clique_hall_pathCover_traceable G K hKclq p hp Q hQ_ne hQ_nd hQ_ch hQ_disj_K
        hQ_pair_disj hQ_cov hp1 hsdr
    | step_R1_twin G hnot_clq w₁ w₂ hne hadj hsimp₁ hsimp₂ _ ih =>
      intro hnt hch hconn hκ
      obtain ⟨hconn', hκ', htree', hch', hlift⟩ :=
        chordal_twin_simplicial_reduction G hconn hnot_clq hne hadj hsimp₁ hsimp₂
      have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
      have hnt' := cgc_nontrivial_of_one_le_kappa (by omega : 1 ≤ vertexConnectivity (G.induce ({w₁}ᶜ : Set _)))
      exact hlift (ih hnt' (hch' hch) hconn' (by omega))
    | step_R2_clique_supported G B hBclq c w hcB hwB hcw hw_sub hcard3 hconn' hκ' _ ih =>
      intro hnt hch hconn hκ
      have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
      have hnt' := cgc_nontrivial_of_one_le_kappa (by omega : 1 ≤ vertexConnectivity (G.induce ({c}ᶜ : Set _)))
      have htree' := largestInducedTreeSize_induce_le G ({c}ᶜ : Set _)
      exact chordal_clique_supported_vertex_deletion G B hBclq hcB hwB hcw hw_sub hcard3
        (ih hnt' (cgc_isChordal_induce hch _) hconn' (by omega))
    | step_R3_super G K hKclq hsep c D hD_eq hD2 K_D hKD_eq c₀ hc₀D hc₀_full hpass _ ih =>
      intro hnt hch hconn hκ
      obtain ⟨_, hconn', hκ', htree', hch', hlift⟩ :=
        chordal_universal_component_contraction G hconn K hKclq hsep c D hD_eq hD2 K_D hKD_eq hc₀D hc₀_full hpass
      have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
      have hnt' := cgc_nontrivial_of_one_le_kappa
        (by omega : 1 ≤ vertexConnectivity (G.induce {v | v ∉ D ∨ v = c₀}))
      exact hlift (ih hnt' (hch' hch) hconn' (by omega))
    | step_R3_multi G K hKclq hKmin hsep c v₀ W hW3 hv₀W hD_eq hWind hWv₀ hno_twin _ ih =>
      intro hnt hch hconn hκ
      obtain ⟨hnt', _, hch', hconn', hκ', htree', hlift⟩ :=
        cgc_starReplaceGraph_props G hch hconn K hKclq hKmin hsep c v₀ W hW3 hv₀W hD_eq hWind hWv₀ hno_twin
      exact hlift (ih hnt' hch' hconn' (by omega))
  exact hmain G hcontract inferInstance hch hconn hκ

end MasterClosure

end WOW199
