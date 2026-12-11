/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.WoodallHopping
public import WOW199.BigalkeJungContraction
public import WOW199.BigalkeJung
public import WOW199.ChvatalErdos
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.K3Structure
public import WOW199.K3FanCover
public import WOW199.K3Main
public import WOW199.AlphaK3Context

/-!
# Stage 6 Base: `α(G) ≤ κ(G) + 3` Reduction (Cases C, A, B1) & Shared `b(x, D) ≤ 2` Engine

This module establishes the first half of the unconditional `α(G) ≤ κ(G) + 3` closure for WOWII
#199 graphs (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, all `κ ≥ 1`), closing `κ ≤ 3`,
Case C, Case A, and Subcase B1, and exporting the shared contraction, `PathCore`, and
`b(x, D) ≤ 2` path-cover infrastructure consumed by `WOW199.AlphaK3Main` for Subcase B2:

1. **Section 0**: Shared list/chain/clique helpers and `κ ≤ 3` traceability
   (`alphaK3_k_le_3_traceable`).
2. **Section 1**: Lex-extremal cycle `(C, R)` on `H = joinK1 G` for `k ≥ 4, α(G) ≤ k + 3`,
   exact 3-way trichotomy (Case C / Case A / Case B), and clique contraction `G^* = G / R`
   (`ak3_comp_contraction`) lifting `hα`, `hscat`, `hconn_away`, and `hnc_bound`.
3. **Section 2**: Shared zero-`hα` `PathCore` engine (`all_cliques_false`, `tight_alpha_false`)
   and complete proof of **Case C** (`alpha_le_kappa_add_three_caseC`: `|X₁| = k + 1, α(R) = 2`,
   all `k ≥ 2`).
4. **Section 3**: Unified `CaseACore` engine and complete proof of **Case A**
   (`alpha_le_kappa_add_three_caseA`: `|X₁| = k + 2, α(R) = 1`, all `k ≥ 4`), reused by Subcase
   B1(b).
5. **Section 4**: Shared `b(x, D) ≤ 2` Structure Theorem (`ak3_b_le_two_path_cover`, reused in
   `WOW199.AlphaK3Main` for `s = 3`) and complete proof of **Subcase B1**
   (`alpha_le_kappa_add_three_subcaseB1`: `|X₁| = k + 1, |X| = k + 2, α(R) = 1`, all `k ≥ 4`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Shared Definitions, `κ ≤ 3` Traceability & List/Chain/Clique Helpers -/

/-- Every WOWII #199 graph with `vertexConnectivity G ≤ 3` has a Hamiltonian path. -/
lemma alphaK3_k_le_3_traceable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk3 : vertexConnectivity G ≤ 3) : HasHamiltonianPath G := by
  by_cases hk1 : vertexConnectivity G ≤ 1
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
  · by_cases hk2 : vertexConnectivity G ≤ 2
    · by_cases hclaw : IsClawFree G
      · exact clawFree_p5Free_hasHamiltonianPath G (by omega) hclaw
          (isP5Free_of_tree_le_four (by omega))
      · unfold IsClawFree at hclaw
        push Not at hclaw
        obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
        exact inducedClaw_traceable G (by omega) (by omega)
          ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
    · exact largestInducedTreeSize_le_five_traceable G (by omega) (by omega)

/-- Every `Nodup` `G`-chain covering all vertices is a Hamiltonian path. -/
lemma hasHamiltonianPath_of_chain_card {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {L : List α} (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hlen : L.length = Fintype.card α) : HasHamiltonianPath G := by
  have hcov : ∀ v : α, v ∈ L := by
    have hsub : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hnd, hlen])
    intro v; exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ v)
  exact hasHamiltonianPath_of_chain L hnd hch hcov

/-- List-chain helper: cons onto nonempty chain. -/
lemma ak3_isChain_cons_of_head {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (ha : R a (L.head hL)) (hch : L.IsChain R) :
    (a :: L).IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mpr ⟨ha, hch⟩

/-- List-chain helper: decompose cons onto nonempty chain. -/
lemma ak3_isChain_cons_head_tail {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (h : (a :: L).IsChain R) :
    R a (L.head hL) ∧ L.IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mp h

/-- List-chain helper: map preserves `IsChain` when edges map forward. -/
lemma ak3_isChain_map {β γ : Type*} {R : β → β → Prop} {Q : γ → γ → Prop}
    (f : β → γ) (hf : ∀ a b, R a b → Q (f a) (f b)) :
    ∀ {L : List β}, L.IsChain R → (L.map f).IsChain Q
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hf a b (List.isChain_cons_cons.mp h).1,
      ak3_isChain_map f hf (List.isChain_cons_cons.mp h).2⟩

/-- List-chain helper: bridge `A ++ Q ++ B`. -/
lemma ak3_isChain_bridge {β : Type*} {G : SimpleGraph β}
    {A Q B : List β} (hA : A ≠ []) (hB : B ≠ [])
    (hAch : A.IsChain G.Adj) (hBch : B.IsChain G.Adj)
    (hbridge : (A.getLast hA :: (Q ++ [B.head hB])).IsChain G.Adj) :
    (A ++ Q ++ B).IsChain G.Adj := by
  have hQB : (Q ++ B).IsChain G.Adj ∧
      G.Adj (A.getLast hA) ((Q ++ B).head (List.append_ne_nil_of_right_ne_nil Q hB)) := by
    cases Q with
    | nil =>
      simp only [List.nil_append] at hbridge ⊢
      exact ⟨hBch, (List.isChain_cons_cons.mp hbridge).1⟩
    | cons q qs =>
      simp only [List.cons_append] at hbridge ⊢
      have ⟨hAq, hqrest⟩ := List.isChain_cons_cons.mp hbridge
      have hqs_ne : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hqch : (q :: qs).IsChain G.Adj :=
        isChain_of_append_l_bj (L₁ := q :: qs) (L₂ := [B.head hB]) hqrest
      have hqB : G.Adj ((q :: qs).getLast hqs_ne) (B.head hB) :=
        adj_across_append_bj (L₁ := q :: qs) (L₂ := [B.head hB]) hqrest hqs_ne (List.cons_ne_nil _ _)
      exact ⟨isChain_append_adj_of hqch hBch (fun _ _ => hqB), hAq⟩
  rw [List.append_assoc]
  exact isChain_append_adj_of hAch hQB.1 (fun _ _ => hQB.2)

/-- Head differs from last in any `Nodup` list of length `≥ 2`. -/
lemma ak3_head_ne_getLast {β : Type*} {L : List β} (hL : L ≠ [])
    (hnd : L.Nodup) (hlen : 2 ≤ L.length) : L.head hL ≠ L.getLast hL := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b s)]
      intro heq
      exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getLast_mem (List.cons_ne_nil b s))

/-- `interleave Ts xs` is nonempty with explicit head and tail. -/
lemma ak3_interleave_ne_nil_head_last {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ []) :
    ∃ hI : interleave Ts xs ≠ [],
      (interleave Ts xs).head hI = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      (interleave Ts xs).getLast hI =
        (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) := by
  induction xs generalizing Ts with
  | nil =>
    cases Ts with
    | nil => simp at hlen
    | cons T t =>
      cases t with
      | nil =>
        have hT : T ≠ [] := hne T List.mem_cons_self
        exact ⟨hT, rfl, rfl⟩
      | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases Ts with
    | nil => simp at hlen
    | cons T Tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hT : T ≠ [] := hne T List.mem_cons_self
      obtain ⟨hIr, _, hIl⟩ := ih hlen (fun S hS => hne S (List.mem_cons_of_mem T hS))
      have hne' : interleave (T :: Tt) (x :: xt) ≠ [] := by
        simp only [interleave]
        exact List.append_ne_nil_of_left_ne_nil hT _
      refine ⟨hne', ?_, ?_⟩
      · simp only [interleave, List.head_append_of_ne_nil hT, List.getElem_cons_zero]
      · simp only [interleave, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x _),
          List.getLast_cons hIr, List.length_cons, List.getElem_cons_succ]
        exact hIl

/-- Membership characterization for `interleave Ts xs`. -/
lemma ak3_mem_interleave {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (u : β) :
    u ∈ interleave Ts xs ↔ (∃ T ∈ Ts, u ∈ T) ∨ u ∈ xs := by
  induction xs generalizing Ts with
  | nil =>
    cases Ts with
    | nil => simp at hlen
    | cons T t =>
      cases t with
      | nil => simp [interleave]
      | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases Ts with
    | nil => simp at hlen
    | cons T Tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave, List.mem_append, List.mem_cons, ih hlen]
      constructor
      · rintro (huT | rfl | (⟨S, hS, huS⟩ | huxt))
        · exact Or.inl ⟨T, Or.inl rfl, huT⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨S, Or.inr hS, huS⟩
        · exact Or.inr (Or.inr huxt)
      · rintro (⟨S, rfl | hSt, huS⟩ | (rfl | huxt))
        · exact Or.inl huS
        · exact Or.inr (Or.inr (Or.inl ⟨S, hSt, huS⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr huxt))

/-- `interleave Ts xs` reversed equals `interleave (Ts.reverse.map List.reverse) xs.reverse`. -/
lemma ak3_interleave_reverse {β : Type*}
    (Ts : List (List β)) (xs : List β) (hlen : Ts.length = xs.length + 1) :
    (interleave Ts xs).reverse = interleave (Ts.reverse.map List.reverse) xs.reverse :=
  interleave_reverse hlen

/-- Chain decomposition of `interleave Ts xs`. -/
lemma ak3_interleave_isChain_decomp {β : Type*} {R : β → β → Prop}
    {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    (hch : (interleave Ts xs).IsChain R) :
    (∀ (i : ℕ) (hi : i < Ts.length), Ts[i].IsChain R) ∧
    (∀ (i : ℕ) (hi : i < xs.length),
      R ((Ts[i]'(by omega)).getLast (hne _ (List.getElem_mem _))) xs[i] ∧
      R xs[i] ((Ts[i + 1]'(by omega)).head (hne _ (List.getElem_mem _)))) := by
  induction xs generalizing Ts with
  | nil =>
    cases Ts with
    | nil => simp at hlen
    | cons T t =>
      cases t with
      | nil =>
        refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
        have : i = 0 := by simp at hi; omega
        subst this; simpa [interleave] using hch
      | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases Ts with
    | nil => simp at hlen
    | cons T Tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave] at hch
      have hT : T ≠ [] := hne T List.mem_cons_self
      have hTch : T.IsChain R := isChain_of_append_l_bj hch
      have hxrest_ch : (x :: interleave Tt xt).IsChain R := isChain_of_append_r_bj hch
      obtain ⟨hIr, hIhead, _⟩ :=
        ak3_interleave_ne_nil_head_last hlen (fun S hS => hne S (List.mem_cons_of_mem T hS))
      have ⟨hxhead, hrest_ch⟩ := ak3_isChain_cons_head_tail hIr hxrest_ch
      have ⟨hTt_ch, hTt_adj⟩ := ih hlen (fun S hS => hne S (List.mem_cons_of_mem T hS)) hrest_ch
      have hTx : R (T.getLast hT) x := adj_across_append_bj hch hT (List.cons_ne_nil _ _)
      have hxT1 : R x (Tt[0].head (hne _ (List.mem_cons_of_mem T (List.getElem_mem _)))) := by
        rwa [← hIhead]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hTch
        | succ m => simpa using hTt_ch m (by simp at hi; omega)
      · cases i with
        | zero => exact ⟨hTx, hxT1⟩
        | succ m => exact hTt_adj m (by simp at hi; omega)

/-- Split `interleave Ts xs` at a single separator `xs[i]`. -/
lemma ak3_split_one {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {i : ℕ} (hi : i < xs.length) :
    let L := interleave (Ts.take (i + 1)) (xs.take i)
    let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
    ∃ (hL : L ≠ []) (hR : R ≠ []),
      interleave Ts xs = L ++ xs[i] :: R ∧
      L.head hL = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      L.getLast hL = (Ts[i]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[i + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      (i = 0 → L = Ts[0]'(by omega)) ∧
      (i + 1 = xs.length → R = Ts[xs.length]'(by omega)) := by
  intro L R
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hRlen : (Ts.drop (i + 1)).length = (xs.drop (i + 1)).length + 1 := by simp; omega
  have hLne_all : ∀ T ∈ Ts.take (i + 1), T ≠ [] := fun T hT => hne T (List.mem_of_mem_take hT)
  have hRne_all : ∀ T ∈ Ts.drop (i + 1), T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  obtain ⟨hL, hLh, hLl⟩ := ak3_interleave_ne_nil_head_last hLlen hLne_all
  obtain ⟨hR, hRh, hRl⟩ := ak3_interleave_ne_nil_head_last hRlen hRne_all
  refine ⟨hL, hR, interleave_split_at hlen hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.getElem_take] using hLh
  · have heq : (Ts.take (i + 1))[(xs.take i).length]'(by simp; omega) = Ts[i]'(by omega) := by
      simp only [List.getElem_take, List.length_take]; congr 1; omega
    simpa only [heq] using hLl
  · have heq : (Ts.drop (i + 1))[0]'(by omega) = Ts[i + 1]'(by omega) := by simp
    simpa only [heq] using hRh
  · have heq : (Ts.drop (i + 1))[(xs.drop (i + 1)).length]'(by simp; omega) =
        Ts[xs.length]'(by omega) := by
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    simpa only [heq] using hRl
  · intro hi0; subst hi0
    have ht1 : Ts.take 1 = [Ts[0]'(by omega)] := by
      cases Ts with
      | nil => simp at hlen
      | cons T _ => simp
    simp only [L, ht1, List.take_zero, interleave]
  · intro hilast
    have hd1 : Ts.drop (i + 1) = [Ts[xs.length]'(by omega)] := by
      have hlen1 : (Ts.drop (i + 1)).length = 1 := by simp; omega
      cases h' : Ts.drop (i + 1) with
      | nil => rw [h'] at hlen1; simp at hlen1
      | cons a t =>
        cases t with
        | nil =>
          congr 1
          have h0 : (Ts.drop (i + 1))[0]'(by omega) = a := by simp [h']
          rw [← h0, List.getElem_drop]; congr 1
        | cons _ _ => rw [h'] at hlen1; simp at hlen1
    have hdx : xs.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp only [R, hd1, hdx, interleave]

/-- Split `interleave Ts xs` at two separators `xs[a]` and `xs[b]` (`a < b`). -/
lemma ak3_split_two {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {a b : ℕ} (hab : a < b) (hb : b < xs.length) :
    ∃ (L M R : List β) (hL : L ≠ []) (hM : M ≠ []) (hR : R ≠ []),
      interleave Ts xs = L ++ xs[a] :: (M ++ xs[b] :: R) ∧
      L.head hL = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      L.getLast hL = (Ts[a]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      M.head hM = (Ts[a + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M.getLast hM = (Ts[b]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[b + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      (a = 0 → L = Ts[0]'(by omega)) ∧
      (a + 1 = b → M = Ts[b]'(by omega)) ∧
      (b + 1 = xs.length → R = Ts[xs.length]'(by omega)) := by
  obtain ⟨hL, _, hP1, hLh, hLl, _, _, hL0, _⟩ := ak3_split_one hlen hne (by omega : a < xs.length)
  let Ts1 := Ts.drop (a + 1)
  let xs1 := xs.drop (a + 1)
  have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have hb' : b - (a + 1) < xs1.length := by simp [xs1]; omega
  obtain ⟨hM, hR, hR1, hMh, hMl, hRh, hRl, hM0, hRlast⟩ := ak3_split_one h1len h1ne hb'
  have hxsb : xs1[b - (a + 1)]'hb' = xs[b]'hb := by
    simp only [xs1, List.getElem_drop]; congr 1; omega
  have hTs1_0 : Ts1[0]'(by omega) = Ts[a + 1]'(by omega) := by simp [Ts1]
  have hTs1_b : Ts1[b - (a + 1)]'(by omega) = Ts[b]'(by omega) := by
    simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTs1_b1 : Ts1[b - (a + 1) + 1]'(by omega) = Ts[b + 1]'(by omega) := by
    simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTs1_last : Ts1[xs1.length]'(by omega) = Ts[xs.length]'(by omega) := by
    simp only [Ts1, xs1, List.getElem_drop, List.length_drop]; congr 1; omega
  refine ⟨_, _, _, hL, hM, hR, ?_, hLh, hLl, ?_, ?_, ?_, ?_, hL0, ?_, ?_⟩
  · rw [hP1]; congr 2; rw [hR1, hxsb]
  · simpa only [hTs1_0] using hMh
  · simpa only [hTs1_b] using hMl
  · simpa only [hTs1_b1] using hRh
  · simpa only [hTs1_last] using hRl
  · intro hab1
    have h0 : b - (a + 1) = 0 := by omega
    simpa only [hTs1_0, hab1] using hM0 h0
  · intro hblast
    have hlast1 : b - (a + 1) + 1 = xs1.length := by simp [xs1]; omega
    simpa only [hTs1_last] using hRlast hlast1

/-- `Nodup` of concatenating four pairwise disjoint `Nodup` lists. -/
lemma ak3_nodup_append_four {β : Type*} {L1 L2 L3 L4 : List β}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (h3 : L3.Nodup) (h4 : L4.Nodup)
    (d12 : ∀ x ∈ L1, x ∉ L2) (d13 : ∀ x ∈ L1, x ∉ L3) (d14 : ∀ x ∈ L1, x ∉ L4)
    (d23 : ∀ x ∈ L2, x ∉ L3) (d24 : ∀ x ∈ L2, x ∉ L4) (d34 : ∀ x ∈ L3, x ∉ L4) :
    (L1 ++ L2 ++ L3 ++ L4).Nodup := by
  have h12 : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨h1, h2, fun a ha b hb h => d12 a ha (h ▸ hb)⟩
  have h34 : (L3 ++ L4).Nodup := List.nodup_append.mpr ⟨h3, h4, fun a ha b hb h => d34 a ha (h ▸ hb)⟩
  rw [List.append_assoc (L1 ++ L2)]
  refine List.nodup_append.mpr ⟨h12, h34, fun a ha b hb h => ?_⟩
  subst h
  rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb3 | hb4
  · exact d13 a ha1 hb3
  · exact d14 a ha1 hb4
  · exact d23 a ha2 hb3
  · exact d24 a ha2 hb4

/-- `Nodup` of concatenating three pairwise disjoint `Nodup` lists. -/
lemma ak3_nodup_append_three {β : Type*} {L1 L2 L3 : List β}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (h3 : L3.Nodup)
    (d12 : ∀ x ∈ L1, x ∉ L2) (d13 : ∀ x ∈ L1, x ∉ L3) (d23 : ∀ x ∈ L2, x ∉ L3) :
    (L1 ++ L2 ++ L3).Nodup := by
  have h12 : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨h1, h2, fun a ha b hb h => d12 a ha (h ▸ hb)⟩
  refine List.nodup_append.mpr ⟨h12, h3, fun a ha b hb h => ?_⟩
  subst h
  rcases List.mem_append.mp ha with ha1 | ha2
  · exact d13 a ha1 hb
  · exact d23 a ha2 hb

/-- In any connected induced subgraph `G[R]` (`R : Finset α`), any two vertices `u, v ∈ R` are
joined by a `Nodup` `G`-chain lying inside `R`. -/
lemma ak3_exists_chain_in_connected_set {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {R : Finset α}
    (hRconn : (G.induce (R : Set α)).Connected)
    {u v : α} (hu : u ∈ R) (hv : v ∈ R) :
    ∃ (Q : List α) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain G.Adj ∧ (∀ w ∈ Q, w ∈ R) ∧
      Q.head hQ = u ∧ Q.getLast hQ = v := by
  obtain ⟨w⟩ := hRconn ⟨u, hu⟩ ⟨v, hv⟩
  let p := w.toPath
  refine ⟨p.1.support.map Subtype.val, fun h => p.1.support_ne_nil (List.map_eq_nil_iff.mp h),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact p.2.support_nodup.map Subtype.val_injective
  · exact ak3_isChain_map Subtype.val (fun _ _ h => h) p.1.isChain_adj_support
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  · rw [List.head_map, SimpleGraph.Walk.head_support]
  · rw [List.getLast_map, SimpleGraph.Walk.getLast_support]

/-- In any graph `G`, if a nonempty subset `D ⊆ V(G) \ S` has all its neighbors inside `D ∪ S`
and `G - S` is connected while `V(G) \ (D ∪ S)` is nonempty, contradiction. -/
lemma ak3_not_connected_of_sep {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {S D : Finset α}
    (hDne : D.Nonempty) (hdisj : Disjoint D S)
    (hsep : ∀ u ∈ D, ∀ v, G.Adj u v → v ∈ D ∨ v ∈ S)
    {w : α} (hwD : w ∉ D) (hwS : w ∉ S) :
    ¬ (G.induce ((S : Set α)ᶜ)).Connected := by
  intro hconn
  obtain ⟨u, huD⟩ := hDne
  have huS : u ∉ S := Finset.disjoint_left.mp hdisj huD
  obtain ⟨p⟩ := hconn ⟨u, huS⟩ ⟨w, hwS⟩
  have hstay : ∀ {a b : ↥((S : Set α)ᶜ)}, (G.induce ((S : Set α)ᶜ)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
    intro a b q
    induction q with
    | nil => intro ha; exact ha
    | @cons x y z hxy _ ih =>
      intro hxD
      rcases hsep x.1 hxD y.1 hxy with hyD | hyS
      · exact ih hyD
      · exact (y.2 hyS).elim
  exact hwD (hstay p huD)

/-- Connecting two distinct `x, y ∈ N_G(R)` through a connected set `R` of size `≥ 2` in a
`k`-connected graph when `|N_G(R)| = k`: there exist distinct `r₁, r₂ ∈ R` with `G.Adj x r₁`
and `G.Adj y r₂`. -/
lemma ak3_exists_two_entry_in_comp {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ}
    (hκ : k ≤ vertexConnectivity G)
    {R X : Finset α} (hR2 : 2 ≤ R.card) (hdisj : Disjoint R X)
    (hXcard : X.card = k)
    (hNR : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ X)
    {x y : α} (hxX : x ∈ X) (hyX : y ∈ X) (hxy : x ≠ y)
    (hxR : ∃ r ∈ R, G.Adj x r) (hyR : ∃ r ∈ R, G.Adj y r) :
    ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ G.Adj x r₁ ∧ G.Adj y r₂ := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨r₁, hr₁R, hxr₁⟩ := hxR
  obtain ⟨r₂, hr₂R, hyr₂⟩ := hyR
  have hr12 : r₁ = r₂ := by
    by_contra hne
    exact hno r₁ hr₁R r₂ hr₂R hne hxr₁ hyr₂
  subst hr12
  -- Every neighbor of `R \ {r₁}` lies in `{r₁} ∪ (X \ {x, y})`, which has size `k - 1 < k`!
  let R' := R.erase r₁
  have hR'ne : R'.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hr₁R]; omega
  let S : Finset α := insert r₁ ((X.erase x).erase y)
  have hr₁_notX : r₁ ∉ X := Finset.disjoint_left.mp hdisj hr₁R
  have hy_in_Xx : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyX⟩
  have hScard : S.card < k := by
    have hnot : r₁ ∉ (X.erase x).erase y := fun h =>
      hr₁_notX (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hy_in_Xx,
      Finset.card_erase_of_mem hxX, hXcard]
    have h2 : 2 ≤ X.card := by
      have hpair : ({x, y} : Finset α) ⊆ X := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hxy] at this; exact this
    omega
  have hdisj' : Disjoint R' S := by
    rw [Finset.disjoint_left]
    intro u huR' huS
    have huR : u ∈ R := Finset.mem_of_mem_erase huR'
    have hne : u ≠ r₁ := (Finset.mem_erase.mp huR').1
    rcases Finset.mem_insert.mp huS with rfl | huX
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisj huR
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huX))
  have hsep : ∀ u ∈ R', ∀ w, G.Adj u w → w ∈ R' ∨ w ∈ S := by
    intro u huR' w huw
    have huR : u ∈ R := Finset.mem_of_mem_erase huR'
    have hne : u ≠ r₁ := (Finset.mem_erase.mp huR').1
    rcases hNR u huR w huw with hwR | hwX
    · by_cases hwr : w = r₁
      · exact Or.inr (hwr ▸ Finset.mem_insert_self r₁ _)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hwr, hwR⟩)
    · right
      apply Finset.mem_insert_of_mem
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_erase.mpr ⟨?_, hwX⟩⟩
      · intro hwy; subst hwy; exact hno r₁ hr₁R u huR hne.symm hxr₁ huw.symm
      · intro hwx; subst hwx; exact hno u huR r₁ hr₁R hne huw.symm hyr₂
  have hx_notR' : x ∉ R' := fun h =>
    Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hxX
  have hx_notS : x ∉ S := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hr₁_notX (h1 ▸ hxX)
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1 rfl
  have hconnS := connected_induce_compl_of_card_lt_vertexConnectivity (lt_of_lt_of_le hScard hκ)
  exact ak3_not_connected_of_sep hR'ne hdisj' hsep hx_notR' hx_notS hconnS

/-- In a clique `K : Finset α`, given `u ∈ K` and any `v ∈ K`, if `u ≠ v` there is a clique
Hamiltonian path of `K` from `u` to `v`. (Wrapper around `clique_chain_between_bj`.) -/
lemma ak3_clique_ham_between {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α} (hK : G.IsClique (K : Set α))
    {u v : α} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ w, w ∈ L ↔ w ∈ K) ∧
      L.length = K.card ∧ L.head hL = u ∧ L.getLast hL = v := by
  obtain ⟨L, hne, hnd, hch, hmem, hh, hl⟩ := clique_chain_between_bj hK hu hv huv
  have hlen : L.length = K.card := by
    have htf : L.toFinset = K := by ext w; simp [hmem]
    rw [← htf, List.toFinset_card_of_nodup hnd]
  exact ⟨L, hne, hnd, hch, hmem, hlen, hh, hl⟩

/-- In a clique `K : Finset α`, given `u ∈ K`, there is a clique Hamiltonian path of `K`
starting at `u`. -/
lemma ak3_clique_ham_from {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α} (hK : G.IsClique (K : Set α))
    {u : α} (hu : u ∈ K) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ w, w ∈ L ↔ w ∈ K) ∧
      L.length = K.card ∧ L.head hL = u := by
  obtain ⟨L, hne, hnd, hch, hmem, hh⟩ := clique_chain_from_bj hK hu
  have hlen : L.length = K.card := by
    have htf : L.toFinset = K := by ext w; simp [hmem]
    rw [← htf, List.toFinset_card_of_nodup hnd]
  exact ⟨L, hne, hnd, hch, hmem, hlen, hh⟩

/-! ### Section 1: Lex-Extremal Cycle `(C, R)` on `H = joinK1 G` & Clique Contraction -/

/-- A simple cycle `C` in `H = joinK1 G` of maximum length among all simple cycles of `H`,
minimizing `c(H - V(C))` among longest cycles, when `G` is non-traceable and `4 ≤ κ(G)`. -/
lemma ak3_exists_extremal_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hk4 : 4 ≤ vertexConnectivity G) (hno_ham : ¬ HasHamiltonianPath G) :
    ∃ C : List (Option α),
      IsSimpleCycle (joinK1 G) C ∧
      none ∈ C ∧
      C.length < Fintype.card (Option α) ∧
      (∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length) ∧
      (∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
        Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
          Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent) := by
  classical
  have h1lt : 1 < Fintype.card α := by
    by_contra hle
    have h0 : vertexConnectivity G = 0 := by unfold vertexConnectivity; simp [Nat.not_lt.mp hle]
    omega
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h1lt
  have hcardG : 5 ≤ Fintype.card α := by
    have := vertexConnectivity_le_card_sub_one G; omega
  let H := joinK1 G
  -- `G` has an edge `u ~ v` (connected with `|V| ≥ 5`), giving a 3-cycle `[none, some u, some v]`.
  obtain ⟨u, v, huv⟩ : ∃ u v : α, G.Adj u v := by
    obtain ⟨u, v, hne⟩ := exists_pair_ne α
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact (hne rfl).elim
    | @cons _ b _ hub _ => exact ⟨u, b, hub⟩
  have hC0 : IsSimpleCycle H [none, some u, some v] := by
    refine ⟨by simp, by simp [huv.ne], ?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨joinK1_adj_none_some G u, (joinK1_adj_some_some G u v).mpr huv⟩
    · intro _; simp [H, joinK1_adj_some_none]
  -- Maximize cycle length over `0 .. Fintype.card (Option α)`.
  let Slen : Finset ℕ := (Finset.range (Fintype.card (Option α) + 1)).filter
    (fun m => ∃ C : List (Option α), IsSimpleCycle H C ∧ C.length = m)
  have hSlen_ne : Slen.Nonempty := ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    simp only [Fintype.card_option]; omega), ⟨[none, some u, some v], hC0, rfl⟩⟩⟩
  let mMax := Slen.max' hSlen_ne
  have hmMax_mem : mMax ∈ Slen := Finset.max'_mem Slen hSlen_ne
  obtain ⟨C₀, hC₀, hC₀len⟩ := (Finset.mem_filter.mp hmMax_mem).2
  have hlen_le_mMax : ∀ C' : List (Option α), IsSimpleCycle H C' → C'.length ≤ mMax := by
    intro C' hC'
    have hle_card : C'.length ≤ Fintype.card (Option α) := by
      have := List.Nodup.length_le_card hC'.2.1; exact this
    exact Finset.le_max' Slen C'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨C', hC', rfl⟩⟩)
  -- Minimize `c(H - V(C))` among cycles of length `mMax`.
  let Scomp : Finset ℕ := (Finset.range (Fintype.card (Option α) + 1)).filter
    (fun c => ∃ C : List (Option α), IsSimpleCycle H C ∧ C.length = mMax ∧
      Nat.card (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent = c)
  have hcomp_le : ∀ C' : List (Option α),
      Nat.card (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Fintype.card (Option α) := by
    intro C'
    have hle1 : Nat.card (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ↥((C'.toFinset : Set (Option α))ᶜ) :=
      Nat.card_le_card_of_surjective _ Quot.exists_rep
    have hle2 : Nat.card ↥((C'.toFinset : Set (Option α))ᶜ) ≤ Fintype.card (Option α) := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
    omega
  have hScomp_ne : Scomp.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcomp_le C₀)), ⟨C₀, hC₀, hC₀len, rfl⟩⟩⟩
  let cMin := Scomp.min' hScomp_ne
  obtain ⟨C, hC, hClen, hCcomp⟩ := (Finset.mem_filter.mp (Finset.min'_mem Scomp hScomp_ne)).2
  have hmax : ∀ C' : List (Option α), IsSimpleCycle H C' → C'.length ≤ C.length := by
    intro C' hC'; rw [hClen]; exact hlen_le_mMax C' hC'
  have hminComp : ∀ C' : List (Option α), IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent := by
    intro C' hC' hlen'
    rw [hCcomp]
    exact Finset.min'_le Scomp _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcomp_le C')), ⟨C', hC', hlen'.trans hClen, rfl⟩⟩)
  -- `none ∈ C` (else prepend `none` to `C`, giving a cycle of length `C.length + 1`).
  have hnone_mem : none ∈ C := by
    by_contra hnot
    have hCne : C ≠ [] := by intro h0; have := hC.1; rw [h0] at this; simp at this
    have hCbig : IsSimpleCycle H (none :: C) := by
      refine ⟨by have := hC.1; simp; omega, List.nodup_cons.mpr ⟨hnot, hC.2.1⟩, ?_, ?_⟩
      · refine ak3_isChain_cons_of_head hCne ?_ hC.2.2.1
        cases hhd : C.head hCne with
        | none => exact (hnot (hhd ▸ List.head_mem hCne)).elim
        | some a => exact joinK1_adj_none_some G a
      · intro _
        rw [List.getLast_cons hCne, List.head_cons]
        cases hlt : C.getLast hCne with
        | none => exact (hnot (hlt ▸ List.getLast_mem hCne)).elim
        | some a => exact joinK1_adj_some_none G a
    have := hmax (none :: C) hCbig
    simp at this
  -- `C.length < Fintype.card (Option α)` (else `C` yields a Hamiltonian path of `G`).
  have hlt : C.length < Fintype.card (Option α) := by
    have hle := List.Nodup.length_le_card hC.2.1
    by_contra hge
    have heq : C.length = Fintype.card (Option α) := by omega
    obtain ⟨M, hMcyc, _, hMlen⟩ := rotate_cycle_at_mem hC hnone_mem
    have hMnd : M.Nodup := (List.nodup_cons.mp hMcyc.2.1).2
    have hnone_notM : none ∉ M := (List.nodup_cons.mp hMcyc.2.1).1
    have hMne : M ≠ [] := by intro h0; have := hMcyc.1; rw [h0] at this; simp at this
    have hMch : M.IsChain H.Adj := (ak3_isChain_cons_head_tail hMne hMcyc.2.2.1).2
    let P : List α := M.pmap (fun x (hx : x ≠ none) => Option.get x (Option.isSome_iff_ne_none.mpr hx))
      (fun x hx h => hnone_notM (h ▸ hx))
    have hPnd : P.Nodup := by
      refine List.Nodup.pmap ?_ hMnd
      intro a ha b hb hab
      cases a with
      | none => exact (ha rfl).elim
      | some a' =>
        cases b with
        | none => exact (hb rfl).elim
        | some b' => simp at hab; rw [hab]
    have hPch : P.IsChain G.Adj := by
      have haux : ∀ (L : List (Option α)) (hL : ∀ x ∈ L, x ≠ none),
          L.IsChain H.Adj →
          (L.pmap (fun x (hx : x ≠ none) => Option.get x (Option.isSome_iff_ne_none.mpr hx)) hL).IsChain G.Adj := by
        intro L
        induction L with
        | nil => intro _ _; exact List.isChain_nil
        | cons a t ih =>
          intro hL hch
          cases t with
          | nil => exact List.isChain_singleton _
          | cons b s =>
            have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
            simp only [List.pmap, List.isChain_cons_cons]
            refine ⟨?_, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hrest⟩
            cases a with
            | none => exact (hL none List.mem_cons_self rfl).elim
            | some a' =>
              cases b with
              | none => exact (hL none (List.mem_cons_of_mem _ List.mem_cons_self) rfl).elim
              | some b' => exact (joinK1_adj_some_some G a' b').mp hab
      exact haux M (fun x hx h => hnone_notM (h ▸ hx)) hMch
    have hPlen : P.length = Fintype.card α := by
      have h1 : P.length = M.length := List.length_pmap
      have h2 : M.length + 1 = C.length := by simpa [List.length_cons] using hMlen
      simp only [Fintype.card_option] at heq; omega
    exact hno_ham (hasHamiltonianPath_of_chain_card hPnd hPch hPlen)
  exact ⟨C, hC, hnone_mem, hlt, hmax, hminComp⟩

/-- Helper: if `P₀ = L ++ xa :: (M ++ xb :: R_s)` and `Q` is a nonempty path outside `P₀`
bridging `xa` to `xb`, then `L.getLast` is non-adjacent to `M.getLast` (else
`L ++ M.reverse ++ (xa :: (Q ++ [xb])) ++ R_s` lengthens `P₀`). -/
private lemma ak3_tail_nonadj_mid {α : Type*}
    {G : SimpleGraph α} {P₀ L M R_s Q : List α} {xa xb : α}
    (hP₀nd : P₀.Nodup) (hP₀ch : P₀.IsChain G.Adj)
    (hnoLong : ∀ Q' : List α, Q'.Nodup → Q'.IsChain G.Adj → Q'.length ≤ P₀.length)
    (hPeq : P₀ = L ++ xa :: (M ++ xb :: R_s))
    (hL : L ≠ []) (hM : M ≠ []) (hR_s : R_s ≠ []) (hQ : Q ≠ [])
    (hQnd : Q.Nodup) (hQch : Q.IsChain G.Adj) (hQdisj : ∀ w ∈ Q, w ∉ P₀)
    (hxaQ : G.Adj xa (Q.head hQ)) (hQxb : G.Adj (Q.getLast hQ) xb) :
    ¬ G.Adj (L.getLast hL) (M.getLast hM) := by
  intro hadj
  have hnd1 := List.nodup_append.mp (hPeq ▸ hP₀nd)
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hnd3 := List.nodup_append.mp hnd2.2
  have hnd4 := List.nodup_cons.mp hnd3.2.1
  have hLch : L.IsChain G.Adj := isChain_of_append_l_bj (hPeq ▸ hP₀ch)
  have hMR_ne : M ++ xb :: R_s ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
  have ⟨hxaM, hMR_ch⟩ := ak3_isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPeq ▸ hP₀ch))
  have hMch : M.IsChain G.Adj := isChain_of_append_l_bj hMR_ch
  have ⟨hxbR, hRch⟩ := ak3_isChain_cons_head_tail hR_s (isChain_of_append_r_bj hMR_ch)
  let mid : List α := xa :: (Q ++ [xb])
  have hLM_ch : (L ++ M.reverse).IsChain G.Adj :=
    isChain_append_adj_of hLch (isChain_reverse_of hMch) (fun _ _ => by
      rw [List.head_reverse]; exact hadj)
  have hLM_ne : L ++ M.reverse ≠ [] := List.append_ne_nil_of_left_ne_nil hL _
  have hbridge : ((L ++ M.reverse).getLast hLM_ne :: (mid ++ [R_s.head hR_s])).IsChain G.Adj := by
    have hMrev_ne : M.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hM
    rw [List.getLast_append_of_ne_nil _ hMrev_ne, List.getLast_reverse]
    have h1 : G.Adj (M.head hM) xa := by
      have := hxaM; rw [List.head_append_of_ne_nil hM] at this; exact this.symm
    have h2 : (xa :: (Q ++ [xb, R_s.head hR_s])).IsChain G.Adj := by
      refine ak3_isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hQ _) ?_ ?_
      · rw [List.head_append_of_ne_nil hQ]; exact hxaQ
      · refine isChain_append_adj_of hQch (List.isChain_cons_cons.mpr ⟨hxbR, List.isChain_singleton _⟩) ?_
        intro _ _; rw [List.head_cons]; exact hQxb
    have hmid_eq : mid ++ [R_s.head hR_s] = xa :: (Q ++ [xb, R_s.head hR_s]) := by
      simp [mid, List.append_assoc]
    rw [hmid_eq]
    exact List.isChain_cons_cons.mpr ⟨h1, h2⟩
  have hbig_ch : ((L ++ M.reverse) ++ mid ++ R_s).IsChain G.Adj :=
    ak3_isChain_bridge hLM_ne hR_s hLM_ch hRch hbridge
  have hxa_notQ : xa ∉ Q := fun h => hQdisj xa h (hPeq ▸ List.mem_append_right _ List.mem_cons_self)
  have hxb_notQ : xb ∉ Q := fun h => hQdisj xb h
    (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
  have hxab : xa ≠ xb := fun h => hnd2.1 (h ▸ List.mem_append_right _ List.mem_cons_self)
  have hmid_nd : mid.Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      List.nodup_append.mpr ⟨hQnd, List.nodup_singleton _, fun u hu v hv h =>
        hxb_notQ ((List.mem_singleton.mp hv ▸ h) ▸ hu)⟩⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hxa_notQ h1
    · exact hxab (List.mem_singleton.mp h2)
  have hmem_mid : ∀ u ∈ mid, u = xa ∨ u ∈ Q ∨ u = xb := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact Or.inl rfl
    · rcases List.mem_append.mp hu' with huQ | hub
      · exact Or.inr (Or.inl huQ)
      · exact Or.inr (Or.inr (List.mem_singleton.mp hub))
  have hLM_nd : (L ++ M.reverse).Nodup := List.nodup_append.mpr
    ⟨hnd1.1, List.nodup_reverse.mpr hnd3.1, fun x hx y hy h => by
      subst h; exact hnd1.2.2 x hx x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp hy))) rfl⟩
  have hbig_nd : ((L ++ M.reverse) ++ mid ++ R_s).Nodup := by
    refine ak3_nodup_append_three hLM_nd hmid_nd hnd4.2 ?_ ?_ ?_
    · intro u hu hmid
      rcases hmem_mid u hmid with rfl | huQ | rfl
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hnd1.2.2 u h1 u List.mem_cons_self rfl
        · exact hnd2.1 (List.mem_append_left _ (List.mem_reverse.mp h2))
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hQdisj u huQ (hPeq ▸ List.mem_append_left _ h1)
        · exact hQdisj u huQ (hPeq ▸ List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp h2))))
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hnd1.2.2 u h1 u (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
        · exact hnd3.2.2 u (List.mem_reverse.mp h2) u List.mem_cons_self rfl
    · intro u hu hR
      rcases List.mem_append.mp hu with h1 | h2
      · exact hnd1.2.2 u h1 u (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR))) rfl
      · exact hnd3.2.2 u (List.mem_reverse.mp h2) u (List.mem_cons_of_mem _ hR) rfl
    · intro u hmid hR
      rcases hmem_mid u hmid with rfl | huQ | rfl
      · exact hnd2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hR))
      · exact hQdisj u huQ (hPeq ▸ List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR))))
      · exact hnd4.1 hR
  have hle := hnoLong _ hbig_nd hbig_ch
  have hP_len : P₀.length = L.length + M.length + R_s.length + 2 := by
    have := congrArg List.length hPeq; simp at this; omega
  have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ
  have hbig_len : ((L ++ M.reverse) ++ mid ++ R_s).length =
      L.length + M.length + Q.length + 2 + R_s.length := by simp [mid]; omega
  omega

/-- Given a longest path `P₀` of `G` (`C = none :: P₀.map some` is a longest cycle of `joinK1 G`)
and a connected component `R` of `G - V(P₀)`, the neighborhood `X_G := N_G(R)` satisfies:
- `X_G ⊆ P₀.toFinset`, `P₀.head ∉ X_G`, `P₀.getLast ∉ X_G`,
- no two consecutive vertices of `P₀` lie in `X_G`,
- the right-successor set `I_R := insert (P₀.head) (X_G⁺)` is independent, disjoint from `R`,
  non-adjacent to `R`, and of size `X_G.card + 1`,
- hence for every independent set `I_R_comp ⊆ R`, `I_R_comp.card + X_G.card + 1 ≤ α(G)`. -/
lemma ak3_comp_nbhd_indep_bound {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P₀ : List α} (hP₀nd : P₀.Nodup) (hP₀ch : P₀.IsChain G.Adj)
    (hP₀len2 : 2 ≤ P₀.length)
    (hnoLong : ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length)
    {R : Finset α} (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRconn : (G.induce (R : Set α)).Connected)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀) :
    open scoped Classical in
    let X_G : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
    let Ts := splitByX X_G P₀
    let xs := P₀.filter (fun u => decide (u ∈ X_G))
    xs.length = X_G.card ∧
    Ts.length = X_G.card + 1 ∧
    (∀ T ∈ Ts, T ≠ []) ∧
    (∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ X_G) ∧
    (∀ I_R : Finset α, I_R ⊆ R → G.IsIndepSet (I_R : Set α) →
      ∃ J : Finset α, G.IsIndepSet (J : Set α) ∧ J.card = I_R.card + X_G.card + 1) := by
  classical
  intro X_G Ts xs
  have hP₀ne : P₀ ≠ [] := by intro h; simp [h] at hP₀len2
  have hRcomp' : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ X_G := by
    intro r hr w hrw
    rcases hRcomp r hr w hrw with hwR | hwP
    · exact Or.inl hwR
    · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwP, ⟨r, hr, hrw.symm⟩⟩)
  -- `P₀.head ∉ X_G` and `P₀.getLast ∉ X_G`.
  have hhead_notX : P₀.head hP₀ne ∉ X_G := by
    intro hx
    obtain ⟨r, hrR, hhr⟩ := (Finset.mem_filter.mp hx).2
    have hnd' : (r :: P₀).Nodup := List.nodup_cons.mpr ⟨hRdisj r hrR, hP₀nd⟩
    have hch' : (r :: P₀).IsChain G.Adj := ak3_isChain_cons_of_head hP₀ne hhr.symm hP₀ch
    have := hnoLong (r :: P₀) hnd' hch'; simp at this
  have hlast_notX : P₀.getLast hP₀ne ∉ X_G := by
    intro hx
    obtain ⟨r, hrR, hlr⟩ := (Finset.mem_filter.mp hx).2
    have hnd' : (P₀ ++ [r]).Nodup := by
      rw [List.nodup_append]; exact ⟨hP₀nd, List.nodup_singleton r, fun a ha b hb h =>
        hRdisj r hrR ((List.mem_singleton.mp hb ▸ h) ▸ ha)⟩
    have hch' : (P₀ ++ [r]).IsChain G.Adj :=
      isChain_append_adj_of hP₀ch (List.isChain_singleton r) (fun _ _ => by simpa using hlr)
    have := hnoLong (P₀ ++ [r]) hnd' hch'; simp at this
  -- No two consecutive vertices of `P₀` lie in `X_G`.
  have hnoConsec : ∀ (i : ℕ) (hi : i + 1 < P₀.length),
      ¬ (P₀[i] ∈ X_G ∧ P₀[i + 1] ∈ X_G) := by
    intro i hi ⟨hiX, hi1X⟩
    obtain ⟨r₁, hr₁R, hr1⟩ := (Finset.mem_filter.mp hiX).2
    obtain ⟨r₂, hr₂R, hr2⟩ := (Finset.mem_filter.mp hi1X).2
    obtain ⟨Q, hQne, hQnd, hQch, hQR, hQh, hQl⟩ := ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
    let L1 := P₀.take (i + 1)
    let L2 := P₀.drop (i + 1)
    have hPeq : P₀ = L1 ++ L2 := (List.take_append_drop (i + 1) P₀).symm
    have hL1ne : L1 ≠ [] := by intro h; have := congrArg List.length h; simp [L1] at this; exact hP₀ne this
    have hL2ne : L2 ≠ [] := by intro h; have := congrArg List.length h; simp [L2] at this; omega
    have hL1last : L1.getLast hL1ne = P₀[i] := by
      rw [List.getLast_eq_getElem]; simp only [L1, List.getElem_take, List.length_take]
      congr 1; omega
    have hL2head : L2.head hL2ne = P₀[i + 1] := by
      rw [List.head_eq_getElem]; simp [L2]
    have hPnd_app := List.nodup_append.mp (hPeq ▸ hP₀nd)
    have hL1ch : L1.IsChain G.Adj := isChain_of_append_l_bj (hPeq ▸ hP₀ch)
    have hL2ch : L2.IsChain G.Adj := isChain_of_append_r_bj (hPeq ▸ hP₀ch)
    have hQnd3 : (L1 ++ Q ++ L2).Nodup := ak3_nodup_append_three hPnd_app.1 hQnd hPnd_app.2.1
      (fun a ha hQ => hRdisj a (hQR a hQ) (hPeq ▸ List.mem_append_left _ ha))
      (fun a ha h2 => hPnd_app.2.2 a ha a h2 rfl)
      (fun a hQ h2 => hRdisj a (hQR a hQ) (hPeq ▸ List.mem_append_right _ h2))
    have hQch3 : (L1 ++ Q ++ L2).IsChain G.Adj := by
      refine isChain_append_adj_of (isChain_append_adj_of hL1ch hQch ?_) hL2ch ?_
      · intro _ _; rw [hL1last, hQh]; exact hr1
      · intro _ _; rw [List.getLast_append_of_ne_nil _ hQne, hQl, hL2head]; exact hr2.symm
    have hle := hnoLong (L1 ++ Q ++ L2) hQnd3 hQch3
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
    have hlen_sum : L1.length + L2.length = P₀.length := by
      have := congrArg List.length hPeq; simp at this; omega
    simp only [List.length_append] at hle; omega
  -- Basic `splitByX` properties.
  have hXsub : X_G ⊆ P₀.toFinset := Finset.filter_subset _ _
  have hxs_nd : xs.Nodup := hP₀nd.filter _
  have hxs_len : xs.length = X_G.card := by
    have htf : xs.toFinset = X_G := by
      ext u; simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hXsub h), h⟩⟩
    rw [← htf, List.toFinset_card_of_nodup hxs_nd]
  have hTs_len : Ts.length = xs.length + 1 := splitByX_length X_G P₀
  have hP₀_inter : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
  -- Every segment `T ∈ Ts` is nonempty (because `head, last ∉ X_G` and no consecutive `X_G`).
  have hTs_ne : ∀ T ∈ Ts, T ≠ [] := by
    have haux : ∀ (n : ℕ) (L : List α), L.length = n →
        (∀ hL : L ≠ [], L.head hL ∉ X_G) →
        (∀ hL : L ≠ [], L.getLast hL ∉ X_G) →
        (∀ (i : ℕ) (hi : i + 1 < L.length), ¬ (L[i] ∈ X_G ∧ L[i + 1] ∈ X_G)) →
        L ≠ [] → ∀ T ∈ splitByX X_G L, T ≠ [] := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro L hLn hh hl hnc hLne
        cases L with
        | nil => exact (hLne rfl).elim
        | cons a t =>
          have ha_notX : a ∉ X_G := hh (List.cons_ne_nil a t)
          cases t with
          | nil =>
            intro T hT; simp only [splitByX, ha_notX, ↓reduceIte, List.mem_singleton] at hT
            rw [hT]; exact List.cons_ne_nil _ _
          | cons b s =>
            by_cases hbX : b ∈ X_G
            · have hsne : s ≠ [] := by
                intro h0; subst h0
                exact hl (List.cons_ne_nil a [b]) (by simpa using hbX)
              have hshead : ∀ hs' : s ≠ [], s.head hs' ∉ X_G := by
                intro hs' hsX
                cases s with
                | nil => exact (hs' rfl).elim
                | cons c cs => exact hnc 1 (by simp) ⟨hbX, by simpa using hsX⟩
              have hslast : ∀ hs' : s ≠ [], s.getLast hs' ∉ X_G := by
                intro hs'
                have := hl (List.cons_ne_nil a (b :: s))
                rwa [List.getLast_cons (List.cons_ne_nil b s), List.getLast_cons hs'] at this
              have hsnc : ∀ (i : ℕ) (hi : i + 1 < s.length), ¬ (s[i] ∈ X_G ∧ s[i + 1] ∈ X_G) :=
                fun i hi => hnc (i + 2) (by simp; omega)
              have ihs := ih s.length (by simp only [List.length_cons] at hLn; omega) s rfl
                hshead hslast hsnc hsne
              have hstep : splitByX X_G (a :: b :: s) = [a] :: splitByX X_G s := by
                simp [splitByX, ha_notX, hbX]
              rw [hstep]
              intro T hT
              rcases List.mem_cons.mp hT with rfl | hTs
              · exact List.cons_ne_nil _ _
              · exact ihs T hTs
            · have iht := ih (b :: s).length (by simp only [List.length_cons] at hLn ⊢; omega) (b :: s) rfl
                (fun _ => by simpa using hbX)
                (fun h => by have := hl (List.cons_ne_nil a (b :: s)); rwa [List.getLast_cons h] at this)
                (fun i hi => hnc (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
                (List.cons_ne_nil b s)
              cases hsp : splitByX X_G (b :: s) with
              | nil =>
                have := splitByX_length X_G (b :: s); rw [hsp] at this; simp at this
              | cons T0 Tr =>
                have hstep : splitByX X_G (a :: b :: s) = (a :: T0) :: Tr := by
                  change (if a ∈ X_G then [] :: splitByX X_G (b :: s)
                    else match splitByX X_G (b :: s) with | [] => [[a]] | u :: us => (a :: u) :: us) = _
                  simp only [ha_notX, ↓reduceIte, hsp]
                rw [hstep]
                intro T hT
                rcases List.mem_cons.mp hT with rfl | hTr
                · exact List.cons_ne_nil _ _
                · exact iht T (hsp ▸ List.mem_cons_of_mem T0 hTr)
    exact haux P₀.length P₀ rfl (fun _ => hhead_notX) (fun _ => hlast_notX) hnoConsec hP₀ne
  -- Segment tails `b_i` (`0 ≤ i ≤ X_G.card`) are pairwise distinct, non-adjacent, and non-adjacent to `R`!
  have hTs_disj_X : ∀ T ∈ Ts, ∀ u ∈ T, u ∉ X_G := splitByX_disjoint_X X_G P₀
  have hTs_pair_disj : ∀ (i j : ℕ) (hi : i < Ts.length) (hj : j < Ts.length),
      i ≠ j → ∀ u ∈ Ts[i], u ∉ Ts[j] := by
    intro i j hi hj hij u hui huj
    have hlt_wlog : ∀ (a b : ℕ) (ha : a < b) (hb : b < Ts.length), u ∈ Ts[a] → u ∈ Ts[b] → False := by
      intro a b hab hb hua hub
      let L := interleave (Ts.take (a + 1)) (xs.take a)
      let R_s := interleave (Ts.drop (a + 1)) (xs.drop (a + 1))
      obtain ⟨_, _, hsp, _, _, _, _, _, _⟩ :=
        ak3_split_one hTs_len hTs_ne (by omega : a < xs.length)
      have hPeq : P₀ = L ++ xs[a] :: R_s := hP₀_inter.trans hsp
      have hnd_app := List.nodup_append.mp (hPeq ▸ hP₀nd)
      have huL : u ∈ L := (ak3_mem_interleave (by simp; omega) u).mpr (Or.inl ⟨Ts[a], by
        have : Ts[a] = (Ts.take (a + 1))[a]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _, hua⟩)
      have huR : u ∈ R_s := (ak3_mem_interleave (by simp; omega) u).mpr (Or.inl ⟨Ts[b], by
        have : Ts[b] = (Ts.drop (a + 1))[b - (a + 1)]'(by simp; omega) := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [this]; exact List.getElem_mem _, hub⟩)
      exact hnd_app.2.2 u huL u (List.mem_cons_of_mem _ huR) rfl
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_wlog i j h hj hui huj
    · exact hlt_wlog j i h hi huj hui
  -- Build the independent set `B := {T_i.getLast : 0 ≤ i < Ts.length}` of size `X_G.card + 1`.
  let tailOf : Fin Ts.length → α := fun i => Ts[i.1].getLast (hTs_ne _ (List.getElem_mem i.2))
  have htail_inj : Function.Injective tailOf := by
    intro i j hij
    by_contra hne
    exact hTs_pair_disj i.1 j.1 i.2 j.2 (fun h => hne (Fin.ext h)) (tailOf i)
      (List.getLast_mem _) (hij ▸ List.getLast_mem _)
  have htail_not_adj_R : ∀ (i : Fin Ts.length) (r : α), r ∈ R → ¬ G.Adj (tailOf i) r := by
    intro i r hrR hadj
    have hmemP : tailOf i ∈ P₀ := by
      rw [hP₀_inter]
      exact (ak3_mem_interleave hTs_len (tailOf i)).mpr
        (Or.inl ⟨Ts[i.1], List.getElem_mem i.2, List.getLast_mem _⟩)
    have hX : tailOf i ∈ X_G := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmemP, ⟨r, hrR, hadj⟩⟩
    exact hTs_disj_X Ts[i.1] (List.getElem_mem i.2) (tailOf i) (List.getLast_mem _) hX
  have htail_indep : ∀ (i j : Fin Ts.length), i ≠ j → ¬ G.Adj (tailOf i) (tailOf j) := by
    intro i j hij
    have hlt_case : ∀ (a b : ℕ) (hab : a < b) (hb : b < Ts.length),
        ¬ G.Adj (Ts[a].getLast (hTs_ne _ (List.getElem_mem (by omega))))
          (Ts[b].getLast (hTs_ne _ (List.getElem_mem hb))) := by
      intro a b hab hb hadj
      by_cases hbk : b < xs.length
      · obtain ⟨L, M, R_s, hL, hM, hR_s, hsp, _, hLl, _, hMl, _, _, _, _, _⟩ :=
          ak3_split_two hTs_len hTs_ne hab hbk
        have hPeq : P₀ = L ++ xs[a] :: (M ++ xs[b] :: R_s) := hP₀_inter.trans hsp
        have hxaX : xs[a] ∈ X_G := by
          have : xs[a] ∈ xs := List.getElem_mem (by omega)
          exact of_decide_eq_true (List.mem_filter.mp this).2
        have hxbX : xs[b] ∈ X_G := by
          have : xs[b] ∈ xs := List.getElem_mem hbk
          exact of_decide_eq_true (List.mem_filter.mp this).2
        obtain ⟨r₁, hr₁R, hxa_r1⟩ := (Finset.mem_filter.mp hxaX).2
        obtain ⟨r₂, hr₂R, hxb_r2⟩ := (Finset.mem_filter.mp hxbX).2
        obtain ⟨Q, hQne, hQnd, hQch, hQR, hQh, hQl⟩ :=
          ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
        exact ak3_tail_nonadj_mid hP₀nd hP₀ch hnoLong hPeq hL hM hR_s hQne hQnd hQch
          (fun w hw => hRdisj w (hQR w hw)) (by rw [hQh]; exact hxa_r1)
          (by rw [hQl]; exact hxb_r2.symm) (by rw [hLl, hMl]; exact hadj)
      · -- `b = xs.length`: `L ++ R_s.reverse ++ (xs[a] :: Q)` has length `P₀.length + Q.length`!
        have hbe : b = xs.length := by omega
        subst hbe
        let L := interleave (Ts.take (a + 1)) (xs.take a)
        let R_s := interleave (Ts.drop (a + 1)) (xs.drop (a + 1))
        obtain ⟨hL, hR_s, hsp, _, hLl, hRh, hRl, _, _⟩ :=
          ak3_split_one hTs_len hTs_ne (by omega : a < xs.length)
        have hPeq : P₀ = L ++ xs[a] :: R_s := hP₀_inter.trans hsp
        have hxaX : xs[a] ∈ X_G := by
          have : xs[a] ∈ xs := List.getElem_mem (by omega)
          exact of_decide_eq_true (List.mem_filter.mp this).2
        obtain ⟨r₁, hr₁R, hxa_r1⟩ := (Finset.mem_filter.mp hxaX).2
        have hnd1 := List.nodup_append.mp (hPeq ▸ hP₀nd)
        have hnd2 := List.nodup_cons.mp hnd1.2.1
        have hLch : L.IsChain G.Adj := isChain_of_append_l_bj (hPeq ▸ hP₀ch)
        have ⟨hxaR, hRch⟩ := ak3_isChain_cons_head_tail hR_s (isChain_of_append_r_bj (hPeq ▸ hP₀ch))
        have hLR_ch : (L ++ R_s.reverse).IsChain G.Adj :=
          isChain_append_adj_of hLch (isChain_reverse_of hRch) (fun _ _ => by
            rw [hLl, List.head_reverse, hRl]; exact hadj)
        have hbig_ch : ((L ++ R_s.reverse) ++ [xs[a], r₁]).IsChain G.Adj := by
          refine isChain_append_adj_of hLR_ch
            (List.isChain_cons_cons.mpr ⟨hxa_r1, List.isChain_singleton _⟩) ?_
          intro _ _
          have hRrev_ne : R_s.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hR_s
          rw [List.getLast_append_of_ne_nil _ hRrev_ne, List.getLast_reverse, List.head_cons]
          exact hxaR.symm
        have hbig_nd : ((L ++ R_s.reverse) ++ [xs[a], r₁]).Nodup := by
          have hLR_nd : (L ++ R_s.reverse).Nodup := List.nodup_append.mpr
            ⟨hnd1.1, List.nodup_reverse.mpr hnd2.2, fun x hx y hy h => by
              subst h; exact hnd1.2.2 x hx x (List.mem_cons_of_mem _ (List.mem_reverse.mp hy)) rfl⟩
          have hxr_nd : ([xs[a], r₁] : List α).Nodup :=
            List.nodup_cons.mpr ⟨fun h => hRdisj r₁ hr₁R
              (hPeq ▸ List.mem_append_right _ ((List.mem_singleton.mp h) ▸ List.mem_cons_self)),
              List.nodup_singleton _⟩
          refine List.nodup_append.mpr ⟨hLR_nd, hxr_nd, fun x hx y hy h => ?_⟩
          subst h
          rcases List.mem_cons.mp hy with rfl | h2
          · rcases List.mem_append.mp hx with h1 | h2
            · exact hnd1.2.2 xs[a] h1 xs[a] List.mem_cons_self rfl
            · exact hnd2.1 (List.mem_reverse.mp h2)
          · have hxr : x = r₁ := List.mem_singleton.mp h2
            rcases List.mem_append.mp hx with h1 | h2
            · exact hRdisj r₁ hr₁R (hPeq ▸ List.mem_append_left _ (hxr ▸ h1))
            · exact hRdisj r₁ hr₁R (hPeq ▸ List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_reverse.mp (hxr ▸ h2))))
        have hle := hnoLong _ hbig_nd hbig_ch
        have hP_len : P₀.length = L.length + R_s.length + 1 := by
          have := congrArg List.length hPeq; simp at this; omega
        simp only [List.length_append, List.length_reverse, List.length_cons,
          List.length_nil] at hle; omega
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact hlt_case i.1 j.1 h j.2
    · exact fun hadj => hlt_case j.1 i.1 h i.2 hadj.symm
  refine ⟨hxs_len, by omega, hTs_ne, hRcomp', ?_⟩
  intro I_R hIRsub hIRind
  let B : Finset α := Finset.univ.image tailOf
  have hBcard : B.card = X_G.card + 1 := by
    rw [Finset.card_image_of_injective _ htail_inj, Finset.card_univ, Fintype.card_fin, hTs_len, hxs_len]
  have hdisj_IR_B : Disjoint I_R B := by
    rw [Finset.disjoint_left]
    intro u huI huB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huB
    have hmemP : tailOf i ∈ P₀ := by
      rw [hP₀_inter]
      exact (ak3_mem_interleave hTs_len (tailOf i)).mpr
        (Or.inl ⟨Ts[i.1], List.getElem_mem i.2, List.getLast_mem _⟩)
    exact hRdisj (tailOf i) (hIRsub huI) hmemP
  refine ⟨I_R ∪ B, ?_, ?_⟩
  · intro u hu v hv huv hadj
    rcases Finset.mem_union.mp hu with huI | huB <;> rcases Finset.mem_union.mp hv with hvI | hvB
    · exact hIRind huI hvI huv hadj
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvB
      exact htail_not_adj_R j u (hIRsub huI) hadj.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huB
      exact htail_not_adj_R i v (hIRsub hvI) hadj
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvB
      exact htail_indep i j (fun h => huv (congrArg tailOf h)) hadj
  · rw [Finset.card_union_of_disjoint hdisj_IR_B, hBcard]; omega

/-- **Generalized Component Contraction `G^* = G / R`** (for any connected component `R` of `G - V(P₀)`):
Contracts the nonempty connected component `R` to a single vertex `r₀^*` on `Vstar := insert r₀ (univ \ R)`.
Lifts:
- `hα`: independence number `≤ α_max` (and `≤ α_max - 1` on independent sets containing `r₀^*` whenever `α(R) ≥ 2`),
- `hscat` & `hconn_away`: `universal_toughness` & `k`-connectivity away from `r₀^*`,
- `hnc_bound`: `nonClique_component_nbhd_bound` away from `r₀^*`,
- `hnoLong`: no `G^*`-path longer than `P₀^*`! -/
lemma ak3_comp_contraction {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k α_max : ℕ}
    (hconn : G.Connected)
    (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ α_max)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀) :
    open scoped Classical in
    let X_G : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
    ∃ (r₀ : α) (_ : r₀ ∈ R),
      let Vstar : Finset α := insert r₀ (Finset.univ \ R)
      ∃ (Gstar : SimpleGraph ↥(Vstar : Set α)) (r₀S : ↥(Vstar : Set α))
        (Xstar : Finset ↥(Vstar : Set α)) (Pstar : List ↥(Vstar : Set α)),
        r₀S.1 = r₀ ∧
        r₀S ∉ Xstar ∧
        Xstar.card = X_G.card ∧
        (∀ u : ↥(Vstar : Set α), u ∈ Xstar ↔ u.1 ∈ X_G) ∧
        Xstar ⊆ Pstar.toFinset ∧
        (∀ u : ↥(Vstar : Set α), Gstar.Adj r₀S u ↔ u ∈ Xstar) ∧
        (∀ u v : ↥(Vstar : Set α), u ≠ r₀S → v ≠ r₀S → (Gstar.Adj u v ↔ G.Adj u.1 v.1)) ∧
        Gstar.Connected ∧
        Pstar.Nodup ∧ Pstar.IsChain Gstar.Adj ∧
        r₀S ∉ Pstar ∧
        Pstar.map Subtype.val = P₀ ∧
        (∀ I : Finset ↥(Vstar : Set α), Gstar.IsIndepSet (I : Set ↥(Vstar : Set α)) →
          I.card ≤ α_max) ∧
        ((∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ ¬ G.Adj r₁ r₂) →
          ∀ I : Finset ↥(Vstar : Set α), r₀S ∈ I →
            Gstar.IsIndepSet (I : Set ↥(Vstar : Set α)) → I.card + 1 ≤ α_max) ∧
        (∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S →
          Nat.card (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent ≤ S.card + 1) ∧
        (∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S → S.card < k →
          (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).Connected) ∧
        (∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S → ∀ x ∈ S,
          (compNbhd Gstar S x).card + (nonCliqueCompNbhd Gstar S x).card ≤ k + 1) ∧
        (∀ Q : List ↥(Vstar : Set α), Q.Nodup → Q.IsChain Gstar.Adj → Q.length ≤ Pstar.length) := by
  classical
  intro X_G
  obtain ⟨r₀, hr₀R⟩ := hRne
  let Vstar : Finset α := insert r₀ (Finset.univ \ R)
  have hr₀_mem : r₀ ∈ Vstar := Finset.mem_insert_self r₀ _
  let r₀S : ↥(Vstar : Set α) := ⟨r₀, hr₀_mem⟩
  have hnotR_mem : ∀ u : α, u ∉ R → u ∈ Vstar := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
  have hne_notR : ∀ u : ↥(Vstar : Set α), u ≠ r₀S → u.1 ∉ R := by
    intro u hne huR
    rcases Finset.mem_insert.mp u.2 with h1 | h2
    · exact hne (Subtype.ext h1)
    · exact (Finset.mem_sdiff.mp h2).2 huR
  have hP₀_notR : ∀ u ∈ P₀, u ∉ R := fun u hu hR => hRdisj u hR hu
  have hXG_sub_P₀ : ∀ u ∈ X_G, u ∈ P₀ := fun u hu => List.mem_toFinset.mp (Finset.mem_filter.mp hu).1
  have hr₀_notXG : r₀ ∉ X_G := fun h => hRdisj r₀ hr₀R (hXG_sub_P₀ r₀ h)
  -- Define contracted graph `Gstar` on `Vstar`.
  let Gstar : SimpleGraph ↥(Vstar : Set α) := {
    Adj := fun u v =>
      if u.1 = r₀ then v.1 ∈ X_G
      else if v.1 = r₀ then u.1 ∈ X_G
      else G.Adj u.1 v.1
    symm := ⟨fun u v h => by
      by_cases hu : u.1 = r₀ <;> by_cases hv : v.1 = r₀
      · simp [hu, hv, hr₀_notXG] at h
      · simpa [hu, hv] using h
      · simpa [hu, hv] using h
      · simp only [hu, hv, ↓reduceIte] at h ⊢; exact h.symm⟩
    loopless := ⟨fun u h => by
      by_cases hu : u.1 = r₀
      · simp [hu, hr₀_notXG] at h
      · simp [hu] at h⟩
  }
  let Xstar : Finset ↥(Vstar : Set α) := Finset.univ.filter (fun u => u.1 ∈ X_G)
  have hr₀_notXstar : r₀S ∉ Xstar := by simp [Xstar, r₀S, hr₀_notXG]
  have hXstar_card : Xstar.card = X_G.card := by
    have himg : Xstar.image Subtype.val = X_G := by
      ext u; simp only [Finset.mem_image, Xstar, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx,
        fun hu => ⟨⟨u, hnotR_mem u (hP₀_notR u (hXG_sub_P₀ u hu))⟩, hu, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hr₀_adj : ∀ u : ↥(Vstar : Set α), Gstar.Adj r₀S u ↔ u ∈ Xstar := by
    intro u; simp [Gstar, r₀S, Xstar]
  have hGstar_off : ∀ u v : ↥(Vstar : Set α), u ≠ r₀S → v ≠ r₀S → (Gstar.Adj u v ↔ G.Adj u.1 v.1) := by
    intro u v hu hv
    have hu' : u.1 ≠ r₀ := fun h => hu (Subtype.ext h)
    have hv' : v.1 ≠ r₀ := fun h => hv (Subtype.ext h)
    simp [Gstar, hu', hv']
  -- Build `Pstar`.
  let Pstar : List ↥(Vstar : Set α) := P₀.pmap (fun u hu => ⟨u, hu⟩) (fun u hu => hnotR_mem u (hP₀_notR u hu))
  have hPstar_map : Pstar.map Subtype.val = P₀ := by
    simp [Pstar, List.map_pmap]
  have hPstar_mem : ∀ u : ↥(Vstar : Set α), u ∈ Pstar ↔ u.1 ∈ P₀ := by
    intro u; constructor
    · intro hu; rw [← hPstar_map]; exact List.mem_map_of_mem hu
    · intro hu; exact List.mem_pmap.mpr ⟨u.1, hu, Subtype.ext rfl⟩
  have hr₀_notPstar : r₀S ∉ Pstar := fun h => hRdisj r₀ hr₀R ((hPstar_mem r₀S).mp h)
  have hP₀nd : P₀.Nodup := by
    have := hC.2.1; rw [hCeq] at this
    exact (List.nodup_cons.mp this).2.of_map some
  have hP₀ch : P₀.IsChain G.Adj := by
    have hch := hC.2.2.1; rw [hCeq] at hch
    have hne : P₀.map some ≠ [] := by
      intro h0; have := hC.1; rw [hCeq, h0] at this; simp at this
    have htail := (ak3_isChain_cons_head_tail hne hch).2
    have haux : ∀ L : List α, (L.map some).IsChain (joinK1 G).Adj → L.IsChain G.Adj := by
      intro L; induction L with
      | nil => intro _; exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => intro _; exact List.isChain_singleton _
        | cons b s =>
          intro h; rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at h
          exact List.isChain_cons_cons.mpr ⟨(joinK1_adj_some_some G a b).mp h.1, ih h.2⟩
    exact haux P₀ htail
  have hPstar_nd : Pstar.Nodup := by
    have : (Pstar.map Subtype.val).Nodup := hPstar_map ▸ hP₀nd
    exact this.of_map Subtype.val
  have hPstar_ch : Pstar.IsChain Gstar.Adj := by
    have haux : ∀ (L : List ↥(Vstar : Set α)), (∀ u ∈ L, u ≠ r₀S) →
        (L.map Subtype.val).IsChain G.Adj → L.IsChain Gstar.Adj := by
      intro L; induction L with
      | nil => intro _ _; exact List.isChain_nil
      | cons a t ih =>
        intro hne hch; cases t with
        | nil => exact List.isChain_singleton _
        | cons b s =>
          have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
          exact List.isChain_cons_cons.mpr ⟨(hGstar_off a b (hne a List.mem_cons_self)
            (hne b (List.mem_cons_of_mem _ List.mem_cons_self))).mpr hab,
            ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hrest⟩
    exact haux Pstar (fun u hu h => hr₀_notPstar (h ▸ hu)) (hPstar_map ▸ hP₀ch)
  -- Component equivalence for every cut `S` avoiding `r₀S`, preserving `adjComp` and non-clique!
  have hcomp_equiv : ∀ (S : Finset ↥(Vstar : Set α)), r₀S ∉ S →
      let SG : Finset α := S.image Subtype.val
      ∃ (e : (G.induce ((SG : Set α)ᶜ)).ConnectedComponent ≃
          (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent),
        (∀ x : ↥(Vstar : Set α), x ∈ S → ∀ c,
          adjComp Gstar S x (e c) ↔ adjComp G SG x.1 c) ∧
        (∀ c, ¬ Gstar.IsClique {v : ↥(Vstar : Set α) | ∃ hv : v ∉ S,
            (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).connectedComponentMk ⟨v, hv⟩ = e c} →
          ¬ G.IsClique {v : α | ∃ hv : v ∉ SG,
            (G.induce ((SG : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}) := by
    intro S hr₀_notS SG
    have hR_disj_SG : ∀ r ∈ R, r ∉ SG := by
      intro r hr hSG
      obtain ⟨x, hxS, hxr⟩ := Finset.mem_image.mp hSG
      exact hne_notR x (fun h => hr₀_notS (h ▸ hxS)) (hxr ▸ hr)
    have hval_notS : ∀ x : ↥(Vstar : Set α), x ∉ S ↔ x.1 ∉ SG := by
      intro x; simp only [SG, Finset.mem_image, not_exists, not_and]
      exact ⟨fun h y hy hyx => h (Subtype.ext hyx ▸ hy), fun h hx => h x hx rfl⟩
    let GH := G.induce ((SG : Set α)ᶜ)
    let GS := Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)
    let Φ : ↥((SG : Set α)ᶜ) → ↥((S : Set ↥(Vstar : Set α))ᶜ) := fun x =>
      if hxR : x.1 ∈ R then ⟨r₀S, hr₀_notS⟩
      else ⟨⟨x.1, hnotR_mem x.1 hxR⟩, (hval_notS _).mpr x.2⟩
    let Ψ : ↥((S : Set ↥(Vstar : Set α))ᶜ) → ↥((SG : Set α)ᶜ) := fun y =>
      ⟨y.1.1, (hval_notS y.1).mp y.2⟩
    have hΦ_reach : ∀ a b : ↥((SG : Set α)ᶜ), GH.Adj a b → GS.Reachable (Φ a) (Φ b) := by
      intro a b hab
      by_cases haR : a.1 ∈ R <;> by_cases hbR : b.1 ∈ R
      · simp only [Φ, haR, hbR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      · simp only [Φ, haR, hbR, ↓reduceDIte]
        have hbXG : b.1 ∈ X_G := by
          rcases hRcomp a.1 haR b.1 hab with h1 | h2
          · exact (hbR h1).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨a.1, haR, hab.symm⟩⟩
        exact SimpleGraph.Adj.reachable (G := GS)
          ((hr₀_adj ⟨b.1, hnotR_mem b.1 hbR⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbXG⟩))
      · simp only [Φ, haR, hbR, ↓reduceDIte]
        have haXG : a.1 ∈ X_G := by
          rcases hRcomp b.1 hbR a.1 hab.symm with h1 | h2
          · exact (haR h1).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨b.1, hbR, hab⟩⟩
        exact SimpleGraph.Adj.reachable (G := GS)
          (((hr₀_adj ⟨a.1, hnotR_mem a.1 haR⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haXG⟩)).symm)
      · simp only [Φ, haR, hbR, ↓reduceDIte]
        have h1 : (⟨a.1, hnotR_mem a.1 haR⟩ : ↥(Vstar : Set α)) ≠ r₀S := fun h =>
          haR (congrArg Subtype.val h ▸ hr₀R)
        have h2 : (⟨b.1, hnotR_mem b.1 hbR⟩ : ↥(Vstar : Set α)) ≠ r₀S := fun h =>
          hbR (congrArg Subtype.val h ▸ hr₀R)
        exact SimpleGraph.Adj.reachable (G := GS) ((hGstar_off _ _ h1 h2).mpr hab)
    have hR_reach_GH : ∀ r₁ r₂ : α, (hr₁ : r₁ ∈ R) → (hr₂ : r₂ ∈ R) →
        GH.Reachable ⟨r₁, hR_disj_SG r₁ hr₁⟩ ⟨r₂, hR_disj_SG r₂ hr₂⟩ := by
      intro r₁ r₂ hr₁ hr₂
      obtain ⟨w⟩ := hRconn ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      have hlift : ∀ {x y : ↥(R : Set α)}, (G.induce (R : Set α)).Walk x y →
          GH.Reachable ⟨x.1, hR_disj_SG x.1 x.2⟩ ⟨y.1, hR_disj_SG y.1 y.2⟩ := by
        intro x y p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b _ hab _ ih =>
          have hadj : GH.Adj ⟨a.1, hR_disj_SG a.1 a.2⟩ ⟨b.1, hR_disj_SG b.1 b.2⟩ := hab
          exact hadj.reachable.trans ih
      exact hlift w
    have hΨ_reach : ∀ a b : ↥((S : Set ↥(Vstar : Set α))ᶜ), GS.Adj a b → GH.Reachable (Ψ a) (Ψ b) := by
      intro a b hab
      by_cases har : a.1 = r₀S
      · have hbXG : b.1.1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj b.1).mp (har ▸ hab))).2
        obtain ⟨rb, hrbR, hbrb⟩ := (Finset.mem_filter.mp hbXG).2
        have hrb_notSG : rb ∉ SG := hR_disj_SG rb hrbR
        have hstep2 : GH.Adj ⟨rb, hrb_notSG⟩ (Ψ b) := hbrb.symm
        have ha_eq : Ψ a = ⟨r₀, hR_disj_SG r₀ hr₀R⟩ := Subtype.ext (show (Ψ a).1 = r₀ from congrArg Subtype.val har)
        exact (ha_eq ▸ hR_reach_GH r₀ rb hr₀R hrbR).trans hstep2.reachable
      · by_cases hbr : b.1 = r₀S
        · have haXG : a.1.1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj a.1).mp (hbr ▸ hab.symm))).2
          obtain ⟨ra, hraR, hara⟩ := (Finset.mem_filter.mp haXG).2
          have hra_notSG : ra ∉ SG := hR_disj_SG ra hraR
          have hstep1 : GH.Adj (Ψ a) ⟨ra, hra_notSG⟩ := hara
          have hb_eq : Ψ b = ⟨r₀, hR_disj_SG r₀ hr₀R⟩ := Subtype.ext (show (Ψ b).1 = r₀ from congrArg Subtype.val hbr)
          exact hstep1.reachable.trans (hb_eq ▸ hR_reach_GH ra r₀ hraR hr₀R)
        · exact SimpleGraph.Adj.reachable (G := GH) ((hGstar_off a.1 b.1 har hbr).mp hab)
    have hΦ_walk : ∀ {x y}, GH.Reachable x y → GS.Reachable (Φ x) (Φ y) := by
      intro x y ⟨w⟩; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q _ hpq _ ih => exact (hΦ_reach p q hpq).trans ih
    have hΨ_walk : ∀ {x y}, GS.Reachable x y → GH.Reachable (Ψ x) (Ψ y) := by
      intro x y ⟨w⟩; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q _ hpq _ ih => exact (hΨ_reach p q hpq).trans ih
    let e : GH.ConnectedComponent ≃ GS.ConnectedComponent := {
      toFun := Quot.lift (fun x => GS.connectedComponentMk (Φ x))
        (fun _ _ hr => ConnectedComponent.eq.mpr (hΦ_walk hr))
      invFun := Quot.lift (fun y => GH.connectedComponentMk (Ψ y))
        (fun _ _ hr => ConnectedComponent.eq.mpr (hΨ_walk hr))
      left_inv := fun c => by
        rcases Quot.exists_rep c with ⟨x, rfl⟩
        change GH.connectedComponentMk (Ψ (Φ x)) = GH.connectedComponentMk x
        apply ConnectedComponent.eq.mpr
        by_cases hxR : x.1 ∈ R
        · simp only [Φ, hxR, ↓reduceDIte]
          exact hR_reach_GH r₀ x.1 hr₀R hxR
        · simp only [Φ, hxR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      right_inv := fun c => by
        rcases Quot.exists_rep c with ⟨y, rfl⟩
        change GS.connectedComponentMk (Φ (Ψ y)) = GS.connectedComponentMk y
        apply ConnectedComponent.eq.mpr
        by_cases hyR : y.1.1 ∈ R
        · have hyr : y.1 = r₀S := by by_contra hne; exact hne_notR y.1 hne hyR
          simp only [Ψ, Φ, hyR, ↓reduceDIte]
          exact (Subtype.ext hyr.symm : (⟨r₀S, hr₀_notS⟩ : ↥((S : Set ↥(Vstar : Set α))ᶜ)) = y) ▸
            SimpleGraph.Reachable.refl _
        · simp only [Ψ, Φ, hyR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
    }
    refine ⟨e, ?_, ?_⟩
    · intro x hxS c
      have hxr₀ : x ≠ r₀S := fun h => hr₀_notS (h ▸ hxS)
      constructor
      · rintro ⟨v, hvc, hxv⟩
        by_cases hvr : v.1 = r₀S
        · have hxXG : x.1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj x).mp (hvr ▸ hxv.symm))).2
          obtain ⟨r, hrR, hxr⟩ := (Finset.mem_filter.mp hxXG).2
          have hr_notSG : r ∉ SG := hR_disj_SG r hrR
          refine ⟨⟨r, hr_notSG⟩, ?_, hxr⟩
          apply e.injective
          rw [← hvc]
          change GS.connectedComponentMk (Φ ⟨r, hr_notSG⟩) = GS.connectedComponentMk v
          simp only [Φ, hrR, ↓reduceDIte]
          exact congrArg GS.connectedComponentMk (Subtype.ext hvr.symm)
        · refine ⟨Ψ v, ?_, (hGstar_off x v.1 hxr₀ hvr).mp hxv⟩
          have : e.symm (e c) = e.symm (GS.connectedComponentMk v) := congrArg e.symm hvc.symm
          rw [e.symm_apply_apply] at this; exact this.symm
      · rintro ⟨u, huc, hxu⟩
        refine ⟨Φ u, ?_, ?_⟩
        · rw [← huc]; rfl
        · by_cases huR : u.1 ∈ R
          · simp only [Φ, huR, ↓reduceDIte]
            have hxXG : x.1 ∈ X_G := by
              rcases hRcomp u.1 huR x.1 hxu.symm with h1 | h2
              · exact (hne_notR x hxr₀ h1).elim
              · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨u.1, huR, hxu⟩⟩
            exact ((hr₀_adj x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxXG⟩)).symm
          · simp only [Φ, huR, ↓reduceDIte]
            have hne : (⟨u.1, hnotR_mem u.1 huR⟩ : ↥(Vstar : Set α)) ≠ r₀S := fun h =>
              huR (congrArg Subtype.val h ▸ hr₀R)
            exact (hGstar_off x _ hxr₀ hne).mpr hxu
    · intro c hnc hcl
      apply hnc
      intro u hu v hv huv
      obtain ⟨huS, huc⟩ := hu
      obtain ⟨hvS, hvc⟩ := hv
      have hu' : u.1 ∈ {w : α | ∃ hw : w ∉ SG, GH.connectedComponentMk ⟨w, hw⟩ = c} := by
        refine ⟨(hval_notS u).mp huS, ?_⟩
        have := congrArg e.symm huc; rwa [e.symm_apply_apply] at this
      have hv' : v.1 ∈ {w : α | ∃ hw : w ∉ SG, GH.connectedComponentMk ⟨w, hw⟩ = c} := by
        refine ⟨(hval_notS v).mp hvS, ?_⟩
        have := congrArg e.symm hvc; rwa [e.symm_apply_apply] at this
      have hadjG : G.Adj u.1 v.1 := hcl hu' hv' (fun h => huv (Subtype.ext h))
      by_cases hur : u = r₀S
      · subst hur
        have hvXG : v.1 ∈ X_G := by
          rcases hRcomp r₀ hr₀R v.1 hadjG with h1 | h2
          · exact (hne_notR v huv.symm h1).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨r₀, hr₀R, hadjG.symm⟩⟩
        exact (hr₀_adj v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvXG⟩)
      · by_cases hvr : v = r₀S
        · subst hvr
          have huXG : u.1 ∈ X_G := by
            rcases hRcomp r₀ hr₀R u.1 hadjG.symm with h1 | h2
            · exact (hne_notR u huv h1).elim
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨r₀, hr₀R, hadjG⟩⟩
          exact ((hr₀_adj u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huXG⟩)).symm
        · exact (hGstar_off u v hur hvr).mpr hadjG
  -- `Gstar` connected (from `hcomp_equiv ∅`).
  have hP₀len2 : 2 ≤ P₀.length := by
    have := hC.1; rw [hCeq] at this; simp at this; omega
  have hNontriv : Nontrivial α := by
    have hcard : 2 ≤ Fintype.card α := hP₀len2.trans (List.Nodup.length_le_card hP₀nd)
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hGstar_conn : Gstar.Connected := by
    obtain ⟨e, _, _⟩ := hcomp_equiv ∅ (by simp)
    simp only [Finset.image_empty] at e
    have hsubG : Subsingleton (G.induce (((∅ : Finset α) : Set α)ᶜ)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
      obtain ⟨w⟩ := hconn x.1 y.1
      have hw : ∀ {a b : α}, G.Walk a b →
          (G.induce (((∅ : Finset α) : Set α)ᶜ)).Reachable ⟨a, by simp⟩ ⟨b, by simp⟩ := by
        intro a b p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q _ hpq _ ih =>
          have hadj' : (G.induce (((∅ : Finset α) : Set α)ᶜ)).Adj ⟨p, by simp⟩ ⟨q, by simp⟩ := hpq
          exact hadj'.reachable.trans ih
      exact SimpleGraph.ConnectedComponent.eq.mpr (hw w)
    have hsubS : Subsingleton (Gstar.induce (((∅ : Finset ↥(Vstar : Set α)) : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent :=
      e.symm.subsingleton
    have : Nonempty ↥(Vstar : Set α) := ⟨r₀S⟩
    refine ⟨fun u v => ?_⟩
    have heq : (Gstar.induce (((∅ : Finset ↥(Vstar : Set α)) : Set ↥(Vstar : Set α))ᶜ)).connectedComponentMk
        ⟨u, by simp⟩ =
      (Gstar.induce (((∅ : Finset ↥(Vstar : Set α)) : Set ↥(Vstar : Set α))ᶜ)).connectedComponentMk
        ⟨v, by simp⟩ := hsubS.elim _ _
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩
  -- Independence bound `hαstar`.
  have hαstar : ∀ I : Finset ↥(Vstar : Set α),
      Gstar.IsIndepSet (I : Set ↥(Vstar : Set α)) → I.card ≤ α_max := by
    intro I hI
    let IG : Finset α := I.image Subtype.val
    have hIG_card : IG.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
    have hIG_ind : G.IsIndepSet (IG : Set α) := by
      intro a ha b hb hab hadj
      obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hvI, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h => hab (congrArg Subtype.val h)
      by_cases hur : u = r₀S
      · subst hur
        have hvXG : v.1 ∈ X_G := by
          rcases hRcomp r₀ hr₀R v.1 hadj with h1 | h2
          · exact (hne_notR v huv.symm h1).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨r₀, hr₀R, hadj.symm⟩⟩
        exact hI huI hvI huv ((hr₀_adj v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvXG⟩))
      · by_cases hvr : v = r₀S
        · subst hvr
          have huXG : u.1 ∈ X_G := by
            rcases hRcomp r₀ hr₀R u.1 hadj.symm with h1 | h2
            · exact (hne_notR u huv h1).elim
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨r₀, hr₀R, hadj⟩⟩
          exact hI huI hvI huv (((hr₀_adj u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huXG⟩)).symm)
        · exact hI huI hvI huv ((hGstar_off u v hur hvr).mpr hadj)
    rw [← hIG_card]; exact hα IG hIG_ind
  -- Boosted independence bound on independent sets containing `r₀S` when `α(R) ≥ 2`!
  have hαstar_r₀ : (∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ ¬ G.Adj r₁ r₂) →
      ∀ I : Finset ↥(Vstar : Set α), r₀S ∈ I →
        Gstar.IsIndepSet (I : Set ↥(Vstar : Set α)) → I.card + 1 ≤ α_max := by
    rintro ⟨r₁, hr₁R, r₂, hr₂R, hr12, hn12⟩ I hr₀I hI
    let I0 : Finset α := (I.erase r₀S).image Subtype.val
    have hI0_card : I0.card = I.card - 1 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hr₀I]
    have hI0_notR : ∀ a ∈ I0, a ∉ R := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact hne_notR u (Finset.mem_erase.mp hu).1
    have hI0_not_adj_R : ∀ a ∈ I0, ∀ r ∈ R, ¬ G.Adj a r := by
      intro a ha r hr hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      have hu_ne : u ≠ r₀S := (Finset.mem_erase.mp hu).1
      have huI : u ∈ I := (Finset.mem_erase.mp hu).2
      have huXG : u.1 ∈ X_G := by
        rcases hRcomp r hr u.1 hadj.symm with h1 | h2
        · exact (hne_notR u hu_ne h1).elim
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, ⟨r, hr, hadj⟩⟩
      exact hI hr₀I huI hu_ne.symm ((hr₀_adj u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huXG⟩))
    have hJ_ind : G.IsIndepSet ((insert r₁ (insert r₂ I0) : Finset α) : Set α) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha0 <;> rcases hb with rfl | rfl | hb0
      · exact hab rfl
      · exact hn12 hadj
      · exact hI0_not_adj_R b hb0 a hr₁R hadj.symm
      · exact hn12 hadj.symm
      · exact hab rfl
      · exact hI0_not_adj_R b hb0 a hr₂R hadj.symm
      · exact hI0_not_adj_R a ha0 b hr₁R hadj
      · exact hI0_not_adj_R a ha0 b hr₂R hadj
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha0
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb0
        exact hI (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hv).2
          (fun h => hab (congrArg Subtype.val h))
          ((hGstar_off u v (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1).mpr hadj)
    have hJ_card : (insert r₁ (insert r₂ I0)).card = I.card + 1 := by
      have hr2_not : r₂ ∉ I0 := fun h => hI0_notR r₂ h hr₂R
      have hr1_not : r₁ ∉ insert r₂ I0 := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hr12, fun h => hI0_notR r₁ h hr₁R⟩
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨r₀S, hr₀I⟩
      rw [Finset.card_insert_of_notMem hr1_not, Finset.card_insert_of_notMem hr2_not, hI0_card]
      omega
    rw [← hJ_card]; exact hα _ hJ_ind
  -- `hscat`, `hconn_away`, `hnc_bound` all directly via `hcomp_equiv`!
  have hscat : ∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S →
      Nat.card (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent ≤ S.card + 1 := by
    intro S hr₀_notS
    obtain ⟨e, _, _⟩ := hcomp_equiv S hr₀_notS
    rw [← Nat.card_congr e]
    have hSG_card : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    rw [← hSG_card]
    exact (universal_toughness G hconn hTree (S.image Subtype.val)).1
  have hconn_away : ∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S → S.card < k →
      (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).Connected := by
    intro S hr₀_notS hSlt
    obtain ⟨e, _, _⟩ := hcomp_equiv S hr₀_notS
    have hSG_lt : (S.image Subtype.val).card < vertexConnectivity G := by
      rw [Finset.card_image_of_injective S Subtype.val_injective, hκ_eq]; exact hSlt
    have hconnG := connected_induce_compl_of_card_lt_vertexConnectivity hSG_lt
    have hsubG : Subsingleton (G.induce (((S.image Subtype.val) : Set α)ᶜ)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconnG x y)
    have hsubS : Subsingleton (Gstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent :=
      e.symm.subsingleton
    have : Nonempty ↥((S : Set ↥(Vstar : Set α))ᶜ) := ⟨⟨r₀S, hr₀_notS⟩⟩
    refine ⟨fun u v => SimpleGraph.ConnectedComponent.exact (hsubS.elim _ _)⟩
  have hnc_bound : ∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S → ∀ x ∈ S,
      (compNbhd Gstar S x).card + (nonCliqueCompNbhd Gstar S x).card ≤ k + 1 := by
    intro S hr₀_notS x hxS
    obtain ⟨e, hadj_e, hnc_e⟩ := hcomp_equiv S hr₀_notS
    let SG := S.image Subtype.val
    have h1 : (compNbhd Gstar S x).card ≤ (compNbhd G SG x.1).card := by
      have hsub : compNbhd Gstar S x ⊆ (compNbhd G SG x.1).image e := by
        intro c hc
        refine Finset.mem_image.mpr ⟨e.symm c, ?_, e.apply_symm_apply c⟩
        rw [mem_compNbhd, ← hadj_e x hxS (e.symm c), e.apply_symm_apply]
        exact mem_compNbhd.mp hc
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (nonCliqueCompNbhd Gstar S x).card ≤ (nonCliqueCompNbhd G SG x.1).card := by
      have hsub : nonCliqueCompNbhd Gstar S x ⊆ (nonCliqueCompNbhd G SG x.1).image e := by
        intro c hc
        have hc' := Finset.mem_filter.mp hc
        refine Finset.mem_image.mpr ⟨e.symm c, ?_, e.apply_symm_apply c⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_compNbhd, ← hadj_e x hxS (e.symm c), e.apply_symm_apply]
          exact mem_compNbhd.mp hc'.1
        · exact hnc_e (e.symm c) (by rw [e.apply_symm_apply]; exact hc'.2)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hbd := nonClique_component_nbhd_bound G hTree SG x.1 (Finset.mem_image_of_mem _ hxS)
    rw [hκ_eq] at hbd
    change (compNbhd G SG x.1).card + (nonCliqueCompNbhd G SG x.1).card ≤ k + 1 at hbd
    omega
  -- Lift any `Nodup` `Gstar`-chain `Q` to a `Nodup` `G`-chain of length `≥ Q.length` to prove `hnoLong`!
  have hnoLong_G : ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length := by
    intro Q hQnd hQch
    by_cases hQ2 : 2 ≤ Q.length
    · have hQne : Q ≠ [] := by intro h0; simp [h0] at hQ2
      let C' : List (Option α) := none :: Q.map some
      have hC' : IsSimpleCycle (joinK1 G) C' := by
        refine ⟨by simp [C']; omega, List.nodup_cons.mpr ⟨by simp, hQnd.map (Option.some_injective α)⟩, ?_, ?_⟩
        · refine ak3_isChain_cons_of_head (by simp [hQne]) ?_
            (ak3_isChain_map some (fun _ _ h => (joinK1_adj_some_some G _ _).mpr h) hQch)
          rw [List.head_map]; exact joinK1_adj_none_some G _
        · intro _
          rw [List.getLast_cons (by simp [hQne]), List.getLast_map, List.head_cons]
          exact joinK1_adj_some_none G _
      have hle := hmax C' hC'
      simp only [C', hCeq, List.length_cons, List.length_map] at hle; omega
    · have hP2 : 2 ≤ P₀.length := by
        have := hC.1; rw [hCeq] at this; simp at this; omega
      omega
  have hlift_off : ∀ (L : List ↥(Vstar : Set α)), (∀ u ∈ L, u ≠ r₀S) →
      L.IsChain Gstar.Adj → (L.map Subtype.val).IsChain G.Adj := by
    intro L; induction L with
    | nil => intro _ _; exact List.isChain_nil
    | cons a t ih =>
      intro hne hch; cases t with
      | nil => exact List.isChain_singleton _
      | cons b s =>
        have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
        exact List.isChain_cons_cons.mpr ⟨(hGstar_off a b (hne a List.mem_cons_self)
          (hne b (List.mem_cons_of_mem _ List.mem_cons_self))).mp hab,
          ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hrest⟩
  have hnoLong_star : ∀ Q : List ↥(Vstar : Set α),
      Q.Nodup → Q.IsChain Gstar.Adj → Q.length ≤ Pstar.length := by
    intro Q hQnd hQch
    have hPlen : Pstar.length = P₀.length := by
      have := congrArg List.length hPstar_map; simpa using this
    rw [hPlen]
    by_cases hr₀Q : r₀S ∈ Q
    · obtain ⟨L, R_s, hQeq⟩ := List.append_of_mem hr₀Q
      subst hQeq
      have hnd_app := List.nodup_append.mp hQnd
      have hnd_cons := List.nodup_cons.mp hnd_app.2.1
      have hL_notr : ∀ u ∈ L, u ≠ r₀S := fun u hu h => hnd_app.2.2 u hu r₀S List.mem_cons_self h
      have hR_notr : ∀ u ∈ R_s, u ≠ r₀S := fun u hu h => hnd_cons.1 (h ▸ hu)
      have hLch : (L.map Subtype.val).IsChain G.Adj :=
        hlift_off L hL_notr (isChain_of_append_l_bj hQch)
      have hRch_star : R_s.IsChain Gstar.Adj := by
        have hr := isChain_of_append_r_bj hQch
        cases R_s with
        | nil => exact List.isChain_nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hr).2
      have hRch : (R_s.map Subtype.val).IsChain G.Adj := hlift_off R_s hR_notr hRch_star
      have hL_notR : ∀ r ∈ R, r ∉ L.map Subtype.val := fun r hr hm => by
        obtain ⟨u, huL, rfl⟩ := List.mem_map.mp hm; exact hne_notR u (hL_notr u huL) hr
      have hR_notR : ∀ r ∈ R, r ∉ R_s.map Subtype.val := fun r hr hm => by
        obtain ⟨u, huR, rfl⟩ := List.mem_map.mp hm; exact hne_notR u (hR_notr u huR) hr
      have hLR_disj : ∀ a ∈ L.map Subtype.val, a ∉ R_s.map Subtype.val := fun a ha hb => by
        obtain ⟨u, huL, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hvR, hvu⟩ := List.mem_map.mp hb
        exact hnd_app.2.2 u huL v (List.mem_cons_of_mem _ hvR) (Subtype.ext hvu.symm)
      cases hL : L with
      | nil =>
        cases hR : R_s with
        | nil =>
          have hP2 : 2 ≤ P₀.length := by have := hC.1; rw [hCeq] at this; simp at this; omega
          simp; omega
        | cons b bs =>
          subst hR
          have hrb_adj : Gstar.Adj r₀S b := (List.isChain_cons_cons.mp (isChain_of_append_r_bj hQch)).1
          have hbXG : b.1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj b).mp hrb_adj)).2
          obtain ⟨rb, hrbR, hbrb⟩ := (Finset.mem_filter.mp hbXG).2
          let QG := rb :: (b :: bs).map Subtype.val
          have hQGnd : QG.Nodup := List.nodup_cons.mpr ⟨hR_notR rb hrbR, hnd_cons.2.map Subtype.val_injective⟩
          have hQGch : QG.IsChain G.Adj :=
            ak3_isChain_cons_of_head (by simp) (by simpa using hbrb.symm) hRch
          have hle := hnoLong_G QG hQGnd hQGch
          simp only [QG, List.length_append, List.length_cons, List.length_map, List.length_nil] at hle ⊢
          omega
      | cons a as =>
        have hLlen : L.length = as.length + 1 := by simp [hL]
        have hLne : L ≠ [] := hL ▸ List.cons_ne_nil a as
        have hLa_adj : Gstar.Adj (L.getLast hLne) r₀S :=
          adj_across_append_bj hQch hLne (List.cons_ne_nil _ _)
        have hLaXG : (L.getLast hLne).1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj _).mp hLa_adj.symm)).2
        obtain ⟨ra, hraR, hara⟩ := (Finset.mem_filter.mp hLaXG).2
        cases hR : R_s with
        | nil =>
          let QG := L.map Subtype.val ++ [ra]
          have hQGnd : QG.Nodup := List.nodup_append.mpr ⟨hnd_app.1.map Subtype.val_injective,
            List.nodup_singleton ra, fun x hx y hy h => hL_notR ra hraR ((List.mem_singleton.mp hy ▸ h) ▸ hx)⟩
          have hQGch : QG.IsChain G.Adj := isChain_append_adj_of hLch (List.isChain_singleton ra)
            (fun _ _ => by rw [List.getLast_map, List.head_singleton]; exact hara)
          have hle := hnoLong_G QG hQGnd hQGch
          simp only [QG, List.length_append, List.length_map, List.length_cons,
            List.length_nil] at hle ⊢; omega
        | cons b bs =>
          subst hR
          have hrb_adj : Gstar.Adj r₀S b := (List.isChain_cons_cons.mp (isChain_of_append_r_bj hQch)).1
          have hbXG : b.1 ∈ X_G := (Finset.mem_filter.mp ((hr₀_adj b).mp hrb_adj)).2
          obtain ⟨rb, hrbR, hbrb⟩ := (Finset.mem_filter.mp hbXG).2
          obtain ⟨M_R, hMR_ne, hMR_nd, hMR_ch, hMR_sub, hMR_h, hMR_l⟩ :=
            ak3_exists_chain_in_connected_set hRconn hraR hrbR
          have hMR_len : 1 ≤ M_R.length := List.length_pos_of_ne_nil hMR_ne
          let QG := L.map Subtype.val ++ M_R ++ (b :: bs).map Subtype.val
          have hQGnd : QG.Nodup := ak3_nodup_append_three
            (hnd_app.1.map Subtype.val_injective) hMR_nd (hnd_cons.2.map Subtype.val_injective)
            (fun x hx hm => hL_notR x (hMR_sub x hm) hx)
            hLR_disj
            (fun x hm hx => hR_notR x (hMR_sub x hm) hx)
          have hQGch : QG.IsChain G.Adj := by
            refine isChain_append_adj_of (isChain_append_adj_of hLch hMR_ch ?_) hRch ?_
            · intro _ _; rw [List.getLast_map, hMR_h]; exact hara
            · intro _ _
              rw [List.getLast_append_of_ne_nil _ hMR_ne, hMR_l, List.head_map, List.head_cons]
              exact hbrb.symm
          have hle := hnoLong_G QG hQGnd hQGch
          simp only [QG, List.length_append, List.length_map, List.length_cons] at hle ⊢; omega
    · have hQch_G := hlift_off Q (fun u hu h => hr₀Q (h ▸ hu)) hQch
      have hle := hnoLong_G (Q.map Subtype.val) (hQnd.map Subtype.val_injective) hQch_G
      simpa using hle
  have hXstar_mem_iff : ∀ u : ↥(Vstar : Set α), u ∈ Xstar ↔ u.1 ∈ X_G := fun u => by simp [Xstar]
  have hXstar_sub : Xstar ⊆ Pstar.toFinset := fun u hu =>
    List.mem_toFinset.mpr ((hPstar_mem u).mpr (hXG_sub_P₀ u.1 ((hXstar_mem_iff u).mp hu)))
  exact ⟨r₀, hr₀R, Gstar, r₀S, Xstar, Pstar, rfl, hr₀_notXstar, hXstar_card, hXstar_mem_iff, hXstar_sub,
    hr₀_adj, hGstar_off, hGstar_conn, hPstar_nd, hPstar_ch, hr₀_notPstar, hPstar_map, hαstar, hαstar_r₀,
    hscat, hconn_away, hnc_bound, hnoLong_star⟩

/-! ### Section 2A: Shared Zero-`hα` Linear Path/Segment Engine (`PathCore`) -/

private lemma ak3_nodup_two {β : Type*} {a b : β} (hab : a ≠ b) : [a, b].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton b⟩

private lemma ak3_nodup_three {β : Type*} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hab, hac], ak3_nodup_two hbc⟩

private lemma ak3_interleave_nodup_props {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hnd : (interleave Ts xs).Nodup) :
    xs.Nodup ∧
    (∀ (i : ℕ) (hi : i < Ts.length), Ts[i].Nodup) ∧
    (∀ (i j : ℕ) (hi : i < Ts.length) (hj : j < Ts.length), i ≠ j → ∀ u ∈ Ts[i], u ∉ Ts[j]) ∧
    (∀ (i : ℕ) (hi : i < Ts.length), ∀ u ∈ Ts[i], u ∉ xs) := by
  induction xs generalizing Ts with
  | nil =>
    cases Ts with
    | nil => simp at hlen
    | cons T t =>
      cases t with
      | nil =>
        simp only [interleave] at hnd
        refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
        · intro i hi; have : i = 0 := by simp at hi; omega
          subst this; simpa using hnd
        · intro i j hi hj hij; simp at hi hj; omega
        · intro _ _ _ _ hu; exact List.not_mem_nil hu
      | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases Ts with
    | nil => simp at hlen
    | cons T Tt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave] at hnd
      have ⟨hTnd, hxrest, hdisj⟩ := List.nodup_append.mp hnd
      have ⟨hx_notrest, hrest_nd⟩ := List.nodup_cons.mp hxrest
      have ⟨hxt_nd, hTt_nd, hTt_pair, hTt_notxt⟩ := ih hlen hrest_nd
      refine ⟨List.nodup_cons.mpr ⟨fun h => hx_notrest ((mem_interleave hlen x).mpr (Or.inr h)), hxt_nd⟩,
        ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hTnd
        | succ m => simpa using hTt_nd m (by simp at hi; omega)
      · intro i j hi hj hij u hui huj
        cases i with
        | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ n =>
            simp only [List.getElem_cons_zero] at hui
            simp only [List.getElem_cons_succ] at huj
            have hn : n < Tt.length := by simp at hj; omega
            exact hdisj u hui u (List.mem_cons_of_mem x
              ((mem_interleave hlen u).mpr (Or.inl ⟨Tt[n]'hn, List.getElem_mem hn, huj⟩))) rfl
        | succ m =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_succ] at hui
            simp only [List.getElem_cons_zero] at huj
            have hm : m < Tt.length := by simp at hi; omega
            exact hdisj u huj u (List.mem_cons_of_mem x
              ((mem_interleave hlen u).mpr (Or.inl ⟨Tt[m]'hm, List.getElem_mem hm, hui⟩))) rfl
          | succ n =>
            simp only [List.getElem_cons_succ] at hui huj
            exact hTt_pair m n (by simp at hi; omega) (by simp at hj; omega) (by omega) u hui huj
      · intro i hi u hui hux
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hui
          rcases List.mem_cons.mp hux with rfl | huxt
          · exact hdisj u hui u List.mem_cons_self rfl
          · exact hdisj u hui u (List.mem_cons_of_mem x ((mem_interleave hlen u).mpr (Or.inr huxt))) rfl
        | succ m =>
          simp only [List.getElem_cons_succ] at hui
          have hm : m < Tt.length := by simp at hi; omega
          rcases List.mem_cons.mp hux with rfl | huxt
          · exact hx_notrest ((mem_interleave hlen u).mpr (Or.inl ⟨Tt[m]'hm, List.getElem_mem hm, hui⟩))
          · exact hTt_notxt m hm u hui huxt

/-- Split `interleave Ts xs` around a middle segment `Ts[j]` (`2 ≤ j < xs.length`). -/
private lemma ak3_split_three_seg {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < xs.length) :
    ∃ (M R : List β) (hM : M ≠ []) (hR : R ≠ []),
      interleave Ts xs =
        (Ts[0]'(by omega)) ++ (xs[0]'(by omega)) ::
          (M ++ (xs[j - 1]'(by omega)) :: ((Ts[j]'(by omega)) ++ (xs[j]'hjlt) :: R)) ∧
      M.head hM = (Ts[1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M.getLast hM = (Ts[j - 1]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[j + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) := by
  obtain ⟨_, _, hsp0, _, _, _, _, hL0, _⟩ := ak3_split_one hlen hne (i := 0) (by omega)
  let Ts1 := Ts.drop 1
  let xs1 := xs.drop 1
  have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have hj1lt : j - 2 < xs1.length := by simp [xs1]; omega
  obtain ⟨hM, _, hsp1, hMh, hMl, _, _, _, _⟩ := ak3_split_one h1len h1ne (i := j - 2) hj1lt
  let TsJ := Ts1.drop (j - 2 + 1)
  let xsJ := xs1.drop (j - 2 + 1)
  have hTsJ_eq : TsJ = Ts.drop j := by simp only [TsJ, Ts1, List.drop_drop]; congr 1; omega
  have hxsJ_eq : xsJ = xs.drop j := by simp only [xsJ, xs1, List.drop_drop]; congr 1; omega
  have hJlen : TsJ.length = xsJ.length + 1 := by rw [hTsJ_eq, hxsJ_eq]; simp; omega
  have hJne : ∀ T ∈ TsJ, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop (hTsJ_eq ▸ hT))
  have h0J : 0 < xsJ.length := by rw [hxsJ_eq]; simp; omega
  obtain ⟨_, hR, hspJ, _, _, hRh, hRl, hJ0, _⟩ := ak3_split_one hJlen hJne (i := 0) h0J
  have hxs1_idx : xs1[j - 2]'hj1lt = xs[j - 1]'(by omega) := by
    simp only [xs1, List.getElem_drop]; congr 1; omega
  have hTs1_0 : Ts1[0]'(by omega) = Ts[1]'(by omega) := by simp [Ts1]
  have hTs1_j2 : Ts1[j - 2]'(by omega) = Ts[j - 1]'(by omega) := by
    simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTsJ_0 : TsJ[0]'(by omega) = Ts[j]'(by omega) := by simp [hTsJ_eq]
  have hxsJ_0 : xsJ[0]'h0J = xs[j]'hjlt := by simp [hxsJ_eq]
  have hTsJ_1 : TsJ[1]'(by omega) = Ts[j + 1]'(by omega) := by simp [hTsJ_eq]
  have hTsJ_last : TsJ[xsJ.length]'(by omega) = Ts[xs.length]'(by omega) := by
    simp only [hTsJ_eq, hxsJ_eq, List.getElem_drop, List.length_drop]; congr 1; omega
  refine ⟨interleave (Ts1.take (j - 2 + 1)) (xs1.take (j - 2)),
    interleave (TsJ.drop 1) (xsJ.drop 1), hM, hR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp0, hL0 rfl]
    change Ts[0] ++ xs[0] :: interleave Ts1 xs1 = _
    rw [hsp1, hxs1_idx]
    change Ts[0] ++ xs[0] :: (_ ++ xs[j - 1] :: interleave TsJ xsJ) = _
    rw [hspJ, hJ0 rfl, hTsJ_0, hxsJ_0]
  · simpa only [hTs1_0] using hMh
  · simpa only [hTs1_j2] using hMl
  · simpa only [hTsJ_1] using hRh
  · simpa only [hTsJ_last] using hRl

/-- Shared linear path-and-separator core used across Case C, Case A, Subcase B1(b), Subcase B2
(`B2Setup`), and the `All-Cliques ⇒ False` / `c(H - V(C)) = 1` reductions. Requires ZERO `hα`
and ZERO `tree`. Notice `hnoLong` only requires `r₀ ∉ Q ∨ P₀.toFinset ⊆ Q.toFinset` so Subcase
B1(b)'s virtual graph `G_virt` instantiates `PathCore` directly with zero callback boilerplate! -/
structure PathCore (β : Type*) [Fintype β] [DecidableEq β] where
  G : SimpleGraph β
  r₀ : β
  X_G : Finset β
  P₀ : List β
  m : ℕ
  hm2 : 2 ≤ m
  hXcard : X_G.card = m
  hr₀X : r₀ ∉ X_G
  hr₀_adj : ∀ u, G.Adj r₀ u ↔ u ∈ X_G
  hr₀_notP₀ : r₀ ∉ P₀
  hP₀_nd : P₀.Nodup
  hP₀_ch : P₀.IsChain G.Adj
  hP₀_len2 : 2 ≤ P₀.length
  hXsub : X_G ⊆ P₀.toFinset
  hnoLong : ∀ Q : List β, Q.Nodup → Q.IsChain G.Adj →
    (r₀ ∉ Q ∨ P₀.toFinset ⊆ Q.toFinset) → Q.length ≤ P₀.length

namespace PathCore

variable {β : Type*} [Fintype β] [DecidableEq β]

def IsValid (C : PathCore β) (P : List β) : Prop :=
  P.Nodup ∧ P.IsChain C.G.Adj ∧ P.toFinset = C.P₀.toFinset

private lemma valid_P₀ (C : PathCore β) : C.IsValid C.P₀ :=
  ⟨C.hP₀_nd, C.hP₀_ch, rfl⟩

private lemma valid_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.length = C.P₀.length := by
  have h1 := List.toFinset_card_of_nodup hP.1
  have h2 := List.toFinset_card_of_nodup C.hP₀_nd
  rw [hP.2.2] at h1; omega

private lemma valid_len2 (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    2 ≤ P.length := by rw [C.valid_len hP]; exact C.hP₀_len2

private lemma valid_ne_nil (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P ≠ [] := List.ne_nil_of_length_pos (by have := C.valid_len2 hP; omega)

private lemma valid_mem_iff (C : PathCore β) {P Q : List β} (hP : C.IsValid P) (hQ : C.IsValid Q)
    (u : β) : u ∈ P ↔ u ∈ Q := by
  rw [← List.mem_toFinset, hP.2.2, ← hQ.2.2, List.mem_toFinset]

private lemma valid_noLong (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {Q : List β} (hQnd : Q.Nodup) (hQch : Q.IsChain C.G.Adj)
    (hcov : C.r₀ ∉ Q ∨ ∀ u ∈ P, u ∈ Q) : Q.length ≤ P.length := by
  rw [C.valid_len hP]
  refine C.hnoLong Q hQnd hQch ?_
  rcases hcov with hr | hsub
  · exact Or.inl hr
  · refine Or.inr (fun u hu => List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp (hP.2.2.symm ▸ hu))))

private lemma valid_contradiction (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {Q : List β} (hQnd : Q.Nodup) (hQch : Q.IsChain C.G.Adj)
    (hcov : C.r₀ ∉ Q ∨ ∀ u ∈ P, u ∈ Q) (hlt : P.length < Q.length) : False :=
  Nat.not_le_of_lt hlt (C.valid_noLong hP hQnd hQch hcov)

private lemma valid_r₀_not_mem (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.r₀ ∉ P := fun h => C.hr₀_notP₀ (List.mem_toFinset.mp (hP.2.2 ▸ List.mem_toFinset.mpr h))

private lemma valid_X_sub (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.X_G ⊆ P.toFinset := hP.2.2.symm ▸ C.hXsub

private lemma reverse_valid (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.IsValid P.reverse :=
  ⟨List.nodup_reverse.mpr hP.1, isChain_reverse_of hP.2.1, by simp [hP.2.2]⟩

private lemma xs_nodup (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (P.filter (fun u => decide (u ∈ C.X_G))).Nodup := hP.1.filter _

private lemma xs_mem (C : PathCore β) {P : List β} (hP : C.IsValid P) (u : β) :
    u ∈ P.filter (fun z => decide (z ∈ C.X_G)) ↔ u ∈ C.X_G := by
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (C.valid_X_sub hP h), h⟩⟩

private lemma xs_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := by
  have htf : (P.filter (fun u => decide (u ∈ C.X_G))).toFinset = C.X_G := by
    ext u; simp only [List.mem_toFinset]; exact C.xs_mem hP u
  have hc := List.toFinset_card_of_nodup (C.xs_nodup hP)
  rw [htf, C.hXcard] at hc
  exact hc.symm

private lemma Ts_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (splitByX C.X_G P).length = C.m + 1 := by
  rw [splitByX_length, C.xs_len hP]

private lemma head_not_X (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.head (C.valid_ne_nil hP) ∉ C.X_G := by
  intro hx
  have hnd : (C.r₀ :: P).Nodup := List.nodup_cons.mpr ⟨C.valid_r₀_not_mem hP, hP.1⟩
  have hch : (C.r₀ :: P).IsChain C.G.Adj :=
    ak3_isChain_cons_of_head (C.valid_ne_nil hP) ((C.hr₀_adj _).mpr hx) hP.2.1
  exact C.valid_contradiction hP hnd hch (Or.inr fun u hu => List.mem_cons_of_mem _ hu) (by simp)

private lemma last_not_X (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.getLast (C.valid_ne_nil hP) ∉ C.X_G := by
  have h := C.head_not_X (C.reverse_valid hP)
  rwa [List.head_reverse] at h

private lemma no_consec_X (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i + 1 < P.length) : ¬ (P[i] ∈ C.X_G ∧ P[i + 1] ∈ C.X_G) := by
  rintro ⟨hiX, hi1X⟩
  let L1 := P.take (i + 1)
  let L2 := P.drop (i + 1)
  have hPeq : P = L1 ++ L2 := (List.take_append_drop (i + 1) P).symm
  have hL1ne : L1 ≠ [] := by intro h; have := congrArg List.length h; simp [L1] at this; exact C.valid_ne_nil hP this
  have hL2ne : L2 ≠ [] := by intro h; have := congrArg List.length h; simp [L2] at this; omega
  have hL1last : L1.getLast hL1ne = P[i] := by
    rw [List.getLast_eq_getElem]; simp only [L1, List.getElem_take, List.length_take]; congr 1; omega
  have hL2head : L2.head hL2ne = P[i + 1] := by rw [List.head_eq_getElem]; simp [L2]
  have hPnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hL1ch : L1.IsChain C.G.Adj := isChain_of_append_l_bj (hPeq ▸ hP.2.1)
  have hL2ch : L2.IsChain C.G.Adj := isChain_of_append_r_bj (hPeq ▸ hP.2.1)
  have hnd : (L1 ++ C.r₀ :: L2).Nodup := List.nodup_append.mpr ⟨hPnd.1,
    List.nodup_cons.mpr ⟨fun h => C.valid_r₀_not_mem hP (hPeq ▸ List.mem_append_right _ h), hPnd.2.1⟩,
    fun a ha b hb h => by
      subst h
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact C.valid_r₀_not_mem hP (hPeq ▸ List.mem_append_left _ ha)
      · exact hPnd.2.2 a ha a hb2 rfl⟩
  have hch : (L1 ++ C.r₀ :: L2).IsChain C.G.Adj :=
    isChain_append_adj_of hL1ch
      (ak3_isChain_cons_of_head hL2ne ((C.hr₀_adj _).mpr (hL2head ▸ hi1X)) hL2ch)
      (fun _ _ => by rw [hL1last, List.head_cons]; exact ((C.hr₀_adj _).mpr hiX).symm)
  have hcov : ∀ u ∈ P, u ∈ L1 ++ C.r₀ :: L2 := fun u hu => by
    rcases List.mem_append.mp (hPeq ▸ hu) with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  have hlen : P.length < (L1 ++ C.r₀ :: L2).length := by
    have := congrArg List.length hPeq; simp at this ⊢; omega
  exact C.valid_contradiction hP hnd hch (Or.inr hcov) hlen

private lemma Ts_ne (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    ∀ T ∈ splitByX C.X_G P, T ≠ [] := by
  have haux : ∀ (n : ℕ) (L : List β), L.length = n →
      (∀ hL : L ≠ [], L.head hL ∉ C.X_G) →
      (∀ hL : L ≠ [], L.getLast hL ∉ C.X_G) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), ¬ (L[i] ∈ C.X_G ∧ L[i + 1] ∈ C.X_G)) →
      L ≠ [] → ∀ T ∈ splitByX C.X_G L, T ≠ [] := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro L hLn hh hl hnc hLne
      cases L with
      | nil => exact (hLne rfl).elim
      | cons a t =>
        have ha : a ∉ C.X_G := hh (List.cons_ne_nil a t)
        cases t with
        | nil =>
          intro T hT; simp only [splitByX, ha, ↓reduceIte, List.mem_singleton] at hT
          rw [hT]; exact List.cons_ne_nil _ _
        | cons b s =>
          by_cases hbX : b ∈ C.X_G
          · have hsne : s ≠ [] := by
              intro h0; subst h0; exact hl (List.cons_ne_nil a [b]) (by simpa using hbX)
            have hshead : ∀ hs' : s ≠ [], s.head hs' ∉ C.X_G := by
              intro hs' hsX; cases s with
              | nil => exact (hs' rfl).elim
              | cons c cs => exact hnc 1 (by simp) ⟨hbX, by simpa using hsX⟩
            have hslast : ∀ hs' : s ≠ [], s.getLast hs' ∉ C.X_G := fun hs' => by
              have := hl (List.cons_ne_nil a (b :: s))
              rwa [List.getLast_cons (List.cons_ne_nil b s), List.getLast_cons hs'] at this
            have ihs := ih s.length (by simp only [List.length_cons] at hLn; omega) s rfl
              hshead hslast (fun i hi => hnc (i + 2) (by simp; omega)) hsne
            have hstep : splitByX C.X_G (a :: b :: s) = [a] :: splitByX C.X_G s := by
              simp [splitByX, ha, hbX]
            rw [hstep]; intro T hT
            rcases List.mem_cons.mp hT with rfl | hTs
            · exact List.cons_ne_nil _ _
            · exact ihs T hTs
          · have iht := ih (b :: s).length (by simp only [List.length_cons] at hLn ⊢; omega) (b :: s) rfl
              (fun _ => by simpa using hbX)
              (fun h => by have := hl (List.cons_ne_nil a (b :: s)); rwa [List.getLast_cons h] at this)
              (fun i hi => hnc (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
              (List.cons_ne_nil b s)
            cases hsp : splitByX C.X_G (b :: s) with
            | nil => exact (splitByX_ne_nil C.X_G (b :: s) hsp).elim
            | cons T0 Tr =>
              have hstep : splitByX C.X_G (a :: b :: s) = (a :: T0) :: Tr := by
                change (if a ∈ C.X_G then [] :: splitByX C.X_G (b :: s)
                  else match splitByX C.X_G (b :: s) with | [] => [[a]] | u :: us => (a :: u) :: us) = _
                simp only [ha, ↓reduceIte, hsp]
              rw [hstep]; intro T hT
              rcases List.mem_cons.mp hT with rfl | hTr
              · exact List.cons_ne_nil _ _
              · exact iht T (hsp ▸ List.mem_cons_of_mem T0 hTr)
  exact haux P.length P rfl (fun _ => C.head_not_X hP) (fun _ => C.last_not_X hP)
    (fun _ hi => C.no_consec_X hP hi) (C.valid_ne_nil hP)

private lemma Ts_nodup (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i < (splitByX C.X_G P).length) : (splitByX C.X_G P)[i].Nodup :=
  (ak3_interleave_nodup_props (splitByX_length C.X_G P)
    ((interleave_splitByX C.X_G P).symm ▸ hP.1)).2.1 i hi

private lemma Ts_pair_disj (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i j : ℕ} (hi : i < (splitByX C.X_G P).length) (hj : j < (splitByX C.X_G P).length)
    (hij : i ≠ j) {u : β} (hui : u ∈ (splitByX C.X_G P)[i]) : u ∉ (splitByX C.X_G P)[j] :=
  (ak3_interleave_nodup_props (splitByX_length C.X_G P)
    ((interleave_splitByX C.X_G P).symm ▸ hP.1)).2.2.1 i j hi hj hij u hui

private lemma Ts_chain (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i < (splitByX C.X_G P).length) : (splitByX C.X_G P)[i].IsChain C.G.Adj :=
  (ak3_interleave_isChain_decomp (splitByX_length C.X_G P) (C.Ts_ne hP)
    ((interleave_splitByX C.X_G P).symm ▸ hP.2.1)).1 i hi

private lemma Ts_adj_xs (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i < (P.filter (fun u => decide (u ∈ C.X_G))).length) :
    C.G.Adj
      (((splitByX C.X_G P)[i]'(by rw [splitByX_length]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi) ∧
    C.G.Adj
      ((P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi)
      (((splitByX C.X_G P)[i + 1]'(by rw [splitByX_length]; omega)).head
        (C.Ts_ne hP _ (List.getElem_mem _))) :=
  (ak3_interleave_isChain_decomp (splitByX_length C.X_G P) (C.Ts_ne hP)
    ((interleave_splitByX C.X_G P).symm ▸ hP.2.1)).2 i hi

private lemma Ts_mem_P (C : PathCore β) {P : List β} (_hP : C.IsValid P)
    {T : List β} (hT : T ∈ splitByX C.X_G P) {u : β} (hu : u ∈ T) : u ∈ P := by
  rw [← interleave_splitByX C.X_G P]
  exact (mem_interleave (splitByX_length C.X_G P) u).mpr (Or.inl ⟨T, hT, hu⟩)

private lemma Ts_not_r₀ (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {T : List β} (hT : T ∈ splitByX C.X_G P) {u : β} (hu : u ∈ T) : u ≠ C.r₀ :=
  fun h => C.valid_r₀_not_mem hP (h ▸ C.Ts_mem_P hP hT hu)

private lemma splitByX_reverse (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    splitByX C.X_G P.reverse = (splitByX C.X_G P).reverse.map List.reverse ∧
    P.reverse.filter (fun u => decide (u ∈ C.X_G)) =
      (P.filter (fun u => decide (u ∈ C.X_G))).reverse := by
  have hrev : P.reverse = interleave ((splitByX C.X_G P).reverse.map List.reverse)
      (P.filter (fun u => decide (u ∈ C.X_G))).reverse := by
    rw [← interleave_reverse (splitByX_length C.X_G P), interleave_splitByX]
  have hlen : ((splitByX C.X_G P).reverse.map List.reverse).length =
      (P.filter (fun u => decide (u ∈ C.X_G))).reverse.length + 1 := by
    simp [splitByX_length]
  have hxs : ∀ x ∈ (P.filter (fun u => decide (u ∈ C.X_G))).reverse, x ∈ C.X_G := fun x hx =>
    (C.xs_mem hP x).mp (List.mem_reverse.mp hx)
  have hTs : ∀ T ∈ (splitByX C.X_G P).reverse.map List.reverse, ∀ u ∈ T, u ∉ C.X_G := by
    intro T hT u hu
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
    exact splitByX_disjoint_X C.X_G P S (List.mem_reverse.mp hS) u (List.mem_reverse.mp hu)
  rw [hrev]
  exact splitByX_interleave C.X_G hlen hxs hTs

private lemma not_adj_head0_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {w : β} (hwP : w ∉ P) :
    ¬ C.G.Adj (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head
      (C.Ts_ne hP _ (List.getElem_mem _))) w := by
  intro hadj
  have hPeq : P = interleave (splitByX C.X_G P) (P.filter (fun u => decide (u ∈ C.X_G))) :=
    (interleave_splitByX C.X_G P).symm
  obtain ⟨hI, hIh, _⟩ := ak3_interleave_ne_nil_head_last (splitByX_length C.X_G P) (C.Ts_ne hP)
  have hPh : P.head (C.valid_ne_nil hP) =
      ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)) := by
    simpa only [← hPeq] using hIh
  have hnd : (w :: P).Nodup := List.nodup_cons.mpr ⟨hwP, hP.1⟩
  have hch : (w :: P).IsChain C.G.Adj :=
    ak3_isChain_cons_of_head (C.valid_ne_nil hP) (hPh ▸ hadj.symm) hP.2.1
  exact C.valid_contradiction hP hnd hch (Or.inr fun u hu => List.mem_cons_of_mem _ hu) (by simp)

/-- Segment tails are pairwise non-adjacent (`I_R(P)` independence core). -/
private lemma tails_nonadj (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {a b : ℕ} (hab : a < b) (hb : b < (splitByX C.X_G P).length) :
    ¬ C.G.Adj
      (((splitByX C.X_G P)[a]'(by omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX C.X_G P)[b]'hb).getLast (C.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  have hr₀P : C.r₀ ∉ P := C.valid_r₀_not_mem hP
  by_cases hbx : b < xs.length
  · obtain ⟨L, M, R, hL, hM, hR, hsp, _, hLl, _, hMl, _, _, _, _, _⟩ :=
      ak3_split_two hlen (C.Ts_ne hP) hab hbx
    have hPsplit : P = L ++ xs[a] :: (M ++ xs[b] :: R) := hPeq.trans hsp
    have hxa_r : C.G.Adj xs[a] C.r₀ :=
      ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
    have hxb_r : C.G.Adj C.r₀ xs[b] :=
      (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
    have hnd_all := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hnd2 := List.nodup_cons.mp hnd_all.2.1
    have hnd3 := List.nodup_append.mp hnd2.2
    have hnd4 := List.nodup_cons.mp hnd3.2.1
    have hch_L : L.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have hch_r1 := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
      (isChain_of_append_r_bj (hPsplit ▸ hP.2.1)))
    have hch_M : M.IsChain C.G.Adj := isChain_of_append_l_bj hch_r1.2
    have hch_r2 := (ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hch_r1.2))
    let Q := (L ++ M.reverse) ++ [xs[a], C.r₀, xs[b]] ++ R
    have hQch : Q.IsChain C.G.Adj := by
      have hLM : (L ++ M.reverse).IsChain C.G.Adj :=
        isChain_append_adj_of hch_L (isChain_reverse_of hch_M) (fun _ _ => by
          rw [hLl, List.head_reverse, hMl]; exact hadj)
      have hmid : ([xs[a], C.r₀, xs[b]] : List β).IsChain C.G.Adj :=
        List.isChain_cons_cons.mpr ⟨hxa_r, List.isChain_cons_cons.mpr ⟨hxb_r, List.isChain_singleton _⟩⟩
      have h12 : ((L ++ M.reverse) ++ [xs[a], C.r₀, xs[b]]).IsChain C.G.Adj :=
        isChain_append_adj_of hLM hmid (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
            List.getLast_reverse, List.head_cons]
          have hxaMh : C.G.Adj xs[a] (M.head hM) := by
            simpa only [List.head_append_of_ne_nil hM] using hch_r1.1
          exact hxaMh.symm)
      exact isChain_append_adj_of h12 hch_r2.2 (fun _ _ => by
        simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        exact hch_r2.1)
    have hmid_nd : ([xs[a], C.r₀, xs[b]] : List β).Nodup := ak3_nodup_three
      (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
      (fun h => hnd2.1 (List.mem_append_right _ (h ▸ List.mem_cons_self)))
      (fun h => hr₀P (hPsplit ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ List.mem_cons_self)))))
    have hQnd : Q.Nodup := by
      have hLM_nd : (L ++ M.reverse).Nodup := List.nodup_append.mpr
        ⟨hnd_all.1, List.nodup_reverse.mpr hnd3.1, fun u hu v hv h => by
          subst h; exact hnd_all.2.2 u hu u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp hv))) rfl⟩
      refine ak3_nodup_append_three hLM_nd hmid_nd hnd4.2 ?_ ?_ ?_
      · intro u hu hmid
        rcases List.mem_cons.mp hmid with rfl | h1
        · rcases List.mem_append.mp hu with hL' | hM'
          · exact hnd_all.2.2 _ hL' _ List.mem_cons_self rfl
          · exact hnd2.1 (List.mem_append_left _ (List.mem_reverse.mp hM'))
        · rcases List.mem_cons.mp h1 with rfl | h2
          · rcases List.mem_append.mp hu with hL' | hM'
            · exact hr₀P (hPsplit ▸ List.mem_append_left _ hL')
            · exact hr₀P (hPsplit ▸ List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp hM'))))
          · have hux : u = xs[b] := List.mem_singleton.mp h2; subst hux
            rcases List.mem_append.mp hu with hL' | hM'
            · exact hnd_all.2.2 _ hL' _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
            · exact hnd3.2.2 _ (List.mem_reverse.mp hM') _ List.mem_cons_self rfl
      · intro u hu hR'
        rcases List.mem_append.mp hu with hL' | hM'
        · exact hnd_all.2.2 u hL' u (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))) rfl
        · exact hnd3.2.2 u (List.mem_reverse.mp hM') u (List.mem_cons_of_mem _ hR') rfl
      · intro u hmid hR'
        rcases List.mem_cons.mp hmid with rfl | h1
        · exact hnd2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hr₀P (hPsplit ▸ List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))))
          · exact hnd4.1 (List.mem_singleton.mp h2 ▸ hR')
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ L ++ xs[a] :: (M ++ xs[b] :: R) := hPsplit ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        · rcases List.mem_append.mp h3 with h4 | h5
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr h4)))
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact List.mem_append_right _ h6
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit; simp only [Q, List.length_append, List.length_reverse,
        List.length_cons, List.length_nil] at this ⊢; omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ
  · have hbTs : b < Ts.length := hb
    have hbe : b = xs.length := by omega
    subst hbe
    let L := interleave (Ts.take (a + 1)) (xs.take a)
    let R := interleave (Ts.drop (a + 1)) (xs.drop (a + 1))
    obtain ⟨hL, hR, hsp, _, hLl, hRh, hRl, _, _⟩ :=
      ak3_split_one hlen (C.Ts_ne hP) (by omega : a < xs.length)
    have hPsplit : P = L ++ xs[a] :: R := hPeq.trans hsp
    have hxa_r : C.G.Adj xs[a] C.r₀ :=
      ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
    have hnd1 := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hnd2 := List.nodup_cons.mp hnd1.2.1
    have hch_L : L.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have ⟨hxaR, hch_R⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    let Q := (L ++ R.reverse) ++ [xs[a], C.r₀]
    have hQch : Q.IsChain C.G.Adj := by
      have hLR : (L ++ R.reverse).IsChain C.G.Adj :=
        isChain_append_adj_of hch_L (isChain_reverse_of hch_R) (fun _ _ => by
          rw [hLl, List.head_reverse, hRl]; exact hadj)
      exact isChain_append_adj_of hLR (List.isChain_cons_cons.mpr ⟨hxa_r, List.isChain_singleton _⟩)
        (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hR),
            List.getLast_reverse, List.head_cons]
          exact hxaR.symm)
    have hQnd : Q.Nodup := by
      have hLR_nd : (L ++ R.reverse).Nodup := List.nodup_append.mpr
        ⟨hnd1.1, List.nodup_reverse.mpr hnd2.2, fun u hu v hv h => by
          subst h; exact hnd1.2.2 u hu u (List.mem_cons_of_mem _ (List.mem_reverse.mp hv)) rfl⟩
      have hxr_nd : ([xs[a], C.r₀] : List β).Nodup :=
        ak3_nodup_two (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
      refine List.nodup_append.mpr ⟨hLR_nd, hxr_nd, fun u hu v hv h => ?_⟩
      subst h
      rcases List.mem_cons.mp hv with rfl | h2
      · rcases List.mem_append.mp hu with hL' | hR'
        · exact hnd1.2.2 _ hL' _ List.mem_cons_self rfl
        · exact hnd2.1 (List.mem_reverse.mp hR')
      · have hur : u = C.r₀ := List.mem_singleton.mp h2; subst hur
        rcases List.mem_append.mp hu with hL' | hR'
        · exact hr₀P (hPsplit ▸ List.mem_append_left _ hL')
        · exact hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hR')))
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ L ++ xs[a] :: R := hPsplit ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr h3))
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit; simp only [Q, List.length_append, List.length_reverse,
        List.length_cons, List.length_nil] at this ⊢; omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ

/-- Right-tail independent set `I_R(P) := {r₀} ∪ {Ts[i].getLast : 0 ≤ i ≤ m}` (size `m + 2`,
disjoint from `X_G`). -/
private noncomputable def I_R (C : PathCore β) {P : List β} (hP : C.IsValid P) : Finset β :=
  insert C.r₀ (Finset.univ.image (fun i : Fin (splitByX C.X_G P).length =>
    (splitByX C.X_G P)[i.1].getLast (C.Ts_ne hP _ (List.getElem_mem i.2))))

private lemma I_R_spec (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.r₀ ∈ C.I_R hP ∧
    Disjoint (C.I_R hP) C.X_G ∧
    (C.I_R hP).card = C.m + 2 ∧
    C.G.IsIndepSet ((C.I_R hP : Finset β) : Set β) := by
  let Ts := splitByX C.X_G P
  let tailOf : Fin Ts.length → β := fun i => Ts[i.1].getLast (C.Ts_ne hP _ (List.getElem_mem i.2))
  have hinj : Function.Injective tailOf := fun i j hij => by
    by_contra hne
    have hmem_j : tailOf i ∈ Ts[j.1] := hij ▸ List.getLast_mem (C.Ts_ne hP _ (List.getElem_mem j.2))
    exact C.Ts_pair_disj hP i.2 j.2 (fun h => hne (Fin.ext h)) (List.getLast_mem _) hmem_j
  have hnotr₀ : C.r₀ ∉ Finset.univ.image tailOf := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact C.Ts_not_r₀ hP (List.getElem_mem i.2) (List.getLast_mem _) hi
  have hdisjX : Disjoint (C.I_R hP) C.X_G := by
    rw [Finset.disjoint_left]; intro u hu huX
    rcases Finset.mem_insert.mp hu with rfl | hm
    · exact C.hr₀X huX
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact splitByX_disjoint_X C.X_G P Ts[i.1] (List.getElem_mem i.2) _ (List.getLast_mem _) huX
  have hcard : (C.I_R hP).card = C.m + 2 := by
    change (insert C.r₀ (Finset.univ.image tailOf)).card = C.m + 2
    rw [Finset.card_insert_of_notMem hnotr₀, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, C.Ts_len hP]
  have hind : C.G.IsIndepSet ((C.I_R hP : Finset β) : Set β) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact huv rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
      exact splitByX_disjoint_X C.X_G P Ts[j.1] (List.getElem_mem j.2) _ (List.getLast_mem _)
        ((C.hr₀_adj _).mp hadj)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
      exact splitByX_disjoint_X C.X_G P Ts[i.1] (List.getElem_mem i.2) _ (List.getLast_mem _)
        ((C.hr₀_adj _).mp hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
      rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => huv (congrArg tailOf (Fin.ext h))) with h | h
      · exact C.tails_nonadj hP h j.2 hadj
      · exact C.tails_nonadj hP h i.2 hadj.symm
  exact ⟨Finset.mem_insert_self _ _, hdisjX, hcard, hind⟩

private lemma heads_nonadj (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {a b : ℕ} (hab : a < b) (hb : b < (splitByX C.X_G P).length) :
    ¬ C.G.Adj
      (((splitByX C.X_G P)[a]'(by omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX C.X_G P)[b]'hb).head (C.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  have hrev := C.reverse_valid hP
  have hsp := (C.splitByX_reverse hP).1
  let Ts := splitByX C.X_G P
  have hlen : Ts.length = C.m + 1 := C.Ts_len hP
  have hrev_len : (splitByX C.X_G P.reverse).length = C.m + 1 := C.Ts_len hrev
  have hb_lt : b < Ts.length := hb
  have hb' : C.m - b < C.m - a := by omega
  have ha' : C.m - a < (splitByX C.X_G P.reverse).length := by omega
  have hget : ∀ (r : ℕ) (hr : r < Ts.length),
      ((splitByX C.X_G P.reverse)[C.m - r]'(by omega)).getLast
        (C.Ts_ne hrev _ (List.getElem_mem _)) =
      (Ts[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)) := by
    intro r hr
    have hidx : (splitByX C.X_G P.reverse)[C.m - r]'(by omega) = (Ts[r]'hr).reverse := by
      simp only [hsp, List.getElem_map, List.getElem_reverse]
      congr 2; change (Ts.length - 1 - (C.m - r)) = r; omega
    simp only [hidx, List.getLast_reverse]
  have h1 := C.tails_nonadj hrev hb' ha'
  rw [hget b hb_lt, hget a (by omega)] at h1
  exact h1 hadj.symm

/-- Formula F1 (zero `hα`): `Ts[0].head` is never adjacent to `Ts[j].getLast` (`1 ≤ j ≤ m`). -/
private lemma not_adj_head0_last_pos (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < (splitByX C.X_G P).length) :
    ¬ C.G.Adj
      (((splitByX C.X_G P)[0]'(by omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX C.X_G P)[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  have hr₀P : C.r₀ ∉ P := C.valid_r₀_not_mem hP
  by_cases hjx : j < xs.length
  · let L := interleave (Ts.take (j + 1)) (xs.take j)
    let R := interleave (Ts.drop (j + 1)) (xs.drop (j + 1))
    obtain ⟨hL, hR, hsp, hLh, hLl, _, _, _, _⟩ := ak3_split_one hlen (C.Ts_ne hP) hjx
    have hPsplit : P = L ++ xs[j] :: R := hPeq.trans hsp
    have hnd1 := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hnd2 := List.nodup_cons.mp hnd1.2.1
    have hch_L : L.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have ⟨hxjR, hch_R⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    -- Wait: `[r₀, xs[j]] ++ R` needs `a_0 ~ b_j`, which closes `L` into a cycle!
    -- Specifically, `L = Ts[0] ++ xs[0] :: M`, so `M.reverse ++ [xs[0]] ++ Ts[0].reverse ++ ...`?
    -- NO! Even simpler: `L = Ts[0] ++ xs[0] :: M`!
    -- `Q := [C.r₀, xs[0]] ++ M ++ Ts[0] ++ [xs[j]]`? No, `xs[0] ~ M.head`, `M.last = b_j ~ a_0 = Ts[0].head`, `Ts[0].last = b_0 ~ xs[0]`!
    -- YES!! `Q := (L_tail ++ Ts[0])`! Actually: `L = Ts[0] ++ xs[0] :: M` ⇒
    -- `[C.r₀, xs[j]] ++ R` attaches to `L` at `b_j`? No, use `xs[0] ~ r₀ ~ xs[j]`:
    -- **`Q := M.reverse ++ [xs[0], C.r₀, xs[j]] ++ R`** misses `Ts[0]`!
    -- CORRECT F1 FORMULA: `Q := Ts[0].reverse ++ [xs[0]]`? No:
    -- `P = Ts[0] ++ xs[0] :: (M ++ xs[j] :: R)` (`M = T_1 ... T_j`, `M.head = a_1 ~ xs[0]`, `M.last = b_j ~ a_0`)!
    -- **`Q := [C.r₀, xs[0]] ++ Ts[0].reverse ++ M.reverse ++ [xs[j]]`** — `Ts[0].reverse.last = a_0 ~ b_j = M.reverse.head`, `M.reverse.last = a_1 ~ xs[0]` (already used!)!
    -- Wait: `b_j` is adjacent to `xs[j]` AND `a_0`! And `a_0` is at the front!
    -- So **`Q := [C.r₀, xs[j]]`? NO! `Q := M ++ Ts[0] ++ [xs[0], C.r₀, xs[j]] ++ R`!!**
    -- CHECK EVERY EDGE OF `Q := M ++ Ts[0] ++ [xs[0], C.r₀, xs[j]] ++ R`:
    -- 1. `M.last = b_j ~ a_0 = Ts[0].head` (our hypothesis `hadj.symm`!)
    -- 2. `Ts[0].last = b_0 ~ xs[0]` (from `P`!)
    -- 3. `xs[0] ~ r₀ ~ xs[j]` (`C.hr₀_adj`!)
    -- 4. `xs[j] ~ R.head` (from `P`!)
    -- BOOM!! ONE FORMULA FOR ALL `1 ≤ j < m`!
    obtain ⟨L0, M, R2, hL0, hM, hR2, hsp2, hL0h, hL0l, _, hMl, _, _, h0eq, _, _⟩ :=
      ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := j) (by omega) hjx
    have hPsplit2 : P = L0 ++ xs[0] :: (M ++ xs[j] :: R2) := hPeq.trans hsp2
    have hndA := List.nodup_append.mp (hPsplit2 ▸ hP.1)
    have hndB := List.nodup_cons.mp hndA.2.1
    have hndC := List.nodup_append.mp hndB.2
    have hndD := List.nodup_cons.mp hndC.2.1
    have hch_L0 : L0.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit2 ▸ hP.2.1)
    have hL0_x0 : C.G.Adj (L0.getLast hL0) xs[0] :=
      adj_across_append_bj (hPsplit2 ▸ hP.2.1) hL0 (List.cons_ne_nil _ _)
    have hch_r1 := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
      (isChain_of_append_r_bj (hPsplit2 ▸ hP.2.1))).2
    have hch_M : M.IsChain C.G.Adj := isChain_of_append_l_bj hch_r1
    have ⟨hxjR2, hch_R2⟩ := ak3_isChain_cons_head_tail hR2 (isChain_of_append_r_bj hch_r1)
    have hx0_r : C.G.Adj xs[0] C.r₀ :=
      ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
    have hr_xj : C.G.Adj C.r₀ xs[j] :=
      (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
    let Q := (M ++ L0) ++ [xs[0], C.r₀, xs[j]] ++ R2
    have hQch : Q.IsChain C.G.Adj := by
      have hML : (M ++ L0).IsChain C.G.Adj :=
        isChain_append_adj_of hch_M hch_L0 (fun _ _ => by rw [hMl, hL0h]; exact hadj.symm)
      have hmid : ([xs[0], C.r₀, xs[j]] : List β).IsChain C.G.Adj :=
        List.isChain_cons_cons.mpr ⟨hx0_r, List.isChain_cons_cons.mpr ⟨hr_xj, List.isChain_singleton _⟩⟩
      have h12 : ((M ++ L0) ++ [xs[0], C.r₀, xs[j]]).IsChain C.G.Adj :=
        isChain_append_adj_of hML hmid (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hL0, List.head_cons]; exact hL0_x0)
      exact isChain_append_adj_of h12 hch_R2 (fun _ _ => by
        simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        exact hxjR2)
    have hmid_nd : ([xs[0], C.r₀, xs[j]] : List β).Nodup := ak3_nodup_three
      (fun h => hr₀P (hPsplit2 ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
      (fun h => hndB.1 (List.mem_append_right _ (h ▸ List.mem_cons_self)))
      (fun h => hr₀P (hPsplit2 ▸ List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ List.mem_cons_self)))))
    have hQnd : Q.Nodup := by
      have hML_nd : (M ++ L0).Nodup := List.nodup_append.mpr ⟨hndC.1, hndA.1, fun u hu v hv h => by
        subst h; exact hndA.2.2 u hv u (List.mem_cons_of_mem _ (List.mem_append_left _ hu)) rfl⟩
      refine ak3_nodup_append_three hML_nd hmid_nd hndD.2 ?_ ?_ ?_
      · intro u hu hmid
        rcases List.mem_cons.mp hmid with rfl | h1
        · rcases List.mem_append.mp hu with hM' | hL'
          · exact hndB.1 (List.mem_append_left _ hM')
          · exact hndA.2.2 _ hL' _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · rcases List.mem_append.mp hu with hM' | hL'
            · exact hr₀P (hPsplit2 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hM')))
            · exact hr₀P (hPsplit2 ▸ List.mem_append_left _ hL')
          · have hux : u = xs[j] := List.mem_singleton.mp h2; subst hux
            rcases List.mem_append.mp hu with hM' | hL'
            · exact hndC.2.2 _ hM' _ List.mem_cons_self rfl
            · exact hndA.2.2 _ hL' _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
      · intro u hu hR'
        rcases List.mem_append.mp hu with hM' | hL'
        · exact hndC.2.2 u hM' u (List.mem_cons_of_mem _ hR') rfl
        · exact hndA.2.2 u hL' u (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))) rfl
      · intro u hmid hR'
        rcases List.mem_cons.mp hmid with rfl | h1
        · exact hndB.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hr₀P (hPsplit2 ▸ List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hR'))))
          · exact hndD.1 (List.mem_singleton.mp h2 ▸ hR')
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ L0 ++ xs[0] :: (M ++ xs[j] :: R2) := hPsplit2 ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        · rcases List.mem_append.mp h3 with h4 | h5
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h4))
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact List.mem_append_right _ h6
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit2; simp only [Q, List.length_append, List.length_cons,
        List.length_nil] at this ⊢; omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ
  · -- `j = xs.length`: `P` closes into a cycle `P.getLast ~ P.head`! Attach `r₀` at `xs[0]`!
    have hjTs : j < Ts.length := hj
    have hje : j = xs.length := by omega
    subst hje
    let L := interleave (Ts.take 1) (xs.take 0)
    let R := interleave (Ts.drop 1) (xs.drop 1)
    obtain ⟨hL, hR, hsp, hLh, hLl, _, hRl, _, _⟩ :=
      ak3_split_one hlen (C.Ts_ne hP) (by have := C.xs_len hP; have := C.hm2; omega : 0 < xs.length)
    have hPsplit : P = L ++ xs[0] :: R := hPeq.trans hsp
    have hnd1 := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hnd2 := List.nodup_cons.mp hnd1.2.1
    have hch_L : L.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have hL_x0 : C.G.Adj (L.getLast hL) xs[0] :=
      adj_across_append_bj (hPsplit ▸ hP.2.1) hL (List.cons_ne_nil _ _)
    have ⟨_, hch_R⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hx0_r : C.G.Adj xs[0] C.r₀ :=
      ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
    let Q := (R ++ L) ++ [xs[0], C.r₀]
    have hQch : Q.IsChain C.G.Adj := by
      have hRL : (R ++ L).IsChain C.G.Adj :=
        isChain_append_adj_of hch_R hch_L (fun _ _ => by rw [hRl, hLh]; exact hadj.symm)
      exact isChain_append_adj_of hRL (List.isChain_cons_cons.mpr ⟨hx0_r, List.isChain_singleton _⟩)
        (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hL, List.head_cons]; exact hL_x0)
    have hQnd : Q.Nodup := by
      have hRL_nd : (R ++ L).Nodup := List.nodup_append.mpr ⟨hnd2.2, hnd1.1, fun u hu v hv h => by
        subst h; exact hnd1.2.2 u hv u (List.mem_cons_of_mem _ hu) rfl⟩
      have hxr_nd : ([xs[0], C.r₀] : List β).Nodup :=
        ak3_nodup_two (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
      refine List.nodup_append.mpr ⟨hRL_nd, hxr_nd, fun u hu v hv h => ?_⟩
      subst h
      rcases List.mem_cons.mp hv with rfl | h2
      · rcases List.mem_append.mp hu with hR' | hL'
        · exact hnd2.1 hR'
        · exact hnd1.2.2 _ hL' _ List.mem_cons_self rfl
      · have hur : u = C.r₀ := List.mem_singleton.mp h2; subst hur
        rcases List.mem_append.mp hu with hR' | hL'
        · exact hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hR'))
        · exact hr₀P (hPsplit ▸ List.mem_append_left _ hL')
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ L ++ xs[0] :: R := hPsplit ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_append_left _ h3)
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit; simp only [Q, List.length_append, List.length_cons,
        List.length_nil] at this ⊢; omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ

/-- Replace `Ts[0]` with any `Nodup` `G`-chain `H0` covering the same vertices and ending at
`Ts[0].getLast`. Preserves `xs` and all segments `Ts[1..m]`. -/
private lemma replace_front (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H0 : List β} (hH0ne : H0 ≠ []) (hH0nd : H0.Nodup) (hH0ch : H0.IsChain C.G.Adj)
    (hH0mem : ∀ u, u ∈ H0 ↔ u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega))
    (hH0last : H0.getLast hH0ne =
      ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _))) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    let P1 := interleave (H0 :: Ts.tail) xs
    C.IsValid P1 ∧
    splitByX C.X_G P1 = H0 :: Ts.tail ∧
    P1.filter (fun u => decide (u ∈ C.X_G)) = xs := by
  intro Ts xs P1
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_pos : 0 < xs.length := by rw [C.xs_len hP]; have := C.hm2; omega
  have h0 : 0 < Ts.length := by omega
  have hTs_eq : Ts = (Ts[0]'h0) :: Ts.tail := by
    have hne : Ts ≠ [] := List.ne_nil_of_length_pos h0
    rw [← List.head_eq_getElem_zero (hl := hne), List.cons_head_tail]
  have hlen1 : (H0 :: Ts.tail).length = xs.length + 1 := by
    have := congrArg List.length hTs_eq; simp at this ⊢; omega
  have hPeq : P = (Ts[0]'h0) ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
    obtain ⟨_, _, hsp, _, _, _, _, hL0, _⟩ := ak3_split_one hlen (C.Ts_ne hP) hxs_pos
    exact (interleave_splitByX C.X_G P).symm.trans (by simpa only [hL0 rfl] using hsp)
  have hP1eq : P1 = H0 ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
    have hxs_eq : xs = (xs[0]'hxs_pos) :: xs.drop 1 := by
      rw [← List.drop_eq_getElem_cons hxs_pos]; simp
    have hdropT : Ts.tail = Ts.drop 1 := by cases Ts <;> simp
    change interleave (H0 :: Ts.tail) xs = _
    rw [hdropT]; conv_lhs => rw [hxs_eq]
    simp only [interleave]
  have hPnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨hH0nd, hPnd.2.1, fun a ha b hb h =>
      hPnd.2.2 a ((hH0mem a).mp ha) b hb h⟩
  have hP1ch : P1.IsChain C.G.Adj := by
    rw [hP1eq]
    have hT0x : C.G.Adj ((Ts[0]'h0).getLast (C.Ts_ne hP _ (List.getElem_mem _))) xs[0] :=
      (C.Ts_adj_xs hP hxs_pos).1
    exact isChain_append_adj_of hH0ch (isChain_of_append_r_bj (hPeq ▸ hP.2.1))
      (fun _ _ => by rw [hH0last, List.head_cons]; exact hT0x)
  have hP1set : P1.toFinset = C.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    simp only [List.mem_toFinset]
    rw [hP1eq, hPeq, List.mem_append, List.mem_append]
    exact ⟨fun h => h.elim (fun h1 => Or.inl ((hH0mem u).mp h1)) Or.inr,
      fun h => h.elim (fun h1 => Or.inl ((hH0mem u).mpr h1)) Or.inr⟩
  have hTs1_disj : ∀ T ∈ H0 :: Ts.tail, ∀ u ∈ T, u ∉ C.X_G := by
    intro T hT u hu
    rcases List.mem_cons.mp hT with rfl | hTt
    · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem _) u ((hH0mem u).mp hu)
    · have hTm : T ∈ splitByX C.X_G P := by
        change T ∈ Ts; rw [hTs_eq]; exact List.mem_cons_of_mem _ hTt
      exact splitByX_disjoint_X C.X_G P T hTm u hu
  have hsp1 := splitByX_interleave C.X_G hlen1 (fun x hx => (C.xs_mem hP x).mp hx) hTs1_disj
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

/-- Reorder a clique front segment `Ts[0]` so any `z ∈ Ts[0] \ {b_0}` becomes head and `b_0` stays last. -/
private lemma reorder_front_clique (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq : ∀ u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega),
      ∀ v ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega), u ≠ v → C.G.Adj u v)
    {z : β} (hz : z ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _))) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    ∃ (P1 : List β) (H0 : List β) (hH0ne : H0 ≠ []),
      C.IsValid P1 ∧
      splitByX C.X_G P1 = H0 :: Ts.tail ∧
      P1.filter (fun u => decide (u ∈ C.X_G)) = xs ∧
      (∀ u, u ∈ H0 ↔ u ∈ Ts[0]'(by rw [C.Ts_len hP]; omega)) ∧
      H0.head hH0ne = z ∧
      H0.getLast hH0ne = (Ts[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) := by
  intro Ts xs
  have h0 : 0 < Ts.length := by rw [C.Ts_len hP]; omega
  have hclq_fs : ∀ u ∈ (Ts[0]'h0).toFinset, ∀ v ∈ (Ts[0]'h0).toFinset, u ≠ v → C.G.Adj u v :=
    fun u hu v hv hne => hclq u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) hne
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq_fs (List.mem_toFinset.mpr hz)
      (List.mem_toFinset.mpr (List.getLast_mem _)) hz_ne
  have hH0mem' : ∀ u, u ∈ H0 ↔ u ∈ Ts[0]'h0 := fun u => by simpa using hH0mem u
  have ⟨hP1, hTs1, hxs1⟩ := C.replace_front hP hH0ne hH0nd hH0ch hH0mem' hH0l
  exact ⟨interleave (H0 :: Ts.tail) xs, H0, hH0ne, hP1, hTs1, hxs1, hH0mem', hH0h, hH0l⟩

/-- Rotate `P` at `xs[0]` when `Ts[0].head ~ xs[0]`, reversing ONLY `Ts[0]`. -/
private lemma rotate_at_x0 (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hadj : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; have := C.hm2; omega))) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    let P1 := interleave ((Ts[0]'(by rw [C.Ts_len hP]; omega)).reverse :: Ts.tail) xs
    C.IsValid P1 ∧
    splitByX C.X_G P1 = (Ts[0]'(by rw [C.Ts_len hP]; omega)).reverse :: Ts.tail ∧
    P1.filter (fun u => decide (u ∈ C.X_G)) = xs := by
  intro Ts xs P1
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_pos : 0 < xs.length := by rw [C.xs_len hP]; have := C.hm2; omega
  have h0 : 0 < Ts.length := by omega
  have hT0ne : Ts[0]'h0 ≠ [] := C.Ts_ne hP _ (List.getElem_mem h0)
  have hTs_eq : Ts = (Ts[0]'h0) :: Ts.tail := by
    have hne : Ts ≠ [] := List.ne_nil_of_length_pos h0
    rw [← List.head_eq_getElem_zero (hl := hne), List.cons_head_tail]
  have hlen1 : ((Ts[0]'h0).reverse :: Ts.tail).length = xs.length + 1 := by
    have := congrArg List.length hTs_eq; simp at this ⊢; omega
  have hPeq : P = (Ts[0]'h0) ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
    obtain ⟨_, _, hsp, _, _, _, _, hL0, _⟩ := ak3_split_one hlen (C.Ts_ne hP) hxs_pos
    exact (interleave_splitByX C.X_G P).symm.trans (by simpa only [hL0 rfl] using hsp)
  have hP1eq : P1 = (Ts[0]'h0).reverse ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
    have hxs_eq : xs = (xs[0]'hxs_pos) :: xs.drop 1 := by
      rw [← List.drop_eq_getElem_cons hxs_pos]; simp
    have hdropT : Ts.tail = Ts.drop 1 := by cases Ts <;> simp
    change interleave ((Ts[0]'h0).reverse :: Ts.tail) xs = _
    rw [hdropT]; conv_lhs => rw [hxs_eq]
    simp only [interleave]
  have hPnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hPnd.1, hPnd.2.1,
      fun a ha b hb h => hPnd.2.2 a (List.mem_reverse.mp ha) b hb h⟩
  have hP1ch : P1.IsChain C.G.Adj := by
    rw [hP1eq]
    exact isChain_append_adj_of (isChain_reverse_of (C.Ts_chain hP h0))
      (isChain_of_append_r_bj (hPeq ▸ hP.2.1))
      (fun _ _ => by rw [List.getLast_reverse, List.head_cons]; exact hadj)
  have hP1set : P1.toFinset = C.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    simp only [List.mem_toFinset]
    rw [hP1eq, hPeq, List.mem_append, List.mem_append, List.mem_reverse]
  have hTs1_disj : ∀ T ∈ (Ts[0]'h0).reverse :: Ts.tail, ∀ u ∈ T, u ∉ C.X_G := by
    intro T hT u hu
    rcases List.mem_cons.mp hT with rfl | hTt
    · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) u (List.mem_reverse.mp hu)
    · have hTm : T ∈ splitByX C.X_G P := by
        change T ∈ Ts; rw [hTs_eq]; exact List.mem_cons_of_mem _ hTt
      exact splitByX_disjoint_X C.X_G P T hTm u hu
  have hsp1 := splitByX_interleave C.X_G hlen1 (fun x hx => (C.xs_mem hP x).mp hx) hTs1_disj
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

/-- Rotate `P` at separator `xs[i]` (`1 ≤ i < m`) when `Ts[0].head ~ xs[i]`:
reverses the prefix `L = T_0 - x_0 - ... - T_i`, bringing `Ts[i].reverse` to index `0` and
sending `Ts[0].reverse` to index `i`, while keeping `xs[i]` and `Ts[i+1..m]` untouched! -/
private lemma rotate_at_x (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (_hi1 : 1 ≤ i) (hi : i < (P.filter (fun u => decide (u ∈ C.X_G))).length)
    (hadj : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi)) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    let Ts1 := (Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1)
    let xs1 := (xs.take i).reverse ++ xs[i] :: xs.drop (i + 1)
    let P1 := interleave Ts1 xs1
    C.IsValid P1 ∧
    splitByX C.X_G P1 = Ts1 ∧
    P1.filter (fun u => decide (u ∈ C.X_G)) = xs1 := by
  intro Ts xs Ts1 xs1 P1
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  let L := interleave (Ts.take (i + 1)) (xs.take i)
  let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
  obtain ⟨hL, hR, hsp, hLh, _, _, _, _, _⟩ := ak3_split_one hlen (C.Ts_ne hP) hi
  have hPeq : P = L ++ xs[i] :: R := (interleave_splitByX C.X_G P).symm.trans hsp
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hLrev : L.reverse = interleave ((Ts.take (i + 1)).reverse.map List.reverse) (xs.take i).reverse :=
    interleave_reverse hLlen
  have hP1eq : P1 = L.reverse ++ xs[i] :: R := by
    have htake : ((Ts.take (i + 1)).reverse.map List.reverse).length = (xs.take i).reverse.length + 1 := by
      simp; omega
    rw [hLrev, interleave_concat xs[i] htake]
  have hPnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hPnd.1, hPnd.2.1,
      fun a ha b hb h => hPnd.2.2 a (List.mem_reverse.mp ha) b hb h⟩
  have hP1ch : P1.IsChain C.G.Adj := by
    rw [hP1eq]
    exact isChain_append_adj_of (isChain_reverse_of (isChain_of_append_l_bj (hPeq ▸ hP.2.1)))
      (isChain_of_append_r_bj (hPeq ▸ hP.2.1))
      (fun _ _ => by rw [List.getLast_reverse, hLh, List.head_cons]; exact hadj)
  have hP1set : P1.toFinset = C.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    simp only [List.mem_toFinset, hP1eq, hPeq, List.mem_append, List.mem_reverse]
  have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have hxs1 : ∀ x ∈ xs1, x ∈ C.X_G := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact (C.xs_mem hP x).mp (List.mem_of_mem_take (List.mem_reverse.mp h1))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact (C.xs_mem hP _).mp (List.getElem_mem hi)
      · exact (C.xs_mem hP x).mp (List.mem_of_mem_drop h3)
  have hTs1 : ∀ T ∈ Ts1, ∀ u ∈ T, u ∉ C.X_G := by
    intro T hT u hu
    rcases List.mem_append.mp hT with h1 | h2
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h1
      exact splitByX_disjoint_X C.X_G P S (List.mem_of_mem_take (List.mem_reverse.mp hS))
        u (List.mem_reverse.mp hu)
    · exact splitByX_disjoint_X C.X_G P T (List.mem_of_mem_drop h2) u hu
  have hsp1 := splitByX_interleave C.X_G hlen1 hxs1 hTs1
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

/-- Formula F2/F3 (zero `hα`): if `Ts[0].head ~ Ts[0].getLast`, then EVERY non-last vertex
`z ∈ Ts[0] \ {b_0}` is non-adjacent to `Ts[j].getLast` (`1 ≤ j ≤ m`). -/
private lemma front_nonlast_not_adj_last_pos (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hchord : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _))))
    {z : β} (hz : z ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _)))
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < (splitByX C.X_G P).length) :
    ¬ C.G.Adj z
      (((splitByX C.X_G P)[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have h0 : 0 < Ts.length := by omega
  have hT0ne : Ts[0]'h0 ≠ [] := C.Ts_ne hP _ (List.getElem_mem h0)
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  have hr₀P : C.r₀ ∉ P := C.valid_r₀_not_mem hP
  -- Build `H0 := (A2 ++ A1 ++ [z]).reverse`, a `Nodup` `G`-chain covering `Ts[0]` starting at `z`.
  obtain ⟨A1, A2, hT0eq⟩ := List.append_of_mem hz
  have hA2ne : A2 ≠ [] := by
    intro h0'; subst h0'; apply hz_ne
    simp only [hT0eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  let H0 : List β := (A2 ++ (A1 ++ [z])).reverse
  have hA1z_ne : A1 ++ [z] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hH0ne : H0 ≠ [] := List.reverse_ne_nil_iff.mpr (List.append_ne_nil_of_left_ne_nil hA2ne _)
  have hH0_head : H0.head hH0ne = z := by
    simp only [H0, List.head_reverse, List.getLast_append_of_ne_nil _ hA1z_ne,
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  have hH0_mem : ∀ u, u ∈ H0 ↔ u ∈ Ts[0]'h0 := fun u => by
    rw [hT0eq]; simp only [H0, List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hH0_len : H0.length = (Ts[0]'h0).length := by rw [hT0eq]; simp [H0]; omega
  have hH0_nd : H0.Nodup := by
    have hnd0 : (A1 ++ z :: A2).Nodup := hT0eq ▸ C.Ts_nodup hP h0
    have ⟨hA1nd, hzA2, hdisj⟩ := List.nodup_append.mp hnd0
    have ⟨hz_notA2, hA2nd⟩ := List.nodup_cons.mp hzA2
    refine List.nodup_reverse.mpr (List.nodup_append.mpr ⟨hA2nd,
      List.nodup_append.mpr ⟨hA1nd, List.nodup_singleton z, fun a ha b hb h => by
        subst h; exact hdisj z (List.mem_singleton.mp hb ▸ ha) z List.mem_cons_self rfl⟩,
      fun a ha b hb h => by
        subst h; rcases List.mem_append.mp hb with hb1 | hb2
        · exact hdisj a hb1 a (List.mem_cons_of_mem z ha) rfl
        · exact hz_notA2 (List.mem_singleton.mp hb2 ▸ ha)⟩)
  have hH0_ch : H0.IsChain C.G.Adj := by
    have hch0 : (A1 ++ z :: A2).IsChain C.G.Adj := hT0eq ▸ C.Ts_chain hP h0
    have hA1z_ch : (A1 ++ [z]).IsChain C.G.Adj := by
      have h1 : A1 ++ z :: A2 = (A1 ++ [z]) ++ A2 := by simp
      exact isChain_of_append_l_bj (h1 ▸ hch0)
    have hA2_ch : A2.IsChain C.G.Adj := (ak3_isChain_cons_head_tail hA2ne (isChain_of_append_r_bj hch0)).2
    have hA2_last : A2.getLast hA2ne = (Ts[0]'h0).getLast hT0ne := by
      have hT0eq' : Ts[0]'h0 = A1 ++ z :: A2 := hT0eq
      simp only [hT0eq', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hA2ne]
    have hA1z_head : (A1 ++ [z]).head hA1z_ne = (Ts[0]'h0).head hT0ne := by
      have hT0eq' : Ts[0]'h0 = A1 ++ z :: A2 := hT0eq
      cases A1 <;> simp [hT0eq']
    exact isChain_reverse_of (isChain_append_adj_of hA2_ch hA1z_ch (fun _ _ => by
      rw [hA2_last, hA1z_head]; exact hchord.symm))
  by_cases hjx : j < xs.length
  · obtain ⟨_, M, D, _, hM, hD, hsp, _, _, _, hMl, _, _, hL0, _, _⟩ :=
      ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := j) (by omega) hjx
    have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[j] :: D) :=
      hPeq.trans (by simpa only [hL0 rfl] using hsp)
    have hndA := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hndB := List.nodup_cons.mp hndA.2.1
    have hndC := List.nodup_append.mp hndB.2
    have hndD := List.nodup_cons.mp hndC.2.1
    have hchR1 := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
      (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hx0M : C.G.Adj xs[0] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hchR1.1
    have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hchR1.2
    have ⟨hxjD, hDch⟩ := ak3_isChain_cons_head_tail hD (isChain_of_append_r_bj hchR1.2)
    have hxj_r : C.G.Adj xs[j] C.r₀ :=
      ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
    have hr_x0 : C.G.Adj C.r₀ xs[0] :=
      (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
    let Q := D.reverse ++ [xs[j], C.r₀, xs[0]] ++ M ++ H0
    have hmid_nd : ([xs[j], C.r₀, xs[0]] : List β).Nodup := ak3_nodup_three
      (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ List.mem_cons_self)))))
      (fun h => hndB.1 (List.mem_append_right _ (h.symm ▸ List.mem_cons_self)))
      (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
    have hQnd : Q.Nodup := by
      refine ak3_nodup_append_four (List.nodup_reverse.mpr hndD.2) hmid_nd hndC.1 hH0_nd ?_ ?_ ?_ ?_ ?_ ?_
      · intro u hu hmid; rw [List.mem_reverse] at hu
        rcases List.mem_cons.mp hmid with rfl | h1
        · exact hndD.1 hu
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu))))
          · exact hndB.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mp h2 ▸ hu)))
      · intro u hu hM'; rw [List.mem_reverse] at hu
        exact hndC.2.2 u hM' u (List.mem_cons_of_mem _ hu) rfl
      · intro u hu hH; rw [List.mem_reverse] at hu
        exact hndA.2.2 u ((hH0_mem u).mp hH) u (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu))) rfl
      · intro u hmid hM'
        rcases List.mem_cons.mp hmid with rfl | h1
        · exact hndC.2.2 _ hM' _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hM')))
          · exact hndB.1 (List.mem_append_left _ (List.mem_singleton.mp h2 ▸ hM'))
      · intro u hmid hH
        have hu0 := (hH0_mem u).mp hH
        rcases List.mem_cons.mp hmid with rfl | h1
        · exact hndA.2.2 _ hu0 _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hr₀P (hPsplit ▸ List.mem_append_left _ hu0)
          · exact hndA.2.2 _ hu0 _ (List.mem_singleton.mp h2 ▸ List.mem_cons_self) rfl
      · intro u hM' hH
        exact hndA.2.2 u ((hH0_mem u).mp hH) u (List.mem_cons_of_mem _ (List.mem_append_left _ hM')) rfl
    have hQch : Q.IsChain C.G.Adj := by
      have hmid_ch : ([xs[j], C.r₀, xs[0]] : List β).IsChain C.G.Adj :=
        List.isChain_cons_cons.mpr ⟨hxj_r, List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩⟩
      have h12 : (D.reverse ++ [xs[j], C.r₀, xs[0]]).IsChain C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hDch) hmid_ch (fun _ _ => by
          rw [List.getLast_reverse, List.head_cons]; exact hxjD.symm)
      have h123 : (D.reverse ++ [xs[j], C.r₀, xs[0]] ++ M).IsChain C.G.Adj :=
        isChain_append_adj_of h12 hMch (fun _ _ => by
          simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0M)
      exact isChain_append_adj_of h123 hH0_ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hM, hMl, hH0_head]; exact hadj.symm)
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ (Ts[0]'h0) ++ xs[0] :: (M ++ xs[j] :: D) := hPsplit ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_right _ ((hH0_mem u).mpr h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · rcases List.mem_append.mp h3 with h4 | h5
          · exact List.mem_append_left _ (List.mem_append_right _ h4)
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr h6)))
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit
      simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil, hH0_len] at this ⊢
      omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ
  · have hjTs : j < Ts.length := hj
    have hje : j = xs.length := by omega
    subst hje
    have h0x : 0 < xs.length := by rw [C.xs_len hP]; have := C.hm2; omega
    let R := interleave (Ts.drop 1) (xs.drop 1)
    obtain ⟨_, hR, hsp, _, _, _, hRl, hL0, _⟩ := ak3_split_one hlen (C.Ts_ne hP) h0x
    have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: R := hPeq.trans (by simpa only [hL0 rfl] using hsp)
    have hnd1 := List.nodup_append.mp (hPsplit ▸ hP.1)
    have hnd2 := List.nodup_cons.mp hnd1.2.1
    have ⟨hx0R, hRch⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
    let Q := [C.r₀, xs[0]] ++ R ++ H0
    have hQnd : Q.Nodup := by
      have hrx_nd : ([C.r₀, xs[0]] : List β).Nodup :=
        ak3_nodup_two (fun h => hr₀P (hPsplit ▸ List.mem_append_right _ (h ▸ List.mem_cons_self)))
      refine ak3_nodup_append_three hrx_nd hnd2.2 hH0_nd ?_ ?_ ?_
      · intro u hu hR'
        rcases List.mem_cons.mp hu with rfl | h1
        · exact hr₀P (hPsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hR'))
        · exact hnd2.1 (List.mem_singleton.mp h1 ▸ hR')
      · intro u hu hH
        have hu0 := (hH0_mem u).mp hH
        rcases List.mem_cons.mp hu with rfl | h1
        · exact hr₀P (hPsplit ▸ List.mem_append_left _ hu0)
        · exact hnd1.2.2 _ hu0 _ (List.mem_singleton.mp h1 ▸ List.mem_cons_self) rfl
      · intro u hR' hH
        exact hnd1.2.2 u ((hH0_mem u).mp hH) u (List.mem_cons_of_mem _ hR') rfl
    have hQch : Q.IsChain C.G.Adj := by
      have h12 : ([C.r₀, xs[0]] ++ R).IsChain C.G.Adj :=
        isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩) hRch
          (fun _ _ => by simpa only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton] using hx0R)
      exact isChain_append_adj_of h12 hH0_ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hR, hRl, hH0_head]; exact hadj.symm)
    have hcov : ∀ u ∈ P, u ∈ Q := fun u hu => by
      have hu' : u ∈ (Ts[0]'h0) ++ xs[0] :: R := hPsplit ▸ hu
      rcases List.mem_append.mp hu' with h1 | h2
      · exact List.mem_append_right _ ((hH0_mem u).mpr h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact List.mem_append_left _ (List.mem_append_right _ h3)
    have hlenQ : P.length < Q.length := by
      have := congrArg List.length hPsplit
      simp only [Q, List.length_append, List.length_cons, List.length_nil, hH0_len] at this ⊢; omega
    exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlenQ

/-- Rewire `P` along an interior edge `Ts[0].head ~ z` where `Ts[j] = L_j ++ z :: R_j`
(`1 ≤ j ≤ m`, `L_j ≠ []`, `R_j ≠ []`): produces `P^{(z)} ∈ 𝒫` whose segments are
`[L_j.reverse, Ts[j-1].reverse, ..., Ts[1].reverse, Ts[0].reverse ++ z :: R_j, Ts[j+1], ..., Ts[m]]`
and separators `[xs[j-1], ..., xs[0], xs[j], ..., xs[m-1]]`. -/
private lemma rewire_head0_int (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < (splitByX C.X_G P).length)
    {L_j R_j : List β} {z : β} (hLj : L_j ≠ []) (_hRj : R_j ≠ [])
    (hTjeq : (splitByX C.X_G P)[j]'hj = L_j ++ z :: R_j)
    (hadj : C.G.Adj
      (((splitByX C.X_G P)[0]'(by omega)).head (C.Ts_ne hP _ (List.getElem_mem _))) z) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    let Ts1 := L_j.reverse ::
      (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
        ((Ts[0]'(by change 0 < (splitByX C.X_G P).length; omega)).reverse ++ z :: R_j) :: Ts.drop (j + 1))
    let xs1 := (xs.take j).reverse ++ xs.drop j
    let P1 := interleave Ts1 xs1
    C.IsValid P1 ∧
    splitByX C.X_G P1 = Ts1 ∧
    P1.filter (fun u => decide (u ∈ C.X_G)) = xs1 := by
  intro Ts xs Ts1 xs1 P1
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hjTs : j < Ts.length := hj
  have hjx1 : j - 1 < xs.length := by omega
  have h0 : 0 < Ts.length := by omega
  have hT0ne : Ts[0]'h0 ≠ [] := C.Ts_ne hP _ (List.getElem_mem h0)
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  -- Split `P` at `xs[j - 1]` (left part `L_pre`, right part starts with `Ts[j]`).
  let L_pre := interleave (Ts.take j) (xs.take (j - 1))
  let R_post := interleave (Ts.drop j) (xs.drop j)
  obtain ⟨hLpre0, _, hsp1, hLpre_h0, _, _, _, _, _⟩ :=
    ak3_split_one hlen (C.Ts_ne hP) (i := j - 1) hjx1
  have hdj : j - 1 + 1 = j := by omega
  have hLpre : L_pre ≠ [] := by simpa only [L_pre, hdj] using hLpre0
  have hLpre_h : L_pre.head hLpre = (Ts[0]'h0).head (C.Ts_ne hP _ (List.getElem_mem h0)) := by
    simpa only [L_pre, hdj] using hLpre_h0
  have hPsplit1 : P = L_pre ++ (xs[j - 1]'hjx1) :: R_post := by
    have := hPeq.trans hsp1; simpa only [L_pre, R_post, hdj] using this
  -- Split `R_post = Ts[j] ++ R_tail` (where `R_tail = []` if `j = xs.length`, else `xs[j] :: interleave ...`).
  let R_tail : List β := if hjx : j < xs.length then xs[j] :: interleave (Ts.drop (j + 1)) (xs.drop (j + 1)) else []
  have hRpost_eq : R_post = (Ts[j]'hjTs) ++ R_tail := by
    by_cases hjx : j < xs.length
    · have hJlen : (Ts.drop j).length = (xs.drop j).length + 1 := by simp; omega
      have hJne : ∀ T ∈ Ts.drop j, T ≠ [] := fun T hT => C.Ts_ne hP T (List.mem_of_mem_drop hT)
      obtain ⟨_, _, hspJ, _, _, _, _, hJ0, _⟩ := ak3_split_one hJlen hJne (i := 0) (by simp; omega)
      have hTj0 : (Ts.drop j)[0]'(by simp; omega) = Ts[j]'hjTs := by simp
      have hxj0 : (xs.drop j)[0]'(by simp; omega) = xs[j]'hjx := by simp
      have hd1 : (Ts.drop j).drop 1 = Ts.drop (j + 1) := by rw [List.drop_drop]
      have hdx1 : (xs.drop j).drop 1 = xs.drop (j + 1) := by rw [List.drop_drop]
      simp only [R_post, R_tail, hjx, ↓reduceDIte]
      simpa only [hJ0 rfl, hTj0, hxj0, hd1, hdx1] using hspJ
    · have hje : j = xs.length := by omega
      simp only [R_post, R_tail, hjx, ↓reduceDIte, List.append_nil]
      have hdT : Ts.drop j = [Ts[j]'hjTs] := by
        have hlen1 : (Ts.drop j).length = 1 := by simp; omega
        cases h' : Ts.drop j with
        | nil => rw [h'] at hlen1; simp at hlen1
        | cons a t =>
          cases t with
          | nil =>
            congr 1; have h0' : (Ts.drop j)[0]'(by simp [h']) = a := by simp [h']
            rw [← h0', List.getElem_drop]; simp
          | cons _ _ => rw [h'] at hlen1; simp at hlen1
      have hdx : xs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [hdT, hdx, interleave]
  have hPfull : P = L_pre ++ (xs[j - 1]'hjx1) :: (L_j ++ z :: (R_j ++ R_tail)) := by
    rw [hPsplit1, hRpost_eq, hTjeq]; simp [List.append_assoc]
  -- Show `P1 = L_j.reverse ++ xs[j - 1] :: (L_pre.reverse ++ z :: (R_j ++ R_tail))`!
  have hP1eq : P1 = L_j.reverse ++ (xs[j - 1]'hjx1) :: (L_pre.reverse ++ z :: (R_j ++ R_tail)) := by
    have hLpre_len : (Ts.take j).length = (xs.take (j - 1)).length + 1 := by simp; omega
    have hLpre_rev : L_pre.reverse = interleave ((Ts.take j).reverse.map List.reverse) (xs.take (j - 1)).reverse :=
      interleave_reverse hLpre_len
    have htake_j : (Ts.take j).reverse.map List.reverse =
        ((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++ [(Ts[0]'h0).reverse] := by
      have ht1 : Ts.take j = (Ts[0]'h0) :: (Ts.drop 1).take (j - 1) := by
        have hTs_cons : Ts = (Ts[0]'h0) :: Ts.drop 1 := by
          rw [← List.drop_eq_getElem_cons h0]; simp
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        conv_lhs => rw [hTs_cons, hk']
        simp [hk']
      rw [ht1, List.reverse_cons, List.map_append, List.map_singleton]
    have hxs_rev : (xs.take j).reverse = (xs[j - 1]'hjx1) :: (xs.take (j - 1)).reverse := by
      have h1 : xs.take j = xs.take (j - 1) ++ [xs[j - 1]'hjx1] := by
        have := List.take_succ_eq_append_getElem hjx1
        simpa only [hdj] using this
      rw [h1, List.reverse_append]; simp
    have hTs1_eq : Ts1 = L_j.reverse ::
        ((((Ts.drop 1).take (j - 1)).reverse.map List.reverse) ++
          (((Ts[0]'h0).reverse ++ z :: R_j) :: Ts.drop (j + 1))) := rfl
    have hxs1_eq : xs1 = (xs[j - 1]'hjx1) :: ((xs.take (j - 1)).reverse ++ xs.drop j) := by
      simp only [xs1, hxs_rev, List.cons_append]
    -- Helper: appending a suffix `S` to the last element of `As` appends `S` to `interleave As as`.
    have h_append_last : ∀ (As : List (List β)) (Tlast : List β) (as : List β) (S : List β),
        (As ++ [Tlast]).length = as.length + 1 →
        interleave (As ++ [Tlast ++ S]) as = interleave (As ++ [Tlast]) as ++ S := by
      intro As
      induction As with
      | nil =>
        intro Tlast as S hlenA
        cases as with
        | nil => simp [interleave]
        | cons _ _ => simp at hlenA
      | cons A At ih =>
        intro Tlast as S hlenA
        cases as with
        | nil => simp at hlenA
        | cons a at' =>
          simp only [List.cons_append, List.length_cons, Nat.add_right_cancel_iff] at hlenA ⊢
          simp only [interleave, List.append_assoc, List.cons_append]
          congr 2; exact ih Tlast at' S hlenA
    have hA_len : (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++ [(Ts[0]'h0).reverse]).length =
        (xs.take (j - 1)).reverse.length + 1 := by simp; omega
    have hMid_app : interleave ((((Ts.drop 1).take (j - 1)).reverse.map List.reverse) ++
        [(Ts[0]'h0).reverse ++ z :: R_j]) (xs.take (j - 1)).reverse =
        L_pre.reverse ++ z :: R_j := by
      rw [h_append_last _ _ _ _ hA_len, ← htake_j, ← hLpre_rev]
    rw [show P1 = interleave Ts1 xs1 from rfl, hTs1_eq, hxs1_eq, interleave]
    congr 2
    by_cases hjx : j < xs.length
    · have hdxj : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hjx
      have hlenM : ((((Ts.drop 1).take (j - 1)).reverse.map List.reverse) ++
          [(Ts[0]'h0).reverse ++ z :: R_j]).length = (xs.take (j - 1)).reverse.length + 1 := by simp; omega
      have hcat := interleave_concat
        (As := (((Ts.drop 1).take (j - 1)).reverse.map List.reverse) ++ [(Ts[0]'h0).reverse ++ z :: R_j])
        (Bs := Ts.drop (j + 1)) (as := (xs.take (j - 1)).reverse) (bs := xs.drop (j + 1)) xs[j] hlenM
      simp only [List.append_assoc, List.singleton_append] at hcat
      rw [hdxj, ← hcat, hMid_app]
      simp [R_tail, hjx, List.append_assoc]
    · have hdT : Ts.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hdx : xs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [hdT, hdx, List.append_nil, R_tail, hjx, ↓reduceDIte]
      exact hMid_app
  -- Prove `P1.Nodup`, `P1.IsChain C.G.Adj`, `P1.toFinset = C.P₀.toFinset`.
  have hnd1 := List.nodup_append.mp (hPfull ▸ hP.1)
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hnd3 := List.nodup_append.mp hnd2.2
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd3.1,
      List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd1.1, hnd3.2.1,
        fun a ha b hb h => by
          subst h; exact hnd1.2.2 a (List.mem_reverse.mp ha) a
            (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) rfl⟩⟩,
      fun a ha b hb h => by
        subst h; rw [List.mem_reverse] at ha
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact hnd2.1 (List.mem_append_left _ ha)
        · rcases List.mem_append.mp hb1 with hb2 | hb3
          · exact hnd1.2.2 a (List.mem_reverse.mp hb2) a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) rfl
          · exact hnd3.2.2 a ha a hb3 rfl⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact hnd1.2.2 _ (List.mem_reverse.mp h1) _ List.mem_cons_self rfl
    · exact hnd2.1 (List.mem_append_right _ h2)
  have hP1ch : P1.IsChain C.G.Adj := by
    rw [hP1eq]
    have hchP := hPfull ▸ hP.2.1
    have hLpre_ch : L_pre.IsChain C.G.Adj := isChain_of_append_l_bj hchP
    have hLpre_x : C.G.Adj (L_pre.getLast hLpre) (xs[j - 1]'hjx1) :=
      adj_across_append_bj hchP hLpre (List.cons_ne_nil _ _)
    have ⟨hx_Lj, hrest1⟩ := ak3_isChain_cons_head_tail
      (List.append_ne_nil_of_left_ne_nil hLj _) (isChain_of_append_r_bj hchP)
    have hLj_ch : L_j.IsChain C.G.Adj := isChain_of_append_l_bj hrest1
    have hzR_ch : (z :: (R_j ++ R_tail)).IsChain C.G.Adj := isChain_of_append_r_bj hrest1
    have hLjx : C.G.Adj (L_j.head hLj) (xs[j - 1]'hjx1) := by
      simpa only [List.head_append_of_ne_nil hLj] using hx_Lj.symm
    have hpart2 : (L_pre.reverse ++ z :: (R_j ++ R_tail)).IsChain C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hLpre_ch) hzR_ch (fun _ _ => by
        rw [List.getLast_reverse, hLpre_h, List.head_cons]; exact hadj)
    have hpart1 : ((xs[j - 1]'hjx1) :: (L_pre.reverse ++ z :: (R_j ++ R_tail))).IsChain C.G.Adj :=
      ak3_isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hLpre) _)
        (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hLpre), List.head_reverse]; exact hLpre_x.symm)
        hpart2
    exact isChain_append_adj_of (isChain_reverse_of hLj_ch) hpart1 (fun _ _ => by
      rw [List.getLast_reverse, List.head_cons]; exact hLjx)
  have hP1set : P1.toFinset = C.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    simp only [List.mem_toFinset]
    rw [hP1eq, hPfull]
    constructor
    · intro hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp h1)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp h3 with h4 | h5
          · exact List.mem_append_left _ (List.mem_reverse.mp h4)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h5))
    · intro hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr h1)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp h3 with h4 | h5
          · exact List.mem_append_left _ (List.mem_reverse.mpr h4)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ h5))
  -- Prove `splitByX C.X_G P1 = Ts1` and `filter = xs1`.
  have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have hxs1 : ∀ x ∈ xs1, x ∈ C.X_G := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact (C.xs_mem hP x).mp (List.mem_of_mem_take (List.mem_reverse.mp h1))
    · exact (C.xs_mem hP x).mp (List.mem_of_mem_drop h2)
  have hTs1 : ∀ T ∈ Ts1, ∀ u ∈ T, u ∉ C.X_G := by
    intro T hT u hu
    rcases List.mem_cons.mp hT with rfl | h1
    · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) u
        (hTjeq ▸ List.mem_append_left _ (List.mem_reverse.mp hu))
    · rcases List.mem_append.mp h1 with h2 | h3
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h2
        exact splitByX_disjoint_X C.X_G P S
          (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hS))) u (List.mem_reverse.mp hu)
      · rcases List.mem_cons.mp h3 with rfl | h4
        · rcases List.mem_append.mp hu with hu0 | huR
          · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) u (List.mem_reverse.mp hu0)
          · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) u (hTjeq ▸ List.mem_append_right _ huR)
        · exact splitByX_disjoint_X C.X_G P T (List.mem_of_mem_drop h4) u hu
  have hsp1 := splitByX_interleave C.X_G hlen1 hxs1 hTs1
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

/-- **HAM-CYCLE-TAIL-CLIQUE (6-line universal graph lemma)**:
Given a `Nodup` `G`-chain `L` (`|L| ≥ 2`) with `L.head ~ L.getLast` (Hamiltonian cycle on `L`),
if the set `A := {u ∈ L \ {L.getLast} : ∃ Ham chain H of L from u to L.getLast}` is a clique,
then `A = L \ {L.getLast}` (every vertex `u ∈ L \ {L.getLast}` admits a Ham chain to `L.getLast`). -/
private lemma ham_cycle_tail_clique {γ : Type*} [DecidableEq γ] {G : SimpleGraph γ}
    {L : List γ} (hLne : L ≠ []) (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    (hchord : G.Adj (L.head hLne) (L.getLast hLne))
    (hAclq : ∀ u v : γ, u ≠ v →
      (∃ (Hu : List γ) (hHune : Hu ≠ []), Hu.Nodup ∧ Hu.IsChain G.Adj ∧
        (∀ x, x ∈ Hu ↔ x ∈ L) ∧ Hu.head hHune = u ∧ Hu.getLast hHune = L.getLast hLne) →
      (∃ (Hv : List γ) (hHvne : Hv ≠ []), Hv.Nodup ∧ Hv.IsChain G.Adj ∧
        (∀ x, x ∈ Hv ↔ x ∈ L) ∧ Hv.head hHvne = v ∧ Hv.getLast hHvne = L.getLast hLne) →
      G.Adj u v) :
    ∀ u ∈ L, u ≠ L.getLast hLne →
      ∃ (H : List γ) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = u ∧ H.getLast hHne = L.getLast hLne := by
  let b := L.getLast hLne
  let pref := L.dropLast
  have hLeq : L = pref ++ [b] := (List.dropLast_append_getLast hLne).symm
  have hLlen : L.length = pref.length + 1 := by rw [hLeq]; simp
  by_cases hplen : pref.length = 0
  · intro u hu hne
    have hL1 : L = [b] := by rw [hLeq, List.eq_nil_of_length_eq_zero hplen]; rfl
    exact (hne (List.mem_singleton.mp (hL1 ▸ hu))).elim
  have hpref_ne : pref ≠ [] := by intro h; simp [h] at hplen
  have hndP := List.nodup_append.mp (hLeq ▸ hLnd)
  have hpref_ch : pref.IsChain G.Adj := isChain_of_append_l_bj (hLeq ▸ hLch)
  have hpref_last_b : G.Adj (pref.getLast hpref_ne) b :=
    adj_across_append_bj (hLeq ▸ hLch) hpref_ne (List.cons_ne_nil _ _)
  have hpref_head : pref.head hpref_ne = L.head hLne := by
    simp only [hLeq, List.head_append_of_ne_nil hpref_ne]
  have hlast_in_A : ∃ (H : List γ) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
      (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = pref.getLast hpref_ne ∧ H.getLast hHne = b := by
    refine ⟨pref.reverse ++ [b], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hndP.1, List.nodup_singleton b,
        fun x hx y hy h => by subst h; exact hndP.2.2 x (List.mem_reverse.mp hx) x hy rfl⟩
    · exact isChain_append_adj_of (isChain_reverse_of hpref_ch) (List.isChain_singleton b)
        (fun _ _ => by rw [List.getLast_reverse, hpref_head, List.head_singleton]; exact hchord)
    · intro x; rw [hLeq]; simp
    · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hpref_ne), List.head_reverse]
    · simp
  have hind : ∀ i : ℕ, (hi : i < pref.length) →
      ∃ (H : List γ) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = pref[i]'hi ∧ H.getLast hHne = b := by
    intro i; induction i with
    | zero =>
      intro hi
      refine ⟨L, hLne, hLnd, hLch, fun _ => Iff.rfl, ?_, rfl⟩
      rw [← hpref_head, List.head_eq_getElem_zero]
    | succ d ih =>
      intro hd1
      by_cases hlast : d + 1 = pref.length - 1
      · have heq : pref[d + 1]'hd1 = pref.getLast hpref_ne := by
          rw [List.getLast_eq_getElem]; congr 1
        simpa only [heq] using hlast_in_A
      · have hdp : d < pref.length := by omega
        have hd_in_A := ih hdp
        have hne_dv : pref[d]'hdp ≠ pref.getLast hpref_ne := by
          rw [List.getLast_eq_getElem]
          intro heq
          have hinj := (List.Nodup.getElem_inj_iff hndP.1).mp heq
          omega
        have hadj_dv : G.Adj (pref[d]'hdp) (pref.getLast hpref_ne) :=
          hAclq _ _ hne_dv hd_in_A hlast_in_A
        let A1 := pref.take (d + 1)
        let A2 := pref.drop (d + 1)
        have hpeq : pref = A1 ++ A2 := (List.take_append_drop (d + 1) pref).symm
        have hA1ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1] at this; exact hpref_ne this
        have hA2ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2] at this; omega
        have hA1head : A1.head hA1ne = pref.head hpref_ne := by
          simp only [hpeq, List.head_append_of_ne_nil hA1ne]
        have hA1last : A1.getLast hA1ne = pref[d]'hdp := by
          rw [List.getLast_eq_getElem]; simp only [A1, List.getElem_take, List.length_take]
          congr 1; have hle_d : d + 1 ≤ pref.length := by omega
          rw [Nat.min_eq_left hle_d]; omega
        have hA2head : A2.head hA2ne = pref[d + 1]'hd1 := by
          rw [List.head_eq_getElem]; simp [A2]
        have hA2last : A2.getLast hA2ne = pref.getLast hpref_ne := by
          simp only [hpeq, List.getLast_append_of_ne_nil _ hA2ne]
        have hndA := List.nodup_append.mp (hpeq ▸ hndP.1)
        let H := A2 ++ A1.reverse ++ [b]
        have hHne : H ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        refine ⟨H, hHne, ?_, ?_, ?_, ?_, ?_⟩
        · refine ak3_nodup_append_three hndA.2.1 (List.nodup_reverse.mpr hndA.1) (List.nodup_singleton b)
            (fun x hx2 hx1 => hndA.2.2 x (List.mem_reverse.mp hx1) x hx2 rfl)
            (fun x hx2 hxb => hndP.2.2 x (hpeq ▸ List.mem_append_right _ hx2) x hxb rfl)
            (fun x hx1 hxb => hndP.2.2 x (hpeq ▸ List.mem_append_left _ (List.mem_reverse.mp hx1)) x hxb rfl)
        · have h12 : (A2 ++ A1.reverse).IsChain G.Adj :=
            isChain_append_adj_of (isChain_of_append_r_bj (hpeq ▸ hpref_ch))
              (isChain_reverse_of (isChain_of_append_l_bj (hpeq ▸ hpref_ch)))
              (fun _ _ => by rw [hA2last, List.head_reverse, hA1last]; exact hadj_dv.symm)
          exact isChain_append_adj_of h12 (List.isChain_singleton b) (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hA1ne),
              List.getLast_reverse, hA1head, hpref_head, List.head_singleton]; exact hchord)
        · intro x; rw [hLeq, hpeq]; simp only [H, List.mem_append, List.mem_reverse]; tauto
        · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hA2ne _),
            List.head_append_of_ne_nil hA2ne, hA2head]
        · simp [H]
  intro u hu hne
  have hupref : u ∈ pref := by
    rcases List.mem_append.mp (hLeq ▸ hu) with h1 | h2
    · exact h1
    · exact (hne (List.mem_singleton.mp h2)).elim
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hupref
  exact hind i hi

/-! #### Tight-`α` Section 3 Lemmas (Case C & Case A / Subcase B1(b)) -/

/-- Under `hα_r₀ : ∀ I, C.r₀ ∈ I → Disjoint I C.X_G → IsIndepSet I → I.card ≤ C.m + 2`,
every front segment of length `≥ 2` has the end-chord `a_0 ~ b_0`. -/
private lemma end_chord_front_of_alpha (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    {P : List β} (hP : C.IsValid P)
    (hlen2 : 2 ≤ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).length) :
    C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _))) := by
  by_contra hnot
  let Ts := splitByX C.X_G P
  have h0 : 0 < Ts.length := by rw [C.Ts_len hP]; omega
  let a0 := (Ts[0]'h0).head (C.Ts_ne hP _ (List.getElem_mem h0))
  have ha0_ne_b0 : a0 ≠ (Ts[0]'h0).getLast (C.Ts_ne hP _ (List.getElem_mem h0)) :=
    ak3_head_ne_getLast _ (C.Ts_nodup hP h0) hlen2
  have ⟨hr₀I, hdisjI, hcardI, hindI⟩ := C.I_R_spec hP
  have ha0_notI : a0 ∉ C.I_R hP := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact C.Ts_not_r₀ hP (List.getElem_mem h0) (List.head_mem _) h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      by_cases hi0 : i.1 = 0
      · exact ha0_ne_b0 (hi.symm.trans (by congr 1; change (splitByX C.X_G P)[i.1] = (splitByX C.X_G P)[0]; simp [hi0]))
      · exact C.Ts_pair_disj hP h0 i.2 (Ne.symm hi0) (List.head_mem _) (hi ▸ List.getLast_mem _)
  have ha0_notX : a0 ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) _ (List.head_mem _)
  have hJind : C.G.IsIndepSet ((insert a0 (C.I_R hP) : Finset β) : Set β) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact huv rfl
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · exact ha0_notX ((C.hr₀_adj _).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv''
        by_cases hi0 : i.1 = 0
        · apply hnot; convert hadj using 1; simp [hi0]
        · exact C.not_adj_head0_last_pos hP (by omega) i.2 hadj
    · rcases Finset.mem_insert.mp hu' with rfl | hu''
      · exact ha0_notX ((C.hr₀_adj _).mp hadj)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu''
        by_cases hi0 : i.1 = 0
        · apply hnot; convert hadj.symm using 1; simp [hi0]
        · exact C.not_adj_head0_last_pos hP (by omega) i.2 hadj.symm
    · exact hindI hu' hv' huv hadj
  have hle := hα_r₀ (insert a0 (C.I_R hP)) (Finset.mem_insert_of_mem hr₀I)
    (Finset.disjoint_insert_left.mpr ⟨ha0_notX, hdisjI⟩) hJind
  rw [Finset.card_insert_of_notMem ha0_notI, hcardI] at hle; omega

/-- Under `hα_r₀`, every front segment `Ts[0]` is a clique! -/
private lemma front_clique_of_alpha (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    {P : List β} (hP : C.IsValid P) :
    ∀ u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega),
      ∀ v ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega), u ≠ v → C.G.Adj u v := by
  let Ts := splitByX C.X_G P
  have h0 : 0 < Ts.length := by rw [C.Ts_len hP]; omega
  let b0 := (Ts[0]'h0).getLast (C.Ts_ne hP _ (List.getElem_mem h0))
  by_cases hlen2 : 2 ≤ (Ts[0]'h0).length
  · have hchord := C.end_chord_front_of_alpha hα_r₀ hP hlen2
    have ⟨hr₀I, hdisjI, hcardI, hindI⟩ := C.I_R_spec hP
    have hb0I : b0 ∈ C.I_R hP := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩)
    -- Every `z ∈ Ts[0] \ {b0}` avoids `I_R(P) \ {b0}` and MUST be adjacent to `b0`!
    have hnot_adj_er : ∀ z ∈ Ts[0]'h0, z ≠ b0 → ∀ w ∈ (C.I_R hP).erase b0, ¬ C.G.Adj z w := by
      intro z hz hzne w hw
      have ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI with rfl | hw'
      · exact fun hadj => splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) z hz ((C.hr₀_adj _).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
        have hi0 : i.1 ≠ 0 := fun h => hwb0 (by
          congr 1; change (splitByX C.X_G P)[i.1] = (splitByX C.X_G P)[0]; simp [h])
        exact C.front_nonlast_not_adj_last_pos hP hchord hz hzne (by omega) i.2
    have hnot_mem_er : ∀ z ∈ Ts[0]'h0, z ≠ b0 → z ∉ (C.I_R hP).erase b0 := by
      intro z hz hzne hm
      have ⟨_, hzI⟩ := Finset.mem_erase.mp hm
      rcases Finset.mem_insert.mp hzI with h1 | hz'
      · exact C.Ts_not_r₀ hP (List.getElem_mem h0) hz h1
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
        by_cases hi0 : i.1 = 0
        · exact hzne (hi.symm.trans (by
            congr 1; change (splitByX C.X_G P)[i.1] = (splitByX C.X_G P)[0]; simp [hi0]))
        · exact C.Ts_pair_disj hP h0 i.2 (Ne.symm hi0) hz (hi ▸ List.getLast_mem _)
    have hadj_b0 : ∀ z ∈ Ts[0]'h0, z ≠ b0 → C.G.Adj z b0 := by
      intro z hz hzne; by_contra hn
      have hznotI : z ∉ C.I_R hP := fun hm =>
        hnot_mem_er z hz hzne (Finset.mem_erase.mpr ⟨hzne, hm⟩)
      have hznotX : z ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) z hz
      have hJind : C.G.IsIndepSet ((insert z (C.I_R hP) : Finset β) : Set β) := by
        intro a ha b hb hab hadj
        rcases Finset.mem_insert.mp ha with haeq | ha' <;> rcases Finset.mem_insert.mp hb with hbeq | hb'
        · exact hab (haeq.trans hbeq.symm)
        · rw [haeq] at hadj
          by_cases hbb0 : b = b0
          · exact hn (hbb0 ▸ hadj)
          · exact hnot_adj_er z hz hzne b (Finset.mem_erase.mpr ⟨hbb0, hb'⟩) hadj
        · rw [hbeq] at hadj
          by_cases hab0 : a = b0
          · exact hn (hab0 ▸ hadj.symm)
          · exact hnot_adj_er z hz hzne a (Finset.mem_erase.mpr ⟨hab0, ha'⟩) hadj.symm
        · exact hindI ha' hb' hab hadj
      have hle := hα_r₀ _ (Finset.mem_insert_of_mem hr₀I)
        (Finset.disjoint_insert_left.mpr ⟨hznotX, hdisjI⟩) hJind
      rw [Finset.card_insert_of_notMem hznotI, hcardI] at hle; omega
    intro u hu v hv huv
    by_cases hub0 : u = b0
    · rw [hub0]; exact (hadj_b0 v hv (hub0 ▸ huv.symm)).symm
    · by_cases hvb0 : v = b0
      · rw [hvb0]; exact hadj_b0 u hu (hvb0 ▸ huv)
      · by_contra hn
        let Base := (C.I_R hP).erase b0
        have hr₀B : C.r₀ ∈ Base := Finset.mem_erase.mpr
          ⟨(C.Ts_not_r₀ hP (List.getElem_mem h0) (List.getLast_mem _)).symm, hr₀I⟩
        have hdisjB : Disjoint Base C.X_G := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjI
        have hcardB : Base.card = C.m + 1 := by rw [Finset.card_erase_of_mem hb0I, hcardI]; omega
        have hu_notB : u ∉ Base := hnot_mem_er u hu hub0
        have hv_notB : v ∉ Base := hnot_mem_er v hv hvb0
        have hu_notX : u ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) u hu
        have hv_notX : v ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) v hv
        have hJind : C.G.IsIndepSet ((insert u (insert v Base) : Finset β) : Set β) := by
          intro a ha b hb hab hadj
          simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with haeq | haeq | haB <;> rcases hb with hbeq | hbeq | hbB
          · exact hab (haeq.trans hbeq.symm)
          · exact hn (haeq ▸ hbeq ▸ hadj)
          · exact hnot_adj_er u hu hub0 b hbB (haeq ▸ hadj)
          · exact hn (haeq ▸ hbeq ▸ hadj.symm)
          · exact hab (haeq.trans hbeq.symm)
          · exact hnot_adj_er v hv hvb0 b hbB (haeq ▸ hadj)
          · exact hnot_adj_er u hu hub0 a haB (hbeq ▸ hadj.symm)
          · exact hnot_adj_er v hv hvb0 a haB (hbeq ▸ hadj.symm)
          · exact hindI (Finset.mem_of_mem_erase haB) (Finset.mem_of_mem_erase hbB) hab hadj
        have hle := hα_r₀ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr₀B))
          (Finset.disjoint_insert_left.mpr ⟨hu_notX, Finset.disjoint_insert_left.mpr ⟨hv_notX, hdisjB⟩⟩) hJind
        rw [Finset.card_insert_of_notMem (by simp [huv, hu_notB]),
          Finset.card_insert_of_notMem hv_notB, hcardB] at hle; omega
  · -- Length 1: trivially a clique.
    intro u hu v hv huv
    have h1 : (Ts[0]'h0).length = 1 := by
      have := List.length_pos_of_ne_nil (C.Ts_ne hP _ (List.getElem_mem h0)); omega
    cases h' : Ts[0]'h0 with
    | nil => rw [h'] at h1; simp at h1
    | cons a t =>
      cases t with
      | nil =>
        rw [h'] at hu hv
        exact (huv ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)).elim
      | cons _ _ => rw [h'] at h1; simp at h1

/-- Under `hα_r₀`, every non-last vertex `z ∈ Ts[0] \ {b_0}` is completely isolated from
`V \ (Ts[0] ∪ X_G)` (Formula E4)! -/
private lemma front_interior_isolated_of_alpha (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    {P : List β} (hP : C.IsValid P)
    {z : β} (hz : z ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _)))
    {w : β} (hzw : C.G.Adj z w) :
    w ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∨ w ∈ C.X_G := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hw0, hwX⟩ := hnot
  have hclq := C.front_clique_of_alpha hα_r₀ hP
  obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, _⟩ := C.reorder_front_clique hP hclq hz hz_ne
  let Ts1 := splitByX C.X_G P1
  have h0 : 0 < Ts1.length := by rw [C.Ts_len hP1]; omega
  have hz_head : (Ts1[0]'h0).head (C.Ts_ne hP1 _ (List.getElem_mem h0)) = z := by
    have hT0 : Ts1[0]'h0 = H0 := by simp [Ts1, hTs1]
    simpa only [hT0] using hH0h
  by_cases hwP1 : w ∈ P1
  · have hP1eq : P1 = interleave Ts1 (P1.filter (fun u => decide (u ∈ C.X_G))) :=
      (interleave_splitByX C.X_G P1).symm
    rcases (mem_interleave (splitByX_length C.X_G P1) w).mp (hP1eq ▸ hwP1) with ⟨T, hT, hwT⟩ | hwxs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
      by_cases hj0 : j = 0
      · subst hj0
        have hT0 : Ts1[0]'hj = H0 := by simp [Ts1, hTs1]
        exact hw0 ((hH0mem w).mp (hT0 ▸ hwT))
      · by_cases hwh : w = (Ts1[j]'hj).head (C.Ts_ne hP1 _ (List.getElem_mem hj))
        · exact C.heads_nonadj hP1 (by omega : 0 < j) hj (by rw [hz_head, ← hwh]; exact hzw)
        · by_cases hwl : w = (Ts1[j]'hj).getLast (C.Ts_ne hP1 _ (List.getElem_mem hj))
          · exact C.not_adj_head0_last_pos hP1 (by omega) hj (by rw [hz_head, ← hwl]; exact hzw)
          · -- `w ∈ int(Ts1[j])`: rewire along `z ~ w` and pad `I_R(P^{(w)})` with `z`!
            obtain ⟨Lj, Rj, hTjeq⟩ := List.append_of_mem hwT
            have hLjne : Lj ≠ [] := by
              intro h0'; subst h0'; apply hwh
              have hTjeq' : Ts1[j]'hj = w :: Rj := by simpa using hTjeq
              simp [hTjeq']
            have hRjne : Rj ≠ [] := by
              intro h0'; subst h0'; apply hwl
              have hTjeq' : Ts1[j]'hj = Lj ++ [w] := hTjeq
              simp [hTjeq', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            have ⟨hPz, hTsz, _⟩ := C.rewire_head0_int hP1 (by omega) hj hLjne hRjne hTjeq
              (by rw [hz_head]; exact hzw)
            have ⟨hr₀I, hdisjI, hcardI, hindI⟩ := C.I_R_spec hPz
            have hz_notX : z ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem _) z hz
            -- Every tail in `I_R(P^{(w)})` is `r₀`, `Ts1[r].head` (`1 ≤ r ≤ j`), or `Ts1[r].getLast` (`j ≤ r ≤ m`).
            have htail_char : ∀ u ∈ C.I_R hPz, u = C.r₀ ∨
                (∃ (r : ℕ) (hr : r < Ts1.length), 1 ≤ r ∧
                  (u = (Ts1[r]'hr).head (C.Ts_ne hP1 _ (List.getElem_mem hr)) ∨
                   u = (Ts1[r]'hr).getLast (C.Ts_ne hP1 _ (List.getElem_mem hr)))) := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact Or.inl rfl
              · right
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
                set T := (splitByX C.X_G _)[i.1]'i.2 with hTdef
                have hTne : T ≠ [] := C.Ts_ne hPz T (hTdef ▸ List.getElem_mem i.2)
                have hTmem : T ∈ Lj.reverse ::
                    (((Ts1.drop 1).take (j - 1)).reverse.map List.reverse ++
                      ((Ts1[0]'h0).reverse ++ w :: Rj) :: Ts1.drop (j + 1)) := by
                  rw [← hTsz]; exact hTdef ▸ List.getElem_mem i.2
                rcases List.mem_cons.mp hTmem with h1 | h2
                · refine ⟨j, hj, by omega, Or.inl ?_⟩
                  have hLj_head : Lj.head hLjne = (Ts1[j]'hj).head (C.Ts_ne hP1 _ (List.getElem_mem hj)) := by
                    have hTjeq' : Ts1[j]'hj = Lj ++ w :: Rj := hTjeq
                    simp only [hTjeq', List.head_append_of_ne_nil hLjne]
                  change T.getLast hTne = _
                  simp only [h1, List.getLast_reverse, hLj_head]
                · rcases List.mem_append.mp h2 with h3 | h4
                  · obtain ⟨S, hS, hST⟩ := List.mem_map.mp h3
                    have hS_drop : S ∈ Ts1.drop 1 := List.mem_of_mem_take (List.mem_reverse.mp hS)
                    obtain ⟨k', hk', hSk'⟩ := List.mem_iff_getElem.mp hS_drop
                    have hr : k' + 1 < Ts1.length := by simp at hk'; omega
                    have hSeq : S = Ts1[k' + 1]'hr := by
                      rw [← hSk', List.getElem_drop]; congr 1; omega
                    refine ⟨k' + 1, hr, by omega, Or.inl ?_⟩
                    change T.getLast hTne = _
                    simp only [← hST, hSeq, List.getLast_reverse]
                  · rcases List.mem_cons.mp h4 with h5 | h6
                    · refine ⟨j, hj, by omega, Or.inr ?_⟩
                      have hRj_last : Rj.getLast hRjne = (Ts1[j]'hj).getLast (C.Ts_ne hP1 _ (List.getElem_mem hj)) := by
                        have hTjeq' : Ts1[j]'hj = Lj ++ w :: Rj := hTjeq
                        simp only [hTjeq', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                          List.getLast_cons hRjne]
                      change T.getLast hTne = _
                      simp only [h5, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                        List.getLast_cons hRjne, hRj_last]
                    · obtain ⟨k', hk', hTk'⟩ := List.mem_iff_getElem.mp h6
                      have hr : j + 1 + k' < Ts1.length := by simp at hk'; omega
                      have hTeq : T = Ts1[j + 1 + k']'hr := by
                        rw [← hTk', List.getElem_drop]
                      refine ⟨j + 1 + k', hr, by omega, Or.inr ?_⟩
                      change T.getLast hTne = _
                      simp only [hTeq]
            have hz_notI : z ∉ C.I_R hPz := by
              intro hm
              rcases htail_char z hm with h1 | ⟨r, hr, hr1, h2 | h2⟩
              · exact C.Ts_not_r₀ hP (List.getElem_mem _) hz h1
              · exact C.Ts_pair_disj hP1 h0 hr (by omega) (by rw [← hz_head]; exact List.head_mem _)
                  (h2 ▸ List.head_mem _)
              · exact C.Ts_pair_disj hP1 h0 hr (by omega) (by rw [← hz_head]; exact List.head_mem _)
                  (h2 ▸ List.getLast_mem _)
            have hz_not_adj : ∀ u ∈ C.I_R hPz, ¬ C.G.Adj z u := by
              intro u hu hadj
              rcases htail_char u hu with rfl | ⟨r, hr, hr1, rfl | rfl⟩
              · exact hz_notX ((C.hr₀_adj _).mp hadj.symm)
              · exact C.heads_nonadj hP1 (by omega : 0 < r) hr (by rw [hz_head]; exact hadj)
              · exact C.not_adj_head0_last_pos hP1 hr1 hr (by rw [hz_head]; exact hadj)
            have hJind : C.G.IsIndepSet ((insert z (C.I_R hPz) : Finset β) : Set β) := by
              intro a ha b hb hab hadj
              rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact hab rfl
              · exact hz_not_adj b hb' hadj
              · exact hz_not_adj a ha' hadj.symm
              · exact hindI ha' hb' hab hadj
            have hle := hα_r₀ _ (Finset.mem_insert_of_mem hr₀I)
              (Finset.disjoint_insert_left.mpr ⟨hz_notX, hdisjI⟩) hJind
            rw [Finset.card_insert_of_notMem hz_notI, hcardI] at hle; omega
    · exact hwX ((C.xs_mem hP1 w).mp hwxs)
  · exact C.not_adj_head0_ext hP1 hwP1 (by rw [hz_head]; exact hzw)

/-! #### Zero-`hα` Permutation-Count Rewiring Engine, All-Cliques Isolation, Formulas F6–F10ext & Step D -/

/-- One-line `Perm`-based `Nodup` + coverage + length contradiction for ANY path `Q` that
rearranges `C.r₀ :: (Qint ++ (Qw ++ P))`! Eliminates all manual `Nodup`/`mem` boilerplate. -/
private lemma contradict_of_perm (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {Q Qint Qw : List β}
    (hQint_nd : Qint.Nodup) (hQint_ext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))))
    (hQch : Q.IsChain C.G.Adj) : False := by
  have hr₀P : C.r₀ ∉ P := C.valid_r₀_not_mem hP
  have hBase_nd : (C.r₀ :: (Qint ++ (Qw ++ P))).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨hQint_nd,
      List.nodup_append.mpr ⟨hQw_nd, hP.1, fun a ha b hb h => (hQw_ext a ha).1 (h ▸ hb)⟩,
      fun a ha b hb h => by
        subst h
        rcases List.mem_append.mp hb with h1 | h2
        · exact (hQw_ext a h1).2.2 ha
        · exact (hQint_ext a ha).1 h2⟩⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact (hQint_ext C.r₀ h1).2 rfl
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact (hQw_ext C.r₀ h3).2.1 rfl
      · exact hr₀P h4
  have hQnd : Q.Nodup := hperm.nodup_iff.mpr hBase_nd
  have hcov : ∀ u ∈ P, u ∈ Q := fun u hu =>
    hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hu)))
  have hlen : P.length < Q.length := by
    rw [hperm.length_eq]; simp only [List.length_cons, List.length_append]; omega
  exact C.valid_contradiction hP hQnd hQch (Or.inr hcov) hlen

/-- Special case of `contradict_of_perm` with `Qint = []` and `Qw = []`. -/
private lemma contradict_of_perm0 (C : PathCore β) {P Q : List β} (hP : C.IsValid P)
    (hperm : Q.Perm (C.r₀ :: P)) (hQch : Q.IsChain C.G.Adj) : False :=
  C.contradict_of_perm hP (Qint := []) (Qw := []) List.nodup_nil (fun _ h => (List.not_mem_nil h).elim)
    List.nodup_nil (fun _ h => (List.not_mem_nil h).elim) (by simpa using hperm) hQch

/-- Special case of `contradict_of_perm` with `Qw = []`. -/
private lemma contradict_of_perm1 (C : PathCore β) {P Q Qint : List β} (hP : C.IsValid P)
    (hQint_nd : Qint.Nodup) (hQint_ext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hperm : Q.Perm (C.r₀ :: (Qint ++ P))) (hQch : Q.IsChain C.G.Adj) : False :=
  C.contradict_of_perm hP (Qw := []) hQint_nd hQint_ext List.nodup_nil
    (fun _ h => (List.not_mem_nil h).elim) (by simpa using hperm) hQch

/-- Clique chain `H` covering `T` is a `List.Perm` of `T` (for `count_eq` in `List.perm_iff_count`). -/
private lemma ak3_perm_of_nodup_toFinset {γ : Type*} [DecidableEq γ] {H T : List γ}
    (hHnd : H.Nodup) (hTnd : T.Nodup) (hmem : ∀ u, u ∈ H ↔ u ∈ T.toFinset) : H.Perm T :=
  (List.perm_ext_iff_of_nodup hHnd hTnd).mpr (fun u => by simpa using hmem u)

private lemma iso_all_cliques_j1 (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
    {w : β} (hw1 : w ∈ (splitByX C.X_G P1)[1]'(by rw [C.Ts_len hP1]; have := C.hm2; omega))
    (hwl : w ≠ ((splitByX C.X_G P1)[1]'(by rw [C.Ts_len hP1]; have := C.hm2; omega)).getLast
      (C.Ts_ne hP1 _ (List.getElem_mem _)))
    (hclq1 : ∀ u ∈ ((splitByX C.X_G P1)[1]'(by rw [C.Ts_len hP1]; have := C.hm2; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P1)[1]'(by rw [C.Ts_len hP1]; have := C.hm2; omega)).toFinset, u ≠ v → C.G.Adj u v)
    (hzw : C.G.Adj (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head
      (C.Ts_ne hP1 _ (List.getElem_mem _))) w) : False := by
  let Ts1 := splitByX C.X_G P1
  let xs1 := P1.filter (fun u => decide (u ∈ C.X_G))
  have hlen1 : Ts1.length = xs1.length + 1 := splitByX_length C.X_G P1
  have hxs1_len : xs1.length = C.m := C.xs_len hP1
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts1.length := by omega
  have h1 : 1 < Ts1.length := by omega
  have hP1eq : P1 = interleave Ts1 xs1 := (interleave_splitByX C.X_G P1).symm
  obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, hH1h, hH1l⟩ :=
    clique_chain_between_bj hclq1 (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr (List.getLast_mem _)) hwl
  have hH1p : H1.Perm (Ts1[1]'h1) := ak3_perm_of_nodup_toFinset hH1nd (C.Ts_nodup hP1 h1) hH1mem
  obtain ⟨_, _, R, _, _, _, hsp, _, _, _, _, _, _, hL0, hM1, _⟩ :=
    ak3_split_two hlen1 (C.Ts_ne hP1) (a := 0) (b := 1) (by omega) (by omega)
  have hPsplit : P1 = (Ts1[0]'h0) ++ xs1[0] :: ((Ts1[1]'h1) ++ xs1[1] :: R) :=
    hP1eq.trans (by simpa only [hL0 rfl, hM1 rfl] using hsp)
  have hT0ch : (Ts1[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP1.2.1)
  have hT0x0 : C.G.Adj ((Ts1[0]'h0).getLast (C.Ts_ne hP1 _ (List.getElem_mem h0))) xs1[0] :=
    adj_across_append_bj (hPsplit ▸ hP1.2.1) (C.Ts_ne hP1 _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
    (C.Ts_ne hP1 _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP1.2.1))).2
  have hT1x1 : C.G.Adj ((Ts1[1]'h1).getLast (C.Ts_ne hP1 _ (List.getElem_mem h1))) xs1[1] :=
    adj_across_append_bj hR1ch (C.Ts_ne hP1 _ (List.getElem_mem h1)) (List.cons_ne_nil _ _)
  have hx1Rch : (xs1[1] :: R).IsChain C.G.Adj := isChain_of_append_r_bj hR1ch
  have hr_x0 : C.G.Adj C.r₀ xs1[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP1 _).mp (List.getElem_mem _))
  let Q := [C.r₀, xs1[0]] ++ (Ts1[0]'h0).reverse ++ H1 ++ xs1[1] :: R
  have hperm : Q.Perm (C.r₀ :: P1) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH1p.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ([C.r₀, xs1[0]] ++ (Ts1[0]'h0).reverse).IsChain C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩)
        (isChain_reverse_of hT0ch) (fun _ _ => by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_reverse]; exact hT0x0.symm)
    have h123 : ([C.r₀, xs1[0]] ++ (Ts1[0]'h0).reverse ++ H1).IsChain C.G.Adj :=
      isChain_append_adj_of h12 hH1ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (C.Ts_ne hP1 _ (List.getElem_mem h0))),
          List.getLast_reverse, hH1h]; exact hzw)
    exact isChain_append_adj_of h123 hx1Rch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hH1ne, hH1l, List.head_cons]; exact hT1x1)
  exact C.contradict_of_perm0 hP1 hperm hQch

private lemma iso_all_cliques_mid (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    {w : β} (hwj : w ∈ (splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega))
    (hwl : w ≠ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).getLast
      (C.Ts_ne hP1 _ (List.getElem_mem _)))
    (hclqj : ∀ u ∈ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    (hzw : C.G.Adj (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head
      (C.Ts_ne hP1 _ (List.getElem_mem _))) w) : False := by
  let Ts1 := splitByX C.X_G P1
  let xs1 := P1.filter (fun u => decide (u ∈ C.X_G))
  have hlen1 : Ts1.length = xs1.length + 1 := splitByX_length C.X_G P1
  have hxs1_len : xs1.length = C.m := C.xs_len hP1
  have h0 : 0 < Ts1.length := by omega
  have hj : j < Ts1.length := by omega
  have hP1eq : P1 = interleave Ts1 xs1 := (interleave_splitByX C.X_G P1).symm
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hclqj (List.mem_toFinset.mpr hwj) (List.mem_toFinset.mpr (List.getLast_mem _)) hwl
  have hHjp : Hj.Perm (Ts1[j]'hj) := ak3_perm_of_nodup_toFinset hHjnd (C.Ts_nodup hP1 hj) hHjmem
  obtain ⟨M, R, hM, _, hsp, _, _, _, _⟩ := ak3_split_three_seg hlen1 (C.Ts_ne hP1) hj2 (by omega)
  have hPsplit : P1 = (Ts1[0]'h0) ++ xs1[0] :: (M ++ xs1[j - 1] :: ((Ts1[j]'hj) ++ xs1[j] :: R)) :=
    hP1eq.trans hsp
  have hT0ch : (Ts1[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP1.2.1)
  have hT0x0 : C.G.Adj ((Ts1[0]'h0).getLast (C.Ts_ne hP1 _ (List.getElem_mem h0))) xs1[0] :=
    adj_across_append_bj (hPsplit ▸ hP1.2.1) (C.Ts_ne hP1 _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have ⟨hx0M, hR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP1.2.1))
  have hx0Mh : C.G.Adj xs1[0] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxj1 : C.G.Adj (M.getLast hM) xs1[j - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hR2ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
    (C.Ts_ne hP1 _ (List.getElem_mem hj)) _) (isChain_of_append_r_bj hR1ch)).2
  have hTjxj : C.G.Adj ((Ts1[j]'hj).getLast (C.Ts_ne hP1 _ (List.getElem_mem hj))) xs1[j] :=
    adj_across_append_bj hR2ch (C.Ts_ne hP1 _ (List.getElem_mem hj)) (List.cons_ne_nil _ _)
  have hxjRch : (xs1[j] :: R).IsChain C.G.Adj := isChain_of_append_r_bj hR2ch
  have hr_xj1 : C.G.Adj C.r₀ xs1[j - 1] := (C.hr₀_adj _).mpr ((C.xs_mem hP1 _).mp (List.getElem_mem _))
  let Q := (([C.r₀, xs1[j - 1]] ++ M.reverse) ++ [xs1[0]]) ++ (Ts1[0]'h0).reverse ++ Hj ++ xs1[j] :: R
  have hperm : Q.Perm (C.r₀ :: P1) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hHjp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have ha : ([C.r₀, xs1[j - 1]] ++ M.reverse).IsChain C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_xj1, List.isChain_singleton _⟩)
        (isChain_reverse_of hMch) (fun _ _ => by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_reverse]; exact hMxj1.symm)
    have hpl : (([C.r₀, xs1[j - 1]] ++ M.reverse) ++ [xs1[0]]).IsChain C.G.Adj :=
      isChain_append_adj_of ha (List.isChain_singleton _) (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
          List.getLast_reverse, List.head_singleton]; exact hx0Mh.symm)
    have h12 := isChain_append_adj_of hpl (isChain_reverse_of hT0ch) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_reverse]; exact hT0x0.symm)
    have h123 := isChain_append_adj_of h12 hHjch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (C.Ts_ne hP1 _ (List.getElem_mem h0))),
        List.getLast_reverse, hHjh]; exact hzw)
    exact isChain_append_adj_of h123 hxjRch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hHjne, hHjl, List.head_cons]; exact hTjxj)
  exact C.contradict_of_perm0 hP1 hperm hQch

private lemma iso_all_cliques_last (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
    {w : β} (hwm : w ∈ (splitByX C.X_G P1)[C.m]'(by rw [C.Ts_len hP1]; omega))
    (hclqm : ∀ u ∈ ((splitByX C.X_G P1)[C.m]'(by rw [C.Ts_len hP1]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P1)[C.m]'(by rw [C.Ts_len hP1]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    (hzw : C.G.Adj (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head
      (C.Ts_ne hP1 _ (List.getElem_mem _))) w) : False := by
  let Ts1 := splitByX C.X_G P1
  let xs1 := P1.filter (fun u => decide (u ∈ C.X_G))
  have hlen1 : Ts1.length = xs1.length + 1 := splitByX_length C.X_G P1
  have hxs1_len : xs1.length = C.m := C.xs_len hP1
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts1.length := by omega
  have hm : C.m < Ts1.length := by omega
  have hP1eq : P1 = interleave Ts1 xs1 := (interleave_splitByX C.X_G P1).symm
  obtain ⟨Hm, _, hHmnd, hHmch, hHmmem, hHmh⟩ := clique_chain_from_bj hclqm (List.mem_toFinset.mpr hwm)
  have hHmp : Hm.Perm (Ts1[C.m]'hm) := ak3_perm_of_nodup_toFinset hHmnd (C.Ts_nodup hP1 hm) hHmmem
  obtain ⟨_, M, _, _, hM, _, hsp, _, _, _, _, _, _, hL0, _, hRlast⟩ :=
    ak3_split_two hlen1 (C.Ts_ne hP1) (a := 0) (b := C.m - 1) (by omega) (by omega)
  have hTsm : Ts1[xs1.length]'(by omega) = Ts1[C.m]'hm := by congr 1
  have hPsplit : P1 = (Ts1[0]'h0) ++ xs1[0] :: (M ++ xs1[C.m - 1] :: (Ts1[C.m]'hm)) :=
    hP1eq.trans (by simpa only [hL0 rfl, hRlast (by omega), hTsm] using hsp)
  have hT0ch : (Ts1[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP1.2.1)
  have hT0x0 : C.G.Adj ((Ts1[0]'h0).getLast (C.Ts_ne hP1 _ (List.getElem_mem h0))) xs1[0] :=
    adj_across_append_bj (hPsplit ▸ hP1.2.1) (C.Ts_ne hP1 _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have ⟨hx0M, hR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP1.2.1))
  have hx0Mh : C.G.Adj xs1[0] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxm1 : C.G.Adj (M.getLast hM) xs1[C.m - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hr_xm1 : C.G.Adj C.r₀ xs1[C.m - 1] := (C.hr₀_adj _).mpr ((C.xs_mem hP1 _).mp (List.getElem_mem _))
  let Q := (([C.r₀, xs1[C.m - 1]] ++ M.reverse) ++ [xs1[0]]) ++ (Ts1[0]'h0).reverse ++ Hm
  have hperm : Q.Perm (C.r₀ :: P1) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hHmp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have ha : ([C.r₀, xs1[C.m - 1]] ++ M.reverse).IsChain C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_xm1, List.isChain_singleton _⟩)
        (isChain_reverse_of hMch) (fun _ _ => by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_reverse]; exact hMxm1.symm)
    have hpl : (([C.r₀, xs1[C.m - 1]] ++ M.reverse) ++ [xs1[0]]).IsChain C.G.Adj :=
      isChain_append_adj_of ha (List.isChain_singleton _) (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
          List.getLast_reverse, List.head_singleton]; exact hx0Mh.symm)
    have h12 := isChain_append_adj_of hpl (isChain_reverse_of hT0ch) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_reverse]; exact hT0x0.symm)
    exact isChain_append_adj_of h12 hHmch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (C.Ts_ne hP1 _ (List.getElem_mem h0))),
        List.getLast_reverse, hHmh]; exact hzw)
  exact C.contradict_of_perm0 hP1 hperm hQch

/-- **Theorem B2.0(2) (Zero-`hα` `All-Cliques ⇒ front_interior_isolated`)**:
If every segment `T ∈ splitByX C.X_G P` is a clique, then every `z ∈ Ts[0] \ {b_0}` is
isolated from `V \ (Ts[0] ∪ X_G)`. -/
private lemma front_interior_isolated_of_all_cliques (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq_all : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v)
    {z : β} (hz : z ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _)))
    {w : β} (hzw : C.G.Adj z w) :
    w ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∨ w ∈ C.X_G := by
  by_contra hnot; push Not at hnot; obtain ⟨hw0, hwX⟩ := hnot
  have h0_orig : 0 < (splitByX C.X_G P).length := by rw [C.Ts_len hP]; omega
  obtain ⟨P1, H0, hH0ne, hP1, hTs1, _, hH0mem, hH0h, _⟩ :=
    C.reorder_front_clique hP (hclq_all _ (List.getElem_mem h0_orig)) hz hz_ne
  let Ts1 := splitByX C.X_G P1
  have hTs1_len : Ts1.length = C.m + 1 := C.Ts_len hP1
  have h0 : 0 < Ts1.length := by omega
  have hT0eq : Ts1[0]'h0 = H0 := by simp [Ts1, hTs1]
  have hz_head : (Ts1[0]'h0).head (C.Ts_ne hP1 _ (List.getElem_mem h0)) = z := by
    simpa only [hT0eq] using hH0h
  have hclq1 : ∀ (j : ℕ) (hj : j < Ts1.length),
      ∀ u ∈ (Ts1[j]'hj).toFinset, ∀ v ∈ (Ts1[j]'hj).toFinset, u ≠ v → C.G.Adj u v := by
    intro j hj u hu v hv huv
    have hu' := List.mem_toFinset.mp hu; have hv' := List.mem_toFinset.mp hv
    have hTjmem : Ts1[j]'hj ∈ H0 :: (splitByX C.X_G P).tail := by rw [← hTs1]; exact List.getElem_mem hj
    rcases List.mem_cons.mp hTjmem with h1 | h2
    · exact hclq_all _ (List.getElem_mem h0_orig) u ((hH0mem u).mp (h1 ▸ hu')) v ((hH0mem v).mp (h1 ▸ hv')) huv
    · exact hclq_all _ (List.mem_of_mem_tail h2) u hu' v hv' huv
  by_cases hwP1 : w ∈ P1
  · have hP1eq : P1 = interleave Ts1 (P1.filter (fun u => decide (u ∈ C.X_G))) :=
      (interleave_splitByX C.X_G P1).symm
    rcases (mem_interleave (splitByX_length C.X_G P1) w).mp (hP1eq ▸ hwP1) with ⟨T, hT, hwT⟩ | hwxs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
      have hjTs : j < Ts1.length := hj
      by_cases hj0 : j = 0
      · subst hj0; exact hw0 ((hH0mem w).mp (hT0eq ▸ hwT))
      · by_cases hwl : w = (Ts1[j]'hj).getLast (C.Ts_ne hP1 _ (List.getElem_mem hj))
        · exact C.not_adj_head0_last_pos hP1 (by omega) hj (by rw [hz_head, ← hwl]; exact hzw)
        · by_cases hj1 : j = 1
          · subst hj1; exact C.iso_all_cliques_j1 hP1 hwT hwl (hclq1 1 hj) (by rw [hz_head]; exact hzw)
          · by_cases hjm : j = C.m
            · subst hjm; exact C.iso_all_cliques_last hP1 hwT (hclq1 C.m hj) (by rw [hz_head]; exact hzw)
            · exact C.iso_all_cliques_mid hP1 (by omega) (by omega) hwT hwl (hclq1 j hj) (by rw [hz_head]; exact hzw)
    · exact hwX ((C.xs_mem hP1 w).mp hwxs)
  · exact C.not_adj_head0_ext hP1 hwP1 (by rw [hz_head]; exact hzw)

/-- **Formula F6 (zero `hα`)**: No external `Qint` bridges `Ts[a].getLast` to `Ts[b].getLast`
(`0 ≤ a < b < m`). -/
private lemma no_pred_bridge (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {a b : ℕ} (hab : a < b) (hb : b < (P.filter (fun u => decide (u ∈ C.X_G))).length)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hbr : (((splitByX C.X_G P)[a]'(by rw [splitByX_length]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX C.X_G P)[b]'(by rw [splitByX_length]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨L, M, R, hL, hM, hR, hsp, _, hLl, _, hMl, _, _, _, _, _⟩ :=
    ak3_split_two hlen (C.Ts_ne hP) hab hb
  have hPsplit : P = L ++ xs[a] :: (M ++ xs[b] :: R) := hPeq.trans hsp
  have hLch : L.IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨hx_M, hR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hxaMh : C.G.Adj xs[a] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hx_M
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hxbR, hRch⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hR1ch)
  have hxa_r : C.G.Adj xs[a] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_xb : C.G.Adj C.r₀ xs[b] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (L ++ Qint ++ M.reverse) ++ [xs[a], C.r₀, xs[b]] ++ R
  have hperm : Q.Perm (C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : (L ++ Qint ++ M.reverse).IsChain C.G.Adj :=
      ak3_isChain_bridge hL (List.reverse_ne_nil_iff.mpr hM) hLch (isChain_reverse_of hMch)
        (by rw [hLl, List.head_reverse, hMl]; exact hbr)
    have hmid_ch : ([xs[a], C.r₀, xs[b]] : List β).IsChain C.G.Adj :=
      List.isChain_cons_cons.mpr ⟨hxa_r, List.isChain_cons_cons.mpr ⟨hr_xb, List.isChain_singleton _⟩⟩
    have h123 : ((L ++ Qint ++ M.reverse) ++ [xs[a], C.r₀, xs[b]]).IsChain C.G.Adj :=
      isChain_append_adj_of h12 hmid_ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
          List.getLast_reverse, List.head_cons]; exact hxaMh.symm)
    exact isChain_append_adj_of h123 hRch (fun _ _ => by
      simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxbR)
  exact C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Formula F7a (zero `hα`)**: Given `Ts[0].head ~ xs[m - 1]`, `Ts[m]` clique, `aj ∈ Ts[m]`,
no external `Qint` bridges `Ts[0].getLast` to `aj`. -/
private lemma coupled_no_far_bridge_last (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq_m : ∀ u ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    (hT0h_xm : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[C.m - 1]'(by rw [C.xs_len hP]; have := C.hm2; omega)))
    {aj : β} (haj : aj ∈ (splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [aj])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have hm : C.m < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh⟩ := clique_chain_from_bj hclq_m (List.mem_toFinset.mpr haj)
  have hHmp : Hm.Perm (Ts[C.m]'hm) := ak3_perm_of_nodup_toFinset hHmnd (C.Ts_nodup hP hm) hHmmem
  obtain ⟨_, M, _, _, hM, _, hsp, _, _, _, _, _, _, hL0, _, hRlast⟩ :=
    ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := C.m - 1) (by omega) (by omega)
  have hTsm : Ts[xs.length]'(by omega) = Ts[C.m]'hm := by congr 1
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[C.m - 1] :: (Ts[C.m]'hm)) :=
    hPeq.trans (by simpa only [hL0 rfl, hRlast (by omega), hTsm] using hsp)
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨hx0M, hR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0Mh : C.G.Adj xs[0] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxm : C.G.Adj (M.getLast hM) xs[C.m - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (([C.r₀, xs[0]] ++ M) ++ [xs[C.m - 1]]) ++ ((Ts[0]'h0) ++ Qint ++ Hm)
  have hperm : Q.Perm (C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hHmp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have hPleft_ch : (([C.r₀, xs[0]] ++ M) ++ [xs[C.m - 1]]).IsChain C.G.Adj :=
      isChain_append_adj_of
        (isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩) hMch
          (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0Mh))
        (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hM, List.head_singleton]; exact hMxm)
    have h234 : ((Ts[0]'h0) ++ Qint ++ Hm).IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hHmne hT0ch hHmch (by rw [hHmh]; exact hbr)
    exact isChain_append_adj_of hPleft_ch h234 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (C.Ts_ne hP _ (List.getElem_mem h0)) _),
        List.head_append_of_ne_nil (C.Ts_ne hP _ (List.getElem_mem h0))]
      exact hT0h_xm.symm)
  exact C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Formula F7b (zero `hα`)**: Given `2 ≤ j < m`, `Ts[0].head ~ xs[j - 1]`, `Ts[j]` clique,
`aj ∈ Ts[j] \ {Ts[j].getLast}`, no external `Qint` bridges `Ts[0].getLast` to `aj`. -/
private lemma coupled_no_far_bridge_mid (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    (hclq_j : ∀ u ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    (hT0h_xj : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[j - 1]'(by rw [C.xs_len hP]; omega)))
    {aj : β} (haj : aj ∈ (splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega))
    (haj_ne : aj ≠ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [aj])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have h0 : 0 < Ts.length := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hclq_j (List.mem_toFinset.mpr haj) (List.mem_toFinset.mpr (List.getLast_mem _)) haj_ne
  have hHjp : Hj.Perm (Ts[j]'hj) := ak3_perm_of_nodup_toFinset hHjnd (C.Ts_nodup hP hj) hHjmem
  obtain ⟨M, R, hM, _, hsp, _, _, _, _⟩ := ak3_split_three_seg hlen (C.Ts_ne hP) hj2 (by omega)
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[j - 1] :: ((Ts[j]'hj) ++ xs[j] :: R)) :=
    hPeq.trans hsp
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨hx0M, hR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0Mh : C.G.Adj xs[0] (M.head hM) := by simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxj1 : C.G.Adj (M.getLast hM) xs[j - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hR2ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
    (C.Ts_ne hP _ (List.getElem_mem hj)) _) (isChain_of_append_r_bj hR1ch)).2
  have hTjxj : C.G.Adj ((Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))) xs[j] :=
    adj_across_append_bj hR2ch (C.Ts_ne hP _ (List.getElem_mem hj)) (List.cons_ne_nil _ _)
  have hxjRch : (xs[j] :: R).IsChain C.G.Adj := isChain_of_append_r_bj hR2ch
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (([C.r₀, xs[0]] ++ M) ++ [xs[j - 1]]) ++ ((Ts[0]'h0) ++ Qint ++ (Hj ++ xs[j] :: R))
  have hperm : Q.Perm (C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hHjp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have hPleft_ch : (([C.r₀, xs[0]] ++ M) ++ [xs[j - 1]]).IsChain C.G.Adj :=
      isChain_append_adj_of
        (isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩) hMch
          (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0Mh))
        (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hM, List.head_singleton]; exact hMxj1)
    have hPright_ch : (Hj ++ xs[j] :: R).IsChain C.G.Adj :=
      isChain_append_adj_of hHjch hxjRch (fun _ _ => by rw [hHjl, List.head_cons]; exact hTjxj)
    have h234 : ((Ts[0]'h0) ++ Qint ++ (Hj ++ xs[j] :: R)).IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0))
        (List.append_ne_nil_of_left_ne_nil hHjne _) hT0ch hPright_ch
        (by rw [List.head_append_of_ne_nil hHjne, hHjh]; exact hbr)
    exact isChain_append_adj_of hPleft_ch h234 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (C.Ts_ne hP _ (List.getElem_mem h0)) _),
        List.head_append_of_ne_nil (C.Ts_ne hP _ (List.getElem_mem h0))]
      exact hT0h_xj.symm)
  exact C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Formula F8_ext (zero `hα`)**: External bridge `Ts[0].getLast - Qint - Ts[1].head` and
external chain `xs[0] - Qw - z` (`z ∈ Ts[m]`, `Ts[m]` clique, `Qw` disjoint from `P, r₀, Qint`). -/
private lemma contradiction_F8_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq_m : ∀ u ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    {Qint Qw : List β} {z : β} (hz : z ∈ (splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega))
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).head
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; have := C.hm2; omega)) ::
      (Qw ++ [z])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have hm : C.m < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh⟩ := clique_chain_from_bj hclq_m (List.mem_toFinset.mpr hz)
  have hHmp : Hm.Perm (Ts[C.m]'hm) := ak3_perm_of_nodup_toFinset hHmnd (C.Ts_nodup hP hm) hHmmem
  obtain ⟨_, M, _, _, hM, _, hsp, _, _, hMh, _, _, _, hL0, _, hRlast⟩ :=
    ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := C.m - 1) (by omega) (by omega)
  have hTsm : Ts[xs.length]'(by omega) = Ts[C.m]'hm := by congr 1
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[C.m - 1] :: (Ts[C.m]'hm)) :=
    hPeq.trans (by simpa only [hL0 rfl, hRlast (by omega), hTsm] using hsp)
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxm : C.G.Adj (M.getLast hM) xs[C.m - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hxm_r : C.G.Adj xs[C.m - 1] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M) ++ ([xs[C.m - 1], C.r₀, xs[0]] ++ Qw ++ Hm)
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hHmp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M).IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
    have h34 : ([xs[C.m - 1], C.r₀, xs[0]] ++ Qw ++ Hm).IsChain C.G.Adj :=
      ak3_isChain_bridge (List.cons_ne_nil _ _) hHmne
        (List.isChain_cons_cons.mpr ⟨hxm_r, List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩⟩)
        hHmch (by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hHmh]; exact hbr_w)
    exact isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxm)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- **Formula F9_ext (zero `hα`)**: External bridge `Ts[0].getLast - Qint - Ts[1].head` and
external chain `xs[0] - Qw - Ts[j].getLast` (`2 ≤ j < m`, `Qw` disjoint from `P, r₀, Qint`). -/
private lemma contradiction_F9_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    {Qint Qw : List β}
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; omega)).head
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; omega)) ::
      (Qw ++ [((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have h0 : 0 < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨_, M, R, _, hM, hR, hsp, _, _, hMh, hMl, _, _, hL0, _, _⟩ :=
    ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := j) (by omega) (by omega)
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[j] :: R) :=
    hPeq.trans (by simpa only [hL0 rfl] using hsp)
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hxjR, hRch⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hR1ch)
  have hx0_r : C.G.Adj xs[0] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_xj : C.G.Adj C.r₀ xs[j] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M) ++ Qw.reverse ++ ([xs[0], C.r₀, xs[j]] ++ R)
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M).IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
    have hbr_w_rev : ((M.getLast hM) :: (Qw.reverse ++ [xs[0]])).IsChain C.G.Adj := by
      have h1 := isChain_reverse_of hbr_w
      have hrev_eq : (xs[0] :: (Qw ++ [(Ts[j]'(by omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _))])).reverse =
          (M.getLast hM) :: (Qw.reverse ++ [xs[0]]) := by
        simp [hMl, List.reverse_cons, List.reverse_append]
      rwa [hrev_eq] at h1
    have h34 : ([xs[0], C.r₀, xs[j]] ++ R).IsChain C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hx0_r, List.isChain_cons_cons.mpr ⟨hr_xj, List.isChain_singleton _⟩⟩)
        hRch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxjR)
    exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ hM) (List.cons_ne_nil _ _) h12 h34
      (by rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hbr_w_rev)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- **Formula F10_ext (zero `hα`)**: External bridge `Ts[0].getLast - Qint - Ts[1].head` and
external chain `xs[0] - Qw - z` (`2 ≤ j < m`, `Ts[j]` clique, `z ∈ Ts[j] \ {Ts[j].getLast}`). -/
private lemma contradiction_F10_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    (hclq_j : ∀ u ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    {Qint Qw : List β} {z : β} (hz : z ∈ (splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).getLast
      (C.Ts_ne hP _ (List.getElem_mem _)))
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; omega)).head
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; omega)) ::
      (Qw ++ [z])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have h0 : 0 < Ts.length := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hclq_j (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (List.getLast_mem _)) hz_ne
  have hHjp : Hj.Perm (Ts[j]'hj) := ak3_perm_of_nodup_toFinset hHjnd (C.Ts_nodup hP hj) hHjmem
  obtain ⟨M, R, hM, _, hsp, hMh, _, _, _⟩ := ak3_split_three_seg hlen (C.Ts_ne hP) hj2 (by omega)
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[j - 1] :: ((Ts[j]'hj) ++ xs[j] :: R)) :=
    hPeq.trans hsp
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
  have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
  have hMxj1 : C.G.Adj (M.getLast hM) xs[j - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hR2ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
    (C.Ts_ne hP _ (List.getElem_mem hj)) _) (isChain_of_append_r_bj hR1ch)).2
  have hTjxj : C.G.Adj ((Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))) xs[j] :=
    adj_across_append_bj hR2ch (C.Ts_ne hP _ (List.getElem_mem hj)) (List.cons_ne_nil _ _)
  have hxjRch : (xs[j] :: R).IsChain C.G.Adj := isChain_of_append_r_bj hR2ch
  have hxj1_r : C.G.Adj xs[j - 1] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M) ++ ([xs[j - 1], C.r₀, xs[0]] ++ Qw ++ (Hj ++ xs[j] :: R))
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u
    conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hHjp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M).IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
    have hHjR : (Hj ++ xs[j] :: R).IsChain C.G.Adj :=
      isChain_append_adj_of hHjch hxjRch (fun _ _ => by rw [hHjl, List.head_cons]; exact hTjxj)
    have h34 : ([xs[j - 1], C.r₀, xs[0]] ++ Qw ++ (Hj ++ xs[j] :: R)).IsChain C.G.Adj :=
      ak3_isChain_bridge (List.cons_ne_nil _ _) (List.append_ne_nil_of_left_ne_nil hHjne _)
        (List.isChain_cons_cons.mpr ⟨hxj1_r, List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩⟩)
        hHjR (by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil hHjne, hHjh]; exact hbr_w)
    exact isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxj1)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- **Unified Step D Engine (zero `hα`)**: Suppose `Ts[0]` is bridged to `Ts[1].head` via
`Qint` (lying in `G - X_G`, reachable from `Ts[0].getLast`, disjoint from `P, r₀`), every
segment `Ts[2..m]` is a clique, and no path in `G - X_G` connects `Ts[0] ∪ Ts[1]` to
`⋃_{s ≥ 2} Ts[s]`. Then `xs[0]` CANNOT touch ANY vertex `w ∉ X_G` in the `G - X_G` component
of ANY `Ts[r].head` (`2 ≤ r ≤ m`)! -/
private lemma stepD_x0_misses_other_comp (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq_ge2 : ∀ (j : ℕ) (hj : j < (splitByX C.X_G P).length), 2 ≤ j →
      ∀ u ∈ (splitByX C.X_G P)[j], ∀ v ∈ (splitByX C.X_G P)[j], u ≠ v → C.G.Adj u v)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQreach : ∀ q ∈ Qint, ∃ hqX : q ∉ C.X_G,
      (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)),
          splitByX_disjoint_X C.X_G P _ (List.getElem_mem _) _ (List.getLast_mem _)⟩
        ⟨q, hqX⟩)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).head
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj)
    (hno_cross : ∀ (s : ℕ) (hs : s < (splitByX C.X_G P).length), 2 ≤ s →
      ∀ u, (u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∨
            u ∈ (splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)) →
      ∀ v ∈ (splitByX C.X_G P)[s]'hs,
      ∀ (huX : u ∉ C.X_G) (hvX : v ∉ C.X_G),
      ¬ (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable ⟨u, huX⟩ ⟨v, hvX⟩)
    {r : ℕ} (hr2 : 2 ≤ r) (hr : r < (splitByX C.X_G P).length)
    {w : β} (hwX : w ∉ C.X_G)
    (hreach : (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX C.X_G P)[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)),
        splitByX_disjoint_X C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
      ⟨w, hwX⟩)
    (hx0_w : C.G.Adj ((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; have := C.hm2; omega)) w) :
    False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  let GX := C.G.induce ((C.X_G : Set β)ᶜ)
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  -- Strong induction on the length of a `Nodup` chain `W` in `G - X_G` from `w` to `⋃_{s ≥ 2} Ts[s]`.
  have hkill : ∀ (n : ℕ) (W : List β) (hWne : W ≠ []), W.length = n → W.Nodup → W.IsChain C.G.Adj →
      (∀ q ∈ W, q ∉ C.X_G) → W.head hWne = w →
      (∃ (j : ℕ) (hj : j < Ts.length), 2 ≤ j ∧ W.getLast hWne ∈ Ts[j]'hj) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hWne hWn hWnd hWch hWnotX hWh ⟨j, hj, hj2, hWl⟩
      let Qw := W.dropLast
      let z := W.getLast hWne
      have hWeq : W = Qw ++ [z] := (List.dropLast_append_getLast hWne).symm
      by_cases hhit : ∃ q ∈ Qw, ∃ (s : ℕ) (hs : s < Ts.length), 2 ≤ s ∧ q ∈ Ts[s]'hs
      · obtain ⟨q, hqQw, s, hs, hs2, hqs⟩ := hhit
        obtain ⟨W1, W2, hQweq⟩ := List.append_of_mem hqQw
        let W' := W1 ++ [q]
        have hW'ne : W' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hWsplit : W = W' ++ (W2 ++ [z]) := by simp [hWeq, hQweq, W']
        have hW'len : W'.length < n := by
          have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
        have hW'h : W'.head hW'ne = w := by
          rw [← hWh]; simp only [hWsplit, List.head_append_of_ne_nil hW'ne]
        exact ih W'.length hW'len W' hW'ne rfl
          (List.nodup_append.mp (hWsplit ▸ hWnd)).1
          (isChain_of_append_l_bj (hWsplit ▸ hWch))
          (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_left _ hu))
          hW'h ⟨s, hs, hs2, by simp [W', hqs]⟩
      · push Not at hhit
        -- Every `q ∈ Qw` is reachable in `G - X_G` to `z ∈ Ts[j]` (`j ≥ 2`), so `q ∉ P`, `q ≠ r₀`, `q ∉ Qint`!
        have hreach_z : ∀ (q : β), q ∈ W → ∀ hqX : q ∉ C.X_G,
            GX.Reachable ⟨q, hqX⟩ ⟨z, hWnotX z (List.getLast_mem hWne)⟩ := by
          intro q hqW hqX
          obtain ⟨A, B, hWAB⟩ := List.append_of_mem hqW
          have hqB_ch : (q :: B).IsChain C.G.Adj := isChain_of_append_r_bj (hWAB ▸ hWch)
          have hqB_last : (q :: B).getLast (List.cons_ne_nil _ _) = z := by
            simp only [z, hWAB, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          have hqB_notX : ∀ u ∈ q :: B, u ∉ C.X_G := fun u hu => hWnotX u (hWAB ▸ List.mem_append_right _ hu)
          have hwalk : ∀ (L : List β) (hL : L ≠ []), L.IsChain C.G.Adj → (hLnot : ∀ u ∈ L, u ∉ C.X_G) →
              GX.Reachable ⟨L.head hL, hLnot _ (List.head_mem hL)⟩
                ⟨L.getLast hL, hLnot _ (List.getLast_mem hL)⟩ := by
            intro L; induction L with
            | nil => intro hL _ _; exact (hL rfl).elim
            | cons a t ihL =>
              intro _ hLch hLnot
              cases t with
              | nil => exact SimpleGraph.Reachable.refl _
              | cons b s =>
                have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
                have h1 : GX.Adj ⟨a, hLnot a List.mem_cons_self⟩
                    ⟨b, hLnot b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hab
                have h2 := ihL (List.cons_ne_nil b s) hrest (fun u hu => hLnot u (List.mem_cons_of_mem _ hu))
                simpa only [List.head_cons, List.getLast_cons (List.cons_ne_nil b s)] using h1.reachable.trans h2
          have h := hwalk (q :: B) (List.cons_ne_nil _ _) hqB_ch hqB_notX
          simpa only [List.head_cons, hqB_last] using h
        have hQw_nd : Qw.Nodup := (List.nodup_append.mp (hWeq ▸ hWnd)).1
        have hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint := fun q hq => by
          have hqW : q ∈ W := hWeq ▸ List.mem_append_left _ hq
          have hqX : q ∉ C.X_G := hWnotX q hqW
          have hqz : GX.Reachable ⟨q, hqX⟩ ⟨z, hWnotX z (List.getLast_mem hWne)⟩ := hreach_z q hqW hqX
          refine ⟨fun hqP => ?_, fun hqr => ?_, fun hqQ => ?_⟩
          · rcases (mem_interleave hlen q).mp (hPeq ▸ hqP) with ⟨T, hT, hqT⟩ | hqxs
            · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hT
              by_cases hs2 : 2 ≤ s
              · exact hhit q hq s hs hs2 hqT
              · have hu01 : q ∈ Ts[0]'h0 ∨ q ∈ Ts[1]'h1 := by
                  by_cases hs0 : s = 0
                  · subst hs0; exact Or.inl hqT
                  · have hs1 : s = 1 := by omega
                    subst hs1; exact Or.inr hqT
                exact hno_cross j hj hj2 q hu01 z hWl hqX (hWnotX z (List.getLast_mem hWne)) hqz
            · exact hqX ((C.xs_mem hP q).mp hqxs)
          · subst hqr
            -- `r₀` is isolated in `G - X_G`, yet `q ∈ Qw` has a neighbor in `W` (since `z ∈ P`, `z ≠ r₀`)!
            have hz_ner : z ≠ C.r₀ := C.Ts_not_r₀ hP (List.getElem_mem hj) hWl
            obtain ⟨A, B, hWAB⟩ := List.append_of_mem hqW
            have hBne : B ≠ [] := by
              intro h0'; subst h0'
              have : z = C.r₀ := by simp [z, hWAB]
              exact hz_ner this
            have hrB : C.G.Adj C.r₀ (B.head hBne) :=
              (ak3_isChain_cons_head_tail hBne (isChain_of_append_r_bj (hWAB ▸ hWch))).1
            exact hWnotX (B.head hBne) (hWAB ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hBne)))
              ((C.hr₀_adj _).mp hrB)
          · obtain ⟨hqX', ha0q⟩ := hQreach q hqQ
            have h1 : GX.Reachable ⟨(Ts[0]'h0).getLast (C.Ts_ne hP _ (List.getElem_mem h0)),
                splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)⟩
                ⟨z, hWnotX z (List.getLast_mem hWne)⟩ := ha0q.trans hqz
            exact hno_cross j hj hj2 _ (Or.inl (List.getLast_mem _)) z hWl _ _ h1
        have hbr_w : ((xs[0]'(by omega)) :: (Qw ++ [z])).IsChain C.G.Adj := by
          rw [← hWeq]; exact ak3_isChain_cons_of_head hWne (hWh ▸ hx0_w) hWch
        by_cases hjm : j = C.m
        · subst hjm
          exact C.contradiction_F8_ext hP
            (fun u hu v hv huv => hclq_ge2 C.m hj hm2 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
            hWl hQnd hQext hQw_nd hQw_ext hbr hbr_w
        · have hjlt : j < C.m := by omega
          by_cases hzl : z = (Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))
          · exact C.contradiction_F9_ext hP hj2 hjlt hQnd hQext hQw_nd hQw_ext hbr (hzl ▸ hbr_w)
          · exact C.contradiction_F10_ext hP hj2 hjlt
              (fun u hu v hv huv => hclq_ge2 j hj hj2 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
              hWl hzl hQnd hQext hQw_nd hQw_ext hbr hbr_w
  obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach.symm
  exact hkill W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq) hWh
    ⟨r, hr, hr2, hWl ▸ List.head_mem _⟩

/-! ### Section 2B: Zero-`hα` `All-Cliques ⇒ False` (Theorem B2.0) & Case C (`alpha_le_kappa_add_three_caseC`) -/

/-- Away-from-`r₀` vertex-connectivity boundary bound: any nonempty set `A` avoiding `r₀` and `X_G`
separated from `r₀` by a cut `S` (`r₀ ∉ S`, `Disjoint A S`) satisfies `C.m ≤ S.card`. -/
private lemma nbhd_ge_m_of_away (C : PathCore β)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    {A S : Finset β} (hAne : A.Nonempty) (hr₀A : C.r₀ ∉ A) (hr₀S : C.r₀ ∉ S)
    (hdisjAS : Disjoint A S) (hsep : ∀ a ∈ A, ∀ u, C.G.Adj a u → u ∈ A ∨ u ∈ S) :
    C.m ≤ S.card := by
  by_contra hlt; push Not at hlt
  have hconn := hconn_away S hr₀S hlt
  exact ak3_not_connected_of_sep hAne hdisjAS hsep hr₀A hr₀S hconn

/-- Every `x ∈ X_G` sees every component of `G - X_G` other than `{r₀}` under `hconn_away`. -/
private lemma x_sees_every_comp_of_away (C : PathCore β)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    {x : β} (hx : x ∈ C.X_G) {u : β} (huX : u ∉ C.X_G) (hur : u ≠ C.r₀) :
    ∃ (w : β) (hwX : w ∉ C.X_G),
      (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable ⟨u, huX⟩ ⟨w, hwX⟩ ∧ C.G.Adj x w := by
  classical
  by_contra hno; push Not at hno
  let GX := C.G.induce ((C.X_G : Set β)ᶜ)
  let A : Finset β := Finset.univ.filter (fun w => ∃ hwX : w ∉ C.X_G, GX.Reachable ⟨u, huX⟩ ⟨w, hwX⟩)
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX, SimpleGraph.Reachable.refl _⟩
  have hr₀A : C.r₀ ∉ A := by
    intro hm
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hr.symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil =>
        have h1 : a = C.r₀ := by simpa using hWh
        have h2 : a = u := by simpa using hWl
        exact hur (h2.symm.trans h1)
      | cons b s =>
        have h1 : a = C.r₀ := by simpa using hWh
        have hab : C.G.Adj C.r₀ b := h1 ▸ (List.isChain_cons_cons.mp hWch).1
        have hbnotX : b ∉ C.X_G := by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self)
        exact hbnotX ((C.hr₀_adj b).mp hab)
  let S := C.X_G.erase x
  have hdisjAS : Disjoint A S := by
    rw [Finset.disjoint_left]; intro w hwA hwS
    exact (Finset.mem_filter.mp hwA).2.1 (Finset.mem_of_mem_erase hwS)
  have hsep : ∀ a ∈ A, ∀ v, C.G.Adj a v → v ∈ A ∨ v ∈ S := by
    intro a haA v hav
    obtain ⟨_, haX, hru_a⟩ := Finset.mem_filter.mp haA
    by_cases hvX : v ∈ C.X_G
    · refine Or.inr (Finset.mem_erase.mpr ⟨fun hvx => hno a haX hru_a (hvx ▸ hav.symm), hvX⟩)
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hru_a.trans ?_⟩)
      exact SimpleGraph.Adj.reachable (G := GX) hav
  have hge := C.nbhd_ge_m_of_away hconn_away ⟨u, huA⟩ hr₀A (fun h => C.hr₀X (Finset.mem_of_mem_erase h))
    hdisjAS hsep
  have hScard : S.card = C.m - 1 := by rw [Finset.card_erase_of_mem hx, C.hXcard]
  have := C.hm2; rw [hScard] at hge; omega

open scoped Classical in
/-- Under `AllClq P'` and `hconn_away`, if `Ts[0]` has length `≥ 2`, its interior `Ts[0] \ {b_0}`
sees at least `C.m - 1` vertices of `X_G`; and if `Ts[0]` is coupled, it misses `xs[0]` and sees
every `xs[i]` (`1 ≤ i < C.m`). -/
private lemma front_Xin_card_of_all_cliques (C : PathCore β)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    {P : List β} (hP : C.IsValid P)
    (hclq_all : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v)
    (hlen2 : 2 ≤ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).length) :
    let T0 := (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)
    let b0 := T0.getLast (C.Ts_ne hP _ (List.getElem_mem _))
    C.m - 1 ≤ (C.X_G.filter (fun x => ∃ z ∈ T0, z ≠ b0 ∧ C.G.Adj z x)).card := by
  intro T0 b0
  have h0 : 0 < (splitByX C.X_G P).length := by rw [C.Ts_len hP]; omega
  let A : Finset β := T0.toFinset.erase b0
  have hAne : A.Nonempty := by
    refine ⟨T0.head (C.Ts_ne hP _ (List.getElem_mem h0)), Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (List.head_mem _)⟩⟩
    exact ak3_head_ne_getLast _ (C.Ts_nodup hP h0) hlen2
  let Xin : Finset β := C.X_G.filter (fun x => ∃ z ∈ T0, z ≠ b0 ∧ C.G.Adj z x)
  let S : Finset β := insert b0 Xin
  have hr₀A : C.r₀ ∉ A := fun h =>
    C.Ts_not_r₀ hP (List.getElem_mem h0) (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)) rfl
  have hr₀S : C.r₀ ∉ S := by
    simp only [S, Finset.mem_insert, not_or]
    exact ⟨(C.Ts_not_r₀ hP (List.getElem_mem h0) (List.getLast_mem _)).symm,
      fun h => C.hr₀X (Finset.mem_filter.mp h).1⟩
  have hdisjAS : Disjoint A S := by
    rw [Finset.disjoint_left]; intro z hzA hzS
    rcases Finset.mem_insert.mp hzS with rfl | hzX
    · exact (Finset.mem_erase.mp hzA).1 rfl
    · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) z
        (List.mem_toFinset.mp (Finset.mem_of_mem_erase hzA)) (Finset.mem_filter.mp hzX).1
  have hsep : ∀ a ∈ A, ∀ u, C.G.Adj a u → u ∈ A ∨ u ∈ S := by
    intro a haA u hau
    have ha0 : a ∈ T0 := List.mem_toFinset.mp (Finset.mem_of_mem_erase haA)
    have hane : a ≠ b0 := (Finset.mem_erase.mp haA).1
    rcases C.front_interior_isolated_of_all_cliques hP hclq_all ha0 hane hau with hu0 | huX
    · by_cases hub : u = b0
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl hub))
      · exact Or.inl (Finset.mem_erase.mpr ⟨hub, List.mem_toFinset.mpr hu0⟩)
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huX, a, ha0, hane, hau⟩))
  have hge := C.nbhd_ge_m_of_away hconn_away hAne hr₀A hr₀S hdisjAS hsep
  have hSle : S.card ≤ Xin.card + 1 := Finset.card_insert_le _ _
  change C.m - 1 ≤ Xin.card; omega

private lemma coupled_Xin_full_of_all_cliques (C : PathCore β)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    (hno_noniso_sing : ∀ P', C.IsValid P' → ∀ T ∈ splitByX C.X_G P', T.length = 1 →
      ∀ u ∈ T, ∀ w, C.G.Adj u w → w ∈ C.X_G)
    {P : List β} (hP : C.IsValid P)
    (hclq_all : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v)
    (hcoupled : ∃ u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega),
      ∃ w, w ∉ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∧ w ∉ C.X_G ∧ C.G.Adj u w) :
    2 ≤ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).length ∧
    ∀ (i : ℕ), 1 ≤ i → ∀ (hi : i < (P.filter (fun u => decide (u ∈ C.X_G))).length),
      ∃ z ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega),
        z ≠ ((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
          (C.Ts_ne hP _ (List.getElem_mem _)) ∧
        C.G.Adj z ((P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi) := by
  classical
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have h0 : 0 < Ts.length := by rw [C.Ts_len hP]; omega
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hT0ne : Ts[0]'h0 ≠ [] := C.Ts_ne hP _ (List.getElem_mem h0)
  obtain ⟨u, hu0, w, hw0, hwX, huw⟩ := hcoupled
  have hlen2 : 2 ≤ (Ts[0]'h0).length := by
    have hpos := List.length_pos_of_ne_nil hT0ne
    by_contra hlt; have h1 : (Ts[0]'h0).length = 1 := by omega
    exact hwX (hno_noniso_sing P hP _ (List.getElem_mem h0) h1 u hu0 w huw)
  let b0 := (Ts[0]'h0).getLast hT0ne
  have hub0 : u = b0 := by
    by_contra hne
    rcases C.front_interior_isolated_of_all_cliques hP hclq_all hu0 hne huw with h | h
    · exact hw0 h
    · exact hwX h
  subst hub0
  -- No `z ∈ Ts[0] \ {b0}` can be adjacent to `xs[0]`!
  have hno_x0 : ∀ z ∈ Ts[0]'h0, z ≠ b0 → ¬ C.G.Adj z (xs[0]'(by have := C.hm2; omega)) := by
    intro z hz hzne hzx0
    obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, hH0l⟩ :=
      C.reorder_front_clique hP (hclq_all _ (List.getElem_mem h0)) hz hzne
    have h01 : 0 < (splitByX C.X_G P1).length := by rw [C.Ts_len hP1]; omega
    have hT1_0 : (splitByX C.X_G P1)[0]'h01 = H0 := by simp [hTs1]
    have hxs1_0 : (P1.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP1]; have := C.hm2; omega) =
        xs[0]'(by have := C.hm2; omega) := by simp [xs, hxs1]
    have hhead_adj : C.G.Adj (((splitByX C.X_G P1)[0]'h01).head (C.Ts_ne hP1 _ (List.getElem_mem h01)))
        ((P1.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP1]; have := C.hm2; omega)) := by
      have hh : ((splitByX C.X_G P1)[0]'h01).head (C.Ts_ne hP1 _ (List.getElem_mem h01)) = z := by
        simpa only [hT1_0] using hH0h
      rw [hh, hxs1_0]; exact hzx0
    set P2 := interleave (((splitByX C.X_G P1)[0]'h01).reverse :: (splitByX C.X_G P1).tail)
      (P1.filter (fun u => decide (u ∈ C.X_G)))
    have ⟨hP2, hTs2, _⟩ := C.rotate_at_x0 hP1 hhead_adj
    change splitByX C.X_G P2 = _ at hTs2
    have hclq2 : ∀ T ∈ splitByX C.X_G P2, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → C.G.Adj a b := by
      intro T hT a ha b hb hab
      rw [hTs2] at hT
      rcases List.mem_cons.mp hT with rfl | hTt
      · exact hclq_all _ (List.getElem_mem h0) a ((hH0mem a).mp (hT1_0 ▸ List.mem_reverse.mp ha))
          b ((hH0mem b).mp (hT1_0 ▸ List.mem_reverse.mp hb)) hab
      · have hT' : T ∈ (splitByX C.X_G P).tail := by simpa [hTs1] using hTt
        exact hclq_all T (List.mem_of_mem_tail hT') a ha b hb hab
    have h02 : 0 < (splitByX C.X_G P2).length := by rw [C.Ts_len hP2]; omega
    have hT2_0 : (splitByX C.X_G P2)[0]'h02 = H0.reverse := by simp [hTs2, hT1_0]
    have hb0_mem2 : b0 ∈ (splitByX C.X_G P2)[0]'h02 := by
      rw [hT2_0, List.mem_reverse]; exact (hH0mem b0).mpr (List.getLast_mem _)
    have hb0_ne_last2 : b0 ≠ ((splitByX C.X_G P2)[0]'h02).getLast (C.Ts_ne hP2 _ (List.getElem_mem h02)) := by
      have hl2 : ((splitByX C.X_G P2)[0]'h02).getLast (C.Ts_ne hP2 _ (List.getElem_mem h02)) = z := by
        simp only [hT2_0, List.getLast_reverse, hH0h]
      rw [hl2]; exact hzne.symm
    rcases C.front_interior_isolated_of_all_cliques hP2 hclq2 hb0_mem2 hb0_ne_last2 huw with hw2 | hwX'
    · rw [hT2_0, List.mem_reverse] at hw2; exact hw0 ((hH0mem w).mp hw2)
    · exact hwX hwX'
  refine ⟨hlen2, fun i hi1 hi => ?_⟩
  let Xin := C.X_G.filter (fun x => ∃ z ∈ Ts[0]'h0, z ≠ b0 ∧ C.G.Adj z x)
  have hge := C.front_Xin_card_of_all_cliques hconn_away hP hclq_all hlen2
  have hsub : Xin ⊆ C.X_G.erase (xs[0]'(by have := C.hm2; omega)) := by
    intro x hx
    have ⟨hxX, z, hz0, hzne, hzx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hno_x0 z hz0 hzne (h ▸ hzx), hxX⟩
  have hx0X : xs[0]'(by have := C.hm2; omega) ∈ C.X_G := (C.xs_mem hP _).mp (List.getElem_mem _)
  have heq : Xin = C.X_G.erase (xs[0]'(by have := C.hm2; omega)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx0X, C.hXcard]; exact hge)
  have hxi_ne : xs[i]'hi ≠ xs[0]'(by have := C.hm2; omega) := fun h => by
    have hinj := (List.Nodup.getElem_inj_iff (C.xs_nodup hP)).mp h; omega
  have hxi_in : xs[i]'hi ∈ Xin := heq ▸ Finset.mem_erase.mpr ⟨hxi_ne, (C.xs_mem hP _).mp (List.getElem_mem hi)⟩
  exact (Finset.mem_filter.mp hxi_in).2

/-- Helper: preservation of `AllClq` across `reverse`, `reorder_front`, `rotate_at_x`. -/
private lemma allClq_reverse (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) :
    ∀ T ∈ splitByX C.X_G P.reverse, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
  intro T hT u hu v hv huv
  rw [(C.splitByX_reverse hP).1] at hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact hclq S (List.mem_reverse.mp hS) u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv) huv

private lemma allClq_rotate_at_x (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < (P.filter (fun u => decide (u ∈ C.X_G))).length)
    (hadj : C.G.Adj
      (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head (C.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi)) :
    ∀ T ∈ splitByX C.X_G (interleave
      (((splitByX C.X_G P).take (i + 1)).reverse.map List.reverse ++ (splitByX C.X_G P).drop (i + 1))
      (((P.filter (fun u => decide (u ∈ C.X_G))).take i).reverse ++
        (P.filter (fun u => decide (u ∈ C.X_G)))[i]'hi :: (P.filter (fun u => decide (u ∈ C.X_G))).drop (i + 1))),
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
  have ⟨_, hTs1, _⟩ := C.rotate_at_x hP hi1 hi hadj
  intro T hT u hu v hv huv
  rw [hTs1] at hT
  rcases List.mem_append.mp hT with h1 | h2
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp h1
    exact hclq S (List.mem_of_mem_take (List.mem_reverse.mp hS))
      u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv) huv
  · exact hclq T (List.mem_of_mem_drop h2) u hu v hv huv

/-- **Theorem B2.0 (`All-Cliques ⇒ False`, ZERO `hα`, ZERO `tree`)**:
If `P₀` has all segments cliques, `c(G - X_G) ≤ m + 1`, `G` is `m`-connected away from `r₀`,
and every length-1 segment of any valid `P'` is isolated in `G - X_G`, then `False`. -/
lemma all_cliques_false (C : PathCore β)
    (hscat : Nat.card (C.G.induce ((C.X_G : Set β)ᶜ)).ConnectedComponent ≤ C.m + 1)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    (hno_noniso_sing : ∀ P', C.IsValid P' → ∀ T ∈ splitByX C.X_G P', T.length = 1 →
      ∀ u ∈ T, ∀ w, C.G.Adj u w → w ∈ C.X_G)
    (hclq_P₀ : ∀ T ∈ splitByX C.X_G C.P₀, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) : False := by
  classical
  let GX := C.G.induce ((C.X_G : Set β)ᶜ)
  -- Helper: given `P` valid, `AllClq P`, `Ts[0]` coupled, NO external bridge to `Ts[j]` (`2 ≤ j ≤ m`).
  have hno_far_bridge : ∀ {P : List β} (hP : C.IsValid P),
      (∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) →
      (∃ u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega),
        ∃ w, w ∉ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∧ w ∉ C.X_G ∧ C.G.Adj u w) →
      ∀ {j : ℕ} (hj2 : 2 ≤ j) (hj : j < (splitByX C.X_G P).length)
        {aj : β} (_haj : aj ∈ (splitByX C.X_G P)[j]'hj)
        {Qint : List β} (_hQnd : Qint.Nodup) (_hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀),
        ¬ (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
            (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [aj])).IsChain C.G.Adj := by
    intro P hP hclq hcoupled j hj2 hj aj haj Qint hQnd hQext hbr
    have ⟨_, hXin⟩ := C.coupled_Xin_full_of_all_cliques hconn_away hno_noniso_sing hP hclq hcoupled
    have hTs_len : (splitByX C.X_G P).length = C.m + 1 := C.Ts_len hP
    have hxs_len : (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP
    have h0 : 0 < (splitByX C.X_G P).length := by omega
    by_cases hpred : ∃ hjlt : j < C.m, aj = ((splitByX C.X_G P)[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))
    · obtain ⟨hjlt, rfl⟩ := hpred
      exact C.no_pred_bridge hP (a := 0) (b := j) (by omega) (by omega) hQnd hQext hbr
    · obtain ⟨z, hz0, hzne, hzx⟩ := hXin (j - 1) (by omega) (by omega)
      obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, hH0l⟩ :=
        C.reorder_front_clique hP (hclq _ (List.getElem_mem h0)) hz0 hzne
      have hTs1_0 : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) = H0 := by simp [hTs1]
      have hTs1_j : (splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega) = (splitByX C.X_G P)[j]'hj := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]
      have hxs1_j1 : (P1.filter (fun u => decide (u ∈ C.X_G)))[j - 1]'(by rw [C.xs_len hP1]; omega) =
          (P.filter (fun u => decide (u ∈ C.X_G)))[j - 1]'(by omega) := by simp [hxs1]
      have hT0h_xj : C.G.Adj (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head
          (C.Ts_ne hP1 _ (List.getElem_mem _)))
          ((P1.filter (fun u => decide (u ∈ C.X_G)))[j - 1]'(by rw [C.xs_len hP1]; omega)) := by
        have hh : ((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head (C.Ts_ne hP1 _ (List.getElem_mem _)) = z := by
          simpa only [hTs1_0] using hH0h
        rw [hh, hxs1_j1]; exact hzx
      have hQext1 : ∀ q ∈ Qint, q ∉ P1 ∧ q ≠ C.r₀ := fun q hq =>
        ⟨fun hm => (hQext q hq).1 ((C.valid_mem_iff hP hP1 q).mpr hm), (hQext q hq).2⟩
      have hbr1 : (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).getLast
          (C.Ts_ne hP1 _ (List.getElem_mem _)) :: (Qint ++ [aj])).IsChain C.G.Adj := by
        have hl : ((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).getLast (C.Ts_ne hP1 _ (List.getElem_mem _)) =
            ((splitByX C.X_G P)[0]'h0).getLast (C.Ts_ne hP _ (List.getElem_mem h0)) := by
          simpa only [hTs1_0] using hH0l
        rwa [hl]
      have hclqj1 : ∀ u ∈ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).toFinset,
          ∀ v ∈ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).toFinset, u ≠ v → C.G.Adj u v := by
        intro u hu v hv huv
        exact hclq _ (List.getElem_mem hj) u (List.mem_toFinset.mp (hTs1_j ▸ hu))
          v (List.mem_toFinset.mp (hTs1_j ▸ hv)) huv
      by_cases hjm : j = C.m
      · subst hjm
        exact C.coupled_no_far_bridge_last hP1 hclqj1 hT0h_xj (hTs1_j.symm ▸ haj) hQnd hQext1 hbr1
      · have hjlt : j < C.m := by omega
        have haj_ne : aj ≠ ((splitByX C.X_G P1)[j]'(by rw [C.Ts_len hP1]; omega)).getLast
            (C.Ts_ne hP1 _ (List.getElem_mem _)) := by
          intro heq; apply hpred; refine ⟨hjlt, ?_⟩; simpa only [hTs1_j] using heq
        exact C.coupled_no_far_bridge_mid hP1 hj2 hjlt hclqj1 hT0h_xj (hTs1_j.symm ▸ haj) haj_ne hQnd hQext1 hbr1
  -- Step 1: Find `P'`, `AllClq P'`, and `1 ≤ r ≤ m` such that `Ts'[0].head` reaches `Ts'[r].head` in `G - X_G`!
  have hexists_front : ∃ (P' : List β) (hP' : C.IsValid P'),
      (∀ T ∈ splitByX C.X_G P', ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) ∧
      ∃ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < (splitByX C.X_G P').length),
        GX.Reachable
          ⟨((splitByX C.X_G P')[0]'(by rw [C.Ts_len hP']; omega)).head (C.Ts_ne hP' _ (List.getElem_mem _)),
            splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _)⟩
          ⟨((splitByX C.X_G P')[r]'hr).head (C.Ts_ne hP' _ (List.getElem_mem hr)),
            splitByX_disjoint_X C.X_G P' _ (List.getElem_mem hr) _ (List.head_mem _)⟩ := by
    let hP0 := C.valid_P₀
    let Ts0 := splitByX C.X_G C.P₀
    let xs0 := C.P₀.filter (fun u => decide (u ∈ C.X_G))
    have hTs0_len : Ts0.length = C.m + 1 := C.Ts_len hP0
    have hxs0_len : xs0.length = C.m := C.xs_len hP0
    -- Pigeonhole on `Option (Fin Ts0.length) → GX.ConnectedComponent` (`m + 2 > m + 1`)!
    let f : Option (Fin Ts0.length) → GX.ConnectedComponent := fun
      | none => GX.connectedComponentMk ⟨C.r₀, C.hr₀X⟩
      | some i => GX.connectedComponentMk ⟨Ts0[i.1].head (C.Ts_ne hP0 _ (List.getElem_mem i.2)),
          splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem i.2) _ (List.head_mem _)⟩
    have : Fintype GX.ConnectedComponent := Fintype.ofFinite _
    have hscat' : Nat.card GX.ConnectedComponent ≤ C.m + 1 := hscat
    have hcard_lt : Fintype.card GX.ConnectedComponent < Fintype.card (Option (Fin Ts0.length)) := by
      have h1 : Fintype.card GX.ConnectedComponent = Nat.card GX.ConnectedComponent := (Nat.card_eq_fintype_card).symm
      rw [h1, Fintype.card_option, Fintype.card_fin, hTs0_len]; omega
    obtain ⟨o1, o2, ho12, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    -- `none` (`r₀`) is isolated in `GX`, so `o1` and `o2` must BOTH be `some`!
    have hr₀_iso : ∀ (i : Fin Ts0.length), f none ≠ f (some i) := by
      intro i heq
      have hreach : GX.Reachable ⟨C.r₀, C.hr₀X⟩
          ⟨Ts0[i.1].head (C.Ts_ne hP0 _ (List.getElem_mem i.2)),
            splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem i.2) _ (List.head_mem _)⟩ :=
        SimpleGraph.ConnectedComponent.exact heq
      obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach
      cases W with
      | nil => exact hWne rfl
      | cons a t =>
        cases t with
        | nil =>
          have h1 : a = C.r₀ := by simpa using hWh
          have h2 : a = Ts0[i.1].head (C.Ts_ne hP0 _ (List.getElem_mem i.2)) := by simpa using hWl
          exact C.Ts_not_r₀ hP0 (List.getElem_mem i.2) (List.head_mem _) (h2.symm.trans h1)
        | cons b s =>
          have h1 : a = C.r₀ := by simpa using hWh
          have hab : C.G.Adj C.r₀ b := h1 ▸ (List.isChain_cons_cons.mp hWch).1
          exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ C.X_G) ((C.hr₀_adj b).mp hab)
    have hpair : ∃ (a b : ℕ) (ha : a < Ts0.length) (hb : b < Ts0.length), a < b ∧
        GX.Reachable
          ⟨(Ts0[a]'ha).head (C.Ts_ne hP0 _ (List.getElem_mem ha)),
            splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _)⟩
          ⟨(Ts0[b]'hb).head (C.Ts_ne hP0 _ (List.getElem_mem hb)),
            splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _)⟩ := by
      cases o1 with
      | none =>
        cases o2 with
        | none => exact (ho12 rfl).elim
        | some j => exact (hr₀_iso j hfeq).elim
      | some i =>
        cases o2 with
        | none => exact (hr₀_iso i hfeq.symm).elim
        | some j =>
          have hij : i.1 ≠ j.1 := fun h => ho12 (congrArg some (Fin.ext h))
          rcases lt_or_gt_of_ne hij with h | h
          · exact ⟨i.1, j.1, i.2, j.2, h, SimpleGraph.ConnectedComponent.exact hfeq⟩
          · exact ⟨j.1, i.1, j.2, i.2, h, (SimpleGraph.ConnectedComponent.exact hfeq).symm⟩
    obtain ⟨a, b, ha, hb, hab, hreach_ab⟩ := hpair
    -- Helper: any two vertices in the same segment `Ts0[k]` are reachable in `GX`!
    have hseg_reach : ∀ (k : ℕ) (hk : k < Ts0.length) {u v : β} (hu : u ∈ Ts0[k]'hk) (hv : v ∈ Ts0[k]'hk)
        (huX : u ∉ C.X_G) (hvX : v ∉ C.X_G), GX.Reachable ⟨u, huX⟩ ⟨v, hvX⟩ := by
      intro k hk u v hu hv huX hvX
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (G := GX) (hclq_P₀ _ (List.getElem_mem hk) u hu v hv huv)
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨C.P₀, hP0, hclq_P₀, b, by omega, hb, hreach_ab⟩
    · by_cases hbm : b = C.m
      · subst hbm
        have hrev := C.reverse_valid hP0
        have hsp := (C.splitByX_reverse hP0).1
        have hclq_rev := C.allClq_reverse hP0 hclq_P₀
        have hr_lt : C.m - a < (splitByX C.X_G C.P₀.reverse).length := by rw [C.Ts_len hrev]; omega
        have h0_rev : 0 < (splitByX C.X_G C.P₀.reverse).length := by rw [C.Ts_len hrev]; omega
        have hTs0_len' : (splitByX C.X_G C.P₀).length = C.m + 1 := hTs0_len
        have hrev0 : (splitByX C.X_G C.P₀.reverse)[0]'h0_rev = (Ts0[C.m]'hb).reverse := by
          simp only [hsp, List.getElem_map, List.getElem_reverse]; congr 2; omega
        have hreva : (splitByX C.X_G C.P₀.reverse)[C.m - a]'hr_lt = (Ts0[a]'ha).reverse := by
          simp only [hsp, List.getElem_map, List.getElem_reverse]; congr 2; omega
        refine ⟨C.P₀.reverse, hrev, hclq_rev, C.m - a, by omega, hr_lt, ?_⟩
        have h1 : GX.Reachable
            ⟨((splitByX C.X_G C.P₀.reverse)[0]'h0_rev).head (C.Ts_ne hrev _ (List.getElem_mem h0_rev)),
              splitByX_disjoint_X C.X_G C.P₀.reverse _ (List.getElem_mem h0_rev) _ (List.head_mem _)⟩
            ⟨(Ts0[C.m]'hb).head (C.Ts_ne hP0 _ (List.getElem_mem hb)),
              splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _)⟩ :=
          hseg_reach C.m hb (by rw [← List.mem_reverse, ← hrev0]; exact List.head_mem _) (List.head_mem _)
            (splitByX_disjoint_X C.X_G C.P₀.reverse _ (List.getElem_mem h0_rev) _ (List.head_mem _))
            (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _))
        have h2 : GX.Reachable
            ⟨(Ts0[a]'ha).head (C.Ts_ne hP0 _ (List.getElem_mem ha)),
              splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _)⟩
            ⟨((splitByX C.X_G C.P₀.reverse)[C.m - a]'hr_lt).head (C.Ts_ne hrev _ (List.getElem_mem hr_lt)),
              splitByX_disjoint_X C.X_G C.P₀.reverse _ (List.getElem_mem hr_lt) _ (List.head_mem _)⟩ :=
          hseg_reach a ha (List.head_mem _) (by rw [← List.mem_reverse, ← hreva]; exact List.head_mem _)
            (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _))
            (splitByX_disjoint_X C.X_G C.P₀.reverse _ (List.getElem_mem hr_lt) _ (List.head_mem _))
        exact h1.trans (hreach_ab.symm.trans h2)
      · -- `1 ≤ a < b < m`: rotate `Ts0[a]` OR `Ts0[b]` to front!
        have h0 : 0 < Ts0.length := by omega
        have hrot_idx : ∀ (idx : ℕ) (hidx1 : 1 ≤ idx) (hidx : idx < xs0.length)
            (hadj_idx : ∃ z ∈ Ts0[0]'h0, (Ts0[0]'h0).length = 1 ∨ z ≠ (Ts0[0]'h0).getLast (C.Ts_ne hP0 _ (List.getElem_mem h0)) ∧ C.G.Adj z (xs0[idx]'hidx))
            (hadj_real : ∃ z ∈ Ts0[0]'h0, ((Ts0[0]'h0).length = 1 ∨ z ≠ (Ts0[0]'h0).getLast (C.Ts_ne hP0 _ (List.getElem_mem h0))) ∧ C.G.Adj z (xs0[idx]'hidx)),
            ∃ (P' : List β) (hP' : C.IsValid P'),
              (∀ T ∈ splitByX C.X_G P', ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) ∧
              (splitByX C.X_G P')[0]'(by rw [C.Ts_len hP']; omega) = (Ts0[idx]'(by omega)).reverse ∧
              ∀ (s : ℕ) (hs : s < Ts0.length), 1 ≤ s → s ≠ idx →
                ∃ (s' : ℕ) (hs'1 : 1 ≤ s') (hs' : s' < (splitByX C.X_G P').length),
                  ∀ u, u ∈ (splitByX C.X_G P')[s']'hs' ↔ u ∈ Ts0[s]'hs := by
          intro idx hidx1 hidx _ ⟨z, hz0, hcase, hzx⟩
          -- First get `P1` with `Ts1[0].head = z` (either `P₀` itself if length 1, or `reorder_front_clique`!).
          have hP1_ex : ∃ (P1 : List β) (hP1 : C.IsValid P1),
              (∀ T ∈ splitByX C.X_G P1, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) ∧
              ((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head (C.Ts_ne hP1 _ (List.getElem_mem _)) = z ∧
              P1.filter (fun u => decide (u ∈ C.X_G)) = xs0 ∧
              ∀ (s : ℕ) (hs : s < Ts0.length), 1 ≤ s →
                (splitByX C.X_G P1)[s]'(by rw [C.Ts_len hP1]; omega) = Ts0[s]'hs := by
            rcases hcase with hlen1 | hzne
            · refine ⟨C.P₀, hP0, hclq_P₀, ?_, rfl, fun _ _ _ => rfl⟩
              rcases List.exists_cons_of_ne_nil (C.Ts_ne hP0 _ (List.getElem_mem h0)) with ⟨u, t, hut⟩
              cases t with
              | nil =>
                have huz : z = u := by rw [hut] at hz0; exact List.mem_singleton.mp hz0
                have hhd : (Ts0[0]'h0).head (C.Ts_ne hP0 _ (List.getElem_mem h0)) = u := by
                  simpa only [hut] using List.head_cons (a := u) (l := [])
                exact hhd.trans huz.symm
              | cons _ _ => rw [hut] at hlen1; simp at hlen1
            · obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, _⟩ :=
                C.reorder_front_clique hP0 (hclq_P₀ _ (List.getElem_mem h0)) hz0 hzne
              have hclq1 : ∀ T ∈ splitByX C.X_G P1, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
                intro T hT u hu v hv huv; rw [hTs1] at hT
                rcases List.mem_cons.mp hT with rfl | hTt
                · exact hclq_P₀ _ (List.getElem_mem h0) u ((hH0mem u).mp hu) v ((hH0mem v).mp hv) huv
                · exact hclq_P₀ T (List.mem_of_mem_tail hTt) u hu v hv huv
              refine ⟨P1, hP1, hclq1, ?_, hxs1, fun s hs hs1 => ?_⟩
              · have hT1_0 : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) = H0 := by simp [hTs1]
                simpa only [hT1_0] using hH0h
              · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
                simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]; rfl
          obtain ⟨P1, hP1, hclq1, hP1h, hxs1_eq, hTs1_pos⟩ := hP1_ex
          have hidx1' : idx < (P1.filter (fun u => decide (u ∈ C.X_G))).length := by rw [hxs1_eq]; exact hidx
          have hadj1 : C.G.Adj (((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).head
              (C.Ts_ne hP1 _ (List.getElem_mem _)))
              ((P1.filter (fun u => decide (u ∈ C.X_G)))[idx]'hidx1') := by
            rw [hP1h]; simpa only [hxs1_eq] using hzx
          have ⟨hP2, hTs2, _⟩ := C.rotate_at_x hP1 hidx1 hidx1' hadj1
          have hclq2 := C.allClq_rotate_at_x hP1 hclq1 hidx1 hidx1' hadj1
          refine ⟨_, hP2, hclq2, ?_, fun s hs hs1 hsne => ?_⟩
          · have htake_len : (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length = idx + 1 := by
              simp [C.Ts_len hP1]; omega
            simp only [hTs2, List.getElem_append_left (by omega : 0 < (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length),
              List.getElem_map, List.getElem_reverse, List.getElem_take]
            have hidx_eq : ((splitByX C.X_G P1).take (idx + 1)).length - 1 - 0 = idx := by
              simp [C.Ts_len hP1]; omega
            simp only [hidx_eq, hTs1_pos idx (by omega) hidx1]
          · by_cases hslt : s < idx
            · refine ⟨idx - s, by omega, by rw [C.Ts_len hP2]; omega, fun u => ?_⟩
              have htake_len : (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length = idx + 1 := by
                simp [C.Ts_len hP1]; omega
              simp only [hTs2, List.getElem_append_left (by omega : idx - s < (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length),
                List.getElem_map, List.getElem_reverse, List.getElem_take]
              have hidx_eq : ((splitByX C.X_G P1).take (idx + 1)).length - 1 - (idx - s) = s := by
                simp [C.Ts_len hP1]; omega
              simp only [hidx_eq, hTs1_pos s hs hs1, List.mem_reverse]
            · refine ⟨s, by omega, by rw [C.Ts_len hP2]; omega, fun u => ?_⟩
              have htake_len : (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length = idx + 1 := by
                simp [C.Ts_len hP1]; omega
              simp only [hTs2, List.getElem_append_right (by omega : (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length ≤ s),
                List.getElem_drop]
              have hidx_eq : idx + 1 + (s - (((splitByX C.X_G P1).take (idx + 1)).reverse.map List.reverse).length) = s := by omega
              simp only [hidx_eq, hTs1_pos s hs hs1]
        -- Pick either `idx = a` or `idx = b`!
        have hex_ab : (∃ z ∈ Ts0[0]'h0, ((Ts0[0]'h0).length = 1 ∨ z ≠ (Ts0[0]'h0).getLast (C.Ts_ne hP0 _ (List.getElem_mem h0))) ∧ C.G.Adj z (xs0[a]'(by omega))) ∨
            (∃ z ∈ Ts0[0]'h0, ((Ts0[0]'h0).length = 1 ∨ z ≠ (Ts0[0]'h0).getLast (C.Ts_ne hP0 _ (List.getElem_mem h0))) ∧ C.G.Adj z (xs0[b]'(by omega))) := by
          by_cases hlen1 : (Ts0[0]'h0).length = 1
          · left
            have hT0h_notX : (Ts0[0]'h0).head (C.Ts_ne hP0 _ (List.getElem_mem h0)) ∉ C.X_G :=
              splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem h0) _ (List.head_mem _)
            obtain ⟨w, hwX, hreach_w, hxa_w⟩ := C.x_sees_every_comp_of_away hconn_away
              ((C.xs_mem hP0 _).mp (List.getElem_mem (by omega : a < xs0.length)))
              hT0h_notX (C.Ts_not_r₀ hP0 (List.getElem_mem h0) (List.head_mem _))
            have hweq : w = (Ts0[0]'h0).head (C.Ts_ne hP0 _ (List.getElem_mem h0)) := by
              obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach_w
              cases W with
              | nil => exact (hWne rfl).elim
              | cons u1 t =>
                cases t with
                | nil => exact (by simpa using hWl : u1 = w).symm.trans (by simpa using hWh)
                | cons u2 s =>
                  have hu1 : u1 = (Ts0[0]'h0).head (C.Ts_ne hP0 _ (List.getElem_mem h0)) := by simpa using hWh
                  have hadj12 : C.G.Adj u1 u2 := (List.isChain_cons_cons.mp hWch).1
                  have hu2X : u2 ∈ C.X_G := hno_noniso_sing C.P₀ hP0 _ (List.getElem_mem h0) hlen1 u1
                    (hu1 ▸ List.head_mem _) u2 hadj12
                  exact ((by simpa using hWsub u2 (List.mem_cons_of_mem _ List.mem_cons_self) : u2 ∉ C.X_G) hu2X).elim
            exact ⟨(Ts0[0]'h0).head (C.Ts_ne hP0 _ (List.getElem_mem h0)), List.head_mem _, Or.inl hlen1, hweq ▸ hxa_w.symm⟩
          · have hlen2 : 2 ≤ (Ts0[0]'h0).length := by
              have := List.length_pos_of_ne_nil (C.Ts_ne hP0 _ (List.getElem_mem h0)); omega
            let b0 := (Ts0[0]'h0).getLast (C.Ts_ne hP0 _ (List.getElem_mem h0))
            let Xin := C.X_G.filter (fun x => ∃ z ∈ Ts0[0]'h0, z ≠ b0 ∧ C.G.Adj z x)
            have hge := C.front_Xin_card_of_all_cliques hconn_away hP0 hclq_P₀ hlen2
            by_cases hxa_in : xs0[a]'(by omega) ∈ Xin
            · left; obtain ⟨z, hz0, hzne, hzx⟩ := (Finset.mem_filter.mp hxa_in).2
              exact ⟨z, hz0, Or.inr hzne, hzx⟩
            · right
              have hxaX : xs0[a]'(by omega) ∈ C.X_G := (C.xs_mem hP0 _).mp (List.getElem_mem _)
              have hsub : Xin ⊆ C.X_G.erase (xs0[a]'(by omega)) := fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => hxa_in (h ▸ hx), (Finset.mem_filter.mp hx).1⟩
              have heq : Xin = C.X_G.erase (xs0[a]'(by omega)) :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hxaX, C.hXcard]; exact hge)
              have hne_ba : xs0[b]'(by omega) ≠ xs0[a]'(by omega) := fun h => by
                have hinj := (List.Nodup.getElem_inj_iff (C.xs_nodup hP0)).mp h; omega
              have hxb_in : xs0[b]'(by omega) ∈ Xin :=
                heq ▸ Finset.mem_erase.mpr ⟨hne_ba, (C.xs_mem hP0 _).mp (List.getElem_mem _)⟩
              obtain ⟨z, hz0, hzne, hzx⟩ := (Finset.mem_filter.mp hxb_in).2
              exact ⟨z, hz0, Or.inr hzne, hzx⟩
        rcases hex_ab with ha_ok | hb_ok
        · obtain ⟨P', hP', hclq', h0eq, hmap⟩ := hrot_idx a (by omega) (by omega)
            (by obtain ⟨z, hz0, h1, h2⟩ := ha_ok; exact ⟨z, hz0, h1.elim Or.inl (fun hn => Or.inr ⟨hn, h2⟩)⟩) ha_ok
          obtain ⟨b', hb'1, hb', hb'mem⟩ := hmap b hb (by omega) (by omega)
          refine ⟨P', hP', hclq', b', hb'1, hb', ?_⟩
          have h1 : GX.Reachable
              ⟨((splitByX C.X_G P')[0]'(by rw [C.Ts_len hP']; omega)).head (C.Ts_ne hP' _ (List.getElem_mem _)),
                splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _)⟩
              ⟨(Ts0[a]'ha).head (C.Ts_ne hP0 _ (List.getElem_mem ha)),
                splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _)⟩ :=
            hseg_reach a ha (by rw [← List.mem_reverse, ← h0eq]; exact List.head_mem _) (List.head_mem _)
              (splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _))
              (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _))
          have h2 : GX.Reachable
              ⟨(Ts0[b]'hb).head (C.Ts_ne hP0 _ (List.getElem_mem hb)),
                splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _)⟩
              ⟨((splitByX C.X_G P')[b']'hb').head (C.Ts_ne hP' _ (List.getElem_mem hb')),
                splitByX_disjoint_X C.X_G P' _ (List.getElem_mem hb') _ (List.head_mem _)⟩ :=
            hseg_reach b hb (List.head_mem _) ((hb'mem _).mp (List.head_mem _))
              (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _))
              (splitByX_disjoint_X C.X_G P' _ (List.getElem_mem hb') _ (List.head_mem _))
          exact h1.trans (hreach_ab.trans h2)
        · obtain ⟨P', hP', hclq', h0eq, hmap⟩ := hrot_idx b (by omega) (by omega)
            (by obtain ⟨z, hz0, h1, h2⟩ := hb_ok; exact ⟨z, hz0, h1.elim Or.inl (fun hn => Or.inr ⟨hn, h2⟩)⟩) hb_ok
          obtain ⟨a', ha'1, ha', ha'mem⟩ := hmap a ha (by omega) (by omega)
          refine ⟨P', hP', hclq', a', ha'1, ha', ?_⟩
          have h1 : GX.Reachable
              ⟨((splitByX C.X_G P')[0]'(by rw [C.Ts_len hP']; omega)).head (C.Ts_ne hP' _ (List.getElem_mem _)),
                splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _)⟩
              ⟨(Ts0[b]'hb).head (C.Ts_ne hP0 _ (List.getElem_mem hb)),
                splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _)⟩ :=
            hseg_reach b hb (by rw [← List.mem_reverse, ← h0eq]; exact List.head_mem _) (List.head_mem _)
              (splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _))
              (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem hb) _ (List.head_mem _))
          have h2 : GX.Reachable
              ⟨(Ts0[a]'ha).head (C.Ts_ne hP0 _ (List.getElem_mem ha)),
                splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _)⟩
              ⟨((splitByX C.X_G P')[a']'ha').head (C.Ts_ne hP' _ (List.getElem_mem ha')),
                splitByX_disjoint_X C.X_G P' _ (List.getElem_mem ha') _ (List.head_mem _)⟩ :=
            hseg_reach a ha (List.head_mem _) ((ha'mem _).mp (List.head_mem _))
              (splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem ha) _ (List.head_mem _))
              (splitByX_disjoint_X C.X_G P' _ (List.getElem_mem ha') _ (List.head_mem _))
          exact h1.trans (hreach_ab.symm.trans h2)
  -- Step 2: From `P'` where `Ts'[0]` reaches `Ts'[r]` (`r ≥ 1`), extract shortest external bridge `Qint`
  -- to `Ts'[1].head`, prove `hno_cross`, and finish via `stepD_x0_misses_other_comp`!
  obtain ⟨P', hP', hclq', r0, hr01, hr0lt, hreach0⟩ := hexists_front
  let Ts' := splitByX C.X_G P'
  let xs' := P'.filter (fun u => decide (u ∈ C.X_G))
  have hTs'_len : Ts'.length = C.m + 1 := C.Ts_len hP'
  have hxs'_len : xs'.length = C.m := C.xs_len hP'
  have hlen' : Ts'.length = xs'.length + 1 := splitByX_length C.X_G P'
  have hm2 : 2 ≤ C.m := C.hm2
  have h0' : 0 < Ts'.length := by omega
  have h1' : 1 < Ts'.length := by omega
  have hP'eq : P' = interleave Ts' xs' := (interleave_splitByX C.X_G P').symm
  -- Extract shortest `Nodup` chain `W` in `G - X_G` from `Ts'[0]` to `⋃_{j ≥ 1} Ts'[j]`.
  have hshort : ∀ (n : ℕ) (W : List β) (hWne : W ≠ []), W.length = n → W.Nodup → W.IsChain C.G.Adj →
      (∀ q ∈ W, q ∉ C.X_G) → W.head hWne ∈ Ts'[0]'h0' →
      (∃ (j : ℕ) (hj : j < Ts'.length), 1 ≤ j ∧ W.getLast hWne ∈ Ts'[j]'hj) →
      ∃ (Qint : List β) (j : ℕ) (hj : j < Ts'.length) (y : β),
        1 ≤ j ∧ y ∈ Ts'[j]'hj ∧ Qint.Nodup ∧ (∀ q ∈ Qint, q ∉ P' ∧ q ≠ C.r₀) ∧
        (∀ q ∈ Qint, ∃ hqX : q ∉ C.X_G, GX.Reachable
          ⟨(Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')),
            splitByX_disjoint_X C.X_G P' _ (List.getElem_mem h0') _ (List.getLast_mem _)⟩ ⟨q, hqX⟩) ∧
        (((Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0'))) :: (Qint ++ [y])).IsChain C.G.Adj ∧
        (∃ u ∈ Ts'[0]'h0', ∃ w, w ∉ Ts'[0]'h0' ∧ w ∉ C.X_G ∧ C.G.Adj u w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hWne hWn hWnd hWch hWnotX hWh ⟨j, hj, hj1, hWl⟩
      have hWlen2 : 2 ≤ W.length := by
        cases W with
        | nil => exact (hWne rfl).elim
        | cons a t =>
          cases t with
          | nil =>
            have h1 : a ∈ Ts'[0]'h0' := by simpa using hWh
            have h2 : a ∈ Ts'[j]'hj := by simpa using hWl
            exact (C.Ts_pair_disj hP' h0' hj (by omega) h1 h2).elim
          | cons _ _ => simp
      obtain ⟨z, t, hWcons⟩ := List.exists_cons_of_ne_nil hWne
      have htne : t ≠ [] := by intro h0; subst h0; rw [hWcons] at hWlen2; simp at hWlen2
      let Qint := t.dropLast
      let y := t.getLast htne
      have hteq : t = Qint ++ [y] := (List.dropLast_append_getLast htne).symm
      have hWeq : W = z :: (Qint ++ [y]) := by rw [hWcons, hteq]
      have hz0 : z ∈ Ts'[0]'h0' := by simpa [hWcons] using hWh
      have hyj : y ∈ Ts'[j]'hj := by
        have : W.getLast hWne = y := by simp [hWcons, List.getLast_cons htne, y]
        rwa [← this]
      by_cases hQ0 : ∃ q ∈ Qint, q ∈ Ts'[0]'h0'
      · obtain ⟨q, hqQ, hq0⟩ := hQ0
        obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
        let W' := q :: (Q2 ++ [y])
        have hWsplit : W = (z :: Q1) ++ W' := by simp [hWeq, hQeq, W']
        have hW'len : W'.length < n := by
          have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
        exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
          (List.nodup_append.mp (hWsplit ▸ hWnd)).2.1
          (isChain_of_append_r_bj (hWsplit ▸ hWch))
          (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_right _ hu))
          (by simpa [W'] using hq0) ⟨j, hj, hj1, by simp [W', hyj]⟩
      · by_cases hQpos : ∃ q ∈ Qint, ∃ (s : ℕ) (hs : s < Ts'.length), 1 ≤ s ∧ q ∈ Ts'[s]'hs
        · obtain ⟨q, hqQ, s, hs, hs1, hqs⟩ := hQpos
          obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
          let W' := z :: (Q1 ++ [q])
          have hWsplit : W = W' ++ (Q2 ++ [y]) := by simp [hWeq, hQeq, W']
          have hW'len : W'.length < n := by
            have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
          exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
            (List.nodup_append.mp (hWsplit ▸ hWnd)).1
            (isChain_of_append_l_bj (hWsplit ▸ hWch))
            (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_left _ hu))
            (by simpa [W'] using hz0) ⟨s, hs, hs1, by simp [W', hqs]⟩
        · push Not at hQ0 hQpos
          -- `z` has a neighbor `t.head htne ∉ Ts'[0] ∪ X_G`, so `z = Ts'[0].getLast`!
          have hth_not0 : t.head htne ∉ Ts'[0]'h0' := by
            have hmem : t.head htne ∈ Qint ++ [y] := by rw [← hteq]; exact List.head_mem htne
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hQ0 _ h1
            · rw [List.mem_singleton.mp h2]; exact fun h => C.Ts_pair_disj hP' h0' hj (by omega) h hyj
          have hth_notX : t.head htne ∉ C.X_G := hWnotX _ (hWcons ▸ List.mem_cons_of_mem _ (List.head_mem htne))
          have hz_th : C.G.Adj z (t.head htne) := (ak3_isChain_cons_head_tail htne (hWcons ▸ hWch)).1
          have hzb0 : z = (Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')) := by
            by_contra hne
            rcases C.front_interior_isolated_of_all_cliques hP' hclq' hz0 hne hz_th with h | h
            · exact hth_not0 h
            · exact hth_notX h
          have hQnd : Qint.Nodup := (List.nodup_append.mp (List.nodup_cons.mp (hWeq ▸ hWnd)).2).1
          have hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ C.r₀ := fun q hq => by
            have hqnotX : q ∉ C.X_G := hWnotX q (hWeq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hq))
            refine ⟨fun hqP => ?_, fun hqr => ?_⟩
            · rcases (mem_interleave hlen' q).mp (hP'eq ▸ hqP) with ⟨T, hT, hqT⟩ | hqxs
              · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hT
                by_cases hs0 : s = 0
                · subst hs0; exact hQ0 q hq hqT
                · exact hQpos q hq s hs (by omega) hqT
              · exact hqnotX ((C.xs_mem hP' q).mp hqxs)
            · subst hqr
              obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hq
              have hW' : W = (z :: Q1) ++ C.r₀ :: (Q2 ++ [y]) := by simp [hWeq, hQeq]
              have hadj := adj_across_append_bj (hW' ▸ hWch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              have hpmem : (z :: Q1).getLast (List.cons_ne_nil _ _) ∈ W :=
                hW' ▸ List.mem_append_left _ (List.getLast_mem _)
              exact hWnotX _ hpmem ((C.hr₀_adj _).mp hadj.symm)
          have hQreach : ∀ q ∈ Qint, ∃ hqX : q ∉ C.X_G, GX.Reachable
              ⟨(Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')),
                splitByX_disjoint_X C.X_G P' _ (List.getElem_mem h0') _ (List.getLast_mem _)⟩ ⟨q, hqX⟩ := by
            intro q hq
            have hqX : q ∉ C.X_G := hWnotX q (hWeq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hq))
            refine ⟨hqX, ?_⟩
            obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hq
            have hW' : W = (z :: Q1 ++ [q]) ++ (Q2 ++ [y]) := by simp [hWeq, hQeq]
            have hpre_ch : (z :: Q1 ++ [q]).IsChain C.G.Adj := isChain_of_append_l_bj (hW' ▸ hWch)
            have hpre_notX : ∀ u ∈ z :: Q1 ++ [q], u ∉ C.X_G := fun u hu => hWnotX u (hW' ▸ List.mem_append_left _ hu)
            have hwalk : ∀ (L : List β) (hL : L ≠ []), L.IsChain C.G.Adj → (hLn : ∀ u ∈ L, u ∉ C.X_G) →
                GX.Reachable ⟨L.head hL, hLn _ (List.head_mem hL)⟩ ⟨L.getLast hL, hLn _ (List.getLast_mem hL)⟩ := by
              intro L; induction L with
              | nil => intro hL _ _; exact (hL rfl).elim
              | cons a s ihL =>
                intro _ hLch hLn; cases s with
                | nil => exact SimpleGraph.Reachable.refl _
                | cons b r =>
                  have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
                  have h1 : GX.Adj ⟨a, hLn a List.mem_cons_self⟩ ⟨b, hLn b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hab
                  have h2 := ihL (List.cons_ne_nil b r) hrest (fun u hu => hLn u (List.mem_cons_of_mem _ hu))
                  simpa only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)] using h1.reachable.trans h2
            have hw0 := hwalk (z :: Q1 ++ [q]) (List.cons_ne_nil _ _) hpre_ch hpre_notX
            have hhead : (z :: Q1 ++ [q]).head (List.cons_ne_nil _ _) =
                (Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')) := by
              simp [hzb0]
            have hlast : (z :: Q1 ++ [q]).getLast (List.cons_ne_nil _ _) = q := by simp
            have hsub1 : (⟨(z :: Q1 ++ [q]).head (List.cons_ne_nil _ _),
                hpre_notX _ (List.head_mem _)⟩ : ↥((C.X_G : Set β)ᶜ)) =
                ⟨(Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')),
                  splitByX_disjoint_X C.X_G P' _ (List.getElem_mem h0') _ (List.getLast_mem _)⟩ := Subtype.ext hhead
            have hsub2 : (⟨(z :: Q1 ++ [q]).getLast (List.cons_ne_nil _ _),
                hpre_notX _ (List.getLast_mem _)⟩ : ↥((C.X_G : Set β)ᶜ)) = ⟨q, hqX⟩ := Subtype.ext hlast
            exact hsub1 ▸ hsub2 ▸ hw0
          exact ⟨Qint, j, hj, y, hj1, hyj, hQnd, hQext, hQreach, hzb0 ▸ hWeq ▸ hWch,
            ⟨z, hz0, t.head htne, hth_not0, hth_notX, hz_th⟩⟩
  obtain ⟨W0, hW0ne, hW0nd, hW0ch, hW0h, hW0l, hW0sub⟩ := exists_nodup_chain_in_set_bj hreach0
  obtain ⟨Qint, j, hj, y, hj1, hyj, hQnd, hQext, hQreach, hbr, hcoupled0⟩ :=
    hshort W0.length W0 hW0ne rfl hW0nd hW0ch (fun q hq => by simpa using hW0sub q hq)
      (hW0h ▸ List.head_mem _) ⟨r0, hr0lt, hr01, hW0l ▸ List.head_mem _⟩
  -- `j = 1` by `hno_far_bridge`!
  have hj_eq1 : j = 1 := by
    by_contra hne
    exact hno_far_bridge hP' hclq' hcoupled0 (by omega : 2 ≤ j) hj hyj hQnd hQext hbr
  subst hj_eq1
  -- Build `P1` with `Ts1[0] = Ts'[1].reverse`, `Ts1[1] = Ts'[0].reverse`, `Ts1[s] = Ts'[s]` (`s ≥ 2`).
  have hxs'_len' : (P'.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP'
  have hTs'_len' : (splitByX C.X_G P').length = C.m + 1 := C.Ts_len hP'
  have ⟨_, hXin0⟩ := C.coupled_Xin_full_of_all_cliques hconn_away hno_noniso_sing hP' hclq' hcoupled0
  obtain ⟨z1, hz1_0, hz1_ne, hz1_x1⟩ := hXin0 1 (le_refl 1) (by omega)
  obtain ⟨P1a, H0a, hH0ane, hP1a, hTs1a, hxs1a, hH0amem, hH0ah, hH0al⟩ :=
    C.reorder_front_clique hP' (hclq' _ (List.getElem_mem h0')) hz1_0 hz1_ne
  have hclq1a : ∀ T ∈ splitByX C.X_G P1a, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
    intro T hT u hu v hv huv; rw [hTs1a] at hT
    rcases List.mem_cons.mp hT with rfl | hTt
    · exact hclq' _ (List.getElem_mem h0') u ((hH0amem u).mp hu) v ((hH0amem v).mp hv) huv
    · exact hclq' T (List.mem_of_mem_tail hTt) u hu v hv huv
  have h1a_lt : 1 < (P1a.filter (fun u => decide (u ∈ C.X_G))).length := by rw [hxs1a]; omega
  have hadj1a : C.G.Adj (((splitByX C.X_G P1a)[0]'(by rw [C.Ts_len hP1a]; omega)).head
      (C.Ts_ne hP1a _ (List.getElem_mem _)))
      ((P1a.filter (fun u => decide (u ∈ C.X_G)))[1]'h1a_lt) := by
    have hT0a : (splitByX C.X_G P1a)[0]'(by rw [C.Ts_len hP1a]; omega) = H0a := by simp [hTs1a]
    have hh : ((splitByX C.X_G P1a)[0]'(by rw [C.Ts_len hP1a]; omega)).head (C.Ts_ne hP1a _ (List.getElem_mem _)) = z1 := by
      simpa only [hT0a] using hH0ah
    rw [hh]; simpa only [hxs1a] using hz1_x1
  set P1 := interleave
    (((splitByX C.X_G P1a).take (1 + 1)).reverse.map List.reverse ++ (splitByX C.X_G P1a).drop (1 + 1))
    (((P1a.filter (fun u => decide (u ∈ C.X_G))).take 1).reverse ++
      (P1a.filter (fun u => decide (u ∈ C.X_G)))[1]'h1a_lt :: (P1a.filter (fun u => decide (u ∈ C.X_G))).drop (1 + 1))
  have ⟨hP1, hTs1_eq, _⟩ := C.rotate_at_x hP1a (le_refl 1) h1a_lt hadj1a
  change splitByX C.X_G P1 = _ at hTs1_eq
  have hclq1 := C.allClq_rotate_at_x hP1a hclq1a (le_refl 1) h1a_lt hadj1a
  have hTs1_0 : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) = (Ts'[1]'h1').reverse := by
    have htake : ((splitByX C.X_G P1a).take 2).length = 2 := by simp [C.Ts_len hP1a]; omega
    have h1a : (splitByX C.X_G P1a)[1]'(by rw [C.Ts_len hP1a]; omega) = Ts'[1]'h1' := by
      simp only [hTs1a, List.getElem_cons_succ, List.getElem_tail]; rfl
    have hlen_l : 0 < (((splitByX C.X_G P1a).take 2).reverse.map List.reverse).length := by
      rw [List.length_map, List.length_reverse, htake]; omega
    have hstep : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) =
        (((splitByX C.X_G P1a).take 2).reverse.map List.reverse)[0]'hlen_l := by
      simp only [hTs1_eq]; exact List.getElem_append_left hlen_l
    rw [hstep, List.getElem_map, List.getElem_reverse, List.getElem_take]
    have hidx : ((splitByX C.X_G P1a).take 2).length - 1 - 0 = 1 := by omega
    simp only [hidx]; exact congrArg List.reverse h1a
  have hTs1_ge2 : ∀ (s : ℕ) (hs : s < Ts'.length), 2 ≤ s →
      (splitByX C.X_G P1)[s]'(by rw [C.Ts_len hP1]; omega) = Ts'[s]'hs := by
    intro s hs hs2
    have htake : (((splitByX C.X_G P1a).take 2).reverse.map List.reverse).length = 2 := by
      simp [C.Ts_len hP1a]; omega
    simp only [hTs1_eq, List.getElem_append_right (by omega : (((splitByX C.X_G P1a).take 2).reverse.map List.reverse).length ≤ s),
      List.getElem_drop, htake]
    have hidx : 2 + (s - 2) = s := by omega
    simp only [hidx]
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp only [hTs1a, hk', List.getElem_cons_succ, List.getElem_tail]; rfl
  -- Prove `y = Ts'[1].head` and `Ts1[0]` is coupled!
  have hy_prev : ∃ wprev, C.G.Adj y wprev ∧ wprev ∉ Ts'[1]'h1' ∧ wprev ∉ C.X_G := by
    have hbr_rev := isChain_reverse_of hbr
    have hbr_eq : ((Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')) :: (Qint ++ [y])).reverse =
        y :: (Qint.reverse ++ [(Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0'))]) := by
      simp [List.reverse_cons, List.reverse_append]
    rw [hbr_eq] at hbr_rev
    have hne_r : Qint.reverse ++ [(Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0'))] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hadj_h := (ak3_isChain_cons_head_tail hne_r hbr_rev).1
    rcases List.mem_append.mp (List.head_mem hne_r) with hq | hb0
    · have hq' := List.mem_reverse.mp hq
      exact ⟨_, hadj_h, fun hm => (hQext _ hq').1 (C.Ts_mem_P hP' (List.getElem_mem h1') hm),
        (hQreach _ hq').1⟩
    · rw [List.mem_singleton.mp hb0] at hadj_h
      exact ⟨_, hadj_h, fun hm => C.Ts_pair_disj hP' h0' h1' (by omega) (List.getLast_mem _) hm,
        splitByX_disjoint_X C.X_G P' _ (List.getElem_mem h0') _ (List.getLast_mem _)⟩
  obtain ⟨wprev, hyw, hwp_not1, hwp_notX⟩ := hy_prev
  have hy_head : y = (Ts'[1]'h1').head (C.Ts_ne hP' _ (List.getElem_mem h1')) := by
    have hy_in1 : y ∈ (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) := by
      rw [hTs1_0, List.mem_reverse]; exact hyj
    by_contra hne
    have hne' : y ≠ ((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).getLast
        (C.Ts_ne hP1 _ (List.getElem_mem _)) := by
      simp only [hTs1_0, List.getLast_reverse]; exact hne
    rcases C.front_interior_isolated_of_all_cliques hP1 hclq1 hy_in1 hne' hyw with h1 | h2
    · rw [hTs1_0, List.mem_reverse] at h1; exact hwp_not1 h1
    · exact hwp_notX h2
  have hcoupled1 : ∃ u ∈ (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega),
      ∃ w, w ∉ (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) ∧ w ∉ C.X_G ∧ C.G.Adj u w :=
    ⟨y, by rw [hTs1_0, List.mem_reverse]; exact hyj, wprev,
      by rw [hTs1_0, List.mem_reverse]; exact hwp_not1, hwp_notX, hyw⟩
  -- Prove `hno_cross`: no path in `GX` from `Ts'[0] ∪ Ts'[1]` to `⋃_{s ≥ 2} Ts'[s]`.
  have hno_cross_chain : ∀ (n : ℕ) (W : List β) (hWne : W ≠ []), W.length = n → W.Nodup → W.IsChain C.G.Adj →
      (∀ q ∈ W, q ∉ C.X_G) → (W.head hWne ∈ Ts'[0]'h0' ∨ W.head hWne ∈ Ts'[1]'h1') →
      (∃ (s : ℕ) (hs : s < Ts'.length), 2 ≤ s ∧ W.getLast hWne ∈ Ts'[s]'hs) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hWne hWn hWnd hWch hWnotX hWh ⟨s, hs, hs2, hWl⟩
      have hWlen2 : 2 ≤ W.length := by
        cases W with
        | nil => exact (hWne rfl).elim
        | cons a t =>
          cases t with
          | nil =>
            have h2 : a ∈ Ts'[s]'hs := by simpa using hWl
            rcases (by simpa using hWh : a ∈ Ts'[0]'h0' ∨ a ∈ Ts'[1]'h1') with h1 | h1
            · exact (C.Ts_pair_disj hP' h0' hs (by omega) h1 h2).elim
            · exact (C.Ts_pair_disj hP' h1' hs (by omega) h1 h2).elim
          | cons _ _ => simp
      obtain ⟨z, t, hWcons⟩ := List.exists_cons_of_ne_nil hWne
      have htne : t ≠ [] := by intro h0; subst h0; rw [hWcons] at hWlen2; simp at hWlen2
      let Q := t.dropLast; let b := t.getLast htne
      have hteq : t = Q ++ [b] := (List.dropLast_append_getLast htne).symm
      have hWeq : W = z :: (Q ++ [b]) := by rw [hWcons, hteq]
      have hz01 : z ∈ Ts'[0]'h0' ∨ z ∈ Ts'[1]'h1' := by simpa [hWcons] using hWh
      have hbs : b ∈ Ts'[s]'hs := by
        have : W.getLast hWne = b := by simp [hWcons, List.getLast_cons htne, b]
        rwa [← this]
      by_cases hQ01 : ∃ q ∈ Q, q ∈ Ts'[0]'h0' ∨ q ∈ Ts'[1]'h1'
      · obtain ⟨q, hqQ, hq01⟩ := hQ01
        obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
        let W' := q :: (Q2 ++ [b])
        have hWsplit : W = (z :: Q1) ++ W' := by simp [hWeq, hQeq, W']
        have hW'len : W'.length < n := by have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
        exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
          (List.nodup_append.mp (hWsplit ▸ hWnd)).2.1 (isChain_of_append_r_bj (hWsplit ▸ hWch))
          (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_right _ hu))
          (by simpa [W'] using hq01) ⟨s, hs, hs2, by simp [W', hbs]⟩
      · by_cases hQge2 : ∃ q ∈ Q, ∃ (s' : ℕ) (hs' : s' < Ts'.length), 2 ≤ s' ∧ q ∈ Ts'[s']'hs'
        · obtain ⟨q, hqQ, s', hs', hs'2, hqs'⟩ := hQge2
          obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
          let W' := z :: (Q1 ++ [q])
          have hWsplit : W = W' ++ (Q2 ++ [b]) := by simp [hWeq, hQeq, W']
          have hW'len : W'.length < n := by have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
          exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
            (List.nodup_append.mp (hWsplit ▸ hWnd)).1 (isChain_of_append_l_bj (hWsplit ▸ hWch))
            (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_left _ hu))
            (by simpa [W'] using hz01) ⟨s', hs', hs'2, by simp [W', hqs']⟩
        · push Not at hQ01 hQge2
          have hQnd_w : Q.Nodup := (List.nodup_append.mp (List.nodup_cons.mp (hWeq ▸ hWnd)).2).1
          have hQext_w : ∀ q ∈ Q, q ∉ P' ∧ q ≠ C.r₀ := fun q hq => by
            have hqnotX : q ∉ C.X_G := hWnotX q (hWeq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hq))
            refine ⟨fun hqP => ?_, fun hqr => ?_⟩
            · rcases (mem_interleave hlen' q).mp (hP'eq ▸ hqP) with ⟨T, hT, hqT⟩ | hqxs
              · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hT
                by_cases hr2 : 2 ≤ r
                · exact hQge2 q hq r hr hr2 hqT
                · by_cases hr0 : r = 0
                  · subst hr0; exact (hQ01 q hq).1 hqT
                  · have hr1 : r = 1 := by omega
                    subst hr1; exact (hQ01 q hq).2 hqT
              · exact hqnotX ((C.xs_mem hP' q).mp hqxs)
            · subst hqr
              obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hq
              have hW' : W = (z :: Q1) ++ C.r₀ :: (Q2 ++ [b]) := by simp [hWeq, hQeq]
              have hadj := adj_across_append_bj (hW' ▸ hWch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              exact hWnotX _ (hW' ▸ List.mem_append_left _ (List.getLast_mem _)) ((C.hr₀_adj _).mp hadj.symm)
          have hth_not01 : t.head htne ∉ Ts'[0]'h0' ∧ t.head htne ∉ Ts'[1]'h1' := by
            have hmem : t.head htne ∈ Q ++ [b] := by rw [← hteq]; exact List.head_mem htne
            rcases List.mem_append.mp hmem with hq | hb'
            · exact hQ01 _ hq
            · rw [List.mem_singleton.mp hb']
              exact ⟨fun h => C.Ts_pair_disj hP' h0' hs (by omega) h hbs,
                fun h => C.Ts_pair_disj hP' h1' hs (by omega) h hbs⟩
          have hth_notX : t.head htne ∉ C.X_G := hWnotX _ (hWcons ▸ List.mem_cons_of_mem _ (List.head_mem htne))
          have hz_th : C.G.Adj z (t.head htne) := (ak3_isChain_cons_head_tail htne (hWcons ▸ hWch)).1
          rcases hz01 with hz0 | hz1
          · have hzb0 : z = (Ts'[0]'h0').getLast (C.Ts_ne hP' _ (List.getElem_mem h0')) := by
              by_contra hne
              rcases C.front_interior_isolated_of_all_cliques hP' hclq' hz0 hne hz_th with h | h
              · exact hth_not01.1 h
              · exact hth_notX h
            exact hno_far_bridge hP' hclq' hcoupled0 hs2 hs hbs hQnd_w hQext_w (hzb0 ▸ hWeq ▸ hWch)
          · have hzb1 : z = ((splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega)).getLast
                (C.Ts_ne hP1 _ (List.getElem_mem _)) := by
              by_contra hne
              rcases C.front_interior_isolated_of_all_cliques hP1 hclq1 (by rw [hTs1_0, List.mem_reverse]; exact hz1)
                  hne hz_th with h | h
              · rw [hTs1_0, List.mem_reverse] at h; exact hth_not01.2 h
              · exact hth_notX h
            have hQext_P1 : ∀ q ∈ Q, q ∉ P1 ∧ q ≠ C.r₀ := fun q hq =>
              ⟨fun hm => (hQext_w q hq).1 ((C.valid_mem_iff hP' hP1 q).mpr hm), (hQext_w q hq).2⟩
            exact hno_far_bridge hP1 hclq1 hcoupled1 hs2 (by rw [C.Ts_len hP1]; omega)
              (by rw [hTs1_ge2 s hs hs2]; exact hbs) hQnd_w hQext_P1 (hzb1 ▸ hWeq ▸ hWch)
  have hno_cross : ∀ (s : ℕ) (hs : s < Ts'.length), 2 ≤ s →
      ∀ u, (u ∈ Ts'[0]'h0' ∨ u ∈ Ts'[1]'h1') → ∀ v ∈ Ts'[s]'hs,
      ∀ (huX : u ∉ C.X_G) (hvX : v ∉ C.X_G), ¬ GX.Reachable ⟨u, huX⟩ ⟨v, hvX⟩ := by
    intro s hs hs2 u hu v hv huX hvX hreach
    obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach
    exact hno_cross_chain W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq)
      (hWh ▸ hu) ⟨s, hs, hs2, hWl ▸ hv⟩
  -- Step 3: Final checkmate via `x_sees_every_comp_of_away` + `stepD_x0_misses_other_comp`!
  have hTm_notX : (Ts'[C.m]'(by omega)).head (C.Ts_ne hP' _ (List.getElem_mem _)) ∉ C.X_G :=
    splitByX_disjoint_X C.X_G P' _ (List.getElem_mem _) _ (List.head_mem _)
  obtain ⟨w, hwX, hreach_w, hx0_w⟩ := C.x_sees_every_comp_of_away hconn_away
    ((C.xs_mem hP' _).mp (List.getElem_mem (by omega : 0 < xs'.length)))
    hTm_notX (C.Ts_not_r₀ hP' (List.getElem_mem _) (List.head_mem _))
  exact C.stepD_x0_misses_other_comp hP' (fun j hj _ => hclq' _ (List.getElem_mem hj))
    hQnd hQext hQreach (hy_head ▸ hbr) hno_cross hm2 (by omega) hwX hreach_w hx0_w

/-- Under tight `hα_r₀` (`α ≤ m + 2` for sets containing `r₀`), `hconn_away` (`m`-connectivity away
from `r₀`), and `hno_noniso_sing`, every segment of `P₀` is front-reachable and hence a clique! -/
private lemma all_segments_clique_of_alpha (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    (hno_noniso_sing : ∀ P', C.IsValid P' → ∀ T ∈ splitByX C.X_G P', T.length = 1 →
      ∀ u ∈ T, ∀ w, C.G.Adj u w → w ∈ C.X_G) :
    ∀ T ∈ splitByX C.X_G C.P₀, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
  classical
  let Ts0 := splitByX C.X_G C.P₀
  let xs0 := C.P₀.filter (fun u => decide (u ∈ C.X_G))
  have hTs0_len' : (splitByX C.X_G C.P₀).length = C.m + 1 := C.Ts_len C.valid_P₀
  have hxs0_len' : (C.P₀.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len C.valid_P₀
  have hTs0_len : Ts0.length = C.m + 1 := hTs0_len'
  have hxs0_len : xs0.length = C.m := hxs0_len'
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts0.length := by omega
  intro T hT
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
  by_cases hi0 : i = 0
  · subst hi0; exact C.front_clique_of_alpha hα_r₀ C.valid_P₀
  · by_cases him : i = C.m
    · have hPrev := C.reverse_valid C.valid_P₀
      have ⟨hrev_Ts, _⟩ := C.splitByX_reverse C.valid_P₀
      have h0r : (splitByX C.X_G C.P₀.reverse)[0]'(by rw [C.Ts_len hPrev]; omega) =
          (Ts0[i]'hi).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      intro u hu v hv huv
      exact C.front_clique_of_alpha hα_r₀ hPrev u (by rw [h0r, List.mem_reverse]; exact hu)
        v (by rw [h0r, List.mem_reverse]; exact hv) huv
    · have hilt : i < C.m := by omega
      have hT0ne : Ts0[0]'h0 ≠ [] := C.Ts_ne C.valid_P₀ _ (List.getElem_mem h0)
      have hxi_X : xs0[i]'(by omega) ∈ C.X_G := (C.xs_mem C.valid_P₀ _).mp (List.getElem_mem _)
      by_cases hlen1 : (Ts0[0]'h0).length = 1
      · let y := (Ts0[0]'h0).head hT0ne
        have hy_notX : y ∉ C.X_G := splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem h0) y (List.head_mem _)
        have hy_notr₀ : y ≠ C.r₀ := C.Ts_not_r₀ C.valid_P₀ (List.getElem_mem h0) (List.head_mem _)
        obtain ⟨w, hwX, hreach, hxi_w⟩ := C.x_sees_every_comp_of_away hconn_away hxi_X hy_notX hy_notr₀
        have hwy : w = y := by
          obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hreach
          cases Q with
          | nil => exact (hQne rfl).elim
          | cons a t =>
            cases t with
            | nil => exact (by simpa using hQl : a = w).symm.trans (by simpa using hQh)
            | cons b s =>
              have hab : C.G.Adj y b := (by simpa using hQh : a = y) ▸ (List.isChain_cons_cons.mp hQch).1
              have hbX := hno_noniso_sing C.P₀ C.valid_P₀ _ (List.getElem_mem h0) hlen1 y (List.head_mem _) b hab
              exact ((by simpa using hQsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ C.X_G) hbX).elim
        have hadj : C.G.Adj ((Ts0[0]'h0).head hT0ne) (xs0[i]'(by omega)) := by
          change C.G.Adj y _; rw [← hwy]; exact hxi_w.symm
        set P1 := interleave
          ((Ts0.take (i + 1)).reverse.map List.reverse ++ Ts0.drop (i + 1))
          ((xs0.take i).reverse ++ xs0[i]'(by omega) :: xs0.drop (i + 1))
        obtain ⟨hP1, hTs1, _⟩ := C.rotate_at_x C.valid_P₀ (i := i) (by omega) (by omega) hadj
        change splitByX C.X_G P1 = _ at hTs1
        have h0_1 : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) = (Ts0[i]'hi).reverse := by
          have htake : (Ts0.take (i + 1)).length = i + 1 := by simp [hTs0_len]; omega
          have hlen_l : 0 < ((Ts0.take (i + 1)).reverse.map List.reverse).length := by
            rw [List.length_map, List.length_reverse, htake]; omega
          have hstep : (splitByX C.X_G P1)[0]'(by rw [C.Ts_len hP1]; omega) =
              ((Ts0.take (i + 1)).reverse.map List.reverse)[0]'hlen_l := by
            simp only [hTs1]; exact List.getElem_append_left hlen_l
          rw [hstep, List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 2; omega
        intro u hu v hv huv
        exact C.front_clique_of_alpha hα_r₀ hP1 u (by rw [h0_1, List.mem_reverse]; exact hu)
          v (by rw [h0_1, List.mem_reverse]; exact hv) huv
      · have hlen2 : 2 ≤ (Ts0[0]'h0).length := by have := List.length_pos_of_ne_nil hT0ne; omega
        let b0 := (Ts0[0]'h0).getLast hT0ne
        let Xin : Finset β := C.X_G.filter (fun x => ∃ z ∈ Ts0[0]'h0, z ≠ b0 ∧ C.G.Adj z x)
        have hXin_ge : C.m - 1 ≤ Xin.card := by
          let A : Finset β := (Ts0[0]'h0).toFinset.erase b0
          have hAne : A.Nonempty := ⟨(Ts0[0]'h0).head hT0ne, Finset.mem_erase.mpr
            ⟨ak3_head_ne_getLast _ (C.Ts_nodup C.valid_P₀ h0) hlen2, List.mem_toFinset.mpr (List.head_mem _)⟩⟩
          let S : Finset β := insert b0 Xin
          have hr₀A : C.r₀ ∉ A := fun h =>
            C.Ts_not_r₀ C.valid_P₀ (List.getElem_mem h0) (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)) rfl
          have hr₀S : C.r₀ ∉ S := by
            simp only [S, Finset.mem_insert, not_or]
            exact ⟨(C.Ts_not_r₀ C.valid_P₀ (List.getElem_mem h0) (List.getLast_mem _)).symm,
              fun h => C.hr₀X (Finset.mem_filter.mp h).1⟩
          have hdisjAS : Disjoint A S := by
            rw [Finset.disjoint_left]; intro z hzA hzS
            rcases Finset.mem_insert.mp hzS with rfl | hzX
            · exact (Finset.mem_erase.mp hzA).1 rfl
            · exact splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem h0) z
                (List.mem_toFinset.mp (Finset.mem_of_mem_erase hzA)) (Finset.mem_filter.mp hzX).1
          have hsep : ∀ a ∈ A, ∀ u, C.G.Adj a u → u ∈ A ∨ u ∈ S := by
            intro a haA u hau
            have ha0 : a ∈ Ts0[0]'h0 := List.mem_toFinset.mp (Finset.mem_of_mem_erase haA)
            have hane : a ≠ b0 := (Finset.mem_erase.mp haA).1
            rcases C.front_interior_isolated_of_alpha hα_r₀ C.valid_P₀ ha0 hane hau with hu0 | huX
            · by_cases hub : u = b0
              · exact Or.inr (Finset.mem_insert.mpr (Or.inl hub))
              · exact Or.inl (Finset.mem_erase.mpr ⟨hub, List.mem_toFinset.mpr hu0⟩)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huX, a, ha0, hane, hau⟩))
          have hge := C.nbhd_ge_m_of_away hconn_away hAne hr₀A hr₀S hdisjAS hsep
          have hSle : S.card ≤ Xin.card + 1 := Finset.card_insert_le _ _
          omega
        by_cases hxi_in : xs0[i]'(by omega) ∈ Xin
        · obtain ⟨z, hz0, hzb0, hzxi⟩ := (Finset.mem_filter.mp hxi_in).2
          obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, _, hH0h, _⟩ :=
            C.reorder_front_clique C.valid_P₀ (C.front_clique_of_alpha hα_r₀ C.valid_P₀) hz0 hzb0
          have hTs1_len' : (splitByX C.X_G P1).length = C.m + 1 := C.Ts_len hP1
          have hxs1_len' : (P1.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP1
          have hTs1_0 : (splitByX C.X_G P1)[0]'(by omega) = H0 := by simp [hTs1]
          have hTs1_i : (splitByX C.X_G P1)[i]'(by omega) = Ts0[i]'hi := by
            obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]; rfl
          have hxs1_i : (P1.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega) =
              xs0[i]'(by omega) := by simp [xs0, hxs1]
          have hadj1 : C.G.Adj (((splitByX C.X_G P1)[0]'(by omega)).head
              (C.Ts_ne hP1 _ (List.getElem_mem _)))
              ((P1.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega)) := by
            have hh : ((splitByX C.X_G P1)[0]'(by omega)).head
                (C.Ts_ne hP1 _ (List.getElem_mem _)) = z := by simpa only [hTs1_0] using hH0h
            rw [hh, hxs1_i]; exact hzxi
          set P2 := interleave
            (((splitByX C.X_G P1).take (i + 1)).reverse.map List.reverse ++ (splitByX C.X_G P1).drop (i + 1))
            (((P1.filter (fun u => decide (u ∈ C.X_G))).take i).reverse ++
              (P1.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega) ::
              (P1.filter (fun u => decide (u ∈ C.X_G))).drop (i + 1))
          obtain ⟨hP2, hTs2, _⟩ := C.rotate_at_x hP1 (i := i) (by omega) (by omega) hadj1
          change splitByX C.X_G P2 = _ at hTs2
          have h0_2 : (splitByX C.X_G P2)[0]'(by rw [C.Ts_len hP2]; omega) = (Ts0[i]'hi).reverse := by
            have htake : ((splitByX C.X_G P1).take (i + 1)).length = i + 1 := by simp [hTs1_len']; omega
            have hlen_l : 0 < (((splitByX C.X_G P1).take (i + 1)).reverse.map List.reverse).length := by
              rw [List.length_map, List.length_reverse, htake]; omega
            have hstep : (splitByX C.X_G P2)[0]'(by rw [C.Ts_len hP2]; omega) =
                (((splitByX C.X_G P1).take (i + 1)).reverse.map List.reverse)[0]'hlen_l := by
              simp only [hTs2]; exact List.getElem_append_left hlen_l
            rw [hstep, List.getElem_map, List.getElem_reverse, List.getElem_take]
            have hidx : ((splitByX C.X_G P1).take (i + 1)).length - 1 - 0 = i := by omega
            simp only [hidx]; exact congrArg List.reverse hTs1_i
          intro u hu v hv huv
          exact C.front_clique_of_alpha hα_r₀ hP2 u (by rw [h0_2, List.mem_reverse]; exact hu)
            v (by rw [h0_2, List.mem_reverse]; exact hv) huv
        · -- `xs0[i] ∉ Xin` ⇒ `xs0[0] ∈ Xin`, flip `Ts0[0]` to isolate `b0` too, then `xs0[i] ~ b0`!
          have hx0_X : xs0[0]'(by omega) ∈ C.X_G := (C.xs_mem C.valid_P₀ _).mp (List.getElem_mem _)
          have hx0_ne : xs0[0]'(by omega) ≠ xs0[i]'(by omega) := fun heq => by
            have := (List.Nodup.getElem_inj_iff (C.xs_nodup C.valid_P₀)).mp heq; omega
          have hx0_in : xs0[0]'(by omega) ∈ Xin := by
            by_contra hx0_not
            have hsub : Xin ⊆ (C.X_G.erase (xs0[i]'(by omega))).erase (xs0[0]'(by omega)) := fun x hx =>
              Finset.mem_erase.mpr ⟨fun h => hx0_not (h ▸ hx),
                Finset.mem_erase.mpr ⟨fun h => hxi_in (h ▸ hx), (Finset.mem_filter.mp hx).1⟩⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0_ne, hx0_X⟩),
              Finset.card_erase_of_mem hxi_X, C.hXcard] at hle; omega
          obtain ⟨z0, hz00, hz0b0, hz0x0⟩ := (Finset.mem_filter.mp hx0_in).2
          obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, hH0l⟩ :=
            C.reorder_front_clique C.valid_P₀ (C.front_clique_of_alpha hα_r₀ C.valid_P₀) hz00 hz0b0
          have hTs1_len' : (splitByX C.X_G P1).length = C.m + 1 := C.Ts_len hP1
          have hxs1_len' : (P1.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP1
          have hTs1_0 : (splitByX C.X_G P1)[0]'(by omega) = H0 := by simp [hTs1]
          have hxs1_0 : (P1.filter (fun u => decide (u ∈ C.X_G)))[0]'(by omega) =
              xs0[0]'(by omega) := by simp [xs0, hxs1]
          have hadj0 : C.G.Adj (((splitByX C.X_G P1)[0]'(by omega)).head
              (C.Ts_ne hP1 _ (List.getElem_mem _)))
              ((P1.filter (fun u => decide (u ∈ C.X_G)))[0]'(by omega)) := by
            have hh : ((splitByX C.X_G P1)[0]'(by omega)).head
                (C.Ts_ne hP1 _ (List.getElem_mem _)) = z0 := by simpa only [hTs1_0] using hH0h
            rw [hh, hxs1_0]; exact hz0x0
          set P2 := interleave ((((splitByX C.X_G P1)[0]'(by omega)).reverse) ::
            (splitByX C.X_G P1).tail) (P1.filter (fun u => decide (u ∈ C.X_G)))
          obtain ⟨hP2, hTs2, hxs2⟩ := C.rotate_at_x0 hP1 hadj0
          change splitByX C.X_G P2 = _ at hTs2
          change P2.filter (fun u => decide (u ∈ C.X_G)) = _ at hxs2
          have hTs2_len' : (splitByX C.X_G P2).length = C.m + 1 := C.Ts_len hP2
          have hxs2_len' : (P2.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP2
          have hTs2_0 : (splitByX C.X_G P2)[0]'(by omega) = H0.reverse := by
            simp only [hTs2, List.getElem_cons_zero, hTs1_0]
          have hTs2_i : (splitByX C.X_G P2)[i]'(by omega) = Ts0[i]'hi := by
            obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp only [hTs2, hTs1, hk', List.getElem_cons_succ, List.getElem_tail]; rfl
          have hxs2_i : (P2.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega) =
              xs0[i]'(by omega) := by simp only [hxs2, hxs1, xs0]
          have hb0_iso : ∀ w, C.G.Adj b0 w → w ∈ Ts0[0]'h0 ∨ w ∈ C.X_G := by
            intro w hbw
            have hb0_in : b0 ∈ (splitByX C.X_G P2)[0]'(by omega) := by
              rw [hTs2_0, List.mem_reverse]; exact (hH0mem b0).mpr (List.getLast_mem hT0ne)
            have hb0_ne_l : b0 ≠ ((splitByX C.X_G P2)[0]'(by omega)).getLast
                (C.Ts_ne hP2 _ (List.getElem_mem _)) := by
              simp only [hTs2_0, List.getLast_reverse, hH0h]; exact hz0b0.symm
            rcases C.front_interior_isolated_of_alpha hα_r₀ hP2 hb0_in hb0_ne_l hbw with hw1 | hw2
            · rw [hTs2_0, List.mem_reverse] at hw1; exact Or.inl ((hH0mem w).mp hw1)
            · exact Or.inr hw2
          have hb0_notX : b0 ∉ C.X_G := splitByX_disjoint_X C.X_G C.P₀ _ (List.getElem_mem h0) b0 (List.getLast_mem _)
          have hb0_notr₀ : b0 ≠ C.r₀ := C.Ts_not_r₀ C.valid_P₀ (List.getElem_mem h0) (List.getLast_mem _)
          obtain ⟨w, hwX, hreach, hxi_w⟩ := C.x_sees_every_comp_of_away hconn_away hxi_X hb0_notX hb0_notr₀
          have hw_in0 : w ∈ Ts0[0]'h0 := by
            obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hreach
            have hstay : ∀ (L : List β) (hL : L ≠ []), L.IsChain C.G.Adj → (∀ u ∈ L, u ∉ C.X_G) →
                L.head hL ∈ Ts0[0]'h0 → L.getLast hL ∈ Ts0[0]'h0 := by
              intro L; induction L with
              | nil => intro hL; exact (hL rfl).elim
              | cons a t ih =>
                intro _ hLch hnotX ha0
                cases t with
                | nil => exact ha0
                | cons b s =>
                  have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
                  have hbnotX : b ∉ C.X_G := hnotX b (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hb_in0 : b ∈ Ts0[0]'h0 := by
                    by_cases ha : a = b0
                    · exact (hb0_iso b (ha ▸ hab)).resolve_right hbnotX
                    · exact (C.front_interior_isolated_of_alpha hα_r₀ C.valid_P₀ ha0 ha hab).resolve_right hbnotX
                  simpa only [List.getLast_cons (List.cons_ne_nil b s)] using
                    ih (List.cons_ne_nil b s) hrest (fun u hu => hnotX u (List.mem_cons_of_mem _ hu)) hb_in0
            have hQh' : Q.head hQne = b0 := by simpa using hQh
            have hQl' : Q.getLast hQne = w := by simpa using hQl
            exact hQl' ▸ hstay Q hQne hQch (fun u hu => by simpa using hQsub u hu) (hQh' ▸ List.getLast_mem _)
          have hwb0 : w = b0 := by
            by_contra hne
            exact hxi_in (Finset.mem_filter.mpr ⟨hxi_X, w, hw_in0, hne, hxi_w.symm⟩)
          have hadj2 : C.G.Adj (((splitByX C.X_G P2)[0]'(by omega)).head
              (C.Ts_ne hP2 _ (List.getElem_mem _)))
              ((P2.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega)) := by
            have hh : ((splitByX C.X_G P2)[0]'(by omega)).head
                (C.Ts_ne hP2 _ (List.getElem_mem _)) = b0 := by
              simp only [hTs2_0, List.head_reverse]; exact hH0l
            rw [hh, hxs2_i, ← hwb0]; exact hxi_w.symm
          set P3 := interleave
            (((splitByX C.X_G P2).take (i + 1)).reverse.map List.reverse ++ (splitByX C.X_G P2).drop (i + 1))
            (((P2.filter (fun u => decide (u ∈ C.X_G))).take i).reverse ++
              (P2.filter (fun u => decide (u ∈ C.X_G)))[i]'(by omega) ::
              (P2.filter (fun u => decide (u ∈ C.X_G))).drop (i + 1))
          obtain ⟨hP3, hTs3, _⟩ := C.rotate_at_x hP2 (i := i) (by omega) (by rw [hxs2_len']; omega) hadj2
          change C.IsValid P3 at hP3
          change splitByX C.X_G P3 = _ at hTs3
          have h0_3 : (splitByX C.X_G P3)[0]'(by rw [C.Ts_len hP3]; omega) = (Ts0[i]'hi).reverse := by
            have htake : ((splitByX C.X_G P2).take (i + 1)).length = i + 1 := by simp [hTs2_len']; omega
            have hlen_l : 0 < (((splitByX C.X_G P2).take (i + 1)).reverse.map List.reverse).length := by
              rw [List.length_map, List.length_reverse, htake]; omega
            have hstep : (splitByX C.X_G P3)[0]'(by rw [C.Ts_len hP3]; omega) =
                (((splitByX C.X_G P2).take (i + 1)).reverse.map List.reverse)[0]'hlen_l := by
              simp only [hTs3]; exact List.getElem_append_left hlen_l
            rw [hstep, List.getElem_map, List.getElem_reverse, List.getElem_take]
            have hidx : ((splitByX C.X_G P2).take (i + 1)).length - 1 - 0 = i := by omega
            simp only [hidx]; exact congrArg List.reverse hTs2_i
          intro u hu v hv huv
          exact C.front_clique_of_alpha hα_r₀ hP3 u (by rw [h0_3, List.mem_reverse]; exact hu)
            v (by rw [h0_3, List.mem_reverse]; exact hv) huv

/-- **Tight-`α` Checkmate (`α(G` with `r₀) ≤ m + 2`, `hscat`, `hconn_away`, `hno_noniso_sing`) ⇒ `False`**:
Used directly by BOTH Case C and Subcase B2 (`c(H - V(C)) ≥ 2`, Case 1)! -/
lemma tight_alpha_false (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    (hscat : Nat.card (C.G.induce ((C.X_G : Set β)ᶜ)).ConnectedComponent ≤ C.m + 1)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    (hno_noniso_sing : ∀ P', C.IsValid P' → ∀ T ∈ splitByX C.X_G P', T.length = 1 →
      ∀ u ∈ T, ∀ w, C.G.Adj u w → w ∈ C.X_G) : False :=
  C.all_cliques_false hscat hconn_away hno_noniso_sing
    (C.all_segments_clique_of_alpha hα_r₀ hconn_away hno_noniso_sing)

/-- Under tight `hα_r₀`, the front endpoint `Ts[0].head` has ALL `G`-neighbors inside `Ts[0] ∪ X_G`
(for ANY segment length `≥ 1` — in particular, any singleton front segment `[w]` is completely
isolated in `G - X_G`). -/
private lemma head0_isolated_of_alpha (C : PathCore β)
    (hα_r₀ : ∀ I : Finset β, C.r₀ ∈ I → Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2)
    {P : List β} (hP : C.IsValid P) {w : β}
    (hadj : C.G.Adj (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).head
      (C.Ts_ne hP _ (List.getElem_mem _))) w) :
    w ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∨ w ∈ C.X_G := by
  classical
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have h0 : 0 < Ts.length := by omega
  let a0 := (Ts[0]'h0).head (C.Ts_ne hP _ (List.getElem_mem h0))
  by_contra hnot
  push Not at hnot
  obtain ⟨hw0, hwX⟩ := hnot
  have hwP : w ∈ P := by
    by_contra hnotP
    exact C.not_adj_head0_ext hP hnotP hadj
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  rcases (mem_interleave hlen w).mp (hPeq ▸ hwP) with ⟨T, hT, hwT⟩ | hwxs
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
    have hj1 : 1 ≤ j := by
      by_contra h; have hj0 : j = 0 := by omega
      subst hj0; exact hw0 hwT
    have hwnh : w ≠ (Ts[j]'hj).head (C.Ts_ne hP _ (List.getElem_mem hj)) := fun heq =>
      C.heads_nonadj hP (a := 0) (b := j) (by omega) hj (heq ▸ hadj)
    have hwnl : w ≠ (Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj)) := fun heq =>
      C.not_adj_head0_last_pos hP hj1 hj (heq ▸ hadj)
    obtain ⟨L_j, R_j, hTjeq⟩ := List.append_of_mem hwT
    have hLj : L_j ≠ [] := fun h => hwnh (by simp [hTjeq, h])
    have hRj : R_j ≠ [] := fun h => hwnl (by simp [hTjeq, h])
    set P1 := interleave
      (L_j.reverse :: (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
        ((Ts[0]'h0).reverse ++ w :: R_j) :: Ts.drop (j + 1)))
      ((xs.take j).reverse ++ xs.drop j)
    obtain ⟨hP1, hTs1, _⟩ := C.rewire_head0_int hP hj1 hj hLj hRj hTjeq hadj
    change C.IsValid P1 at hP1
    change splitByX C.X_G P1 = _ at hTs1
    have ⟨hr₀I, hdisjI, hcardI, hindI⟩ := C.I_R_spec hP1
    -- Every `v ∈ I_R(P1)` is either `r₀`, `Ts[s].head` (`1 ≤ s ≤ j`), or `Ts[s].getLast` (`j ≤ s ≤ m`).
    have hIR_char : ∀ v ∈ C.I_R hP1, v = C.r₀ ∨
        (∃ (s : ℕ) (hs : s < Ts.length), 1 ≤ s ∧ v = (Ts[s]'hs).head (C.Ts_ne hP _ (List.getElem_mem hs))) ∨
        (∃ (s : ℕ) (hs : s < Ts.length), 1 ≤ s ∧ v = (Ts[s]'hs).getLast (C.Ts_ne hP _ (List.getElem_mem hs))) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Or.inl rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'
        let Ti := (splitByX C.X_G P1)[i.1]'i.2
        have hTi_mem : Ti ∈ L_j.reverse :: (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
              ((Ts[0]'h0).reverse ++ w :: R_j) :: Ts.drop (j + 1)) := by
          have hm : Ti ∈ splitByX C.X_G P1 := List.getElem_mem i.2
          rw [hTs1] at hm; exact hm
        rcases List.mem_cons.mp hTi_mem with heq | htail
        · right; left; refine ⟨j, hj, hj1, ?_⟩
          have hl : Ti.getLast (C.Ts_ne hP1 _ (List.getElem_mem i.2)) = L_j.head hLj := by
            have h1 : (L_j.reverse).getLast (by simp [hLj]) = L_j.head hLj := List.getLast_reverse _
            simpa only [heq] using h1
          have hh : (Ts[j]'hj).head (C.Ts_ne hP _ (List.getElem_mem hj)) = L_j.head hLj := by
            simp only [hTjeq, List.head_append_of_ne_nil hLj]
          exact hl.trans hh.symm
        · rcases List.mem_append.mp htail with hmid | hright
          · obtain ⟨T', hT', heq⟩ := List.mem_map.mp hmid
            have hT'd := List.mem_of_mem_take (List.mem_reverse.mp hT')
            obtain ⟨s', hs', hT'eq⟩ := List.mem_iff_getElem.mp hT'd
            have hs_lt : s' + 1 < Ts.length := by simp at hs'; omega
            have hT's : T' = Ts[s' + 1]'hs_lt := by
              rw [← hT'eq, List.getElem_drop]; congr 1; omega
            right; left; refine ⟨s' + 1, hs_lt, by omega, ?_⟩
            have hl : Ti.getLast (C.Ts_ne hP1 _ (List.getElem_mem i.2)) =
                (Ts[s' + 1]'hs_lt).head (C.Ts_ne hP _ (List.getElem_mem hs_lt)) := by
              have h1 : (Ts[s' + 1]'hs_lt).reverse.getLast (by simp [C.Ts_ne hP _ (List.getElem_mem hs_lt)]) =
                  (Ts[s' + 1]'hs_lt).head (C.Ts_ne hP _ (List.getElem_mem hs_lt)) := List.getLast_reverse _
              simpa only [← heq, hT's] using h1
            exact hl
          · rcases List.mem_cons.mp hright with heq | hdrop
            · right; right; refine ⟨j, hj, hj1, ?_⟩
              have hl : Ti.getLast (C.Ts_ne hP1 _ (List.getElem_mem i.2)) = R_j.getLast hRj := by
                have h1 : ((Ts[0]'h0).reverse ++ w :: R_j).getLast (by simp) = R_j.getLast hRj := by
                  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRj]
                simpa only [heq] using h1
              have hl2 : (Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj)) = R_j.getLast hRj := by
                simp only [hTjeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRj]
              exact hl.trans hl2.symm
            · obtain ⟨s', hs', heq⟩ := List.mem_iff_getElem.mp hdrop
              have hs_lt : j + 1 + s' < Ts.length := by simp at hs'; omega
              have hEq : Ti = Ts[j + 1 + s']'hs_lt := by rw [← heq, List.getElem_drop]
              right; right; refine ⟨j + 1 + s', hs_lt, by omega, ?_⟩
              simp only [Ti] at hEq; simp only [hEq]
    have ha0_notI : a0 ∉ C.I_R hP1 := by
      intro hm
      rcases hIR_char a0 hm with h1 | ⟨s, hs, hs1, h2⟩ | ⟨s, hs, hs1, h2⟩
      · exact C.Ts_not_r₀ hP (List.getElem_mem h0) (List.head_mem _) h1
      · exact C.Ts_pair_disj hP h0 hs (by omega) (List.head_mem _) (h2 ▸ List.head_mem _)
      · exact C.Ts_pair_disj hP h0 hs (by omega) (List.head_mem _) (h2 ▸ List.getLast_mem _)
    have ha0_nonadj : ∀ v ∈ C.I_R hP1, ¬ C.G.Adj a0 v := by
      intro v hv hadjv
      rcases hIR_char v hv with rfl | ⟨s, hs, hs1, rfl⟩ | ⟨s, hs, hs1, rfl⟩
      · exact splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) a0 (List.head_mem _) ((C.hr₀_adj a0).mp hadjv.symm)
      · exact C.heads_nonadj hP (a := 0) (b := s) (by omega) hs hadjv
      · exact C.not_adj_head0_last_pos hP hs1 hs hadjv
    have hJind : C.G.IsIndepSet ((insert a0 (C.I_R hP1) : Finset β) : Set β) := by
      intro u hu v hv huv hadjuv
      rcases Finset.mem_insert.mp hu with hueq | huI <;> rcases Finset.mem_insert.mp hv with hveq | hvI
      · exact huv (hueq.trans hveq.symm)
      · exact ha0_nonadj v hvI (hueq ▸ hadjuv)
      · exact ha0_nonadj u huI (hveq ▸ hadjuv.symm)
      · exact hindI huI hvI huv hadjuv
    have ha0_notX : a0 ∉ C.X_G := splitByX_disjoint_X C.X_G P _ (List.getElem_mem h0) a0 (List.head_mem _)
    have hle := hα_r₀ _ (Finset.mem_insert_of_mem hr₀I)
      (Finset.disjoint_insert_left.mpr ⟨ha0_notX, hdisjI⟩) hJind
    rw [Finset.card_insert_of_notMem ha0_notI, hcardI] at hle; omega
  · exact hwX ((C.xs_mem hP w).mp hwxs)

/-- Split `interleave Ts xs` at three separators `xs[0]`, `xs[a]`, `xs[b]` (`0 < a < b < xs.length`). -/
private lemma ak3_split_zero_ab {γ : Type*} {Ts : List (List γ)} {xs : List γ}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hb : b < xs.length) :
    ∃ (M1 M2 R : List γ) (hM1 : M1 ≠ []) (hM2 : M2 ≠ []) (hR : R ≠ []),
      interleave Ts xs = (Ts[0]'(by omega)) ++ xs[0] :: (M1 ++ xs[a] :: (M2 ++ xs[b] :: R)) ∧
      M1.head hM1 = (Ts[1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M1.getLast hM1 = (Ts[a]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      M2.head hM2 = (Ts[a + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M2.getLast hM2 = (Ts[b]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[b + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      (a = 1 → M1 = Ts[1]'(by omega)) ∧
      (a + 1 = b → M2 = Ts[b]'(by omega)) ∧
      (b + 1 = xs.length → R = Ts[xs.length]'(by omega)) := by
  obtain ⟨_, _, hsp0, _, _, _, _, hL0, _⟩ := ak3_split_one hlen hne (i := 0) (by omega)
  let Ts1 := Ts.drop 1; let xs1 := xs.drop 1
  have hxs1_len : xs1.length = xs.length - 1 := by simp [xs1]
  have hTs1_len : Ts1.length = Ts.length - 1 := by simp [Ts1]
  have h1len : Ts1.length = xs1.length + 1 := by omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  obtain ⟨M1, M2, R, hM1, hM2, hR, hsp12, hM1h, hM1l, hM2h, hM2l, hRh, hRl, hM1_0, hM2_0, hR_last⟩ :=
    ak3_split_two h1len h1ne (a := a - 1) (b := b - 1) (by omega) (by omega)
  have hxa : xs1[a - 1]'(by omega) = xs[a]'(by omega) := by
    simp only [xs1, List.getElem_drop]; congr 1; omega
  have hxb : xs1[b - 1]'(by omega) = xs[b]'hb := by
    simp only [xs1, List.getElem_drop]; congr 1; omega
  have hT1 : Ts1[0]'(by omega) = Ts[1]'(by omega) := by simp [Ts1]
  have hTa : Ts1[a - 1]'(by omega) = Ts[a]'(by omega) := by simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTa1 : Ts1[a - 1 + 1]'(by omega) = Ts[a + 1]'(by omega) := by simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTb : Ts1[b - 1]'(by omega) = Ts[b]'(by omega) := by simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTb1 : Ts1[b - 1 + 1]'(by omega) = Ts[b + 1]'(by omega) := by simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTlast : Ts1[xs1.length]'(by omega) = Ts[xs.length]'(by omega) := by
    simp only [Ts1, xs1, List.getElem_drop, List.length_drop]; congr 1; omega
  refine ⟨M1, M2, R, hM1, hM2, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp0, hL0 rfl]; congr 2; exact hsp12.trans (by rw [hxa, hxb])
  · simpa only [hT1] using hM1h
  · simpa only [hTa] using hM1l
  · simpa only [hTa1] using hM2h
  · simpa only [hTb] using hM2l
  · simpa only [hTb1] using hRh
  · simpa only [hTlast] using hRl
  · intro ha; simpa only [hT1] using hM1_0 (by omega)
  · intro hab1; simpa only [hTb] using hM2_0 (by omega)
  · intro hbl; simpa only [hTlast] using hR_last (by simp [xs1]; omega)

/-- Helper: swap `Ts[1]` with a chain-permutation `H1` (sharing `getLast`) inside prefix `M` of
`P = Ts[0] ++ xs[0] :: (M ++ xs[b] :: R)` for any `1 ≤ b < C.m`. -/
private lemma swap_seg1_in_M (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain C.G.Adj)
    (hH1p : H1.Perm ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)))
    (hH1l : H1.getLast hH1ne =
      ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)))
    {b : ℕ} (hb1 : 1 ≤ b) (hb : b < (P.filter (fun u => decide (u ∈ C.X_G))).length) :
    let Ts := splitByX C.X_G P
    let xs := P.filter (fun u => decide (u ∈ C.X_G))
    ∃ (M M' R : List β) (hM' : M' ≠ []) (hR : R ≠ []),
      P = (Ts[0]'(by rw [C.Ts_len hP]; omega)) ++ xs[0]'(by rw [C.xs_len hP]; have := C.hm2; omega) :: (M ++ xs[b]'hb :: R) ∧
      M'.Perm M ∧ M'.IsChain C.G.Adj ∧
      M'.head hM' = H1.head hH1ne ∧
      M'.getLast hM' = (Ts[b]'(by rw [C.Ts_len hP, C.xs_len hP] at *; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)) ∧
      C.G.Adj (M'.getLast hM') (xs[b]'hb) ∧
      (xs[b]'hb :: R).IsChain C.G.Adj ∧
      (b + 1 = C.m → R = Ts[C.m]'(by rw [C.Ts_len hP]; omega)) := by
  intro Ts xs
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  by_cases hb_eq1 : b = 1
  · obtain ⟨_, M, R, _, hM, hR, hsp, _, _, _, hMl, _, _, hL0, hM1, hRlast⟩ :=
      ak3_split_two hlen (C.Ts_ne hP) (a := 0) (b := b) (by omega) hb
    have hPsp : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[b]'hb :: R) := hPeq.trans (by simpa only [hL0 rfl] using hsp)
    have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _)
      (isChain_of_append_r_bj (hPsp ▸ hP.2.1))).2
    have hMxb : C.G.Adj (M.getLast hM) (xs[b]'hb) := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
    have hMeq : M = Ts[1]'h1 := by simpa only [hb_eq1] using hM1 (by omega)
    have hT1b : (Ts[1]'h1).getLast (C.Ts_ne hP _ (List.getElem_mem h1)) =
        (Ts[b]'(by omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)) := by congr 1; simp [hb_eq1]
    exact ⟨M, H1, R, hH1ne, hR, hPsp, hMeq ▸ hH1p, hH1ch, rfl, hH1l.trans hT1b,
      by rw [hH1l, hT1b, ← hMl]; exact hMxb, isChain_of_append_r_bj hR1ch, fun h => by
        have hTsm : Ts[xs.length]'(by omega) = Ts[C.m]'(by omega) := by congr 1
        simpa only [hTsm] using hRlast (by omega)⟩
  · obtain ⟨M1, M2, R, _, hM2, hR, hsp, _, _, _, hM2l, _, _, hM1_eq, _, hRlast⟩ :=
      ak3_split_zero_ab hlen (C.Ts_ne hP) (a := 1) (b := b) (le_refl 1) (by omega) hb
    have hM1_1 : M1 = Ts[1]'h1 := hM1_eq rfl
    let M := (Ts[1]'h1) ++ xs[1] :: M2
    have hPsp : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[b]'hb :: R) := by
      conv_lhs => rw [hPeq]
      rw [hsp, hM1_1]; simp [M, List.append_assoc]
    have hMne : M ≠ [] := List.append_ne_nil_of_left_ne_nil (C.Ts_ne hP _ (List.getElem_mem h1)) _
    have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hMne _)
      (isChain_of_append_r_bj (hPsp ▸ hP.2.1))).2
    have hMch : M.IsChain C.G.Adj := isChain_of_append_l_bj hR1ch
    have hT1x1 : C.G.Adj ((Ts[1]'h1).getLast (C.Ts_ne hP _ (List.getElem_mem h1))) (xs[1]'(by omega)) :=
      adj_across_append_bj hMch (C.Ts_ne hP _ (List.getElem_mem h1)) (List.cons_ne_nil _ _)
    have hx1M2 : (xs[1] :: M2).IsChain C.G.Adj := isChain_of_append_r_bj hMch
    let M' := H1 ++ xs[1] :: M2
    have hM'ne : M' ≠ [] := List.append_ne_nil_of_left_ne_nil hH1ne _
    have hM'l : M'.getLast hM'ne = M2.getLast hM2 := by
      simp only [M', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hM2]
    have hMl : M.getLast hMne = M2.getLast hM2 := by
      simp only [M, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hM2]
    have hMxb : C.G.Adj (M.getLast hMne) (xs[b]'hb) := adj_across_append_bj hR1ch hMne (List.cons_ne_nil _ _)
    exact ⟨M, M', R, hM'ne, hR, hPsp, hH1p.append_right _,
      isChain_append_adj_of hH1ch hx1M2 (fun _ _ => by rw [hH1l, List.head_cons]; exact hT1x1),
      List.head_append_of_ne_nil hH1ne, hM'l.trans hM2l, (hM'l.trans hMl.symm) ▸ hMxb,
      isChain_of_append_r_bj hR1ch, fun h => by
        have hTsm : Ts[xs.length]'(by omega) = Ts[C.m]'(by omega) := by congr 1
        simpa only [hTsm] using hRlast (by omega)⟩

/-- Generalized F8 (`j = C.m`, arbitrary `H1` perm of `Ts[1]` ending at `Ts[1].getLast`). -/
private lemma stepD_gen_F8 (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain C.G.Adj)
    (hH1p : H1.Perm ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)))
    (hH1l : H1.getLast hH1ne =
      ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)))
    (hclq_m : ∀ u ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    {Qint Qw : List β} {z : β} (hz : z ∈ (splitByX C.X_G P)[C.m]'(by rw [C.Ts_len hP]; omega))
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [H1.head hH1ne])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; have := C.hm2; omega)) ::
      (Qw ++ [z])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hxs_len' : (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP
  have hxs_len : xs.length = C.m := hxs_len'
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have hm : C.m < Ts.length := by omega
  obtain ⟨M, M', R, hM', _, hPsp, hM'p, hM'ch, hM'h, _, hM'xm, _, hRlast⟩ :=
    C.swap_seg1_in_M hP hH1ne hH1ch hH1p hH1l (b := C.m - 1) (by omega) (by omega)
  have hReq : R = Ts[C.m]'hm := hRlast (by omega)
  have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: (M ++ xs[C.m - 1] :: (Ts[C.m]'hm)) := hReq ▸ hPsp
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh⟩ := clique_chain_from_bj hclq_m (List.mem_toFinset.mpr hz)
  have hHmp : Hm.Perm (Ts[C.m]'hm) := ak3_perm_of_nodup_toFinset hHmnd (C.Ts_nodup hP hm) hHmmem
  have hxm_r : C.G.Adj xs[C.m - 1] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M') ++ ([xs[C.m - 1], C.r₀, xs[0]] ++ Qw ++ Hm)
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hM'p.count_eq, hHmp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M').IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM' hT0ch hM'ch (by rw [hM'h]; exact hbr)
    have h34 : ([xs[C.m - 1], C.r₀, xs[0]] ++ Qw ++ Hm).IsChain C.G.Adj :=
      ak3_isChain_bridge (List.cons_ne_nil _ _) hHmne
        (List.isChain_cons_cons.mpr ⟨hxm_r, List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩⟩)
        hHmch (by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hHmh]; exact hbr_w)
    exact isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM',
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hM'xm)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- Generalized F9 (`2 ≤ j < C.m`, `z = Ts[j].getLast`, arbitrary `H1` perm of `Ts[1]`). -/
private lemma stepD_gen_F9 (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain C.G.Adj)
    (hH1p : H1.Perm ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)))
    (hH1l : H1.getLast hH1ne =
      ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)))
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    {Qint Qw : List β}
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [H1.head hH1ne])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; omega)) ::
      (Qw ++ [((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _))])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hxs_len' : (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP
  have hxs_len : xs.length = C.m := hxs_len'
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have h0 : 0 < Ts.length := by omega
  obtain ⟨M, M', R, hM', hR, hPsplit, hM'p, hM'ch, hM'h, hM'l, _, hxjRch, _⟩ :=
    C.swap_seg1_in_M hP hH1ne hH1ch hH1p hH1l (b := j) (by omega) (by omega)
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨hxjR, hRch⟩ := ak3_isChain_cons_head_tail hR hxjRch
  have hx0_r : C.G.Adj xs[0] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_xj : C.G.Adj C.r₀ xs[j] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M') ++ Qw.reverse ++ ([xs[0], C.r₀, xs[j]] ++ R)
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hM'p.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M').IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM' hT0ch hM'ch (by rw [hM'h]; exact hbr)
    have hbr_w_rev : ((M'.getLast hM') :: (Qw.reverse ++ [xs[0]])).IsChain C.G.Adj := by
      have h1 := isChain_reverse_of hbr_w
      have hrev_eq : (xs[0] :: (Qw ++ [(Ts[j]'(by omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _))])).reverse =
          (M'.getLast hM') :: (Qw.reverse ++ [xs[0]]) := by
        rw [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
        exact congrArg (· :: (Qw.reverse ++ [xs[0]])) hM'l.symm
      rwa [hrev_eq] at h1
    have h34 : ([xs[0], C.r₀, xs[j]] ++ R).IsChain C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hx0_r, List.isChain_cons_cons.mpr ⟨hr_xj, List.isChain_singleton _⟩⟩)
        hRch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxjR)
    exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ hM') (List.cons_ne_nil _ _) h12 h34
      (by rw [List.getLast_append_of_ne_nil _ hM', List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hbr_w_rev)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- Uniqueness of prefix before a non-repeating pivot element `x`. -/
private lemma ak3_prefix_eq_of_pivot {γ : Type*} {U V C1 C2 : List γ} {x : γ}
    (hU : x ∉ U) (hV : x ∉ V) (h : U ++ x :: C1 = V ++ x :: C2) : U = V := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => rfl
    | cons b bs => simp at h; exact (hV (h.1 ▸ List.mem_cons_self)).elim
  | cons a as ih =>
    cases V with
    | nil => simp at h; exact (hU (h.1.symm ▸ List.mem_cons_self)).elim
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1]; exact congrArg (b :: ·) (ih (fun hm => hU (List.mem_cons_of_mem _ hm))
        (fun hm => hV (List.mem_cons_of_mem _ hm)) h.2)

/-- Generalized F10 (`2 ≤ j < C.m`, `z ≠ Ts[j].getLast`, arbitrary `H1` perm of `Ts[1]`). -/
private lemma stepD_gen_F10 (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain C.G.Adj)
    (hH1p : H1.Perm ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)))
    (hH1l : H1.getLast hH1ne =
      ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)))
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < C.m)
    (hclq_j : ∀ u ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset,
      ∀ v ∈ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).toFinset, u ≠ v → C.G.Adj u v)
    {Qint Qw : List β} {z : β} (hz : z ∈ (splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX C.X_G P)[j]'(by rw [C.Ts_len hP]; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)))
    (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQw_nd : Qw.Nodup) (hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [H1.head hH1ne])).IsChain C.G.Adj)
    (hbr_w : (((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; omega)) ::
      (Qw ++ [z])).IsChain C.G.Adj) : False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len' : (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := C.xs_len hP
  have hxs_len : xs.length = C.m := hxs_len'
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have h0 : 0 < Ts.length := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hclq_j (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (List.getLast_mem _)) hz_ne
  have hHjp : Hj.Perm (Ts[j]'hj) := ak3_perm_of_nodup_toFinset hHjnd (C.Ts_nodup hP hj) hHjmem
  obtain ⟨M, M', R1, hM', _, hPsp1, hM'p, hM'ch, hM'h, _, hM'xj1, _, _⟩ :=
    C.swap_seg1_in_M hP hH1ne hH1ch hH1p hH1l (b := j - 1) (by omega) (by omega)
  obtain ⟨M0, M2, R, hM0, _, _, hsp, _, _, _, _, _, _, _, hM2, _⟩ :=
    ak3_split_zero_ab hlen (C.Ts_ne hP) (a := j - 1) (b := j) (by omega) (by omega) (by omega)
  have hM2_j : M2 = Ts[j]'hj := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hM2 (by omega)
  have hPsp2 : P = (Ts[0]'h0) ++ xs[0] :: (M0 ++ xs[j - 1] :: ((Ts[j]'hj) ++ xs[j] :: R)) :=
    hPeq.trans (hM2_j ▸ hsp)
  have hMM0 : M = M0 := by
    have h1' : M ++ xs[j - 1] :: R1 = M0 ++ xs[j - 1] :: ((Ts[j]'hj) ++ xs[j] :: R) :=
      (List.cons.inj (List.append_cancel_left (hPsp1.symm.trans hPsp2))).2
    have hnd1 := (List.nodup_cons.mp (List.nodup_append.mp (hPsp1 ▸ hP.1)).2.1).2
    have hnd2 := (List.nodup_cons.mp (List.nodup_append.mp (hPsp2 ▸ hP.1)).2.1).2
    exact ak3_prefix_eq_of_pivot
      (fun hm => (List.nodup_append.mp hnd1).2.2 _ hm _ List.mem_cons_self rfl)
      (fun hm => (List.nodup_append.mp hnd2).2.2 _ hm _ List.mem_cons_self rfl) h1'
  have hM'p0 : M'.Perm M0 := hMM0 ▸ hM'p
  have hT0ch : (Ts[0]'h0).IsChain C.G.Adj := isChain_of_append_l_bj (hPsp2 ▸ hP.2.1)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM0 _)
    (isChain_of_append_r_bj (hPsp2 ▸ hP.2.1))).2
  have hR2ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
    (C.Ts_ne hP _ (List.getElem_mem hj)) _) (isChain_of_append_r_bj hR1ch)).2
  have hTjxj : C.G.Adj ((Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))) xs[j] :=
    adj_across_append_bj hR2ch (C.Ts_ne hP _ (List.getElem_mem hj)) (List.cons_ne_nil _ _)
  have hxjRch : (xs[j] :: R).IsChain C.G.Adj := isChain_of_append_r_bj hR2ch
  have hxj1_r : C.G.Adj xs[j - 1] C.r₀ := ((C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hr_x0 : C.G.Adj C.r₀ xs[0] := (C.hr₀_adj _).mpr ((C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := ((Ts[0]'h0) ++ Qint ++ M') ++ ([xs[j - 1], C.r₀, xs[0]] ++ Qw ++ (Hj ++ xs[j] :: R))
  have hperm : Q.Perm (C.r₀ :: (Qint ++ (Qw ++ P))) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsp2]
    simp only [Q, List.count_append, List.count_cons, List.count_nil, hM'p0.count_eq, hHjp.count_eq]; ring
  have hQch : Q.IsChain C.G.Adj := by
    have h12 : ((Ts[0]'h0) ++ Qint ++ M').IsChain C.G.Adj :=
      ak3_isChain_bridge (C.Ts_ne hP _ (List.getElem_mem h0)) hM' hT0ch hM'ch (by rw [hM'h]; exact hbr)
    have hHjR : (Hj ++ xs[j] :: R).IsChain C.G.Adj :=
      isChain_append_adj_of hHjch hxjRch (fun _ _ => by rw [hHjl, List.head_cons]; exact hTjxj)
    have h34 : ([xs[j - 1], C.r₀, xs[0]] ++ Qw ++ (Hj ++ xs[j] :: R)).IsChain C.G.Adj :=
      ak3_isChain_bridge (List.cons_ne_nil _ _) (List.append_ne_nil_of_left_ne_nil hHjne _)
        (List.isChain_cons_cons.mpr ⟨hxj1_r, List.isChain_cons_cons.mpr ⟨hr_x0, List.isChain_singleton _⟩⟩)
        hHjR (by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil hHjne, hHjh]; exact hbr_w)
    exact isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM',
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hM'xj1)
  exact C.contradict_of_perm hP hQnd hQext hQw_nd hQw_ext hperm hQch

/-- **Generalized Step D Engine (zero `hα`, arbitrary `H1` perm of `Ts[1]` ending at `Ts[1].getLast`,
target-component-local clique & isolation hypotheses!)**:
Used directly by Case A / Subcase B1(b) for BOTH 3-segment kill and 2-segment checkmate. -/
private lemma stepD_x0_misses_other_comp_gen (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain C.G.Adj)
    (hH1p : H1.Perm ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)))
    (hH1l : H1.getLast hH1ne =
      ((splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hQreach : ∀ q ∈ Qint, ∃ hqX : q ∉ C.X_G,
      (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast (C.Ts_ne hP _ (List.getElem_mem _)),
          splitByX_disjoint_X C.X_G P _ (List.getElem_mem _) _ (List.getLast_mem _)⟩
        ⟨q, hqX⟩)
    (hbr : (((splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega)).getLast
        (C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [H1.head hH1ne])).IsChain C.G.Adj)
    {r : ℕ} (hr2 : 2 ≤ r) (hr : r < (splitByX C.X_G P).length)
    (hclq_comp : ∀ (j : ℕ) (hj : j < (splitByX C.X_G P).length), 2 ≤ j →
      (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX C.X_G P)[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)),
          splitByX_disjoint_X C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
        ⟨((splitByX C.X_G P)[j]'hj).head (C.Ts_ne hP _ (List.getElem_mem hj)),
          splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩ →
      ∀ u ∈ (splitByX C.X_G P)[j]'hj, ∀ v ∈ (splitByX C.X_G P)[j]'hj, u ≠ v → C.G.Adj u v)
    (hno_cross : ∀ u, (u ∈ (splitByX C.X_G P)[0]'(by rw [C.Ts_len hP]; omega) ∨
          u ∈ (splitByX C.X_G P)[1]'(by rw [C.Ts_len hP]; have := C.hm2; omega)) →
      ∀ (huX : u ∉ C.X_G),
      ¬ (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX C.X_G P)[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)),
          splitByX_disjoint_X C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
        ⟨u, huX⟩)
    {w : β} (hwX : w ∉ C.X_G)
    (hreach : (C.G.induce ((C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX C.X_G P)[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)),
        splitByX_disjoint_X C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
      ⟨w, hwX⟩)
    (hx0_w : C.G.Adj ((P.filter (fun u => decide (u ∈ C.X_G)))[0]'(by rw [C.xs_len hP]; have := C.hm2; omega)) w) :
    False := by
  let Ts := splitByX C.X_G P
  let xs := P.filter (fun u => decide (u ∈ C.X_G))
  let GX := C.G.induce ((C.X_G : Set β)ᶜ)
  have hlen : Ts.length = xs.length + 1 := splitByX_length C.X_G P
  have hxs_len : xs.length = C.m := C.xs_len hP
  have hTs_len : Ts.length = C.m + 1 := C.Ts_len hP
  have hm2 : 2 ≤ C.m := C.hm2
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX C.X_G P).symm
  have hwalk : ∀ (L : List β) (hL : L ≠ []), L.IsChain C.G.Adj → (hLnot : ∀ u ∈ L, u ∉ C.X_G) →
      GX.Reachable ⟨L.head hL, hLnot _ (List.head_mem hL)⟩ ⟨L.getLast hL, hLnot _ (List.getLast_mem hL)⟩ := by
    intro L; induction L with
    | nil => intro hL _ _; exact (hL rfl).elim
    | cons a t ihL =>
      intro _ hLch hLnot; cases t with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons b s =>
        have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
        have h1' : GX.Adj ⟨a, hLnot a List.mem_cons_self⟩
            ⟨b, hLnot b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hab
        have h2 := ihL (List.cons_ne_nil b s) hrest (fun u hu => hLnot u (List.mem_cons_of_mem _ hu))
        simpa only [List.head_cons, List.getLast_cons (List.cons_ne_nil b s)] using h1'.reachable.trans h2
  have hkill : ∀ (n : ℕ) (W : List β) (hWne : W ≠ []), W.length = n → W.Nodup → W.IsChain C.G.Adj →
      (∀ q ∈ W, q ∉ C.X_G) → W.head hWne = w →
      (∃ (j : ℕ) (hj : j < Ts.length), 2 ≤ j ∧ W.getLast hWne ∈ Ts[j]'hj) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hWne hWn hWnd hWch hWnotX hWh ⟨j, hj, hj2, hWl⟩
      let Qw := W.dropLast
      let z := W.getLast hWne
      have hWeq : W = Qw ++ [z] := (List.dropLast_append_getLast hWne).symm
      by_cases hhit : ∃ q ∈ Qw, ∃ (s : ℕ) (hs : s < Ts.length), 2 ≤ s ∧ q ∈ Ts[s]'hs
      · obtain ⟨q, hqQw, s, hs, hs2, hqs⟩ := hhit
        obtain ⟨W1, W2, hQweq⟩ := List.append_of_mem hqQw
        let W' := W1 ++ [q]
        have hW'ne : W' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hWsplit : W = W' ++ (W2 ++ [z]) := by simp [hWeq, hQweq, W']
        have hW'len : W'.length < n := by have := congrArg List.length hWsplit; simp [W'] at this ⊢; omega
        have hW'h : W'.head hW'ne = w := by rw [← hWh]; simp only [hWsplit, List.head_append_of_ne_nil hW'ne]
        exact ih W'.length hW'len W' hW'ne rfl
          (List.nodup_append.mp (hWsplit ▸ hWnd)).1 (isChain_of_append_l_bj (hWsplit ▸ hWch))
          (fun u hu => hWnotX u (hWsplit ▸ List.mem_append_left _ hu)) hW'h ⟨s, hs, hs2, by simp [W', hqs]⟩
      · push Not at hhit
        have hreach_w_u : ∀ (q : β), q ∈ W → ∀ hqX : q ∉ C.X_G, GX.Reachable ⟨w, hwX⟩ ⟨q, hqX⟩ := by
          intro q hqW hqX
          obtain ⟨A, B, hWAB⟩ := List.append_of_mem hqW
          let Pq := A ++ [q]
          have hPqne : Pq ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hWAB' : W = Pq ++ B := by rw [hWAB]; simp [Pq]
          have hPqch : Pq.IsChain C.G.Adj := isChain_of_append_l_bj (hWAB' ▸ hWch)
          have hPqnotX : ∀ u ∈ Pq, u ∉ C.X_G := fun u hu => hWnotX u (hWAB' ▸ List.mem_append_left _ hu)
          have h := hwalk Pq hPqne hPqch hPqnotX
          have hs1 : (⟨Pq.head hPqne, hPqnotX _ (List.head_mem hPqne)⟩ : ↥((C.X_G : Set β)ᶜ)) = ⟨w, hwX⟩ :=
            Subtype.ext (by
              have h1' : W.head hWne = Pq.head hPqne := by simp only [hWAB', List.head_append_of_ne_nil hPqne]
              exact h1'.symm.trans hWh)
          have hs2 : (⟨Pq.getLast hPqne, hPqnotX _ (List.getLast_mem hPqne)⟩ : ↥((C.X_G : Set β)ᶜ)) = ⟨q, hqX⟩ :=
            Subtype.ext (by simp [Pq])
          exact hs1 ▸ hs2 ▸ h
        have hreach_r_j : GX.Reachable
            ⟨(Ts[r]'hr).head (C.Ts_ne hP _ (List.getElem_mem hr)),
              splitByX_disjoint_X C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
            ⟨(Ts[j]'hj).head (C.Ts_ne hP _ (List.getElem_mem hj)),
              splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩ := by
          obtain ⟨A, B, hTjeq⟩ := List.append_of_mem hWl
          let Pz := A ++ [z]
          have hPzne : Pz ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hTjeq' : Ts[j]'hj = Pz ++ B := by rw [hTjeq]; simp [Pz, z]
          have hPzch : Pz.IsChain C.G.Adj := isChain_of_append_l_bj (hTjeq' ▸ C.Ts_chain hP hj)
          have hPznotX : ∀ u ∈ Pz, u ∉ C.X_G := fun u hu =>
            splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) u (hTjeq' ▸ List.mem_append_left _ hu)
          have h := hwalk Pz hPzne hPzch hPznotX
          have hs1 : (⟨Pz.head hPzne, hPznotX _ (List.head_mem hPzne)⟩ : ↥((C.X_G : Set β)ᶜ)) =
              ⟨(Ts[j]'hj).head (C.Ts_ne hP _ (List.getElem_mem hj)),
                splitByX_disjoint_X C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩ :=
            Subtype.ext (by simp only [hTjeq', List.head_append_of_ne_nil hPzne])
          have hs2 : (⟨Pz.getLast hPzne, hPznotX _ (List.getLast_mem hPzne)⟩ : ↥((C.X_G : Set β)ᶜ)) =
              ⟨z, hWnotX z (List.getLast_mem hWne)⟩ := Subtype.ext (by simp [Pz])
          exact (hreach.trans (hreach_w_u z (List.getLast_mem hWne) _)).trans (hs1 ▸ hs2 ▸ h).symm
        have hQw_nd : Qw.Nodup := (List.nodup_append.mp (hWeq ▸ hWnd)).1
        have hQw_ext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ C.r₀ ∧ q ∉ Qint := fun q hq => by
          have hqW : q ∈ W := hWeq ▸ List.mem_append_left _ hq
          have hqX : q ∉ C.X_G := hWnotX q hqW
          have hrq := hreach.trans (hreach_w_u q hqW hqX)
          refine ⟨fun hqP => ?_, fun hqr => ?_, fun hqQ => ?_⟩
          · rcases (mem_interleave hlen q).mp (hPeq ▸ hqP) with ⟨T, hT, hqT⟩ | hqxs
            · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hT
              by_cases hs2 : 2 ≤ s
              · exact hhit q hq s hs hs2 hqT
              · have hu01 : q ∈ Ts[0]'h0 ∨ q ∈ Ts[1]'h1 := by
                  by_cases hs0 : s = 0
                  · subst hs0; exact Or.inl hqT
                  · have hs1 : s = 1 := by omega
                    subst hs1; exact Or.inr hqT
                exact hno_cross q hu01 hqX hrq
            · exact hqX ((C.xs_mem hP q).mp hqxs)
          · subst hqr
            have hz_ner : z ≠ C.r₀ := C.Ts_not_r₀ hP (List.getElem_mem hj) hWl
            obtain ⟨A, B, hWAB⟩ := List.append_of_mem hqW
            have hBne : B ≠ [] := fun h0' => hz_ner (by simp [z, hWAB, h0'])
            have hrB : C.G.Adj C.r₀ (B.head hBne) :=
              (ak3_isChain_cons_head_tail hBne (isChain_of_append_r_bj (hWAB ▸ hWch))).1
            exact hWnotX (B.head hBne) (hWAB ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hBne)))
              ((C.hr₀_adj _).mp hrB)
          · obtain ⟨hqX', ha0q⟩ := hQreach q hqQ
            exact hno_cross _ (Or.inl (List.getLast_mem _)) _ (hrq.trans ha0q.symm)
        have hbr_w : ((xs[0]'(by omega)) :: (Qw ++ [z])).IsChain C.G.Adj := by
          rw [← hWeq]; exact ak3_isChain_cons_of_head hWne (hWh ▸ hx0_w) hWch
        by_cases hjm : j = C.m
        · subst hjm
          exact C.stepD_gen_F8 hP hH1ne hH1ch hH1p hH1l
            (fun u hu v hv huv => hclq_comp C.m hj hm2 hreach_r_j u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
            hWl hQnd hQext hQw_nd hQw_ext hbr hbr_w
        · have hjlt : j < C.m := by omega
          by_cases hzl : z = (Ts[j]'hj).getLast (C.Ts_ne hP _ (List.getElem_mem hj))
          · exact C.stepD_gen_F9 hP hH1ne hH1ch hH1p hH1l hj2 hjlt hQnd hQext hQw_nd hQw_ext hbr (hzl ▸ hbr_w)
          · exact C.stepD_gen_F10 hP hH1ne hH1ch hH1p hH1l hj2 hjlt
              (fun u hu v hv huv => hclq_comp j hj hj2 hreach_r_j u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
              hWl hzl hQnd hQext hQw_nd hQw_ext hbr hbr_w
  obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach.symm
  exact hkill W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq) hWh
    ⟨r, hr, hr2, hWl ▸ List.head_mem _⟩

end PathCore

/-- Helper: from a longest cycle `C = none :: P₀.map some` of `joinK1 G`, no `Nodup` `G`-chain
has length exceeding `P₀.length`. -/
private lemma ak3_noLong_of_max_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    (Q : List α) (hQnd : Q.Nodup) (hQch : Q.IsChain G.Adj) : Q.length ≤ P₀.length := by
  have hP₀_len2 : 2 ≤ P₀.length := by have := hC.1; rw [hCeq] at this; simp at this; omega
  by_cases hQ2 : 2 ≤ Q.length
  · have hQne : Q ≠ [] := by intro h; subst h; simp at hQ2
    let C' : List (Option α) := none :: Q.map some
    have hC'_nd : C'.Nodup := List.nodup_cons.mpr ⟨by simp, hQnd.map (Option.some_injective α)⟩
    have hC'_ch : C'.IsChain (joinK1 G).Adj := by
      have hmap_ch : (Q.map some).IsChain (joinK1 G).Adj :=
        ak3_isChain_map some (fun u v h => (joinK1_adj_some_some G u v).mpr h) hQch
      exact ak3_isChain_cons_of_head (by simp [hQne])
        (by rw [List.head_map]; exact joinK1_adj_none_some G _) hmap_ch
    have hC'_last : (joinK1 G).Adj (C'.getLast (List.cons_ne_nil _ _)) none := by
      rw [List.getLast_cons (by simp [hQne]), List.getLast_map]; exact (joinK1_adj_none_some G _).symm
    have hle := hmax C' ⟨by simp [C']; omega, hC'_nd, hC'_ch, by simpa [C'] using hC'_last⟩
    simp [C', hCeq] at hle; omega
  · omega

open scoped Classical in
/-- **Case C of Theorem C (`|X₁| = k + 1, α(R) = 2`, ALL `k ≥ 2`)**:
If a longest cycle `C = none :: P₀.map some` of `joinK1 G` has a connected component `R` of
`G - V(P₀)` with `|N_G(R)| = k = κ(G)` and `α(R) ≥ 2`, then `False`! -/
theorem alpha_le_kappa_add_three_caseC {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk2 : 2 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k)
    (hαR2 : ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ ¬ G.Adj r₁ r₂) : False := by
  classical
  -- Step 1: `3 ≤ R.card` since `R` is connected and contains non-adjacent `r₁ ≠ r₂`.
  have hRcard3 : 3 ≤ R.card := by
    obtain ⟨r₁, hr₁R, r₂, hr₂R, hr12, hn12⟩ := hαR2
    obtain ⟨Q, hQne, hQnd, hQch, hQR, hQh, hQl⟩ := ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
    have hQlen3 : 3 ≤ Q.length := by
      cases Q with
      | nil => exact (hQne rfl).elim
      | cons a t =>
        cases t with
        | nil => exact (hr12 ((by simpa using hQh : a = r₁).symm.trans (by simpa using hQl))).elim
        | cons b s =>
          cases s with
          | nil =>
            have ha : a = r₁ := by simpa using hQh
            have hb : b = r₂ := by simpa using hQl
            exact (hn12 (ha ▸ hb ▸ (List.isChain_cons_cons.mp hQch).1)).elim
          | cons _ _ => simp
    have hsub : Q.toFinset ⊆ R := fun u hu => hQR u (List.mem_toFinset.mp hu)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hQnd] at hle; omega
  -- Step 2: Contract `R` to `r₀S` in `Gstar` (`ak3_comp_contraction`).
  have hnoLong_G := ak3_noLong_of_max_cycle hC hmax hCeq
  obtain ⟨r₀, hr₀R, Gstar, r₀S, Xstar, Pstar, _, hr₀_notXstar, hXstar_card, hXstar_mem, hXstar_sub,
      hr₀_adj, hGstar_off, _, hPstar_nd, hPstar_ch, hr₀_notPstar, hPstar_map, _, hαstar_r₀,
      hscat, hconn_away, _, hnoLong_star⟩ :=
    ak3_comp_contraction hconn hκ_eq hTree hα hC hmax hCeq hRne hRconn hRdisj hRcomp
  let X_G : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
  have hXstar_k : Xstar.card = k := hXstar_card.trans hXcard
  have hPstar_len2 : 2 ≤ Pstar.length := by
    have h1 := congrArg List.length hPstar_map; simp at h1
    have h2 := hC.1; rw [hCeq] at h2; simp at h2; omega
  let Cstar : PathCore _ := {
    G := Gstar
    r₀ := r₀S
    X_G := Xstar
    m := k
    hm2 := hk2
    hr₀X := hr₀_notXstar
    hXcard := hXstar_k
    hr₀_adj := hr₀_adj
    P₀ := Pstar
    hP₀_nd := hPstar_nd
    hP₀_ch := hPstar_ch
    hP₀_len2 := hPstar_len2
    hr₀_notP₀ := hr₀_notPstar
    hXsub := hXstar_sub
    hnoLong := fun Q hQnd hQch _ => hnoLong_star Q hQnd hQch
  }
  -- Step 3: No-Singleton-Segments (`|R| ≥ 3` + `ak3_exists_two_entry_in_comp`)!
  have hno_sing : ∀ P', Cstar.IsValid P' → ∀ T ∈ splitByX Xstar P', T.length ≠ 1 := by
    intro P' hP' T hT hT1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
    let Ts := splitByX Xstar P'
    let xs := P'.filter (fun u => decide (u ∈ Xstar))
    have hTs_len : Ts.length = k + 1 := Cstar.Ts_len hP'
    have hxs_len : xs.length = k := Cstar.xs_len hP'
    have hlen : Ts.length = xs.length + 1 := splitByX_length Xstar P'
    have hP'_notR : ∀ u ∈ P', u.1 ∉ R := fun u hu huR => by
      have huP₀ : u.1 ∈ P₀ := by
        rw [← hPstar_map]
        exact List.mem_map_of_mem (List.mem_toFinset.mp (hP'.2.2 ▸ List.mem_toFinset.mpr hu))
      exact hRdisj u.1 huR huP₀
    have hP'_len : P'.length = P₀.length := by
      have h1 : P'.length = Pstar.length := Cstar.valid_len hP'
      have h2 := congrArg List.length hPstar_map; simp at h2; omega
    have hlift_ch : ∀ L : List _, (∀ u ∈ L, u ∈ P') → L.IsChain Gstar.Adj → (L.map Subtype.val).IsChain G.Adj := by
      intro L hLP hLch
      have hLne : ∀ u ∈ L, u ≠ r₀S := fun u hu h => by
        have hru : r₀S ∈ P' := h ▸ hLP u hu
        exact Cstar.valid_r₀_not_mem hP' hru
      have haux : ∀ M : List _, (∀ u ∈ M, u ≠ r₀S) → M.IsChain Gstar.Adj → (M.map Subtype.val).IsChain G.Adj := by
        intro M; induction M with
        | nil => intro _ _; exact List.isChain_nil
        | cons a t ih =>
          intro hne hch; cases t with
          | nil => exact List.isChain_singleton _
          | cons b s =>
            have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
            exact List.isChain_cons_cons.mpr ⟨(hGstar_off a b (hne a List.mem_cons_self)
              (hne b (List.mem_cons_of_mem _ List.mem_cons_self))).mp hab,
              ih (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hrest⟩
      exact haux L hLne hLch
    -- Case `i = 0` or `i = k`: attach a 2-vertex path `[r₂, r₁]` in `R` to `xs[0]` (or reversed `xs[k-1]`)!
    have hcase_front : ∀ (Q : List _) (hQ : Cstar.IsValid Q),
        ((splitByX Xstar Q)[0]'(by rw [Cstar.Ts_len hQ]; omega)).length = 1 → False := by
      intro Q hQ hQ0_1
      let TsQ := splitByX Xstar Q
      let xsQ := Q.filter (fun u => decide (u ∈ Xstar))
      have hxsQ_len : xsQ.length = k := Cstar.xs_len hQ
      have hxsQ_pos : 0 < xsQ.length := by omega
      have hlenQ : TsQ.length = xsQ.length + 1 := splitByX_length Xstar Q
      let R_Q := interleave (TsQ.drop 1) (xsQ.drop 1)
      obtain ⟨_, _, hQsp, _, _, _, _, hL0, _⟩ := ak3_split_one hlenQ (Cstar.Ts_ne hQ) hxsQ_pos
      have hQeq : Q = TsQ[0]'(by rw [Cstar.Ts_len hQ]; omega) ++ xsQ[0]'hxsQ_pos :: R_Q :=
        (interleave_splitByX Xstar Q).symm.trans (by simpa only [R_Q, hL0 rfl] using hQsp)
      have hx0_X : (xsQ[0]'hxsQ_pos).1 ∈ X_G := (hXstar_mem _).mp ((Cstar.xs_mem hQ _).mp (List.getElem_mem _))
      obtain ⟨r₁, hr₁R, hx0r₁⟩ := (Finset.mem_filter.mp hx0_X).2
      have hR_er : (R.erase r₁).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hr₁R]; omega
      obtain ⟨r', hr'er⟩ := hR_er
      obtain ⟨W, hWne, _, hWch, hWsub, hWh, hWl⟩ :=
        ak3_exists_chain_in_connected_set hRconn hr₁R (Finset.mem_of_mem_erase hr'er)
      obtain ⟨r₂, hr₂R, hr12, hr1r2⟩ : ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ G.Adj r₁ r₂ := by
        cases W with
        | nil => exact (hWne rfl).elim
        | cons a t =>
          cases t with
          | nil =>
            exact ((Finset.mem_erase.mp hr'er).1 ((by simpa using hWl : a = r').symm.trans (by simpa using hWh))).elim
          | cons b s =>
            have ha : a = r₁ := by simpa using hWh
            have hab : G.Adj r₁ b := ha ▸ (List.isChain_cons_cons.mp hWch).1
            exact ⟨b, hWsub b (List.mem_cons_of_mem _ List.mem_cons_self), hab.ne, hab⟩
      let S_Q := xsQ[0]'hxsQ_pos :: R_Q
      have hSQ_nd : S_Q.Nodup := (List.nodup_append.mp (hQeq ▸ hQ.1)).2.1
      have hSQ_ch : S_Q.IsChain Gstar.Adj := isChain_of_append_r_bj (hQeq ▸ hQ.2.1)
      have hSQ_sub : ∀ u ∈ S_Q, u ∈ P' := fun u hu =>
        (Cstar.valid_mem_iff hP' hQ u).mpr (hQeq ▸ List.mem_append_right _ hu)
      let QG := [r₂, r₁] ++ S_Q.map Subtype.val
      have hQGnd : QG.Nodup := List.nodup_append.mpr ⟨ak3_nodup_two hr12.symm, hSQ_nd.map Subtype.val_injective,
        fun a ha b hb h => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
          have haR : a ∈ R := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption
          exact hP'_notR u (hSQ_sub u hu) (h ▸ haR)⟩
      have hQGch : QG.IsChain G.Adj := isChain_append_adj_of
        (List.isChain_cons_cons.mpr ⟨hr1r2.symm, List.isChain_singleton _⟩)
        (hlift_ch S_Q hSQ_sub hSQ_ch) (fun _ _ => by simp [S_Q]; exact hx0r₁.symm)
      have hle := hnoLong_G QG hQGnd hQGch
      have hQlen : Q.length = Pstar.length := Cstar.valid_len hQ
      have hQsp_len := congrArg List.length hQeq
      have hQ0_1' : (TsQ[0]'(by rw [Cstar.Ts_len hQ]; omega)).length = 1 := hQ0_1
      simp only [QG, S_Q, List.length_append, List.length_map, List.length_cons, List.length_nil] at hle hQsp_len
      have hPstar_l : Pstar.length = P₀.length := by have := congrArg List.length hPstar_map; simpa using this
      omega
    by_cases hi0 : i = 0
    · subst hi0; exact hcase_front P' hP' hT1
    · by_cases hik : i = k
      · have hPrev := Cstar.reverse_valid hP'
        have ⟨hrev_Ts, _⟩ := Cstar.splitByX_reverse hP'
        have h0r : (splitByX Xstar P'.reverse)[0]'(by rw [Cstar.Ts_len hPrev]; omega) = (Ts[i]'hi).reverse := by
          have hTs_len' : (splitByX Cstar.X_G P').length = k + 1 := Cstar.Ts_len hP'
          change splitByX Xstar P'.reverse = _ at hrev_Ts
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2
          omega
        exact hcase_front P'.reverse hPrev (by rw [h0r, List.length_reverse]; exact hT1)
      · -- Middle singleton `1 ≤ i < k`: use `ak3_exists_two_entry_in_comp` to replace `[w]` by `M_R` (`|M_R| ≥ 2`)!
        have hi_lt : i < k + 1 := by change i < Ts.length at hi; omega
        have hi1 : 1 ≤ i := by omega
        have hiklt : i < k := by omega
        obtain ⟨L_s, M_s, R_s, _, _, _, hPsp, _, _, _, _, _, _, _, hMeq, _⟩ :=
          ak3_split_two hlen (Cstar.Ts_ne hP') (a := i - 1) (b := i) (by omega) (by omega)
        have hMeq' : M_s = Ts[i]'hi := by simpa [Nat.sub_add_cancel hi1] using hMeq (by omega)
        have hPeq : P' = (L_s ++ [xs[i - 1]'(by omega)]) ++ Ts[i]'hi ++ (xs[i]'(by omega) :: R_s) := by
          have h1 : P' = interleave Ts xs := (interleave_splitByX Xstar P').symm
          conv_lhs => rw [h1]
          rw [hPsp, hMeq']; simp [List.append_assoc]
        let A_s := L_s ++ [xs[i - 1]'(by omega)]
        let B_s := xs[i]'(by omega) :: R_s
        have hPeq' : P' = A_s ++ Ts[i]'hi ++ B_s := hPeq
        have hxa_X : (xs[i - 1]'(by omega)).1 ∈ X_G := (hXstar_mem _).mp ((Cstar.xs_mem hP' _).mp (List.getElem_mem _))
        have hxb_X : (xs[i]'(by omega)).1 ∈ X_G := (hXstar_mem _).mp ((Cstar.xs_mem hP' _).mp (List.getElem_mem _))
        have hxab : (xs[i - 1]'(by omega)).1 ≠ (xs[i]'(by omega)).1 := fun h => by
          have heq : xs[i - 1]'(by omega) = xs[i]'(by omega) := Subtype.ext h
          have := (List.Nodup.getElem_inj_iff (Cstar.xs_nodup hP')).mp heq; omega
        have hRX_disj : Disjoint R X_G := Finset.disjoint_left.mpr fun r hr hx =>
          hRdisj r hr (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
        have hNR : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ X_G := fun r hr w hrw => by
          rcases hRcomp r hr w hrw with hwR | hwP₀
          · exact Or.inl hwR
          · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwP₀, r, hr, hrw.symm⟩)
        obtain ⟨r₁, hr₁R, r₂, hr₂R, hr12, hxar₁, hxbr₂⟩ := ak3_exists_two_entry_in_comp (k := k)
          (le_of_eq hκ_eq.symm) (by omega : 2 ≤ R.card) hRX_disj hXcard hNR hxa_X hxb_X hxab
          (Finset.mem_filter.mp hxa_X).2 (Finset.mem_filter.mp hxb_X).2
        obtain ⟨M_R, hMR_ne, hMR_nd, hMR_ch, hMR_sub, hMR_h, hMR_l⟩ :=
          ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
        have hMR_len2 : 2 ≤ M_R.length := by
          cases M_R with
          | nil => exact (hMR_ne rfl).elim
          | cons a t =>
            cases t with
            | nil => exact (hr12 ((by simpa using hMR_h : a = r₁).symm.trans (by simpa using hMR_l))).elim
            | cons _ _ => simp
        have hPnd1 := List.nodup_append.mp (hPeq' ▸ hP'.1)
        have hPnd2 := List.nodup_append.mp hPnd1.1
        have hA_sub : ∀ u ∈ A_s, u ∈ P' := fun u hu => hPeq' ▸ List.mem_append_left _ (List.mem_append_left _ hu)
        have hB_sub : ∀ u ∈ B_s, u ∈ P' := fun u hu => hPeq' ▸ List.mem_append_right _ hu
        have hA_ch : A_s.IsChain Gstar.Adj := isChain_of_append_l_bj (isChain_of_append_l_bj (hPeq' ▸ hP'.2.1))
        have hB_ch : B_s.IsChain Gstar.Adj := isChain_of_append_r_bj (hPeq' ▸ hP'.2.1)
        let QG := A_s.map Subtype.val ++ M_R ++ B_s.map Subtype.val
        have hQGnd : QG.Nodup := ak3_nodup_append_three
          (hPnd2.1.map Subtype.val_injective) hMR_nd (hPnd1.2.1.map Subtype.val_injective)
          (fun x hx hm => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hP'_notR u (hA_sub u hu) (hMR_sub u.1 hm))
          (fun x hx hy => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hy
            exact hPnd1.2.2 u (List.mem_append_left _ hu) v hv (Subtype.ext hvu.symm))
          (fun x hm hx => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hP'_notR u (hB_sub u hu) (hMR_sub u.1 hm))
        have hQGch : QG.IsChain G.Adj := by
          refine isChain_append_adj_of (isChain_append_adj_of (hlift_ch A_s hA_sub hA_ch) hMR_ch ?_)
            (hlift_ch B_s hB_sub hB_ch) ?_
          · intro _ _
            have hl : (A_s.map Subtype.val).getLast (by simp [A_s]) = (xs[i - 1]'(by omega)).1 := by simp [A_s]
            rw [hl, hMR_h]; exact hxar₁
          · intro _ _
            rw [List.getLast_append_of_ne_nil _ hMR_ne, hMR_l]
            have hh : (B_s.map Subtype.val).head (by simp [B_s]) = (xs[i]'(by omega)).1 := by simp [B_s]
            rw [hh]; exact hxbr₂.symm
        have hle := hnoLong_G QG hQGnd hQGch
        have hP'_sp_len := congrArg List.length hPeq'
        have hT1' : (Ts[i]'hi).length = 1 := hT1
        simp only [QG, List.length_append, List.length_map] at hle hP'_sp_len
        omega
  -- Step 4: Apply `Cstar.tight_alpha_false`!
  have hα_r₀' : ∀ I : Finset _, Cstar.r₀ ∈ I → Disjoint I Cstar.X_G →
      Cstar.G.IsIndepSet (I : Set _) → I.card ≤ Cstar.m + 2 := by
    intro I hr₀I _ hI
    have := hαstar_r₀ hαR2 I hr₀I hI; change I.card ≤ k + 2; omega
  exact Cstar.tight_alpha_false hα_r₀' (by simpa [Cstar, hXstar_k] using hscat Xstar hr₀_notXstar) hconn_away
    (fun P' hP' T hT hT1 => (hno_sing P' hP' T hT hT1).elim)

/-! ### Section 3: Unified Case A & Subcase B1(b) Engine (`CaseACore`, `|X_G| = k + 1, u ≤ k`) -/

/-- Unified core for **Case A** (`y_exc = none`) and **Subcase B1(b) `u ≤ k`** (`y_exc = some y₁`,
on virtual graph `G_virt`). Encapsulates `m = k + 1 ≥ 5`, `α(G - X_G) ≤ m + 2`, `c(G - X_G) ≤ k`,
and `k`-boundary connectivity for every subset of `G - X_G` avoiding `{r₀}` and `y_exc`. -/
private structure CaseACore (β : Type*) [Fintype β] [DecidableEq β] where
  C : PathCore β
  k : ℕ
  hk4 : 4 ≤ k
  hm_eq : C.m = k + 1
  hα_offX : ∀ I : Finset β, Disjoint I C.X_G → C.G.IsIndepSet (I : Set β) → I.card ≤ C.m + 2
  hu_le_k : Nat.card (C.G.induce ((C.X_G : Set β)ᶜ)).ConnectedComponent ≤ k
  y_exc : Option β
  hy_exc_spec : ∀ y, y_exc = some y →
    y ∈ C.P₀ ∧ y ∉ C.X_G ∧ y ≠ C.r₀ ∧ ∀ w, C.G.Adj y w → w ∈ C.X_G
  hnbhd_nonexc : ∀ (A S : Finset β), A.Nonempty → Disjoint A C.X_G →
    C.r₀ ∉ A → C.r₀ ∉ S → (∀ y, y_exc = some y → y ∉ A) → Disjoint A S →
    (∀ a ∈ A, ∀ u, C.G.Adj a u → u ∈ A ∨ u ∈ S) → k ≤ S.card

namespace CaseACore

variable {β : Type*} [Fintype β] [DecidableEq β]

private lemma hα_r₀ (A : CaseACore β) :
    ∀ I : Finset β, A.C.r₀ ∈ I → Disjoint I A.C.X_G → A.C.G.IsIndepSet (I : Set β) → I.card ≤ A.C.m + 2 :=
  fun I _ hdisj hind => A.hα_offX I hdisj hind

private lemma hm5 (A : CaseACore β) : 5 ≤ A.C.m := by have := A.hk4; have := A.hm_eq; omega

/-- Every non-`{r₀}`, non-`{y_exc}` component of `G - X_G` misses at most ONE vertex of `X_G`. -/
private lemma comp_misses_at_most_one_X (A : CaseACore β)
    {u : β} (huX : u ∉ A.C.X_G) (hur : u ≠ A.C.r₀) (huy : ∀ y, A.y_exc = some y → u ≠ y)
    {x₁ x₂ : β} (hx₁ : x₁ ∈ A.C.X_G) (hx₂ : x₂ ∈ A.C.X_G) (hx12 : x₁ ≠ x₂)
    (hmiss₁ : ∀ w (hwX : w ∉ A.C.X_G),
      (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable ⟨u, huX⟩ ⟨w, hwX⟩ → ¬ A.C.G.Adj x₁ w)
    (hmiss₂ : ∀ w (hwX : w ∉ A.C.X_G),
      (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable ⟨u, huX⟩ ⟨w, hwX⟩ → ¬ A.C.G.Adj x₂ w) : False := by
  classical
  let GX := A.C.G.induce ((A.C.X_G : Set β)ᶜ)
  let D : Finset β := Finset.univ.filter (fun w => ∃ hwX : w ∉ A.C.X_G, GX.Reachable ⟨u, huX⟩ ⟨w, hwX⟩)
  have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX, SimpleGraph.Reachable.refl _⟩
  have hdisjDX : Disjoint D A.C.X_G := Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2.1
  have hr₀D : A.C.r₀ ∉ D := fun hm => by
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hr.symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil => exact hur ((by simpa using hWl : a = u).symm.trans (by simpa using hWh))
      | cons b s =>
        have hab : A.C.G.Adj A.C.r₀ b := (by simpa using hWh : a = A.C.r₀) ▸ (List.isChain_cons_cons.mp hWch).1
        exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G) ((A.C.hr₀_adj b).mp hab)
  have hyD : ∀ y, A.y_exc = some y → y ∉ D := fun y hy hm => by
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hr.symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil => exact huy y hy ((by simpa using hWl : a = u).symm.trans (by simpa using hWh))
      | cons b s =>
        have hab : A.C.G.Adj y b := (by simpa using hWh : a = y) ▸ (List.isChain_cons_cons.mp hWch).1
        exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G)
          ((A.hy_exc_spec y hy).2.2.2 b hab)
  let S : Finset β := (A.C.X_G.erase x₁).erase x₂
  have hr₀S : A.C.r₀ ∉ S := fun h => A.C.hr₀X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hdisjDS : Disjoint D S := Finset.disjoint_of_subset_right
    (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hdisjDX
  have hsep : ∀ a ∈ D, ∀ v, A.C.G.Adj a v → v ∈ D ∨ v ∈ S := fun a haD v hav => by
    obtain ⟨_, haX, hru_a⟩ := Finset.mem_filter.mp haD
    by_cases hvX : v ∈ A.C.X_G
    · refine Or.inr (Finset.mem_erase.mpr ⟨fun hv2 => hmiss₂ a haX hru_a (hv2 ▸ hav.symm),
        Finset.mem_erase.mpr ⟨fun hv1 => hmiss₁ a haX hru_a (hv1 ▸ hav.symm), hvX⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hru_a.trans (SimpleGraph.Adj.reachable (G := GX) hav)⟩)
  have hge := A.hnbhd_nonexc D S ⟨u, huD⟩ hdisjDX hr₀D hr₀S hyD hdisjDS hsep
  have hx2_in : x₂ ∈ A.C.X_G.erase x₁ := Finset.mem_erase.mpr ⟨hx12.symm, hx₂⟩
  have hScard : S.card = A.k - 1 := by
    rw [Finset.card_erase_of_mem hx2_in, Finset.card_erase_of_mem hx₁, A.C.hXcard, A.hm_eq]; omega
  have := A.hk4; rw [hScard] at hge; omega

/-- Any segment of length `≥ 2` in a valid `P` automatically avoids `y_exc` (since `y_exc` is
isolated in `G - X_G`). -/
private lemma seg_len2_avoids_y_exc (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi : i < (splitByX A.C.X_G P).length)
    (hlen2 : 2 ≤ ((splitByX A.C.X_G P)[i]'hi).length) :
    ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P)[i]'hi := by
  intro y hy hyT
  obtain ⟨L, R, hTeq⟩ := List.append_of_mem hyT
  have hch := A.C.Ts_chain hP hi
  cases L with
  | nil =>
    cases R with
    | nil => rw [hTeq] at hlen2; simp at hlen2
    | cons b s =>
      have hyb : A.C.G.Adj y b := (List.isChain_cons_cons.mp (hTeq ▸ hch)).1
      have hbX := (A.hy_exc_spec y hy).2.2.2 b hyb
      exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hi) b (hTeq ▸ List.mem_cons_of_mem _ List.mem_cons_self) hbX
  | cons a t =>
    have hay : A.C.G.Adj ((a :: t).getLast (List.cons_ne_nil _ _)) y :=
      adj_across_append_bj (hTeq ▸ hch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    have haX := (A.hy_exc_spec y hy).2.2.2 _ hay.symm
    exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hi) _ (hTeq ▸ List.mem_append_left _ (List.getLast_mem _)) haX

open scoped Classical in
/-- For any valid `P` with `2 ≤ Ts[0].length`, its interior `Ts[0] \ {b_0}` sees at least
`C.m - 2 = k - 1` vertices of `X_G`. -/
private lemma front_Xin_card_ge (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hlen2 : 2 ≤ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).length) :
    let T0 := (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)
    let b0 := T0.getLast (A.C.Ts_ne hP _ (List.getElem_mem _))
    A.C.m - 2 ≤ (A.C.X_G.filter (fun x => ∃ z ∈ T0, z ≠ b0 ∧ A.C.G.Adj z x)).card := by
  intro T0 b0
  have h0 : 0 < (splitByX A.C.X_G P).length := by rw [A.C.Ts_len hP]; omega
  let D : Finset β := T0.toFinset.erase b0
  have hDne : D.Nonempty := ⟨T0.head (A.C.Ts_ne hP _ (List.getElem_mem h0)),
    Finset.mem_erase.mpr ⟨ak3_head_ne_getLast _ (A.C.Ts_nodup hP h0) hlen2, List.mem_toFinset.mpr (List.head_mem _)⟩⟩
  let Xin : Finset β := A.C.X_G.filter (fun x => ∃ z ∈ T0, z ≠ b0 ∧ A.C.G.Adj z x)
  let S : Finset β := insert b0 Xin
  have hdisjDX : Disjoint D A.C.X_G := Finset.disjoint_left.mpr fun z hz =>
    splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) z (List.mem_toFinset.mp (Finset.mem_of_mem_erase hz))
  have hr₀D : A.C.r₀ ∉ D := fun h =>
    A.C.Ts_not_r₀ hP (List.getElem_mem h0) (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)) rfl
  have hr₀S : A.C.r₀ ∉ S := by
    simp only [S, Finset.mem_insert, not_or]
    exact ⟨(A.C.Ts_not_r₀ hP (List.getElem_mem h0) (List.getLast_mem _)).symm,
      fun h => A.C.hr₀X (Finset.mem_filter.mp h).1⟩
  have hyD : ∀ y, A.y_exc = some y → y ∉ D := fun y hy h =>
    A.seg_len2_avoids_y_exc hP h0 hlen2 y hy (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))
  have hdisjDS : Disjoint D S := Finset.disjoint_left.mpr fun z hzD hzS => by
    rcases Finset.mem_insert.mp hzS with rfl | hzX
    · exact (Finset.mem_erase.mp hzD).1 rfl
    · exact Finset.disjoint_left.mp hdisjDX hzD (Finset.mem_filter.mp hzX).1
  have hsep : ∀ a ∈ D, ∀ u, A.C.G.Adj a u → u ∈ D ∨ u ∈ S := fun a haD u hau => by
    have ha0 : a ∈ T0 := List.mem_toFinset.mp (Finset.mem_of_mem_erase haD)
    have hane : a ≠ b0 := (Finset.mem_erase.mp haD).1
    rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP ha0 hane hau with hu0 | huX
    · by_cases hub : u = b0
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl hub))
      · exact Or.inl (Finset.mem_erase.mpr ⟨hub, List.mem_toFinset.mpr hu0⟩)
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huX, a, ha0, hane, hau⟩))
  have hge := A.hnbhd_nonexc D S hDne hdisjDX hr₀D hr₀S hyD hdisjDS hsep
  have hSle : S.card ≤ Xin.card + 1 := Finset.card_insert_le _ _
  have := A.hm_eq; change A.C.m - 2 ≤ Xin.card; omega

/-- If `Ts[0]` is coupled in valid `P`, then `2 ≤ Ts[0].length`, `xs[0] ∉ Xin(Ts[0])`, and
`Xin(Ts[0])` misses AT MOST ONE separator `xs[q]` (`1 ≤ q < C.m`)! -/
private lemma coupled_Xin_miss_at_most_one (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hcoupled : ∃ u ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
      ∃ w, w ∉ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega) ∧ w ∉ A.C.X_G ∧ A.C.G.Adj u w) :
    2 ≤ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).length ∧
    (∀ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
      z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) →
      ¬ A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP]; have := A.hm5; omega))) ∧
    (∀ (i₁ i₂ : ℕ), 1 ≤ i₁ → 1 ≤ i₂ → ∀ (hi1lt : i₁ < (P.filter (fun u => decide (u ∈ A.C.X_G))).length)
      (hi2lt : i₂ < (P.filter (fun u => decide (u ∈ A.C.X_G))).length), i₁ ≠ i₂ →
      (∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁]'hi1lt)) ∨
      (∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'hi2lt))) := by
  classical
  let Ts := splitByX A.C.X_G P
  let xs := P.filter (fun u => decide (u ∈ A.C.X_G))
  have h0 : 0 < Ts.length := by rw [A.C.Ts_len hP]; omega
  have hxs_len : xs.length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have hT0ne : Ts[0]'h0 ≠ [] := A.C.Ts_ne hP _ (List.getElem_mem h0)
  obtain ⟨u, hu0, w, hw0, hwX, huw⟩ := hcoupled
  have hlen2 : 2 ≤ (Ts[0]'h0).length := by
    by_contra hlt
    have h1 : (Ts[0]'h0).length = 1 := by have := List.length_pos_of_ne_nil hT0ne; omega
    rcases List.exists_cons_of_ne_nil hT0ne with ⟨a, t, hat⟩
    cases t with
    | nil =>
      have hua : u = a := by rw [hat] at hu0; exact List.mem_singleton.mp hu0
      have hha : (Ts[0]'h0).head hT0ne = a := by simpa only [hat] using List.head_cons (a := a) (l := [])
      rcases A.C.head0_isolated_of_alpha A.hα_r₀ hP (hha.symm ▸ hua ▸ huw) with h1' | h2'
      · exact hw0 h1'
      · exact hwX h2'
    | cons _ _ => rw [hat] at h1; simp at h1
  let b0 := (Ts[0]'h0).getLast hT0ne
  have hub0 : u = b0 := by
    by_contra hne
    rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP hu0 hne huw with h1' | h2'
    · exact hw0 h1'
    · exact hwX h2'
  subst hub0
  have hx0_miss : ∀ z ∈ Ts[0]'h0, z ≠ b0 → ¬ A.C.G.Adj z (xs[0]'(by omega)) := by
    intro z hz hzne hzx0
    obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, _⟩ :=
      A.C.reorder_front_clique hP (A.C.front_clique_of_alpha A.hα_r₀ hP) hz hzne
    have h01 : 0 < (splitByX A.C.X_G P1).length := by rw [A.C.Ts_len hP1]; omega
    have hT1_0 : (splitByX A.C.X_G P1)[0]'h01 = H0 := by simp [hTs1]
    have hxs1_0 : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP1]; omega) =
        xs[0]'(by omega) := by simp [xs, hxs1]
    have hhead_adj : A.C.G.Adj (((splitByX A.C.X_G P1)[0]'h01).head (A.C.Ts_ne hP1 _ (List.getElem_mem h01)))
        ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP1]; omega)) := by
      have hh : ((splitByX A.C.X_G P1)[0]'h01).head (A.C.Ts_ne hP1 _ (List.getElem_mem h01)) = z := by
        simpa only [hT1_0] using hH0h
      rw [hh, hxs1_0]; exact hzx0
    set P2 := interleave (((splitByX A.C.X_G P1)[0]'h01).reverse :: (splitByX A.C.X_G P1).tail)
      (P1.filter (fun u => decide (u ∈ A.C.X_G)))
    have ⟨hP2, hTs2, _⟩ := A.C.rotate_at_x0 hP1 hhead_adj
    change A.C.IsValid P2 at hP2
    change splitByX A.C.X_G P2 = _ at hTs2
    have h02 : 0 < (splitByX A.C.X_G P2).length := by rw [A.C.Ts_len hP2]; omega
    have hT2_0 : (splitByX A.C.X_G P2)[0]'h02 = H0.reverse := by simp [hTs2, hT1_0]
    have hb0_in : b0 ∈ (splitByX A.C.X_G P2)[0]'h02 := by
      rw [hT2_0, List.mem_reverse]; exact (hH0mem b0).mpr (List.getLast_mem _)
    have hb0_ne : b0 ≠ ((splitByX A.C.X_G P2)[0]'h02).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem h02)) := by
      simp only [hT2_0, List.getLast_reverse, hH0h]; exact hzne.symm
    rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP2 hb0_in hb0_ne huw with hw2 | hwX'
    · rw [hT2_0, List.mem_reverse] at hw2; exact hw0 ((hH0mem w).mp hw2)
    · exact hwX hwX'
  refine ⟨hlen2, hx0_miss, fun i₁ i₂ hi1 hi2 hi1lt hi2lt hne => ?_⟩
  by_contra hboth; push Not at hboth
  obtain ⟨hmiss1, hmiss2⟩ := hboth
  let Xin := A.C.X_G.filter (fun x => ∃ z ∈ Ts[0]'h0, z ≠ b0 ∧ A.C.G.Adj z x)
  have hge := A.front_Xin_card_ge hP hlen2
  have hsub : Xin ⊆ ((A.C.X_G.erase (xs[0]'(by omega))).erase (xs[i₁]'hi1lt)).erase (xs[i₂]'hi2lt) := by
    intro x hx
    obtain ⟨hxX, z, hz, hzne, hzx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨fun h => hmiss2 z hz hzne (h ▸ hzx),
      Finset.mem_erase.mpr ⟨fun h => hmiss1 z hz hzne (h ▸ hzx),
        Finset.mem_erase.mpr ⟨fun h => hx0_miss z hz hzne (h ▸ hzx), hxX⟩⟩⟩
  have hnd := A.C.xs_nodup hP
  have hx0X : xs[0]'(by omega) ∈ A.C.X_G := (A.C.xs_mem hP _).mp (List.getElem_mem _)
  have hx1X : xs[i₁]'hi1lt ∈ A.C.X_G := (A.C.xs_mem hP _).mp (List.getElem_mem _)
  have hx2X : xs[i₂]'hi2lt ∈ A.C.X_G := (A.C.xs_mem hP _).mp (List.getElem_mem _)
  have h10 : xs[i₁]'hi1lt ≠ xs[0]'(by omega) := fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have h20 : xs[i₂]'hi2lt ≠ xs[0]'(by omega) := fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have h21 : xs[i₂]'hi2lt ≠ xs[i₁]'hi1lt := fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, hx2X⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, hx1X⟩),
    Finset.card_erase_of_mem hx0X, A.C.hXcard] at hle
  change A.C.m - 2 ≤ Xin.card at hge; omega

/-- If `xs[r] ∈ Xin(Ts[0])` (`1 ≤ r < C.m`), then rotating `P` at `xs[r]` brings `Ts[r].reverse`
to index `0`, so `Ts[r]` is a clique! -/
private lemma clique_of_mem_Xin (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length)
    {z : β} (hz : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzne : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxr : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr)) :
    ∀ u ∈ (splitByX A.C.X_G P)[r]'(by rw [A.C.Ts_len hP, A.C.xs_len hP] at *; omega),
      ∀ v ∈ (splitByX A.C.X_G P)[r]'(by rw [A.C.Ts_len hP, A.C.xs_len hP] at *; omega),
        u ≠ v → A.C.G.Adj u v := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  obtain ⟨P1, H0, _, hP1, hTs1, hxs1, _, hH0h, _⟩ :=
    A.C.reorder_front_clique hP (A.C.front_clique_of_alpha A.hα_r₀ hP) hz hzne
  have hTs1_len : (splitByX A.C.X_G P1).length = A.C.m + 1 := A.C.Ts_len hP1
  have hxs1_len : (P1.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP1
  have hTs1_0 : (splitByX A.C.X_G P1)[0]'(by omega) = H0 := by simp [hTs1]
  have hTs1_r : (splitByX A.C.X_G P1)[r]'(by omega) = (splitByX A.C.X_G P)[r]'(by omega) := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]
  have hxs1_r : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega) =
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr := by simp [hxs1]
  have hadj1 : A.C.G.Adj (((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)))
      ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega)) := by
    have hh : ((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)) = z := by
      simpa only [hTs1_0] using hH0h
    rw [hh, hxs1_r]; exact hzxr
  set P2 := interleave
    (((splitByX A.C.X_G P1).take (r + 1)).reverse.map List.reverse ++ (splitByX A.C.X_G P1).drop (r + 1))
    (((P1.filter (fun u => decide (u ∈ A.C.X_G))).take r).reverse ++
      (P1.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega) ::
      (P1.filter (fun u => decide (u ∈ A.C.X_G))).drop (r + 1))
  obtain ⟨hP2, hTs2, _⟩ := A.C.rotate_at_x hP1 hr1 (by omega) hadj1
  change A.C.IsValid P2 at hP2
  change splitByX A.C.X_G P2 = _ at hTs2
  have h0_2 : (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega) =
      ((splitByX A.C.X_G P)[r]'(by omega)).reverse := by
    have htake : ((splitByX A.C.X_G P1).take (r + 1)).length = r + 1 := by simp [hTs1_len]; omega
    have hlen_l : 0 < (((splitByX A.C.X_G P1).take (r + 1)).reverse.map List.reverse).length := by
      rw [List.length_map, List.length_reverse, htake]; omega
    have hstep : (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega) =
        (((splitByX A.C.X_G P1).take (r + 1)).reverse.map List.reverse)[0]'hlen_l := by
      simp only [hTs2]; exact List.getElem_append_left hlen_l
    rw [hstep, List.getElem_map, List.getElem_reverse, List.getElem_take]
    have hidx : ((splitByX A.C.X_G P1).take (r + 1)).length - 1 - 0 = r := by omega
    simp only [hidx]; exact congrArg List.reverse hTs1_r
  intro u hu v hv huv
  exact A.C.front_clique_of_alpha A.hα_r₀ hP2 u (by rw [h0_2, List.mem_reverse]; exact hu)
    v (by rw [h0_2, List.mem_reverse]; exact hv) huv

/-- **Step 3c Helper (Formula A3 + `head0` + `last_m`)**: Whenever `xs[r] ∈ Xin(Ts[0])` for ALL
`2 ≤ r < C.m`, ANY Hamiltonian path `H1` of `Ts[1]` has `H1.head` non-adjacent to `Ts[0].head`
AND to `Ts[i₂].getLast` for ALL `2 ≤ i₂ ≤ C.m`! (Notice `H1.getLast` is completely free!) -/
private lemma seg1_path_nonadj_of_all_ge2_Xin (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (r : ℕ), 2 ≤ r → ∀ (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
          (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr))
    {H1 : List β} (hH1ne : H1 ≠ []) (hH1ch : H1.IsChain A.C.G.Adj)
    (hH1p : H1.Perm ((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega))) :
    ¬ A.C.G.Adj (H1.head hH1ne)
      (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _))) ∧
    ∀ (i₂ : ℕ), 2 ≤ i₂ → ∀ (hi2 : i₂ < (splitByX A.C.X_G P).length),
      ¬ A.C.G.Adj (H1.head hH1ne) (((splitByX A.C.X_G P)[i₂]'hi2).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi2))) := by
  let Ts := splitByX A.C.X_G P
  let xs := P.filter (fun u => decide (u ∈ A.C.X_G))
  have hTs_len : Ts.length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : xs.length = A.C.m := A.C.xs_len hP
  have hlen : Ts.length = xs.length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX A.C.X_G P).symm
  have hx0r : A.C.G.Adj (xs[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrx1 : A.C.G.Adj A.C.r₀ (xs[1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  obtain ⟨_, M1, R1, _, _, hR1, hsp01, _, _, _, _, _, hR1l, hL0, hM1, _⟩ :=
    ak3_split_two hlen (A.C.Ts_ne hP) (a := 0) (b := 1) (by omega) (by omega)
  have hP01 : P = (Ts[0]'h0) ++ xs[0] :: ((Ts[1]'h1) ++ xs[1] :: R1) :=
    hPeq.trans (by simpa only [hL0 rfl, hM1 rfl] using hsp01)
  have hT0ch : (Ts[0]'h0).IsChain A.C.G.Adj := isChain_of_append_l_bj (hP01 ▸ hP.2.1)
  have hT0x0 : A.C.G.Adj ((Ts[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0))) (xs[0]'(by omega)) :=
    adj_across_append_bj (hP01 ▸ hP.2.1) (A.C.Ts_ne hP _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have hR1_all : (xs[1] :: R1).IsChain A.C.G.Adj :=
    isChain_of_append_r_bj (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
      (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hP01 ▸ hP.2.1))).2
  have ⟨hx1R1, hR1ch⟩ := ak3_isChain_cons_head_tail hR1 hR1_all
  constructor
  · -- Kill `H1.head ~ Ts[0].head`: `Q := H1.reverse ++ Ts[0] ++ [xs[0], r₀, xs[1]] ++ R1`!
    intro hadj
    let Q := (H1.reverse ++ (Ts[0]'h0)) ++ ([xs[0], A.C.r₀, xs[1]] ++ R1)
    have hperm : Q.Perm (A.C.r₀ :: P) := by
      rw [List.perm_iff_count]; intro u
      conv_rhs => rw [hP01]
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH1p.count_eq]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (H1.reverse ++ (Ts[0]'h0)).IsChain A.C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hH1ch) hT0ch (fun _ _ => by rw [List.getLast_reverse]; exact hadj)
      have h34 : ([xs[0], A.C.r₀, xs[1]] ++ R1).IsChain A.C.G.Adj :=
        isChain_append_adj_of
          (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrx1, List.isChain_singleton _⟩⟩)
          hR1ch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx1R1)
      exact isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (A.C.Ts_ne hP _ (List.getElem_mem h0)),
          List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hT0x0)
    exact A.C.contradict_of_perm0 hP hperm hQch
  · intro i₂ hi2_ge hi2 hadj
    by_cases hi2m : i₂ = A.C.m
    · -- Kill `H1.head ~ Ts[m].getLast`: `Q := Ts[0] ++ [xs[0], r₀, xs[1]] ++ R1 ++ H1`!
      have hR1last : R1.getLast hR1 = (Ts[i₂]'hi2).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi2)) := by
        have : Ts[xs.length]'(by omega) = Ts[i₂]'hi2 := by congr 1; omega
        simpa only [this] using hR1l
      let Q := (Ts[0]'h0) ++ ([xs[0], A.C.r₀, xs[1]] ++ R1) ++ H1
      have hperm : Q.Perm (A.C.r₀ :: P) := by
        rw [List.perm_iff_count]; intro u
        conv_rhs => rw [hP01]
        simp only [Q, List.count_append, List.count_cons, List.count_nil, hH1p.count_eq]; ring
      have hQch : Q.IsChain A.C.G.Adj := by
        have h34 : ([xs[0], A.C.r₀, xs[1]] ++ R1).IsChain A.C.G.Adj :=
          isChain_append_adj_of
            (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrx1, List.isChain_singleton _⟩⟩)
            hR1ch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx1R1)
        have h1234 : ((Ts[0]'h0) ++ ([xs[0], A.C.r₀, xs[1]] ++ R1)).IsChain A.C.G.Adj :=
          isChain_append_adj_of hT0ch h34 (fun _ _ => by
            rw [List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hT0x0)
        exact isChain_append_adj_of h1234 hH1ch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hR1),
            List.getLast_append_of_ne_nil _ hR1, hR1last]; exact hadj.symm)
      exact A.C.contradict_of_perm0 hP hperm hQch
    · -- **Formula A3 (`2 ≤ i₂ < C.m`)**: `H1.reverse ++ M.reverse ++ [xs[1], r₀, xs[0]] ++ H0.reverse ++ [xs[i₂]] ++ R`!
      have hi2' : i₂ < A.C.m + 1 := by change i₂ < Ts.length at hi2; omega
      have hi2lt : i₂ < xs.length := by omega
      obtain ⟨z, hz0, hzb0, hzxi2⟩ := hXin_ge2 i₂ hi2_ge hi2lt
      have hclq0 : ∀ u ∈ (Ts[0]'h0).toFinset, ∀ v ∈ (Ts[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
        fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
      obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
        clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
      have hH0p : H0.Perm (Ts[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
      obtain ⟨M1, M, R, _, hM, hR, hsp12, _, _, _, hMl, _, _, hM1_eq, _, _⟩ :=
        PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := i₂) (le_refl 1) (by omega) hi2lt
      have hPsplit : P = (Ts[0]'h0) ++ xs[0] :: ((Ts[1]'h1) ++ xs[1] :: (M ++ xs[i₂]'hi2lt :: R)) :=
        hPeq.trans (by simpa only [hM1_eq rfl] using hsp12)
      have hR1_ch' : (xs[1] :: (M ++ xs[i₂]'hi2lt :: R)).IsChain A.C.G.Adj :=
        isChain_of_append_r_bj (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil
          (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
      have ⟨hx1M, hMR_ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) hR1_ch'
      have hx1Mh : A.C.G.Adj (xs[1]'(by omega)) (M.head hM) := by
        simpa only [List.head_append_of_ne_nil hM] using hx1M
      have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMR_ch
      have hxi2Rch : (xs[i₂]'hi2lt :: R).IsChain A.C.G.Adj := isChain_of_append_r_bj hMR_ch
      let Q := (H1.reverse ++ M.reverse) ++ ([xs[1], A.C.r₀, xs[0]] ++ H0.reverse) ++ (xs[i₂]'hi2lt :: R)
      have hperm : Q.Perm (A.C.r₀ :: P) := by
        rw [List.perm_iff_count]; intro u
        conv_rhs => rw [hPsplit]
        simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil,
          hH1p.count_eq, hH0p.count_eq]; ring
      have hQch : Q.IsChain A.C.G.Adj := by
        have h12 : (H1.reverse ++ M.reverse).IsChain A.C.G.Adj :=
          isChain_append_adj_of (isChain_reverse_of hH1ch) (isChain_reverse_of hMch) (fun _ _ => by
            rw [List.getLast_reverse, List.head_reverse, hMl]; exact hadj)
        have h34 : ([xs[1], A.C.r₀, xs[0]] ++ H0.reverse).IsChain A.C.G.Adj :=
          isChain_append_adj_of
            (List.isChain_cons_cons.mpr ⟨hrx1.symm, List.isChain_cons_cons.mpr ⟨hx0r.symm, List.isChain_singleton _⟩⟩)
            (isChain_reverse_of hH0ch) (fun _ _ => by
              simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
                List.head_reverse, hH0l]; exact hT0x0.symm)
        have h1234 : ((H1.reverse ++ M.reverse) ++ ([xs[1], A.C.r₀, xs[0]] ++ H0.reverse)).IsChain A.C.G.Adj :=
          isChain_append_adj_of h12 h34 (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (by simp [hM]), List.getLast_reverse,
              List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hx1Mh.symm)
        exact isChain_append_adj_of h1234 hxi2Rch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp [hH0ne])),
            List.getLast_append_of_ne_nil _ (by simp [hH0ne]), List.getLast_reverse, hH0h, List.head_cons]
          exact hzxi2)
      exact A.C.contradict_of_perm0 hP hperm hQch

/-- **Step 3c (`Ts[1]` Is a Clique)**: Whenever `xs[r] ∈ Xin(Ts[0])` for ALL `2 ≤ r < C.m`,
segment `Ts[1]` is a clique (even if `Ts[1]` is NOT front-reachable!). -/
private lemma seg1_clique_of_all_ge2_Xin (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (r : ℕ), 2 ≤ r → ∀ (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
          (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr)) :
    ∀ u ∈ (splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega),
      ∀ v ∈ (splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega),
        u ≠ v → A.C.G.Adj u v := by
  classical
  let Ts := splitByX A.C.X_G P
  have hTs_len : Ts.length = A.C.m + 1 := A.C.Ts_len hP
  have hm5 := A.hm5
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hT1ne : Ts[1]'h1 ≠ [] := A.C.Ts_ne hP _ (List.getElem_mem h1)
  by_cases hlen2 : 2 ≤ (Ts[1]'h1).length
  · let a0 := (Ts[0]'h0).head (A.C.Ts_ne hP _ (List.getElem_mem h0))
    let b0 := (Ts[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0))
    let a1 := (Ts[1]'h1).head hT1ne
    let b1 := (Ts[1]'h1).getLast hT1ne
    have ha1_ne_b1 : a1 ≠ b1 := ak3_head_ne_getLast hT1ne (A.C.Ts_nodup hP h1) hlen2
    have ⟨hr₀I, hdisjI, hcardI, hindI⟩ := A.C.I_R_spec hP
    have hb0I : b0 ∈ A.C.I_R hP := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩)
    let Base := (A.C.I_R hP).erase b0
    have hcardB : Base.card = A.C.m + 1 := by rw [Finset.card_erase_of_mem hb0I, hcardI]; omega
    have hdisjB : Disjoint Base A.C.X_G := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjI
    have ha0_notX : a0 ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) a0 (List.head_mem _)
    have ha0_notB : a0 ∉ Base := by
      intro hm; obtain ⟨_, ha0I⟩ := Finset.mem_erase.mp hm
      rcases Finset.mem_insert.mp ha0I with h | h'
      · exact A.C.Ts_not_r₀ hP (List.getElem_mem h0) (List.head_mem _) h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'
        by_cases hi0 : i.1 = 0
        · exact (Finset.mem_erase.mp hm).1 (hi.symm.trans (by congr 1; change Ts[i.1] = Ts[0]; simp [hi0]))
        · exact A.C.Ts_pair_disj hP h0 i.2 (Ne.symm hi0) (List.head_mem _) (hi ▸ List.getLast_mem _)
    have ha0_nonadj_B : ∀ w ∈ Base, ¬ A.C.G.Adj a0 w := by
      intro w hw; obtain ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI with rfl | hw'
      · exact fun hadj => ha0_notX ((A.C.hr₀_adj a0).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
        have hi0 : i.1 ≠ 0 := fun h => hwb0 (by congr 1; change Ts[i.1] = Ts[0]; simp [h])
        exact A.C.not_adj_head0_last_pos hP (by omega) i.2
    -- Step 1: Prove end-chord `a1 ~ b1` via `seg1_path_nonadj_of_all_ge2_Xin` with `H1 = Ts[1]`!
    have hchord : A.C.G.Adj a1 b1 := by
      by_contra hnc
      have ⟨ha1_a0, ha1_ge2⟩ := A.seg1_path_nonadj_of_all_ge2_Xin hP hXin_ge2 hT1ne (A.C.Ts_chain hP h1) (List.Perm.refl _)
      have ha1_notX : a1 ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) a1 (List.head_mem _)
      have ha1_notB : a1 ∉ Base := by
        intro hm; obtain ⟨_, ha1I⟩ := Finset.mem_erase.mp hm
        rcases Finset.mem_insert.mp ha1I with h | h'
        · exact A.C.Ts_not_r₀ hP (List.getElem_mem h1) (List.head_mem _) h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'
          by_cases hi1 : i.1 = 1
          · exact ha1_ne_b1 (hi.symm.trans (by congr 1; change Ts[i.1] = Ts[1]; simp [hi1]))
          · exact A.C.Ts_pair_disj hP h1 i.2 (Ne.symm hi1) (List.head_mem _) (hi ▸ List.getLast_mem _)
      have ha1_nonadj_B : ∀ w ∈ Base, ¬ A.C.G.Adj a1 w := by
        intro w hw; obtain ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwI with rfl | hw'
        · exact fun hadj => ha1_notX ((A.C.hr₀_adj a1).mp hadj.symm)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
          have hi0 : i.1 ≠ 0 := fun h => hwb0 (by congr 1; change Ts[i.1] = Ts[0]; simp [h])
          by_cases hi1 : i.1 = 1
          · have hEq : (Ts[i.1]'i.2).getLast (A.C.Ts_ne hP _ (List.getElem_mem i.2)) = b1 := by
              congr 1; change Ts[i.1] = Ts[1]; simp [hi1]
            exact fun hadj => hnc (hEq ▸ hadj)
          · exact ha1_ge2 i.1 (by omega) i.2
      have ha01 : a0 ≠ a1 := fun h => by
        have ha1m : a1 ∈ Ts[1]'h1 := List.head_mem hT1ne
        exact A.C.Ts_pair_disj hP h0 h1 (by omega) (List.head_mem _) (h ▸ ha1m)
      let J := insert a0 (insert a1 Base)
      have hJind : A.C.G.IsIndepSet (J : Set β) := by
        intro x hx y hy hxy hadj
        simp only [J, Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hxB <;> rcases hy with rfl | rfl | hyB
        · exact hxy rfl
        · exact ha1_a0 hadj.symm
        · exact ha0_nonadj_B _ hyB hadj
        · exact ha1_a0 hadj
        · exact hxy rfl
        · exact ha1_nonadj_B _ hyB hadj
        · exact ha0_nonadj_B _ hxB hadj.symm
        · exact ha1_nonadj_B _ hxB hadj.symm
        · exact hindI (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hxy hadj
      have hle := A.hα_offX J
        (Finset.disjoint_insert_left.mpr ⟨ha0_notX, Finset.disjoint_insert_left.mpr ⟨ha1_notX, hdisjB⟩⟩) hJind
      rw [Finset.card_insert_of_notMem (by simp [ha01, ha0_notB]), Finset.card_insert_of_notMem ha1_notB, hcardB] at hle
      omega
    -- Step 2: Every `z ∈ Ts[1] \ {b1}` starts a cyclic Hamiltonian path `H1_z` of `Ts[1]`, hence
    -- avoids `a0` AND `Base \ {b1}`, forcing `z ~ b1` AND pairwise adjacency on `Ts[1] \ {b1}`!
    let Base2 := Base.erase b1
    have hb1B : b1 ∈ Base := Finset.mem_erase.mpr
      ⟨fun h => by
          have hb0m : b0 ∈ Ts[0]'h0 := List.getLast_mem _
          exact A.C.Ts_pair_disj hP h1 h0 (by omega) (List.getLast_mem _) (h ▸ hb0m),
       Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨1, h1⟩, Finset.mem_univ _, rfl⟩)⟩
    have hcardB2 : Base2.card = A.C.m := by rw [Finset.card_erase_of_mem hb1B, hcardB]; omega
    have hdisjB2 : Disjoint Base2 A.C.X_G := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjB
    have hz_nonadj : ∀ z ∈ Ts[1]'h1, z ≠ b1 → ¬ A.C.G.Adj z a0 ∧ ∀ w ∈ Base2, ¬ A.C.G.Adj z w := by
      intro z hz hzne
      obtain ⟨L, R, hT1eq⟩ := List.append_of_mem hz
      let H1z := (z :: R) ++ L
      have hH1zne : H1z ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
      have hH1zp : H1z.Perm (Ts[1]'h1) := by
        rw [hT1eq]; exact List.perm_append_comm
      have hH1zch : H1z.IsChain A.C.G.Adj := by
        have hch := A.C.Ts_chain hP h1
        have hRz : (z :: R).IsChain A.C.G.Adj := isChain_of_append_r_bj (hT1eq ▸ hch)
        cases L with
        | nil => simpa [H1z] using hRz
        | cons u t =>
          have hLch : (u :: t).IsChain A.C.G.Adj := isChain_of_append_l_bj (hT1eq ▸ hch)
          have hRlast : (z :: R).getLast (List.cons_ne_nil _ _) = b1 := by
            simp only [b1, hT1eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          have hLhead : (u :: t).head (List.cons_ne_nil _ _) = a1 := by
            simp only [a1, hT1eq, List.head_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact isChain_append_adj_of hRz hLch (fun _ _ => by rw [hRlast, hLhead]; exact hchord.symm)
      have ⟨hza0, hzge2⟩ := A.seg1_path_nonadj_of_all_ge2_Xin hP hXin_ge2 hH1zne hH1zch hH1zp
      have hH1zh : H1z.head hH1zne = z := rfl
      refine ⟨hH1zh ▸ hza0, fun w hw => ?_⟩
      obtain ⟨hwb1, hwB⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hwB
      rcases Finset.mem_insert.mp hwI with rfl | hw'
      · exact fun hadj => splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) z hz ((A.C.hr₀_adj z).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
        have hi0 : i.1 ≠ 0 := fun h => hwb0 (by congr 1; change Ts[i.1] = Ts[0]; simp [h])
        have hi1 : i.1 ≠ 1 := fun h => hwb1 (by congr 1; change Ts[i.1] = Ts[1]; simp [h])
        exact hH1zh ▸ hzge2 i.1 (by omega) i.2
    have hz_notB2 : ∀ z ∈ Ts[1]'h1, z ∉ Base2 := fun z hz hm => by
      obtain ⟨hzb1, hzB⟩ := Finset.mem_erase.mp hm
      obtain ⟨_, hzI⟩ := Finset.mem_erase.mp hzB
      rcases Finset.mem_insert.mp hzI with h | h'
      · exact A.C.Ts_not_r₀ hP (List.getElem_mem h1) hz h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h'
        by_cases hi1 : i.1 = 1
        · exact hzb1 (hi.symm.trans (by congr 1; change Ts[i.1] = Ts[1]; simp [hi1]))
        · exact A.C.Ts_pair_disj hP h1 i.2 (Ne.symm hi1) hz (hi ▸ List.getLast_mem _)
    have hz_adj_b1 : ∀ z ∈ Ts[1]'h1, z ≠ b1 → A.C.G.Adj z b1 := by
      intro z hz hzne; by_contra hnc
      have ⟨hza0, hzB2⟩ := hz_nonadj z hz hzne
      have hz_notB : z ∉ Base := fun hm => hz_notB2 z hz (Finset.mem_erase.mpr ⟨hzne, hm⟩)
      have hza0_ne : a0 ≠ z := fun h => A.C.Ts_pair_disj hP h0 h1 (by omega) (List.head_mem _) (h ▸ hz)
      have hz_notX : z ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) z hz
      let J := insert a0 (insert z Base)
      have hJind : A.C.G.IsIndepSet (J : Set β) := by
        intro x hx y hy hxy hadj
        simp only [J, Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hxB <;> rcases hy with rfl | rfl | hyB
        · exact hxy rfl
        · exact hza0 hadj.symm
        · exact ha0_nonadj_B _ hyB hadj
        · exact hza0 hadj
        · exact hxy rfl
        · by_cases hyb1 : y = b1
          · exact hnc (hyb1 ▸ hadj)
          · exact hzB2 _ (Finset.mem_erase.mpr ⟨hyb1, hyB⟩) hadj
        · exact ha0_nonadj_B _ hxB hadj.symm
        · by_cases hxb1 : x = b1
          · exact hnc (hxb1 ▸ hadj.symm)
          · exact hzB2 _ (Finset.mem_erase.mpr ⟨hxb1, hxB⟩) hadj.symm
        · exact hindI (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hxy hadj
      have hle := A.hα_offX J
        (Finset.disjoint_insert_left.mpr ⟨ha0_notX, Finset.disjoint_insert_left.mpr ⟨hz_notX, hdisjB⟩⟩) hJind
      rw [Finset.card_insert_of_notMem (by simp [hza0_ne, ha0_notB]), Finset.card_insert_of_notMem hz_notB, hcardB] at hle
      omega
    intro u hu v hv huv
    by_cases hub : u = b1
    · rw [hub]; exact (hz_adj_b1 v hv (hub ▸ huv.symm)).symm
    · by_cases hvb : v = b1
      · rw [hvb]; exact hz_adj_b1 u hu (hvb ▸ huv)
      · by_contra hnc
        have ⟨hua0, huB2⟩ := hz_nonadj u hu hub
        have ⟨hva0, hvB2⟩ := hz_nonadj v hv hvb
        have hu_notX : u ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) u hu
        have hv_notX : v ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) v hv
        have ha0u : a0 ≠ u := fun h => A.C.Ts_pair_disj hP h0 h1 (by omega) (List.head_mem _) (h ▸ hu)
        have ha0v : a0 ≠ v := fun h => A.C.Ts_pair_disj hP h0 h1 (by omega) (List.head_mem _) (h ▸ hv)
        have ha0_notB2 : a0 ∉ Base2 := fun h => ha0_notB (Finset.mem_of_mem_erase h)
        let J := insert a0 (insert u (insert v Base2))
        have hJind : A.C.G.IsIndepSet (J : Set β) := by
          intro x hx y hy hxy hadj
          simp only [J, Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | rfl | hxB <;> rcases hy with rfl | rfl | rfl | hyB
          · exact hxy rfl
          · exact hua0 hadj.symm
          · exact hva0 hadj.symm
          · exact ha0_nonadj_B _ (Finset.mem_of_mem_erase hyB) hadj
          · exact hua0 hadj
          · exact hxy rfl
          · exact hnc hadj
          · exact huB2 _ hyB hadj
          · exact hva0 hadj
          · exact hnc hadj.symm
          · exact hxy rfl
          · exact hvB2 _ hyB hadj
          · exact ha0_nonadj_B _ (Finset.mem_of_mem_erase hxB) hadj.symm
          · exact huB2 _ hxB hadj.symm
          · exact hvB2 _ hxB hadj.symm
          · exact hindI (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyB)) hxy hadj
        have hle := A.hα_offX J
          (Finset.disjoint_insert_left.mpr ⟨ha0_notX, Finset.disjoint_insert_left.mpr ⟨hu_notX,
            Finset.disjoint_insert_left.mpr ⟨hv_notX, hdisjB2⟩⟩⟩) hJind
        rw [Finset.card_insert_of_notMem (by simp [ha0u, ha0v, ha0_notB2]),
          Finset.card_insert_of_notMem (by simp [huv, hz_notB2 u hu]),
          Finset.card_insert_of_notMem (hz_notB2 v hv), hcardB2] at hle
        omega
  · intro u hu v hv huv
    have h1' : (Ts[1]'h1).length = 1 := by have := List.length_pos_of_ne_nil hT1ne; omega
    rcases List.exists_cons_of_ne_nil hT1ne with ⟨a, t, hat⟩
    cases t with
    | nil => rw [hat] at hu hv; exact (huv ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm)).elim
    | cons _ _ => rw [hat] at h1'; simp at h1'

/-- **Step 3a.1**: Kills external bridge `b0 - Qint - y ∈ Ts[i]` (`2 ≤ i ≤ m`) when
`xs[i - 1] ∈ Xin(Ts[0])` and `Ts[i]` is a clique (via F6 / F7a / F7b). -/
private lemma no_far_bridge_in_Xin_clique (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < (splitByX A.C.X_G P).length)
    (hclqi : ∀ u ∈ (splitByX A.C.X_G P)[i]'hi, ∀ v ∈ (splitByX A.C.X_G P)[i]'hi, u ≠ v → A.C.G.Adj u v)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzne : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxi : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by rw [A.C.xs_len hP, A.C.Ts_len hP] at *; omega)))
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'hi)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  by_cases hpred : ∃ hilt : i < A.C.m, y = ((splitByX A.C.X_G P)[i]'hi).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi))
  · obtain ⟨hilt, rfl⟩ := hpred
    exact A.C.no_pred_bridge hP (a := 0) (b := i) (by omega) (by rw [hxs_len]; omega) hQnd hQext hbr
  · obtain ⟨P1, H0, _, hP1, hTs1, hxs1, _, hH0h, hH0l⟩ :=
      A.C.reorder_front_clique hP (A.C.front_clique_of_alpha A.hα_r₀ hP) hz0 hzne
    have hTs1_len : (splitByX A.C.X_G P1).length = A.C.m + 1 := A.C.Ts_len hP1
    have hxs1_len : (P1.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP1
    have hTs1_0 : (splitByX A.C.X_G P1)[0]'(by omega) = H0 := by simp [hTs1]
    have hTs1_i : (splitByX A.C.X_G P1)[i]'(by omega) = (splitByX A.C.X_G P)[i]'hi := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]
    have hxs1_i1 : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) =
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) := by simp [hxs1]
    have hT0h_xi : A.C.G.Adj (((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)))
        ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) := by
      have hh : ((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)) = z := by
        simpa only [hTs1_0] using hH0h
      rw [hh, hxs1_i1]; exact hzxi
    have hQext1 : ∀ q ∈ Qint, q ∉ P1 ∧ q ≠ A.C.r₀ := fun q hq =>
      ⟨fun hm => (hQext q hq).1 ((A.C.valid_mem_iff hP hP1 q).mpr hm), (hQext q hq).2⟩
    have hbr1 : (((splitByX A.C.X_G P1)[0]'(by omega)).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem _)) ::
        (Qint ++ [y])).IsChain A.C.G.Adj := by
      have hl : ((splitByX A.C.X_G P1)[0]'(by omega)).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem _)) =
          ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) := by
        simpa only [hTs1_0] using hH0l
      rwa [hl]
    have hclqi1 : ∀ u ∈ ((splitByX A.C.X_G P1)[i]'(by omega)).toFinset,
        ∀ v ∈ ((splitByX A.C.X_G P1)[i]'(by omega)).toFinset, u ≠ v → A.C.G.Adj u v := fun u hu v hv huv =>
      hclqi u (List.mem_toFinset.mp (hTs1_i ▸ hu)) v (List.mem_toFinset.mp (hTs1_i ▸ hv)) huv
    by_cases him : i = A.C.m
    · subst him
      exact A.C.coupled_no_far_bridge_last hP1 hclqi1 hT0h_xi (hTs1_i.symm ▸ hyi) hQnd hQext1 hbr1
    · have hilt : i < A.C.m := by omega
      have hyne : y ≠ ((splitByX A.C.X_G P1)[i]'(by omega)).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem _)) := fun heq =>
        hpred ⟨hilt, by simpa only [hTs1_i] using heq⟩
      exact A.C.coupled_no_far_bridge_mid hP1 hi2 hilt hclqi1 hT0h_xi (hTs1_i.symm ▸ hyi) hyne hQnd hQext1 hbr1

/-- **Step 3b Helper 1 (`y = Ts[i].head`)**: kills bridge when `xs[i - 1] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_head_in_Xin (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hilt : i < A.C.m)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxi : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by rw [A.C.xs_len hP]; omega)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hi : i < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨_, M, R, _, hM, hR, hsp, _, _, _, _, hRh, _, hL0, _, _⟩ :=
    ak3_split_two hlen (A.C.Ts_ne hP) (a := 0) (b := i - 1) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) :: R) :=
    hPeq.trans (by simpa only [hL0 rfl] using hsp)
  have hR1ch := isChain_of_append_r_bj (hPsplit ▸ hP.2.1)
  have ⟨hx0M, hMRch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) hR1ch
  have hx0Mh : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) (M.head hM) := by
    simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMRch
  have hRch : R.IsChain A.C.G.Adj := (ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hMRch)).2
  have hRh_i : R.head hR = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi)) := by
    have h1 : (splitByX A.C.X_G P)[i - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[i]'hi := by congr 1; omega
    simpa only [h1] using hRh
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxi : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (M.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)]) ++ (H0 ++ Qint ++ R)
  have hperm : Q.Perm (A.C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (M.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hMch)
        (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrxi, List.isChain_singleton _⟩⟩)
        (fun _ _ => by rw [List.getLast_reverse, List.head_cons]; exact hx0Mh.symm)
    have h34 : (H0 ++ Qint ++ R).IsChain A.C.G.Adj :=
      ak3_isChain_bridge hH0ne hR hH0ch hRch (by rw [hH0l, hRh_i]; exact hbr)
    exact isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
        List.head_append_of_ne_nil hH0ne, hH0h]; exact hzxi.symm)
  exact A.C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Step 3b Helper 2 (Formula A1)**: kills `Ts[1].head ~ Ts[i₂].getLast` (`2 ≤ i ≤ i₂ < m`) when `xs[i - 1] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_nonclique_A1 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i i₂ : ℕ} (hi2 : 2 ≤ i) (hi2_ge : i ≤ i₂) (hi2_lt : i₂ < A.C.m)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxi : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by rw [A.C.xs_len hP]; omega)))
    (h12_adj : A.C.G.Adj (((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX A.C.X_G P)[i₂]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨ML, MR, R, hML, hMR, _, hsp, hMLh, _, _, hMRl, _, _, _, _, _⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := i - 1) (b := i₂) (by omega) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (ML ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) ::
        (MR ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R)) := hPeq.trans hsp
  have hT0x0 : A.C.G.Adj (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)))
      ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) :=
    adj_across_append_bj (hPsplit ▸ hP.2.1) (A.C.Ts_ne hP _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have hR1ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hML _)
    (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
  have hMLch : ML.IsChain A.C.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hxiMR, hMRRch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hMR _) (isChain_of_append_r_bj hR1ch)
  have hxiMRh : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) (MR.head hMR) := by
    simpa only [List.head_append_of_ne_nil hMR] using hxiMR
  have hMRch : MR.IsChain A.C.G.Adj := isChain_of_append_l_bj hMRRch
  have hxi2Rch : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R).IsChain A.C.G.Adj := isChain_of_append_r_bj hMRRch
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxi2 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (ML.reverse ++ MR.reverse) ++ ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)] ++ H0) ++
    ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀] ++
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R)
  have hperm : Q.Perm (A.C.r₀ :: P) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (ML.reverse ++ MR.reverse).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hMLch) (isChain_reverse_of hMRch)
        (fun _ _ => by rw [List.getLast_reverse, List.head_reverse, hMLh, hMRl]; exact h12_adj)
    have h34 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)] ++ H0).IsChain A.C.G.Adj :=
      isChain_append_adj_of (List.isChain_singleton _) hH0ch (fun _ _ => by rw [List.getLast_singleton, hH0h]; exact hzxi.symm)
    have h56 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀] ++
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R).IsChain A.C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_singleton _⟩) hxi2Rch
        (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, List.head_cons]; exact hrxi2)
    have h1234 : ((ML.reverse ++ MR.reverse) ++
        ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)] ++ H0)).IsChain A.C.G.Adj :=
      isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (by simp [hMR]), List.getLast_reverse,
          List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hxiMRh.symm)
    exact isChain_append_adj_of h1234 h56 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hH0ne),
        List.getLast_append_of_ne_nil _ hH0ne, hH0l,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hT0x0)
  exact A.C.contradict_of_perm0 hP hperm hQch

/-- **Step 3b Helper 3 (`2 ≤ i₁ ≤ i ≤ i₂ < m`)**: kills strict interior `y ∈ Ts[i]` bridged to `b0`
given `Ts[i₁].head ~ Ts[i₂].getLast` and `xs[i₁ - 1] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_nonclique_ge2 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i i₁ i₂ : ℕ} (hi1_ge2 : 2 ≤ i₁) (hi12 : i₁ ≤ i) (hi2_ge : i ≤ i₂) (hi2_lt : i₂ < A.C.m)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxi1 : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by rw [A.C.xs_len hP]; omega)))
    (h12_adj : A.C.G.Adj (((splitByX A.C.X_G P)[i₁]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX A.C.X_G P)[i₂]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _))))
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega))
    (hyh : y ≠ ((splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hyl : y ≠ ((splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hi : i < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨L1, M_mid, R2, hL1, hM_mid, _, hsp, _, _, hMmh, hMml, _, _, _, _, _⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := i₁ - 1) (b := i₂) (by omega) (by omega) (by omega)
  have hPsplit0 : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (L1 ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ::
        (M_mid ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2)) := hPeq.trans hsp
  have hy_M : y ∈ M_mid := by
    have hyP : y ∈ P := A.C.Ts_mem_P hP (List.getElem_mem hi) hyi
    have hy_notX : y ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hi) y hyi
    have hnot0 : y ∉ (splitByX A.C.X_G P)[0]'h0 := fun hm => A.C.Ts_pair_disj hP hi h0 (by omega) hyi hm
    have hnotL1 : y ∉ L1 := fun hm => by
      obtain ⟨_, _, hsp_a, _, _, _, _, _, _⟩ := ak3_split_one hlen (A.C.Ts_ne hP) (i := i₁ - 1) (by omega)
      have hPa1 : P = (((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) :: L1) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ::
            (M_mid ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2) := by
        simpa [List.append_assoc] using hPsplit0
      have hPa2 : P = interleave ((splitByX A.C.X_G P).take i₁) ((P.filter (fun u => decide (u ∈ A.C.X_G))).take (i₁ - 1)) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ::
            interleave ((splitByX A.C.X_G P).drop i₁) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop i₁) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ i₁)] using hPeq.trans hsp_a
      have hnot_l : (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ∉
          ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) :: L1 := fun hm' =>
        (List.nodup_append.mp (hPa1 ▸ hP.1)).2.2 _ hm' _ List.mem_cons_self rfl
      have hnot_r : (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ∉
          interleave ((splitByX A.C.X_G P).take i₁) ((P.filter (fun u => decide (u ∈ A.C.X_G))).take (i₁ - 1)) := fun hm' =>
        (List.nodup_append.mp (hPa2 ▸ hP.1)).2.2 _ hm' _ List.mem_cons_self rfl
      have hpre := PathCore.ak3_prefix_eq_of_pivot hnot_l hnot_r (hPa1.symm.trans hPa2)
      have hy_in := hpre ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm)
      rcases (mem_interleave (by simp; omega) y).mp hy_in with ⟨T, hT, hyT⟩ | hyx
      · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hT
        have hs_lt : s < i₁ := by simp at hs; omega
        exact A.C.Ts_pair_disj hP hi (by omega : s < (splitByX A.C.X_G P).length) (by omega) hyi (List.getElem_take ▸ hyT)
      · exact hy_notX ((A.C.xs_mem hP y).mp (List.mem_of_mem_take hyx))
    have hnotR2 : y ∉ R2 := fun hm => by
      obtain ⟨_, _, hsp_b, _, _, _, _, _, _⟩ := ak3_split_one hlen (A.C.Ts_ne hP) (i := i₂) (by omega)
      have hPb1 : P = (((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) :: L1 ++
          [(P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega)] ++ M_mid) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2 := by
        simpa [List.append_assoc] using hPsplit0
      have hPb2 : P = interleave ((splitByX A.C.X_G P).take (i₂ + 1)) ((P.filter (fun u => decide (u ∈ A.C.X_G))).take i₂) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) ::
            interleave ((splitByX A.C.X_G P).drop (i₂ + 1)) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop (i₂ + 1)) :=
        hPeq.trans hsp_b
      have hnot_l := fun hm' => (List.nodup_append.mp (hPb1 ▸ hP.1)).2.2 _ hm' _ List.mem_cons_self rfl
      have hnot_r := fun hm' => (List.nodup_append.mp (hPb2 ▸ hP.1)).2.2 _ hm' _ List.mem_cons_self rfl
      have h1' := hPb1.symm.trans hPb2
      rw [PathCore.ak3_prefix_eq_of_pivot hnot_l hnot_r h1'] at h1'
      have hR2_eq := (List.cons.inj (List.append_cancel_left h1')).2
      rcases (mem_interleave (by simp; omega) y).mp (hR2_eq ▸ hm) with ⟨T, hT, hyT⟩ | hyx
      · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hT
        have hs_lt : i₂ + 1 + s < (splitByX A.C.X_G P).length := by simp at hs; omega
        exact A.C.Ts_pair_disj hP hi hs_lt (by omega) hyi (List.getElem_drop ▸ hyT)
      · exact hy_notX ((A.C.xs_mem hP y).mp (List.mem_of_mem_drop hyx))
    rw [hPsplit0] at hyP; simp only [List.mem_append, List.mem_cons] at hyP
    rcases hyP with h | rfl | h | rfl | h | rfl | h
    · exact (hnot0 h).elim
    · exact (hy_notX ((A.C.xs_mem hP _).mp (List.getElem_mem _))).elim
    · exact (hnotL1 h).elim
    · exact (hy_notX ((A.C.xs_mem hP _).mp (List.getElem_mem _))).elim
    · exact h
    · exact (hy_notX ((A.C.xs_mem hP _).mp (List.getElem_mem _))).elim
    · exact (hnotR2 h).elim
  obtain ⟨M1, M2, hMeq⟩ := List.append_of_mem hy_M
  have hMmh' : M_mid.head hM_mid = ((splitByX A.C.X_G P)[i₁]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) := by
    have h1 : (splitByX A.C.X_G P)[i₁ - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[i₁]'(by omega) := by congr 1; omega
    simpa only [h1] using hMmh
  have hM1 : M1 ≠ [] := fun h0' => by
    have hy_head_M : y = ((splitByX A.C.X_G P)[i₁]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) := by
      rw [← hMmh']; simp [hMeq, h0']
    by_cases heq : i₁ = i
    · exact hyh (hy_head_M.trans (by congr 1; simp [heq]))
    · exact A.C.Ts_pair_disj hP hi (by omega : i₁ < (splitByX A.C.X_G P).length) (Ne.symm heq) hyi (hy_head_M ▸ List.head_mem _)
  have hM2 : M2 ≠ [] := fun h0' => by
    have hy_last_M : y = ((splitByX A.C.X_G P)[i₂]'(by omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) := by
      rw [← hMml]; simp [hMeq, h0']
    by_cases heq : i₂ = i
    · exact hyl (hy_last_M.trans (by congr 1; simp [heq]))
    · exact A.C.Ts_pair_disj hP hi (by omega : i₂ < (splitByX A.C.X_G P).length) (Ne.symm heq) hyi (hy_last_M ▸ List.getLast_mem _)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (L1 ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega) ::
        ((M1 ++ y :: M2) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2)) := hMeq ▸ hPsplit0
  have hR1ch := isChain_of_append_r_bj (hPsplit ▸ hP.2.1)
  have ⟨hx0L1, hL1Rch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hL1 _) hR1ch
  have hx0L1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) (L1.head hL1) := by
    simpa only [List.head_append_of_ne_nil hL1] using hx0L1
  have hL1ch : L1.IsChain A.C.G.Adj := isChain_of_append_l_bj hL1Rch
  have hL1xi1 : A.C.G.Adj (L1.getLast hL1) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega)) :=
    adj_across_append_bj hL1Rch hL1 (List.cons_ne_nil _ _)
  have hMR2ch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hM1 _) _)
    (isChain_of_append_r_bj hL1Rch)).2
  have hMch : (M1 ++ y :: M2).IsChain A.C.G.Adj := isChain_of_append_l_bj hMR2ch
  have hM1ch : M1.IsChain A.C.G.Adj := isChain_of_append_l_bj hMch
  have ⟨hyM2, hM2ch⟩ := ak3_isChain_cons_head_tail hM2 (isChain_of_append_r_bj hMch)
  have hxi2R2ch : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2).IsChain A.C.G.Adj := isChain_of_append_r_bj hMR2ch
  have hM1h : M1.head hM1 = ((splitByX A.C.X_G P)[i₁]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) := by
    rw [← hMmh']; simp only [hMeq, List.head_append_of_ne_nil hM1]
  have hM2l : M2.getLast hM2 = ((splitByX A.C.X_G P)[i₂]'(by omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) := by
    rw [← hMml]; simp only [hMeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hM2]
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxi2 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  have hbr_rev : (y :: (Qint.reverse ++ [H0.reverse.head (by simp [hH0ne])])).IsChain A.C.G.Adj := by
    have h1 := isChain_reverse_of hbr
    have hrev_eq : (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) :: (Qint ++ [y])).reverse =
        y :: (Qint.reverse ++ [H0.reverse.head (by simp [hH0ne])]) := by
      simp [List.reverse_cons, List.reverse_append, hH0l]
    rwa [hrev_eq] at h1
  let Q := ((M1.reverse ++ M2.reverse) ++ [y] ++ Qint.reverse ++ H0.reverse) ++
    ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega)] ++ L1.reverse) ++
    ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀] ++
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2)
  have hperm : Q.Perm (A.C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (M1.reverse ++ M2.reverse).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hM1ch) (isChain_reverse_of hM2ch) (fun _ _ => by
        rw [List.getLast_reverse, List.head_reverse, hM1h, hM2l]; exact h12_adj)
    have h12y : ((M1.reverse ++ M2.reverse) ++ [y]).IsChain A.C.G.Adj :=
      isChain_append_adj_of h12 (List.isChain_singleton y) (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (by simp [hM2]), List.getLast_reverse, List.head_singleton]; exact hyM2.symm)
    have h123 : (((M1.reverse ++ M2.reverse) ++ [y]) ++ Qint.reverse ++ H0.reverse).IsChain A.C.G.Adj :=
      ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (by simp [hH0ne]) h12y (isChain_reverse_of hH0ch)
        (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]; exact hbr_rev)
    have h45 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega)] ++ L1.reverse).IsChain A.C.G.Adj :=
      isChain_append_adj_of (List.isChain_singleton _) (isChain_reverse_of hL1ch)
        (fun _ _ => by rw [List.getLast_singleton, List.head_reverse]; exact hL1xi1.symm)
    have h67 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀] ++
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i₂]'(by omega) :: R2).IsChain A.C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_singleton _⟩) hxi2R2ch
        (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, List.head_cons]; exact hrxi2)
    have h12345 : ((((M1.reverse ++ M2.reverse) ++ [y]) ++ Qint.reverse ++ H0.reverse) ++
        ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i₁ - 1]'(by omega)] ++ L1.reverse)).IsChain A.C.G.Adj :=
      isChain_append_adj_of h123 h45 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (by simp [hH0ne]), List.getLast_reverse, hH0h,
          List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hzxi1)
    exact isChain_append_adj_of h12345 h67 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp [hL1])),
        List.getLast_append_of_ne_nil _ (by simp [hL1]), List.getLast_reverse,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hx0L1h.symm)
  exact A.C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Step 3b**: Kills external bridge `b0 - Qint - y ∈ Ts[i]` (`2 ≤ i < m`) when `xs[r] ∈ Xin(Ts[0])`
for ALL `1 ≤ r < m` with `r ≠ i` (no clique assumption on `Ts[i]`!). -/
private lemma no_far_bridge_nonclique (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hilt : i < A.C.m)
    (hXin_ne : ∀ (r : ℕ), 1 ≤ r → ∀ (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length), r ≠ i →
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr))
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  classical
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hi : i < (splitByX A.C.X_G P).length := by omega
  by_cases hyl : y = ((splitByX A.C.X_G P)[i]'hi).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi))
  · exact A.C.no_pred_bridge hP (a := 0) (b := i) (by omega) (by omega) hQnd hQext (hyl ▸ hbr)
  · by_cases hyh : y = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi))
    · obtain ⟨z, hz0, hzb0, hzxi⟩ := hXin_ne (i - 1) (by omega) (by omega) (by omega)
      exact A.no_far_bridge_head_in_Xin hP hi2 hilt hz0 hzb0 hzxi hQnd hQext (hyh ▸ hbr)
    · have hex_edge : ∃ (i₁ i₂ : ℕ) (hi1_ge : 1 ≤ i₁) (hi12 : i₁ ≤ i) (hi2_ge : i ≤ i₂) (hi2_lt : i₂ < A.C.m),
          A.C.G.Adj (((splitByX A.C.X_G P)[i₁]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
            (((splitByX A.C.X_G P)[i₂]'(by omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _))) := by
        by_contra hno; push Not at hno
        let fH : Fin (i + 1) → β := fun r => ((splitByX A.C.X_G P)[r.1]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _))
        let fL : Fin (A.C.m + 1 - i) → β := fun r => ((splitByX A.C.X_G P)[i + r.1]'(by omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _))
        let JH := Finset.univ.image fH
        let JL := Finset.univ.image fL
        have hJH_card : JH.card = i + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
            by_contra hne
            have ha_mem : fH a ∈ (splitByX A.C.X_G P)[a.1]'(by omega) := List.head_mem _
            have hb_mem : fH a ∈ (splitByX A.C.X_G P)[b.1]'(by omega) := hab.symm ▸ (List.head_mem _ : fH b ∈ _)
            exact A.C.Ts_pair_disj hP (by omega) (by omega) hne ha_mem hb_mem)), Finset.card_fin]
        have hJL_card : JL.card = A.C.m + 1 - i := by
          rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
            by_contra hne
            have ha_mem : fL a ∈ (splitByX A.C.X_G P)[i + a.1]'(by omega) := List.getLast_mem _
            have hb_mem : fL a ∈ (splitByX A.C.X_G P)[i + b.1]'(by omega) := hab.symm ▸ (List.getLast_mem _ : fL b ∈ _)
            exact A.C.Ts_pair_disj hP (by omega) (by omega) (by omega) ha_mem hb_mem)), Finset.card_fin]
        have hdisjHL : Disjoint JH JL := Finset.disjoint_left.mpr fun v hvH hvL => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hvH; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hvL
          by_cases hab : a.1 = i + b.1
          · have ha_eq : a.1 = i := by omega
            have hb_eq : b.1 = 0 := by omega
            have hTilen2 : 2 ≤ ((splitByX A.C.X_G P)[i]'hi).length := by
              by_contra hlt
              have h1 : ((splitByX A.C.X_G P)[i]'hi).length = 1 := by
                have := List.length_pos_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem hi)); omega
              rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem hi)) with ⟨u, t, hut⟩
              cases t with
              | nil =>
                have hyu : y = u := by rw [hut] at hyi; exact List.mem_singleton.mp hyi
                have hhd : ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi)) = u := by
                  simp only [hut, List.head_cons]
                exact hyh (hyu.trans hhd.symm)
              | cons _ _ => rw [hut] at h1; simp at h1
            have hne_hl := ak3_head_ne_getLast (A.C.Ts_ne hP _ (List.getElem_mem hi)) (A.C.Ts_nodup hP hi) hTilen2
            have h1 : fH a = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi)) := by
              simp only [fH]; congr 1; simp [ha_eq]
            have h2 : fL b = ((splitByX A.C.X_G P)[i]'hi).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi)) := by
              simp only [fL]; congr 1; simp [hb_eq]
            exact hne_hl (h1.symm.trans (hb.symm.trans h2))
          · have ha_mem : fH a ∈ (splitByX A.C.X_G P)[a.1]'(by omega) := List.head_mem _
            have hb_mem : fH a ∈ (splitByX A.C.X_G P)[i + b.1]'(by omega) := hb ▸ (List.getLast_mem _ : fL b ∈ _)
            exact A.C.Ts_pair_disj hP (by omega) (by omega) hab ha_mem hb_mem
        let J := insert A.C.r₀ (JH ∪ JL)
        have hr₀_not : A.C.r₀ ∉ JH ∪ JL := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
            exact A.C.Ts_not_r₀ hP (List.getElem_mem (by omega : a.1 < (splitByX A.C.X_G P).length)) (List.head_mem _) ha
          · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
            exact A.C.Ts_not_r₀ hP (List.getElem_mem (by omega : i + b.1 < (splitByX A.C.X_G P).length)) (List.getLast_mem _) hb
        have hJdisjX : Disjoint J A.C.X_G := Finset.disjoint_left.mpr fun v hv hvX => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact A.C.hr₀X hvX
          · rcases Finset.mem_union.mp hv' with h1 | h2
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
              exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem _) _ (List.head_mem _) hvX
            · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
              exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem _) _ (List.getLast_mem _) hvX
        have hHL_nonadj : ∀ a : Fin (i + 1), ∀ b : Fin (A.C.m + 1 - i), ¬ A.C.G.Adj (fH a) (fL b) := by
          intro a b hadj
          by_cases ha0 : a.1 = 0
          · have h1 : fH a = ((splitByX A.C.X_G P)[0]'h0).head (A.C.Ts_ne hP _ (List.getElem_mem h0)) := by
              simp only [fH]; congr 1; simp [ha0]
            exact A.C.not_adj_head0_last_pos hP (by omega : 1 ≤ i + b.1) (by omega) (h1 ▸ hadj)
          · by_cases hbm : i + b.1 = A.C.m
            · have hPrev := A.C.reverse_valid hP
              have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP
              have hrev_len : (splitByX A.C.X_G P.reverse).length = A.C.m + 1 := A.C.Ts_len hPrev
              have hrev0 : (splitByX A.C.X_G P.reverse)[0]'(by omega) = ((splitByX A.C.X_G P)[i + b.1]'(by omega)).reverse := by
                simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
              have hreva : (splitByX A.C.X_G P.reverse)[A.C.m - a.1]'(by omega) = ((splitByX A.C.X_G P)[a.1]'(by omega)).reverse := by
                simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
              have hhd : ((splitByX A.C.X_G P.reverse)[0]'(by omega)).head (A.C.Ts_ne hPrev _ (List.getElem_mem _)) = fL b := by
                simp only [hrev0, List.head_reverse, fL]
              have hlt : ((splitByX A.C.X_G P.reverse)[A.C.m - a.1]'(by omega)).getLast (A.C.Ts_ne hPrev _ (List.getElem_mem _)) = fH a := by
                simp only [hreva, List.getLast_reverse, fH]
              exact A.C.not_adj_head0_last_pos hPrev (by omega : 1 ≤ A.C.m - a.1) (by omega) (hhd.symm ▸ hlt.symm ▸ hadj.symm)
            · exact hno a.1 (i + b.1) (by omega) (by omega) (by omega) (by omega) hadj
        have hJind : A.C.G.IsIndepSet (J : Set β) := by
          intro u hu v hv huv hadj
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact huv rfl
          · exact Finset.disjoint_left.mp hJdisjX (Finset.mem_insert_of_mem hv') ((A.C.hr₀_adj v).mp hadj)
          · exact Finset.disjoint_left.mp hJdisjX (Finset.mem_insert_of_mem hu') ((A.C.hr₀_adj u).mp hadj.symm)
          · rcases Finset.mem_union.mp hu' with huH | huL <;> rcases Finset.mem_union.mp hv' with hvH | hvL
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huH; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvH
              rcases lt_or_gt_of_ne (fun h : a.1 = b.1 => huv (congrArg fH (Fin.ext h))) with h | h
              · exact A.C.heads_nonadj hP h (by omega) hadj
              · exact A.C.heads_nonadj hP h (by omega) hadj.symm
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huH; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvL
              exact hHL_nonadj a b hadj
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huL; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvH
              exact hHL_nonadj b a hadj.symm
            · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huL; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvL
              rcases lt_or_gt_of_ne (fun h : i + a.1 = i + b.1 => huv (congrArg fL (Fin.ext (by omega)))) with h | h
              · exact A.C.tails_nonadj hP h (by omega) hadj
              · exact A.C.tails_nonadj hP h (by omega) hadj.symm
        have hle := A.hα_offX J hJdisjX hJind
        rw [Finset.card_insert_of_notMem hr₀_not, Finset.card_union_of_disjoint hdisjHL, hJH_card, hJL_card] at hle
        omega
      obtain ⟨i₁, i₂, hi1_ge, hi12, hi2_ge, hi2_lt, h12_adj⟩ := hex_edge
      by_cases hi1_eq1 : i₁ = 1
      · obtain ⟨z, hz0, hzb0, hzxi⟩ := hXin_ne (i - 1) (by omega) (by omega) (by omega)
        have h12' : A.C.G.Adj (((splitByX A.C.X_G P)[1]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
            (((splitByX A.C.X_G P)[i₂]'(by omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _))) := by
          have h1' : ((splitByX A.C.X_G P)[1]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) =
              ((splitByX A.C.X_G P)[i₁]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) := by congr 1; simp [hi1_eq1]
          rwa [h1']
        exact A.no_far_bridge_nonclique_A1 hP hi2 hi2_ge hi2_lt hz0 hzb0 hzxi h12'
      · obtain ⟨z, hz0, hzb0, hzxi1⟩ := hXin_ne (i₁ - 1) (by omega) (by omega) (by omega)
        exact A.no_far_bridge_nonclique_ge2 hP (by omega) hi12 hi2_ge hi2_lt hz0 hzb0 hzxi1 h12_adj hyi hyh hyl hQnd hQext hbr

/-- **Step 3a.2 Helper 1 (`i = m`)**: kills bridge to clique `Ts[m]` using `xs[1] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_miss_Xin_last (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hclqm : ∀ u ∈ (splitByX A.C.X_G P)[A.C.m]'(by rw [A.C.Ts_len hP]; omega),
      ∀ v ∈ (splitByX A.C.X_G P)[A.C.m]'(by rw [A.C.Ts_len hP]; omega), u ≠ v → A.C.G.Adj u v)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzx1 : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by rw [A.C.xs_len hP]; have := A.hm5; omega)))
    {y : β} (hym : y ∈ (splitByX A.C.X_G P)[A.C.m]'(by rw [A.C.Ts_len hP]; omega))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hm : A.C.m < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  have hclqm' : ∀ u ∈ ((splitByX A.C.X_G P)[A.C.m]'hm).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[A.C.m]'hm).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => hclqm u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh⟩ := clique_chain_from_bj hclqm' (List.mem_toFinset.mpr hym)
  have hHmp : Hm.Perm ((splitByX A.C.X_G P)[A.C.m]'hm) := PathCore.ak3_perm_of_nodup_toFinset hHmnd (A.C.Ts_nodup hP hm) hHmmem
  obtain ⟨M1, M2, R, _, hM2, _, hsp, _, _, _, _, _, _, hM1_eq, _, hR_last⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := A.C.m - 1) (le_refl 1) (by omega) (by omega)
  have hReq : R = (splitByX A.C.X_G P)[A.C.m]'hm := by
    have h1' : (splitByX A.C.X_G P)[(P.filter (fun u => decide (u ∈ A.C.X_G))).length]'(by omega) = (splitByX A.C.X_G P)[A.C.m]'hm := by
      congr 1
    simpa only [h1'] using hR_last (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
        (M2 ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega) :: ((splitByX A.C.X_G P)[A.C.m]'hm))) :=
    hPeq.trans (by simpa only [hM1_eq rfl, hReq] using hsp)
  have ⟨hx0T1, hR1ch⟩ := ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0T1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega))
      (((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))) := by
    simpa only [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))] using hx0T1
  have hT1ch : ((splitByX A.C.X_G P)[1]'h1).IsChain A.C.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hx1M2, hM2Rch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM2 _) (isChain_of_append_r_bj hR1ch)
  have hx1M2h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) (M2.head hM2) := by
    simpa only [List.head_append_of_ne_nil hM2] using hx1M2
  have hM2ch : M2.IsChain A.C.G.Adj := isChain_of_append_l_bj hM2Rch
  have hM2xm : A.C.G.Adj (M2.getLast hM2) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega)) :=
    adj_across_append_bj hM2Rch hM2 (List.cons_ne_nil _ _)
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxm : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega)]) ++
    (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]) ++ (H0 ++ Qint ++ Hm)
  have hperm : Q.Perm (A.C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq, hHmp.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hT1ch)
        (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrxm, List.isChain_singleton _⟩⟩)
        (fun _ _ => by rw [List.getLast_reverse, List.head_cons]; exact hx0T1h.symm)
    have h34 : (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hM2ch) (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_reverse, List.head_singleton]; exact hx1M2h.symm)
    have h56 : (H0 ++ Qint ++ Hm).IsChain A.C.G.Adj :=
      ak3_isChain_bridge hH0ne hHmne hH0ch hHmch (by rw [hH0l, hHmh]; exact hbr)
    have h1234 : ((((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[A.C.m - 1]'(by omega)]) ++
        (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)])).IsChain A.C.G.Adj :=
      isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (by simp [hM2]), List.head_reverse]; exact hM2xm.symm)
    exact isChain_append_adj_of h1234 h56 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
        List.head_append_of_ne_nil hH0ne, hH0h]; exact hzx1.symm)
  exact A.C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Step 3a.2 Helper 2 (`3 ≤ i < m, y = Ts[i].head`)**: kills bridge using `xs[1] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_miss_Xin_head (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi3 : 3 ≤ i) (hilt : i < A.C.m)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzx1 : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by rw [A.C.xs_len hP]; have := A.hm5; omega)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hi : i < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨M1, M2, R, _, hM2, hR, hsp, _, _, _, _, hRh, _, hM1_eq, _, _⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := i - 1) (le_refl 1) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
        (M2 ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) :: R)) :=
    hPeq.trans (by simpa only [hM1_eq rfl] using hsp)
  have ⟨hx0T1, hR1ch⟩ := ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0T1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega))
      (((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))) := by
    simpa only [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))] using hx0T1
  have hT1ch : ((splitByX A.C.X_G P)[1]'h1).IsChain A.C.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hx1M2, hM2Rch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM2 _) (isChain_of_append_r_bj hR1ch)
  have hx1M2h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) (M2.head hM2) := by
    simpa only [List.head_append_of_ne_nil hM2] using hx1M2
  have hM2ch : M2.IsChain A.C.G.Adj := isChain_of_append_l_bj hM2Rch
  have hM2xi : A.C.G.Adj (M2.getLast hM2) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) :=
    adj_across_append_bj hM2Rch hM2 (List.cons_ne_nil _ _)
  have hRch : R.IsChain A.C.G.Adj := (ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hM2Rch)).2
  have hRh_i : R.head hR = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi)) := by
    have h1' : (splitByX A.C.X_G P)[i - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[i]'hi := by congr 1; omega
    simpa only [h1'] using hRh
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxi : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  let Q := (((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)]) ++
    (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]) ++ (H0 ++ Qint ++ R)
  have hperm : Q.Perm (A.C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hT1ch)
        (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrxi, List.isChain_singleton _⟩⟩)
        (fun _ _ => by rw [List.getLast_reverse, List.head_cons]; exact hx0T1h.symm)
    have h34 : (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hM2ch) (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_reverse, List.head_singleton]; exact hx1M2h.symm)
    have h56 : (H0 ++ Qint ++ R).IsChain A.C.G.Adj :=
      ak3_isChain_bridge hH0ne hR hH0ch hRch (by rw [hH0l, hRh_i]; exact hbr)
    have h1234 : ((((splitByX A.C.X_G P)[1]'h1).reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)]) ++
        (M2.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)])).IsChain A.C.G.Adj :=
      isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (by simp [hM2]), List.head_reverse]; exact hM2xi.symm)
    exact isChain_append_adj_of h1234 h56 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
        List.head_append_of_ne_nil hH0ne, hH0h]; exact hzx1.symm)
  exact A.C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Step 3a.2 Helper 3 (`2 ≤ i < m, y ≠ Ts[i].head`)**: kills bridge to clique `Ts[i]` using `xs[i] ∈ Xin(Ts[0])`. -/
private lemma no_far_bridge_miss_Xin_nonhead (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hilt : i < A.C.m)
    (hclqi : ∀ u ∈ (splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega),
      ∀ v ∈ (splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega), u ≠ v → A.C.G.Adj u v)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxi : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by rw [A.C.xs_len hP]; omega)))
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega))
    (hyh : y ≠ ((splitByX A.C.X_G P)[i]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hi : i < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  have hclqi' : ∀ u ∈ ((splitByX A.C.X_G P)[i]'hi).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[i]'hi).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => hclqi u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨Hi, hHine, hHind, hHich, hHimem, hHih, hHil⟩ :=
    clique_chain_between_bj hclqi' (List.mem_toFinset.mpr hyi) (List.mem_toFinset.mpr (List.head_mem _)) hyh
  have hHip : Hi.Perm ((splitByX A.C.X_G P)[i]'hi) := PathCore.ak3_perm_of_nodup_toFinset hHind (A.C.Ts_nodup hP hi) hHimem
  obtain ⟨M, M2, R, hM, _, hR, hsp, _, _, _, _, _, _, _, hM2_eq, _⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := i - 1) (b := i) (by omega) (by omega) (by omega)
  have hM2_i : M2 = (splitByX A.C.X_G P)[i]'hi := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hM2_eq (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) ::
        (((splitByX A.C.X_G P)[i]'hi) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega) :: R)) :=
    hPeq.trans (hM2_i ▸ hsp)
  have ⟨hx0M, hMR1ch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0Mh : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) (M.head hM) := by
    simpa only [List.head_append_of_ne_nil hM] using hx0M
  have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMR1ch
  have ⟨hxi1Ti, hTiRch⟩ := ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem hi)) _) (isChain_of_append_r_bj hMR1ch)
  have hxi1Tih : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega))
      (((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi))) := by
    simpa only [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem hi))] using hxi1Ti
  have ⟨hxiR, hRch⟩ := ak3_isChain_cons_head_tail hR (isChain_of_append_r_bj hTiRch)
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hxi1r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  let Q := (R.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega)]) ++ (H0 ++ Qint ++ Hi) ++
    ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega), A.C.r₀,
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)] ++ M)
  have hperm : Q.Perm (A.C.r₀ :: (Qint ++ P)) := by
    rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
    simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq, hHip.count_eq]; ring
  have hQch : Q.IsChain A.C.G.Adj := by
    have h12 : (R.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega)]).IsChain A.C.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hRch) (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_reverse, List.head_singleton]; exact hxiR.symm)
    have h34 : (H0 ++ Qint ++ Hi).IsChain A.C.G.Adj :=
      ak3_isChain_bridge hH0ne hHine hH0ch hHich (by rw [hH0l, hHih]; exact hbr)
    have h56 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)] ++ M).IsChain A.C.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hxi1r, List.isChain_cons_cons.mpr ⟨hx0r.symm, List.isChain_singleton _⟩⟩)
        hMch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0Mh)
    have h1234 : ((R.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega)]) ++ (H0 ++ Qint ++ Hi)).IsChain A.C.G.Adj :=
      isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
          List.head_append_of_ne_nil hH0ne, hH0h]; exact hzxi.symm)
    exact isChain_append_adj_of h1234 h56 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHine),
        List.getLast_append_of_ne_nil _ hHine, hHil,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hxi1Tih.symm)
  exact A.C.contradict_of_perm1 hP hQnd hQext hperm hQch

/-- **Step 3a.2 (i) & (ii)**: Kills external bridge `b0 - Qint - y ∈ Ts[i]` when `3 ≤ i ≤ m`
(or `i = 2` with `y ≠ Ts[2].head`), `Ts[i]` is a clique, and `xs[r] ∈ Xin(Ts[0])` for ALL
`1 ≤ r < m` with `r ≠ i - 1`! -/
private lemma no_far_bridge_miss_Xin_ge2 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < (splitByX A.C.X_G P).length)
    (hclqi : ∀ u ∈ (splitByX A.C.X_G P)[i]'hi, ∀ v ∈ (splitByX A.C.X_G P)[i]'hi, u ≠ v → A.C.G.Adj u v)
    (hXin_ne : ∀ (r : ℕ), 1 ≤ r → ∀ (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length), r ≠ i - 1 →
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr))
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'hi)
    (hnot_q1_head : ¬ (i = 2 ∧ y = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi))))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  by_cases him : i = A.C.m
  · subst him
    obtain ⟨z, hz0, hzb0, hzx1⟩ := hXin_ne 1 (le_refl 1) (by omega) (by omega)
    exact A.no_far_bridge_miss_Xin_last hP hclqi hz0 hzb0 hzx1 hyi hQnd hQext hbr
  · have hilt : i < A.C.m := by omega
    by_cases hyl : y = ((splitByX A.C.X_G P)[i]'hi).getLast (A.C.Ts_ne hP _ (List.getElem_mem hi))
    · exact A.C.no_pred_bridge hP (a := 0) (b := i) (by omega) (by omega) hQnd hQext (hyl ▸ hbr)
    · by_cases hyh : y = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi))
      · have hi3 : 3 ≤ i := by by_contra h; exact hnot_q1_head ⟨by omega, hyh⟩
        obtain ⟨z, hz0, hzb0, hzx1⟩ := hXin_ne 1 (le_refl 1) (by omega) (by omega)
        exact A.no_far_bridge_miss_Xin_head hP hi3 hilt hz0 hzb0 hzx1 hQnd hQext (hyh ▸ hbr)
      · obtain ⟨z, hz0, hzb0, hzxi⟩ := hXin_ne i (by omega) (by omega) (by omega)
        exact A.no_far_bridge_miss_Xin_nonhead hP hi2 hilt hclqi hz0 hzb0 hzxi hyi hyh hQnd hQext hbr

/-- **`q = 1` Helper 1a (`vr = Ts[r].head`)**: kills bridge `u1 - Q1 - Ts[r].head` (`3 ≤ r ≤ m`) when
`xs[r - 1] ∈ Xin(Ts[0])` and `Ts[1]` is a clique. -/
private lemma q1_seg1_no_bridge_ge3_head (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {r : ℕ} (hr3 : 3 ≤ r) (hr : r < (splitByX A.C.X_G P).length)
    {z : β} (hz0 : z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hzb0 : z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hzxr1 : A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by rw [A.C.xs_len hP, A.C.Ts_len hP] at *; omega)))
    {Q1 : List β} (hQ1nd : Q1.Nodup) (hQ1ext : ∀ q ∈ Q1, q ∉ P ∧ q ≠ A.C.r₀)
    {u1 : β} {H1 : List β} (hH1 : H1 ≠ [])
    (hH1p : H1.Perm ((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)))
    (hH1ch : H1.IsChain A.C.G.Adj) (hH1l : H1.getLast hH1 = u1)
    (hH1h : H1.head hH1 = ((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)) ∨
      H1.head hH1 = ((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)))
    (hbr1 : (u1 :: (Q1 ++ [((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr))])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
  have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
  obtain ⟨M1, M, R_part, _, hM, hRp, hsp, _, _, _, _, hRph, _, hM1_eq, _, _⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := r - 1) (le_refl 1) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
        (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) :: R_part)) :=
    hPeq.trans (by simpa only [hM1_eq rfl] using hsp)
  have hT0x0 : A.C.G.Adj (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)))
      ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) :=
    adj_across_append_bj (hPsplit ▸ hP.2.1) (A.C.Ts_ne hP _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
  have ⟨hx0T1, hR1ch⟩ := ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0T1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega))
      (((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))) := by
    simpa only [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))] using hx0T1
  have hT1x1 : A.C.G.Adj (((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1)))
      ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) :=
    adj_across_append_bj hR1ch (A.C.Ts_ne hP _ (List.getElem_mem h1)) (List.cons_ne_nil _ _)
  have ⟨hx1M, hMRch⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hR1ch)
  have hx1Mh : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) (M.head hM) := by
    simpa only [List.head_append_of_ne_nil hM] using hx1M
  have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMRch
  have hMxr1 : A.C.G.Adj (M.getLast hM) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)) :=
    adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
  have hRpch : R_part.IsChain A.C.G.Adj := (ak3_isChain_cons_head_tail hRp (isChain_of_append_r_bj hMRch)).2
  have hRph_r : R_part.head hRp = ((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)) := by
    have h1' : (splitByX A.C.X_G P)[r - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[r]'hr := by congr 1; omega
    simpa only [h1'] using hRph
  have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrx1 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  have hrxr1 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  have h56 : (H1 ++ Q1 ++ R_part).IsChain A.C.G.Adj :=
    ak3_isChain_bridge hH1 hRp hH1ch hRpch (by rw [hH1l, hRph_r]; exact hbr1)
  rcases hH1h with hH1h | hH1h
  · let Q := (M.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]) ++
      (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]) ++ (H1 ++ Q1 ++ R_part)
    have hperm : Q.Perm (A.C.r₀ :: (Q1 ++ P)) := by
      rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq, hH1p.count_eq]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (M.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hMch)
          (List.isChain_cons_cons.mpr ⟨hrx1.symm, List.isChain_cons_cons.mpr ⟨hrxr1, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [List.getLast_reverse, List.head_cons]; exact hx1Mh.symm)
      have h34 : (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of hH0ch (List.isChain_singleton _) (fun _ _ => by rw [hH0l, List.head_singleton]; exact hT0x0)
      have h1234 : ((M.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]) ++
          (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)])).IsChain A.C.G.Adj :=
        isChain_append_adj_of h12 h34 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_append_of_ne_nil hH0ne, hH0h]; exact hzxr1.symm)
      exact isChain_append_adj_of h1234 h56 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH1 _),
          List.head_append_of_ne_nil hH1, hH1h]; exact hx0T1h)
    exact A.C.contradict_of_perm1 hP hQ1nd hQ1ext hperm hQch
  · let Q := (M ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]) ++
      (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]) ++ (H1 ++ Q1 ++ R_part)
    have hperm : Q.Perm (A.C.r₀ :: (Q1 ++ P)) := by
      rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
      simp only [Q, List.count_append, List.count_cons, List.count_nil, hH0p.count_eq, hH1p.count_eq]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (M ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of hMch (List.isChain_singleton _) (fun _ _ => by rw [List.head_singleton]; exact hMxr1)
      have h34 : (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of hH0ch
          (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrx1, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [hH0l, List.head_cons]; exact hT0x0)
      have h1234 : ((M ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)]) ++
          (H0 ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)])).IsChain A.C.G.Adj :=
        isChain_append_adj_of h12 h34 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_append_of_ne_nil hH0ne, hH0h]; exact hzxr1.symm)
      exact isChain_append_adj_of h1234 h56 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH1 _),
          List.head_append_of_ne_nil hH1, hH1h]; exact hT1x1.symm)
    exact A.C.contradict_of_perm1 hP hQ1nd hQ1ext hperm hQch

/-- **`q = 1` Helper 1b (`vr ≠ Ts[r].head`)**: kills bridge `u1 - Q1 - vr ∈ Ts[r]` (`3 ≤ r ≤ m`). -/
private lemma q1_seg1_no_bridge_ge3_nonhead (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (s : ℕ), 2 ≤ s → ∀ (hs : s < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs))
    {r : ℕ} (hr3 : 3 ≤ r) (hr : r < (splitByX A.C.X_G P).length)
    (hclqr : ∀ u ∈ (splitByX A.C.X_G P)[r]'hr, ∀ v ∈ (splitByX A.C.X_G P)[r]'hr, u ≠ v → A.C.G.Adj u v)
    {Qint Q1 : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hQ1nd : Q1.Nodup) (hQ1ext : ∀ q ∈ Q1, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint)
    (hbr0 : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[2]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj)
    {u1 vr : β} (hvr : vr ∈ (splitByX A.C.X_G P)[r]'hr)
    (hvrh : vr ≠ ((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)))
    {Tend : List β} (hTend : Tend ≠ [])
    (hTendp : Tend.Perm (A.C.r₀ :: (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP]; have := A.hm5; omega) ::
      (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by rw [A.C.xs_len hP]; have := A.hm5; omega) ::
      ((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega))))
    (hTendch : Tend.IsChain A.C.G.Adj) (hTendh : Tend.head hTend = u1)
    (hbr1 : (u1 :: (Q1 ++ [vr])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  have hclqr' : ∀ u ∈ ((splitByX A.C.X_G P)[r]'hr).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[r]'hr).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => hclqr u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  obtain ⟨Hr, hHrne, hHrnd, hHrch, hHrmem, hHrh, hHrl⟩ :=
    clique_chain_between_bj hclqr' (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr hvr) (Ne.symm hvrh)
  have hHrp : Hr.Perm ((splitByX A.C.X_G P)[r]'hr) := PathCore.ak3_perm_of_nodup_toFinset hHrnd (A.C.Ts_nodup hP hr) hHrmem
  have hbr1_rev : (vr :: (Q1.reverse ++ [u1])).IsChain A.C.G.Adj := by
    have h1' := isChain_reverse_of hbr1
    have hrev_eq : (u1 :: (Q1 ++ [vr])).reverse = vr :: (Q1.reverse ++ [u1]) := by
      simp [List.reverse_cons, List.reverse_append]
    rwa [hrev_eq] at h1'
  obtain ⟨M1, M, R_part, _, hM, hRp, hsp, _, _, hMh, _, hRph, _, hM1_eq, _, hR_last⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := r - 1) (le_refl 1) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
        (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) :: R_part)) :=
    hPeq.trans (by simpa only [hM1_eq rfl] using hsp)
  have hT0ch : ((splitByX A.C.X_G P)[0]'h0).IsChain A.C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have hR1ch := (ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
  have hMRch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hR1ch)).2
  have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMRch
  have hMxr1 : A.C.G.Adj (M.getLast hM) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)) :=
    adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
  have ⟨hxr1Rp, hRpch⟩ := ak3_isChain_cons_head_tail hRp (isChain_of_append_r_bj hMRch)
  have hRph_r : R_part.head hRp = ((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)) := by
    have h1' : (splitByX A.C.X_G P)[r - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[r]'hr := by congr 1; omega
    simpa only [h1'] using hRph
  by_cases hrm : r = A.C.m
  · have hRp_eq : R_part = (splitByX A.C.X_G P)[r]'hr := by
      have h1' : (splitByX A.C.X_G P)[(P.filter (fun u => decide (u ∈ A.C.X_G))).length]'(by omega) = (splitByX A.C.X_G P)[r]'hr := by
        congr 1; omega
      simpa only [h1'] using hR_last (by omega)
    have hPsplit' : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
        (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
          (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) :: ((splitByX A.C.X_G P)[r]'hr))) := hRp_eq ▸ hPsplit
    let Q := ((((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M) ++ ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr)) ++
      Q1.reverse ++ Tend
    have hperm : Q.Perm (A.C.r₀ :: (Qint ++ (Q1 ++ P))) := by
      rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit']
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hHrp.count_eq, hTendp.count_eq]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M).IsChain A.C.G.Adj :=
        ak3_isChain_bridge (A.C.Ts_ne hP _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr0)
      have h34 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr).IsChain A.C.G.Adj :=
        isChain_append_adj_of (List.isChain_singleton _) hHrch
          (fun _ _ => by rw [List.getLast_singleton, hHrh, ← hRph_r]; exact hxr1Rp)
      have h1234 : ((((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M) ++
          ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr)).IsChain A.C.G.Adj :=
        isChain_append_adj_of h12 h34 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxr1)
      exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHrne))
        hTend h1234 hTendch (by
          rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHrne),
            List.getLast_append_of_ne_nil _ hHrne, hHrl, hTendh]; exact hbr1_rev)
    exact A.C.contradict_of_perm hP hQnd hQext hQ1nd hQ1ext hperm hQch
  · obtain ⟨z, hz0, hzb0, hzxr⟩ := hXin_ge2 r (by omega) (by omega)
    obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
      clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
    have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
    obtain ⟨_, _, hsp_r1, _, _, _, _, _, _⟩ := ak3_split_one hlen (A.C.Ts_ne hP) (i := r - 1) (by omega)
    have hRp_def : R_part = interleave ((splitByX A.C.X_G P).drop r) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop r) := by
      have hPa1 : P = (((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          ((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) :: M) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) :: R_part := by
        simpa [List.append_assoc] using hPsplit
      have hPa2 : P = interleave ((splitByX A.C.X_G P).take r) ((P.filter (fun u => decide (u ∈ A.C.X_G))).take (r - 1)) ++
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) ::
            interleave ((splitByX A.C.X_G P).drop r) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop r) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hPeq.trans hsp_r1
      have h1' := hPa1.symm.trans hPa2
      rw [PathCore.ak3_prefix_eq_of_pivot (fun hm => (List.nodup_append.mp (hPa1 ▸ hP.1)).2.2 _ hm _ List.mem_cons_self rfl)
        (fun hm => (List.nodup_append.mp (hPa2 ▸ hP.1)).2.2 _ hm _ List.mem_cons_self rfl) h1'] at h1'
      exact (List.cons.inj (List.append_cancel_left h1')).2
    let TsR := (splitByX A.C.X_G P).drop r; let xsR := (P.filter (fun u => decide (u ∈ A.C.X_G))).drop r
    have hR_len : TsR.length = xsR.length + 1 := by simp [TsR, xsR]; omega
    have hR_ne : ∀ T ∈ TsR, T ≠ [] := fun T hT => A.C.Ts_ne hP T (List.mem_of_mem_drop hT)
    have h0R : 0 < xsR.length := by simp [xsR]; omega
    obtain ⟨_, hRr, hspR, _, _, _, _, hR0, _⟩ := ak3_split_one hR_len hR_ne h0R
    let R_r := interleave (TsR.drop 1) (xsR.drop 1)
    have hRp_eq : R_part = ((splitByX A.C.X_G P)[r]'hr) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega) :: R_r :=
      hRp_def.trans (by simpa only [R_r, hR0 rfl, show TsR[0]'(by omega) = (splitByX A.C.X_G P)[r]'hr by simp [TsR],
        show xsR[0]'h0R = (P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega) by simp [xsR]] using hspR)
    have hPsplit' : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
        (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
          (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega) ::
            (((splitByX A.C.X_G P)[r]'hr) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega) :: R_r))) :=
      hRp_eq ▸ hPsplit
    have ⟨hxrRr, hRrch⟩ := ak3_isChain_cons_head_tail hRr (isChain_of_append_r_bj (hRp_eq ▸ hRpch))
    let Q := (((R_r.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega)]) ++ (H0 ++ Qint ++ M)) ++
      ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr)) ++ Q1.reverse ++ Tend
    have hperm : Q.Perm (A.C.r₀ :: (Qint ++ (Q1 ++ P))) := by
      rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit']
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil,
        hH0p.count_eq, hHrp.count_eq, hTendp.count_eq]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (R_r.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hRrch) (List.isChain_singleton _)
          (fun _ _ => by rw [List.getLast_reverse, List.head_singleton]; exact hxrRr.symm)
      have h34 : (H0 ++ Qint ++ M).IsChain A.C.G.Adj :=
        ak3_isChain_bridge hH0ne hM hH0ch hMch (by rw [hH0l, hMh]; exact hbr0)
      have h56 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr).IsChain A.C.G.Adj :=
        isChain_append_adj_of (List.isChain_singleton _) hHrch
          (fun _ _ => by rw [List.getLast_singleton, hHrh, ← hRph_r]; exact hxr1Rp)
      have h1234 : ((R_r.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega)]) ++ (H0 ++ Qint ++ M)).IsChain A.C.G.Adj :=
        isChain_append_adj_of h12 h34 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
            List.head_append_of_ne_nil hH0ne, hH0h]; exact hzxr.symm)
      have h123456 : (((R_r.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'(by omega)]) ++ (H0 ++ Qint ++ M)) ++
          ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[r - 1]'(by omega)] ++ Hr)).IsChain A.C.G.Adj :=
        isChain_append_adj_of h1234 h56 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hM),
            List.getLast_append_of_ne_nil _ hM,
            List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxr1)
      exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHrne))
        hTend h123456 hTendch (by
          rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHrne),
            List.getLast_append_of_ne_nil _ hHrne, hHrl, hTendh]; exact hbr1_rev)
    exact A.C.contradict_of_perm hP hQnd hQext hQ1nd hQ1ext hperm hQch

/-- **`q = 1` Helper 1**: Under `b0 - Qint - Ts[2].head`, `xs[2..m-1] ∈ Xin(Ts[0])`, `Ts[1]` and
`Ts[3..m]` cliques, no external bridge `Q1` (disjoint from `P, r₀, Qint`) connects `Ts[1]` to
`Ts[r]` (`3 ≤ r ≤ m`). -/
private lemma q1_seg1_no_bridge_ge3 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (s : ℕ), 2 ≤ s → ∀ (hs : s < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs))
    (hclq1 : ∀ u ∈ (splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega),
      ∀ v ∈ (splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega), u ≠ v → A.C.G.Adj u v)
    {r : ℕ} (hr3 : 3 ≤ r) (hr : r < (splitByX A.C.X_G P).length)
    (hclqr : ∀ u ∈ (splitByX A.C.X_G P)[r]'hr, ∀ v ∈ (splitByX A.C.X_G P)[r]'hr, u ≠ v → A.C.G.Adj u v)
    {Qint Q1 : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hQ1nd : Q1.Nodup) (hQ1ext : ∀ q ∈ Q1, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint)
    (hbr0 : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[2]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj)
    {u1 vr : β} (hu1 : u1 ∈ (splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega))
    (hvr : vr ∈ (splitByX A.C.X_G P)[r]'hr)
    (hbr1 : (u1 :: (Q1 ++ [vr])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hclq1' : ∀ u ∈ ((splitByX A.C.X_G P)[1]'h1).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[1]'h1).toFinset, u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => hclq1 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
  have hH1_choice : ∃ (H1 : List β) (hH1 : H1 ≠ []), H1.Perm ((splitByX A.C.X_G P)[1]'h1) ∧ H1.IsChain A.C.G.Adj ∧
      H1.getLast hH1 = u1 ∧
      (H1.head hH1 = ((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1)) ∨
        H1.head hH1 = ((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1))) := by
    by_cases huh : u1 = ((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))
    · by_cases hul : u1 = ((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1))
      · exact ⟨(splitByX A.C.X_G P)[1]'h1, A.C.Ts_ne hP _ (List.getElem_mem h1), List.Perm.refl _,
          A.C.Ts_chain hP h1, hul.symm, Or.inl rfl⟩
      · obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, hH1h, hH1l⟩ :=
          clique_chain_between_bj hclq1' (List.mem_toFinset.mpr (List.getLast_mem _)) (List.mem_toFinset.mpr hu1) (Ne.symm hul)
        exact ⟨H1, hH1ne, PathCore.ak3_perm_of_nodup_toFinset hH1nd (A.C.Ts_nodup hP h1) hH1mem, hH1ch, hH1l, Or.inr hH1h⟩
    · obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, hH1h, hH1l⟩ :=
        clique_chain_between_bj hclq1' (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr hu1) (Ne.symm huh)
      exact ⟨H1, hH1ne, PathCore.ak3_perm_of_nodup_toFinset hH1nd (A.C.Ts_nodup hP h1) hH1mem, hH1ch, hH1l, Or.inl hH1h⟩
  obtain ⟨H1, hH1, hH1p, hH1ch, hH1l, hH1h⟩ := hH1_choice
  by_cases hvrh : vr = ((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr))
  · obtain ⟨z, hz0, hzb0, hzxr1⟩ := hXin_ge2 (r - 1) (by omega) (by omega)
    exact A.q1_seg1_no_bridge_ge3_head hP hr3 hr hz0 hzb0 hzxr1 hQ1nd
      (fun q hq => ⟨(hQ1ext q hq).1, (hQ1ext q hq).2.1⟩) hH1 hH1p hH1ch hH1l hH1h (hvrh ▸ hbr1)
  · have hx0r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) A.C.r₀ :=
      ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
    have hrx1 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) :=
      (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
    have ⟨_, hAdj⟩ := interleave_isChain_props (splitByX_length A.C.X_G P) (A.C.Ts_ne hP)
      ((interleave_splitByX A.C.X_G P).symm ▸ hP.2.1)
    have hx0T1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega))
        (((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))) :=
      (hAdj 0 (by omega)).2
    have hT1x1 : A.C.G.Adj (((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1)))
        ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) :=
      (hAdj 1 (by omega)).1
    rcases hH1h with hH1h | hH1h
    · let Tend := H1.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)]
      have hTend : Tend ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hTendp : Tend.Perm (A.C.r₀ :: (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) :: ((splitByX A.C.X_G P)[1]'h1)) := by
        rw [List.perm_iff_count]; intro u
        simp only [Tend, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH1p.count_eq]; ring
      have hTendch : Tend.IsChain A.C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hH1ch)
          (List.isChain_cons_cons.mpr ⟨hx0r, List.isChain_cons_cons.mpr ⟨hrx1, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [List.getLast_reverse, hH1h, List.head_cons]; exact hx0T1h.symm)
      have hTendh : Tend.head hTend = u1 := by
        have hH1r : H1.reverse ≠ [] := by simp [hH1]
        simp only [Tend, List.head_append_of_ne_nil hH1r, List.head_reverse, hH1l]
      exact A.q1_seg1_no_bridge_ge3_nonhead hP hXin_ge2 hr3 hr hclqr hQnd hQext hQ1nd hQ1ext hbr0 hvr hvrh
        hTend hTendp hTendch hTendh hbr1
    · let Tend := H1.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]
      have hTend : Tend ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hTendp : Tend.Perm (A.C.r₀ :: (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) :: ((splitByX A.C.X_G P)[1]'h1)) := by
        rw [List.perm_iff_count]; intro u
        simp only [Tend, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH1p.count_eq]; ring
      have hTendch : Tend.IsChain A.C.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hH1ch)
          (List.isChain_cons_cons.mpr ⟨hrx1.symm, List.isChain_cons_cons.mpr ⟨hx0r.symm, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [List.getLast_reverse, hH1h, List.head_cons]; exact hT1x1)
      have hTendh : Tend.head hTend = u1 := by
        have hH1r : H1.reverse ≠ [] := by simp [hH1]
        simp only [Tend, List.head_append_of_ne_nil hH1r, List.head_reverse, hH1l]
      exact A.q1_seg1_no_bridge_ge3_nonhead hP hXin_ge2 hr3 hr hclqr hQnd hQext hQ1nd hQ1ext hbr0 hvr hvrh
        hTend hTendp hTendch hTendh hbr1

/-- **`q = 1` Helper 2**: Under `b0 - Qint - Ts[2].head` and `xs[2..m-1] ∈ Xin(Ts[0])`, no path
`xs[0] - Qw - z ∈ Ts[s]` (`3 ≤ s ≤ m`, `Qw` disjoint from `P, r₀, Qint`, `Ts[s]` clique) exists! -/
private lemma q1_x0_no_path_to_tail (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (s : ℕ), 2 ≤ s → ∀ (hs : s < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs))
    {s : ℕ} (hs3 : 3 ≤ s) (hs : s < (splitByX A.C.X_G P).length)
    (hclqs : ∀ u ∈ (splitByX A.C.X_G P)[s]'hs, ∀ v ∈ (splitByX A.C.X_G P)[s]'hs, u ≠ v → A.C.G.Adj u v)
    {Qint Qw : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hQwnd : Qw.Nodup) (hQwext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint)
    (hbr0 : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[2]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj)
    {z : β} (hzs : z ∈ (splitByX A.C.X_G P)[s]'hs)
    (hbrw : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP]; have := A.hm5; omega) ::
      (Qw ++ [z])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hlen : (splitByX A.C.X_G P).length = (P.filter (fun u => decide (u ∈ A.C.X_G))).length + 1 := splitByX_length A.C.X_G P
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun u => decide (u ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  obtain ⟨M1, M, R_part, _, hM, hRp, hsp, _, _, hMh, _, hRph, _, hM1_eq, _, hR_last⟩ :=
    PathCore.ak3_split_zero_ab hlen (A.C.Ts_ne hP) (a := 1) (b := s - 1) (le_refl 1) (by omega) (by omega)
  have hPsplit : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
      (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
        (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega) :: R_part)) :=
    hPeq.trans (by simpa only [hM1_eq rfl] using hsp)
  have hT0ch : ((splitByX A.C.X_G P)[0]'h0).IsChain A.C.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨hx0T1, hR1ch⟩ := ak3_isChain_cons_head_tail
    (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _) (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hx0T1h : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega))
      (((splitByX A.C.X_G P)[1]'h1).head (A.C.Ts_ne hP _ (List.getElem_mem h1))) := by
    simpa only [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))] using hx0T1
  have hT1ch : ((splitByX A.C.X_G P)[1]'h1).IsChain A.C.G.Adj := isChain_of_append_l_bj hR1ch
  have hT1x1 : A.C.G.Adj (((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1)))
      ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) :=
    adj_across_append_bj hR1ch (A.C.Ts_ne hP _ (List.getElem_mem h1)) (List.cons_ne_nil _ _)
  have hMRch := (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hR1ch)).2
  have hMch : M.IsChain A.C.G.Adj := isChain_of_append_l_bj hMRch
  have hMxs1 : A.C.G.Adj (M.getLast hM) ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)) :=
    adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
  have ⟨hxs1Rp, hRpch⟩ := ak3_isChain_cons_head_tail hRp (isChain_of_append_r_bj hMRch)
  have hRph_s : R_part.head hRp = ((splitByX A.C.X_G P)[s]'hs).head (A.C.Ts_ne hP _ (List.getElem_mem hs)) := by
    have h1' : (splitByX A.C.X_G P)[s - 1 + 1]'(by omega) = (splitByX A.C.X_G P)[s]'hs := by congr 1; omega
    simpa only [h1'] using hRph
  have hbrw_rev : (z :: (Qw.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)])).IsChain A.C.G.Adj := by
    have h1' := isChain_reverse_of hbrw
    have heq : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) :: (Qw ++ [z])).reverse =
        z :: (Qw.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]) := by
      simp [List.reverse_cons, List.reverse_append]
    rwa [heq] at h1'
  have hx1r : A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) A.C.r₀ :=
    ((A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))).symm
  have hrxs1 : A.C.G.Adj A.C.r₀ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)) :=
    (A.C.hr₀_adj _).mpr ((A.C.xs_mem hP _).mp (List.getElem_mem _))
  by_cases hzh : z = ((splitByX A.C.X_G P)[s]'hs).head (A.C.Ts_ne hP _ (List.getElem_mem hs))
  · -- Formula Q1-A: `(R_part.reverse ++ Qw.reverse ++ [xs[0]]) ++ (Ts[1] ++ [xs[1], r₀, xs[s-1]]) ++ (M.reverse ++ Qint.reverse ++ Ts[0].reverse)`
    have hbr0_rev : (M.reverse.getLast (by simp [hM]) ::
        (Qint.reverse ++ [((splitByX A.C.X_G P)[0]'h0).reverse.head (by simp [A.C.Ts_ne hP _ (List.getElem_mem h0)])])).IsChain A.C.G.Adj := by
      have h1' := isChain_reverse_of hbr0
      have heq : (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ::
          (Qint ++ [((splitByX A.C.X_G P)[2]'(by omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _))])).reverse =
          M.reverse.getLast (by simp [hM]) ::
            (Qint.reverse ++ [((splitByX A.C.X_G P)[0]'h0).reverse.head (by simp [A.C.Ts_ne hP _ (List.getElem_mem h0)])]) := by
        simp [List.reverse_cons, List.reverse_append, hMh]
      rwa [heq] at h1'
    let Q := (R_part.reverse ++ Qw.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]) ++
      (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)]) ++
      (M.reverse ++ Qint.reverse ++ ((splitByX A.C.X_G P)[0]'h0).reverse)
    have hperm : Q.Perm (A.C.r₀ :: (Qint ++ (Qw ++ P))) := by
      rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit]
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; ring
    have hQch : Q.IsChain A.C.G.Adj := by
      have h12 : (R_part.reverse ++ Qw.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]).IsChain A.C.G.Adj :=
        ak3_isChain_bridge (by simp [hRp]) (List.cons_ne_nil _ _) (isChain_reverse_of hRpch) (List.isChain_singleton _)
          (by rw [List.getLast_reverse, hRph_s, ← hzh, List.head_singleton]; exact hbrw_rev)
      have h34 : (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
          (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)]).IsChain A.C.G.Adj :=
        isChain_append_adj_of hT1ch
          (List.isChain_cons_cons.mpr ⟨hx1r, List.isChain_cons_cons.mpr ⟨hrxs1, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [List.head_cons]; exact hT1x1)
      have h56 : (M.reverse ++ Qint.reverse ++ ((splitByX A.C.X_G P)[0]'h0).reverse).IsChain A.C.G.Adj :=
        ak3_isChain_bridge (by simp [hM]) (by simp [A.C.Ts_ne hP _ (List.getElem_mem h0)])
          (isChain_reverse_of hMch) (isChain_reverse_of hT0ch) hbr0_rev
      have h1234 : ((R_part.reverse ++ Qw.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)]) ++
          (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀,
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)])).IsChain A.C.G.Adj :=
        isChain_append_adj_of h12 h34 (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))]; exact hx0T1h)
      exact isChain_append_adj_of h1234 h56 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (by simp [hM]) _),
          List.head_append_of_ne_nil (by simp [hM]), List.head_reverse]; exact hMxs1.symm)
    exact A.C.contradict_of_perm hP hQnd hQext hQwnd hQwext hperm hQch
  · have hclqs' : ∀ u ∈ ((splitByX A.C.X_G P)[s]'hs).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[s]'hs).toFinset, u ≠ v → A.C.G.Adj u v :=
      fun u hu v hv huv => hclqs u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
    obtain ⟨Hs, hHsne, hHsnd, hHsch, hHsmem, hHsh, hHsl⟩ :=
      clique_chain_between_bj hclqs' (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr hzs) (Ne.symm hzh)
    have hHsp : Hs.Perm ((splitByX A.C.X_G P)[s]'hs) := PathCore.ak3_perm_of_nodup_toFinset hHsnd (A.C.Ts_nodup hP hs) hHsmem
    have hTail_ch : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
        (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀])).IsChain A.C.G.Adj :=
      ak3_isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1)) _)
        (by rw [List.head_append_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h1))]; exact hx0T1h)
        (isChain_append_adj_of hT1ch (List.isChain_cons_cons.mpr ⟨hx1r, List.isChain_singleton _⟩)
          (fun _ _ => by rw [List.head_cons]; exact hT1x1))
    by_cases hsm : s = A.C.m
    · -- Formula Q1-B (`s = m`): `((Ts[0] ++ Qint ++ M) ++ ([xs[m-1]] ++ Hs)) ++ Qw.reverse ++ (xs[0] :: (Ts[1] ++ [xs[1], r₀]))`
      have hRp_eq : R_part = (splitByX A.C.X_G P)[s]'hs := by
        have h1' : (splitByX A.C.X_G P)[(P.filter (fun u => decide (u ∈ A.C.X_G))).length]'(by omega) = (splitByX A.C.X_G P)[s]'hs := by
          congr 1; omega
        simpa only [h1'] using hR_last (by omega)
      have hPsplit' : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
            (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega) :: ((splitByX A.C.X_G P)[s]'hs))) := hRp_eq ▸ hPsplit
      let Q := ((((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M) ++ ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs)) ++
        Qw.reverse ++ ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀]))
      have hperm : Q.Perm (A.C.r₀ :: (Qint ++ (Qw ++ P))) := by
        rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit']
        simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hHsp.count_eq]; ring
      have hQch : Q.IsChain A.C.G.Adj := by
        have h12 : (((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M).IsChain A.C.G.Adj :=
          ak3_isChain_bridge (A.C.Ts_ne hP _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr0)
        have h34 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs).IsChain A.C.G.Adj :=
          isChain_append_adj_of (List.isChain_singleton _) hHsch
            (fun _ _ => by rw [List.getLast_singleton, hHsh, ← hRph_s]; exact hxs1Rp)
        have h1234 : ((((splitByX A.C.X_G P)[0]'h0) ++ Qint ++ M) ++
            ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs)).IsChain A.C.G.Adj :=
          isChain_append_adj_of h12 h34 (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxs1)
        exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHsne))
          (List.cons_ne_nil _ _) h1234 hTail_ch (by
            rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHsne),
              List.getLast_append_of_ne_nil _ hHsne, hHsl, List.head_cons]; exact hbrw_rev)
      exact A.C.contradict_of_perm hP hQnd hQext hQwnd hQwext hperm hQch
    · -- Formula Q1-C (`3 ≤ s < m`): use `xs[s] ∈ Xin(Ts[0])`!
      have hclq0 : ∀ u ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, ∀ v ∈ ((splitByX A.C.X_G P)[0]'h0).toFinset, u ≠ v → A.C.G.Adj u v :=
        fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv
      obtain ⟨z0, hz0, hzb0, hz0xs⟩ := hXin_ge2 s (by omega) (by omega)
      obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
        clique_chain_between_bj hclq0 (List.mem_toFinset.mpr hz0) (List.mem_toFinset.mpr (List.getLast_mem _)) hzb0
      have hH0p : H0.Perm ((splitByX A.C.X_G P)[0]'h0) := PathCore.ak3_perm_of_nodup_toFinset hH0nd (A.C.Ts_nodup hP h0) hH0mem
      obtain ⟨_, _, hsp_s1, _, _, _, _, _, _⟩ := ak3_split_one hlen (A.C.Ts_ne hP) (i := s - 1) (by omega)
      have hRp_def : R_part = interleave ((splitByX A.C.X_G P).drop s) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop s) := by
        have hPa1 : P = (((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
            ((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) :: M) ++
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega) :: R_part := by
          simpa [List.append_assoc] using hPsplit
        have hPa2 : P = interleave ((splitByX A.C.X_G P).take s) ((P.filter (fun u => decide (u ∈ A.C.X_G))).take (s - 1)) ++
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega) ::
              interleave ((splitByX A.C.X_G P).drop s) ((P.filter (fun u => decide (u ∈ A.C.X_G))).drop s) := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using hPeq.trans hsp_s1
        have h1' := hPa1.symm.trans hPa2
        rw [PathCore.ak3_prefix_eq_of_pivot (fun hm => (List.nodup_append.mp (hPa1 ▸ hP.1)).2.2 _ hm _ List.mem_cons_self rfl)
          (fun hm => (List.nodup_append.mp (hPa2 ▸ hP.1)).2.2 _ hm _ List.mem_cons_self rfl) h1'] at h1'
        exact (List.cons.inj (List.append_cancel_left h1')).2
      let TsR := (splitByX A.C.X_G P).drop s; let xsR := (P.filter (fun u => decide (u ∈ A.C.X_G))).drop s
      have hR_len : TsR.length = xsR.length + 1 := by simp [TsR, xsR]; omega
      have hR_ne : ∀ T ∈ TsR, T ≠ [] := fun T hT => A.C.Ts_ne hP T (List.mem_of_mem_drop hT)
      have h0R : 0 < xsR.length := by simp [xsR]; omega
      obtain ⟨_, hRs, hspR, _, _, _, _, hR0, _⟩ := ak3_split_one hR_len hR_ne h0R
      let R_s := interleave (TsR.drop 1) (xsR.drop 1)
      have hRp_eq : R_part = ((splitByX A.C.X_G P)[s]'hs) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega) :: R_s :=
        hRp_def.trans (by simpa only [R_s, hR0 rfl, show TsR[0]'(by omega) = (splitByX A.C.X_G P)[s]'hs by simp [TsR],
          show xsR[0]'h0R = (P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega) by simp [xsR]] using hspR)
      have hPsplit' : P = ((splitByX A.C.X_G P)[0]'h0) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (((splitByX A.C.X_G P)[1]'h1) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) ::
            (M ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega) ::
              (((splitByX A.C.X_G P)[s]'hs) ++ (P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega) :: R_s))) :=
        hRp_eq ▸ hPsplit
      have ⟨hxsRs, hRsch⟩ := ak3_isChain_cons_head_tail hRs (isChain_of_append_r_bj (hRp_eq ▸ hRpch))
      let Q := (((R_s.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega)]) ++ (H0 ++ Qint ++ M)) ++
        ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs)) ++ Qw.reverse ++
        ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ::
          (((splitByX A.C.X_G P)[1]'h1) ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega), A.C.r₀]))
      have hperm : Q.Perm (A.C.r₀ :: (Qint ++ (Qw ++ P))) := by
        rw [List.perm_iff_count]; intro u; conv_rhs => rw [hPsplit']
        simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil, hH0p.count_eq, hHsp.count_eq]; ring
      have hQch : Q.IsChain A.C.G.Adj := by
        have h12 : (R_s.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega)]).IsChain A.C.G.Adj :=
          isChain_append_adj_of (isChain_reverse_of hRsch) (List.isChain_singleton _)
            (fun _ _ => by rw [List.getLast_reverse, List.head_singleton]; exact hxsRs.symm)
        have h34 : (H0 ++ Qint ++ M).IsChain A.C.G.Adj :=
          ak3_isChain_bridge hH0ne hM hH0ch hMch (by rw [hH0l, hMh]; exact hbr0)
        have h56 : ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs).IsChain A.C.G.Adj :=
          isChain_append_adj_of (List.isChain_singleton _) hHsch
            (fun _ _ => by rw [List.getLast_singleton, hHsh, ← hRph_s]; exact hxs1Rp)
        have h1234 : ((R_s.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega)]) ++ (H0 ++ Qint ++ M)).IsChain A.C.G.Adj :=
          isChain_append_adj_of h12 h34 (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
              List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hH0ne _),
              List.head_append_of_ne_nil hH0ne, hH0h]; exact hz0xs.symm)
        have h123456 : (((R_s.reverse ++ [(P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega)]) ++ (H0 ++ Qint ++ M)) ++
            ([(P.filter (fun u => decide (u ∈ A.C.X_G)))[s - 1]'(by omega)] ++ Hs)).IsChain A.C.G.Adj :=
          isChain_append_adj_of h1234 h56 (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hM),
              List.getLast_append_of_ne_nil _ hM,
              List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hMxs1)
        exact ak3_isChain_bridge (List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHsne))
          (List.cons_ne_nil _ _) h123456 hTail_ch (by
            rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hHsne),
              List.getLast_append_of_ne_nil _ hHsne, hHsl, List.head_cons]; exact hbrw_rev)
      exact A.C.contradict_of_perm hP hQnd hQext hQwnd hQwext hperm hQch

/-- Tiny reusable helper: a nonempty `G`-chain inside `S` gives reachability in `G.induce S`. -/
private lemma ak3_reachable_induce_of_chain {γ : Type*} {G : SimpleGraph γ} {S : Set γ} {L : List γ}
    (hL : L ≠ []) (hch : L.IsChain G.Adj) (hsub : ∀ v ∈ L, v ∈ S) :
    (G.induce S).Reachable ⟨L.head hL, hsub _ (List.head_mem hL)⟩ ⟨L.getLast hL, hsub _ (List.getLast_mem hL)⟩ := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      have h1 : (G.induce S).Adj ⟨a, hsub a List.mem_cons_self⟩ ⟨b, hsub b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hab
      have h2 := ih (List.cons_ne_nil b s) hrest (fun v hv => hsub v (List.mem_cons_of_mem a hv))
      simpa only [List.head_cons, List.getLast_cons (List.cons_ne_nil b s)] using h1.reachable.trans h2

/-- Any two vertices in a `G`-chain are reachable in `G`. -/
private lemma ak3_reachable_mem_of_chain {γ : Type*} {G : SimpleGraph γ} {L : List γ}
    (hch : L.IsChain G.Adj) {u v : γ} (hu : u ∈ L) (hv : v ∈ L) : G.Reachable u v := by
  induction L generalizing u v with
  | nil => exact (List.not_mem_nil hu).elim
  | cons a t ih =>
    cases t with
    | nil =>
      rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      rcases List.mem_cons.mp hu with rfl | hut <;> rcases List.mem_cons.mp hv with rfl | hvt
      · exact SimpleGraph.Reachable.refl _
      · exact hab.reachable.trans (ih hrest List.mem_cons_self hvt)
      · exact (ih hrest hut List.mem_cons_self).trans hab.symm.reachable
      · exact ih hrest hut hvt

/-- Mapping a chain in `G.induce S` via `Subtype.val` yields a chain in `G`. -/
private lemma ak3_isChain_map_val {γ : Type*} {G : SimpleGraph γ} {S : Set γ} {L : List S}
    (hch : L.IsChain (G.induce S).Adj) : (L.map Subtype.val).IsChain G.Adj := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton _
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

/-- Shortest bridge in a graph `H` between sets `S` and `T`: produces a `Nodup` `H`-chain from
some `u0 ∈ S` to some `u1 ∈ T` whose strict interior vertices avoid both `S` and `T`. -/
private lemma ak3_shortest_bridge_induce {γ : Type*} [DecidableEq γ] {H : SimpleGraph γ}
    {S T : Set γ} {a b : γ} (hreach : H.Reachable a b) (ha : a ∈ S) (hb : b ∈ T) :
    ∃ (u0 : γ) (_ : u0 ∈ S) (u1 : γ) (_ : u1 ∈ T) (L : List γ),
      L.Nodup ∧ L.IsChain H.Adj ∧ ∃ (hL : L ≠ []), L.head hL = u0 ∧ L.getLast hL = u1 ∧
      (∀ w ∈ L, w ≠ u0 → w ≠ u1 → w ∉ S ∧ w ∉ T) := by
  classical
  have hex : ∃ n : ℕ, ∃ (L : List γ) (hL : L ≠ []), L.length = n ∧ L.Nodup ∧ L.IsChain H.Adj ∧
      L.head hL ∈ S ∧ L.getLast hL ∈ T := by
    obtain ⟨W⟩ := hreach
    let P := W.toPath
    have hL : P.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
    refine ⟨P.1.support.length, P.1.support, hL, rfl, P.2.support_nodup, P.1.isChain_adj_support, ?_, ?_⟩
    · simpa [SimpleGraph.Walk.head_support] using ha
    · simpa [SimpleGraph.Walk.getLast_support] using hb
  obtain ⟨L, hL, hlen, hnd, hch, hLhS, hLlT⟩ := Nat.find_spec hex
  refine ⟨L.head hL, hLhS, L.getLast hL, hLlT, L, hnd, hch, hL, rfl, rfl, fun w hw hw0 hw1 => ⟨fun hwS => ?_, fun hwT => ?_⟩⟩
  · obtain ⟨A, B, hLeq⟩ := List.append_of_mem hw
    have hAne : A ≠ [] := fun h => hw0 (by simp only [hLeq, h, List.nil_append, List.head_cons])
    have hLt : (w :: B).length < Nat.find hex := by
      rw [← hlen, hLeq, List.length_append, List.length_cons]; have := List.length_pos_of_ne_nil hAne; omega
    have hnd' : (w :: B).Nodup := (List.nodup_append.mp (hLeq ▸ hnd)).2.1
    have hch' : (w :: B).IsChain H.Adj := isChain_of_append_r_bj (hLeq ▸ hch)
    have hl' : (w :: B).getLast (List.cons_ne_nil _ _) = L.getLast hL := by
      simp only [hLeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact Nat.find_min hex hLt ⟨w :: B, List.cons_ne_nil _ _, rfl, hnd', hch', hwS, hl' ▸ hLlT⟩
  · obtain ⟨A, B, hLeq⟩ := List.append_of_mem hw
    have hBne : B ≠ [] := fun h => hw1 (by
      simp only [hLeq, h, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton])
    have hLt : (A ++ [w]).length < Nat.find hex := by
      have h1 := congrArg List.length hLeq
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
      have := List.length_pos_of_ne_nil hBne; omega
    have hLeq' : L = (A ++ [w]) ++ B := by rw [hLeq]; simp
    have hnd' : (A ++ [w]).Nodup := (List.nodup_append.mp (hLeq' ▸ hnd)).1
    have hch' : (A ++ [w]).IsChain H.Adj := isChain_of_append_l_bj (hLeq' ▸ hch)
    have hAw : A ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hh' : (A ++ [w]).head hAw = L.head hL := by simp only [hLeq', List.head_append_of_ne_nil hAw]
    have hl' : (A ++ [w]).getLast hAw = w := List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    exact Nat.find_min hex hLt ⟨A ++ [w], hAw, rfl, hnd', hch', hh' ▸ hLhS, by rw [hl']; exact hwT⟩

/-- If `u ∈ P` and `u ∉ X_G`, then `u` belongs to some segment `Ts[j]`. -/
private lemma mem_Ts_of_mem_P (A : CaseACore β) {P : List β} (hP : A.C.IsValid P) {u : β}
    (huP : u ∈ P) (huX : u ∉ A.C.X_G) :
    ∃ (j : ℕ) (hj : j < (splitByX A.C.X_G P).length), u ∈ (splitByX A.C.X_G P)[j]'hj := by
  have hPeq : P = interleave (splitByX A.C.X_G P) (P.filter (fun v => decide (v ∈ A.C.X_G))) :=
    (interleave_splitByX A.C.X_G P).symm
  rcases (mem_interleave (splitByX_length A.C.X_G P) u).mp (hPeq ▸ huP) with ⟨T, hT, huT⟩ | hux
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT; exact ⟨j, hj, huT⟩
  · exact (huX ((A.C.xs_mem hP u).mp hux)).elim

/-- **Step 3a.2 (`q = 1`, `i = 2`, `y = Ts[2].head`)**: kills `b0 - Qint - Ts[2].head` when
`xs[2..m-1] ∈ Xin(Ts[0])`! Rotates at `xs[2]` to obtain `P2` with `Ts2[0] = Ts[2].reverse`,
proving both `xs[0]` and `xs[1]` miss a component `D(Ts[r])` (`r ∈ {3, 4}` avoiding `y_exc`). -/
private lemma no_far_bridge_q1 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (hXin_ge2 : ∀ (s : ℕ), 2 ≤ s → ∀ (hs : s < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr0 : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast (A.C.Ts_ne hP _ (List.getElem_mem _)) ::
      (Qint ++ [((splitByX A.C.X_G P)[2]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head
        (A.C.Ts_ne hP _ (List.getElem_mem _))])).IsChain A.C.G.Adj) : False := by
  classical
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have h2 : 2 < (splitByX A.C.X_G P).length := by omega
  -- `Ts[2].head ≠ Ts[2].getLast` (else F6 kills immediately!), so `2 ≤ Ts[2].length`!
  have hT2_hl : ((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2)) ≠
      ((splitByX A.C.X_G P)[2]'h2).getLast (A.C.Ts_ne hP _ (List.getElem_mem h2)) := fun heq =>
    A.C.no_pred_bridge hP (a := 0) (b := 2) (by omega) (by omega) hQnd hQext (heq ▸ hbr0)
  have hT2_len2 : 2 ≤ ((splitByX A.C.X_G P)[2]'h2).length := by
    by_contra hlt
    have h1' : ((splitByX A.C.X_G P)[2]'h2).length = 1 := by
      have := List.length_pos_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h2)); omega
    rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h2)) with ⟨u, t, hut⟩
    cases t with
    | nil => exact hT2_hl (by simp only [hut, List.head_cons, List.getLast_singleton])
    | cons _ _ => rw [hut] at h1'; simp at h1'
  -- All segments `Ts[0..m]` are cliques!
  have hclq0 : ∀ u ∈ (splitByX A.C.X_G P)[0]'h0, ∀ v ∈ (splitByX A.C.X_G P)[0]'h0, u ≠ v → A.C.G.Adj u v :=
    A.C.front_clique_of_alpha A.hα_r₀ hP
  have hclq1 : ∀ u ∈ (splitByX A.C.X_G P)[1]'h1, ∀ v ∈ (splitByX A.C.X_G P)[1]'h1, u ≠ v → A.C.G.Adj u v :=
    A.seg1_clique_of_all_ge2_Xin hP hXin_ge2
  have hclq_ge2 : ∀ (r : ℕ) (hr2 : 2 ≤ r) (hr : r < (splitByX A.C.X_G P).length),
      ∀ u ∈ (splitByX A.C.X_G P)[r]'hr, ∀ v ∈ (splitByX A.C.X_G P)[r]'hr, u ≠ v → A.C.G.Adj u v := by
    intro r hr2 hr
    by_cases hrm : r = A.C.m
    · have hPrev := A.C.reverse_valid hP
      have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP
      have hrev0 : (splitByX A.C.X_G P.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) = ((splitByX A.C.X_G P)[r]'hr).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      intro u hu v hv huv
      exact A.C.front_clique_of_alpha A.hα_r₀ hPrev u (hrev0 ▸ List.mem_reverse.mpr hu) v (hrev0 ▸ List.mem_reverse.mpr hv) huv
    · obtain ⟨z, hz0, hzb0, hzxr⟩ := hXin_ge2 r hr2 (by omega)
      exact A.clique_of_mem_Xin hP (by omega) (by omega) hz0 hzb0 hzxr
  -- Rotate `P` at `xs[2]` (using `xs[2] ∈ Xin(Ts[0])`) to get `P2` with `Ts2[0] = Ts[2].reverse`, `Ts2[1] = Ts[1].reverse`, `Ts2[2] = H0.reverse`!
  obtain ⟨z2, hz2, hz2b, hz2x2⟩ := hXin_ge2 2 (le_refl 2) (by omega)
  obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0p, hH0h, hH0l⟩ := A.C.reorder_front_clique hP hclq0 hz2 hz2b
  have hTs1_len : (splitByX A.C.X_G P1).length = A.C.m + 1 := A.C.Ts_len hP1
  have hxs1_len : (P1.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP1
  have hTs1_0 : (splitByX A.C.X_G P1)[0]'(by omega) = H0 := by simp [hTs1]
  have hTs1_gt : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < (splitByX A.C.X_G P1).length),
      (splitByX A.C.X_G P1)[r]'hr = (splitByX A.C.X_G P)[r]'(by omega) := fun r hr1 hr => by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]
  have hP1h_x2 : A.C.G.Adj (((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)))
      ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[2]'(by omega)) := by
    have hh : ((splitByX A.C.X_G P1)[0]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)) = z2 := by
      simpa only [hTs1_0] using hH0h
    have hx : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[2]'(by omega) = (P.filter (fun u => decide (u ∈ A.C.X_G)))[2]'(by omega) := by
      simp [hxs1]
    rw [hh, hx]; exact hz2x2
  set Ts2_def := ((splitByX A.C.X_G P1).take 3).reverse.map List.reverse ++ (splitByX A.C.X_G P1).drop 3
  set xs2_def := ((P1.filter (fun u => decide (u ∈ A.C.X_G))).take 2).reverse ++
    (P1.filter (fun u => decide (u ∈ A.C.X_G)))[2]'(by omega) :: (P1.filter (fun u => decide (u ∈ A.C.X_G))).drop 3
  set P2 := interleave Ts2_def xs2_def
  have ⟨hP2, hTs2, hxs2⟩ := A.C.rotate_at_x hP1 (by omega : 1 ≤ 2) (by omega) hP1h_x2
  change A.C.IsValid P2 at hP2
  change splitByX A.C.X_G P2 = Ts2_def at hTs2
  change P2.filter (fun u => decide (u ∈ A.C.X_G)) = xs2_def at hxs2
  have hTs2_len : (splitByX A.C.X_G P2).length = A.C.m + 1 := A.C.Ts_len hP2
  have hxs2_len : (P2.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP2
  have hTs2_0 : (splitByX A.C.X_G P2)[0]'(by omega) = ((splitByX A.C.X_G P)[2]'h2).reverse := by
    simp only [hTs2, Ts2_def]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_take]
    simp only [List.length_take, Nat.min_eq_left (by omega : 3 ≤ (splitByX A.C.X_G P1).length)]
    simpa only [show 3 - 1 - 0 = 2 by omega] using congrArg List.reverse (hTs1_gt 2 (by omega) (by omega))
  have hTs2_1 : (splitByX A.C.X_G P2)[1]'(by omega) = ((splitByX A.C.X_G P)[1]'h1).reverse := by
    simp only [hTs2, Ts2_def]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_take]
    simp only [List.length_take, Nat.min_eq_left (by omega : 3 ≤ (splitByX A.C.X_G P1).length)]
    simpa only [show 3 - 1 - 1 = 1 by omega] using congrArg List.reverse (hTs1_gt 1 (by omega) (by omega))
  have hTs2_2 : (splitByX A.C.X_G P2)[2]'(by omega) = H0.reverse := by
    simp only [hTs2, Ts2_def]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_take]
    simp only [List.length_take, Nat.min_eq_left (by omega : 3 ≤ (splitByX A.C.X_G P1).length)]
    simpa only [show 3 - 1 - 2 = 0 by omega] using congrArg List.reverse hTs1_0
  have hTs2_ge3 : ∀ (r : ℕ) (hr3 : 3 ≤ r) (hr : r < (splitByX A.C.X_G P2).length),
      (splitByX A.C.X_G P2)[r]'hr = (splitByX A.C.X_G P)[r]'(by omega) := fun r hr3 hr => by
    simp only [hTs2, Ts2_def]
    rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
    simp only [List.length_map, List.length_reverse, List.length_take,
      Nat.min_eq_left (by omega : 3 ≤ (splitByX A.C.X_G P1).length)]
    have hidx : 3 + (r - 3) = r := by omega
    simpa only [hidx] using hTs1_gt r (by omega) (by omega)
  have hxs1_take2 : ((P1.filter (fun u => decide (u ∈ A.C.X_G))).take 2).length = 2 := by
    simp [hxs1, hxs_len]; omega
  have hxs2_0 : (P2.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) = (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) := by
    simp only [hxs2, xs2_def]
    rw [List.getElem_append_left (by rw [List.length_reverse, hxs1_take2]; omega), List.getElem_reverse, List.getElem_take]
    simp only [hxs1_take2, show 2 - 1 - 0 = 1 by omega]
    simp only [hxs1]
  have hxs2_1 : (P2.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) = (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) := by
    simp only [hxs2, xs2_def]
    rw [List.getElem_append_left (by rw [List.length_reverse, hxs1_take2]; omega), List.getElem_reverse, List.getElem_take]
    simp only [hxs1_take2, show 2 - 1 - 1 = 0 by omega]
    simp only [hxs1]
  have hxs2_ge2 : ∀ (s : ℕ) (hs2 : 2 ≤ s) (hs : s < (P2.filter (fun u => decide (u ∈ A.C.X_G))).length),
      (P2.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs = (P.filter (fun u => decide (u ∈ A.C.X_G)))[s]'(by omega) := fun s hs2 hs => by
    simp only [hxs2, xs2_def]
    rw [List.getElem_append_right (by rw [List.length_reverse, hxs1_take2]; omega)]
    simp only [List.length_reverse, hxs1_take2]
    by_cases hs2eq : s = 2
    · subst hs2eq; simp [hxs1]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s - 2 ≠ 0)
      simp only [ht, List.getElem_cons_succ, List.getElem_drop, hxs1]; congr 1; omega
  -- `Qint.reverse` bridges `Ts2[0].getLast` to `Ts2[2].head`!
  have hQrev_nd : Qint.reverse.Nodup := List.nodup_reverse.mpr hQnd
  have hQrev_ext2 : ∀ q ∈ Qint.reverse, q ∉ P2 ∧ q ≠ A.C.r₀ := fun q hq => by
    have hq' := List.mem_reverse.mp hq
    exact ⟨fun hm => (hQext q hq').1 ((A.C.valid_mem_iff hP hP2 q).mpr hm), (hQext q hq').2⟩
  have hbr0_P2 : (((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) ::
      (Qint.reverse ++ [((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _))])).IsChain A.C.G.Adj := by
    have h1' := isChain_reverse_of hbr0
    have hl2 : ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) =
        ((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2)) := by
      simp only [hTs2_0, List.getLast_reverse]
    have hh2 : ((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)) =
        ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) := by
      simp only [hTs2_2, List.head_reverse, hH0l]
    have heq : (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ::
        (Qint ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))])).reverse =
        ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) ::
          (Qint.reverse ++ [((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _))]) := by
      simp [List.reverse_cons, List.reverse_append, hl2, hh2]
    rwa [heq] at h1'
  -- If `xs2[1] ∈ Xin(Ts2[0])`, `no_far_bridge_in_Xin_clique` on `P2` kills it immediately!
  have hclq_Ts2_2 : ∀ u ∈ (splitByX A.C.X_G P2)[2]'(by omega), ∀ v ∈ (splitByX A.C.X_G P2)[2]'(by omega), u ≠ v → A.C.G.Adj u v :=
    fun u hu v hv huv => hclq0 u ((hH0p u).mp (List.mem_reverse.mp (hTs2_2 ▸ hu)))
      v ((hH0p v).mp (List.mem_reverse.mp (hTs2_2 ▸ hv))) huv
  have hnot_xs2_1 : ¬ (∃ z ∈ (splitByX A.C.X_G P2)[0]'(by omega),
      z ≠ ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) ∧
      A.C.G.Adj z ((P2.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega))) := by
    rintro ⟨z, hz0, hzb0, hzx1⟩
    exact A.no_far_bridge_in_Xin_clique hP2 (i := 2) (le_refl 2) (by omega) hclq_Ts2_2 hz0 hzb0 hzx1
      (List.head_mem _) hQrev_nd hQrev_ext2 hbr0_P2
  -- Hence `xs2[s] ∈ Xin(Ts2[0])` for ALL `2 ≤ s < m` (by `coupled_Xin_miss_at_most_one` on `P2`)!
  have hXin2_ge2 : ∀ (s : ℕ), 2 ≤ s → ∀ (hs : s < (P2.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ∃ z ∈ (splitByX A.C.X_G P2)[0]'(by omega),
        z ≠ ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P2.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hs) := by
    have hch_ne : Qint.reverse ++ [((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _))] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    let w2 := (Qint.reverse ++ [((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _))]).head hch_ne
    have hw2_adj : A.C.G.Adj (((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _))) w2 :=
      (ak3_isChain_cons_head_tail hch_ne hbr0_P2).1
    have hw2_not0 : w2 ∉ (splitByX A.C.X_G P2)[0]'(by omega) := by
      cases hQr : Qint.reverse with
      | nil =>
        have hweq : w2 = ((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)) := by simp [w2, hQr]
        rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP2 (by omega) (by omega) (by omega) hm (List.head_mem _)
      | cons q qt =>
        have hweq : w2 = q := by simp [w2, hQr]
        rw [hweq]; exact fun hm => (hQrev_ext2 q (hQr ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP2 (List.getElem_mem _) hm)
    have hw2_notX : w2 ∉ A.C.X_G := by
      cases hQr : Qint.reverse with
      | nil =>
        have hweq : w2 = ((splitByX A.C.X_G P2)[2]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)) := by simp [w2, hQr]
        rw [hweq]; exact splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)
      | cons q qt =>
        have hweq : w2 = q := by simp [w2, hQr]
        rw [hweq]; exact fun hm => (hQrev_ext2 q (hQr ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP2 q).mpr hm |> List.mem_of_mem_filter)
    have ⟨_, _, hmiss2⟩ := A.coupled_Xin_miss_at_most_one hP2 ⟨_, List.getLast_mem _, w2, hw2_not0, hw2_notX, hw2_adj⟩
    intro s hs2 hs
    rcases hmiss2 1 s (le_refl 1) (by omega) (by omega) hs (by omega) with h1' | hs'
    · exact (hnot_xs2_1 h1').elim
    · exact hs'
  -- Pick `r ∈ {3, 4}` whose segment avoids `A.y_exc`!
  have hex_r : ∃ (r : ℕ) (hr3 : 3 ≤ r) (hr : r < (splitByX A.C.X_G P).length),
      ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P)[r]'hr := by
    by_cases h3 : ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P)[3]'(by omega)
    · exact ⟨3, le_refl 3, by omega, h3⟩
    · push Not at h3; obtain ⟨y, hy_eq, hy3⟩ := h3
      refine ⟨4, by omega, by omega, fun y' hy' hm => ?_⟩
      have heq : y' = y := Option.some.inj (hy'.symm.trans hy_eq); subst heq
      exact A.C.Ts_pair_disj hP (by omega : 3 < (splitByX A.C.X_G P).length) (by omega : 4 < (splitByX A.C.X_G P).length) (by omega) hy3 hm
  obtain ⟨r, hr3, hr, hr_avoids⟩ := hex_r
  let v_r := ((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr))
  have hv_r_notX : v_r ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)
  let D := (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨v_r, hv_r_notX⟩
  -- `D` avoids `r₀` and `y_exc`!
  have hD_not_r₀ : D ≠ (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨A.C.r₀, A.C.hr₀X⟩ := fun h => by
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact h).symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil =>
        have h1' : a = A.C.r₀ := by simpa using hWh
        have h2' : a = v_r := by simpa using hWl
        exact A.C.Ts_not_r₀ hP (List.getElem_mem hr) (List.head_mem _) (h2'.symm.trans h1')
      | cons b s =>
        have hab : A.C.G.Adj A.C.r₀ b := (by simpa using hWh : a = A.C.r₀) ▸ (List.isChain_cons_cons.mp hWch).1
        exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G) ((A.C.hr₀_adj b).mp hab)
  have hD_not_y : ∀ y hy, A.y_exc = some y → D ≠ (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨y, hy⟩ := fun y hy hy_eq h => by
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact h).symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil =>
        have h1' : a = y := by simpa using hWh
        have h2' : a = v_r := by simpa using hWl
        exact hr_avoids y hy_eq (h1'.symm.trans h2' ▸ List.head_mem _)
      | cons b s =>
        have hab : A.C.G.Adj y b := (by simpa using hWh : a = y) ▸ (List.isChain_cons_cons.mp hWch).1
        exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G)
          ((A.hy_exc_spec y hy_eq).2.2.2 b hab)
  -- Step A: `D` cannot contain ANY vertex of `Ts[0] ∪ Ts[2] ∪ Qint`!
  let b0 := ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0))
  have hb0_notX : b0 ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)
  let D0 := (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨b0, hb0_notX⟩
  have hT2_in_D0 : ∀ u (hu : u ∈ (splitByX A.C.X_G P)[2]'h2),
      (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h2) u hu⟩ = D0 := by
    intro u hu
    have hreach_b0_h2 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable ⟨b0, hb0_notX⟩
        ⟨((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2)),
          splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h2) _ (List.head_mem _)⟩ := by
      have hsub : ∀ v ∈ b0 :: (Qint ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))]),
          v ∈ ((A.C.X_G : Set β)ᶜ) := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hb0_notX
        · rcases List.mem_append.mp hv' with hq | h2'
          · exact fun hvX => (hQext v hq).1 ((A.C.xs_mem hP v).mpr hvX |> List.mem_of_mem_filter)
          · rw [List.mem_singleton.mp h2']; exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h2) _ (List.head_mem _)
      have h1' := ak3_reachable_induce_of_chain (S := (A.C.X_G : Set β)ᶜ) (List.cons_ne_nil _ _) hbr0 hsub
      simpa [List.getLast_append_of_ne_nil] using h1'
    have hreach_T2 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2)),
          splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h2) _ (List.head_mem _)⟩
        ⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h2) u hu⟩ := by
      by_cases huh : u = ((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))
      · subst huh; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (hclq_ge2 2 (le_refl 2) h2 _ (List.head_mem _) u hu (Ne.symm huh))
    exact SimpleGraph.ConnectedComponent.sound (hreach_b0_h2.trans hreach_T2).symm
  have hQint_in_D0 : ∀ q (hq : q ∈ Qint),
      ∃ hqX : q ∉ A.C.X_G, (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨q, hqX⟩ = D0 := by
    intro q hq
    have hqX : q ∉ A.C.X_G := fun hm => (hQext q hq).1 ((A.C.xs_mem hP q).mpr hm |> List.mem_of_mem_filter)
    obtain ⟨Qpre, Qsuf, hQeq⟩ := List.append_of_mem hq
    have hpre_ch : (b0 :: Qpre ++ [q]).IsChain A.C.G.Adj := by
      have h1' : b0 :: (Qint ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))]) =
          (b0 :: Qpre ++ [q]) ++ (Qsuf ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))]) := by
        simp [hQeq, List.append_assoc]
      exact isChain_of_append_l_bj (h1' ▸ hbr0)
    have hsub : ∀ v ∈ b0 :: Qpre ++ [q], v ∈ ((A.C.X_G : Set β)ᶜ) := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hb0_notX
      · rcases List.mem_append.mp hv' with hp | hs
        · exact fun hvX => (hQext v (hQeq ▸ List.mem_append_left _ hp)).1 ((A.C.xs_mem hP v).mpr hvX |> List.mem_of_mem_filter)
        · rw [List.mem_singleton.mp hs]; exact hqX
    have hreach := ak3_reachable_induce_of_chain (S := (A.C.X_G : Set β)ᶜ) (List.cons_ne_nil _ _) hpre_ch hsub
    refine ⟨hqX, SimpleGraph.ConnectedComponent.sound ?_⟩
    simpa [List.getLast_append_of_ne_nil] using hreach.symm
  -- Helper: any path `Q` inside `G - X_G` from `src ∈ P ∪ Qint` to `dst ∈ ⋃_{s ≥ 3} Ts[s]` avoids hitting `Ts[0..2] ∪ Qint`!
  have hD_ne_D0 : D ≠ D0 := fun hD0 => by
    let S_src : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P)[0]'h0 ∨ u.1 ∈ (splitByX A.C.X_G P)[2]'h2 ∨ u.1 ∈ Qint}
    let S_dst : Set ↥((A.C.X_G : Set β)ᶜ) := {u | ∃ (s : ℕ) (hs3 : 3 ≤ s) (hs : s < (splitByX A.C.X_G P).length), u.1 ∈ (splitByX A.C.X_G P)[s]'hs}
    have hreach : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable ⟨b0, hb0_notX⟩ ⟨v_r, hv_r_notX⟩ :=
      SimpleGraph.ConnectedComponent.exact hD0.symm
    obtain ⟨u0, hu0_src, u1, hu1_dst, L, hLnd, hLch, hL_ne, hLh, hLl, hLmid⟩ :=
      ak3_shortest_bridge_induce (S := S_src) (T := S_dst) hreach (Or.inl (List.getLast_mem _)) ⟨r, hr3, hr, List.head_mem _⟩
    -- Cut `L` at its LAST occurrence of `Ts[1]` if any, OR directly get a bridge avoiding `P` and `Qint`!
    obtain ⟨s, hs3, hs, hu1_s⟩ := hu1_dst
    -- `L = u0 :: Qmid ++ [u1]` with `Qmid` disjoint from `S_src` and `S_dst`!
    have hL_len2 : 2 ≤ L.length := by
      have hne_01 : u0 ≠ u1 := fun h => by
        rw [h] at hu0_src
        rcases hu0_src with h0m | h2m | hqm
        · exact A.C.Ts_pair_disj hP h0 hs (by omega) h0m hu1_s
        · exact A.C.Ts_pair_disj hP h2 hs (by omega) h2m hu1_s
        · exact (hQext u1.1 hqm).1 (A.C.Ts_mem_P hP (List.getElem_mem hs) hu1_s)
      rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
      cases t with
      | nil =>
        have h1' : u0 = a := by simp [← hLh, hat]
        have h2' : u1 = a := by simp [← hLl, hat]
        exact (hne_01 (h1'.trans h2'.symm)).elim
      | cons _ _ => rw [hat]; simp
    -- Split `L = u0 :: (Qmid ++ [u1])`
    obtain ⟨Qmid_sub, hL_eq⟩ : ∃ Qm : List ↥((A.C.X_G : Set β)ᶜ), L = u0 :: (Qm ++ [u1]) := by
      rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
      have ha : a = u0 := by simp [← hLh, hat]
      have ht_ne : t ≠ [] := by intro h0'; rw [hat, h0'] at hL_len2; simp at hL_len2
      have htl : t.getLast ht_ne = u1 := by rw [← hLl]; simp [hat, List.getLast_cons ht_ne]
      refine ⟨t.dropLast, ?_⟩
      rw [hat, ha, ← htl, List.dropLast_append_getLast ht_ne]
    -- Check whether any `q ∈ Qmid_sub` lies in `Ts[1]`!
    by_cases hhit1 : ∃ q ∈ Qmid_sub, q.1 ∈ (splitByX A.C.X_G P)[1]'h1
    · -- Find minimal suffix of `Qmid_sub` starting at `q1 ∈ Ts[1]` with no later vertex in `Ts[1]`!
      have hex_last : ∃ (Qpre Qsuf : List ↥((A.C.X_G : Set β)ᶜ)) (q1 : ↥((A.C.X_G : Set β)ᶜ)),
          Qmid_sub = Qpre ++ q1 :: Qsuf ∧ q1.1 ∈ (splitByX A.C.X_G P)[1]'h1 ∧
          ∀ w ∈ Qsuf, w.1 ∉ (splitByX A.C.X_G P)[1]'h1 := by
        clear hLch hLnd hLh hLl hLmid hL_eq hL_ne hL_len2 hreach
        induction Qmid_sub with
        | nil => obtain ⟨q, hq, _⟩ := hhit1; exact (List.not_mem_nil hq).elim
        | cons a t ih =>
          by_cases ht : ∃ q ∈ t, q.1 ∈ (splitByX A.C.X_G P)[1]'h1
          · obtain ⟨Qpre, Qsuf, q1, hteq, hq1, hno⟩ := ih ht
            exact ⟨a :: Qpre, Qsuf, q1, by simp [hteq], hq1, hno⟩
          · push Not at ht
            obtain ⟨q, hq, hq1⟩ := hhit1
            rcases List.mem_cons.mp hq with rfl | hqt
            · exact ⟨[], t, q, rfl, hq1, ht⟩
            · exact (ht q hqt hq1).elim
      obtain ⟨Qpre, Qsuf, q1, hQmeq, hq1_T1, hQsuf_not1⟩ := hex_last
      have hsub_ch : (q1 :: (Qsuf ++ [u1])).IsChain (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Adj := by
        have h1' : L = (u0 :: Qpre) ++ (q1 :: (Qsuf ++ [u1])) := by simp [hL_eq, hQmeq, List.append_assoc]
        exact isChain_of_append_r_bj (h1' ▸ hLch)
      have hQ1ch : (q1.1 :: (Qsuf.map Subtype.val ++ [u1.1])).IsChain A.C.G.Adj := by
        have := ak3_isChain_map_val hsub_ch; simpa [List.map_append] using this
      have hQ1nd : (Qsuf.map Subtype.val).Nodup := by
        have h1' : L = (u0 :: Qpre ++ [q1]) ++ Qsuf ++ [u1] := by simp [hL_eq, hQmeq, List.append_assoc]
        have hnd := (List.nodup_append.mp (List.nodup_append.mp (h1' ▸ hLnd)).1).2.1
        exact hnd.map Subtype.val_injective
      have hQ1ext : ∀ q ∈ Qsuf.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
        have hw_mid : w ∈ Qmid_sub := hQmeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)
        have h1' : L = u0 :: (Qmid_sub ++ [u1]) := hL_eq
        have hw_inL : w ∈ L := h1' ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw_mid)
        have hw_ne0 : w ≠ u0 := fun h => (List.nodup_cons.mp (h1' ▸ hLnd)).1 (h ▸ List.mem_append_left _ hw_mid)
        have hw_ne1 : w ≠ u1 := fun h =>
          (List.nodup_append.mp (List.nodup_cons.mp (h1' ▸ hLnd)).2).2.2 w hw_mid u1 List.mem_cons_self h
        have ⟨hnot_src, hnot_dst⟩ := hLmid w hw_inL hw_ne0 hw_ne1
        refine ⟨fun hwP => ?_, fun hwr => ?_, fun hwQ => hnot_src (Or.inr (Or.inr hwQ))⟩
        · obtain ⟨j, hj, hwj⟩ := A.mem_Ts_of_mem_P hP hwP w.2
          by_cases hj0 : j = 0
          · exact hnot_src (Or.inl (hj0 ▸ hwj))
          · by_cases hj1 : j = 1
            · exact hQsuf_not1 w hw (hj1 ▸ hwj)
            · by_cases hj2 : j = 2
              · exact hnot_src (Or.inr (Or.inl (hj2 ▸ hwj)))
              · exact hnot_dst ⟨j, by omega, hj, hwj⟩
        · -- `w.1 = r₀` is isolated in `G - X_G`, cannot sit in the interior of walk `L`!
          have h1'' : (q1 :: (Qsuf ++ [u1])).IsChain (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Adj := hsub_ch
          have hlen_sub : 2 ≤ (q1 :: (Qsuf ++ [u1])).length := by simp
          obtain ⟨z', _, hzw⟩ := exists_adj_in_chain_of_len_ge_two h1'' hlen_sub
            (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          exact z'.2 ((A.C.hr₀_adj z'.1).mp (hwr ▸ hzw))
      exact A.q1_seg1_no_bridge_ge3 hP hXin_ge2 hclq1 hs3 hs (hclq_ge2 s (by omega) hs) hQnd hQext
        hQ1nd hQ1ext hbr0 hq1_T1 hu1_s hQ1ch
    · -- `Qmid_sub` avoids ALL of `P` and `Qint` and `r₀`!
      push Not at hhit1
      have hQmid_ch : (u0.1 :: (Qmid_sub.map Subtype.val ++ [u1.1])).IsChain A.C.G.Adj := by
        have := ak3_isChain_map_val (hL_eq ▸ hLch); simpa [List.map_append] using this
      have hQmid_nd : (Qmid_sub.map Subtype.val).Nodup := by
        have hnd := (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).1
        exact hnd.map Subtype.val_injective
      have hQmid_ext : ∀ q ∈ Qmid_sub.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
        have hw_inL : w ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw)
        have hw_ne0 : w ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ hw)
        have hw_ne1 : w ≠ u1 := fun h =>
          (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 w hw u1 List.mem_cons_self h
        have ⟨hnot_src, hnot_dst⟩ := hLmid w hw_inL hw_ne0 hw_ne1
        refine ⟨fun hwP => ?_, fun hwr => ?_⟩
        · obtain ⟨j, hj, hwj⟩ := A.mem_Ts_of_mem_P hP hwP w.2
          by_cases hj0 : j = 0
          · exact hnot_src (Or.inl (hj0 ▸ hwj))
          · by_cases hj1 : j = 1
            · exact hhit1 w hw (hj1 ▸ hwj)
            · by_cases hj2 : j = 2
              · exact hnot_src (Or.inr (Or.inl (hj2 ▸ hwj)))
              · exact hnot_dst ⟨j, by omega, hj, hwj⟩
        · obtain ⟨z', _, hzw⟩ := exists_adj_in_chain_of_len_ge_two (hL_eq ▸ hLch) (by simp)
            (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          exact z'.2 ((A.C.hr₀_adj z'.1).mp (hwr ▸ hzw))
      have hQmid_notQ : ∀ q ∈ Qmid_sub.map Subtype.val, q ∉ Qint := fun q hq hqQ => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
        have hw_inL : w ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw)
        have hw_ne0 : w ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ hw)
        have hw_ne1 : w ≠ u1 := fun h =>
          (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 w hw u1 List.mem_cons_self h
        exact (hLmid w hw_inL hw_ne0 hw_ne1).1 (Or.inr (Or.inr hqQ))
      rcases hu0_src with hu0_0 | hu0_2 | hu0_Q
      · -- `u0 ∈ Ts[0]`: if `u0 ≠ b0`, `front_interior_isolated`; if `u0 = b0`, `no_far_bridge_in_Xin_clique` on `P`!
        by_cases hu0b : u0.1 = b0
        · obtain ⟨z, hz0, hzb0, hzxs1⟩ := hXin_ge2 (s - 1) (by omega) (by omega)
          have hu0b' : u0.1 = ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) := hu0b
          exact A.no_far_bridge_in_Xin_clique hP (i := s) (by omega) hs (hclq_ge2 s (by omega) hs)
            hz0 hzb0 hzxs1 hu1_s hQmid_nd hQmid_ext (by rw [← hu0b']; exact hQmid_ch)
        · have ⟨hw_adj, _⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hQmid_ch
          let w := (Qmid_sub.map Subtype.val ++ [u1.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          have hw_not0 : w ∉ (splitByX A.C.X_G P)[0]'h0 := by
            cases hQm : Qmid_sub with
            | nil =>
              have hweq : w = u1.1 := by simp [w, hQm]
              rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP h0 hs (by omega) hm hu1_s
            | cons a t =>
              have hweq : w = a.1 := by simp [w, hQm]
              rw [hweq]; exact fun hm => (hQmid_ext a.1 (by simp [hQm])).1 (A.C.Ts_mem_P hP (List.getElem_mem h0) hm)
          have hw_notX : w ∉ A.C.X_G := by
            cases hQm : Qmid_sub with
            | nil =>
              have hweq : w = u1.1 := by simp [w, hQm]
              rw [hweq]; exact u1.2
            | cons a t =>
              have hweq : w = a.1 := by simp [w, hQm]
              rw [hweq]; exact a.2
          rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP hu0_0 hu0b hw_adj with h1' | h2'
          · exact hw_not0 h1'
          · exact hw_notX h2'
      · -- `u0 ∈ Ts[2]`: switch to `P2` where `Ts2[0] = Ts[2].reverse`!
        have hu0_2' : u0.1 ∈ (splitByX A.C.X_G P2)[0]'(by omega) := hTs2_0.symm ▸ List.mem_reverse.mpr hu0_2
        have hQmid_ext2 : ∀ q ∈ Qmid_sub.map Subtype.val, q ∉ P2 ∧ q ≠ A.C.r₀ := fun q hq =>
          ⟨fun hm => (hQmid_ext q hq).1 ((A.C.valid_mem_iff hP hP2 q).mpr hm), (hQmid_ext q hq).2⟩
        have hu1_s2 : u1.1 ∈ (splitByX A.C.X_G P2)[s]'(by omega) := (hTs2_ge3 s hs3 (by omega)).symm ▸ hu1_s
        have hclqs2 : ∀ u ∈ (splitByX A.C.X_G P2)[s]'(by omega), ∀ v ∈ (splitByX A.C.X_G P2)[s]'(by omega), u ≠ v → A.C.G.Adj u v :=
          fun u hu v hv huv => hclq_ge2 s (by omega) hs u (hTs2_ge3 s hs3 (by omega) ▸ hu) v (hTs2_ge3 s hs3 (by omega) ▸ hv) huv
        by_cases hu0b2 : u0.1 = ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _))
        · obtain ⟨z, hz0, hzb0, hzxs1⟩ := hXin2_ge2 (s - 1) (by omega) (by omega)
          exact A.no_far_bridge_in_Xin_clique hP2 (i := s) (by omega) (by omega) hclqs2
            hz0 hzb0 hzxs1 hu1_s2 hQmid_nd hQmid_ext2 (hu0b2 ▸ hQmid_ch)
        · have ⟨hw_adj, _⟩ := ak3_isChain_cons_head_tail (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hQmid_ch
          let w := (Qmid_sub.map Subtype.val ++ [u1.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          have hw_not0 : w ∉ (splitByX A.C.X_G P2)[0]'(by omega) := by
            cases hQm : Qmid_sub with
            | nil =>
              have hweq : w = u1.1 := by simp [w, hQm]
              rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP2 (by omega) (by omega) (by omega) hm hu1_s2
            | cons a t =>
              have hweq : w = a.1 := by simp [w, hQm]
              rw [hweq]; exact fun hm => (hQmid_ext2 a.1 (by simp [hQm])).1 (A.C.Ts_mem_P hP2 (List.getElem_mem _) hm)
          have hw_notX : w ∉ A.C.X_G := by
            cases hQm : Qmid_sub with
            | nil =>
              have hweq : w = u1.1 := by simp [w, hQm]
              rw [hweq]; exact u1.2
            | cons a t =>
              have hweq : w = a.1 := by simp [w, hQm]
              rw [hweq]; exact a.2
          rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP2 hu0_2' hu0b2 hw_adj with h1' | h2'
          · exact hw_not0 h1'
          · exact hw_notX h2'
      · -- `u0 ∈ Qint`: follow `b0 - Qpre - u0 - Qmid - u1 ∈ Ts[s]` -> `no_far_bridge_in_Xin_clique` on `P`!
        obtain ⟨Qpre, Qsuf, hQeq⟩ := List.append_of_mem hu0_Q
        let Qcomb := (Qpre ++ [u0.1]) ++ Qmid_sub.map Subtype.val
        have hQcomb_nd : Qcomb.Nodup := by
          have h1' : (Qpre ++ [u0.1]).Nodup := by
            have h' : Qint = (Qpre ++ [u0.1]) ++ Qsuf := by simp [hQeq, List.append_assoc]
            exact (List.nodup_append.mp (h' ▸ hQnd)).1
          refine List.nodup_append.mpr ⟨h1', hQmid_nd, fun a ha b hb hab => ?_⟩
          subst hab
          have haQ : a ∈ Qint := by
            rw [hQeq]; rcases List.mem_append.mp ha with hp | hs'
            · exact List.mem_append_left _ hp
            · rw [List.mem_singleton.mp hs']; exact List.mem_append_right _ List.mem_cons_self
          exact hQmid_notQ a hb haQ
        have hQcomb_ext : ∀ q ∈ Qcomb, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
          rcases List.mem_append.mp hq with h1' | h2'
          · exact hQext q (by
              rw [hQeq]; rcases List.mem_append.mp h1' with hp | hs'
              · exact List.mem_append_left _ hp
              · rw [List.mem_singleton.mp hs']; exact List.mem_append_right _ List.mem_cons_self)
          · exact hQmid_ext q h2'
        have hQcomb_ch : (b0 :: (Qcomb ++ [u1.1])).IsChain A.C.G.Adj := by
          have hpre_ch : (b0 :: Qpre ++ [u0.1]).IsChain A.C.G.Adj := by
            have h1' : b0 :: (Qint ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))]) =
                (b0 :: Qpre ++ [u0.1]) ++ (Qsuf ++ [((splitByX A.C.X_G P)[2]'h2).head (A.C.Ts_ne hP _ (List.getElem_mem h2))]) := by
              simp [hQeq, List.append_assoc]
            exact isChain_of_append_l_bj (h1' ▸ hbr0)
          have ⟨hu0_hd, hrest_ch⟩ := ak3_isChain_cons_head_tail
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hQmid_ch
          have heq : b0 :: (Qcomb ++ [u1.1]) = (b0 :: Qpre ++ [u0.1]) ++ (Qmid_sub.map Subtype.val ++ [u1.1]) := by
            simp [Qcomb, List.append_assoc]
          rw [heq]
          exact isChain_append_adj_of hpre_ch hrest_ch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]; exact hu0_hd)
        obtain ⟨z, hz0, hzb0, hzxs1⟩ := hXin_ge2 (s - 1) (by omega) (by omega)
        exact A.no_far_bridge_in_Xin_clique hP (i := s) (by omega) hs (hclq_ge2 s (by omega) hs)
          hz0 hzb0 hzxs1 hu1_s hQcomb_nd hQcomb_ext hQcomb_ch
  -- Step B: `D` also cannot contain any vertex of `Ts[1]`!
  have hD_avoids_T1 : ∀ u (hu : u ∈ (splitByX A.C.X_G P)[1]'h1),
      (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk ⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) u hu⟩ ≠ D := by
    intro u hu hD1
    let S_src : Set ↥((A.C.X_G : Set β)ᶜ) := {w | w.1 ∈ (splitByX A.C.X_G P)[1]'h1}
    let S_dst : Set ↥((A.C.X_G : Set β)ᶜ) := {w | ∃ (s : ℕ) (hs3 : 3 ≤ s) (hs : s < (splitByX A.C.X_G P).length), w.1 ∈ (splitByX A.C.X_G P)[s]'hs}
    have hreach := SimpleGraph.ConnectedComponent.exact hD1
    obtain ⟨u0, hu0_1, u1, hu1_dst, L, hLnd, hLch, hL_ne, hLh, hLl, hLmid⟩ :=
      ak3_shortest_bridge_induce (S := S_src) (T := S_dst) hreach hu ⟨r, hr3, hr, List.head_mem _⟩
    obtain ⟨s, hs3, hs, hu1_s⟩ := hu1_dst
    have hL_len2 : 2 ≤ L.length := by
      have hne_01 : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hP h1 hs (by omega) (h ▸ hu0_1) hu1_s
      rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
      cases t with
      | nil =>
        have h1' : u0 = a := by simp [← hLh, hat]
        have h2' : u1 = a := by simp [← hLl, hat]
        exact (hne_01 (h1'.trans h2'.symm)).elim
      | cons _ _ => rw [hat]; simp
    obtain ⟨Qm, hL_eq⟩ : ∃ Qm : List ↥((A.C.X_G : Set β)ᶜ), L = u0 :: (Qm ++ [u1]) := by
      rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
      have ha : a = u0 := by simp [← hLh, hat]
      have ht_ne : t ≠ [] := by intro h0'; rw [hat, h0'] at hL_len2; simp at hL_len2
      have htl : t.getLast ht_ne = u1 := by rw [← hLl]; simp [hat, List.getLast_cons ht_ne]
      refine ⟨t.dropLast, ?_⟩; rw [hat, ha, ← htl, List.dropLast_append_getLast ht_ne]
    have hQm_ch : (u0.1 :: (Qm.map Subtype.val ++ [u1.1])).IsChain A.C.G.Adj := by
      have := ak3_isChain_map_val (hL_eq ▸ hLch); simpa [List.map_append] using this
    have hQm_nd : (Qm.map Subtype.val).Nodup :=
      (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).1.map Subtype.val_injective
    have hL_in_D_u0 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk u0 = D := by
      have h1'' : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable ⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) u hu⟩ u0 := by
        by_cases heq : u = u0.1
        · have : (⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h1) u hu⟩ : ↥((A.C.X_G : Set β)ᶜ)) = u0 := Subtype.ext heq
          rw [this]
        · exact SimpleGraph.Adj.reachable (hclq1 u hu u0.1 hu0_1 heq)
      exact (SimpleGraph.ConnectedComponent.sound h1''.symm).trans hD1
    have hL_in_D : ∀ w ∈ L, (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk w = D := fun w hw =>
      (SimpleGraph.ConnectedComponent.sound (ak3_reachable_mem_of_chain hLch (hL_eq ▸ List.mem_cons_self) hw).symm).trans hL_in_D_u0
    have hQm_ext : ∀ q ∈ Qm.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint := fun q hq => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      have hwL : w ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw)
      have hwD : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk w = D := hL_in_D w hwL
      have hw_ne0 : w ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ hw)
      have hw_ne1 : w ≠ u1 := fun h =>
        (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 w hw u1 List.mem_cons_self h
      have ⟨hnot_src, hnot_dst⟩ := hLmid w hwL hw_ne0 hw_ne1
      refine ⟨fun hwP => ?_, fun hwr => hD_not_r₀ (hwD.symm.trans (by congr 1; exact Subtype.ext hwr)), fun hwQ => ?_⟩
      · obtain ⟨j, hj, hwj⟩ := A.mem_Ts_of_mem_P hP hwP w.2
        by_cases hj0 : j = 0
        · subst hj0
          have hwD0 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk w = D0 := by
            by_cases hwb : w.1 = b0
            · congr 1; exact Subtype.ext hwb
            · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (hclq0 w.1 hwj b0 (List.getLast_mem _) hwb))
          exact hD_ne_D0 (hwD.symm.trans hwD0)
        · by_cases hj1 : j = 1
          · subst hj1; exact hnot_src hwj
          · by_cases hj2 : j = 2
            · exact hD_ne_D0 (hwD.symm.trans (hT2_in_D0 w.1 (hj2 ▸ hwj)))
            · exact hnot_dst ⟨j, by omega, hj, hwj⟩
      · obtain ⟨hqX, hqD0⟩ := hQint_in_D0 w.1 hwQ
        exact hD_ne_D0 (hwD.symm.trans (by convert hqD0))
    exact A.q1_seg1_no_bridge_ge3 hP hXin_ge2 hclq1 hs3 hs (hclq_ge2 s (by omega) hs) hQnd hQext
      hQm_nd hQm_ext hbr0 hu0_1 hu1_s hQm_ch
  -- Step C: Both `xs[0]` and `xs[1]` miss `D`!
  have hmiss_x : ∀ (x_idx : ℕ) (hidx : x_idx = 0 ∨ x_idx = 1),
      ¬ adjComp A.C.G A.C.X_G ((P.filter (fun u => decide (u ∈ A.C.X_G)))[x_idx]'(by omega)) D := by
    intro x_idx hidx hadj_c
    obtain ⟨w, hwD, hxw⟩ := hadj_c
    let S_dst : Set ↥((A.C.X_G : Set β)ᶜ) := {u | ∃ (s : ℕ) (hs3 : 3 ≤ s) (hs : s < (splitByX A.C.X_G P).length), u.1 ∈ (splitByX A.C.X_G P)[s]'hs}
    have hkill : ∀ (s : ℕ) (hs3 : 3 ≤ s) (hs : s < (splitByX A.C.X_G P).length) (z : β) (hzs : z ∈ (splitByX A.C.X_G P)[s]'hs)
        (Qw : List β) (hQwnd : Qw.Nodup) (hQwext : ∀ q ∈ Qw, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint)
        (hbrw : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[x_idx]'(by omega) :: (Qw ++ [z])).IsChain A.C.G.Adj), False := by
      intro s hs3 hs z hzs Qw hQwnd hQwext hbrw
      rcases hidx with rfl | rfl
      · exact A.q1_x0_no_path_to_tail hP hXin_ge2 hs3 hs (hclq_ge2 s (by omega) hs) hQnd hQext hQwnd hQwext hbr0 hzs hbrw
      · have hQw_ext2 : ∀ q ∈ Qw, q ∉ P2 ∧ q ≠ A.C.r₀ ∧ q ∉ Qint.reverse := fun q hq =>
          ⟨fun hm => (hQwext q hq).1 ((A.C.valid_mem_iff hP hP2 q).mpr hm), (hQwext q hq).2.1,
            fun hm => (hQwext q hq).2.2 (List.mem_reverse.mp hm)⟩
        have hzs2 : z ∈ (splitByX A.C.X_G P2)[s]'(by omega) := (hTs2_ge3 s hs3 (by omega)).symm ▸ hzs
        have hclqs2 : ∀ u ∈ (splitByX A.C.X_G P2)[s]'(by omega), ∀ v ∈ (splitByX A.C.X_G P2)[s]'(by omega), u ≠ v → A.C.G.Adj u v :=
          fun u hu v hv huv => hclq_ge2 s (by omega) hs u (hTs2_ge3 s hs3 (by omega) ▸ hu) v (hTs2_ge3 s hs3 (by omega) ▸ hv) huv
        exact A.q1_x0_no_path_to_tail hP2 hXin2_ge2 hs3 (by omega) hclqs2 hQrev_nd hQrev_ext2 hQwnd hQw_ext2
          hbr0_P2 hzs2 (hxs2_0.symm ▸ hbrw)
    by_cases hw_dst : w ∈ S_dst
    · obtain ⟨s, hs3, hs, hws⟩ := hw_dst
      exact hkill s hs3 hs w.1 hws [] List.nodup_nil (fun _ h => (List.not_mem_nil h).elim)
        (List.isChain_cons_cons.mpr ⟨hxw, List.isChain_singleton _⟩)
    · have hreach : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable w ⟨v_r, hv_r_notX⟩ := SimpleGraph.ConnectedComponent.exact hwD
      obtain ⟨u0, hu0_eq, u1, hu1_dst, L, hLnd, hLch, hL_ne, hLh, hLl, hLmid⟩ :=
        ak3_shortest_bridge_induce (S := {w}) (T := S_dst) hreach rfl ⟨r, hr3, hr, List.head_mem _⟩
      have hu0w : u0 = w := hu0_eq; subst hu0w
      obtain ⟨s, hs3, hs, hu1_s⟩ := hu1_dst
      let Qw := L.dropLast
      have hL_eq : L = Qw ++ [u1] := by rw [← hLl]; exact (List.dropLast_append_getLast hL_ne).symm
      have hQw_nd : (Qw.map Subtype.val).Nodup :=
        (List.nodup_append.mp (hL_eq ▸ hLnd)).1.map Subtype.val_injective
      have hQw_ext : ∀ q ∈ Qw.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ ∧ q ∉ Qint := fun q hq => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
        have hvL : v ∈ L := hL_eq ▸ List.mem_append_left _ hv
        have hv_ne1 : v ≠ u1 := fun h => (List.nodup_append.mp (hL_eq ▸ hLnd)).2.2 v hv u1 List.mem_cons_self h
        have hvD : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk v = D := by
          have hr1 := ak3_reachable_mem_of_chain hLch (hL_eq ▸ List.mem_append_right _ List.mem_cons_self) hvL
          have hu1D : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk u1 = D :=
            (SimpleGraph.ConnectedComponent.sound (ak3_reachable_mem_of_chain hLch (by rw [← hLh]; exact List.head_mem _)
              (hL_eq ▸ List.mem_append_right _ List.mem_cons_self)).symm).trans hwD
          exact (SimpleGraph.ConnectedComponent.sound hr1.symm).trans hu1D
        have hnot_dst : v ∉ S_dst := by
          by_cases hvw : v = u0
          · rwa [hvw]
          · exact (hLmid v hvL hvw hv_ne1).2
        refine ⟨fun hvP => ?_, fun hvr => hD_not_r₀ (hvD.symm.trans (by congr 1; exact Subtype.ext hvr)), fun hvQ => ?_⟩
        · obtain ⟨j, hj, hvj⟩ := A.mem_Ts_of_mem_P hP hvP v.2
          by_cases hj0 : j = 0
          · subst hj0
            have hvD0 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).connectedComponentMk v = D0 := by
              by_cases hvb : v.1 = b0
              · congr 1; exact Subtype.ext hvb
              · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (hclq0 v.1 hvj b0 (List.getLast_mem _) hvb))
            exact hD_ne_D0 (hvD.symm.trans hvD0)
          · by_cases hj1 : j = 1
            · exact hD_avoids_T1 v.1 (hj1 ▸ hvj) (by convert hvD)
            · by_cases hj2 : j = 2
              · exact hD_ne_D0 (hvD.symm.trans (hT2_in_D0 v.1 (hj2 ▸ hvj)))
              · exact hnot_dst ⟨j, by omega, hj, hvj⟩
        · obtain ⟨hqX, hqD0⟩ := hQint_in_D0 v.1 hvQ
          exact hD_ne_D0 (hvD.symm.trans (by convert hqD0))
      have hbrw : ((P.filter (fun u => decide (u ∈ A.C.X_G)))[x_idx]'(by omega) :: (Qw.map Subtype.val ++ [u1.1])).IsChain A.C.G.Adj := by
        have hLch' : (Qw.map Subtype.val ++ [u1.1]).IsChain A.C.G.Adj := by
          have := ak3_isChain_map_val (hL_eq ▸ hLch); simpa [List.map_append] using this
        refine ak3_isChain_cons_of_head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) ?_ hLch'
        have hhd : (Qw.map Subtype.val ++ [u1.1]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = u0.1 := by
          have : Qw.map Subtype.val ++ [u1.1] = L.map Subtype.val := by rw [hL_eq]; simp
          simp only [this, List.head_map, hLh]
        rw [hhd]; exact hxw
      exact hkill s hs3 hs u1.1 hu1_s (Qw.map Subtype.val) hQw_nd hQw_ext hbrw
  have hne01 : (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ≠ (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) :=
    fun heq => (by omega : 0 ≠ 1) ((List.Nodup.getElem_inj_iff (A.C.xs_nodup hP)).mp heq)
  exact A.comp_misses_at_most_one_X hv_r_notX
    (A.C.Ts_not_r₀ hP (List.getElem_mem hr) (List.head_mem _))
    (fun y hy heq => hr_avoids y hy (heq ▸ List.head_mem _))
    ((A.C.xs_mem hP _).mp (List.getElem_mem _)) ((A.C.xs_mem hP _).mp (List.getElem_mem _))
    hne01
    (fun w hwX hreach hadj => hmiss_x 0 (Or.inl rfl) ⟨⟨w, hwX⟩, SimpleGraph.ConnectedComponent.sound hreach.symm, hadj⟩)
    (fun w hwX hreach hadj => hmiss_x 1 (Or.inr rfl) ⟨⟨w, hwX⟩, SimpleGraph.ConnectedComponent.sound hreach.symm, hadj⟩)

/-- **Master Step 3 Theorem (`ca_no_far_bridge`)**: For ANY valid path `P` in `CaseACore`, NO
external bridge `Qint` (disjoint from `P, r₀`) connects `Ts[0].getLast` to ANY vertex `y ∈ Ts[i]`
for ANY `2 ≤ i ≤ m` (no clique assumption on `Ts[i]`, no `Xin` assumption)! -/
private lemma ca_no_far_bridge (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < (splitByX A.C.X_G P).length)
    {y : β} (hyi : y ∈ (splitByX A.C.X_G P)[i]'hi)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀)
    (hbr : (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
      (A.C.Ts_ne hP _ (List.getElem_mem _)) :: (Qint ++ [y])).IsChain A.C.G.Adj) : False := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have hne_tail : Qint ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  let w := (Qint ++ [y]).head hne_tail
  have hw_adj : A.C.G.Adj (((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0))) w :=
    (ak3_isChain_cons_head_tail hne_tail hbr).1
  have hw_not0 : w ∉ (splitByX A.C.X_G P)[0]'h0 := by
    cases hQ : Qint with
    | nil =>
      have hweq : w = y := by simp [w, hQ]
      rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP h0 hi (by omega) hm hyi
    | cons q qt =>
      have hweq : w = q := by simp [w, hQ]
      rw [hweq]; exact fun hm => (hQext q (hQ ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP (List.getElem_mem h0) hm)
  have hw_notX : w ∉ A.C.X_G := by
    cases hQ : Qint with
    | nil =>
      have hweq : w = y := by simp [w, hQ]
      rw [hweq]; exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hi) y hyi
    | cons q qt =>
      have hweq : w = q := by simp [w, hQ]
      rw [hweq]; exact fun hm => (hQext q (hQ ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP q).mpr hm |> List.mem_of_mem_filter)
  -- Step 1: Apply `coupled_Xin_miss_at_most_one` directly!
  have ⟨_, _, hmiss⟩ := A.coupled_Xin_miss_at_most_one hP ⟨_, List.getLast_mem _, w, hw_not0, hw_notX, hw_adj⟩
  have hclq_of : (∀ hi_lt : i < A.C.m, ∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
      z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
      A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega))) →
      ∀ u ∈ (splitByX A.C.X_G P)[i]'hi, ∀ v ∈ (splitByX A.C.X_G P)[i]'hi, u ≠ v → A.C.G.Adj u v := by
    intro hcond
    by_cases him : i = A.C.m
    · have hPrev := A.C.reverse_valid hP
      have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP
      have hrev0 : (splitByX A.C.X_G P.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) = ((splitByX A.C.X_G P)[i]'hi).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      intro u hu v hv huv
      exact A.C.front_clique_of_alpha A.hα_r₀ hPrev u (hrev0 ▸ List.mem_reverse.mpr hu) v (hrev0 ▸ List.mem_reverse.mpr hv) huv
    · obtain ⟨z, hz0, hzb0, hzxi⟩ := hcond (by omega)
      exact A.clique_of_mem_Xin hP (by omega) (by omega) hz0 hzb0 hzxi
  by_cases hex : ∃ (q : ℕ) (hq1 : 1 ≤ q) (hqlt : q < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
      ¬ (∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
          z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
          A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[q]'hqlt))
  · obtain ⟨q, hq1, hqlt, hqnot⟩ := hex
    have hqall : ∀ (r : ℕ), 1 ≤ r → ∀ (hr : r < (P.filter (fun u => decide (u ∈ A.C.X_G))).length), r ≠ q →
        ∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
          z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
          A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[r]'hr) := fun r hr1 hr hrne => by
      rcases hmiss q r hq1 hr1 hqlt hr hrne.symm with h1' | h2'
      · exact (hqnot h1').elim
      · exact h2'
    by_cases hqi1 : q = i - 1
    · have hclqi : ∀ u ∈ (splitByX A.C.X_G P)[i]'hi, ∀ v ∈ (splitByX A.C.X_G P)[i]'hi, u ≠ v → A.C.G.Adj u v :=
        hclq_of (fun hilt => hqall i (by omega) (by omega) (by omega))
      by_cases hq1_hd : i = 2 ∧ y = ((splitByX A.C.X_G P)[i]'hi).head (A.C.Ts_ne hP _ (List.getElem_mem hi))
      · obtain ⟨hi2eq, hyh⟩ := hq1_hd; subst hi2eq
        exact A.no_far_bridge_q1 hP (fun s hs2 hs => hqall s (by omega) hs (by omega)) hQnd hQext (hyh ▸ hbr)
      · exact A.no_far_bridge_miss_Xin_ge2 hP hi2 hi hclqi (fun r hr1 hr hrne => hqall r hr1 hr (by omega))
          hyi hq1_hd hQnd hQext hbr
    · by_cases hqi : q = i
      · exact A.no_far_bridge_nonclique hP hi2 (by omega) (fun r hr1 hr hrne => hqall r hr1 hr (by omega)) hyi hQnd hQext hbr
      · obtain ⟨z, hz0, hzb0, hzxi1⟩ := hqall (i - 1) (by omega) (by omega) (by omega)
        exact A.no_far_bridge_in_Xin_clique hP hi2 hi (hclq_of (fun hilt => hqall i (by omega) (by omega) (by omega)))
          hz0 hzb0 hzxi1 hyi hQnd hQext hbr
  · push Not at hex
    obtain ⟨z, hz0, hzb0, hzxi1⟩ := hex (i - 1) (by omega) (by omega)
    exact A.no_far_bridge_in_Xin_clique hP hi2 hi (hclq_of (fun hilt => hex i (by omega) (by omega)))
      hz0 hzb0 hzxi1 hyi hQnd hQext hbr

/-- Any two vertices in a `G`-chain lying inside `S` are reachable in `G.induce S`. -/
private lemma ak3_reachable_induce_mem_of_chain {γ : Type*} {G : SimpleGraph γ} {S : Set γ} {L : List γ}
    (hch : L.IsChain G.Adj) (hsub : ∀ v ∈ L, v ∈ S) {u v : γ} (hu : u ∈ L) (hv : v ∈ L) :
    (G.induce S).Reachable ⟨u, hsub u hu⟩ ⟨v, hsub v hv⟩ := by
  induction L generalizing u v with
  | nil => exact (List.not_mem_nil hu).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have hua : u = a := List.mem_singleton.mp hu
      have hva : v = a := List.mem_singleton.mp hv
      subst hua; subst hva; exact SimpleGraph.Reachable.refl _
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      have hab' : (G.induce S).Adj ⟨a, hsub a List.mem_cons_self⟩
          ⟨b, hsub b (List.mem_cons_of_mem _ List.mem_cons_self)⟩ := hab
      have hsub' : ∀ w ∈ b :: s, w ∈ S := fun w hw => hsub w (List.mem_cons_of_mem a hw)
      rcases List.mem_cons.mp hu with rfl | hut <;> rcases List.mem_cons.mp hv with rfl | hvt
      · exact SimpleGraph.Reachable.refl _
      · exact hab'.reachable.trans (ih hrest hsub' List.mem_cons_self hvt)
      · exact (ih hrest hsub' hut List.mem_cons_self).trans hab'.symm.reachable
      · exact ih hrest hsub' hut hvt

/-- Helper: within any segment `Ts[j]` of valid `P`, `Ts[j].head` reaches every `u ∈ Ts[j]` in `G - X_G`. -/
private lemma ca_Ts_head_reachable (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {j : ℕ} (hj : j < (splitByX A.C.X_G P).length) {u : β} (hu : u ∈ (splitByX A.C.X_G P)[j]'hj) :
    (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX A.C.X_G P)[j]'hj).head (A.C.Ts_ne hP _ (List.getElem_mem hj)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩
      ⟨u, splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) u hu⟩ :=
  ak3_reachable_induce_mem_of_chain (S := (A.C.X_G : Set β)ᶜ) (A.C.Ts_chain hP hj)
    (fun v hv => splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) v hv)
    (List.head_mem (A.C.Ts_ne hP _ (List.getElem_mem hj))) hu

/-- Helper: kill ANY direct bridge `u0 :: (Qm ++ [u1])` (disjoint from `P, r₀`) from `u0 ∈ Ts[0]`
to `u1 ∈ Ts[r]` (`2 ≤ r < Ts.length`), whether `u0 = b0` (`ca_no_far_bridge`) or `u0 ≠ b0`
(`front_interior_isolated_of_alpha`). -/
private lemma ca_kill_direct_far_bridge (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {r : ℕ} (hr2 : 2 ≤ r) (hr : r < (splitByX A.C.X_G P).length)
    {u0 u1 : β}
    (hu0 : u0 ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega))
    (hu1 : u1 ∈ (splitByX A.C.X_G P)[r]'hr)
    {Qm : List β} (hQm_nd : Qm.Nodup) (hQm_ext : ∀ q ∈ Qm, q ∉ P ∧ q ≠ A.C.r₀)
    (hch : (u0 :: (Qm ++ [u1])).IsChain A.C.G.Adj) : False := by
  have h0 : 0 < (splitByX A.C.X_G P).length := by rw [A.C.Ts_len hP]; omega
  by_cases hub : u0 = ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0))
  · exact A.ca_no_far_bridge hP hr2 hr hu1 hQm_nd hQm_ext (hub ▸ hch)
  · have hne : Qm ++ [u1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    let w := (Qm ++ [u1]).head hne
    have hadj : A.C.G.Adj u0 w := (ak3_isChain_cons_head_tail hne hch).1
    have hw_not0 : w ∉ (splitByX A.C.X_G P)[0]'h0 := by
      cases hQ : Qm with
      | nil =>
        have hweq : w = u1 := by simp [w, hQ]
        rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP h0 hr (by omega) hm hu1
      | cons q qt =>
        have hweq : w = q := by simp [w, hQ]
        rw [hweq]; exact fun hm => (hQm_ext q (hQ ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP (List.getElem_mem h0) hm)
    have hw_notX : w ∉ A.C.X_G := by
      cases hQ : Qm with
      | nil =>
        have hweq : w = u1 := by simp [w, hQ]
        rw [hweq]; exact splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hr) u1 hu1
      | cons q qt =>
        have hweq : w = q := by simp [w, hQ]
        rw [hweq]; exact fun hm => (hQm_ext q (hQ ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP q).mpr hm |> List.mem_of_mem_filter)
    rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP hu0 hub hadj with h1 | h2
    · exact hw_not0 h1
    · exact hw_notX h2

/-- Helper: rotate valid `P` at `xs[i]` (`1 ≤ i < C.m`) using either a singleton front `Ts[0]`
or a non-last vertex `z ∈ Ts[0] \ {b0}` adjacent to `xs[i]`. Returns `P'` with exact segment
mapping (`Ts'[r] = Ts[i - r].reverse` for `r < i`, `Ts'[i]` same vertices as `Ts[0]`, `Ts'[r] = Ts[r]`
for `r > i`) and `xs'[0] = xs[i - 1]`. -/
private lemma ca_rotate_at_i (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < (P.filter (fun u => decide (u ∈ A.C.X_G))).length)
    (hz : ∃ z ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega),
      (((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).length = 1 ∨
        z ≠ ((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).getLast
          (A.C.Ts_ne hP _ (List.getElem_mem _))) ∧
      A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'hi)) :
    ∃ (P' : List β) (hP' : A.C.IsValid P'),
      (∀ (r : ℕ) (hr : r < (splitByX A.C.X_G P').length),
        (r < i → (splitByX A.C.X_G P')[r]'hr =
          ((splitByX A.C.X_G P)[i - r]'(by have := A.C.xs_len hP; rw [A.C.Ts_len hP]; omega)).reverse) ∧
        (r = i → ∀ u, u ∈ (splitByX A.C.X_G P')[r]'hr ↔
          u ∈ (splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)) ∧
        (i < r → (splitByX A.C.X_G P')[r]'hr =
          (splitByX A.C.X_G P)[r]'(by rw [A.C.Ts_len hP, ← A.C.Ts_len hP']; omega))) ∧
      (P'.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP']; have := A.hm5; omega) =
        (P.filter (fun u => decide (u ∈ A.C.X_G)))[i - 1]'(by omega) := by
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  obtain ⟨z, hz0, hzcond, hzxi⟩ := hz
  -- First obtain `P1` (either `P` itself if `|Ts[0]| = 1`, or reordered via `reorder_front_clique`).
  obtain ⟨P1, hP1, hP1_0mem, hP1_gt, hP1_xs, hP1_adj⟩ :
      ∃ (P1 : List β) (hP1 : A.C.IsValid P1),
        (∀ u, u ∈ (splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega) ↔ u ∈ (splitByX A.C.X_G P)[0]'h0) ∧
        (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < (splitByX A.C.X_G P1).length),
          (splitByX A.C.X_G P1)[r]'hr = (splitByX A.C.X_G P)[r]'(by rw [A.C.Ts_len hP1] at hr; omega)) ∧
        P1.filter (fun u => decide (u ∈ A.C.X_G)) = P.filter (fun u => decide (u ∈ A.C.X_G)) ∧
        A.C.G.Adj (((splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega)).head
          (A.C.Ts_ne hP1 _ (List.getElem_mem _)))
          ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by rw [A.C.xs_len hP1]; omega)) := by
    rcases hzcond with hlen1 | hzb
    · refine ⟨P, hP, fun _ => Iff.rfl, fun _ _ _ => rfl, rfl, ?_⟩
      rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP _ (List.getElem_mem h0)) with ⟨a, t, hat⟩
      cases t with
      | nil =>
        have hza : z = a := by simpa [hat] using hz0
        have hhd : ((splitByX A.C.X_G P)[0]'h0).head (A.C.Ts_ne hP _ (List.getElem_mem h0)) = a := by
          simp [hat]
        rw [hhd, ← hza]; exact hzxi
      | cons _ _ => rw [hat] at hlen1; simp at hlen1
    · obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0p, hH0h, _⟩ :=
        A.C.reorder_front_clique hP (A.C.front_clique_of_alpha A.hα_r₀ hP) hz0 hzb
      have hTs1_0 : (splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega) = H0 := by simp [hTs1]
      refine ⟨P1, hP1, fun u => by rw [hTs1_0]; exact hH0p u, fun r hr1 hr => ?_, hxs1, ?_⟩
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        simp only [hTs1, hk', List.getElem_cons_succ, List.getElem_tail]
      · have hh : ((splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega)).head
            (A.C.Ts_ne hP1 _ (List.getElem_mem _)) = z := by simpa only [hTs1_0] using hH0h
        have hx : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by rw [A.C.xs_len hP1]; omega) =
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[i]'hi := by simp only [hxs1]
        rw [hh, hx]; exact hzxi
  have hTs1_len : (splitByX A.C.X_G P1).length = A.C.m + 1 := A.C.Ts_len hP1
  have hxs1_len : (P1.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP1
  set Ts'_def := ((splitByX A.C.X_G P1).take (i + 1)).reverse.map List.reverse ++ (splitByX A.C.X_G P1).drop (i + 1)
  set xs'_def := ((P1.filter (fun u => decide (u ∈ A.C.X_G))).take i).reverse ++
    (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i]'(by omega) :: (P1.filter (fun u => decide (u ∈ A.C.X_G))).drop (i + 1)
  set P' := interleave Ts'_def xs'_def
  have ⟨hP', hTs', hxs'⟩ := A.C.rotate_at_x hP1 hi1 (by omega) hP1_adj
  change A.C.IsValid P' at hP'
  change splitByX A.C.X_G P' = Ts'_def at hTs'
  change P'.filter (fun u => decide (u ∈ A.C.X_G)) = xs'_def at hxs'
  have htake_len : ((splitByX A.C.X_G P1).take (i + 1)).length = i + 1 := by simp [hTs1_len]; omega
  refine ⟨P', hP', fun r hr => ⟨fun hri => ?_, fun hreq u => ?_, fun hir => ?_⟩, ?_⟩
  · simp only [hTs', Ts'_def]
    rw [List.getElem_append_left (by simp only [List.length_map, List.length_reverse, htake_len]; omega),
      List.getElem_map, List.getElem_reverse, List.getElem_take]
    simp only [htake_len]
    have hidx : i + 1 - 1 - r = i - r := by omega
    simpa only [hidx] using congrArg List.reverse (hP1_gt (i - r) (by omega) (by omega))
  · subst hreq
    have heq : (splitByX A.C.X_G P')[r]'hr = ((splitByX A.C.X_G P1)[0]'(by omega)).reverse := by
      simp only [hTs', Ts'_def]
      rw [List.getElem_append_left (by simp only [List.length_map, List.length_reverse, htake_len]; omega),
        List.getElem_map, List.getElem_reverse, List.getElem_take]
      simp only [htake_len, show r + 1 - 1 - r = 0 by omega]
    rw [heq, List.mem_reverse]; exact hP1_0mem u
  · simp only [hTs', Ts'_def]
    rw [List.getElem_append_right (by simp only [List.length_map, List.length_reverse, htake_len]; omega),
      List.getElem_drop]
    simp only [List.length_map, List.length_reverse, htake_len]
    have hidx : i + 1 + (r - (i + 1)) = r := by omega
    simpa only [hidx] using hP1_gt r (by omega) (by rw [A.C.Ts_len hP'] at hr; omega)
  · simp only [hxs', xs'_def]
    have hxt : ((P1.filter (fun u => decide (u ∈ A.C.X_G))).take i).length = i := by simp [hxs1_len]; omega
    rw [List.getElem_append_left (by rw [List.length_reverse, hxt]; omega), List.getElem_reverse, List.getElem_take]
    simp only [hxt, Nat.sub_zero]
    simp only [hP1_xs]

/-- **Step 4.1 (`ca_front_not_reachable_ge2`)**: For EVERY valid path `P` in `CaseACore`, the
`G - X_G` component of `Ts[0]` contains NO vertex of `⋃_{s ≥ 2} Ts[s]`! -/
private lemma ca_front_not_reachable_ge2 (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    {s : ℕ} (hs2 : 2 ≤ s) (hs : s < (splitByX A.C.X_G P).length) :
    ¬ (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem _) _ (List.head_mem _)⟩
      ⟨((splitByX A.C.X_G P)[s]'hs).head (A.C.Ts_ne hP _ (List.getElem_mem hs)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hs) _ (List.head_mem _)⟩ := by
  classical
  intro hreach
  let GX := A.C.G.induce ((A.C.X_G : Set β)ᶜ)
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  have h2 : 2 < (splitByX A.C.X_G P).length := by omega
  -- Shortest bridge `L` in `G - X_G` from `Ts[0]` to `⋃_{r ≥ 2} Ts[r]`.
  let S_src : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P)[0]'h0}
  let S_dst : Set ↥((A.C.X_G : Set β)ᶜ) :=
    {u | ∃ (r : ℕ) (hr2 : 2 ≤ r) (hr : r < (splitByX A.C.X_G P).length), u.1 ∈ (splitByX A.C.X_G P)[r]'hr}
  obtain ⟨u0, hu0_0, u1, ⟨r, hr2, hr, hu1_r⟩, L, hLnd, hLch, hL_ne, hLh, hLl, hLmid⟩ :=
    ak3_shortest_bridge_induce (S := S_src) (T := S_dst) hreach (List.head_mem _) ⟨s, hs2, hs, List.head_mem _⟩
  have hne_01 : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hP h0 hr (by omega) (h ▸ hu0_0) hu1_r
  have hL_len2 : 2 ≤ L.length := by
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
    cases t with
    | nil => exact (hne_01 ((by simp [← hLh, hat] : u0 = a).trans (by simp [← hLl, hat] : u1 = a).symm)).elim
    | cons _ _ => rw [hat]; simp
  obtain ⟨Qm, hL_eq⟩ : ∃ Qm : List ↥((A.C.X_G : Set β)ᶜ), L = u0 :: (Qm ++ [u1]) := by
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
    have ha : a = u0 := by simp [← hLh, hat]
    have ht_ne : t ≠ [] := by intro h0'; rw [hat, h0'] at hL_len2; simp at hL_len2
    have htl : t.getLast ht_ne = u1 := by rw [← hLl]; simp [hat, List.getLast_cons ht_ne]
    refine ⟨t.dropLast, ?_⟩; rw [hat, ha, ← htl, List.dropLast_append_getLast ht_ne]
  -- `Ts[0]` is coupled (first step of `L` exits `Ts[0] ∪ X_G`).
  have hcoupled : ∃ u ∈ (splitByX A.C.X_G P)[0]'h0,
      ∃ w, w ∉ (splitByX A.C.X_G P)[0]'h0 ∧ w ∉ A.C.X_G ∧ A.C.G.Adj u w := by
    have hne_t : Qm ++ [u1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    let w := (Qm ++ [u1]).head hne_t
    have hw_adj : A.C.G.Adj u0.1 w.1 := (ak3_isChain_cons_head_tail hne_t (hL_eq ▸ hLch)).1
    have hw_not0 : w.1 ∉ (splitByX A.C.X_G P)[0]'h0 := by
      cases hQ : Qm with
      | nil =>
        have hweq : w = u1 := by simp [w, hQ]
        rw [hweq]; exact fun hm => A.C.Ts_pair_disj hP h0 hr (by omega) hm hu1_r
      | cons a t =>
        have hweq : w = a := by simp [w, hQ]
        rw [hweq]
        have haL : a ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ (hQ ▸ List.mem_cons_self))
        have hane0 : a ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1
          (h ▸ List.mem_append_left _ (hQ ▸ List.mem_cons_self))
        have hane1 : a ≠ u1 := fun h => (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2
          a (hQ ▸ List.mem_cons_self) u1 List.mem_cons_self h
        exact (hLmid a haL hane0 hane1).1
    exact ⟨u0.1, hu0_0, w.1, hw_not0, w.2, hw_adj⟩
  have ⟨_, _, hmiss⟩ := A.coupled_Xin_miss_at_most_one hP hcoupled
  -- Helper: any `w ∈ Qm` avoids `Ts[0]`, `⋃_{j ≥ 2} Ts[j]`, `X_G`, and `r₀`.
  have hQm_props : ∀ w ∈ Qm, w.1 ≠ A.C.r₀ ∧
      (w.1 ∈ P → w.1 ∈ (splitByX A.C.X_G P)[1]'h1) := by
    intro w hw
    have hwL : w ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw)
    have hw_ne0 : w ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ hw)
    have hw_ne1 : w ≠ u1 := fun h =>
      (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 w hw u1 List.mem_cons_self h
    have ⟨hnot0, hnot_ge2⟩ := hLmid w hwL hw_ne0 hw_ne1
    refine ⟨fun hwr => ?_, fun hwP => ?_⟩
    · obtain ⟨z', _, hzw⟩ := exists_adj_in_chain_of_len_ge_two (hL_eq ▸ hLch) (by simp)
        (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
      exact z'.2 ((A.C.hr₀_adj z'.1).mp (hwr ▸ hzw))
    · obtain ⟨j, hj, hwj⟩ := A.mem_Ts_of_mem_P hP hwP w.2
      by_cases hj0 : j = 0
      · subst hj0; exact (hnot0 hwj).elim
      · by_cases hj1 : j = 1
        · exact hj1 ▸ hwj
        · exact (hnot_ge2 ⟨j, by omega, hj, hwj⟩).elim
  -- Split on whether `Qm` hits `Ts[1]`!
  by_cases hhit1 : ∃ w ∈ Qm, w.1 ∈ (splitByX A.C.X_G P)[1]'h1
  · -- Extract FIRST hit `v1 ∈ Ts[1]` (giving bridge `Q0` from `u0` to `v1`) and LAST hit `w1 ∈ Ts[1]`
    -- (giving bridge `Q1` from `w1` to `u1 ∈ Ts[r]`).
    have hex_first : ∃ (Q0_sub Qrem : List ↥((A.C.X_G : Set β)ᶜ)) (v1 : ↥((A.C.X_G : Set β)ᶜ)),
        Qm = Q0_sub ++ v1 :: Qrem ∧ v1.1 ∈ (splitByX A.C.X_G P)[1]'h1 ∧
        ∀ w ∈ Q0_sub, w.1 ∉ (splitByX A.C.X_G P)[1]'h1 := by
      clear hLch hLnd hLh hLl hLmid hL_eq hL_ne hL_len2 hreach hcoupled hmiss hQm_props
      induction Qm with
      | nil => obtain ⟨w, hw, _⟩ := hhit1; exact (List.not_mem_nil hw).elim
      | cons a t ih =>
        by_cases ha1 : a.1 ∈ (splitByX A.C.X_G P)[1]'h1
        · exact ⟨[], t, a, rfl, ha1, fun _ h => (List.not_mem_nil h).elim⟩
        · obtain ⟨w, hw, hw1⟩ := hhit1
          have ht : ∃ w ∈ t, w.1 ∈ (splitByX A.C.X_G P)[1]'h1 := by
            rcases List.mem_cons.mp hw with rfl | hwt
            · exact (ha1 hw1).elim
            · exact ⟨w, hwt, hw1⟩
          obtain ⟨Q0_sub, Qrem, v1, hteq, hv1, hno⟩ := ih ht
          refine ⟨a :: Q0_sub, Qrem, v1, by simp [hteq], hv1, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ha1
          · exact hno u hu'
    have hex_last : ∃ (Qpre Q1_sub : List ↥((A.C.X_G : Set β)ᶜ)) (w1 : ↥((A.C.X_G : Set β)ᶜ)),
        Qm = Qpre ++ w1 :: Q1_sub ∧ w1.1 ∈ (splitByX A.C.X_G P)[1]'h1 ∧
        ∀ w ∈ Q1_sub, w.1 ∉ (splitByX A.C.X_G P)[1]'h1 := by
      clear hex_first hLch hLnd hLh hLl hLmid hL_eq hL_ne hL_len2 hreach hcoupled hmiss hQm_props
      induction Qm with
      | nil => obtain ⟨w, hw, _⟩ := hhit1; exact (List.not_mem_nil hw).elim
      | cons a t ih =>
        by_cases ht : ∃ w ∈ t, w.1 ∈ (splitByX A.C.X_G P)[1]'h1
        · obtain ⟨Qpre, Q1_sub, w1, hteq, hw1, hno⟩ := ih ht
          exact ⟨a :: Qpre, Q1_sub, w1, by simp [hteq], hw1, hno⟩
        · push Not at ht
          obtain ⟨w, hw, hw1⟩ := hhit1
          rcases List.mem_cons.mp hw with rfl | hwt
          · exact ⟨[], t, w, rfl, hw1, ht⟩
          · exact (ht w hwt hw1).elim
    obtain ⟨Q0_sub, Qrem, v1, hQm0, hv1_1, hQ0_not1⟩ := hex_first
    obtain ⟨Qpre, Q1_sub, w1, hQm1, hw1_1, hQ1_not1⟩ := hex_last
    -- Bridge `Q1 := Q1_sub.map Subtype.val` from `w1 ∈ Ts[1]` to `u1 ∈ Ts[r]` avoids `P, r₀`!
    let Q1 := Q1_sub.map Subtype.val
    have hQ1_nd : Q1.Nodup := by
      have h1' : L = (u0 :: Qpre ++ [w1]) ++ Q1_sub ++ [u1] := by simp [hL_eq, hQm1, List.append_assoc]
      exact (List.nodup_append.mp (List.nodup_append.mp (h1' ▸ hLnd)).1).2.1.map Subtype.val_injective
    have hQ1_ext : ∀ q ∈ Q1, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      have hwQm : w ∈ Qm := hQm1 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hw)
      exact ⟨fun hwP => hQ1_not1 w hw ((hQm_props w hwQm).2 hwP), (hQm_props w hwQm).1⟩
    have hQ1_ch : (w1.1 :: (Q1 ++ [u1.1])).IsChain A.C.G.Adj := by
      have h1' : L = (u0 :: Qpre) ++ (w1 :: (Q1_sub ++ [u1])) := by simp [hL_eq, hQm1, List.append_assoc]
      have hsub_ch := isChain_of_append_r_bj (h1' ▸ hLch)
      simpa [Q1, List.map_append] using ak3_isChain_map_val hsub_ch
    -- Bridge `Q0 := Q0_sub.map Subtype.val` from `u0 ∈ Ts[0]` to `v1 ∈ Ts[1]` avoids `P, r₀`!
    let Q0 := Q0_sub.map Subtype.val
    have hQ0_nd : Q0.Nodup := by
      have h1' : L = (u0 :: Q0_sub) ++ (v1 :: Qrem ++ [u1]) := by simp [hL_eq, hQm0, List.append_assoc]
      exact (List.nodup_cons.mp (List.nodup_append.mp (h1' ▸ hLnd)).1).2.map Subtype.val_injective
    have hQ0_ext : ∀ q ∈ Q0, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      have hwQm : w ∈ Qm := hQm0 ▸ List.mem_append_left _ hw
      exact ⟨fun hwP => hQ0_not1 w hw ((hQm_props w hwQm).2 hwP), (hQm_props w hwQm).1⟩
    have hQ0_sub_ch : (u0 :: (Q0_sub ++ [v1])).IsChain GX.Adj := by
      have h1' : L = (u0 :: (Q0_sub ++ [v1])) ++ (Qrem ++ [u1]) := by simp [hL_eq, hQm0, List.append_assoc]
      exact isChain_of_append_l_bj (h1' ▸ hLch)
    have hQ0_ch : (u0.1 :: (Q0 ++ [v1.1])).IsChain A.C.G.Adj := by
      simpa [Q0, List.map_append] using ak3_isChain_map_val hQ0_sub_ch
    -- `u0 = Ts[0].getLast` (else `front_interior_isolated_of_alpha` kills it!).
    have hu0_last : u0.1 = ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) := by
      by_contra hne
      have hne_t : Q0 ++ [v1.1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      let w := (Q0 ++ [v1.1]).head hne_t
      have hadj : A.C.G.Adj u0.1 w := (ak3_isChain_cons_head_tail hne_t hQ0_ch).1
      rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP hu0_0 hne hadj with hw0 | hwX
      · cases hQ : Q0 with
        | nil =>
          have : w = v1.1 := by simp [w, hQ]
          exact A.C.Ts_pair_disj hP h0 h1 (by omega) (this ▸ hw0) hv1_1
        | cons q qt =>
          have : w = q := by simp [w, hQ]
          exact (hQ0_ext q (hQ ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP (List.getElem_mem h0) (this ▸ hw0))
      · cases hQ : Q0 with
        | nil =>
          have : w = v1.1 := by simp [w, hQ]
          exact v1.2 (this ▸ hwX)
        | cons q qt =>
          have : w = q := by simp [w, hQ]
          exact (hQ0_ext q (hQ ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP q).mpr (this ▸ hwX) |> List.mem_of_mem_filter)
    -- Split on whether `xs[1] ∈ Xin(Ts[0])`!
    by_cases hx1 : ∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
        z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega))
    · -- Rotate `P` at `xs[1]`: `Ts'[0] = Ts[1].reverse`, `Ts'[r] = Ts[r]` (`r ≥ 2`), `Q1` is a direct far bridge!
      obtain ⟨z, hz0, hzb0, hzx1⟩ := hx1
      obtain ⟨P', hP', hTs'_map, _⟩ := A.ca_rotate_at_i hP (i := 1) (le_refl 1) (by omega) ⟨z, hz0, Or.inr hzb0, hzx1⟩
      have h0' : (splitByX A.C.X_G P')[0]'(by rw [A.C.Ts_len hP']; omega) = ((splitByX A.C.X_G P)[1]'h1).reverse :=
        (hTs'_map 0 (by rw [A.C.Ts_len hP']; omega)).1 (by omega)
      have hr' : (splitByX A.C.X_G P')[r]'(by rw [A.C.Ts_len hP']; omega) = (splitByX A.C.X_G P)[r]'hr :=
        (hTs'_map r (by rw [A.C.Ts_len hP']; omega)).2.2 (by omega)
      exact A.ca_kill_direct_far_bridge hP' hr2 (by rw [A.C.Ts_len hP']; omega)
        (h0'.symm ▸ List.mem_reverse.mpr hw1_1) (hr'.symm ▸ hu1_r) hQ1_nd
        (fun q hq => ⟨fun hm => (hQ1_ext q hq).1 ((A.C.valid_mem_iff hP hP' q).mpr hm), (hQ1_ext q hq).2⟩) hQ1_ch
    · -- `xs[1] ∉ Xin(Ts[0])` ⇒ `xs[t] ∈ Xin(Ts[0])` for ALL `2 ≤ t < m`!
      have hXin_ge2 : ∀ (t : ℕ), 2 ≤ t → ∀ (ht : t < (P.filter (fun u => decide (u ∈ A.C.X_G))).length),
          ∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
            z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
            A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[t]'ht) := fun t ht2 ht => by
        rcases hmiss 1 t (le_refl 1) (by omega) (by omega) ht (by omega) with h1' | ht'
        · exact (hx1 h1').elim
        · exact ht'
      -- Helper: any bridge `Q1'` from `Ts[1]` to `Ts[t]` (`3 ≤ t ≤ m`) avoiding `P, r₀` is killed by rotating `Ts[t]` to front!
      have hkill_1_ge3 : ∀ (t : ℕ) (ht3 : 3 ≤ t) (ht : t < (splitByX A.C.X_G P).length)
          (v_1 v_t : β), v_1 ∈ (splitByX A.C.X_G P)[1]'h1 → v_t ∈ (splitByX A.C.X_G P)[t]'ht →
          ∀ (Qb : List β), Qb.Nodup → (∀ q ∈ Qb, q ∉ P ∧ q ≠ A.C.r₀) →
          (v_1 :: (Qb ++ [v_t])).IsChain A.C.G.Adj → False := by
        intro t ht3 ht v_1 v_t hv1_m hvt_m Qb hQb_nd hQb_ext hQb_ch
        have hQb_rev_ch : (v_t :: (Qb.reverse ++ [v_1])).IsChain A.C.G.Adj := by
          have h1' := isChain_reverse_of hQb_ch
          simpa [List.reverse_cons, List.reverse_append] using h1'
        by_cases htm : t = A.C.m
        · have hPrev := A.C.reverse_valid hP
          have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP
          have h0r : (splitByX A.C.X_G P.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) = ((splitByX A.C.X_G P)[t]'ht).reverse := by
            simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
          have hm1r : (splitByX A.C.X_G P.reverse)[A.C.m - 1]'(by rw [A.C.Ts_len hPrev]; omega) = ((splitByX A.C.X_G P)[1]'h1).reverse := by
            simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
          exact A.ca_kill_direct_far_bridge hPrev (r := A.C.m - 1) (by omega) (by rw [A.C.Ts_len hPrev]; omega)
            (h0r.symm ▸ List.mem_reverse.mpr hvt_m) (hm1r.symm ▸ List.mem_reverse.mpr hv1_m)
            (List.nodup_reverse.mpr hQb_nd)
            (fun q hq => ⟨fun hm => (hQb_ext q (List.mem_reverse.mp hq)).1 (List.mem_reverse.mp hm), (hQb_ext q (List.mem_reverse.mp hq)).2⟩)
            hQb_rev_ch
        · obtain ⟨z, hz0, hzb0, hzxt⟩ := hXin_ge2 t (by omega) (by omega)
          obtain ⟨Pt, hPt, hTst_map, _⟩ := A.ca_rotate_at_i hP (i := t) (by omega) (by omega) ⟨z, hz0, Or.inr hzb0, hzxt⟩
          have h0t : (splitByX A.C.X_G Pt)[0]'(by rw [A.C.Ts_len hPt]; omega) = ((splitByX A.C.X_G P)[t]'ht).reverse :=
            (hTst_map 0 (by rw [A.C.Ts_len hPt]; omega)).1 (by omega)
          have ht1 : (splitByX A.C.X_G Pt)[t - 1]'(by rw [A.C.Ts_len hPt]; omega) = ((splitByX A.C.X_G P)[1]'h1).reverse := by
            have := (hTst_map (t - 1) (by rw [A.C.Ts_len hPt]; omega)).1 (by omega)
            simpa only [show t - (t - 1) = 1 by omega] using this
          exact A.ca_kill_direct_far_bridge hPt (r := t - 1) (by omega) (by rw [A.C.Ts_len hPt]; omega)
            (h0t.symm ▸ List.mem_reverse.mpr hvt_m) (ht1.symm ▸ List.mem_reverse.mpr hv1_m)
            (List.nodup_reverse.mpr hQb_nd)
            (fun q hq => ⟨fun hm => (hQb_ext q (List.mem_reverse.mp hq)).1 ((A.C.valid_mem_iff hP hPt q).mpr hm),
              (hQb_ext q (List.mem_reverse.mp hq)).2⟩)
            hQb_rev_ch
      by_cases hr3 : 3 ≤ r
      · exact hkill_1_ge3 r hr3 hr w1.1 u1.1 hw1_1 hu1_r Q1 hQ1_nd hQ1_ext hQ1_ch
      · -- `r = 2`: the 3-segment component `K_{012} = Ts[0] ∪ Ts[1] ∪ Ts[2]`!
        have hr_eq : r = 2 := by omega
        subst hr_eq
        -- All segments `Ts[0..m]` are cliques!
        have hclq0 : ∀ u ∈ (splitByX A.C.X_G P)[0]'h0, ∀ v ∈ (splitByX A.C.X_G P)[0]'h0, u ≠ v → A.C.G.Adj u v :=
          A.C.front_clique_of_alpha A.hα_r₀ hP
        have hclq1 : ∀ u ∈ (splitByX A.C.X_G P)[1]'h1, ∀ v ∈ (splitByX A.C.X_G P)[1]'h1, u ≠ v → A.C.G.Adj u v :=
          A.seg1_clique_of_all_ge2_Xin hP hXin_ge2
        have hclq_ge2 : ∀ (t : ℕ) (ht2 : 2 ≤ t) (ht : t < (splitByX A.C.X_G P).length),
            ∀ u ∈ (splitByX A.C.X_G P)[t]'ht, ∀ v ∈ (splitByX A.C.X_G P)[t]'ht, u ≠ v → A.C.G.Adj u v := by
          intro t ht2 ht
          by_cases htm : t = A.C.m
          · have hPrev := A.C.reverse_valid hP
            have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP
            have hrev0 : (splitByX A.C.X_G P.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) = ((splitByX A.C.X_G P)[t]'ht).reverse := by
              simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
            intro u hu v hv huv
            exact A.C.front_clique_of_alpha A.hα_r₀ hPrev u (hrev0 ▸ List.mem_reverse.mpr hu) v (hrev0 ▸ List.mem_reverse.mpr hv) huv
          · obtain ⟨z, hz0, hzb0, hzxt⟩ := hXin_ge2 t ht2 (by omega)
            exact A.clique_of_mem_Xin hP (by omega) (by omega) hz0 hzb0 hzxt
        -- Rotate `P` at `xs[2]` to obtain `P2` with `Ts2[0] = Ts[2].reverse`, `Ts2[1] = Ts[1].reverse`, `xs2[0] = xs[1]`.
        obtain ⟨z2, hz2, hz2b, hz2x2⟩ := hXin_ge2 2 (le_refl 2) (by omega)
        obtain ⟨P2, hP2, hTs2_map, hxs2_0⟩ := A.ca_rotate_at_i hP (i := 2) (by omega) (by omega) ⟨z2, hz2, Or.inr hz2b, hz2x2⟩
        have hTs2_len : (splitByX A.C.X_G P2).length = A.C.m + 1 := A.C.Ts_len hP2
        have hTs2_0 : (splitByX A.C.X_G P2)[0]'(by omega) = ((splitByX A.C.X_G P)[2]'h2).reverse :=
          (hTs2_map 0 (by omega)).1 (by omega)
        have hTs2_1 : (splitByX A.C.X_G P2)[1]'(by omega) = ((splitByX A.C.X_G P)[1]'h1).reverse :=
          (hTs2_map 1 (by omega)).1 (by omega)
        have hTs2_2mem : ∀ u, u ∈ (splitByX A.C.X_G P2)[2]'(by omega) ↔ u ∈ (splitByX A.C.X_G P)[0]'h0 :=
          (hTs2_map 2 (by omega)).2.1 rfl
        have hTs2_ge3 : ∀ (t : ℕ) (ht3 : 3 ≤ t) (ht : t < (splitByX A.C.X_G P2).length),
            (splitByX A.C.X_G P2)[t]'ht = (splitByX A.C.X_G P)[t]'(by omega) := fun t ht3 ht =>
          (hTs2_map t ht).2.2 (by omega)
        -- `Ts[0] ∪ Ts[1] ∪ Ts[2]` is completely disconnected in `G - X_G` from `⋃_{t ≥ 3} Ts[t]`!
        have hno_cross_012 : ∀ (t : ℕ) (ht3 : 3 ≤ t) (ht : t < (splitByX A.C.X_G P).length)
            (u : β) (hu012 : u ∈ (splitByX A.C.X_G P)[0]'h0 ∨ u ∈ (splitByX A.C.X_G P)[1]'h1 ∨ u ∈ (splitByX A.C.X_G P)[2]'h2)
            (huX : u ∉ A.C.X_G),
            ¬ GX.Reachable ⟨((splitByX A.C.X_G P)[t]'ht).head (A.C.Ts_ne hP _ (List.getElem_mem ht)),
                splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem ht) _ (List.head_mem _)⟩ ⟨u, huX⟩ := by
          intro t ht3 ht u hu012 huX hrc
          let S012 : Set ↥((A.C.X_G : Set β)ᶜ) := {v | v.1 ∈ (splitByX A.C.X_G P)[0]'h0 ∨ v.1 ∈ (splitByX A.C.X_G P)[1]'h1 ∨ v.1 ∈ (splitByX A.C.X_G P)[2]'h2}
          let Sge3 : Set ↥((A.C.X_G : Set β)ᶜ) := {v | ∃ (j : ℕ) (hj3 : 3 ≤ j) (hj : j < (splitByX A.C.X_G P).length), v.1 ∈ (splitByX A.C.X_G P)[j]'hj}
          obtain ⟨a0, ha0_012, a1, ⟨j, hj3, hj, ha1_j⟩, L', hL'nd, hL'ch, hL'ne, hL'h, hL'l, hL'mid⟩ :=
            ak3_shortest_bridge_induce (S := S012) (T := Sge3) hrc.symm hu012 ⟨t, ht3, ht, List.head_mem _⟩
          have hne_a : a0 ≠ a1 := fun h => by
            rw [h] at ha0_012
            rcases ha0_012 with hm | hm | hm
            · exact A.C.Ts_pair_disj hP h0 hj (by omega) hm ha1_j
            · exact A.C.Ts_pair_disj hP h1 hj (by omega) hm ha1_j
            · exact A.C.Ts_pair_disj hP h2 hj (by omega) hm ha1_j
          have hL'len2 : 2 ≤ L'.length := by
            rcases List.exists_cons_of_ne_nil hL'ne with ⟨x, tl, hxt⟩
            cases tl with
            | nil => exact (hne_a ((by simp [← hL'h, hxt] : a0 = x).trans (by simp [← hL'l, hxt] : a1 = x).symm)).elim
            | cons _ _ => rw [hxt]; simp
          obtain ⟨Qm', hL'eq⟩ : ∃ Qm' : List ↥((A.C.X_G : Set β)ᶜ), L' = a0 :: (Qm' ++ [a1]) := by
            rcases List.exists_cons_of_ne_nil hL'ne with ⟨x, tl, hxt⟩
            have hx : x = a0 := by simp [← hL'h, hxt]
            have htl_ne : tl ≠ [] := by intro h0'; rw [hxt, h0'] at hL'len2; simp at hL'len2
            have htl_l : tl.getLast htl_ne = a1 := by rw [← hL'l]; simp [hxt, List.getLast_cons htl_ne]
            refine ⟨tl.dropLast, ?_⟩; rw [hxt, hx, ← htl_l, List.dropLast_append_getLast htl_ne]
          have hQm'_nd : (Qm'.map Subtype.val).Nodup :=
            (List.nodup_append.mp (List.nodup_cons.mp (hL'eq ▸ hL'nd)).2).1.map Subtype.val_injective
          have hQm'_ch : (a0.1 :: (Qm'.map Subtype.val ++ [a1.1])).IsChain A.C.G.Adj := by
            have h := ak3_isChain_map_val (hL'eq ▸ hL'ch)
            rw [List.map_cons, List.map_append, List.map_cons, List.map_nil] at h; exact h
          have hQm'_ext : ∀ q ∈ Qm'.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
            have hwL : w ∈ L' := hL'eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hw)
            have hw0 : w ≠ a0 := fun h => (List.nodup_cons.mp (hL'eq ▸ hL'nd)).1 (h ▸ List.mem_append_left _ hw)
            have hw1 : w ≠ a1 := fun h =>
              (List.nodup_append.mp (List.nodup_cons.mp (hL'eq ▸ hL'nd)).2).2.2 w hw a1 List.mem_cons_self h
            have ⟨hnot012, hnotge3⟩ := hL'mid w hwL hw0 hw1
            refine ⟨fun hwP => ?_, fun hwr => ?_⟩
            · obtain ⟨idx, hidx, hwidx⟩ := A.mem_Ts_of_mem_P hP hwP w.2
              by_cases h0' : idx = 0
              · exact hnot012 (Or.inl (h0' ▸ hwidx))
              · by_cases h1' : idx = 1
                · exact hnot012 (Or.inr (Or.inl (h1' ▸ hwidx)))
                · by_cases h2' : idx = 2
                  · exact hnot012 (Or.inr (Or.inr (h2' ▸ hwidx)))
                  · exact hnotge3 ⟨idx, by omega, hidx, hwidx⟩
            · obtain ⟨z', _, hzw⟩ := exists_adj_in_chain_of_len_ge_two (hL'eq ▸ hL'ch) (by simp)
                (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
              exact z'.2 ((A.C.hr₀_adj z'.1).mp (hwr ▸ hzw))
          rcases ha0_012 with ha0_0 | ha0_1 | ha0_2
          · exact A.ca_kill_direct_far_bridge hP (by omega) hj ha0_0 ha1_j hQm'_nd hQm'_ext hQm'_ch
          · exact hkill_1_ge3 j hj3 hj a0.1 a1.1 ha0_1 ha1_j (Qm'.map Subtype.val) hQm'_nd hQm'_ext hQm'_ch
          · exact A.ca_kill_direct_far_bridge hP2 (r := j) (by omega) (by omega)
              (hTs2_0.symm ▸ List.mem_reverse.mpr ha0_2) ((hTs2_ge3 j hj3 (by omega)).symm ▸ ha1_j)
              hQm'_nd (fun q hq => ⟨fun hm => (hQm'_ext q hq).1 ((A.C.valid_mem_iff hP hP2 q).mpr hm), (hQm'_ext q hq).2⟩) hQm'_ch
        -- Pick `t ∈ {3, 4}` whose segment avoids `y_exc`!
        obtain ⟨t, ht3, ht, ht_avoids⟩ : ∃ (t : ℕ) (ht3 : 3 ≤ t) (ht : t < (splitByX A.C.X_G P).length),
            ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P)[t]'ht := by
          by_cases h3 : ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P)[3]'(by omega)
          · exact ⟨3, le_refl 3, by omega, h3⟩
          · push Not at h3; obtain ⟨y, hy_eq, hy3⟩ := h3
            refine ⟨4, by omega, by omega, fun y' hy' hm => ?_⟩
            have heq : y' = y := Option.some.inj (hy'.symm.trans hy_eq); subst heq
            exact A.C.Ts_pair_disj hP (by omega) (by omega) (by omega) hy3 hm
        -- Step D on `P` ⇒ `xs[0]` misses `comp(Ts[t])`!
        have hv1_ne_last : v1.1 ≠ ((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1)) := fun heq =>
          A.C.no_pred_bridge hP (a := 0) (b := 1) (by omega) (by omega) hQ0_nd hQ0_ext (hu0_last ▸ heq ▸ hQ0_ch)
        obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, _, hH1h, hH1l⟩ :=
          ak3_clique_ham_between (fun u hu v hv huv => hclq1 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
            (List.mem_toFinset.mpr hv1_1) (List.mem_toFinset.mpr (List.getLast_mem _)) hv1_ne_last
        have hH1p : H1.Perm ((splitByX A.C.X_G P)[1]'h1) :=
          (List.perm_ext_iff_of_nodup hH1nd (A.C.Ts_nodup hP h1)).mpr (fun u => by rw [hH1mem u, List.mem_toFinset])
        have hQ0_reach : ∀ q ∈ Q0, ∃ hqX : q ∉ A.C.X_G,
            GX.Reachable ⟨((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)),
              splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)⟩ ⟨q, hqX⟩ := fun q hq => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
          have hr1 := ak3_reachable_mem_of_chain hQ0_sub_ch List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          have hu0_eq : u0 = ⟨((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)),
              splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)⟩ := Subtype.ext hu0_last
          exact ⟨w.2, hu0_eq ▸ hr1⟩
        have hmiss_x0 : ∀ (w : β) (hwX : w ∉ A.C.X_G),
            GX.Reachable ⟨((splitByX A.C.X_G P)[t]'ht).head (A.C.Ts_ne hP _ (List.getElem_mem ht)),
              splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem ht) _ (List.head_mem _)⟩ ⟨w, hwX⟩ →
            ¬ A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) w := fun w hwX hrc hx0w =>
          A.C.stepD_x0_misses_other_comp_gen hP hH1ne hH1ch hH1p hH1l hQ0_nd hQ0_ext hQ0_reach
            (by rw [hH1h, ← hu0_last]; exact hQ0_ch) (by omega) ht
            (fun j hj hj2 _ => hclq_ge2 j hj2 hj)
            (fun u hu01 huX hrc' => hno_cross_012 t ht3 ht u (hu01.elim Or.inl (fun h => Or.inr (Or.inl h))) huX hrc')
            hwX hrc hx0w
        -- Step D on `P2` ⇒ `xs2[0] = xs[1]` misses `comp(Ts[t])`!
        let Q1r := Q1.reverse
        have hQ1r_nd : Q1r.Nodup := List.nodup_reverse.mpr hQ1_nd
        have hQ1r_ext : ∀ q ∈ Q1r, q ∉ P2 ∧ q ≠ A.C.r₀ := fun q hq => by
          have hq' := List.mem_reverse.mp hq
          exact ⟨fun hm => (hQ1_ext q hq').1 ((A.C.valid_mem_iff hP hP2 q).mpr hm), (hQ1_ext q hq').2⟩
        have hQ1r_ch : (u1.1 :: (Q1r ++ [w1.1])).IsChain A.C.G.Adj := by
          have h1' := isChain_reverse_of hQ1_ch; simpa [Q1r, List.reverse_cons, List.reverse_append] using h1'
        have hu1_in_P2_0 : u1.1 ∈ (splitByX A.C.X_G P2)[0]'(by omega) := hTs2_0.symm ▸ List.mem_reverse.mpr hu1_r
        have hw1_in_P2_1 : w1.1 ∈ (splitByX A.C.X_G P2)[1]'(by omega) := hTs2_1.symm ▸ List.mem_reverse.mpr hw1_1
        have hu1_last2 : u1.1 = ((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) := by
          by_contra hne
          have hne_t : Q1r ++ [w1.1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          let w := (Q1r ++ [w1.1]).head hne_t
          have hadj : A.C.G.Adj u1.1 w := (ak3_isChain_cons_head_tail hne_t hQ1r_ch).1
          rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP2 hu1_in_P2_0 hne hadj with hw0 | hwX
          · cases hQ : Q1r with
            | nil =>
              have : w = w1.1 := by simp [w, hQ]
              exact A.C.Ts_pair_disj hP2 (by omega) (by omega) (by omega) (this ▸ hw0) hw1_in_P2_1
            | cons q qt =>
              have : w = q := by simp [w, hQ]
              exact (hQ1r_ext q (hQ ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP2 (List.getElem_mem _) (this ▸ hw0))
          · cases hQ : Q1r with
            | nil =>
              have : w = w1.1 := by simp [w, hQ]
              exact w1.2 (this ▸ hwX)
            | cons q qt =>
              have : w = q := by simp [w, hQ]
              exact (hQ1r_ext q (hQ ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP2 q).mpr (this ▸ hwX) |> List.mem_of_mem_filter)
        have hw1_ne_last2 : w1.1 ≠ ((splitByX A.C.X_G P2)[1]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) := fun heq =>
          A.C.no_pred_bridge hP2 (a := 0) (b := 1) (by omega) (by rw [A.C.xs_len hP2]; omega) hQ1r_nd hQ1r_ext (hu1_last2 ▸ heq ▸ hQ1r_ch)
        have hclq_P2_1 : ∀ u ∈ (splitByX A.C.X_G P2)[1]'(by omega), ∀ v ∈ (splitByX A.C.X_G P2)[1]'(by omega), u ≠ v → A.C.G.Adj u v :=
          fun u hu v hv huv => hclq1 u (List.mem_reverse.mp (hTs2_1 ▸ hu)) v (List.mem_reverse.mp (hTs2_1 ▸ hv)) huv
        obtain ⟨H1', hH1'ne, hH1'nd, hH1'ch, hH1'mem, _, hH1'h, hH1'l⟩ :=
          ak3_clique_ham_between (fun u hu v hv huv => hclq_P2_1 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
            (List.mem_toFinset.mpr hw1_in_P2_1) (List.mem_toFinset.mpr (List.getLast_mem _)) hw1_ne_last2
        have hH1'p : H1'.Perm ((splitByX A.C.X_G P2)[1]'(by omega)) :=
          (List.perm_ext_iff_of_nodup hH1'nd (A.C.Ts_nodup hP2 (by omega))).mpr (fun u => by rw [hH1'mem u, List.mem_toFinset])
        have hQ1r_reach : ∀ q ∈ Q1r, ∃ hqX : q ∉ A.C.X_G,
            GX.Reachable ⟨((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.getLast_mem _)⟩ ⟨q, hqX⟩ := fun q hq => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hq)
          have h1' : L = (u0 :: Qpre) ++ (w1 :: (Q1_sub ++ [u1])) := by simp [hL_eq, hQm1, List.append_assoc]
          have hsub_ch := isChain_of_append_r_bj (h1' ▸ hLch)
          have hr1 := ak3_reachable_mem_of_chain hsub_ch
            (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          have hu1_eq : u1 = ⟨((splitByX A.C.X_G P2)[0]'(by omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.getLast_mem _)⟩ := Subtype.ext hu1_last2
          exact ⟨w.2, hu1_eq ▸ hr1⟩
        have ht_P2 : (splitByX A.C.X_G P2)[t]'(by omega) = (splitByX A.C.X_G P)[t]'ht := hTs2_ge3 t ht3 (by omega)
        have hmiss_x1 : ∀ (w : β) (hwX : w ∉ A.C.X_G),
            GX.Reachable ⟨((splitByX A.C.X_G P)[t]'ht).head (A.C.Ts_ne hP _ (List.getElem_mem ht)),
              splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem ht) _ (List.head_mem _)⟩ ⟨w, hwX⟩ →
            ¬ A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega)) w := fun w hwX hrc hx1w => by
          have hrc2 : GX.Reachable ⟨((splitByX A.C.X_G P2)[t]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩ ⟨w, hwX⟩ := by
            simpa only [ht_P2] using hrc
          have hclq_P2_ge2 : ∀ (j : ℕ) (hj : j < (splitByX A.C.X_G P2).length), 2 ≤ j →
              GX.Reachable ⟨((splitByX A.C.X_G P2)[t]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
                  splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩
                ⟨((splitByX A.C.X_G P2)[j]'hj).head (A.C.Ts_ne hP2 _ (List.getElem_mem hj)),
                  splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem hj) _ (List.head_mem _)⟩ →
              ∀ u ∈ (splitByX A.C.X_G P2)[j]'hj, ∀ v ∈ (splitByX A.C.X_G P2)[j]'hj, u ≠ v → A.C.G.Adj u v := by
            intro j hj hj2 _ u hu v hv huv
            by_cases hj2eq : j = 2
            · subst hj2eq; exact hclq0 u ((hTs2_2mem u).mp hu) v ((hTs2_2mem v).mp hv) huv
            · exact hclq_ge2 j (by omega) (by omega) u (hTs2_ge3 j (by omega) hj ▸ hu) v (hTs2_ge3 j (by omega) hj ▸ hv) huv
          have hno_cross2 : ∀ u, (u ∈ (splitByX A.C.X_G P2)[0]'(by omega) ∨ u ∈ (splitByX A.C.X_G P2)[1]'(by omega)) →
              ∀ (huX : u ∉ A.C.X_G),
              ¬ GX.Reachable ⟨((splitByX A.C.X_G P2)[t]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
                  splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩ ⟨u, huX⟩ := by
            intro u hu01 huX hrc'
            have hrc'' : GX.Reachable ⟨((splitByX A.C.X_G P)[t]'ht).head (A.C.Ts_ne hP _ (List.getElem_mem ht)),
                splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem ht) _ (List.head_mem _)⟩ ⟨u, huX⟩ := by
              simpa only [ht_P2] using hrc'
            rcases hu01 with hu0' | hu1'
            · exact hno_cross_012 t ht3 ht u (Or.inr (Or.inr (List.mem_reverse.mp (hTs2_0 ▸ hu0')))) huX hrc''
            · exact hno_cross_012 t ht3 ht u (Or.inr (Or.inl (List.mem_reverse.mp (hTs2_1 ▸ hu1')))) huX hrc''
          exact A.C.stepD_x0_misses_other_comp_gen hP2 hH1'ne hH1'ch hH1'p hH1'l hQ1r_nd hQ1r_ext hQ1r_reach
            (by rw [hH1'h, ← hu1_last2]; exact hQ1r_ch) (by omega) (by omega)
            hclq_P2_ge2 hno_cross2 hwX hrc2 (hxs2_0.symm ▸ hx1w)
        have hne01 : (P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ≠
            (P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega) := fun heq =>
          (by omega : 0 ≠ 1) ((List.Nodup.getElem_inj_iff (A.C.xs_nodup hP)).mp heq)
        exact A.comp_misses_at_most_one_X (splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem ht) _ (List.head_mem _))
          (A.C.Ts_not_r₀ hP (List.getElem_mem ht) (List.head_mem _))
          (fun y hy heq => ht_avoids y hy (heq ▸ List.head_mem _))
          ((A.C.xs_mem hP _).mp (List.getElem_mem _)) ((A.C.xs_mem hP _).mp (List.getElem_mem _))
          hne01 hmiss_x0 hmiss_x1
  · -- `Qm` avoids `Ts[1]` too ⇒ direct far bridge!
    push Not at hhit1
    have hQm_nd : (Qm.map Subtype.val).Nodup :=
      (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).1.map Subtype.val_injective
    have hQm_ext : ∀ q ∈ Qm.map Subtype.val, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
      exact ⟨fun hwP => hhit1 w hw ((hQm_props w hw).2 hwP), (hQm_props w hw).1⟩
    have hQm_ch : (u0.1 :: (Qm.map Subtype.val ++ [u1.1])).IsChain A.C.G.Adj := by
      have h := ak3_isChain_map_val (hL_eq ▸ hLch)
      rw [List.map_cons, List.map_append, List.map_cons, List.map_nil] at h; exact h
    exact A.ca_kill_direct_far_bridge hP hr2 hr hu0_0 hu1_r hQm_nd hQm_ext hQm_ch

/-- **Step 4.2 (`ca_coupled_x0_misses_comp`)**: Whenever `Ts[0]` and `Ts[1]` lie in the same
`G - X_G` component in valid `P`, `xs[0]` misses every `G - X_G` component `comp(Ts[r])` (`r ≥ 2`)
all of whose segments are cliques! -/
private lemma ca_coupled_x0_misses_comp (A : CaseACore β) {P : List β} (hP : A.C.IsValid P)
    (h01 : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX A.C.X_G P)[0]'(by rw [A.C.Ts_len hP]; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem _) _ (List.head_mem _)⟩
      ⟨((splitByX A.C.X_G P)[1]'(by rw [A.C.Ts_len hP]; have := A.hm5; omega)).head (A.C.Ts_ne hP _ (List.getElem_mem _)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem _) _ (List.head_mem _)⟩)
    {r : ℕ} (hr2 : 2 ≤ r) (hr : r < (splitByX A.C.X_G P).length)
    (hclq_comp : ∀ (j : ℕ) (hj : j < (splitByX A.C.X_G P).length), 2 ≤ j →
      (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
        ⟨((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)),
          splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P)[j]'hj).head (A.C.Ts_ne hP _ (List.getElem_mem hj)),
          splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩ →
      ∀ u ∈ (splitByX A.C.X_G P)[j]'hj, ∀ v ∈ (splitByX A.C.X_G P)[j]'hj, u ≠ v → A.C.G.Adj u v)
    {w : β} (hwX : w ∉ A.C.X_G)
    (hreach : (A.C.G.induce ((A.C.X_G : Set β)ᶜ)).Reachable
      ⟨((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩ ⟨w, hwX⟩) :
    ¬ A.C.G.Adj ((P.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP]; have := A.hm5; omega)) w := by
  classical
  intro hx0w
  let GX := A.C.G.induce ((A.C.X_G : Set β)ᶜ)
  have hTs_len : (splitByX A.C.X_G P).length = A.C.m + 1 := A.C.Ts_len hP
  have hxs_len : (P.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP
  have hm5 := A.hm5
  have h0 : 0 < (splitByX A.C.X_G P).length := by omega
  have h1 : 1 < (splitByX A.C.X_G P).length := by omega
  -- Shortest bridge `L` in `GX` from `Ts[0]` to `Ts[1]`.
  let S0 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P)[0]'h0}
  let S1 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P)[1]'h1}
  obtain ⟨u0, hu0_0, u1, hu1_1, L, hLnd, hLch, hL_ne, hLh, hLl, hLmid⟩ :=
    ak3_shortest_bridge_induce (S := S0) (T := S1) h01 (List.head_mem _) (List.head_mem _)
  have hne_01 : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hP h0 h1 (by omega) (h ▸ hu0_0) hu1_1
  have hL_len2 : 2 ≤ L.length := by
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
    cases t with
    | nil => exact (hne_01 ((by simp [← hLh, hat] : u0 = a).trans (by simp [← hLl, hat] : u1 = a).symm)).elim
    | cons _ _ => rw [hat]; simp
  obtain ⟨Qm, hL_eq⟩ : ∃ Qm : List ↥((A.C.X_G : Set β)ᶜ), L = u0 :: (Qm ++ [u1]) := by
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨a, t, hat⟩
    have ha : a = u0 := by simp [← hLh, hat]
    have ht_ne : t ≠ [] := by intro h0'; rw [hat, h0'] at hL_len2; simp at hL_len2
    have htl : t.getLast ht_ne = u1 := by rw [← hLl]; simp [hat, List.getLast_cons ht_ne]
    refine ⟨t.dropLast, ?_⟩; rw [hat, ha, ← htl, List.dropLast_append_getLast ht_ne]
  let Qint := Qm.map Subtype.val
  have hQnd : Qint.Nodup := (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).1.map Subtype.val_injective
  have hQch : (u0.1 :: (Qint ++ [u1.1])).IsChain A.C.G.Adj := by
    have h := ak3_isChain_map_val (hL_eq ▸ hLch)
    rw [List.map_cons, List.map_append, List.map_cons, List.map_nil] at h; exact h
  -- `Ts[0]` is coupled!
  have hcoupled : ∃ u ∈ (splitByX A.C.X_G P)[0]'h0,
      ∃ z, z ∉ (splitByX A.C.X_G P)[0]'h0 ∧ z ∉ A.C.X_G ∧ A.C.G.Adj u z := by
    have hne_t : Qm ++ [u1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    let z := (Qm ++ [u1]).head hne_t
    have hz_adj : A.C.G.Adj u0.1 z.1 := (ak3_isChain_cons_head_tail hne_t (hL_eq ▸ hLch)).1
    have hz_not0 : z.1 ∉ (splitByX A.C.X_G P)[0]'h0 := by
      cases hQ : Qm with
      | nil =>
        have hzeq : z = u1 := by simp [z, hQ]
        rw [hzeq]; exact fun hm => A.C.Ts_pair_disj hP h0 h1 (by omega) hm hu1_1
      | cons a t =>
        have hzeq : z = a := by simp [z, hQ]
        rw [hzeq]
        have haL : a ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ (hQ ▸ List.mem_cons_self))
        have hane0 : a ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ (hQ ▸ List.mem_cons_self))
        have hane1 : a ≠ u1 := fun h => (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 a (hQ ▸ List.mem_cons_self) u1 List.mem_cons_self h
        exact (hLmid a haL hane0 hane1).1
    exact ⟨u0.1, hu0_0, z.1, hz_not0, z.2, hz_adj⟩
  -- `Qint` avoids `P` and `r₀` (if `q ∈ Ts[j]` for `j ≥ 2`, contradicts `ca_front_not_reachable_ge2`!).
  have hQext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ A.C.r₀ := fun q hq => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have hvL : v ∈ L := hL_eq ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hv)
    have hv0 : v ≠ u0 := fun h => (List.nodup_cons.mp (hL_eq ▸ hLnd)).1 (h ▸ List.mem_append_left _ hv)
    have hv1 : v ≠ u1 := fun h => (List.nodup_append.mp (List.nodup_cons.mp (hL_eq ▸ hLnd)).2).2.2 v hv u1 List.mem_cons_self h
    have ⟨hnot0, hnot1⟩ := hLmid v hvL hv0 hv1
    refine ⟨fun hvP => ?_, fun hvr => ?_⟩
    · obtain ⟨j, hj, hvj⟩ := A.mem_Ts_of_mem_P hP hvP v.2
      by_cases hj0 : j = 0
      · subst hj0; exact hnot0 hvj
      · by_cases hj1 : j = 1
        · subst hj1; exact hnot1 hvj
        · have hr_0_u0 := ak3_reachable_induce_mem_of_chain (S := (A.C.X_G : Set β)ᶜ) (A.C.Ts_chain hP h0)
            (fun x hx => splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) x hx)
            (List.head_mem (A.C.Ts_ne hP _ (List.getElem_mem h0))) hu0_0
          have hr_u0_v := ak3_reachable_mem_of_chain (hL_eq ▸ hLch) List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
          have hr_v_j := ak3_reachable_induce_mem_of_chain (S := (A.C.X_G : Set β)ᶜ) (A.C.Ts_chain hP hj)
            (fun x hx => splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) x hx)
            hvj (List.head_mem (A.C.Ts_ne hP _ (List.getElem_mem hj)))
          exact A.ca_front_not_reachable_ge2 hP (by omega) hj ((hr_0_u0.trans hr_u0_v).trans hr_v_j)
    · obtain ⟨z', _, hzw⟩ := exists_adj_in_chain_of_len_ge_two (hL_eq ▸ hLch) (by simp)
        (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
      exact z'.2 ((A.C.hr₀_adj z'.1).mp (hvr ▸ hzw))
  -- `u0 = b0`, `u1 ≠ b1`, and `Ts[1]` is a clique!
  have hu0_last : u0.1 = ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) := by
    by_contra hne
    have hne_t : Qint ++ [u1.1] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    let z := (Qint ++ [u1.1]).head hne_t
    have hadj : A.C.G.Adj u0.1 z := (ak3_isChain_cons_head_tail hne_t hQch).1
    rcases A.C.front_interior_isolated_of_alpha A.hα_r₀ hP hu0_0 hne hadj with hz0 | hzX
    · cases hQ : Qint with
      | nil =>
        have hzeq : z = u1.1 := by simp [z, hQ]
        exact A.C.Ts_pair_disj hP h0 h1 (by omega) (hzeq ▸ hz0) hu1_1
      | cons q qt =>
        have hzeq : z = q := by simp [z, hQ]
        exact (hQext q (hQ ▸ List.mem_cons_self)).1 (A.C.Ts_mem_P hP (List.getElem_mem h0) (hzeq ▸ hz0))
    · cases hQ : Qint with
      | nil =>
        have hzeq : z = u1.1 := by simp [z, hQ]
        exact u1.2 (hzeq ▸ hzX)
      | cons q qt =>
        have hzeq : z = q := by simp [z, hQ]
        exact (hQext q (hQ ▸ List.mem_cons_self)).1 ((A.C.xs_mem hP q).mpr (hzeq ▸ hzX) |> List.mem_of_mem_filter)
  have hu1_ne_last : u1.1 ≠ ((splitByX A.C.X_G P)[1]'h1).getLast (A.C.Ts_ne hP _ (List.getElem_mem h1)) := fun heq =>
    A.C.no_pred_bridge hP (a := 0) (b := 1) (by omega) (by omega) hQnd hQext (hu0_last ▸ heq ▸ hQch)
  have hclq1 : ∀ u ∈ (splitByX A.C.X_G P)[1]'h1, ∀ v ∈ (splitByX A.C.X_G P)[1]'h1, u ≠ v → A.C.G.Adj u v := by
    have ⟨_, _, hmiss⟩ := A.coupled_Xin_miss_at_most_one hP hcoupled
    by_cases hx1 : ∃ z ∈ (splitByX A.C.X_G P)[0]'h0,
        z ≠ ((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)) ∧
        A.C.G.Adj z ((P.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega))
    · obtain ⟨z, hz0, hzb0, hzx1⟩ := hx1
      exact A.clique_of_mem_Xin hP (le_refl 1) (by omega) hz0 hzb0 hzx1
    · refine A.seg1_clique_of_all_ge2_Xin hP (fun t ht2 ht => ?_)
      rcases hmiss 1 t (le_refl 1) (by omega) (by omega) ht (by omega) with h1' | ht'
      · exact (hx1 h1').elim
      · exact ht'
  obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, _, hH1h, hH1l⟩ :=
    ak3_clique_ham_between (fun u hu v hv huv => hclq1 u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) huv)
      (List.mem_toFinset.mpr hu1_1) (List.mem_toFinset.mpr (List.getLast_mem _)) hu1_ne_last
  have hH1p : H1.Perm ((splitByX A.C.X_G P)[1]'h1) :=
    (List.perm_ext_iff_of_nodup hH1nd (A.C.Ts_nodup hP h1)).mpr (fun u => by rw [hH1mem u, List.mem_toFinset])
  have hQreach : ∀ q ∈ Qint, ∃ hqX : q ∉ A.C.X_G,
      GX.Reachable ⟨((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)⟩ ⟨q, hqX⟩ := fun q hq => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have hu0_eq : u0 = ⟨((splitByX A.C.X_G P)[0]'h0).getLast (A.C.Ts_ne hP _ (List.getElem_mem h0)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem h0) _ (List.getLast_mem _)⟩ := Subtype.ext hu0_last
    exact ⟨v.2, hu0_eq ▸ ak3_reachable_mem_of_chain (hL_eq ▸ hLch)
      List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_left _ hv))⟩
  have hno_cross : ∀ u, (u ∈ (splitByX A.C.X_G P)[0]'h0 ∨ u ∈ (splitByX A.C.X_G P)[1]'h1) →
      ∀ (huX : u ∉ A.C.X_G),
      ¬ GX.Reachable ⟨((splitByX A.C.X_G P)[r]'hr).head (A.C.Ts_ne hP _ (List.getElem_mem hr)),
          splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hr) _ (List.head_mem _)⟩ ⟨u, huX⟩ := by
    intro u hu01 huX hrc
    rcases hu01 with hu0' | hu1'
    · exact A.ca_front_not_reachable_ge2 hP hr2 hr ((A.ca_Ts_head_reachable hP h0 hu0').trans hrc.symm)
    · exact A.ca_front_not_reachable_ge2 hP hr2 hr ((h01.trans (A.ca_Ts_head_reachable hP h1 hu1')).trans hrc.symm)
  exact A.C.stepD_x0_misses_other_comp_gen hP hH1ne hH1ch hH1p hH1l hQnd hQext hQreach
    (by rw [hH1h, ← hu0_last]; exact hQch) hr2 hr hclq_comp hno_cross hwX hreach hx0w

/-- Pure Finset pigeonhole helper: if `f : Fin N → γ` has image cardinality `≤ c` with `c + d ≤ N`
and `1 ≤ d`, then at least `d + 1` indices share their image value with another index. -/
private lemma ak3_pigeonhole_merged {γ : Type*} [DecidableEq γ] {N c d : ℕ}
    (f : Fin N → γ) (himg : (Finset.univ.image f).card ≤ c) (hcd : c + d ≤ N) (hd : 1 ≤ d) :
    d + 1 ≤ (Finset.univ.filter (fun i : Fin N => ∃ j : Fin N, j ≠ i ∧ f j = f i)).card := by
  classical
  let Img := Finset.univ.image f
  let M := Finset.univ.filter (fun i : Fin N => ∃ j : Fin N, j ≠ i ∧ f j = f i)
  let S := Finset.univ.filter (fun i : Fin N => ∀ j : Fin N, f j = f i → j = i)
  let Img1 := S.image f
  have hMS_sum : M.card + S.card = N := by
    have hdisj : Disjoint M S := Finset.disjoint_left.mpr fun i hiM hiS => by
      obtain ⟨j, hji, hfj⟩ := (Finset.mem_filter.mp hiM).2
      exact hji ((Finset.mem_filter.mp hiS).2 j hfj)
    have hunion : M ∪ S = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, M, S]
      by_cases h : ∃ j : Fin N, j ≠ i ∧ f j = f i
      · exact Or.inl h
      · push Not at h; exact Or.inr fun j hfj => by_contra fun hne => h j hne hfj
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS_eq : S.card = Img1.card := (Finset.card_image_of_injOn (s := S) fun a ha b hb hab =>
    ((Finset.mem_filter.mp ha).2 b hab.symm).symm).symm
  have hImg1_sub : Img1 ⊆ Img := Finset.image_subset_image (Finset.subset_univ _)
  have hImg_le : Img.card ≤ c := himg
  have hImg1_lt : Img1.card < Img.card := by
    by_contra hge
    have heq : Img1 = Img := Finset.eq_of_subset_of_card_le hImg1_sub (by omega)
    have hS_all : S = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      have hfi : f i ∈ Img1 := heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      obtain ⟨k, hkS, hfk⟩ := Finset.mem_image.mp hfi
      have hik : i = k := (Finset.mem_filter.mp hkS).2 i hfk.symm
      exact hik ▸ hkS
    rw [hS_all, Finset.card_univ, Fintype.card_fin] at hS_eq
    have := Finset.card_le_card hImg1_sub; omega
  change d + 1 ≤ M.card; omega

/-- **Master `CaseACore` Closure (`CaseACore.false`)**: Stage D Double-Miss Checkmate closes
BOTH Case A (`y_exc = none`) and Subcase B1(b) `u ≤ k` (`y_exc = some y₁`) in one shot! -/
private lemma ca_false (A : CaseACore β) : False := by
  classical
  let GX := A.C.G.induce ((A.C.X_G : Set β)ᶜ)
  have : Finite GX.ConnectedComponent := Finite.of_surjective GX.connectedComponentMk Quot.exists_rep
  let : Fintype GX.ConnectedComponent := Fintype.ofFinite _
  have hu_card : Fintype.card GX.ConnectedComponent ≤ A.k := by
    simpa only [Nat.card_eq_fintype_card] using A.hu_le_k
  let c_r0 : GX.ConnectedComponent := GX.connectedComponentMk ⟨A.C.r₀, A.C.hr₀X⟩
  have hseg_ne_r0 : ∀ (P : List β) (hP : A.C.IsValid P) (j : ℕ) (hj : j < (splitByX A.C.X_G P).length),
      GX.connectedComponentMk ⟨((splitByX A.C.X_G P)[j]'hj).head (A.C.Ts_ne hP _ (List.getElem_mem hj)),
        splitByX_disjoint_X A.C.X_G P _ (List.getElem_mem hj) _ (List.head_mem _)⟩ ≠ c_r0 := by
    intro P hP j hj heq
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact heq).symm
    cases W with
    | nil => exact hWne rfl
    | cons a t =>
      cases t with
      | nil =>
        have h1' : a = A.C.r₀ := by simpa using hWh
        have h2' : a = ((splitByX A.C.X_G P)[j]'hj).head (A.C.Ts_ne hP _ (List.getElem_mem hj)) := by simpa using hWl
        exact A.C.Ts_not_r₀ hP (List.getElem_mem hj) (List.head_mem _) (h2'.symm.trans h1')
      | cons b s =>
        have hab : A.C.G.Adj A.C.r₀ b := (by simpa using hWh : a = A.C.r₀) ▸ (List.isChain_cons_cons.mp hWch).1
        exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G) ((A.C.hr₀_adj b).mp hab)
  have hm5 := A.hm5
  have hm_eq := A.hm_eq
  have hk4 := A.hk4
  -- Step 1: Find a valid path `P1` whose front segment `Ts1[0]` is merged with `Ts1[1]`!
  obtain ⟨P1, hP1, hP1_01⟩ : ∃ (P1 : List β) (hP1 : A.C.IsValid P1),
      GX.Reachable
        ⟨((splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P1)[1]'(by rw [A.C.Ts_len hP1]; omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ := by
    -- Pick `P0` (`A.C.P₀` or `A.C.P₀.reverse`) so that `Ts0[0]` avoids `y_exc`.
    obtain ⟨P0, hP0, hP0_no_y⟩ : ∃ (P0 : List β) (hP0 : A.C.IsValid P0),
        ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G P0)[0]'(by rw [A.C.Ts_len hP0]; omega) := by
      by_cases h0y : ∀ y, A.y_exc = some y → y ∉ (splitByX A.C.X_G A.C.P₀)[0]'(by rw [A.C.Ts_len A.C.valid_P₀]; omega)
      · exact ⟨A.C.P₀, A.C.valid_P₀, h0y⟩
      · push Not at h0y; obtain ⟨y, hy_eq, hy0⟩ := h0y
        have hPrev := A.C.reverse_valid A.C.valid_P₀
        have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse A.C.valid_P₀
        have h0r : (splitByX A.C.X_G A.C.P₀.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) =
            ((splitByX A.C.X_G A.C.P₀)[A.C.m]'(by rw [A.C.Ts_len A.C.valid_P₀]; omega)).reverse := by
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; rw [A.C.Ts_len A.C.valid_P₀]; omega
        refine ⟨A.C.P₀.reverse, hPrev, fun y' hy' hm => ?_⟩
        have heq : y' = y := Option.some.inj (hy'.symm.trans hy_eq); subst heq
        exact A.C.Ts_pair_disj A.C.valid_P₀ (by rw [A.C.Ts_len A.C.valid_P₀]; omega)
          (by rw [A.C.Ts_len A.C.valid_P₀]; omega) (by omega) hy0 (List.mem_reverse.mp (h0r ▸ hm))
    have hTs0_len : (splitByX A.C.X_G P0).length = A.C.m + 1 := A.C.Ts_len hP0
    have hxs0_len : (P0.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP0
    let compOf : Fin (A.C.m + 1) → GX.ConnectedComponent := fun j =>
      GX.connectedComponentMk ⟨((splitByX A.C.X_G P0)[j.1]'(by omega)).head (A.C.Ts_ne hP0 _ (List.getElem_mem _)),
        splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem _) _ (List.head_mem _)⟩
    by_cases h0m : ∃ j : Fin (A.C.m + 1), j.1 ≠ 0 ∧ compOf j = compOf ⟨0, by omega⟩
    · obtain ⟨j, hjne, hjeq⟩ := h0m
      have hj1 : j.1 = 1 := by
        by_contra hne1
        exact A.ca_front_not_reachable_ge2 hP0 (by omega) (by omega) (SimpleGraph.ConnectedComponent.exact hjeq.symm)
      exact ⟨P0, hP0, SimpleGraph.ConnectedComponent.exact (by simpa [compOf, hj1] using hjeq.symm)⟩
    · -- `Ts0[0]` is isolated from all `Ts0[1..m]`; at least 4 indices in `{1..m}` are merged!
      push Not at h0m
      let f1 : Fin A.C.m → GX.ConnectedComponent := fun i => compOf ⟨i.1 + 1, by omega⟩
      have hf1_sub : Finset.univ.image f1 ⊆ (Finset.univ.erase c_r0).erase (compOf ⟨0, by omega⟩) := by
        intro c hc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_erase.mpr ⟨h0m ⟨i.1 + 1, by omega⟩ (Nat.succ_ne_zero i.1),
          Finset.mem_erase.mpr ⟨hseg_ne_r0 P0 hP0 (i.1 + 1) (by omega), Finset.mem_univ _⟩⟩
      have h0_ne_r0 : compOf ⟨0, by omega⟩ ≠ c_r0 := hseg_ne_r0 P0 hP0 0 (by omega)
      have hf1_card : (Finset.univ.image f1).card ≤ A.k - 2 := by
        have hle := Finset.card_le_card hf1_sub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_r0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
        omega
      let M1 := Finset.univ.filter (fun i : Fin A.C.m => ∃ j : Fin A.C.m, j ≠ i ∧ f1 j = f1 i)
      have hM1_ge4 : 4 ≤ M1.card := ak3_pigeonhole_merged f1 hf1_card (by omega) (by omega)
      -- At least `m - 2` indices in `{1..m-1}` are rotatable from `Ts0[0]`, PLUS `i = m` via `P0.reverse`!
      have hcan_rot : ∃ i ∈ M1, (i.1 + 1 = A.C.m) ∨
          (∃ (hi_lt : i.1 + 1 < (P0.filter (fun u => decide (u ∈ A.C.X_G))).length),
            ∃ z ∈ (splitByX A.C.X_G P0)[0]'(by omega),
              (((splitByX A.C.X_G P0)[0]'(by omega)).length = 1 ∨
                z ≠ ((splitByX A.C.X_G P0)[0]'(by omega)).getLast (A.C.Ts_ne hP0 _ (List.getElem_mem _))) ∧
              A.C.G.Adj z ((P0.filter (fun u => decide (u ∈ A.C.X_G)))[i.1 + 1]'hi_lt)) := by
        have h0_lt0 : 0 < (splitByX A.C.X_G P0).length := by omega
        let GoodX : Finset β := A.C.X_G.filter (fun x =>
          ∃ z ∈ (splitByX A.C.X_G P0)[0]'h0_lt0,
            (((splitByX A.C.X_G P0)[0]'h0_lt0).length = 1 ∨
              z ≠ ((splitByX A.C.X_G P0)[0]'h0_lt0).getLast (A.C.Ts_ne hP0 _ (List.getElem_mem h0_lt0))) ∧
            A.C.G.Adj z x)
        have hGoodX_ge : A.C.m - 2 ≤ GoodX.card := by
          by_cases hlen1 : ((splitByX A.C.X_G P0)[0]'h0_lt0).length = 1
          · let y0 := ((splitByX A.C.X_G P0)[0]'h0_lt0).head (A.C.Ts_ne hP0 _ (List.getElem_mem h0_lt0))
            have hy0_notX : y0 ∉ A.C.X_G := splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem h0_lt0) _ (List.head_mem _)
            have hDne : ({y0} : Finset β).Nonempty := Finset.singleton_nonempty y0
            have hdisj : Disjoint ({y0} : Finset β) GoodX := Finset.disjoint_left.mpr fun u hu hg =>
              hy0_notX (Finset.mem_singleton.mp hu ▸ (Finset.mem_filter.mp hg).1)
            have hsep : ∀ a ∈ ({y0} : Finset β), ∀ u, A.C.G.Adj a u → u ∈ ({y0} : Finset β) ∨ u ∈ GoodX := by
              intro a ha u hau
              rw [Finset.mem_singleton.mp ha] at hau
              -- `y0` is `Ts0[0].head`; cannot touch outside `P0` (`not_adj_head0_ext`), cannot touch `r₀`,
              -- cannot touch `Ts0[j]` (`j ≥ 1`, else `Ts0[0]` merged with `Ts0[j]`!).
              by_cases huX : u ∈ A.C.X_G
              · exact Or.inr (Finset.mem_filter.mpr ⟨huX, y0, List.head_mem _, Or.inl hlen1, hau⟩)
              · exfalso
                by_cases huP : u ∈ P0
                · obtain ⟨j, hj, huj⟩ := A.mem_Ts_of_mem_P hP0 huP huX
                  by_cases hj0 : j = 0
                  · subst hj0
                    rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP0 _ (List.getElem_mem h0_lt0)) with ⟨a', t, hat⟩
                    cases t with
                    | nil =>
                      have : u = y0 := by
                        have h1' : u = a' := by simpa [hat] using huj
                        have h2' : y0 = a' := by simp [y0, hat]
                        exact h1'.trans h2'.symm
                      exact hau.ne this.symm
                    | cons _ _ => rw [hat] at hlen1; simp at hlen1
                  · have hr_u := ak3_reachable_induce_mem_of_chain (S := (A.C.X_G : Set β)ᶜ) (A.C.Ts_chain hP0 hj)
                      (fun v hv => splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem hj) v hv)
                      huj (List.head_mem (A.C.Ts_ne hP0 _ (List.getElem_mem hj)))
                    have hau' : GX.Adj ⟨y0, hy0_notX⟩ ⟨u, huX⟩ := hau
                    have hr0j : GX.Reachable ⟨y0, hy0_notX⟩
                        ⟨((splitByX A.C.X_G P0)[j]'hj).head (A.C.Ts_ne hP0 _ (List.getElem_mem hj)),
                          splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem hj) _ (List.head_mem _)⟩ :=
                      hau'.reachable.trans hr_u
                    exact h0m ⟨j, by omega⟩ hj0 (SimpleGraph.ConnectedComponent.sound hr0j.symm)
                · exact A.C.not_adj_head0_ext hP0 huP hau
            have hge := A.hnbhd_nonexc {y0} GoodX hDne (Finset.disjoint_singleton_left.mpr hy0_notX)
              (by rw [Finset.mem_singleton]; exact (A.C.Ts_not_r₀ hP0 (List.getElem_mem h0_lt0) (List.head_mem _)).symm)
              (fun h => A.C.hr₀X (Finset.mem_filter.mp h).1)
              (fun y hy hm => hP0_no_y y hy (Finset.mem_singleton.mp hm ▸ List.head_mem _))
              hdisj hsep
            omega
          · have hlen2 : 2 ≤ ((splitByX A.C.X_G P0)[0]'h0_lt0).length := by
              have := List.length_pos_of_ne_nil (A.C.Ts_ne hP0 _ (List.getElem_mem h0_lt0)); omega
            have hge := A.front_Xin_card_ge hP0 hlen2
            refine le_trans hge (Finset.card_le_card fun x hx => ?_)
            obtain ⟨hxX, z, hz0, hzb0, hzx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxX, z, hz0, Or.inr hzb0, hzx⟩
        -- Count how many `i ∈ M1` fail the condition (`i.1 + 1 < m` and `xs[i.1 + 1] ∉ GoodX`): at most `2`!
        by_contra hnone
        push Not at hnone
        let Bad := M1.image (fun i : Fin A.C.m =>
          if hlt : i.1 + 1 < (P0.filter (fun u => decide (u ∈ A.C.X_G))).length then
            (P0.filter (fun u => decide (u ∈ A.C.X_G)))[i.1 + 1]'hlt
          else A.C.r₀)
        have hBad_sub : Bad ⊆ A.C.X_G \ GoodX := by
          intro x hx; obtain ⟨i, hiM, rfl⟩ := Finset.mem_image.mp hx
          have hne_m := (hnone i hiM).1
          have hlt : i.1 + 1 < (P0.filter (fun u => decide (u ∈ A.C.X_G))).length := by omega
          simp only [hlt, ↓reduceDIte]
          refine Finset.mem_sdiff.mpr ⟨(A.C.xs_mem hP0 _).mp (List.getElem_mem _), fun hg => ?_⟩
          obtain ⟨_, z, hz0, hzcond, hzx⟩ := Finset.mem_filter.mp hg
          exact (hnone i hiM).2 hlt z hz0 hzcond hzx
        have hBad_card : Bad.card = M1.card := Finset.card_image_of_injOn fun a ha b hb hab => by
          have ha' : a.1 + 1 < (P0.filter (fun u => decide (u ∈ A.C.X_G))).length := by have := (hnone a ha).1; omega
          have hb' : b.1 + 1 < (P0.filter (fun u => decide (u ∈ A.C.X_G))).length := by have := (hnone b hb).1; omega
          simp only [ha', hb', ↓reduceDIte] at hab
          have := (List.Nodup.getElem_inj_iff (A.C.xs_nodup hP0)).mp hab
          exact Fin.ext (by omega)
        have hle := Finset.card_le_card hBad_sub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), A.C.hXcard, hBad_card] at hle
        change M1.card ≤ A.C.m - GoodX.card at hle
        omega
      obtain ⟨i, hiM, hrot⟩ := hcan_rot
      obtain ⟨j, hji, hfj⟩ := (Finset.mem_filter.mp hiM).2
      have hreach_ij : GX.Reachable
          ⟨((splitByX A.C.X_G P0)[i.1 + 1]'(by omega)).head (A.C.Ts_ne hP0 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem _) _ (List.head_mem _)⟩
          ⟨((splitByX A.C.X_G P0)[j.1 + 1]'(by omega)).head (A.C.Ts_ne hP0 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P0 _ (List.getElem_mem _) _ (List.head_mem _)⟩ :=
        SimpleGraph.ConnectedComponent.exact hfj.symm
      -- Rotate `Ts0[i.1 + 1]` to front of `P1`, then `j` lands at some `j' ≠ 0`, forcing `j' = 1`!
      rcases hrot with him | ⟨hilt, hz⟩
      · have hPrev := A.C.reverse_valid hP0
        have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP0
        have h0r : (splitByX A.C.X_G P0.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) =
            ((splitByX A.C.X_G P0)[i.1 + 1]'(by omega)).reverse := by
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
        let j' := A.C.m - (j.1 + 1)
        have hj'r : (splitByX A.C.X_G P0.reverse)[j']'(by rw [A.C.Ts_len hPrev]; omega) =
            ((splitByX A.C.X_G P0)[j.1 + 1]'(by omega)).reverse := by
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
        have hj'ne0 : j' ≠ 0 := by omega
        have hr_0_j' : GX.Reachable
            ⟨((splitByX A.C.X_G P0.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega)).head (A.C.Ts_ne hPrev _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P0.reverse _ (List.getElem_mem _) _ (List.head_mem _)⟩
            ⟨((splitByX A.C.X_G P0.reverse)[j']'(by rw [A.C.Ts_len hPrev]; omega)).head (A.C.Ts_ne hPrev _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P0.reverse _ (List.getElem_mem _) _ (List.head_mem _)⟩ := by
          have hrA := A.ca_Ts_head_reachable hPrev (j := 0) (by rw [A.C.Ts_len hPrev]; omega)
            (h0r.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP0 _ (List.getElem_mem (by omega : i.1 + 1 < (splitByX A.C.X_G P0).length)))))
          have hrB := (A.ca_Ts_head_reachable hPrev (j := j') (by rw [A.C.Ts_len hPrev]; omega)
            (hj'r.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP0 _ (List.getElem_mem (by omega : j.1 + 1 < (splitByX A.C.X_G P0).length)))))).symm
          exact (hrA.trans hreach_ij).trans hrB
        have hj'1 : j' = 1 := by
          by_contra hne1; exact A.ca_front_not_reachable_ge2 hPrev (by omega) (by rw [A.C.Ts_len hPrev]; omega) hr_0_j'
        exact ⟨P0.reverse, hPrev, by simpa only [hj'1] using hr_0_j'⟩
      · obtain ⟨P1, hP1, hTs1_map, _⟩ := A.ca_rotate_at_i hP0 (i := i.1 + 1) (by omega) hilt hz
        have h01' : (splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega) =
            ((splitByX A.C.X_G P0)[i.1 + 1]'(by omega)).reverse :=
          (hTs1_map 0 (by rw [A.C.Ts_len hP1]; omega)).1 (by omega)
        obtain ⟨j', hj'lt, hj'ne0, hj'mem⟩ : ∃ (j' : ℕ) (hj'lt : j' < (splitByX A.C.X_G P1).length), j' ≠ 0 ∧
            ((splitByX A.C.X_G P0)[j.1 + 1]'(by omega)).head (A.C.Ts_ne hP0 _ (List.getElem_mem _)) ∈
              (splitByX A.C.X_G P1)[j']'hj'lt := by
          by_cases hjlt : j.1 < i.1
          · refine ⟨i.1 - j.1, by rw [A.C.Ts_len hP1]; omega, by omega, ?_⟩
            have heq := (hTs1_map (i.1 - j.1) (by rw [A.C.Ts_len hP1]; omega)).1 (by omega)
            rw [heq, List.mem_reverse]
            have hidx : i.1 + 1 - (i.1 - j.1) = j.1 + 1 := by omega
            simpa only [hidx] using List.head_mem _
          · refine ⟨j.1 + 1, by rw [A.C.Ts_len hP1]; omega, by omega, ?_⟩
            have heq := (hTs1_map (j.1 + 1) (by rw [A.C.Ts_len hP1]; omega)).2.2 (by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega)
            rw [heq]; exact List.head_mem _
        have hr_0_j' : GX.Reachable
            ⟨((splitByX A.C.X_G P1)[0]'(by rw [A.C.Ts_len hP1]; omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
              splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
            ⟨((splitByX A.C.X_G P1)[j']'hj'lt).head (A.C.Ts_ne hP1 _ (List.getElem_mem hj'lt)),
              splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem hj'lt) _ (List.head_mem _)⟩ := by
          have hrA := A.ca_Ts_head_reachable hP1 (j := 0) (by rw [A.C.Ts_len hP1]; omega)
            (h01'.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP0 _ (List.getElem_mem (by omega : i.1 + 1 < (splitByX A.C.X_G P0).length)))))
          have hrB := (A.ca_Ts_head_reachable hP1 hj'lt hj'mem).symm
          exact (hrA.trans hreach_ij).trans hrB
        have hj'1 : j' = 1 := by
          by_contra hne1; exact A.ca_front_not_reachable_ge2 hP1 (by omega) hj'lt hr_0_j'
        exact ⟨P1, hP1, hj'1 ▸ hr_0_j'⟩
  -- Step 2: Analyze `P1`! `K1 = comp(Ts1[0]) = comp(Ts1[1])` is isolated from `Ts1[2..m]`,
  -- and at most ONE `q1 ∈ {2..m-1}` fails to be in `Xin(Ts1[0])` (hence at most one non-clique!).
  have hTs1_len : (splitByX A.C.X_G P1).length = A.C.m + 1 := A.C.Ts_len hP1
  have hxs1_len : (P1.filter (fun u => decide (u ∈ A.C.X_G))).length = A.C.m := A.C.xs_len hP1
  have h10 : 0 < (splitByX A.C.X_G P1).length := by omega
  have h11 : 1 < (splitByX A.C.X_G P1).length := by omega
  let comp1 : Fin (A.C.m + 1) → GX.ConnectedComponent := fun j =>
    GX.connectedComponentMk ⟨((splitByX A.C.X_G P1)[j.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
      splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
  let K1 := comp1 ⟨0, by omega⟩
  have hK1_eq1 : comp1 ⟨1, by omega⟩ = K1 := SimpleGraph.ConnectedComponent.sound hP1_01.symm
  have hK1_ne_r0 : K1 ≠ c_r0 := hseg_ne_r0 P1 hP1 0 h10
  have hK1_ne_ge2 : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hj : j < A.C.m + 1), comp1 ⟨j, hj⟩ ≠ K1 := fun j hj2 hj heq =>
    A.ca_front_not_reachable_ge2 hP1 hj2 (by omega) (SimpleGraph.ConnectedComponent.exact heq.symm)
  -- `Ts1[0]` is coupled (since `comp1 0 = comp1 1`).
  have hP1_coupled : ∃ u ∈ (splitByX A.C.X_G P1)[0]'h10,
      ∃ w, w ∉ (splitByX A.C.X_G P1)[0]'h10 ∧ w ∉ A.C.X_G ∧ A.C.G.Adj u w := by
    let S0 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P1)[0]'h10}
    let S1 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P1)[1]'h11}
    obtain ⟨u0, hu0, u1, hu1, L, hLnd, hLch, hLne, hLh, hLl, hLmid⟩ :=
      ak3_shortest_bridge_induce (S := S0) (T := S1) hP1_01 (List.head_mem _) (List.head_mem _)
    have hne : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hP1 h10 h11 (by omega) (h ▸ hu0) hu1
    rcases List.exists_cons_of_ne_nil hLne with ⟨a, t, hat⟩
    cases t with
    | nil => exact (hne ((by simp [← hLh, hat] : u0 = a).trans (by simp [← hLl, hat] : u1 = a).symm)).elim
    | cons b s =>
      have ha : a = u0 := by simp [← hLh, hat]
      have hab : GX.Adj u0 b := ha ▸ (List.isChain_cons_cons.mp (hat ▸ hLch)).1
      have hb_not0 : b.1 ∉ (splitByX A.C.X_G P1)[0]'h10 := by
        cases s with
        | nil =>
          have hb : b = u1 := by simp [← hLl, hat]
          rw [hb]; exact fun hm => A.C.Ts_pair_disj hP1 h10 h11 (by omega) hm hu1
        | cons c cs =>
          have hbL : b ∈ L := hat ▸ List.mem_cons_of_mem _ List.mem_cons_self
          have hbne0 : b ≠ u0 := fun h => (List.nodup_cons.mp (hat ▸ hLnd)).1 (ha.symm ▸ h ▸ List.mem_cons_self)
          have hbne1 : b ≠ u1 := by
            intro h
            have h1' := (List.nodup_cons.mp (List.nodup_cons.mp (hat ▸ hLnd)).2).1
            have hu1_in : u1 ∈ c :: cs := by
              have : u1 = L.getLast hLne := hLl.symm
              rw [this]; simp only [hat, List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
            exact h1' (h ▸ hu1_in)
          exact (hLmid b hbL hbne0 hbne1).1
      exact ⟨u0.1, hu0, b.1, hb_not0, b.2, hab⟩
  have ⟨_, _, hmiss1⟩ := A.coupled_Xin_miss_at_most_one hP1 hP1_coupled
  -- At least 3 indices in `Ts1[2..m]` (`k` segments in `≤ k - 2` components) are merged!
  let f2 : Fin A.k → GX.ConnectedComponent := fun i => comp1 ⟨i.1 + 2, by omega⟩
  have hf2_sub : Finset.univ.image f2 ⊆ (Finset.univ.erase c_r0).erase K1 := by
    intro c hc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_erase.mpr ⟨hK1_ne_ge2 (i.1 + 2) (by omega) (by omega),
      Finset.mem_erase.mpr ⟨hseg_ne_r0 P1 hP1 (i.1 + 2) (by omega), Finset.mem_univ _⟩⟩
  have hf2_card : (Finset.univ.image f2).card ≤ A.k - 2 := by
    have hle := Finset.card_le_card hf2_sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hK1_ne_r0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    omega
  let M2 := Finset.univ.filter (fun i : Fin A.k => ∃ j : Fin A.k, j ≠ i ∧ f2 j = f2 i)
  have hM2_ge3 : 3 ≤ M2.card := ak3_pigeonhole_merged f2 hf2_card (by omega) (by omega)
  -- Pick `i2 ∈ M2` (`2 ≤ i2 + 2 ≤ m`) which is rotatable from `Ts1[0]` (at most 1 index in `{2..m-1}` is missed)!
  have hex_i2 : ∃ i ∈ M2, (i.1 + 2 = A.C.m) ∨
      (∃ (hilt : i.1 + 2 < (P1.filter (fun u => decide (u ∈ A.C.X_G))).length),
        ∃ z ∈ (splitByX A.C.X_G P1)[0]'h10,
          z ≠ ((splitByX A.C.X_G P1)[0]'h10).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem h10)) ∧
          A.C.G.Adj z ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[i.1 + 2]'hilt)) := by
    by_contra hnone; push Not at hnone
    obtain ⟨a, haM, b, hbM, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M2.card)
    have ha_lt : a.1 + 2 < (P1.filter (fun u => decide (u ∈ A.C.X_G))).length := by have := (hnone a haM).1; omega
    have hb_lt : b.1 + 2 < (P1.filter (fun u => decide (u ∈ A.C.X_G))).length := by have := (hnone b hbM).1; omega
    rcases hmiss1 (a.1 + 2) (b.1 + 2) (by omega) (by omega) ha_lt hb_lt (fun h => hab (Fin.ext (by omega))) with h1' | h2'
    · obtain ⟨z, hz0, hzb0, hza⟩ := h1'; exact (hnone a haM).2 ha_lt z hz0 hzb0 hza
    · obtain ⟨z, hz0, hzb0, hzb⟩ := h2'; exact (hnone b hbM).2 hb_lt z hz0 hzb0 hzb
  obtain ⟨i2_fin, hi2M, hi2_rot⟩ := hex_i2
  obtain ⟨j2_fin, hj2_ne, hf2_eq⟩ := (Finset.mem_filter.mp hi2M).2
  let i2 := i2_fin.1 + 2
  have hi2_ge2 : 2 ≤ i2 := by omega
  have hi2_le : i2 ≤ A.C.m := by omega
  -- Step 3: Rotate `Ts1[i2]` to front of `P2`! Deduce `3 ≤ i2`, `K2 = comp1 i2 = comp1 (i2 - 1)`,
  -- `xs2[0] = xs1[i2 - 1] ≠ xs1[0]`, and `P2`'s segments are a permutation of `P1`'s segments!
  have hP2_build : ∃ (P2 : List β) (hP2 : A.C.IsValid P2),
      3 ≤ i2 ∧
      comp1 ⟨i2 - 1, by omega⟩ = comp1 ⟨i2, by omega⟩ ∧
      (∀ (s : ℕ) (hs : s < A.C.m + 1), s ≠ i2 - 1 → s ≠ i2 → comp1 ⟨s, hs⟩ ≠ comp1 ⟨i2, by omega⟩) ∧
      (∀ u, u ∈ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega) ↔ u ∈ (splitByX A.C.X_G P1)[i2]'(by omega)) ∧
      (∀ u, u ∈ (splitByX A.C.X_G P2)[1]'(by rw [A.C.Ts_len hP2]; omega) ↔ u ∈ (splitByX A.C.X_G P1)[i2 - 1]'(by omega)) ∧
      GX.Reachable
        ⟨((splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P2)[1]'(by rw [A.C.Ts_len hP2]; omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩ ∧
      (P2.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP2]; omega) =
        (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i2 - 1]'(by omega) ∧
      (∀ (s : ℕ) (hs : s < A.C.m + 1), ∃ (t : ℕ) (ht : t < (splitByX A.C.X_G P2).length),
        ∀ u, u ∈ (splitByX A.C.X_G P2)[t]'ht ↔ u ∈ (splitByX A.C.X_G P1)[s]'(by omega)) ∧
      (∀ (t : ℕ) (ht : t < (splitByX A.C.X_G P2).length), ∃ (s : ℕ) (hs : s < A.C.m + 1),
        ∀ u, u ∈ (splitByX A.C.X_G P2)[t]'ht ↔ u ∈ (splitByX A.C.X_G P1)[s]'(by omega)) := by
    have hreach_i2j2 : GX.Reachable
        ⟨((splitByX A.C.X_G P1)[i2]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P1)[j2_fin.1 + 2]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ :=
      SimpleGraph.ConnectedComponent.exact hf2_eq.symm
    rcases hi2_rot with hi2m | ⟨hilt, z, hz0, hzb0, hzx⟩
    · -- `P2 = P1.reverse`, `i2 = m ≥ 5`!
      have hP2 := A.C.reverse_valid hP1
      have ⟨hrev_Ts, hrev_xs⟩ := A.C.splitByX_reverse hP1
      have hTs2_get : ∀ (t : ℕ) (ht : t < (splitByX A.C.X_G P1.reverse).length),
          (splitByX A.C.X_G P1.reverse)[t]'ht = ((splitByX A.C.X_G P1)[A.C.m - t]'(by omega)).reverse := fun t ht => by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      have hxs2_0 : (P1.reverse.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by rw [A.C.xs_len hP2]; omega) =
          (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i2 - 1]'(by omega) := by
        simp only [hrev_xs, List.getElem_reverse]; congr 1; omega
      have h0eq : (splitByX A.C.X_G P1.reverse)[0]'(by rw [A.C.Ts_len hP2]; omega) =
          ((splitByX A.C.X_G P1)[i2]'(by omega)).reverse := by
        rw [hTs2_get 0 (by rw [A.C.Ts_len hP2]; omega)]; congr 2; omega
      have hcomp_s : ∀ (s : ℕ) (hs : s < A.C.m + 1), s ≠ i2 - 1 → s ≠ i2 → comp1 ⟨s, hs⟩ ≠ comp1 ⟨i2, by omega⟩ := by
        intro s hs hne1 hne0 heq
        have hrc := SimpleGraph.ConnectedComponent.exact heq.symm
        let t := A.C.m - s
        have ht2 : 2 ≤ t := by omega
        have ht : t < (splitByX A.C.X_G P1.reverse).length := by rw [A.C.Ts_len hP2]; omega
        have hrA := A.ca_Ts_head_reachable hP2 (j := 0) (by rw [A.C.Ts_len hP2]; omega)
          (h0eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : i2 < (splitByX A.C.X_G P1).length)))))
        have hs_eq : (splitByX A.C.X_G P1.reverse)[t]'ht = ((splitByX A.C.X_G P1)[s]'(by omega)).reverse := by
          rw [hTs2_get t ht]; congr 2; omega
        have hrB := (A.ca_Ts_head_reachable hP2 ht
          (hs_eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : s < (splitByX A.C.X_G P1).length)))))).symm
        exact A.ca_front_not_reachable_ge2 hP2 ht2 ht ((hrA.trans hrc).trans hrB)
      have hj2_eq : j2_fin.1 + 2 = i2 - 1 := by
        by_contra hne
        exact hcomp_s (j2_fin.1 + 2) (by omega) hne (fun h => hj2_ne (Fin.ext (by omega))) hf2_eq
      have hreach_P2_01 : GX.Reachable
          ⟨((splitByX A.C.X_G P1.reverse)[0]'(by rw [A.C.Ts_len hP2]; omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P1.reverse _ (List.getElem_mem _) _ (List.head_mem _)⟩
          ⟨((splitByX A.C.X_G P1.reverse)[1]'(by rw [A.C.Ts_len hP2]; omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P1.reverse _ (List.getElem_mem _) _ (List.head_mem _)⟩ := by
        have hrA := A.ca_Ts_head_reachable hP2 (j := 0) (by rw [A.C.Ts_len hP2]; omega)
          (h0eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : i2 < (splitByX A.C.X_G P1).length)))))
        have h1eq : (splitByX A.C.X_G P1.reverse)[1]'(by rw [A.C.Ts_len hP2]; omega) =
            ((splitByX A.C.X_G P1)[j2_fin.1 + 2]'(by omega)).reverse := by
          rw [hTs2_get 1 (by rw [A.C.Ts_len hP2]; omega)]; congr 2; omega
        have hrB := (A.ca_Ts_head_reachable hP2 (j := 1) (by rw [A.C.Ts_len hP2]; omega)
          (h1eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : j2_fin.1 + 2 < (splitByX A.C.X_G P1).length)))))).symm
        exact (hrA.trans hreach_i2j2).trans hrB
      refine ⟨P1.reverse, hP2, by omega, by simpa only [← hj2_eq] using hf2_eq, hcomp_s,
        fun u => by rw [hTs2_get 0 (by rw [A.C.Ts_len hP2]; omega), List.mem_reverse]; simp only [show A.C.m - 0 = i2 by omega],
        fun u => by rw [hTs2_get 1 (by rw [A.C.Ts_len hP2]; omega), List.mem_reverse]; simp only [show A.C.m - 1 = i2 - 1 by omega],
        hreach_P2_01, hxs2_0, ?_, ?_⟩
      · intro s hs; refine ⟨A.C.m - s, by rw [A.C.Ts_len hP2]; omega, fun u => ?_⟩
        rw [hTs2_get (A.C.m - s) (by rw [A.C.Ts_len hP2]; omega), List.mem_reverse]
        simp only [show A.C.m - (A.C.m - s) = s by omega]
      · intro t ht; refine ⟨A.C.m - t, by rw [A.C.Ts_len hP2] at ht; omega, fun u => ?_⟩
        rw [hTs2_get t ht, List.mem_reverse]
    · -- Rotate `P1` at `xs1[i2]`!
      obtain ⟨P2, hP2, hTs2_map, hxs2_0⟩ := A.ca_rotate_at_i hP1 (i := i2) (by omega) hilt ⟨z, hz0, Or.inr hzb0, hzx⟩
      have hTs2_len : (splitByX A.C.X_G P2).length = A.C.m + 1 := A.C.Ts_len hP2
      have h0_eq : (splitByX A.C.X_G P2)[0]'(by omega) = ((splitByX A.C.X_G P1)[i2]'(by omega)).reverse :=
        (hTs2_map 0 (by omega)).1 (by omega)
      have hcomp_s : ∀ (s : ℕ) (hs : s < A.C.m + 1), s ≠ i2 - 1 → s ≠ i2 → comp1 ⟨s, hs⟩ ≠ comp1 ⟨i2, by omega⟩ := by
        intro s hs hne1 hne0 heq
        have hrc := SimpleGraph.ConnectedComponent.exact heq.symm
        obtain ⟨t, ht2, ht, hmem_t⟩ : ∃ (t : ℕ) (ht2 : 2 ≤ t) (ht : t < (splitByX A.C.X_G P2).length),
            ((splitByX A.C.X_G P1)[s]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)) ∈ (splitByX A.C.X_G P2)[t]'ht := by
          by_cases hs0 : s = 0
          · subst hs0; exact ⟨i2, by omega, by omega, ((hTs2_map i2 (by omega)).2.1 rfl _).mpr (List.head_mem _)⟩
          · by_cases hslt : s < i2
            · refine ⟨i2 - s, by omega, by omega, ?_⟩
              rw [(hTs2_map (i2 - s) (by omega)).1 (by omega), List.mem_reverse]
              simpa only [show i2 - (i2 - s) = s by omega] using List.head_mem _
            · refine ⟨s, by omega, by omega, ?_⟩
              rw [(hTs2_map s (by omega)).2.2 (by omega)]; exact List.head_mem _
        have hrA := A.ca_Ts_head_reachable hP2 (j := 0) (by omega)
          (h0_eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : i2 < (splitByX A.C.X_G P1).length)))))
        have hrB := (A.ca_Ts_head_reachable hP2 ht hmem_t).symm
        exact A.ca_front_not_reachable_ge2 hP2 ht2 ht ((hrA.trans hrc).trans hrB)
      have hj2_eq : j2_fin.1 + 2 = i2 - 1 := by
        by_contra hne
        exact hcomp_s (j2_fin.1 + 2) (by omega) hne (fun h => hj2_ne (Fin.ext (by omega))) hf2_eq
      have hi2_ge3 : 3 ≤ i2 := by omega
      have h1_eq : (splitByX A.C.X_G P2)[1]'(by omega) = ((splitByX A.C.X_G P1)[i2 - 1]'(by omega)).reverse :=
        (hTs2_map 1 (by omega)).1 (by omega)
      have hreach_P2_01 : GX.Reachable
          ⟨((splitByX A.C.X_G P2)[0]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩
          ⟨((splitByX A.C.X_G P2)[1]'(by omega)).head (A.C.Ts_ne hP2 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem _) _ (List.head_mem _)⟩ := by
        have hrA := A.ca_Ts_head_reachable hP2 (j := 0) (by omega)
          (h0_eq.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : i2 < (splitByX A.C.X_G P1).length)))))
        have h1_eq' : (splitByX A.C.X_G P2)[1]'(by omega) = ((splitByX A.C.X_G P1)[j2_fin.1 + 2]'(by omega)).reverse := by
          rw [h1_eq]; congr 2; omega
        have hrB := (A.ca_Ts_head_reachable hP2 (j := 1) (by omega)
          (h1_eq'.symm ▸ List.mem_reverse.mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : j2_fin.1 + 2 < (splitByX A.C.X_G P1).length)))))).symm
        exact (hrA.trans hreach_i2j2).trans hrB
      refine ⟨P2, hP2, hi2_ge3, by simpa only [← hj2_eq] using hf2_eq, hcomp_s,
        fun u => by rw [h0_eq, List.mem_reverse],
        fun u => by rw [h1_eq, List.mem_reverse],
        hreach_P2_01, hxs2_0, ?_, ?_⟩
      · intro s hs
        by_cases hs0 : s = 0
        · subst hs0; exact ⟨i2, by omega, (hTs2_map i2 (by omega)).2.1 rfl⟩
        · by_cases hslt : s < i2
          · refine ⟨i2 - s, by omega, fun u => ?_⟩
            rw [(hTs2_map (i2 - s) (by omega)).1 (by omega), List.mem_reverse]
            simp only [show i2 - (i2 - s) = s by omega]
          · by_cases hseq : s = i2
            · subst hseq; refine ⟨0, by omega, fun u => ?_⟩; rw [h0_eq, List.mem_reverse]
            · refine ⟨s, by omega, fun u => ?_⟩; rw [(hTs2_map s (by omega)).2.2 (by omega)]
      · intro t ht
        by_cases htlt : t < i2
        · refine ⟨i2 - t, by omega, fun u => ?_⟩; rw [(hTs2_map t ht).1 htlt, List.mem_reverse]
        · by_cases hteq : t = i2
          · exact ⟨0, by omega, (hTs2_map t ht).2.1 hteq⟩
          · refine ⟨t, by omega, fun u => ?_⟩; rw [(hTs2_map t ht).2.2 (by omega)]
  obtain ⟨P2, hP2, hi2_ge3, hK2_eq, hK2_iso, hTs2_0_mem, hTs2_1_mem, hP2_01, hxs2_0, hP1_to_P2, hP2_to_P1⟩ := hP2_build
  let K2 := comp1 ⟨i2, by omega⟩
  have hK2_ne_r0 : K2 ≠ c_r0 := hseg_ne_r0 P1 hP1 i2 (by omega)
  have hK2_ne_K1 : K2 ≠ K1 := hK1_ne_ge2 i2 (by omega) (by omega)
  -- Step 4: Clique characterization of `Ts1[0..m]`: at most ONE segment `q1` fails to be a clique!
  have hclq_P2_1 : ∀ u ∈ (splitByX A.C.X_G P2)[1]'(by rw [A.C.Ts_len hP2]; omega),
      ∀ v ∈ (splitByX A.C.X_G P2)[1]'(by rw [A.C.Ts_len hP2]; omega), u ≠ v → A.C.G.Adj u v := by
    have hP2_coupled : ∃ u ∈ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega),
        ∃ w, w ∉ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega) ∧ w ∉ A.C.X_G ∧ A.C.G.Adj u w := by
      let S0 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega)}
      let S1 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G P2)[1]'(by rw [A.C.Ts_len hP2]; omega)}
      obtain ⟨u0, hu0, u1, hu1, L, hLnd, hLch, hLne, hLh, hLl, hLmid⟩ :=
        ak3_shortest_bridge_induce (S := S0) (T := S1) hP2_01 (List.head_mem _) (List.head_mem _)
      have hne : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hP2 (by rw [A.C.Ts_len hP2]; omega)
        (by rw [A.C.Ts_len hP2]; omega) (by omega) (h ▸ hu0) hu1
      rcases List.exists_cons_of_ne_nil hLne with ⟨a, t, hat⟩
      cases t with
      | nil => exact (hne ((by simp [← hLh, hat] : u0 = a).trans (by simp [← hLl, hat] : u1 = a).symm)).elim
      | cons b ss =>
        have ha : a = u0 := by simp [← hLh, hat]
        have hab : GX.Adj u0 b := ha ▸ (List.isChain_cons_cons.mp (hat ▸ hLch)).1
        have hb_not0 : b.1 ∉ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega) := by
          cases ss with
          | nil =>
            have hb : b = u1 := by simp [← hLl, hat]
            rw [hb]; exact fun hm => A.C.Ts_pair_disj hP2 (by rw [A.C.Ts_len hP2]; omega)
              (by rw [A.C.Ts_len hP2]; omega) (by omega) hm hu1
          | cons c cs =>
            have hbL : b ∈ L := hat ▸ List.mem_cons_of_mem _ List.mem_cons_self
            have hbne0 : b ≠ u0 := fun h => (List.nodup_cons.mp (hat ▸ hLnd)).1 (ha.symm ▸ h ▸ List.mem_cons_self)
            have hbne1 : b ≠ u1 := by
              intro h
              have h1' := (List.nodup_cons.mp (List.nodup_cons.mp (hat ▸ hLnd)).2).1
              have hu1_in : u1 ∈ c :: cs := by
                have : u1 = L.getLast hLne := hLl.symm
                rw [this]; simp only [hat, List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
              exact h1' (h ▸ hu1_in)
            exact (hLmid b hbL hbne0 hbne1).1
        exact ⟨u0.1, hu0, b.1, hb_not0, b.2, hab⟩
    have ⟨_, _, hmiss2⟩ := A.coupled_Xin_miss_at_most_one hP2 hP2_coupled
    by_cases hx1 : ∃ z ∈ (splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega),
        z ≠ ((splitByX A.C.X_G P2)[0]'(by rw [A.C.Ts_len hP2]; omega)).getLast (A.C.Ts_ne hP2 _ (List.getElem_mem _)) ∧
        A.C.G.Adj z ((P2.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by rw [A.C.xs_len hP2]; omega))
    · obtain ⟨z, hz0, hzb0, hzx1⟩ := hx1
      exact A.clique_of_mem_Xin hP2 (le_refl 1) (by rw [A.C.xs_len hP2]; omega) hz0 hzb0 hzx1
    · refine A.seg1_clique_of_all_ge2_Xin hP2 (fun t ht2 ht => ?_)
      rcases hmiss2 1 t (le_refl 1) (by omega) (by rw [A.C.xs_len hP2]; omega) ht (by omega) with h1' | ht'
      · exact (hx1 h1').elim
      · exact ht'
  have hclq_P1_of : ∀ (s : ℕ) (hs : s < A.C.m + 1),
      (s = 0 ∨ s = 1 ∨ s = i2 - 1 ∨ s = i2 ∨ s = A.C.m ∨
        ∃ (hslt : s < (P1.filter (fun u => decide (u ∈ A.C.X_G))).length),
          ∃ z ∈ (splitByX A.C.X_G P1)[0]'h10,
            z ≠ ((splitByX A.C.X_G P1)[0]'h10).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem h10)) ∧
            A.C.G.Adj z ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[s]'hslt)) →
      ∀ u ∈ (splitByX A.C.X_G P1)[s]'(by omega), ∀ v ∈ (splitByX A.C.X_G P1)[s]'(by omega), u ≠ v → A.C.G.Adj u v := by
    intro s hs hcase
    rcases hcase with rfl | rfl | rfl | rfl | rfl | ⟨hslt, z, hz0, hzb0, hzxs⟩
    · exact A.C.front_clique_of_alpha A.hα_r₀ hP1
    · by_cases hx1 : ∃ z ∈ (splitByX A.C.X_G P1)[0]'h10,
          z ≠ ((splitByX A.C.X_G P1)[0]'h10).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem h10)) ∧
          A.C.G.Adj z ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by omega))
      · obtain ⟨z, hz0, hzb0, hzx1⟩ := hx1
        exact A.clique_of_mem_Xin hP1 (le_refl 1) (by omega) hz0 hzb0 hzx1
      · refine A.seg1_clique_of_all_ge2_Xin hP1 (fun t ht2 ht => ?_)
        rcases hmiss1 1 t (le_refl 1) (by omega) (by omega) ht (by omega) with h1' | ht'
        · exact (hx1 h1').elim
        · exact ht'
    · exact fun u hu v hv huv => hclq_P2_1 u ((hTs2_1_mem u).mpr hu) v ((hTs2_1_mem v).mpr hv) huv
    · exact fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hP2 u ((hTs2_0_mem u).mpr hu) v ((hTs2_0_mem v).mpr hv) huv
    · have hPrev := A.C.reverse_valid hP1
      have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP1
      have h0r : (splitByX A.C.X_G P1.reverse)[0]'(by rw [A.C.Ts_len hPrev]; omega) =
          ((splitByX A.C.X_G P1)[A.C.m]'(by omega)).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      exact fun u hu v hv huv => A.C.front_clique_of_alpha A.hα_r₀ hPrev u (h0r ▸ List.mem_reverse.mpr hu) v (h0r ▸ List.mem_reverse.mpr hv) huv
    · by_cases hs0 : s = 0
      · subst hs0; exact A.C.front_clique_of_alpha A.hα_r₀ hP1
      · exact A.clique_of_mem_Xin hP1 (by omega) hslt hz0 hzb0 hzxs
  -- Define `NonClq` (at most 1 index) and `YExc` (at most 1 index) inside `Fin (m + 1)`.
  let isClq1 : Fin (A.C.m + 1) → Prop := fun s =>
    ∀ u ∈ (splitByX A.C.X_G P1)[s.1]'(by omega), ∀ v ∈ (splitByX A.C.X_G P1)[s.1]'(by omega), u ≠ v → A.C.G.Adj u v
  let NonClq : Finset (Fin (A.C.m + 1)) := Finset.univ.filter (fun s => ¬ isClq1 s)
  let YExc : Finset (Fin (A.C.m + 1)) := Finset.univ.filter (fun s => ∃ y, A.y_exc = some y ∧ y ∈ (splitByX A.C.X_G P1)[s.1]'(by omega))
  let Core4 : Finset (Fin (A.C.m + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨i2 - 1, by omega⟩, ⟨i2, by omega⟩}
  have hNonClq_le1 : NonClq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hab
    have hna := (Finset.mem_filter.mp ha).2
    have hnb := (Finset.mem_filter.mp hb).2
    have ha_ge2 : 2 ≤ a.1 ∧ a.1 < A.C.m := by
      refine ⟨by by_contra h; exact hna (hclq_P1_of a.1 a.2 (by omega)),
        by by_contra h; exact hna (hclq_P1_of a.1 a.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))⟩
    have hb_ge2 : 2 ≤ b.1 ∧ b.1 < A.C.m := by
      refine ⟨by by_contra h; exact hnb (hclq_P1_of b.1 b.2 (by omega)),
        by by_contra h; exact hnb (hclq_P1_of b.1 b.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))⟩
    rcases hmiss1 a.1 b.1 (by omega) (by omega) (by omega) (by omega) (fun h => hab (Fin.ext h)) with ha' | hb'
    · exact hna (hclq_P1_of a.1 a.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ha'⟩))))))
    · exact hnb (hclq_P1_of b.1 b.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hb'⟩))))))
  have hYExc_le1 : YExc.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨ya, hya_eq, hya_m⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨yb, hyb_eq, hyb_m⟩ := (Finset.mem_filter.mp hb).2
    have heq : ya = yb := Option.some.inj (hya_eq.symm.trans hyb_eq); subst heq
    by_contra hab
    exact A.C.Ts_pair_disj hP1 (by omega) (by omega) (fun h => hab (Fin.ext h)) hya_m hyb_m
  -- Any `q ∈ NonClq` is an ISOLATED single-segment component of `G - X_G`!
  have hNonClq_iso : ∀ q ∈ NonClq, ∀ s : Fin (A.C.m + 1), s ≠ q → comp1 s ≠ comp1 q := by
    intro q hq s hsq hcomp
    have hnq := (Finset.mem_filter.mp hq).2
    have hq_not_core : q.1 ≠ 0 ∧ q.1 ≠ 1 ∧ q.1 ≠ i2 - 1 ∧ q.1 ≠ i2 ∧ q.1 ≠ A.C.m :=
      ⟨fun h => hnq (hclq_P1_of q.1 q.2 (Or.inl h)),
       fun h => hnq (hclq_P1_of q.1 q.2 (Or.inr (Or.inl h))),
       fun h => hnq (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inl h)))),
       fun h => hnq (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))),
       fun h => hnq (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩
    have hs_ge2 : 2 ≤ s.1 := by
      by_contra hlt
      have hsK1 : comp1 s = K1 := by
        by_cases hs0 : s.1 = 0
        · have : s = ⟨0, by omega⟩ := Fin.ext hs0
          rw [this]
        · have hs1 : s.1 = 1 := by omega
          have : s = ⟨1, by omega⟩ := Fin.ext hs1
          rw [this]; exact hK1_eq1
      exact hK1_ne_ge2 q.1 (by omega) q.2 (hcomp.symm.trans hsK1)
    have hq_not_Xin : ¬ (∃ z ∈ (splitByX A.C.X_G P1)[0]'h10,
        z ≠ ((splitByX A.C.X_G P1)[0]'h10).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem h10)) ∧
        A.C.G.Adj z ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[q.1]'(by omega))) := fun hx =>
      hnq (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hx⟩))))))
    -- Therefore `s` IS rotatable to front of some `Ps`, where `q` MUST land at index `1` (hence is a clique)!
    have hrc_sq : GX.Reachable
        ⟨((splitByX A.C.X_G P1)[s.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P1)[q.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ :=
      SimpleGraph.ConnectedComponent.exact hcomp
    obtain ⟨Ps, hPs, hPs_0, tq, htq, htq_ne0, htq_mem⟩ : ∃ (Ps : List β) (hPs : A.C.IsValid Ps),
        (∀ u, u ∈ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega) ↔ u ∈ (splitByX A.C.X_G P1)[s.1]'(by omega)) ∧
        ∃ (tq : ℕ) (htq : tq < (splitByX A.C.X_G Ps).length), tq ≠ 0 ∧
          ∀ u, u ∈ (splitByX A.C.X_G Ps)[tq]'htq ↔ u ∈ (splitByX A.C.X_G P1)[q.1]'(by omega) := by
      by_cases hsm : s.1 = A.C.m
      · have hPs := A.C.reverse_valid hP1
        have ⟨hrev_Ts, _⟩ := A.C.splitByX_reverse hP1
        have hget : ∀ (t : ℕ) (ht : t < (splitByX A.C.X_G P1.reverse).length),
            (splitByX A.C.X_G P1.reverse)[t]'ht = ((splitByX A.C.X_G P1)[A.C.m - t]'(by omega)).reverse := fun t ht => by
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
        refine ⟨P1.reverse, hPs, fun u => by rw [hget 0 (by rw [A.C.Ts_len hPs]; omega), List.mem_reverse]; simp only [show A.C.m - 0 = s.1 by omega],
          A.C.m - q.1, by rw [A.C.Ts_len hPs]; omega, by omega, fun u => by
            rw [hget (A.C.m - q.1) (by rw [A.C.Ts_len hPs]; omega), List.mem_reverse]
            simp only [show A.C.m - (A.C.m - q.1) = q.1 by omega]⟩
      · have hs_Xin : ∃ z ∈ (splitByX A.C.X_G P1)[0]'h10,
            z ≠ ((splitByX A.C.X_G P1)[0]'h10).getLast (A.C.Ts_ne hP1 _ (List.getElem_mem h10)) ∧
            A.C.G.Adj z ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[s.1]'(by omega)) := by
          rcases hmiss1 q.1 s.1 (by omega) (by omega) (by omega) (by omega) (fun h => hsq (Fin.ext h.symm)) with hq' | hs'
          · exact (hq_not_Xin hq').elim
          · exact hs'
        obtain ⟨z, hz0, hzb0, hzxs⟩ := hs_Xin
        obtain ⟨Ps, hPs, hTss_map, _⟩ := A.ca_rotate_at_i hP1 (i := s.1) (by omega) (by omega) ⟨z, hz0, Or.inr hzb0, hzxs⟩
        refine ⟨Ps, hPs, fun u => by rw [(hTss_map 0 (by rw [A.C.Ts_len hPs]; omega)).1 (by omega), List.mem_reverse]; simp only [Nat.sub_zero], ?_⟩
        by_cases hqlt : q.1 < s.1
        · refine ⟨s.1 - q.1, by rw [A.C.Ts_len hPs]; omega, by omega, fun u => ?_⟩
          rw [(hTss_map (s.1 - q.1) (by rw [A.C.Ts_len hPs]; omega)).1 (by omega), List.mem_reverse]
          simp only [show s.1 - (s.1 - q.1) = q.1 by omega]
        · refine ⟨q.1, by rw [A.C.Ts_len hPs]; omega, by omega, fun u => ?_⟩
          rw [(hTss_map q.1 (by rw [A.C.Ts_len hPs]; omega)).2.2 (by have : q.1 ≠ s.1 := fun h => hsq (Fin.ext h.symm); omega)]
    have hrc_Ps : GX.Reachable
        ⟨((splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega)).head (A.C.Ts_ne hPs _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G Ps _ (List.getElem_mem _) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G Ps)[tq]'htq).head (A.C.Ts_ne hPs _ (List.getElem_mem htq)),
          splitByX_disjoint_X A.C.X_G Ps _ (List.getElem_mem htq) _ (List.head_mem _)⟩ := by
      have hrA := A.ca_Ts_head_reachable hPs (j := 0) (by rw [A.C.Ts_len hPs]; omega)
        ((hPs_0 _).mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : s.1 < (splitByX A.C.X_G P1).length)))))
      have hrB := (A.ca_Ts_head_reachable hPs htq
        ((htq_mem _).mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : q.1 < (splitByX A.C.X_G P1).length)))))).symm
      exact (hrA.trans hrc_sq).trans hrB
    have htq1 : tq = 1 := by
      by_contra hne1; exact A.ca_front_not_reachable_ge2 hPs (by omega) htq hrc_Ps
    subst htq1
    -- Since `Ps` has `Ts[0]` merged with `Ts[1]`, `Ts[1]` is a clique, contradicting `q ∈ NonClq`!
    have hPs_coupled : ∃ u ∈ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega),
        ∃ w, w ∉ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega) ∧ w ∉ A.C.X_G ∧ A.C.G.Adj u w := by
      let S0 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega)}
      let S1 : Set ↥((A.C.X_G : Set β)ᶜ) := {u | u.1 ∈ (splitByX A.C.X_G Ps)[1]'htq}
      obtain ⟨u0, hu0, u1, hu1, L, hLnd, hLch, hLne, hLh, hLl, hLmid⟩ :=
        ak3_shortest_bridge_induce (S := S0) (T := S1) hrc_Ps (List.head_mem _) (List.head_mem _)
      have hne : u0 ≠ u1 := fun h => A.C.Ts_pair_disj hPs (by rw [A.C.Ts_len hPs]; omega) htq (by omega) (h ▸ hu0) hu1
      rcases List.exists_cons_of_ne_nil hLne with ⟨a, t, hat⟩
      cases t with
      | nil => exact (hne ((by simp [← hLh, hat] : u0 = a).trans (by simp [← hLl, hat] : u1 = a).symm)).elim
      | cons b ss =>
        have ha : a = u0 := by simp [← hLh, hat]
        have hab : GX.Adj u0 b := ha ▸ (List.isChain_cons_cons.mp (hat ▸ hLch)).1
        have hb_not0 : b.1 ∉ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega) := by
          cases ss with
          | nil =>
            have hb : b = u1 := by simp [← hLl, hat]
            rw [hb]; exact fun hm => A.C.Ts_pair_disj hPs (by rw [A.C.Ts_len hPs]; omega) htq (by omega) hm hu1
          | cons c cs =>
            have hbL : b ∈ L := hat ▸ List.mem_cons_of_mem _ List.mem_cons_self
            have hbne0 : b ≠ u0 := fun h => (List.nodup_cons.mp (hat ▸ hLnd)).1 (ha.symm ▸ h ▸ List.mem_cons_self)
            have hbne1 : b ≠ u1 := by
              intro h
              have h1' := (List.nodup_cons.mp (List.nodup_cons.mp (hat ▸ hLnd)).2).1
              have hu1_in : u1 ∈ c :: cs := by
                have : u1 = L.getLast hLne := hLl.symm
                rw [this]; simp only [hat, List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
              exact h1' (h ▸ hu1_in)
            exact (hLmid b hbL hbne0 hbne1).1
        exact ⟨u0.1, hu0, b.1, hb_not0, b.2, hab⟩
    have hclq_Ps_1 : ∀ u ∈ (splitByX A.C.X_G Ps)[1]'htq, ∀ v ∈ (splitByX A.C.X_G Ps)[1]'htq, u ≠ v → A.C.G.Adj u v := by
      have ⟨_, _, hmisss⟩ := A.coupled_Xin_miss_at_most_one hPs hPs_coupled
      by_cases hx1 : ∃ z ∈ (splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega),
          z ≠ ((splitByX A.C.X_G Ps)[0]'(by rw [A.C.Ts_len hPs]; omega)).getLast (A.C.Ts_ne hPs _ (List.getElem_mem _)) ∧
          A.C.G.Adj z ((Ps.filter (fun u => decide (u ∈ A.C.X_G)))[1]'(by rw [A.C.xs_len hPs]; omega))
      · obtain ⟨z, hz0, hzb0, hzx1⟩ := hx1
        exact A.clique_of_mem_Xin hPs (le_refl 1) (by rw [A.C.xs_len hPs]; omega) hz0 hzb0 hzx1
      · refine A.seg1_clique_of_all_ge2_Xin hPs (fun t ht2 ht => ?_)
        rcases hmisss 1 t (le_refl 1) (by omega) (by rw [A.C.xs_len hPs]; omega) ht (by omega) with h1' | ht'
        · exact (hx1 h1').elim
        · exact ht'
    exact hnq (fun u hu v hv huv => hclq_Ps_1 u ((htq_mem u).mpr hu) v ((htq_mem v).mpr hv) huv)
  -- Step 5: Either `∃ r ∉ Core4 ∪ YExc ∪ NonClq` (Double-Miss Checkmate!), OR `k = 4` with 5 distinct components!
  let Bad := Core4 ∪ YExc ∪ NonClq
  by_cases hgood : ∃ r : Fin (A.C.m + 1), r ∉ Bad
  · obtain ⟨r, hr_notBad⟩ := hgood
    have hr_notCore : r ∉ Core4 := fun h => hr_notBad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hr_notY : r ∉ YExc := fun h => hr_notBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hr_notNC : r ∉ NonClq := fun h => hr_notBad (Finset.mem_union_right _ h)
    have hr_ge2 : 2 ≤ r.1 := by
      by_contra hlt
      by_cases h0' : r.1 = 0
      · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0'
        exact hr_notCore (by rw [hr0]; simp [Core4])
      · have h1' : r.1 = 1 := by omega
        have hr1 : r = ⟨1, by omega⟩ := Fin.ext h1'
        exact hr_notCore (by rw [hr1]; simp [Core4])
    have hr_ne_i2 : r.1 ≠ i2 - 1 ∧ r.1 ≠ i2 :=
      ⟨fun h => hr_notCore (by have hr' : r = ⟨i2 - 1, by omega⟩ := Fin.ext h; rw [hr']; simp [Core4]),
       fun h => hr_notCore (by have hr' : r = ⟨i2, by omega⟩ := Fin.ext h; rw [hr']; simp [Core4])⟩
    -- Every segment `Ts1[j]` in `comp1 r` is a clique (cannot be in `NonClq` since `NonClq` is isolated!).
    have hclq_comp1 : ∀ (j : ℕ) (hj : j < (splitByX A.C.X_G P1).length), 2 ≤ j →
        GX.Reachable
          ⟨((splitByX A.C.X_G P1)[r.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
            splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩
          ⟨((splitByX A.C.X_G P1)[j]'hj).head (A.C.Ts_ne hP1 _ (List.getElem_mem hj)),
            splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem hj) _ (List.head_mem _)⟩ →
        ∀ u ∈ (splitByX A.C.X_G P1)[j]'hj, ∀ v ∈ (splitByX A.C.X_G P1)[j]'hj, u ≠ v → A.C.G.Adj u v := by
      intro j hj _ hrc
      by_contra hnc
      have hjNC : ⟨j, by omega⟩ ∈ NonClq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩
      have hne_rj : r ≠ ⟨j, by omega⟩ := fun h => hr_notNC (h ▸ hjNC)
      exact hNonClq_iso ⟨j, by omega⟩ hjNC r hne_rj (SimpleGraph.ConnectedComponent.sound hrc)
    -- Step D on `P1` ⇒ `xs1[0]` misses `comp1 r`!
    have hmiss_x0 : ∀ (w : β) (hwX : w ∉ A.C.X_G),
        GX.Reachable ⟨((splitByX A.C.X_G P1)[r.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ ⟨w, hwX⟩ →
        ¬ A.C.G.Adj ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega)) w :=
      fun w hwX hrc => A.ca_coupled_x0_misses_comp hP1 hP1_01 hr_ge2 (by omega) hclq_comp1 hwX hrc
    -- Find index `tr` of `Ts1[r]` inside `P2`; `2 ≤ tr` since `r ∉ {i2 - 1, i2}`!
    obtain ⟨tr, htr, htr_mem⟩ := hP1_to_P2 r.1 r.2
    have htr_ge2 : 2 ≤ tr := by
      by_contra hlt
      have hr_lt1 : r.1 < (splitByX A.C.X_G P1).length := by omega
      have hr_hd := List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem hr_lt1))
      by_cases ht0 : tr = 0
      · subst ht0
        have hm := (hTs2_0_mem _).mp ((htr_mem _).mpr hr_hd)
        exact A.C.Ts_pair_disj hP1 hr_lt1 (by omega) hr_ne_i2.2 hr_hd hm
      · have ht1 : tr = 1 := by omega
        subst ht1
        have hm := (hTs2_1_mem _).mp ((htr_mem _).mpr hr_hd)
        exact A.C.Ts_pair_disj hP1 hr_lt1 (by omega) hr_ne_i2.1 hr_hd hm
    have hrc_r_tr : GX.Reachable
        ⟨((splitByX A.C.X_G P2)[tr]'htr).head (A.C.Ts_ne hP2 _ (List.getElem_mem htr)),
          splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem htr) _ (List.head_mem _)⟩
        ⟨((splitByX A.C.X_G P1)[r.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ :=
      A.ca_Ts_head_reachable hP2 htr
        ((htr_mem _).mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : r.1 < (splitByX A.C.X_G P1).length)))))
    -- Step D on `P2` ⇒ `xs2[0] = xs1[i2 - 1]` misses `comp1 r`!
    have hclq_comp2 : ∀ (j : ℕ) (hj : j < (splitByX A.C.X_G P2).length), 2 ≤ j →
        GX.Reachable
          ⟨((splitByX A.C.X_G P2)[tr]'htr).head (A.C.Ts_ne hP2 _ (List.getElem_mem htr)),
            splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem htr) _ (List.head_mem _)⟩
          ⟨((splitByX A.C.X_G P2)[j]'hj).head (A.C.Ts_ne hP2 _ (List.getElem_mem hj)),
            splitByX_disjoint_X A.C.X_G P2 _ (List.getElem_mem hj) _ (List.head_mem _)⟩ →
        ∀ u ∈ (splitByX A.C.X_G P2)[j]'hj, ∀ v ∈ (splitByX A.C.X_G P2)[j]'hj, u ≠ v → A.C.G.Adj u v := by
      intro j hj _ hrc u hu v hv huv
      obtain ⟨s, hs, hsmem⟩ := hP2_to_P1 j hj
      by_cases hsNC : ⟨s, hs⟩ ∈ NonClq
      · exfalso
        have hr_j_s := A.ca_Ts_head_reachable hP2 hj
          ((hsmem _).mpr (List.head_mem (A.C.Ts_ne hP1 _ (List.getElem_mem (by omega : s < (splitByX A.C.X_G P1).length)))))
        have hcomp_rs : comp1 r = comp1 ⟨s, hs⟩ :=
          SimpleGraph.ConnectedComponent.sound ((hrc_r_tr.symm.trans hrc).trans hr_j_s)
        exact hNonClq_iso ⟨s, hs⟩ hsNC r (fun h => hr_notNC (h ▸ hsNC)) hcomp_rs
      · have hclqs : isClq1 ⟨s, hs⟩ := by
          by_contra hnc; exact hsNC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
        exact hclqs u ((hsmem u).mp hu) v ((hsmem v).mp hv) huv
    have hmiss_x1 : ∀ (w : β) (hwX : w ∉ A.C.X_G),
        GX.Reachable ⟨((splitByX A.C.X_G P1)[r.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)),
          splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _)⟩ ⟨w, hwX⟩ →
        ¬ A.C.G.Adj ((P1.filter (fun u => decide (u ∈ A.C.X_G)))[i2 - 1]'(by omega)) w := fun w hwX hrc =>
      hxs2_0 ▸ A.ca_coupled_x0_misses_comp hP2 hP2_01 htr_ge2 htr hclq_comp2 hwX (hrc_r_tr.trans hrc)
    have hne_xs : (P1.filter (fun u => decide (u ∈ A.C.X_G)))[0]'(by omega) ≠
        (P1.filter (fun u => decide (u ∈ A.C.X_G)))[i2 - 1]'(by omega) := fun heq =>
      (by omega : 0 ≠ i2 - 1) ((List.Nodup.getElem_inj_iff (A.C.xs_nodup hP1)).mp heq)
    exact A.comp_misses_at_most_one_X (splitByX_disjoint_X A.C.X_G P1 _ (List.getElem_mem _) _ (List.head_mem _))
      (A.C.Ts_not_r₀ hP1 (List.getElem_mem _) (List.head_mem _))
      (fun y hy heq => hr_notY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, heq ▸ List.head_mem _⟩))
      ((A.C.xs_mem hP1 _).mp (List.getElem_mem _)) ((A.C.xs_mem hP1 _).mp (List.getElem_mem _))
      hne_xs hmiss_x0 hmiss_x1
  · -- Every `r ∈ Fin (m + 1)` lies in `Core4 ∪ YExc ∪ NonClq` ⇒ `k = 4`, `|YExc| = 1`, `|NonClq| = 1`,
    -- giving 5 distinct components `{c_r0, K1, K2, comp(e), comp(q)}` in `G - X_G`, contradicting `u ≤ k = 4`!
    push Not at hgood
    have huniv : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hgood
    have hcard_le : Bad.card ≤ Core4.card + YExc.card + NonClq.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hCore4_le : Core4.card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hk_eq4 : A.k = 4 := by omega
    have hY_eq1 : YExc.card = 1 := by omega
    have hNC_eq1 : NonClq.card = 1 := by omega
    obtain ⟨e, heY⟩ := Finset.card_pos.mp (by omega : 0 < YExc.card)
    obtain ⟨q, hqNC⟩ := Finset.card_pos.mp (by omega : 0 < NonClq.card)
    obtain ⟨y, hy_eq, hy_in_e⟩ := (Finset.mem_filter.mp heY).2
    have hq_not_core : q.1 ≠ 0 ∧ q.1 ≠ 1 ∧ q.1 ≠ i2 - 1 ∧ q.1 ≠ i2 :=
      ⟨fun h => (Finset.mem_filter.mp hqNC).2 (hclq_P1_of q.1 q.2 (Or.inl h)),
       fun h => (Finset.mem_filter.mp hqNC).2 (hclq_P1_of q.1 q.2 (Or.inr (Or.inl h))),
       fun h => (Finset.mem_filter.mp hqNC).2 (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inl h)))),
       fun h => (Finset.mem_filter.mp hqNC).2 (hclq_P1_of q.1 q.2 (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
    have he_lt1 : e.1 < (splitByX A.C.X_G P1).length := by omega
    have he_len1 : ((splitByX A.C.X_G P1)[e.1]'he_lt1).length = 1 := by
      by_contra hne1
      have hlen2 : 2 ≤ ((splitByX A.C.X_G P1)[e.1]'he_lt1).length := by
        have := List.length_pos_of_ne_nil (A.C.Ts_ne hP1 _ (List.getElem_mem he_lt1)); omega
      exact A.seg_len2_avoids_y_exc hP1 he_lt1 hlen2 y hy_eq hy_in_e
    have he_ne_q : e ≠ q := fun heq => by
      subst heq
      have hclq_e : isClq1 e := fun u hu v hv huv => by
        rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP1 _ (List.getElem_mem he_lt1)) with ⟨a, t, hat⟩
        cases t with
        | nil =>
          have hua : u = a := by simpa [hat] using hu
          have hva : v = a := by simpa [hat] using hv
          exact (huv (hua.trans hva.symm)).elim
        | cons _ _ => rw [hat] at he_len1; simp at he_len1
      exact (Finset.mem_filter.mp hqNC).2 hclq_e
    -- `comp1 e` is isolated from ALL other segments (`y` is isolated in `G - X_G`!)
    have hcomp_e_iso : ∀ s : Fin (A.C.m + 1), s ≠ e → comp1 s ≠ comp1 e := fun s hse heq => by
      have hhead_y : ((splitByX A.C.X_G P1)[e.1]'he_lt1).head (A.C.Ts_ne hP1 _ (List.getElem_mem he_lt1)) = y := by
        rcases List.exists_cons_of_ne_nil (A.C.Ts_ne hP1 _ (List.getElem_mem he_lt1)) with ⟨a, t, hat⟩
        cases t with
        | nil =>
          have hya : y = a := by simpa [hat] using hy_in_e
          simp [hat, hya]
        | cons _ _ => rw [hat] at he_len1; simp at he_len1
      obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact heq).symm
      cases W with
      | nil => exact hWne rfl
      | cons a t =>
        cases t with
        | nil =>
          have h1' : a = y := (by simpa using hWh : a = _).trans hhead_y
          have h2' : a = ((splitByX A.C.X_G P1)[s.1]'(by omega)).head (A.C.Ts_ne hP1 _ (List.getElem_mem _)) := by simpa using hWl
          exact A.C.Ts_pair_disj hP1 (by omega) he_lt1 (fun h => hse (Fin.ext h)) (List.head_mem _) (h2' ▸ h1'.symm ▸ hy_in_e)
        | cons b ss =>
          have hab : A.C.G.Adj y b := ((by simpa using hWh : a = _).trans hhead_y) ▸ (List.isChain_cons_cons.mp hWch).1
          exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ A.C.X_G) ((A.hy_exc_spec y hy_eq).2.2.2 b hab)
    have he_not_core : e.1 ≠ 0 ∧ e.1 ≠ 1 ∧ e.1 ≠ i2 - 1 ∧ e.1 ≠ i2 :=
      ⟨fun h => hcomp_e_iso ⟨1, by omega⟩ (fun h' => by have h1 := congrArg Fin.val h'; dsimp at h1; omega)
          (hK1_eq1.trans (congrArg comp1 (Fin.ext h.symm))),
       fun h => hcomp_e_iso ⟨0, by omega⟩ (fun h' => by have h1 := congrArg Fin.val h'; dsimp at h1; omega)
          (hK1_eq1.symm.trans (congrArg comp1 (Fin.ext h.symm))),
       fun h => hcomp_e_iso ⟨i2, by omega⟩ (fun h' => by have h1 := congrArg Fin.val h'; dsimp at h1; omega)
          (hK2_eq.symm.trans (congrArg comp1 (Fin.ext h.symm))),
       fun h => hcomp_e_iso ⟨i2 - 1, by omega⟩ (fun h' => by have h1 := congrArg Fin.val h'; dsimp at h1; omega)
          (hK2_eq.trans (congrArg comp1 (Fin.ext h.symm)))⟩
    let Five : Finset GX.ConnectedComponent := {c_r0, K1, K2, comp1 e, comp1 q}
    have hFive_card : Five.card = 5 := by
      have h1 : c_r0 ∉ ({K1, K2, comp1 e, comp1 q} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hK1_ne_r0.symm, hK2_ne_r0.symm, (hseg_ne_r0 P1 hP1 e.1 (by omega)).symm, (hseg_ne_r0 P1 hP1 q.1 (by omega)).symm⟩
      have h2 : K1 ∉ ({K2, comp1 e, comp1 q} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hK2_ne_K1.symm, hcomp_e_iso ⟨0, by omega⟩ (fun h => he_not_core.1 (congrArg Fin.val h).symm),
          hNonClq_iso q hqNC ⟨0, by omega⟩ (fun h => hq_not_core.1 (congrArg Fin.val h).symm)⟩
      have h3 : K2 ∉ ({comp1 e, comp1 q} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hcomp_e_iso ⟨i2, by omega⟩ (fun h => he_not_core.2.2.2 (congrArg Fin.val h).symm),
          hNonClq_iso q hqNC ⟨i2, by omega⟩ (fun h => hq_not_core.2.2.2 (congrArg Fin.val h).symm)⟩
      have h4 : comp1 e ∉ ({comp1 q} : Finset _) := by
        simp only [Finset.mem_singleton]
        exact hNonClq_iso q hqNC e he_ne_q
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
    have hle := Finset.card_le_univ Five
    rw [hFive_card] at hle; omega

end CaseACore

open scoped Classical in
/-- **Case A of Theorem C (`|X₁| = k + 2`, i.e. `|N_G(R)| = k + 1`, `α(R) = 1`, ALL `k ≥ 4`)**:
If a longest cycle `C = none :: P₀.map some` of `joinK1 G` has a connected component `R` of
`G - V(P₀)` with `|N_G(R)| = k + 1` (`k = κ(G) ≥ 4`), then `False`! -/
theorem alpha_le_kappa_add_three_caseA {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k + 1) : False := by
  classical
  -- Step 1: Contract `R` to `r₀S` in `Gstar` (`ak3_comp_contraction`).
  obtain ⟨r₀, hr₀R, Gstar, r₀S, Xstar, Pstar, _, hr₀_notXstar, hXstar_card, _, hXstar_sub,
      hr₀_adj, _, _, hPstar_nd, hPstar_ch, hr₀_notPstar, hPstar_map, hαstar, _,
      hscat, hconn_away, hnc_bound, hnoLong_star⟩ :=
    ak3_comp_contraction hconn hκ_eq hTree hα hC hmax hCeq hRne hRconn hRdisj hRcomp
  have hXstar_k1 : Xstar.card = k + 1 := hXstar_card.trans hXcard
  have hPstar_len2 : 2 ≤ Pstar.length := by
    have h1 := congrArg List.length hPstar_map; simp at h1
    have h2 := hC.1; rw [hCeq] at h2; simp at h2; omega
  let Cstar : PathCore _ := {
    G := Gstar
    r₀ := r₀S
    X_G := Xstar
    m := k + 1
    hm2 := by omega
    hr₀X := hr₀_notXstar
    hXcard := hXstar_k1
    hr₀_adj := hr₀_adj
    P₀ := Pstar
    hP₀_nd := hPstar_nd
    hP₀_ch := hPstar_ch
    hP₀_len2 := hPstar_len2
    hr₀_notP₀ := hr₀_notPstar
    hXsub := hXstar_sub
    hnoLong := fun Q hQnd hQch _ => hnoLong_star Q hQnd hQch
  }
  -- Step 2: Boundary connectivity away from `r₀S` (`hnbhd_nonexc`).
  have hnbhd_nonexc : ∀ (A S : Finset _), A.Nonempty → Disjoint A Cstar.X_G →
      Cstar.r₀ ∉ A → Cstar.r₀ ∉ S → (∀ y, (none : Option _) = some y → y ∉ A) → Disjoint A S →
      (∀ a ∈ A, ∀ u, Cstar.G.Adj a u → u ∈ A ∨ u ∈ S) → k ≤ S.card := by
    intro A S hAne _ hr₀A hr₀S _ hdisjAS hsep
    by_contra hlt
    have hcon := hconn_away S hr₀S (by omega)
    exact ak3_not_connected_of_sep hAne hdisjAS hsep hr₀A hr₀S hcon
  -- Step 3: Prove `u := c(Gstar - Xstar) ≤ k` via Non-Clique Component double counting!
  have hu_le_k : Nat.card (Gstar.induce ((Xstar : Set _)ᶜ)).ConnectedComponent ≤ k := by
    let GX := Gstar.induce ((Xstar : Set _)ᶜ)
    have : Finite GX.ConnectedComponent := Finite.of_surjective GX.connectedComponentMk Quot.exists_rep
    let : Fintype GX.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hu_le_k2 : Fintype.card GX.ConnectedComponent ≤ k + 2 := by
      have := hscat Xstar hr₀_notXstar
      rw [Nat.card_eq_fintype_card, hXstar_k1] at this; exact this
    by_contra hgt
    change ¬ Fintype.card GX.ConnectedComponent ≤ k at hgt
    have hu_ge_k1 : k + 1 ≤ Fintype.card GX.ConnectedComponent := by omega
    let c_r0 : GX.ConnectedComponent := GX.connectedComponentMk ⟨r₀S, hr₀_notXstar⟩
    -- Map the `k + 2` segments `Ts[0..k+1]` into `Finset.univ.erase c_r0` (size `u - 1 ≤ k + 1 < k + 2`).
    have hTs_len : (splitByX Xstar Pstar).length = k + 2 := Cstar.Ts_len Cstar.valid_P₀
    let compOf : Fin (k + 2) → GX.ConnectedComponent := fun i =>
      GX.connectedComponentMk ⟨((splitByX Xstar Pstar)[i.1]'(by omega)).getLast
        (Cstar.Ts_ne Cstar.valid_P₀ _ (List.getElem_mem _)),
        splitByX_disjoint_X Xstar Pstar _ (List.getElem_mem _) _ (List.getLast_mem _)⟩
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (k + 2))), compOf i ∈ Finset.univ.erase c_r0 := by
      intro i _
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
      obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact heq).symm
      cases W with
      | nil => exact hWne rfl
      | cons a t =>
        cases t with
        | nil =>
          have h1' : a = r₀S := by simpa using hWh
          have h2' : a = ((splitByX Xstar Pstar)[i.1]'(by omega)).getLast (Cstar.Ts_ne Cstar.valid_P₀ _ (List.getElem_mem _)) := by simpa using hWl
          exact Cstar.Ts_not_r₀ Cstar.valid_P₀ (List.getElem_mem _) (List.getLast_mem _) (h2'.symm.trans h1')
        | cons b s =>
          have hab : Gstar.Adj r₀S b := (by simpa using hWh : a = r₀S) ▸ (List.isChain_cons_cons.mp hWch).1
          exact (by simpa using hWsub b (List.mem_cons_of_mem _ List.mem_cons_self) : b ∉ Xstar) ((hr₀_adj b).mp hab)
    have hcard_lt : (Finset.univ.erase c_r0).card < (Finset.univ : Finset (Fin (k + 2))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, _, j, _, hij, hcomp_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    let Dstar := compOf i
    -- `Dstar` is NOT a clique (contains distinct non-adjacent tails `b_i, b_j`).
    have hDstar_nc : ¬ Gstar.IsClique {v | ∃ hv : v ∉ Xstar, GX.connectedComponentMk ⟨v, hv⟩ = Dstar} := by
      intro hclq
      have hi_lt : i.1 < (splitByX Xstar Pstar).length := by omega
      have hj_lt : j.1 < (splitByX Xstar Pstar).length := by omega
      let bi := ((splitByX Xstar Pstar)[i.1]'hi_lt).getLast (Cstar.Ts_ne Cstar.valid_P₀ _ (List.getElem_mem hi_lt))
      let bj := ((splitByX Xstar Pstar)[j.1]'hj_lt).getLast (Cstar.Ts_ne Cstar.valid_P₀ _ (List.getElem_mem hj_lt))
      have hbi_in : bi ∈ (splitByX Xstar Pstar)[i.1]'hi_lt := List.getLast_mem _
      have hbj_in : bj ∈ (splitByX Xstar Pstar)[j.1]'hj_lt := List.getLast_mem _
      have hbi_mem : bi ∈ {v | ∃ hv : v ∉ Xstar, GX.connectedComponentMk ⟨v, hv⟩ = Dstar} :=
        ⟨splitByX_disjoint_X Xstar Pstar _ (List.getElem_mem hi_lt) _ hbi_in, rfl⟩
      have hbj_mem : bj ∈ {v | ∃ hv : v ∉ Xstar, GX.connectedComponentMk ⟨v, hv⟩ = Dstar} :=
        ⟨splitByX_disjoint_X Xstar Pstar _ (List.getElem_mem hj_lt) _ hbj_in, hcomp_eq.symm⟩
      have hne_ij : bi ≠ bj := fun h => Cstar.Ts_pair_disj Cstar.valid_P₀ hi_lt hj_lt
        (fun h' => hij (Fin.ext h')) hbi_in (h ▸ hbj_in)
      rcases lt_or_gt_of_ne (fun h' => hij (Fin.ext h')) with hlt | hgt'
      · exact Cstar.tails_nonadj Cstar.valid_P₀ hlt hj_lt (hclq hbi_mem hbj_mem hne_ij)
      · exact Cstar.tails_nonadj Cstar.valid_P₀ hgt' hi_lt (hclq hbj_mem hbi_mem hne_ij.symm)
    -- Every component `c ≠ c_r0` touches at least `k` vertices of `Xstar`!
    have hcomp_deg : ∀ c : GX.ConnectedComponent, c ≠ c_r0 →
        k ≤ (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
      intro c hc_ne
      obtain ⟨⟨u, huX⟩, rfl⟩ := Quot.exists_rep c
      let A : Finset _ := Finset.univ.filter (fun v => ∃ hvX : v ∉ Xstar, GX.connectedComponentMk ⟨v, hvX⟩ = GX.connectedComponentMk ⟨u, huX⟩)
      let S : Finset _ := Xstar.filter (fun x => adjComp Gstar Xstar x (GX.connectedComponentMk ⟨u, huX⟩))
      have hAne : A.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX, rfl⟩⟩
      have hdisjAX : Disjoint A Xstar := Finset.disjoint_left.mpr fun v hv => (Finset.mem_filter.mp hv).2.1
      have hr₀A : r₀S ∉ A := fun hm => hc_ne (Finset.mem_filter.mp hm).2.2.symm
      have hr₀S : r₀S ∉ S := fun hm => hr₀_notXstar (Finset.mem_filter.mp hm).1
      have hdisjAS : Disjoint A S := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjAX
      have hsep : ∀ a ∈ A, ∀ v, Gstar.Adj a v → v ∈ A ∨ v ∈ S := fun a haA v hav => by
        obtain ⟨_, haX, hac⟩ := Finset.mem_filter.mp haA
        by_cases hvX : v ∈ Xstar
        · exact Or.inr (Finset.mem_filter.mpr ⟨hvX, ⟨a, haX⟩, hac, hav.symm⟩)
        · have hav' : GX.Adj ⟨v, hvX⟩ ⟨a, haX⟩ := hav.symm
          exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX,
            (SimpleGraph.ConnectedComponent.sound hav'.reachable).trans hac⟩)
      exact hnbhd_nonexc A S hAne hdisjAX hr₀A hr₀S (fun _ h => nomatch h) hdisjAS hsep
    have hr0_deg : (Xstar.filter (fun x => adjComp Gstar Xstar x c_r0)).card = k + 1 := by
      have heq : Xstar.filter (fun x => adjComp Gstar Xstar x c_r0) = Xstar :=
        Finset.filter_true_of_mem fun x hx => ⟨⟨r₀S, hr₀_notXstar⟩, rfl, ((hr₀_adj x).mpr hx).symm⟩
      rw [heq, hXstar_k1]
    -- Double-count `∑ x ∈ Xstar, (compNbhd Gstar Xstar x).card`!
    have hsum_eq : ∑ x ∈ Xstar, (compNbhd Gstar Xstar x).card =
        ∑ c : GX.ConnectedComponent, (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
      calc ∑ x ∈ Xstar, (compNbhd Gstar Xstar x).card
          = ∑ x ∈ Xstar, ∑ c : GX.ConnectedComponent, if adjComp Gstar Xstar x c then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]; rfl
        _ = ∑ c : GX.ConnectedComponent, ∑ x ∈ Xstar, if adjComp Gstar Xstar x c then 1 else 0 := Finset.sum_comm
        _ = ∑ c : GX.ConnectedComponent, (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
            refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
    have hRHS_ge : (k + 1) + (Fintype.card GX.ConnectedComponent - 1) * k ≤
        ∑ c : GX.ConnectedComponent, (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c_r0), hr0_deg]
      have hge := Finset.sum_le_sum (s := Finset.univ.erase c_r0) (fun c hc => hcomp_deg c (Finset.mem_erase.mp hc).1)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul] at hge
      omega
    -- Upper bound on LHS: split on `u = k + 1` vs `u = k + 2`!
    let ND := Xstar.filter (fun x => adjComp Gstar Xstar x Dstar)
    have hND_ge : k ≤ ND.card := hcomp_deg Dstar (Finset.mem_erase.mp (hmaps i (Finset.mem_univ i))).1
    have hND_bound : ∀ x ∈ ND, (compNbhd Gstar Xstar x).card ≤ k := fun x hx => by
      have h1 := hnc_bound Xstar hr₀_notXstar x (Finset.mem_filter.mp hx).1
      have hD_in : Dstar ∈ nonCliqueCompNbhd Gstar Xstar x :=
        mem_nonCliqueCompNbhd.mpr ⟨(Finset.mem_filter.mp hx).2, hDstar_nc⟩
      have hpos : 1 ≤ (nonCliqueCompNbhd Gstar Xstar x).card := Finset.card_pos.mpr ⟨Dstar, hD_in⟩
      omega
    have hoff_bound : ∀ x ∈ Xstar \ ND, (compNbhd Gstar Xstar x).card ≤ Fintype.card GX.ConnectedComponent - 1 ∧
        (compNbhd Gstar Xstar x).card ≤ k + 1 := fun x hx => by
      have hxX := (Finset.mem_sdiff.mp hx).1
      have hx_notD : ¬ adjComp Gstar Xstar x Dstar := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxX, h⟩)
      have hsub : compNbhd Gstar Xstar x ⊆ Finset.univ.erase Dstar := fun c hc =>
        Finset.mem_erase.mpr ⟨fun heq => hx_notD (heq ▸ mem_compNbhd.mp hc), Finset.mem_univ _⟩
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle1
      have h2 := hnc_bound Xstar hr₀_notXstar x hxX
      exact ⟨hle1, by omega⟩
    have hpart : ∑ x ∈ Xstar, (compNbhd Gstar Xstar x).card =
        (∑ x ∈ ND, (compNbhd Gstar Xstar x).card) + (∑ x ∈ Xstar \ ND, (compNbhd Gstar Xstar x).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hS1 : ∑ x ∈ ND, (compNbhd Gstar Xstar x).card ≤ ND.card * k := by
      simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hND_bound
    have hsdiff_card : (Xstar \ ND).card = k + 1 - ND.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hXstar_k1]
    have hND_le : ND.card ≤ k + 1 := hXstar_k1 ▸ Finset.card_le_card (Finset.filter_subset _ _)
    by_cases huk1 : Fintype.card GX.ConnectedComponent = k + 1
    · have hS2 : ∑ x ∈ Xstar \ ND, (compNbhd Gstar Xstar x).card ≤ (Xstar \ ND).card * k := by
        refine le_trans (Finset.sum_le_sum (g := fun _ => k) fun x hx => ?_) (by simp)
        have := (hoff_bound x hx).1; omega
      have hRHS : (k + 1) + k * k ≤ ∑ c : GX.ConnectedComponent, (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
        simpa [huk1] using hRHS_ge
      have hmul : ND.card * k + (k + 1 - ND.card) * k = (k + 1) * k := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hND_le]
      rw [hsum_eq] at hpart; rw [hsdiff_card] at hS2; nlinarith
    · have huk2 : Fintype.card GX.ConnectedComponent = k + 2 := by omega
      have hS2 : ∑ x ∈ Xstar \ ND, (compNbhd Gstar Xstar x).card ≤ (Xstar \ ND).card * (k + 1) := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum fun x hx => (hoff_bound x hx).2
      have hRHS : (k + 1) + (k + 1) * k ≤ ∑ c : GX.ConnectedComponent, (Xstar.filter (fun x => adjComp Gstar Xstar x c)).card := by
        simpa [huk2] using hRHS_ge
      have hLHS_le : ND.card * k + (k + 1 - ND.card) * (k + 1) ≤ k * k + (k + 1) := by
        have hcases : ND.card = k ∨ ND.card = k + 1 := by omega
        rcases hcases with h | h <;> rw [h]
        · simp
        · simp; nlinarith
      rw [hsum_eq] at hpart; rw [hsdiff_card] at hS2; nlinarith
  -- Step 4: Instantiate `CaseACore` with `y_exc = none` and close via `ca_false`!
  let A : CaseACore _ := {
    C := Cstar
    k := k
    hk4 := hk4
    hm_eq := rfl
    hα_offX := fun I _ hI => by have := hαstar I hI; change I.card ≤ (k + 1) + 2; omega
    hu_le_k := hu_le_k
    y_exc := none
    hy_exc_spec := fun _ h => nomatch h
    hnbhd_nonexc := hnbhd_nonexc
  }
  exact A.ca_false

/-! ### Section 4: Shared `b(x, D) ≤ 2` Structure Theorem & Subcase B1 Closure (`|X₁| = k + 1, |X| = k + 2`) -/

/-- Attaching an independent set `L` of private leaves at `x` to an induced tree on `insert x T`
produces an induced tree of size `T.card + L.card + 1 ≤ largestInducedTreeSize G`. -/
lemma ak3_tree_attach_leaves {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {x : α} {T L : Finset α}
    (hT : (G.induce ((insert x T : Finset α) : Set α)).IsTree)
    (hxT : x ∉ T) (hdisj : Disjoint L (insert x T))
    (hL_ind : G.IsIndepSet (L : Set α))
    (hL_adj : ∀ l ∈ L, G.Adj x l)
    (hL_noT : ∀ l ∈ L, ∀ t ∈ T, ¬ G.Adj l t) :
    T.card + L.card + 1 ≤ largestInducedTreeSize G := by
  have htree : ∀ S : Finset α, S ⊆ L →
      (G.induce ((insert x (T ∪ S) : Finset α) : Set α)).IsTree := by
    intro S hSL
    induction S using Finset.induction_on with
    | empty => rw [Finset.union_empty]; exact hT
    | @insert l S' hlS' ih =>
      have hS'L : S' ⊆ L := Finset.Subset.trans (Finset.subset_insert l S') hSL
      have hlL : l ∈ L := hSL (Finset.mem_insert_self l S')
      have hTprev := ih hS'L
      have hl_not : l ∉ insert x (T ∪ S') := by
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        have h1 := Finset.disjoint_left.mp hdisj hlL
        simp only [Finset.mem_insert, not_or] at h1
        exact ⟨h1.1, h1.2, hlS'⟩
      have hTins := isTree_induce_insert_of_unique_adj hTprev hl_not
        (Finset.mem_insert_self x (T ∪ S')) (hL_adj l hlL).symm (by
          intro b hb hlb
          simp only [Finset.mem_insert, Finset.mem_union] at hb
          rcases hb with rfl | hbT | hbS'
          · rfl
          · exact (hL_noT l hlL b hbT hlb).elim
          · exact (hL_ind hlL (hS'L hbS') (fun h => hlS' (h ▸ hbS')) hlb).elim)
      have heq : insert l (insert x (T ∪ S')) = insert x (T ∪ insert l S') := by
        ext u; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rwa [heq] at hTins
  have hle := card_le_largestInducedTreeSize (htree L Finset.Subset.rfl)
  have hdisjTL : Disjoint T L :=
    Finset.disjoint_left.mpr fun t ht hl => (Finset.disjoint_left.mp hdisj hl) (Finset.mem_insert_of_mem ht)
  have hx_notTL : x ∉ T ∪ L := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hxT, fun hl => (Finset.disjoint_left.mp hdisj hl) (Finset.mem_insert_self x T)⟩
  rw [Finset.card_insert_of_notMem hx_notTL, Finset.card_union_of_disjoint hdisjTL] at hle
  omega

/-- Induced `P₄` (`a - b - c - d`, no chords) is an induced tree on `{a, b, c, d}`. -/
private lemma ak3_isTree_P4 {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hne_ac : a ≠ c) (hne_bd : b ≠ d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    (G.induce (({a, b, c, d} : Finset α) : Set α)).IsTree := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_ad : a ≠ d := fun h => hnbd (h ▸ hab.symm)
  have hT1 : (G.induce (({d} : Finset α) : Set α)).IsTree := isTree_induce_singleton G d
  have hT2 : (G.induce (({c, d} : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT1 (by simp [hne_cd]) (by simp) hcd
      (fun u hu _ => Finset.mem_singleton.mp hu)
  have hT3 : (G.induce (({b, c, d} : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT2 (by simp [hne_bc, hne_bd]) (by simp) hbc (by
      intro u hu hbu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rfl
      · exact (hnbd hbu).elim)
  exact isTree_induce_insert_of_unique_adj hT3 (by simp [hne_ab, hne_ac, hne_ad]) (by simp) hab (by
    intro u hu hau
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact (hnac hau).elim
    · exact (hnad hau).elim)

/-- Spanning chain of a clique starting at a prescribed vertex `a ∈ S`. -/
private lemma ak3_clique_ham_start {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} (hclq : G.IsClique (S : Set α)) {a : α} (ha : a ∈ S) :
    ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧ L.head hL = a := by
  obtain ⟨t, htnd, htch, htmem⟩ := chain_of_clique (S.erase a)
    (fun u hu v hv huv => hclq (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) huv)
  refine ⟨a :: t, List.cons_ne_nil a t, List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp ((htmem a).mp h)).1 rfl, htnd⟩,
    ?_, fun v => ?_, rfl⟩
  · cases t with
    | nil => exact List.isChain_singleton a
    | cons b bs =>
      have hb := Finset.mem_erase.mp ((htmem b).mp List.mem_cons_self)
      exact List.isChain_cons_cons.mpr ⟨hclq ha hb.2 hb.1.symm, htch⟩
  · simp only [List.mem_cons, htmem, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hv⟩); exact ha; exact hv
    · intro hv; by_cases hva : v = a; exact Or.inl hva; exact Or.inr ⟨hva, hv⟩

/-- Spanning chain of a clique ending at a prescribed vertex `b ∈ S`. -/
private lemma ak3_clique_ham_end {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} (hclq : G.IsClique (S : Set α)) {b : α} (hb : b ∈ S) :
    ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧ L.getLast hL = b := by
  obtain ⟨L, hL, hnd, hch, hmem, hh⟩ := ak3_clique_ham_start hclq hb
  refine ⟨L.reverse, List.reverse_ne_nil_iff.mpr hL, List.nodup_reverse.mpr hnd,
    isChain_reverse_of hch, fun v => by rw [List.mem_reverse]; exact hmem v, by rw [List.getLast_reverse]; exact hh⟩

/-- Helper for `ak3_b_le_two_path_cover`: `r = 1` (`G[B]` connected, i.e., `B` is a clique). -/
private lemma ak3_b_le_two_r_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {D X_D A B A₁ : Finset α} {k : ℕ} (hk4 : 4 ≤ k)
    {x : α} (hxX : x ∈ X_D)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = D)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA_adj : ∀ a ∈ A, G.Adj x a) (hB_notAdj : ∀ b ∈ B, ¬ G.Adj x b)
    (hαA : ∀ I : Finset α, I ⊆ A → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hD_nbhd : ∀ d ∈ D, ∀ w, G.Adj d w → w ∈ D ∨ w ∈ X_D)
    (hsep_ge_k : ∀ A' S : Finset α, A' ⊆ D → A'.Nonempty → S ⊆ D ∪ X_D → Disjoint A' S →
      (∀ a ∈ A', ∀ w, G.Adj a w → w ∈ A' ∨ w ∈ S) → k ≤ S.card)
    (hA₁A : A₁ ⊆ A) (hA₁_ne : A₁.Nonempty)
    (hA₁_mem : ∀ a ∈ A, (∃ b ∈ B, G.Adj a b) → a ∈ A₁)
    (hA₁B : ∀ a ∈ A₁, ∀ b ∈ B, G.Adj a b) (hBclq : G.IsClique (B : Set α))
    (hA_complete_compl : ∀ a ∈ A₁, ∀ a' ∈ A, a' ∉ A₁ → G.Adj a a') :
    (∃ (Q : List α) (hQ : Q ≠ []) (x₁ : α), x₁ ∈ X_D ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
      (∀ v, v ∈ Q ↔ v ∈ D) ∧ G.Adj x₁ (Q.head hQ)) ∨
    (∃ (Q₁ Q₂ : List α) (h₁ : Q₁ ≠ []) (h₂ : Q₂ ≠ []) (x₁ x₂ : α),
      x₁ ∈ X_D ∧ x₂ ∈ X_D ∧ x₁ ≠ x₂ ∧ Q₁.Nodup ∧ Q₂.Nodup ∧
      Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ (∀ v, v ∈ Q₁ → v ∉ Q₂) ∧
      (∀ v, (v ∈ Q₁ ∨ v ∈ Q₂) ↔ v ∈ D) ∧ G.Adj x₁ (Q₁.head h₁) ∧ G.Adj x₂ (Q₂.head h₂)) := by
  classical
  obtain ⟨b₀, hb₀B⟩ := hBne
  by_cases hAconn : (G.induce (A : Set α)).Connected
  · obtain ⟨PA, hPAnd, hPAch, hPAmem⟩ := alpha_le_two_connected_chain A hAconn hαA
    have hPAne : PA ≠ [] := by
      obtain ⟨a, haA⟩ := hAne; intro h0; exact List.not_mem_nil (h0 ▸ (hPAmem a).mpr haA)
    by_cases hx2 : ∃ x₂ ∈ X_D, x₂ ≠ x ∧ ∃ b ∈ B, G.Adj x₂ b
    · obtain ⟨x₂, hx2X, hx2ne, b, hbB, hx2b⟩ := hx2
      obtain ⟨PK, hPKne, hPKnd, hPKch, hPKmem, hPKh⟩ := ak3_clique_ham_start hBclq hbB
      refine Or.inr ⟨PA, PK, hPAne, hPKne, x, x₂, hxX, hx2X, hx2ne.symm, hPAnd, hPKnd, hPAch, hPKch,
        fun v hv1 hv2 => Finset.disjoint_left.mp hAB_disj ((hPAmem v).mp hv1) ((hPKmem v).mp hv2),
        fun v => by rw [hPAmem, hPKmem, ← Finset.mem_union, hAB_union],
        hA_adj _ ((hPAmem _).mp (List.head_mem hPAne)), hPKh.symm ▸ hx2b⟩
    · push Not at hx2
      have hA₁_ge4 : 4 ≤ A₁.card := by
        have hge := hsep_ge_k B A₁ hBD ⟨b₀, hb₀B⟩ (Finset.Subset.trans hA₁A (Finset.Subset.trans hAD Finset.subset_union_left))
          (Finset.disjoint_of_subset_right hA₁A hAB_disj.symm) (by
            intro b hbB w hbw
            rcases hD_nbhd b (hBD hbB) w hbw with hwD | hwX
            · by_cases hwA : w ∈ A
              · exact Or.inr (hA₁_mem w hwA ⟨b, hbB, hbw.symm⟩)
              · exact Or.inl ((Finset.mem_union.mp (hAB_union.symm ▸ hwD)).resolve_left hwA)
            · exfalso
              by_cases hwx : w = x
              · exact hB_notAdj b hbB (hwx ▸ hbw.symm)
              · exact hx2 w hwX hwx b hbB hbw.symm)
        omega
      obtain ⟨PK, hPKnd, hPKch, hPKmem⟩ := chain_of_clique B hBclq
      have hPKne : PK ≠ [] := by intro h0; exact List.not_mem_nil (h0 ▸ (hPKmem b₀).mpr hb₀B)
      have hPK_disj : ∀ u ∈ PA, u ∉ PK := fun u hu1 hu2 =>
        Finset.disjoint_left.mp hAB_disj ((hPAmem u).mp hu1) ((hPKmem u).mp hu2)
      by_cases hh1 : PA.head hPAne ∈ A₁
      · refine Or.inl ⟨PA.reverse ++ PK, List.append_ne_nil_of_right_ne_nil _ hPKne, x, hxX,
          List.nodup_append.mpr ⟨List.nodup_reverse.mpr hPAnd, hPKnd, fun u hu v hv huv => hPK_disj u (List.mem_reverse.mp hu) (huv ▸ hv)⟩,
          isChain_append_adj_of (isChain_reverse_of hPAch) hPKch (fun _ _ => by
            rw [List.getLast_reverse]; exact hA₁B _ hh1 _ ((hPKmem _).mp (List.head_mem hPKne))),
          fun v => by rw [List.mem_append, List.mem_reverse, hPAmem, hPKmem, ← Finset.mem_union, hAB_union],
          by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hPAne), List.head_reverse]; exact hA_adj _ ((hPAmem _).mp (List.getLast_mem hPAne))⟩
      · by_cases hl1 : PA.getLast hPAne ∈ A₁
        · refine Or.inl ⟨PA ++ PK, List.append_ne_nil_of_left_ne_nil hPAne _, x, hxX,
            List.nodup_append.mpr ⟨hPAnd, hPKnd, fun u hu v hv huv => hPK_disj u hu (huv ▸ hv)⟩,
            isChain_append_adj_of hPAch hPKch (fun _ _ => hA₁B _ hl1 _ ((hPKmem _).mp (List.head_mem hPKne))),
            fun v => by rw [List.mem_append, hPAmem, hPKmem, ← Finset.mem_union, hAB_union],
            by rw [List.head_append_of_ne_nil hPAne]; exact hA_adj _ ((hPAmem _).mp (List.head_mem hPAne))⟩
        · by_cases hconsec : ∃ (i : ℕ) (hi : i + 1 < PA.length), PA[i]'(by omega) ∈ A₁ ∧ PA[i + 1]'hi ∈ A₁
          · obtain ⟨i, hi, hui, hvi⟩ := hconsec
            let L := PA.take (i + 1)
            let R := PA.drop (i + 1)
            have hLR : PA = L ++ R := (List.take_append_drop (i + 1) PA).symm
            have hLne : L ≠ [] := by intro h0; have := congrArg List.length h0; simp [L] at this; exact hPAne this
            have hRne : R ≠ [] := by intro h0; have := congrArg List.length h0; simp [R] at this; omega
            have hnd_sp := List.nodup_append.mp (hLR ▸ hPAnd)
            have hLlast : L.getLast hLne = PA[i]'(by omega) := by
              rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ PA.length)]; congr 1
            have hRhead : R.head hRne = PA[i + 1]'hi := by rw [List.head_eq_getElem]; simp [R]
            refine Or.inl ⟨L ++ PK ++ R, List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _) _, x, hxX,
              ak3_nodup_append_three hnd_sp.1 hPKnd hnd_sp.2.1
                (fun u hu hv => hPK_disj u (hLR ▸ List.mem_append_left _ hu) hv)
                (fun u hu hv => hnd_sp.2.2 u hu u hv rfl)
                (fun u hu hv => hPK_disj u (hLR ▸ List.mem_append_right _ hv) hu),
              isChain_append_adj_of (isChain_append_adj_of (isChain_of_append_l_bj (hLR ▸ hPAch)) hPKch (fun _ _ => by
                rw [hLlast]; exact hA₁B _ hui _ ((hPKmem _).mp (List.head_mem hPKne))))
                (isChain_of_append_r_bj (hLR ▸ hPAch)) (fun _ _ => by
                  rw [List.getLast_append_of_ne_nil _ hPKne, hRhead]; exact (hA₁B _ hvi _ ((hPKmem _).mp (List.getLast_mem hPKne))).symm),
              fun v => by
                rw [List.mem_append, List.mem_append, hPKmem, ← hAB_union, Finset.mem_union, ← hPAmem, hLR, List.mem_append]
                constructor
                · rintro ((h | h) | h)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr h)
                · rintro ((h | h) | h)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr h),
              by
                rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _), List.head_append_of_ne_nil hLne]
                have hLh : L.head hLne = PA.head hPAne := by
                  have h1 : (L ++ R).head (hLR ▸ hPAne) = L.head hLne := List.head_append_of_ne_nil hLne
                  calc L.head hLne = (L ++ R).head (hLR ▸ hPAne) := h1.symm
                    _ = PA.head hPAne := by congr 1; exact hLR.symm
                rw [hLh]; exact hA_adj _ ((hPAmem _).mp (List.head_mem hPAne))⟩
          · push Not at hconsec
            let Idxs : Finset (Fin PA.length) := Finset.univ.filter (fun i => PA[i.1]'i.2 ∈ A₁)
            have hIdxs_card : Idxs.card = A₁.card := by
              have heq : Idxs.image (fun i : Fin PA.length => PA[i.1]'i.2) = A₁ := by
                ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Idxs]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hu
                  have huPA : u ∈ PA := (hPAmem u).mpr (hA₁A hu)
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huPA
                  exact ⟨⟨i, hi⟩, hu, rfl⟩
              rw [← heq]
              exact (Finset.card_image_of_injOn fun a _ b _ hab =>
                Fin.ext ((List.Nodup.getElem_inj_iff hPAnd).mp hab)).symm
            obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Idxs.card)
            obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by
              have : (Idxs.erase i₁ |>.erase i₂).card = Idxs.card - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hi₂⟩), Finset.card_erase_of_mem hi₁]; omega
              omega : 0 < (Idxs.erase i₁ |>.erase i₂).card)
            have hi₃_in : i₃ ∈ Idxs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃)
            have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃)).1.symm
            have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃).1.symm
            have hlt_last : ∀ i ∈ Idxs, i.1 + 1 < PA.length := fun i hi => by
              by_contra hge
              have heq : i.1 = PA.length - 1 := by omega
              have hgl : PA[i.1]'i.2 = PA.getLast hPAne := by rw [List.getLast_eq_getElem]; congr 1
              exact hl1 (hgl ▸ (Finset.mem_filter.mp hi).2)
            have hsucc_adj : ∃ (a b : Fin PA.length) (ha : a ∈ Idxs) (hb : b ∈ Idxs), a.1 < b.1 ∧
                G.Adj (PA[a.1 + 1]'(hlt_last a ha)) (PA[b.1 + 1]'(hlt_last b hb)) := by
              let s₁ := PA[i₁.1 + 1]'(hlt_last i₁ hi₁)
              let s₂ := PA[i₂.1 + 1]'(hlt_last i₂ hi₂)
              let s₃ := PA[i₃.1 + 1]'(hlt_last i₃ hi₃_in)
              have hs12 : s₁ ≠ s₂ := fun h => h12 (Fin.ext (by have := (List.Nodup.getElem_inj_iff hPAnd).mp h; omega))
              have hs13 : s₁ ≠ s₃ := fun h => h13 (Fin.ext (by have := (List.Nodup.getElem_inj_iff hPAnd).mp h; omega))
              have hs23 : s₂ ≠ s₃ := fun h => h23 (Fin.ext (by have := (List.Nodup.getElem_inj_iff hPAnd).mp h; omega))
              have hadj3 : G.Adj s₁ s₂ ∨ G.Adj s₁ s₃ ∨ G.Adj s₂ s₃ := by
                by_contra hno; push Not at hno
                have hIind : G.IsIndepSet (({s₁, s₂, s₃} : Finset α) : Set α) := by
                  intro u hu v hv huv hadj
                  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
                  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                  all_goals first
                    | exact huv rfl
                    | exact hno.1 hadj | exact hno.1 hadj.symm
                    | exact hno.2.1 hadj | exact hno.2.1 hadj.symm
                    | exact hno.2.2 hadj | exact hno.2.2 hadj.symm
                have hIsub : ({s₁, s₂, s₃} : Finset α) ⊆ A := by
                  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl <;> exact (hPAmem _).mp (List.getElem_mem _)
                have hcard : ({s₁, s₂, s₃} : Finset α).card = 3 := by simp [hs12, hs13, hs23]
                have := hαA {s₁, s₂, s₃} hIsub hIind; omega
              rcases hadj3 with h | h | h
              · rcases lt_or_gt_of_ne (fun he => h12 (Fin.ext he)) with hlt | hgt
                · exact ⟨i₁, i₂, hi₁, hi₂, hlt, h⟩
                · exact ⟨i₂, i₁, hi₂, hi₁, hgt, h.symm⟩
              · rcases lt_or_gt_of_ne (fun he => h13 (Fin.ext he)) with hlt | hgt
                · exact ⟨i₁, i₃, hi₁, hi₃_in, hlt, h⟩
                · exact ⟨i₃, i₁, hi₃_in, hi₁, hgt, h.symm⟩
              · rcases lt_or_gt_of_ne (fun he => h23 (Fin.ext he)) with hlt | hgt
                · exact ⟨i₂, i₃, hi₂, hi₃_in, hlt, h⟩
                · exact ⟨i₃, i₂, hi₃_in, hi₂, hgt, h.symm⟩
            obtain ⟨p, q, hpI, hqI, hpq, hspq⟩ := hsucc_adj
            have hp_lt : p.1 + 1 < PA.length := hlt_last p hpI
            have hq_lt : q.1 + 1 < PA.length := hlt_last q hqI
            have hpA1 : PA[p.1]'p.2 ∈ A₁ := (Finset.mem_filter.mp hpI).2
            have hqA1 : PA[q.1]'q.2 ∈ A₁ := (Finset.mem_filter.mp hqI).2
            have hpq2 : p.1 + 1 < q.1 := by
              by_contra hle
              have heq : p.1 + 1 = q.1 := by omega
              have hq_eq : PA[p.1 + 1]'hp_lt = PA[q.1]'q.2 := by congr 1
              exact hconsec p.1 hp_lt hpA1 (hq_eq.symm ▸ hqA1)
            let L := PA.take (p.1 + 1)
            let M := (PA.drop (p.1 + 1)).take (q.1 - p.1)
            let R := PA.drop (q.1 + 1)
            have hPA_split : PA = L ++ M ++ R := by
              have h1 : PA = L ++ PA.drop (p.1 + 1) := (List.take_append_drop (p.1 + 1) PA).symm
              have h2 : PA.drop (p.1 + 1) = M ++ (PA.drop (p.1 + 1)).drop (q.1 - p.1) := (List.take_append_drop (q.1 - p.1) _).symm
              have h3 : (PA.drop (p.1 + 1)).drop (q.1 - p.1) = R := by
                rw [List.drop_drop]; congr 1; omega
              rw [h1, h2, h3, List.append_assoc]
            have hLne : L ≠ [] := by intro h0; have := congrArg List.length h0; simp [L] at this
            have hMlen : M.length = q.1 - p.1 := by simp [M]; omega
            have hMne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hRne : R ≠ [] := by intro h0; have := congrArg List.length h0; simp [R] at this; omega
            have hLlast : L.getLast hLne = PA[p.1]'p.2 := by
              rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take, List.length_take, Nat.min_eq_left (by omega : p.1 + 1 ≤ PA.length)]; congr 1
            have hMhead : M.head hMne = PA[p.1 + 1]'hp_lt := by
              rw [List.head_eq_getElem]; simp only [M, List.getElem_take, List.getElem_drop, Nat.add_zero]
            have hMlast : M.getLast hMne = PA[q.1]'q.2 := by
              rw [List.getLast_eq_getElem]; simp only [M, List.getElem_take, List.getElem_drop, hMlen]; congr 1; omega
            have hRhead : R.head hRne = PA[q.1 + 1]'hq_lt := by rw [List.head_eq_getElem]; simp [R]
            have hnd1 := List.nodup_append.mp (hPA_split ▸ hPAnd)
            have hnd2 := List.nodup_append.mp hnd1.1
            have hQ_nd : ((L ++ PK) ++ (M.reverse ++ R)).Nodup := by
              refine List.nodup_append.mpr ⟨
                List.nodup_append.mpr ⟨hnd2.1, hPKnd, fun u hu v hv huv => hPK_disj u (hPA_split ▸ List.mem_append_left _ (List.mem_append_left _ hu)) (huv ▸ hv)⟩,
                List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd2.2.1, hnd1.2.1, fun u hu v hv huv => hnd1.2.2 u (List.mem_append_right _ (List.mem_reverse.mp hu)) v hv huv⟩,
                fun u hu v hv huv => ?_⟩
              subst huv
              rcases List.mem_append.mp hu with huL | huPK <;> rcases List.mem_append.mp hv with hvM | hvR
              · exact hnd2.2.2 u huL u (List.mem_reverse.mp hvM) rfl
              · exact hnd1.2.2 u (List.mem_append_left _ huL) u hvR rfl
              · exact hPK_disj u (hPA_split ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp hvM))) huPK
              · exact hPK_disj u (hPA_split ▸ List.mem_append_right _ hvR) huPK
            have hQ_ch : ((L ++ PK) ++ (M.reverse ++ R)).IsChain G.Adj := by
              refine isChain_append_adj_of
                (isChain_append_adj_of (isChain_of_append_l_bj (isChain_of_append_l_bj (hPA_split ▸ hPAch))) hPKch (fun _ _ => by
                  rw [hLlast]; exact hA₁B _ hpA1 _ ((hPKmem _).mp (List.head_mem hPKne))))
                (isChain_append_adj_of (isChain_reverse_of (isChain_of_append_r_bj (isChain_of_append_l_bj (hPA_split ▸ hPAch))))
                  (isChain_of_append_r_bj (hPA_split ▸ hPAch)) (fun _ _ => by
                    rw [List.getLast_reverse, hMhead, hRhead]; exact hspq))
                (fun _ _ => by
                  rw [List.getLast_append_of_ne_nil _ hPKne, List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hMne),
                    List.head_reverse, hMlast]
                  exact (hA₁B _ hqA1 _ ((hPKmem _).mp (List.getLast_mem hPKne))).symm)
            refine Or.inl ⟨(L ++ PK) ++ (M.reverse ++ R), List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _) _,
              x, hxX, hQ_nd, hQ_ch, fun v => ?_, ?_⟩
            · rw [List.mem_append, List.mem_append, List.mem_append, List.mem_reverse, hPKmem, ← hAB_union,
                Finset.mem_union, ← hPAmem, hPA_split, List.mem_append, List.mem_append]
              constructor
              · rintro ((h | h) | (h | h))
                · exact Or.inl (Or.inl (Or.inl h))
                · exact Or.inr h
                · exact Or.inl (Or.inl (Or.inr h))
                · exact Or.inl (Or.inr h)
              · rintro (((h | h) | h) | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact Or.inl (Or.inr h)
            · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _), List.head_append_of_ne_nil hLne]
              have hLh : L.head hLne = PA.head hPAne := by
                have h1 : (L ++ M ++ R).head (hPA_split ▸ hPAne) = L.head hLne := by
                  rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _), List.head_append_of_ne_nil hLne]
                calc L.head hLne = (L ++ M ++ R).head (hPA_split ▸ hPAne) := h1.symm
                  _ = PA.head hPAne := by congr 1; exact hPA_split.symm
              rw [hLh]; exact hA_adj _ ((hPAmem _).mp (List.head_mem hPAne))
  · -- `G[A]` is DISCONNECTED: `A = S₁ ⊔ S₂` with NO edges between `S₁` and `S₂`, forcing `A₁ = A`!
    obtain ⟨a₀, ha₀A⟩ := hAne
    let S₁ := A.filter (fun v => ∃ hv : v ∈ A, (G.induce (A : Set α)).Reachable ⟨a₀, ha₀A⟩ ⟨v, hv⟩)
    let S₂ := A \ S₁
    have hS₁A : S₁ ⊆ A := Finset.filter_subset _ _
    have hS₂A : S₂ ⊆ A := Finset.sdiff_subset
    have hS₁ne : S₁.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀A, ha₀A, SimpleGraph.Reachable.refl _⟩⟩
    have hS₂ne : S₂.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      apply hAconn; have : Nonempty ↥(A : Set α) := ⟨⟨a₀, ha₀A⟩⟩
      refine ⟨fun u v => ?_⟩
      have h1 : ∀ w : ↥(A : Set α), (G.induce (A : Set α)).Reachable ⟨a₀, ha₀A⟩ w := fun w => by
        by_contra hn; exact Finset.notMem_empty w.1 (h0 ▸ Finset.mem_sdiff.mpr ⟨w.2, fun hm => hn (Finset.mem_filter.mp hm).2.2⟩)
      exact (h1 u).symm.trans (h1 v)
    have hno_cross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := fun u hu v hv huv => by
      obtain ⟨huA, _, hru⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvA, hvnot⟩ := Finset.mem_sdiff.mp hv
      have huv' : (G.induce (A : Set α)).Adj ⟨u, huA⟩ ⟨v, hvA⟩ := huv
      exact hvnot (Finset.mem_filter.mpr ⟨hvA, hvA, hru.trans huv'.reachable⟩)
    have hS₁clq : G.IsClique (S₁ : Set α) := fun u hu v hv huv => by
      by_contra hnuv; obtain ⟨w, hw⟩ := hS₂ne
      have huw : u ≠ w := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hu (h ▸ hw)
      have hvw : v ≠ w := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hv (h ▸ hw)
      have hIind : G.IsIndepSet (({u, v, w} : Finset α) : Set α) := by
        intro p hp q hq hpq hpq_adj
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with h1 | h1 | h1 <;> rcases hq with h2 | h2 | h2 <;> rw [h1, h2] at hpq hpq_adj
        all_goals first
          | exact hpq rfl | exact hnuv hpq_adj | exact hnuv hpq_adj.symm
          | exact hno_cross u hu w hw hpq_adj | exact hno_cross u hu w hw hpq_adj.symm
          | exact hno_cross v hv w hw hpq_adj | exact hno_cross v hv w hw hpq_adj.symm
      have hcard : ({u, v, w} : Finset α).card = 3 := by simp [huv, huw, hvw]
      have := hαA {u, v, w} (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl; exact hS₁A hu; exact hS₁A hv; exact hS₂A hw) hIind
      omega
    have hS₂clq : G.IsClique (S₂ : Set α) := fun u hu v hv huv => by
      by_contra hnuv; obtain ⟨w, hw⟩ := hS₁ne
      have huw : u ≠ w := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hw (h ▸ hu)
      have hvw : v ≠ w := fun h => Finset.disjoint_left.mp Finset.disjoint_sdiff hw (h ▸ hv)
      have hIind : G.IsIndepSet (({u, v, w} : Finset α) : Set α) := by
        intro p hp q hq hpq hpq_adj
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with h1 | h1 | h1 <;> rcases hq with h2 | h2 | h2 <;> rw [h1, h2] at hpq hpq_adj
        all_goals first
          | exact hpq rfl | exact hnuv hpq_adj | exact hnuv hpq_adj.symm
          | exact hno_cross w hw u hu hpq_adj.symm | exact hno_cross w hw u hu hpq_adj
          | exact hno_cross w hw v hv hpq_adj.symm | exact hno_cross w hw v hv hpq_adj
      have hcard : ({u, v, w} : Finset α).card = 3 := by simp [huv, huw, hvw]
      have := hαA {u, v, w} (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl; exact hS₂A hu; exact hS₂A hv; exact hS₁A hw) hIind
      omega
    have hA₁_all : A₁ = A := by
      obtain ⟨a₁, ha₁⟩ := hA₁_ne
      have ha₁A : a₁ ∈ A := hA₁A ha₁
      have hS₁_sub : ∀ w ∈ S₁, ∀ z ∈ S₂, w ∈ A₁ → z ∈ A₁ := fun w hw z hz hwA1 => by
        by_contra hznot; exact hno_cross w hw z hz (hA_complete_compl w hwA1 z (hS₂A hz) hznot)
      have hS₂_sub : ∀ z ∈ S₂, ∀ w ∈ S₁, z ∈ A₁ → w ∈ A₁ := fun z hz w hw hzA1 => by
        by_contra hwnot; exact hno_cross w hw z hz (hA_complete_compl z hzA1 w (hS₁A hw) hwnot).symm
      ext v; refine ⟨fun hv => hA₁A hv, fun hvA => ?_⟩
      by_cases ha1_S1 : a₁ ∈ S₁
      · by_cases hv_S1 : v ∈ S₁
        · obtain ⟨z, hz⟩ := hS₂ne; exact hS₂_sub z hz v hv_S1 (hS₁_sub a₁ ha1_S1 z hz ha₁)
        · exact hS₁_sub a₁ ha1_S1 v (Finset.mem_sdiff.mpr ⟨hvA, hv_S1⟩) ha₁
      · have ha1_S2 : a₁ ∈ S₂ := Finset.mem_sdiff.mpr ⟨ha₁A, ha1_S1⟩
        by_cases hv_S1 : v ∈ S₁
        · exact hS₂_sub a₁ ha1_S2 v hv_S1 ha₁
        · obtain ⟨w, hw⟩ := hS₁ne; exact hS₁_sub w hw v (Finset.mem_sdiff.mpr ⟨hvA, hv_S1⟩) (hS₂_sub a₁ ha1_S2 w hw ha₁)
    obtain ⟨P1, hP1nd, hP1ch, hP1mem⟩ := chain_of_clique S₁ hS₁clq
    obtain ⟨PK, hPKnd, hPKch, hPKmem⟩ := chain_of_clique B hBclq
    obtain ⟨P2, hP2nd, hP2ch, hP2mem⟩ := chain_of_clique S₂ hS₂clq
    have hP1ne : P1 ≠ [] := by obtain ⟨u, hu⟩ := hS₁ne; intro h0; exact List.not_mem_nil (h0 ▸ (hP1mem u).mpr hu)
    have hPKne : PK ≠ [] := by intro h0; exact List.not_mem_nil (h0 ▸ (hPKmem b₀).mpr hb₀B)
    have hP2ne : P2 ≠ [] := by obtain ⟨u, hu⟩ := hS₂ne; intro h0; exact List.not_mem_nil (h0 ▸ (hP2mem u).mpr hu)
    refine Or.inl ⟨P1 ++ PK ++ P2, List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _) _, x, hxX,
      ak3_nodup_append_three hP1nd hPKnd hP2nd
        (fun u h1 h2 => Finset.disjoint_left.mp hAB_disj (hS₁A ((hP1mem u).mp h1)) ((hPKmem u).mp h2))
        (fun u h1 h2 => Finset.disjoint_left.mp Finset.disjoint_sdiff ((hP1mem u).mp h1) ((hP2mem u).mp h2))
        (fun u h1 h2 => Finset.disjoint_left.mp hAB_disj (hS₂A ((hP2mem u).mp h2)) ((hPKmem u).mp h1)),
      isChain_append_adj_of (isChain_append_adj_of hP1ch hPKch (fun _ _ =>
        hA₁B _ (hA₁_all.symm ▸ hS₁A ((hP1mem _).mp (List.getLast_mem hP1ne))) _ ((hPKmem _).mp (List.head_mem hPKne))))
        hP2ch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hPKne]
          exact (hA₁B _ (hA₁_all.symm ▸ hS₂A ((hP2mem _).mp (List.head_mem hP2ne))) _ ((hPKmem _).mp (List.getLast_mem hPKne))).symm),
      fun v => by
        rw [List.mem_append, List.mem_append, hP1mem, hPKmem, hP2mem, ← hAB_union, Finset.mem_union,
          ← Finset.union_sdiff_of_subset hS₁A, Finset.mem_union]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h),
      by
        rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _), List.head_append_of_ne_nil hP1ne]
        exact hA_adj _ (hS₁A ((hP1mem _).mp (List.head_mem hP1ne)))⟩

open scoped Classical in
/-- Helper for `ak3_b_le_two_path_cover`: `r ≥ 2` (`G[B]` has `≥ 2` connected components). -/
private lemma ak3_b_le_two_r_ge_two {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {D X_D A B : Finset α} {k : ℕ} (hk4 : 4 ≤ k)
    (hXD_card : X_D.card = k) (hdisj : Disjoint D X_D)
    {x : α} (hxX : x ∈ X_D)
    (hAD : A ⊆ D) (hBD : B ⊆ D) (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = D) (hBne : B.Nonempty)
    (hA_adj : ∀ a ∈ A, G.Adj x a) (hB_notAdj : ∀ b ∈ B, ¬ G.Adj x b)
    (hαA : ∀ I : Finset α, I ⊆ A → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hD_nbhd : ∀ d ∈ D, ∀ w, G.Adj d w → w ∈ D ∨ w ∈ X_D)
    (hsep_ge_k : ∀ A' S : Finset α, A' ⊆ D → A'.Nonempty → S ⊆ D ∪ X_D → Disjoint A' S →
      (∀ a ∈ A', ∀ w, G.Adj a w → w ∈ A' ∨ w ∈ S) → k ≤ S.card)
    (hb2 : ∀ x' ∈ X_D, ∀ T : Finset α, T ⊆ D →
      (G.induce ((insert x' T : Finset α) : Set α)).IsTree → T.card ≤ 2)
    (hr2 : ∃ c₁ c₂ : (G.induce (B : Set α)).ConnectedComponent, c₁ ≠ c₂)
    {K_of A_of : (G.induce (B : Set α)).ConnectedComponent → Finset α}
    (hK_def : ∀ c, K_of c = B.filter (fun b => ∃ hb : b ∈ B, (G.induce (B : Set α)).connectedComponentMk ⟨b, hb⟩ = c))
    (hA_def : ∀ c, A_of c = A.filter (fun a => ∃ b ∈ K_of c, G.Adj a b))
    (hK_subB : ∀ c, K_of c ⊆ B) (hK_ne : ∀ c, (K_of c).Nonempty)
    (hK_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (K_of c₁) (K_of c₂))
    (hK_no_cross : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ b₁ ∈ K_of c₁, ∀ b₂ ∈ K_of c₂, ¬ G.Adj b₁ b₂)
    (hA_ne : ∀ c, (A_of c).Nonempty)
    (hAK_complete : ∀ c, ∀ a ∈ A_of c, ∀ b ∈ K_of c, G.Adj a b)
    (hK_clq : ∀ c, G.IsClique ((K_of c : Finset α) : Set α))
    (hA_complete_compl : ∀ c, ∀ a ∈ A_of c, ∀ a' ∈ A, a' ∉ A_of c → G.Adj a a')
    (hA_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (A_of c₁) (A_of c₂)) :
    (∃ (Q : List α) (hQ : Q ≠ []) (x₁ : α), x₁ ∈ X_D ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
      (∀ v, v ∈ Q ↔ v ∈ D) ∧ G.Adj x₁ (Q.head hQ)) ∨
    (∃ (Q₁ Q₂ : List α) (h₁ : Q₁ ≠ []) (h₂ : Q₂ ≠ []) (x₁ x₂ : α),
      x₁ ∈ X_D ∧ x₂ ∈ X_D ∧ x₁ ≠ x₂ ∧ Q₁.Nodup ∧ Q₂.Nodup ∧
      Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ (∀ v, v ∈ Q₁ → v ∉ Q₂) ∧
      (∀ v, (v ∈ Q₁ ∨ v ∈ Q₂) ↔ v ∈ D) ∧ G.Adj x₁ (Q₁.head h₁) ∧ G.Adj x₂ (Q₂.head h₂)) := by
  classical
  let GB := G.induce (B : Set α)
  have : Finite GB.ConnectedComponent := Finite.of_surjective GB.connectedComponentMk Quot.exists_rep
  let : Fintype GB.ConnectedComponent := Fintype.ofFinite _
  have hA_sub : ∀ c, A_of c ⊆ A := fun c => by rw [hA_def c]; exact Finset.filter_subset _ _
  have h1attach_all_X : ∀ c : GB.ConnectedComponent, (A_of c).card = 1 →
      ∀ x₂ ∈ X_D, x₂ ≠ x → ∃ b ∈ K_of c, G.Adj x₂ b := by
    intro c hc1 x₂ hx2X hx2ne
    by_contra hno; push Not at hno
    let S : Finset α := A_of c ∪ ((X_D.erase x).erase x₂)
    have hSsub : S ⊆ D ∪ X_D := by
      intro u hu; rcases Finset.mem_union.mp hu with h1 | h2
      · exact Finset.mem_union_left _ (hAD (hA_sub c h1))
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
    have hdisjKS : Disjoint (K_of c) S := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left (hK_subB c) (Finset.disjoint_of_subset_right (hA_sub c) hAB_disj.symm),
       Finset.disjoint_of_subset_left (Finset.Subset.trans (hK_subB c) hBD)
         (Finset.disjoint_of_subset_right (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hdisj)⟩
    have hsep : ∀ b ∈ K_of c, ∀ w, G.Adj b w → w ∈ K_of c ∨ w ∈ S := fun b hbK w hbw => by
      rcases hD_nbhd b (hBD (hK_subB c hbK)) w hbw with hwD | hwX
      · by_cases hwA : w ∈ A
        · exact Or.inr (Finset.mem_union_left _ (by rw [hA_def c]; exact Finset.mem_filter.mpr ⟨hwA, b, hbK, hbw.symm⟩))
        · have hwB : w ∈ B := (Finset.mem_union.mp (hAB_union.symm ▸ hwD)).resolve_left hwA
          have hbw' : GB.Adj ⟨b, hK_subB c hbK⟩ ⟨w, hwB⟩ := hbw
          have hbc : GB.connectedComponentMk ⟨b, hK_subB c hbK⟩ = c := by
            have hbK' := hbK; rw [hK_def c] at hbK'; exact (Finset.mem_filter.mp hbK').2.2
          exact Or.inl (by rw [hK_def c]; exact Finset.mem_filter.mpr ⟨hwB, hwB, (SimpleGraph.ConnectedComponent.sound hbw'.symm.reachable).trans hbc⟩)
      · refine Or.inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hno b hbK (h ▸ hbw.symm),
          Finset.mem_erase.mpr ⟨fun h => hB_notAdj b (hK_subB c hbK) (h ▸ hbw.symm), hwX⟩⟩))
    have hge := hsep_ge_k (K_of c) S (Finset.Subset.trans (hK_subB c) hBD) (hK_ne c) hSsub hdisjKS hsep
    have hSle : S.card ≤ (A_of c).card + ((X_D.erase x).erase x₂).card := Finset.card_union_le _ _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx2ne, hx2X⟩), Finset.card_erase_of_mem hxX, hXD_card, hc1] at hSle
    omega
  let C1 : Finset GB.ConnectedComponent := Finset.univ.filter (fun c => (A_of c).card = 1)
  let C2 : Finset GB.ConnectedComponent := Finset.univ.filter (fun c => 2 ≤ (A_of c).card)
  have hC1_le2 : C1.card ≤ 2 := by
    by_contra hgt
    obtain ⟨c₁, hc1, c₂, hc2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < C1.card)
    obtain ⟨c₃, hc3⟩ := Finset.card_pos.mp (by
      have : (C1.erase c₁ |>.erase c₂).card = C1.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hc2⟩), Finset.card_erase_of_mem hc1]; omega
      omega : 0 < (C1.erase c₁ |>.erase c₂).card)
    have hc3_in : c₃ ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc3)
    have h13 : c₁ ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc3)).1.symm
    have h23 : c₂ ≠ c₃ := (Finset.mem_erase.mp hc3).1.symm
    obtain ⟨x₂, hx2er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxX, hXD_card]; omega : 0 < (X_D.erase x).card)
    obtain ⟨hx2ne, hx2X⟩ := Finset.mem_erase.mp hx2er
    obtain ⟨b₁, hb1K, hx2b1⟩ := h1attach_all_X c₁ (Finset.mem_filter.mp hc1).2 x₂ hx2X hx2ne
    obtain ⟨b₂, hb2K, hx2b2⟩ := h1attach_all_X c₂ (Finset.mem_filter.mp hc2).2 x₂ hx2X hx2ne
    obtain ⟨b₃, hb3K, hx2b3⟩ := h1attach_all_X c₃ (Finset.mem_filter.mp hc3_in).2 x₂ hx2X hx2ne
    have hb12 : b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp (hK_disj c₁ c₂ h12) hb1K (h ▸ hb2K)
    have hb13 : b₁ ≠ b₃ := fun h => Finset.disjoint_left.mp (hK_disj c₁ c₃ h13) hb1K (h ▸ hb3K)
    have hb23 : b₂ ≠ b₃ := fun h => Finset.disjoint_left.mp (hK_disj c₂ c₃ h23) hb2K (h ▸ hb3K)
    have hIind : G.IsIndepSet (({b₁, b₂, b₃} : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 <;> rw [h1, h2] at huv hadj
      all_goals first
        | exact huv rfl
        | exact hK_no_cross c₁ c₂ h12 b₁ hb1K b₂ hb2K hadj | exact hK_no_cross c₁ c₂ h12 b₁ hb1K b₂ hb2K hadj.symm
        | exact hK_no_cross c₁ c₃ h13 b₁ hb1K b₃ hb3K hadj | exact hK_no_cross c₁ c₃ h13 b₁ hb1K b₃ hb3K hadj.symm
        | exact hK_no_cross c₂ c₃ h23 b₂ hb2K b₃ hb3K hadj | exact hK_no_cross c₂ c₃ h23 b₂ hb2K b₃ hb3K hadj.symm
    have hT := isTree_induce_star x₂ {b₁, b₂, b₃} (by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption) hIind
    have hcard : ({b₁, b₂, b₃} : Finset α).card = 3 := by simp [hb12, hb13, hb23]
    have hle := hb2 x₂ hx2X {b₁, b₂, b₃} (by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hBD (hK_subB c₁ hb1K)
      · exact hBD (hK_subB c₂ hb2K)
      · exact hBD (hK_subB c₃ hb3K)) hT
    omega
  let A₀ : Finset α := A.filter (fun a => ∀ c : GB.ConnectedComponent, a ∉ A_of c)
  have hA₀A : A₀ ⊆ A := Finset.filter_subset _ _
  have hA₀_adj_A : ∀ a₀ ∈ A₀, ∀ c, ∀ a ∈ A_of c, G.Adj a₀ a := fun a₀ ha₀ c a haAc =>
    (hA_complete_compl c a haAc a₀ (hA₀A ha₀) ((Finset.mem_filter.mp ha₀).2 c)).symm
  obtain ⟨P01, P02, hP01nd, hP02nd, hP01ch, hP02ch, hP0_disj, hP0_mem⟩ :
      ∃ P01 P02 : List α, P01.Nodup ∧ P02.Nodup ∧ P01.IsChain G.Adj ∧ P02.IsChain G.Adj ∧
        (∀ v, v ∈ P01 → v ∉ P02) ∧ (∀ v, (v ∈ P01 ∨ v ∈ P02) ↔ v ∈ A₀) := by
    by_cases hA₀ne : A₀.Nonempty
    · rcases alpha_le_two_partition A₀ hA₀ne (fun I hI => hαA I (Finset.Subset.trans hI hA₀A)) with
          ⟨L, hLnd, hLch, hLmem⟩ | ⟨S₁, S₂, _, _, hdisjS, hunionS, hclq1, hclq2⟩
      · exact ⟨L, [], hLnd, List.nodup_nil, hLch, List.isChain_nil, fun _ _ => List.not_mem_nil,
          fun v => by simp [hLmem]⟩
      · obtain ⟨L₁, hL1nd, hL1ch, hL1mem⟩ := chain_of_clique S₁ hclq1
        obtain ⟨L₂, hL2nd, hL2ch, hL2mem⟩ := chain_of_clique S₂ hclq2
        exact ⟨L₁, L₂, hL1nd, hL2nd, hL1ch, hL2ch,
          fun v h1 h2 => Finset.disjoint_left.mp hdisjS ((hL1mem v).mp h1) ((hL2mem v).mp h2),
          fun v => by rw [hL1mem, hL2mem, ← Finset.mem_union, hunionS]⟩
    · exact ⟨[], [], List.nodup_nil, List.nodup_nil, List.isChain_nil, List.isChain_nil,
        fun _ h => (List.not_mem_nil h).elim,
        fun v => by simp [Finset.not_nonempty_iff_eq_empty.mp hA₀ne]⟩
  have hblock2 : ∀ c ∈ C2, ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ v, v ∈ L ↔ v ∈ A_of c ∨ v ∈ K_of c) ∧ L.head hL ∈ A_of c ∧ L.getLast hL ∈ A_of c := by
    intro c hc
    have hge2 : 2 ≤ (A_of c).card := (Finset.mem_filter.mp hc).2
    obtain ⟨PK, hPKnd, hPKch, hPKmem⟩ := chain_of_clique (K_of c) (hK_clq c)
    have hPKne : PK ≠ [] := by obtain ⟨b, hb⟩ := hK_ne c; intro h0; exact List.not_mem_nil (h0 ▸ (hPKmem b).mpr hb)
    have hAc_sub : A_of c ⊆ A := hA_sub c
    rcases alpha_le_two_partition (A_of c) (hA_ne c) (fun I hI => hαA I (Finset.Subset.trans hI hAc_sub)) with
        ⟨PA, hPAnd, hPAch, hPAmem⟩ | ⟨S₁, S₂, hS1ne, hS2ne, hdisjS, hunionS, hclq1, hclq2⟩
    · have hPAlen : PA.length = (A_of c).card := by
        rw [← List.toFinset_card_of_nodup hPAnd]; congr 1; ext v; simp [hPAmem]
      cases hPA : PA with
      | nil => rw [hPA] at hPAlen; simp at hPAlen; omega
      | cons a t =>
        have htne : t ≠ [] := by intro h0; rw [hPA, h0] at hPAlen; simp at hPAlen; omega
        have hnd_a := List.nodup_cons.mp (hPA ▸ hPAnd)
        have htch : t.IsChain G.Adj := (List.isChain_cons.mp (hPA ▸ hPAch)).2
        have haAc : a ∈ A_of c := (hPAmem a).mp (hPA ▸ List.mem_cons_self)
        refine ⟨a :: (PK ++ t), List.cons_ne_nil _ _, ?_, ?_, fun v => ?_, haAc, ?_⟩
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨hPKnd, hnd_a.2, fun u hu v hv huv =>
            Finset.disjoint_left.mp hAB_disj (hAc_sub ((hPAmem v).mp (hPA ▸ List.mem_cons_of_mem _ hv)))
              (hK_subB c (huv ▸ (hPKmem u).mp hu))⟩⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hAB_disj (hAc_sub haAc) (hK_subB c ((hPKmem a).mp h1))
          · exact hnd_a.1 h2
        · refine ak3_isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hPKne _) ?_
            (isChain_append_adj_of hPKch htch fun _ _ =>
              (hAK_complete c _ ((hPAmem _).mp (hPA ▸ List.mem_cons_of_mem _ (List.head_mem htne))) _
                ((hPKmem _).mp (List.getLast_mem hPKne))).symm)
          rw [List.head_append_of_ne_nil hPKne]; exact hAK_complete c a haAc _ ((hPKmem _).mp (List.head_mem hPKne))
        · constructor
          · intro hv; rcases List.mem_cons.mp hv with rfl | hv'
            · exact Or.inl haAc
            · rcases List.mem_append.mp hv' with h1 | h2
              · exact Or.inr ((hPKmem v).mp h1)
              · exact Or.inl ((hPAmem v).mp (hPA ▸ List.mem_cons_of_mem _ h2))
          · rintro (hA' | hK')
            · rcases List.mem_cons.mp (hPA ▸ (hPAmem v).mpr hA') with rfl | h2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((hPKmem v).mpr hK'))
        · rw [List.getLast_cons (List.append_ne_nil_of_left_ne_nil hPKne _), List.getLast_append_of_ne_nil _ htne]
          exact (hPAmem _).mp (hPA ▸ List.mem_cons_of_mem _ (List.getLast_mem htne))
    · obtain ⟨L₁, hL1nd, hL1ch, hL1mem⟩ := chain_of_clique S₁ hclq1
      obtain ⟨L₂, hL2nd, hL2ch, hL2mem⟩ := chain_of_clique S₂ hclq2
      have hL1ne : L₁ ≠ [] := by obtain ⟨u, hu⟩ := hS1ne; intro h0; exact List.not_mem_nil (h0 ▸ (hL1mem u).mpr hu)
      have hL2ne : L₂ ≠ [] := by obtain ⟨u, hu⟩ := hS2ne; intro h0; exact List.not_mem_nil (h0 ▸ (hL2mem u).mpr hu)
      have hS1Ac : S₁ ⊆ A_of c := hunionS ▸ Finset.subset_union_left
      have hS2Ac : S₂ ⊆ A_of c := hunionS ▸ Finset.subset_union_right
      refine ⟨L₁ ++ PK ++ L₂, List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hL1ne _) _,
        ak3_nodup_append_three hL1nd hPKnd hL2nd
          (fun u h1 h2 => Finset.disjoint_left.mp hAB_disj (hAc_sub (hS1Ac ((hL1mem u).mp h1))) (hK_subB c ((hPKmem u).mp h2)))
          (fun u h1 h2 => Finset.disjoint_left.mp hdisjS ((hL1mem u).mp h1) ((hL2mem u).mp h2))
          (fun u h1 h2 => Finset.disjoint_left.mp hAB_disj (hAc_sub (hS2Ac ((hL2mem u).mp h2))) (hK_subB c ((hPKmem u).mp h1))),
        isChain_append_adj_of (isChain_append_adj_of hL1ch hPKch fun _ _ =>
          hAK_complete c _ (hS1Ac ((hL1mem _).mp (List.getLast_mem hL1ne))) _ ((hPKmem _).mp (List.head_mem hPKne)))
          hL2ch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ hPKne]
            exact (hAK_complete c _ (hS2Ac ((hL2mem _).mp (List.head_mem hL2ne))) _ ((hPKmem _).mp (List.getLast_mem hPKne))).symm),
        fun v => by
          rw [List.mem_append, List.mem_append, hL1mem, hPKmem, hL2mem, ← hunionS, Finset.mem_union]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h),
        by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hL1ne _), List.head_append_of_ne_nil hL1ne]; exact hS1Ac ((hL1mem _).mp (List.head_mem hL1ne)),
        by rw [List.getLast_append_of_ne_nil _ hL2ne]; exact hS2Ac ((hL2mem _).mp (List.getLast_mem hL2ne))⟩
  have hchain_C2 : ∃ M : List α, M.Nodup ∧ M.IsChain G.Adj ∧
      (∀ v, v ∈ M ↔ ∃ c ∈ C2, v ∈ A_of c ∨ v ∈ K_of c) ∧
      (∀ hM : M ≠ [], (∃ c ∈ C2, M.head hM ∈ A_of c) ∧ (∃ c ∈ C2, M.getLast hM ∈ A_of c)) := by
    have haux : ∀ S : Finset GB.ConnectedComponent, S ⊆ C2 →
        ∃ M : List α, M.Nodup ∧ M.IsChain G.Adj ∧
          (∀ v, v ∈ M ↔ ∃ c ∈ S, v ∈ A_of c ∨ v ∈ K_of c) ∧
          (∀ hM : M ≠ [], (∃ c ∈ S, M.head hM ∈ A_of c) ∧ (∃ c ∈ S, M.getLast hM ∈ A_of c)) := by
      intro S hSC2
      induction S using Finset.induction_on with
      | empty => exact ⟨[], List.nodup_nil, List.isChain_nil, by simp, fun h => (h rfl).elim⟩
      | @insert c S' hcS' ih =>
        have hS'C2 : S' ⊆ C2 := Finset.Subset.trans (Finset.subset_insert c S') hSC2
        obtain ⟨M', hM'nd, hM'ch, hM'mem, hM'end⟩ := ih hS'C2
        obtain ⟨Bc, hBcne, hBcnd, hBcch, hBcmem, hBch, hBcl⟩ := hblock2 c (hSC2 (Finset.mem_insert_self c S'))
        by_cases hM'empty : M' = []
        · subst hM'empty
          refine ⟨Bc, hBcnd, hBcch, fun v => ?_, fun _ => ⟨⟨c, Finset.mem_insert_self c S', hBch⟩, ⟨c, Finset.mem_insert_self c S', hBcl⟩⟩⟩
          rw [hBcmem]; constructor
          · intro h; exact ⟨c, Finset.mem_insert_self c S', h⟩
          · rintro ⟨c', hc', hv⟩
            rcases Finset.mem_insert.mp hc' with rfl | hc'S'
            · exact hv
            · exact (List.not_mem_nil ((hM'mem v).mpr ⟨c', hc'S', hv⟩)).elim
        · obtain ⟨⟨c_hd, hc_hd_S', hM'hd⟩, ⟨c_tl, hc_tl_S', hM'tl⟩⟩ := hM'end hM'empty
          have hne_hd : c ≠ c_hd := fun h => hcS' (h ▸ hc_hd_S')
          have hdisj_BM : ∀ u ∈ Bc, u ∉ M' := fun u huB huM => by
            obtain ⟨c', hc'S', huc'⟩ := (hM'mem u).mp huM
            have hne : c ≠ c' := fun h => hcS' (h ▸ hc'S')
            rcases (hBcmem u).mp huB with h1 | h1 <;> rcases huc' with h2 | h2
            · exact Finset.disjoint_left.mp (hA_disj c c' hne) h1 h2
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c h1) (hK_subB c' h2)
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c' h2) (hK_subB c h1)
            · exact Finset.disjoint_left.mp (hK_disj c c' hne) h1 h2
          refine ⟨Bc ++ M', List.nodup_append.mpr ⟨hBcnd, hM'nd, fun u hu v hv huv => hdisj_BM u hu (huv ▸ hv)⟩,
            isChain_append_adj_of hBcch hM'ch (fun _ _ =>
              hA_complete_compl c _ hBcl _ (hA_sub c_hd hM'hd)
                (fun hm => Finset.disjoint_left.mp (hA_disj c c_hd hne_hd) hm hM'hd)),
            fun v => by
              rw [List.mem_append, hBcmem, hM'mem]; constructor
              · rintro (h | ⟨c', hc', h⟩)
                · exact ⟨c, Finset.mem_insert_self c S', h⟩
                · exact ⟨c', Finset.mem_insert_of_mem hc', h⟩
              · rintro ⟨c', hc', h⟩
                rcases Finset.mem_insert.mp hc' with rfl | hc'S'
                · exact Or.inl h
                · exact Or.inr ⟨c', hc'S', h⟩,
            fun _ => ⟨⟨c, Finset.mem_insert_self c S', by rw [List.head_append_of_ne_nil hBcne]; exact hBch⟩,
              ⟨c_tl, Finset.mem_insert_of_mem hc_tl_S', by rw [List.getLast_append_of_ne_nil _ hM'empty]; exact hM'tl⟩⟩⟩
    exact haux C2 Finset.Subset.rfl
  obtain ⟨M, hMnd, hMch, hMmem, hMend⟩ := hchain_C2
  have hC12_part : ∀ c : GB.ConnectedComponent, c ∈ C1 ∨ c ∈ C2 := fun c => by
    have hpos : 1 ≤ (A_of c).card := Finset.card_pos.mpr (hA_ne c)
    by_cases h1 : (A_of c).card = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hC12_disj : ∀ c, c ∈ C1 → c ∉ C2 := fun c h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hD_part : ∀ v, v ∈ D ↔ v ∈ A₀ ∨ (∃ c ∈ C2, v ∈ A_of c ∨ v ∈ K_of c) ∨ (∃ c ∈ C1, v ∈ A_of c ∨ v ∈ K_of c) := by
    intro v; constructor
    · intro hvD
      by_cases hvA : v ∈ A
      · by_cases hex : ∃ c, v ∈ A_of c
        · obtain ⟨c, hc⟩ := hex
          rcases hC12_part c with h1 | h2
          · exact Or.inr (Or.inr ⟨c, h1, Or.inl hc⟩)
          · exact Or.inr (Or.inl ⟨c, h2, Or.inl hc⟩)
        · push Not at hex; exact Or.inl (Finset.mem_filter.mpr ⟨hvA, hex⟩)
      · have hvB : v ∈ B := (Finset.mem_union.mp (hAB_union.symm ▸ hvD)).resolve_left hvA
        let c := GB.connectedComponentMk ⟨v, hvB⟩
        have hvK : v ∈ K_of c := by rw [hK_def c]; exact Finset.mem_filter.mpr ⟨hvB, hvB, rfl⟩
        rcases hC12_part c with h1 | h2
        · exact Or.inr (Or.inr ⟨c, h1, Or.inr hvK⟩)
        · exact Or.inr (Or.inl ⟨c, h2, Or.inr hvK⟩)
    · rintro (h0 | ⟨c, _, h | h⟩ | ⟨c, _, h | h⟩)
      · exact hAD (hA₀A h0)
      · exact hAD (hA_sub c h)
      · exact hBD (hK_subB c h)
      · exact hAD (hA_sub c h)
      · exact hBD (hK_subB c h)
  have h1block : ∀ c ∈ C1, ∃ (a_c : α) (PK : List α) (hPK : PK ≠ []),
      A_of c = {a_c} ∧ PK.Nodup ∧ PK.IsChain G.Adj ∧ (∀ v, v ∈ PK ↔ v ∈ K_of c) ∧
      (a_c :: PK).Nodup ∧ (a_c :: PK).IsChain G.Adj ∧ (∀ v, v ∈ a_c :: PK ↔ v ∈ A_of c ∨ v ∈ K_of c) := by
    intro c hc
    obtain ⟨a_c, ha_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hc).2
    obtain ⟨PK, hPKnd, hPKch, hPKmem⟩ := chain_of_clique (K_of c) (hK_clq c)
    have hPKne : PK ≠ [] := by obtain ⟨b, hb⟩ := hK_ne c; intro h0; exact List.not_mem_nil (h0 ▸ (hPKmem b).mpr hb)
    have haAc : a_c ∈ A_of c := ha_eq.symm ▸ Finset.mem_singleton_self a_c
    refine ⟨a_c, PK, hPKne, ha_eq, hPKnd, hPKch, hPKmem,
      List.nodup_cons.mpr ⟨fun hm => Finset.disjoint_left.mp hAB_disj (hA_sub c haAc) (hK_subB c ((hPKmem a_c).mp hm)), hPKnd⟩,
      ak3_isChain_cons_of_head hPKne (hAK_complete c a_c haAc _ ((hPKmem _).mp (List.head_mem hPKne))) hPKch,
      fun v => by rw [List.mem_cons, hPKmem, ha_eq, Finset.mem_singleton]⟩
  have hA₀_disj_AK : ∀ c u, u ∈ A₀ → u ∉ A_of c ∧ u ∉ K_of c := fun c u hu =>
    ⟨(Finset.mem_filter.mp hu).2 c, fun hm => Finset.disjoint_left.mp hAB_disj (hA₀A hu) (hK_subB c hm)⟩
  have hC1_cases : C1.card = 0 ∨ C1.card = 1 ∨ C1.card = 2 := by omega
  rcases hC1_cases with hC1_0 | hC1_1 | hC1_2
  · have hC1e : C1 = ∅ := Finset.card_eq_zero.mp hC1_0
    have hMne : M ≠ [] := by
      obtain ⟨b₀, hb₀B⟩ := hBne
      let c₀ := GB.connectedComponentMk ⟨b₀, hb₀B⟩
      have hc₀2 : c₀ ∈ C2 := (hC12_part c₀).resolve_left (by simp [hC1e])
      intro h0; exact List.not_mem_nil (h0 ▸ (hMmem b₀).mpr ⟨c₀, hc₀2, Or.inr (by rw [hK_def c₀]; exact Finset.mem_filter.mpr ⟨hb₀B, hb₀B, rfl⟩)⟩)
    obtain ⟨⟨c_hd, _, hMhd⟩, ⟨c_tl, _, hMtl⟩⟩ := hMend hMne
    refine Or.inl ⟨P01 ++ M ++ P02, List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hMne) _, x, hxX,
      ak3_nodup_append_three hP01nd hMnd hP02nd
        (fun u h1 h2 => by obtain ⟨c, _, hc⟩ := (hMmem u).mp h2; rcases hc with hc | hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl h1))).1 hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl h1))).2 hc)
        hP0_disj
        (fun u h1 h2 => by obtain ⟨c, _, hc⟩ := (hMmem u).mp h1; rcases hc with hc | hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr h2))).1 hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr h2))).2 hc),
      isChain_append_adj_of (isChain_append_adj_of hP01ch hMch (fun h1 _ =>
        hA₀_adj_A _ ((hP0_mem _).mp (Or.inl (List.getLast_mem h1))) c_hd _ hMhd)) hP02ch (fun _ h2 => by
        rw [List.getLast_append_of_ne_nil _ hMne]
        exact (hA₀_adj_A _ ((hP0_mem _).mp (Or.inr (List.head_mem h2))) c_tl _ hMtl).symm),
      fun v => by
        rw [List.mem_append, List.mem_append, hMmem, hD_part, ← hP0_mem]; simp only [hC1e, Finset.notMem_empty, false_and, exists_false, or_false]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h),
      ?_⟩
    by_cases hP01ne : P01 = []
    · have hne_all : P01 ++ M ++ P02 ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hMne) _
      have heq : (P01 ++ M ++ P02).head hne_all = M.head hMne := by simp [hP01ne, List.head_append_of_ne_nil hMne]
      rw [heq]; exact hA_adj _ (hA_sub c_hd hMhd)
    · have hne_all : P01 ++ M ++ P02 ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_right_ne_nil _ hMne) _
      have heq : (P01 ++ M ++ P02).head hne_all = P01.head hP01ne := by
        rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP01ne _), List.head_append_of_ne_nil hP01ne]
      rw [heq]; exact hA_adj _ (hA₀A ((hP0_mem _).mp (Or.inl (List.head_mem hP01ne))))
  · obtain ⟨c₁, hc1_eq⟩ := Finset.card_eq_one.mp hC1_1
    have hc1_in : c₁ ∈ C1 := hc1_eq.symm ▸ Finset.mem_singleton_self c₁
    obtain ⟨a₁, PK₁, _, ha1_eq, _, _, _, hB1nd, hB1ch, hB1mem⟩ := h1block c₁ hc1_in
    let B₁ := a₁ :: PK₁
    have hB1ne : B₁ ≠ [] := List.cons_ne_nil _ _
    have ha1_Ac1 : a₁ ∈ A_of c₁ := ha1_eq.symm ▸ Finset.mem_singleton_self a₁
    have hMne : M ≠ [] := by
      obtain ⟨c₂, hc2ne⟩ : ∃ c₂ : GB.ConnectedComponent, c₂ ≠ c₁ := by
        obtain ⟨ca, cb, hne⟩ := hr2
        by_cases h1 : ca = c₁
        · exact ⟨cb, h1 ▸ hne.symm⟩
        · exact ⟨ca, h1⟩
      have hc2_in : c₂ ∈ C2 := (hC12_part c₂).resolve_left (by rw [hc1_eq, Finset.mem_singleton]; exact hc2ne)
      obtain ⟨b₂, hb₂⟩ := hK_ne c₂
      intro h0; exact List.not_mem_nil (h0 ▸ (hMmem b₂).mpr ⟨c₂, hc2_in, Or.inr hb₂⟩)
    obtain ⟨⟨c_hd, _, hMhd⟩, ⟨c_tl, hc_tl2, hMtl⟩⟩ := hMend hMne
    have hc_tl_ne : c_tl ≠ c₁ := fun h => hC12_disj c₁ hc1_in (h ▸ hc_tl2)
    have hP02B1_nd : (P02 ++ B₁).Nodup := List.nodup_append.mpr ⟨hP02nd, hB1nd, fun u hu v hv huv => by
      subst huv; rcases (hB1mem u).mp hv with h | h
      · exact (hA₀_disj_AK c₁ u ((hP0_mem u).mp (Or.inr hu))).1 h
      · exact (hA₀_disj_AK c₁ u ((hP0_mem u).mp (Or.inr hu))).2 h⟩
    have hP02B1_ch : (P02 ++ B₁).IsChain G.Adj := isChain_append_adj_of hP02ch hB1ch (fun h2 _ =>
      hA₀_adj_A _ ((hP0_mem _).mp (Or.inr (List.getLast_mem h2))) c₁ a₁ ha1_Ac1)
    refine Or.inl ⟨P01 ++ M ++ (P02 ++ B₁), List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hB1ne), x, hxX,
      ak3_nodup_append_three hP01nd hMnd hP02B1_nd
        (fun u h1 h2 => by obtain ⟨c, _, hc⟩ := (hMmem u).mp h2; rcases hc with hc | hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl h1))).1 hc; exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl h1))).2 hc)
        (fun u h1 h2 => by
          rcases List.mem_append.mp h2 with h2' | h2'
          · exact hP0_disj u h1 h2'
          · rcases (hB1mem u).mp h2' with h | h
            · exact (hA₀_disj_AK c₁ u ((hP0_mem u).mp (Or.inl h1))).1 h
            · exact (hA₀_disj_AK c₁ u ((hP0_mem u).mp (Or.inl h1))).2 h)
        (fun u h1 h2 => by
          obtain ⟨c, hc2, hc⟩ := (hMmem u).mp h1
          have hne : c ≠ c₁ := fun h => hC12_disj c₁ hc1_in (h ▸ hc2)
          rcases List.mem_append.mp h2 with h2' | h2'
          · rcases hc with hc | hc
            · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr h2'))).1 hc
            · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr h2'))).2 hc
          · rcases hc with hc | hc <;> rcases (hB1mem u).mp h2' with hb | hb
            · exact Finset.disjoint_left.mp (hA_disj c c₁ hne) hc hb
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c hc) (hK_subB c₁ hb)
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₁ hb) (hK_subB c hc)
            · exact Finset.disjoint_left.mp (hK_disj c c₁ hne) hc hb),
      isChain_append_adj_of (isChain_append_adj_of hP01ch hMch (fun h1 _ =>
        hA₀_adj_A _ ((hP0_mem _).mp (Or.inl (List.getLast_mem h1))) c_hd _ hMhd)) hP02B1_ch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hMne]
          by_cases hP02e : P02 = []
          · have hh : (P02 ++ B₁).head (List.append_ne_nil_of_right_ne_nil _ hB1ne) = a₁ := by simp [hP02e, B₁]
            rw [hh]; exact hA_complete_compl c_tl _ hMtl a₁ (hA_sub c₁ ha1_Ac1)
              (fun hm => Finset.disjoint_left.mp (hA_disj c_tl c₁ hc_tl_ne) hm ha1_Ac1)
          · rw [List.head_append_of_ne_nil hP02e]
            exact (hA₀_adj_A _ ((hP0_mem _).mp (Or.inr (List.head_mem hP02e))) c_tl _ hMtl).symm),
      fun v => by
        rw [List.mem_append, List.mem_append, List.mem_append, hMmem, hB1mem, hD_part, ← hP0_mem]
        simp only [hc1_eq, Finset.mem_singleton, exists_eq_left]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h),
      ?_⟩
    by_cases hP01ne : P01 = []
    · have hne_all : P01 ++ M ++ (P02 ++ B₁) ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hB1ne)
      have heq : (P01 ++ M ++ (P02 ++ B₁)).head hne_all = M.head hMne := by simp [hP01ne, List.head_append_of_ne_nil hMne]
      rw [heq]; exact hA_adj _ (hA_sub c_hd hMhd)
    · have hne_all : P01 ++ M ++ (P02 ++ B₁) ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hB1ne)
      have heq : (P01 ++ M ++ (P02 ++ B₁)).head hne_all = P01.head hP01ne := by
        rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP01ne _), List.head_append_of_ne_nil hP01ne]
      rw [heq]; exact hA_adj _ (hA₀A ((hP0_mem _).mp (Or.inl (List.head_mem hP01ne))))
  · obtain ⟨c₁, c₂, h12, hc12_eq⟩ := Finset.card_eq_two.mp hC1_2
    have hc1_in : c₁ ∈ C1 := hc12_eq.symm ▸ Finset.mem_insert_self c₁ {c₂}
    have hc2_in : c₂ ∈ C1 := hc12_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
    obtain ⟨a₁, _, _, ha1_eq, _, _, _, _, _, _⟩ := h1block c₁ hc1_in
    obtain ⟨a₂, PK₂, _, ha2_eq, _, _, _, hB2nd, hB2ch, hB2mem⟩ := h1block c₂ hc2_in
    have ha1_Ac1 : a₁ ∈ A_of c₁ := ha1_eq.symm ▸ Finset.mem_singleton_self a₁
    have ha2_Ac2 : a₂ ∈ A_of c₂ := ha2_eq.symm ▸ Finset.mem_singleton_self a₂
    let B₂ := a₂ :: PK₂
    have hB2ne : B₂ ≠ [] := List.cons_ne_nil _ _
    obtain ⟨x₂, hx2er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxX, hXD_card]; omega : 0 < (X_D.erase x).card)
    obtain ⟨hx2ne, hx2X⟩ := Finset.mem_erase.mp hx2er
    obtain ⟨b₁, hb1, hx2b1⟩ := h1attach_all_X c₁ (Finset.mem_filter.mp hc1_in).2 x₂ hx2X hx2ne
    obtain ⟨PK₁, hPK1ne, hPK1nd, hPK1ch, hPK1mem, hPK1h⟩ := ak3_clique_ham_start (hK_clq c₁) hb1
    let MB2 := M ++ B₂
    have hMB2ne : MB2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hB2ne
    have hMB2_nd : MB2.Nodup := List.nodup_append.mpr ⟨hMnd, hB2nd, fun u hu v hv huv => by
      subst huv; obtain ⟨c, hc2, hc⟩ := (hMmem u).mp hu
      have hne : c ≠ c₂ := fun h => hC12_disj c₂ hc2_in (h ▸ hc2)
      rcases hc with hc | hc <;> rcases (hB2mem u).mp hv with hb | hb
      · exact Finset.disjoint_left.mp (hA_disj c c₂ hne) hc hb
      · exact Finset.disjoint_left.mp hAB_disj (hA_sub c hc) (hK_subB c₂ hb)
      · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₂ hb) (hK_subB c hc)
      · exact Finset.disjoint_left.mp (hK_disj c c₂ hne) hc hb⟩
    have hMB2_ch : MB2.IsChain G.Adj := isChain_append_adj_of hMch hB2ch (fun hMne _ => by
      obtain ⟨_, ⟨c_tl, hc_tl2, hMtl⟩⟩ := hMend hMne
      have hne : c_tl ≠ c₂ := fun h => hC12_disj c₂ hc2_in (h ▸ hc_tl2)
      exact hA_complete_compl c_tl _ hMtl a₂ (hA_sub c₂ ha2_Ac2)
        (fun hm => Finset.disjoint_left.mp (hA_disj c_tl c₂ hne) hm ha2_Ac2))
    have hMB2_hd : ∃ c', c' ≠ c₁ ∧ MB2.head hMB2ne ∈ A_of c' := by
      by_cases hMe : M = []
      · refine ⟨c₂, h12.symm, ?_⟩; have : MB2.head hMB2ne = a₂ := by simp [MB2, hMe, B₂]
        rw [this]; exact ha2_Ac2
      · obtain ⟨⟨c_hd, hc_hd2, hMhd⟩, _⟩ := hMend hMe
        refine ⟨c_hd, fun h => hC12_disj c₁ hc1_in (h ▸ hc_hd2), ?_⟩
        rw [List.head_append_of_ne_nil hMe]; exact hMhd
    let P02M := P02 ++ MB2
    have hP02Mne : P02M ≠ [] := List.append_ne_nil_of_right_ne_nil _ hMB2ne
    have hP02M_nd : P02M.Nodup := List.nodup_append.mpr ⟨hP02nd, hMB2_nd, fun u hu v hv huv => by
      subst huv; rcases List.mem_append.mp hv with hvM | hvB2
      · obtain ⟨c, _, hc⟩ := (hMmem u).mp hvM
        rcases hc with hc | hc
        · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr hu))).1 hc
        · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inr hu))).2 hc
      · rcases (hB2mem u).mp hvB2 with hb | hb
        · exact (hA₀_disj_AK c₂ u ((hP0_mem u).mp (Or.inr hu))).1 hb
        · exact (hA₀_disj_AK c₂ u ((hP0_mem u).mp (Or.inr hu))).2 hb⟩
    have hP02M_ch : P02M.IsChain G.Adj := isChain_append_adj_of hP02ch hMB2_ch (fun h2 _ => by
      obtain ⟨c', _, hhd⟩ := hMB2_hd
      exact hA₀_adj_A _ ((hP0_mem _).mp (Or.inr (List.getLast_mem h2))) c' _ hhd)
    let Q₂ := (P01 ++ [a₁]) ++ P02M
    have hQ2ne : Q₂ ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP02Mne
    have hQ2_nd : Q₂.Nodup := List.nodup_append.mpr ⟨
      List.nodup_append.mpr ⟨hP01nd, List.nodup_singleton a₁, fun u hu v hv huv => by
        subst huv; rw [List.mem_singleton.mp hv] at hu
        exact (hA₀_disj_AK c₁ a₁ ((hP0_mem a₁).mp (Or.inl hu))).1 ha1_Ac1⟩,
      hP02M_nd, fun u hu v hv huv => by
        subst huv
        rcases List.mem_append.mp hu with hu1 | hua1 <;> rcases List.mem_append.mp hv with hv2 | hvMB
        · exact hP0_disj u hu1 hv2
        · rcases List.mem_append.mp hvMB with hvM | hvB2
          · obtain ⟨c, _, hc⟩ := (hMmem u).mp hvM; rcases hc with hc | hc
            · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl hu1))).1 hc
            · exact (hA₀_disj_AK c u ((hP0_mem u).mp (Or.inl hu1))).2 hc
          · rcases (hB2mem u).mp hvB2 with hb | hb
            · exact (hA₀_disj_AK c₂ u ((hP0_mem u).mp (Or.inl hu1))).1 hb
            · exact (hA₀_disj_AK c₂ u ((hP0_mem u).mp (Or.inl hu1))).2 hb
        · rw [List.mem_singleton.mp hua1] at hv2
          exact (hA₀_disj_AK c₁ a₁ ((hP0_mem a₁).mp (Or.inr hv2))).1 ha1_Ac1
        · rw [List.mem_singleton.mp hua1] at hvMB
          rcases List.mem_append.mp hvMB with hvM | hvB2
          · obtain ⟨c, hc2, hc⟩ := (hMmem a₁).mp hvM
            have hne : c₁ ≠ c := fun h => hC12_disj c₁ hc1_in (h ▸ hc2)
            rcases hc with hc | hc
            · exact Finset.disjoint_left.mp (hA_disj c₁ c hne) ha1_Ac1 hc
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₁ ha1_Ac1) (hK_subB c hc)
          · rcases (hB2mem a₁).mp hvB2 with hb | hb
            · exact Finset.disjoint_left.mp (hA_disj c₁ c₂ h12) ha1_Ac1 hb
            · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₁ ha1_Ac1) (hK_subB c₂ hb)⟩
    have hQ2_ch : Q₂.IsChain G.Adj := isChain_append_adj_of
      (isChain_append_adj_of hP01ch (List.isChain_singleton a₁) (fun h1 _ =>
        hA₀_adj_A _ ((hP0_mem _).mp (Or.inl (List.getLast_mem h1))) c₁ a₁ ha1_Ac1))
      hP02M_ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        by_cases hP02e : P02 = []
        · have hh : P02M.head hP02Mne = MB2.head hMB2ne := by simp [P02M, hP02e]
          rw [hh]; obtain ⟨c', hne', hhd⟩ := hMB2_hd
          exact hA_complete_compl c₁ a₁ ha1_Ac1 _ (hA_sub c' hhd)
            (fun hm => Finset.disjoint_left.mp (hA_disj c₁ c' hne'.symm) hm hhd)
        · rw [show P02M.head hP02Mne = P02.head hP02e by simp [P02M, List.head_append_of_ne_nil hP02e]]
          exact (hA₀_adj_A _ ((hP0_mem _).mp (Or.inr (List.head_mem hP02e))) c₁ a₁ ha1_Ac1).symm)
    refine Or.inr ⟨PK₁, Q₂, hPK1ne, hQ2ne, x₂, x, hx2X, hxX, hx2ne, hPK1nd, hQ2_nd, hPK1ch, hQ2_ch,
      fun v hv1 hv2 => ?_, fun v => ?_, hPK1h.symm ▸ hx2b1, ?_⟩
    · have hvK1 : v ∈ K_of c₁ := (hPK1mem v).mp hv1
      have hvB : v ∈ B := hK_subB c₁ hvK1
      simp only [Q₂, P02M, MB2, List.mem_append, List.mem_singleton] at hv2
      rcases hv2 with (h | rfl) | (h | (h | h))
      · exact Finset.disjoint_left.mp hAB_disj (hA₀A ((hP0_mem v).mp (Or.inl h))) hvB
      · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₁ ha1_Ac1) hvB
      · exact Finset.disjoint_left.mp hAB_disj (hA₀A ((hP0_mem v).mp (Or.inr h))) hvB
      · obtain ⟨c, hc2, hc⟩ := (hMmem v).mp h
        have hne : c₁ ≠ c := fun h' => hC12_disj c₁ hc1_in (h' ▸ hc2)
        rcases hc with hc | hc
        · exact Finset.disjoint_left.mp hAB_disj (hA_sub c hc) hvB
        · exact Finset.disjoint_left.mp (hK_disj c₁ c hne) hvK1 hc
      · rcases (hB2mem v).mp h with hb | hb
        · exact Finset.disjoint_left.mp hAB_disj (hA_sub c₂ hb) hvB
        · exact Finset.disjoint_left.mp (hK_disj c₁ c₂ h12) hvK1 hb
    · simp only [Q₂, P02M, MB2, B₂, List.mem_append, List.mem_singleton, hPK1mem, hMmem, hB2mem]
      rw [hD_part, ← hP0_mem, hc12_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ha1_eq]
      constructor
      · rintro (hK1 | ((h1 | hA1) | (h2 | (hM | hB2))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr hK1)))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl (Or.inl hA1)))
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inl hM)
        · exact Or.inr (Or.inr (Or.inr hB2))
      · rintro ((h1 | h2) | (hM | ((hA1 | hK1) | hB2)))
        · exact Or.inr (Or.inl (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hM)))
        · exact Or.inr (Or.inl (Or.inr hA1))
        · exact Or.inl hK1
        · exact Or.inr (Or.inr (Or.inr (Or.inr hB2)))
    · by_cases hP01e : P01 = []
      · have hh : Q₂.head hQ2ne = a₁ := by simp [Q₂, hP01e]
        rw [hh]; exact hA_adj a₁ (hA_sub c₁ ha1_Ac1)
      · have hh : Q₂.head hQ2ne = P01.head hP01e := by
          rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP01e _), List.head_append_of_ne_nil hP01e]
        rw [hh]; exact hA_adj _ (hA₀A ((hP0_mem _).mp (Or.inl (List.head_mem hP01e))))

/-- **Shared `b(x, D) ≤ 2` Structure Theorem** (used in BOTH Subcase B1(b) `u = k + 1` AND
Subcase B2 `s = 3`): if `D` is a connected induced subgraph with `N_G(D) ⊆ X_D`, `|X_D| = k ≥ 4`,
every `x ∈ X_D` touches `D`, every cut `S ⊆ D ∪ X_D` separating a nonempty `A ⊆ D` has `|S| ≥ k`,
and every induced tree on `insert x T` (`x ∈ X_D, T ⊆ D`) satisfies `|T| ≤ 2`, then `D` admits
either a 1-path cover attached to `X_D` or a 2-path cover attached to two distinct vertices of `X_D`. -/
lemma ak3_b_le_two_path_cover {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    {D X_D : Finset α} (hDne : D.Nonempty) (hDconn : (G.induce (D : Set α)).Connected)
    (hXD_card : X_D.card = k) (hdisj : Disjoint D X_D)
    (hD_nbhd : ∀ d ∈ D, ∀ w, G.Adj d w → w ∈ D ∨ w ∈ X_D)
    (hsep_ge_k : ∀ A S : Finset α, A ⊆ D → A.Nonempty → S ⊆ D ∪ X_D → Disjoint A S →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ S) → k ≤ S.card)
    (hsee_D : ∀ x ∈ X_D, ∃ d ∈ D, G.Adj x d)
    (hb2 : ∀ x ∈ X_D, ∀ T : Finset α, T ⊆ D →
      (G.induce ((insert x T : Finset α) : Set α)).IsTree → T.card ≤ 2) :
    (∃ (Q : List α) (hQ : Q ≠ []) (x₁ : α), x₁ ∈ X_D ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧
      (∀ v, v ∈ Q ↔ v ∈ D) ∧ G.Adj x₁ (Q.head hQ)) ∨
    (∃ (Q₁ Q₂ : List α) (h₁ : Q₁ ≠ []) (h₂ : Q₂ ≠ []) (x₁ x₂ : α),
      x₁ ∈ X_D ∧ x₂ ∈ X_D ∧ x₁ ≠ x₂ ∧ Q₁.Nodup ∧ Q₂.Nodup ∧
      Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ (∀ v, v ∈ Q₁ → v ∉ Q₂) ∧
      (∀ v, (v ∈ Q₁ ∨ v ∈ Q₂) ↔ v ∈ D) ∧ G.Adj x₁ (Q₁.head h₁) ∧ G.Adj x₂ (Q₂.head h₂)) := by
  classical
  obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X_D.card)
  let A : Finset α := D.filter (fun v => G.Adj x v)
  let B : Finset α := D \ A
  have hAD : A ⊆ D := Finset.filter_subset _ _
  have hBD : B ⊆ D := Finset.sdiff_subset
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = D := Finset.union_sdiff_of_subset hAD
  have hAne : A.Nonempty := by
    obtain ⟨d, hdD, hxd⟩ := hsee_D x hxX
    exact ⟨d, Finset.mem_filter.mpr ⟨hdD, hxd⟩⟩
  have hA_adj : ∀ a ∈ A, G.Adj x a := fun a ha => (Finset.mem_filter.mp ha).2
  have hB_notAdj : ∀ b ∈ B, ¬ G.Adj x b := fun b hb hxb =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hxb⟩)
  have hαA : ∀ I : Finset α, I ⊆ A → G.IsIndepSet (I : Set α) → I.card ≤ 2 := fun I hIA hIind =>
    hb2 x hxX I (Finset.Subset.trans hIA hAD)
      (isTree_induce_star x I (fun a ha => hA_adj a (hIA ha)) hIind)
  have hno_P4 : ∀ {a b c : α}, a ∈ D → b ∈ D → c ∈ D →
      G.Adj x a → G.Adj a b → G.Adj b c → ¬ G.Adj x b → ¬ G.Adj x c → ¬ G.Adj a c → False := by
    intro a b c haD hbD hcD hxa hab hbc hnxb hnxc hnac
    have hne_xb : x ≠ b := fun h => Finset.disjoint_left.mp hdisj hbD (h ▸ hxX)
    have hne_ac : a ≠ c := fun h => hnxc (h ▸ hxa)
    have hT : (G.induce ((insert x ({a, b, c} : Finset α) : Finset α) : Set α)).IsTree :=
      ak3_isTree_P4 hxa hab hbc hne_xb hne_ac hnxb hnxc hnac
    have hab_ne : a ≠ b := hab.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hcard : ({a, b, c} : Finset α).card = 3 := by simp [hab_ne, hne_ac, hbc_ne]
    have hle := hb2 x hxX {a, b, c} (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption) hT
    omega
  have hno_P4_mid : ∀ {b a a' : α}, b ∈ D → a ∈ D → a' ∈ D →
      G.Adj b a → G.Adj a x → G.Adj x a' → ¬ G.Adj b x → ¬ G.Adj b a' → ¬ G.Adj a a' → False := by
    intro b a a' hbD haD ha'D hba hax hxa' hnbx hnba' hnaa'
    have hne_bx : b ≠ x := fun h => Finset.disjoint_left.mp hdisj hbD (h ▸ hxX)
    have haa'_ne : a ≠ a' := fun h => hnba' (h ▸ hba)
    have hT1 : (G.induce (({b, a, x, a'} : Finset α) : Set α)).IsTree :=
      ak3_isTree_P4 hba hax hxa' hne_bx haa'_ne hnbx hnba' hnaa'
    have heq : ({b, a, x, a'} : Finset α) = insert x ({b, a, a'} : Finset α) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [heq] at hT1
    have hba_ne : b ≠ a := hba.ne
    have hba'_ne : b ≠ a' := fun h => hnbx (h ▸ hxa'.symm)
    have hcard : ({b, a, a'} : Finset α).card = 3 := by simp [hba_ne, hba'_ne, haa'_ne]
    have hle := hb2 x hxX {b, a, a'} (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption) hT1
    omega
  have hno_K13 : ∀ {a b c : α}, a ∈ D → b ∈ D → c ∈ D →
      G.Adj a x → G.Adj a b → G.Adj a c → b ≠ c → ¬ G.Adj x b → ¬ G.Adj x c → ¬ G.Adj b c → False := by
    intro a b c haD hbD hcD hax hab hac hbc hnxb hnxc hnbc
    have hInd3 : G.IsIndepSet (({x, b, c} : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact huv rfl
        | exact hnxb hadj | exact hnxb hadj.symm
        | exact hnxc hadj | exact hnxc hadj.symm
        | exact hnbc hadj | exact hnbc hadj.symm
    have hT1 : (G.induce ((insert a ({x, b, c} : Finset α) : Finset α) : Set α)).IsTree :=
      isTree_induce_star a {x, b, c} (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption) hInd3
    have heq : insert a ({x, b, c} : Finset α) = insert x ({a, b, c} : Finset α) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [heq] at hT1
    have hab_ne : a ≠ b := hab.ne
    have hac_ne : a ≠ c := hac.ne
    have hcard : ({a, b, c} : Finset α).card = 3 := by simp [hab_ne, hac_ne, hbc]
    have hle := hb2 x hxX {a, b, c} (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption) hT1
    omega
  by_cases hBne : B.Nonempty
  swap
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
    have hAD_eq : A = D := by rw [← hAB_union, hBe, Finset.union_empty]
    obtain ⟨Q, hQnd, hQch, hQmem⟩ := alpha_le_two_connected_chain D hDconn
      (fun I hID hIind => hαA I (hAD_eq ▸ hID) hIind)
    have hQne : Q ≠ [] := by
      obtain ⟨d, hdD⟩ := hDne; intro h0; exact List.not_mem_nil (h0 ▸ (hQmem d).mpr hdD)
    exact Or.inl ⟨Q, hQne, x, hxX, hQnd, hQch, hQmem, hA_adj _ (hAD_eq ▸ (hQmem _).mp (List.head_mem hQne))⟩
  let GB := G.induce (B : Set α)
  have : Finite GB.ConnectedComponent := Finite.of_surjective GB.connectedComponentMk Quot.exists_rep
  let : Fintype GB.ConnectedComponent := Fintype.ofFinite _
  let K_of : GB.ConnectedComponent → Finset α := fun c =>
    B.filter (fun b => ∃ hb : b ∈ B, GB.connectedComponentMk ⟨b, hb⟩ = c)
  let A_of : GB.ConnectedComponent → Finset α := fun c =>
    A.filter (fun a => ∃ b ∈ K_of c, G.Adj a b)
  have hK_subB : ∀ c, K_of c ⊆ B := fun _ => Finset.filter_subset _ _
  have hK_ne : ∀ c, (K_of c).Nonempty := fun c => by
    obtain ⟨⟨b, hbB⟩, rfl⟩ := Quot.exists_rep c
    exact ⟨b, Finset.mem_filter.mpr ⟨hbB, hbB, rfl⟩⟩
  have hK_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (K_of c₁) (K_of c₂) := fun c₁ c₂ hne =>
    Finset.disjoint_left.mpr fun b hb1 hb2 =>
      hne ((Finset.mem_filter.mp hb1).2.2.symm.trans (Finset.mem_filter.mp hb2).2.2)
  have hK_no_cross : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ b₁ ∈ K_of c₁, ∀ b₂ ∈ K_of c₂, ¬ G.Adj b₁ b₂ := by
    intro c₁ c₂ hne b₁ hb1 b₂ hb2 hadj
    obtain ⟨hb1B, _, hc1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨hb2B, _, hc2⟩ := Finset.mem_filter.mp hb2
    have hadj' : GB.Adj ⟨b₁, hb1B⟩ ⟨b₂, hb2B⟩ := hadj
    exact hne (hc1.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj'.reachable).trans hc2))
  have hK_conn : ∀ c, (G.induce ((K_of c : Finset α) : Set α)).Connected := by
    intro c
    obtain ⟨b₀, hb₀⟩ := hK_ne c
    have : Nonempty ↥((K_of c : Finset α) : Set α) := ⟨⟨b₀, hb₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    obtain ⟨huB, _, huc⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvB, _, hvc⟩ := Finset.mem_filter.mp hv
    have hreach : GB.Reachable ⟨u, huB⟩ ⟨v, hvB⟩ := SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm)
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach
    have hWh' : W.head hWne = u := hWh
    have hWl' : W.getLast hWne = v := hWl
    have hW_in_K : ∀ w ∈ W, w ∈ K_of c := fun w hw => by
      have hwB : w ∈ B := hWsub w hw
      have hruw : GB.Reachable ⟨u, huB⟩ ⟨w, hwB⟩ :=
        CaseACore.ak3_reachable_induce_mem_of_chain (S := (B : Set α)) hWch hWsub (hWh' ▸ List.head_mem hWne) hw
      exact Finset.mem_filter.mpr ⟨hwB, hwB, (SimpleGraph.ConnectedComponent.sound hruw.symm).trans huc⟩
    exact CaseACore.ak3_reachable_induce_mem_of_chain (S := ((K_of c : Finset α) : Set α)) hWch hW_in_K
      (hWh' ▸ List.head_mem hWne) (hWl' ▸ List.getLast_mem hWne)
  have hA_ne : ∀ c, (A_of c).Nonempty := by
    intro c
    obtain ⟨b₀, hb₀⟩ := hK_ne c
    obtain ⟨a₀, ha₀A⟩ := hAne
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ :=
      exists_nodup_chain_in_set_bj (hDconn ⟨b₀, hBD (hK_subB c hb₀)⟩ ⟨a₀, hAD ha₀A⟩)
    have haux : ∀ (L : List α) (hL : L ≠ []), L.IsChain G.Adj → (∀ w ∈ L, w ∈ D) →
        L.head hL ∈ K_of c → L.getLast hL ∈ A → ∃ a ∈ A, ∃ b ∈ K_of c, G.Adj a b := by
      intro L; induction L with
      | nil => intro hL _ _ _ _; exact (hL rfl).elim
      | cons u t ih =>
        intro _ hLch hLD huK hlastA
        cases t with
        | nil => exact (Finset.disjoint_left.mp hAB_disj hlastA (hK_subB c huK)).elim
        | cons v s =>
          have ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hLch
          by_cases hvA : v ∈ A
          · exact ⟨v, hvA, u, huK, huv.symm⟩
          · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hLD v (List.mem_cons_of_mem _ List.mem_cons_self), hvA⟩
            have huB := hK_subB c huK
            have huvB : GB.Adj ⟨u, huB⟩ ⟨v, hvB⟩ := huv
            have hvK : v ∈ K_of c := Finset.mem_filter.mpr
              ⟨hvB, hvB, (SimpleGraph.ConnectedComponent.sound huvB.symm.reachable).trans (Finset.mem_filter.mp huK).2.2⟩
            exact ih (List.cons_ne_nil v s) hrest (fun w hw => hLD w (List.mem_cons_of_mem _ hw)) hvK hlastA
    obtain ⟨a, haA, b, hbK, hab⟩ := haux W hWne hWch hWsub (hWh.symm ▸ hb₀) (hWl.symm ▸ ha₀A)
    exact ⟨a, Finset.mem_filter.mpr ⟨haA, b, hbK, hab⟩⟩
  have hAK_complete : ∀ c, ∀ a ∈ A_of c, ∀ b ∈ K_of c, G.Adj a b := by
    intro c a haAc b hbK
    obtain ⟨haA, b₀, hb₀K, hab₀⟩ := Finset.mem_filter.mp haAc
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ :=
      exists_nodup_chain_in_set_bj ((hK_conn c) ⟨b₀, hb₀K⟩ ⟨b, hbK⟩)
    have haux : ∀ (L : List α) (hL : L ≠ []), L.IsChain G.Adj → (∀ w ∈ L, w ∈ K_of c) →
        G.Adj a (L.head hL) → G.Adj a (L.getLast hL) := by
      intro L; induction L with
      | nil => intro hL _ _ _; exact (hL rfl).elim
      | cons u t ih =>
        intro _ hLch hLK hau
        cases t with
        | nil => exact hau
        | cons v s =>
          have ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hLch
          have hav : G.Adj a v := by
            by_contra hnav
            have huK := hLK u List.mem_cons_self
            have hvK := hLK v (List.mem_cons_of_mem _ List.mem_cons_self)
            exact hno_P4 (hAD haA) (hBD (hK_subB c huK)) (hBD (hK_subB c hvK))
              (hA_adj a haA) hau huv (hB_notAdj u (hK_subB c huK)) (hB_notAdj v (hK_subB c hvK)) hnav
          exact ih (List.cons_ne_nil v s) hrest (fun w hw => hLK w (List.mem_cons_of_mem _ hw)) hav
    have hWl' : W.getLast hWne = b := hWl
    have hWh' : W.head hWne = b₀ := hWh
    exact hWl' ▸ haux W hWne hWch hWsub (hWh'.symm ▸ hab₀)
  have hK_clq : ∀ c, G.IsClique ((K_of c : Finset α) : Set α) := by
    intro c b₁ hb1 b₂ hb2 hne
    by_contra hnadj
    obtain ⟨a, haAc⟩ := hA_ne c
    have haA := (Finset.mem_filter.mp haAc).1
    exact hno_K13 (hAD haA) (hBD (hK_subB c hb1)) (hBD (hK_subB c hb2))
      (hA_adj a haA).symm (hAK_complete c a haAc b₁ hb1) (hAK_complete c a haAc b₂ hb2) hne
      (hB_notAdj b₁ (hK_subB c hb1)) (hB_notAdj b₂ (hK_subB c hb2)) hnadj
  have hA_complete_compl : ∀ c, ∀ a ∈ A_of c, ∀ a' ∈ A, a' ∉ A_of c → G.Adj a a' := by
    intro c a haAc a' ha'A ha'not
    by_contra hnaa'
    obtain ⟨b, hbK⟩ := hK_ne c
    have haA := (Finset.mem_filter.mp haAc).1
    have hba' : ¬ G.Adj b a' := fun h => ha'not (Finset.mem_filter.mpr ⟨ha'A, b, hbK, h.symm⟩)
    exact hno_P4_mid (hBD (hK_subB c hbK)) (hAD haA) (hAD ha'A)
      (hAK_complete c a haAc b hbK).symm (hA_adj a haA).symm (hA_adj a' ha'A)
      (fun h => hB_notAdj b (hK_subB c hbK) h.symm) hba' hnaa'
  have hA_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (A_of c₁) (A_of c₂) := fun c₁ c₂ hne =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      obtain ⟨b₁, hb1⟩ := hK_ne c₁
      obtain ⟨b₂, hb2⟩ := hK_ne c₂
      have haA := (Finset.mem_filter.mp ha1).1
      have hne12 : b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp (hK_disj c₁ c₂ hne) hb1 (h ▸ hb2)
      exact hno_K13 (hAD haA) (hBD (hK_subB c₁ hb1)) (hBD (hK_subB c₂ hb2))
        (hA_adj a haA).symm (hAK_complete c₁ a ha1 b₁ hb1) (hAK_complete c₂ a ha2 b₂ hb2) hne12
        (hB_notAdj b₁ (hK_subB c₁ hb1)) (hB_notAdj b₂ (hK_subB c₂ hb2)) (hK_no_cross c₁ c₂ hne b₁ hb1 b₂ hb2)
  by_cases hr1 : Fintype.card GB.ConnectedComponent = 1
  · obtain ⟨b₀, hb₀B⟩ := hBne
    let c₁ : GB.ConnectedComponent := GB.connectedComponentMk ⟨b₀, hb₀B⟩
    have hc_eq : ∀ c : GB.ConnectedComponent, c = c₁ := fun c => by
      have : Subsingleton GB.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim c c₁
    have hKB_eq : K_of c₁ = B := by
      ext b; simp only [K_of, Finset.mem_filter, and_iff_left_iff_imp]
      intro hbB; exact ⟨hbB, hc_eq _⟩
    exact ak3_b_le_two_r_eq_one hk4 hxX hAD hBD hAB_disj hAB_union hAne ⟨b₀, hb₀B⟩ hA_adj hB_notAdj
      hαA hD_nbhd hsep_ge_k (Finset.filter_subset _ _) (hA_ne c₁)
      (fun a haA ⟨b, hbB, hab⟩ => Finset.mem_filter.mpr ⟨haA, b, hKB_eq.symm ▸ hbB, hab⟩)
      (fun a ha b hb => hAK_complete c₁ a ha b (hKB_eq.symm ▸ hb))
      (hKB_eq ▸ hK_clq c₁) (hA_complete_compl c₁)
  · have hr2_ex : ∃ c₁ c₂ : (G.induce (B : Set α)).ConnectedComponent, c₁ ≠ c₂ := by
      obtain ⟨b₀, hb₀B⟩ := hBne
      have hpos : 0 < Fintype.card GB.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨GB.connectedComponentMk ⟨b₀, hb₀B⟩⟩
      exact Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card GB.ConnectedComponent)
    exact ak3_b_le_two_r_ge_two hk4 hXD_card hdisj hxX hAD hBD hAB_disj hAB_union hBne hA_adj hB_notAdj
      hαA hD_nbhd hsep_ge_k hb2 hr2_ex (fun _ => rfl) (fun _ => rfl)
      hK_subB hK_ne hK_disj hK_no_cross hA_ne hAK_complete hK_clq hA_complete_compl hA_disj

/-- **K_{k+1, k} - M' Stitcher** (Subcase B1(b) `u = k + 1`): stitches a 1-path or 2-path cover of
`Dstar` with `X_G = insert x° X_D` (`|X_D| = k ≥ 4`) and `k` clique components `C : Fin k → Finset α`
where `xs i` misses `C i` and touches all `C j` (`j ≠ i`), and `x°` touches all `C j`, producing a
Hamiltonian path of `G`! -/
private lemma ak3_stitch_K_k1_k_minus_M {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    {X_G Dstar : Finset α} {x₀ : α} (hx₀ : x₀ ∈ X_G)
    {xs : Fin k → α} (hxs_inj : Function.Injective xs)
    (hxs_mem : ∀ i, xs i ∈ X_G.erase x₀)
    (hX_cov : ∀ x ∈ X_G, x = x₀ ∨ ∃ i : Fin k, xs i = x)
    {C : Fin k → Finset α}
    (hC_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (C j₁) (C j₂))
    (hC_disjX : ∀ j, Disjoint (C j) X_G)
    (hC_disjD : ∀ j, Disjoint (C j) Dstar)
    (hDX_disj : Disjoint Dstar X_G)
    (hcov_all : ∀ v : α, v ∈ X_G ∨ v ∈ Dstar ∨ ∃ j : Fin k, v ∈ C j)
    -- Every clique `C j` admits a spanning chain between any two distinct separators that touch it:
    (hbridge : ∀ (j : Fin k) (y₁ y₂ : α), y₁ ∈ X_G → y₂ ∈ X_G → y₁ ≠ y₂ →
      y₁ ≠ xs j → y₂ ≠ xs j →
      ∃ (H : List α) (hH : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ C j) ∧
        G.Adj y₁ (H.head hH) ∧ G.Adj (H.getLast hH) y₂)
    -- 1-path or 2-path cover of `Dstar` attached to `xs 0` (and optionally `xs ⟨k-1, _⟩`):
    (hcover :
      (∃ (Q : List α) (hQ : Q ≠ []), Q.Nodup ∧ Q.IsChain G.Adj ∧ (∀ v, v ∈ Q ↔ v ∈ Dstar) ∧
        G.Adj (xs ⟨0, by omega⟩) (Q.head hQ)) ∨
      (∃ (Q₁ Q₂ : List α) (h₁ : Q₁ ≠ []) (h₂ : Q₂ ≠ []),
        Q₁.Nodup ∧ Q₂.Nodup ∧ Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ (∀ v, v ∈ Q₁ → v ∉ Q₂) ∧
        (∀ v, (v ∈ Q₁ ∨ v ∈ Q₂) ↔ v ∈ Dstar) ∧
        G.Adj (xs ⟨0, by omega⟩) (Q₁.head h₁) ∧ G.Adj (xs ⟨k - 1, by omega⟩) (Q₂.head h₂))) :
    HasHamiltonianPath G := by
  classical
  have hxs_inX : ∀ i, xs i ∈ X_G := fun i => Finset.mem_of_mem_erase (hxs_mem i)
  have hxs_ne_x₀ : ∀ i, xs i ≠ x₀ := fun i => (Finset.mem_erase.mp (hxs_mem i)).1
  -- Build prefix `P_pre(t)` (`0 ≤ t ≤ k - 2`): `xs 0 — C 2 — xs 1 — ... — C (t+1) — xs t`!
  have hpre : ∀ (t : ℕ) (ht : t ≤ k - 2), ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ L.head hL = xs ⟨0, by omega⟩ ∧ L.getLast hL = xs ⟨t, by omega⟩ ∧
      (∀ v, v ∈ L ↔ (∃ (i : Fin k), i.1 ≤ t ∧ v = xs i) ∨ (∃ (j : Fin k), 2 ≤ j.1 ∧ j.1 ≤ t + 1 ∧ v ∈ C j)) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨[xs ⟨0, by omega⟩], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, rfl, rfl, fun v => ?_⟩
      simp only [List.mem_singleton]
      constructor
      · intro h; exact Or.inl ⟨⟨0, by omega⟩, le_rfl, h⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj2, hj1, _⟩)
        · congr 1; exact Fin.ext (by dsimp; omega)
        · omega
    | succ t ih =>
      intro ht
      obtain ⟨L, hLne, hLnd, hLch, hLh, hLl, hLmem⟩ := ih (by omega)
      have hne_xs : xs ⟨t, by omega⟩ ≠ xs ⟨t + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hxs_inj h); dsimp at this; omega
      have hne_1 : xs ⟨t, by omega⟩ ≠ xs ⟨t + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val (hxs_inj h); dsimp at this; omega
      have hne_2 : xs ⟨t + 1, by omega⟩ ≠ xs ⟨t + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val (hxs_inj h); dsimp at this; omega
      obtain ⟨H, hHne, hHnd, hHch, hHmem, hHad1, hHad2⟩ :=
        hbridge ⟨t + 2, by omega⟩ (xs ⟨t, by omega⟩) (xs ⟨t + 1, by omega⟩)
          (hxs_inX _) (hxs_inX _) hne_xs hne_1 hne_2
      refine ⟨L ++ H ++ [xs ⟨t + 1, by omega⟩], List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _) _,
        ak3_nodup_append_three hLnd hHnd (List.nodup_singleton _)
          (fun u huL huH => by
            have huC : u ∈ C ⟨t + 2, by omega⟩ := (hHmem u).mp huH
            rcases (hLmem u).mp huL with ⟨i, _, rfl⟩ | ⟨j, _, hjle, hj⟩
            · exact Finset.disjoint_left.mp (hC_disjX _) huC (hxs_inX i)
            · exact Finset.disjoint_left.mp (hC_disj j ⟨t + 2, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hj huC)
          (fun u huL hu1 => by
            rw [List.mem_singleton.mp hu1] at huL
            rcases (hLmem _).mp huL with ⟨i, hi, heq⟩ | ⟨j, _, _, hj⟩
            · have := congrArg Fin.val (hxs_inj heq); dsimp at this; omega
            · exact Finset.disjoint_left.mp (hC_disjX j) hj (hxs_inX _))
          (fun u huH hu1 => Finset.disjoint_left.mp (hC_disjX _) ((hHmem u).mp huH) (List.mem_singleton.mp hu1 ▸ hxs_inX _)),
        isChain_append_adj_of (isChain_append_adj_of hLch hHch (fun _ _ => hLl ▸ hHad1))
          (List.isChain_singleton _) (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hHne, List.head_singleton]; exact hHad2),
        by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hLne _), List.head_append_of_ne_nil hLne, hLh],
        by simp,
        fun v => by
          rw [List.mem_append, List.mem_append, List.mem_singleton, hLmem, hHmem]
          constructor
          · rintro (((⟨i, hi, rfl⟩ | ⟨j, hj2, hj1, hj⟩) | hC) | rfl)
            · exact Or.inl ⟨i, by omega, rfl⟩
            · exact Or.inr ⟨j, hj2, by omega, hj⟩
            · exact Or.inr ⟨⟨t + 2, by omega⟩, by dsimp; omega, by dsimp; omega, hC⟩
            · exact Or.inl ⟨⟨t + 1, by omega⟩, le_rfl, rfl⟩
          · rintro (⟨i, hi, rfl⟩ | ⟨j, hj2, hj1, hj⟩)
            · by_cases hit : i.1 = t + 1
              · exact Or.inr (congrArg xs (Fin.ext hit))
              · exact Or.inl (Or.inl (Or.inl ⟨i, by omega, rfl⟩))
            · by_cases hjt : j.1 = t + 2
              · have hjeq : j = ⟨t + 2, by omega⟩ := Fin.ext hjt
                exact Or.inl (Or.inr (hjeq ▸ hj))
              · exact Or.inl (Or.inl (Or.inr ⟨j, hj2, by omega, hj⟩))⟩
  obtain ⟨P0, hP0ne, hP0nd, hP0ch, hP0h, hP0l, hP0mem⟩ := hpre (k - 2) le_rfl
  -- Append `C 0 — x₀ — C 1 — xs (k - 1)`!
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0a1, hH0a2⟩ :=
    hbridge ⟨0, by omega⟩ (xs ⟨k - 2, by omega⟩) x₀ (hxs_inX _) hx₀ (hxs_ne_x₀ _)
      (fun h => by have := congrArg Fin.val (hxs_inj h); dsimp at this; omega) (hxs_ne_x₀ _).symm
  obtain ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, hH1a1, hH1a2⟩ :=
    hbridge ⟨1, by omega⟩ x₀ (xs ⟨k - 1, by omega⟩) hx₀ (hxs_inX _) (hxs_ne_x₀ _).symm
      (hxs_ne_x₀ _).symm (fun h => by have := congrArg Fin.val (hxs_inj h); dsimp at this; omega)
  let Tail := H0 ++ (x₀ :: (H1 ++ [xs ⟨k - 1, by omega⟩]))
  have hTail_ne : Tail ≠ [] := List.append_ne_nil_of_left_ne_nil hH0ne _
  have hTail_nd : Tail.Nodup := by
    refine List.nodup_append.mpr ⟨hH0nd, List.nodup_cons.mpr ⟨fun hm => ?_,
      List.nodup_append.mpr ⟨hH1nd, List.nodup_singleton _, fun u hu v hv huv => by
        subst huv; exact Finset.disjoint_left.mp (hC_disjX _) ((hH1mem u).mp hu) (List.mem_singleton.mp hv ▸ hxs_inX _)⟩⟩,
      fun u hu v hv huv => by
        subst huv; rcases List.mem_cons.mp hv with rfl | hv'
        · exact Finset.disjoint_left.mp (hC_disjX _) ((hH0mem _).mp hu) hx₀
        · rcases List.mem_append.mp hv' with hv1 | hv2
          · exact Finset.disjoint_left.mp (hC_disj ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) ((hH0mem u).mp hu) ((hH1mem u).mp hv1)
          · exact Finset.disjoint_left.mp (hC_disjX _) ((hH0mem u).mp hu) (List.mem_singleton.mp hv2 ▸ hxs_inX _)⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact Finset.disjoint_left.mp (hC_disjX _) ((hH1mem x₀).mp h1) hx₀
    · exact hxs_ne_x₀ _ (List.mem_singleton.mp h2).symm
  have hTail_ch : Tail.IsChain G.Adj := isChain_append_adj_of hH0ch
    (ak3_isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hH1ne _)
      (by rw [List.head_append_of_ne_nil hH1ne]; exact hH1a1)
      (isChain_append_adj_of hH1ch (List.isChain_singleton _) (fun _ _ => hH1a2)))
    (fun _ _ => hH0a2)
  let Spine := P0 ++ Tail
  have hSpine_ne : Spine ≠ [] := List.append_ne_nil_of_left_ne_nil hP0ne _
  have hSpine_nd : Spine.Nodup := List.nodup_append.mpr ⟨hP0nd, hTail_nd, fun u huP v huT huv => by
    subst huv
    have huT' := huT; simp only [Tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hH0mem, hH1mem] at huT'
    rcases (hP0mem u).mp huP with ⟨i, hi, rfl⟩ | ⟨j, hj2, _, hj⟩
    · rcases huT' with h0 | rfl | h1 | heq
      · exact Finset.disjoint_left.mp (hC_disjX _) h0 (hxs_inX i)
      · exact hxs_ne_x₀ i rfl
      · exact Finset.disjoint_left.mp (hC_disjX _) h1 (hxs_inX i)
      · have := congrArg Fin.val (hxs_inj heq); dsimp at this; omega
    · rcases huT' with h0 | rfl | h1 | rfl
      · exact Finset.disjoint_left.mp (hC_disj j ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hj h0
      · exact Finset.disjoint_left.mp (hC_disjX j) hj hx₀
      · exact Finset.disjoint_left.mp (hC_disj j ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hj h1
      · exact Finset.disjoint_left.mp (hC_disjX j) hj (hxs_inX _)⟩
  have hSpine_ch : Spine.IsChain G.Adj := isChain_append_adj_of hP0ch hTail_ch (fun _ _ => by
    rw [hP0l, show Tail.head hTail_ne = H0.head hH0ne by simp [Tail, List.head_append_of_ne_nil hH0ne]]; exact hH0a1)
  have hSpine_h : Spine.head hSpine_ne = xs ⟨0, by omega⟩ := by
    rw [List.head_append_of_ne_nil hP0ne, hP0h]
  have hSpine_l : Spine.getLast hSpine_ne = xs ⟨k - 1, by omega⟩ := by
    rw [List.getLast_append_of_ne_nil _ hTail_ne]
    simp [Tail]
  have hSpine_mem : ∀ v, v ∈ Spine ↔ v ∈ X_G ∨ ∃ j : Fin k, v ∈ C j := fun v => by
    simp only [Spine, Tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hP0mem, hH0mem, hH1mem]
    constructor
    · rintro ((⟨i, _, rfl⟩ | ⟨j, _, _, hj⟩) | h0 | rfl | h1 | rfl)
      · exact Or.inl (hxs_inX i)
      · exact Or.inr ⟨j, hj⟩
      · exact Or.inr ⟨⟨0, by omega⟩, h0⟩
      · exact Or.inl hx₀
      · exact Or.inr ⟨⟨1, by omega⟩, h1⟩
      · exact Or.inl (hxs_inX _)
    · rintro (hvX | ⟨j, hj⟩)
      · rcases hX_cov v hvX with rfl | ⟨i, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases hi : i.1 ≤ k - 2
          · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
          · have hieq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg xs hieq))))
      · by_cases hj0 : j.1 = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          exact Or.inr (Or.inl (hjeq ▸ hj))
        · by_cases hj1 : j.1 = 1
          · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
            exact Or.inr (Or.inr (Or.inr (Or.inl (hjeq ▸ hj))))
          · exact Or.inl (Or.inr ⟨j, by omega, by omega, hj⟩)
  have hSpine_disjD : ∀ u ∈ Spine, u ∉ Dstar := fun u huS huD => by
    rcases (hSpine_mem u).mp huS with huX | ⟨j, hj⟩
    · exact Finset.disjoint_left.mp hDX_disj huD huX
    · exact Finset.disjoint_left.mp (hC_disjD j) hj huD
  -- Attach `Q` (or `Q₁.reverse` and `Q₂`) to `Spine`!
  rcases hcover with ⟨Q, hQne, hQnd, hQch, hQmem, hQadj⟩ | ⟨Q₁, Q₂, hQ1ne, hQ2ne, hQ1nd, hQ2nd, hQ1ch, hQ2ch, hQ12disj, hQ12mem, hQ1adj, hQ2adj⟩
  · refine hasHamiltonianPath_of_chain (Q.reverse ++ Spine)
      (List.nodup_append.mpr ⟨List.nodup_reverse.mpr hQnd, hSpine_nd,
        fun u hu v hv huv => hSpine_disjD v hv (huv ▸ (hQmem u).mp (List.mem_reverse.mp hu))⟩)
      (isChain_append_adj_of (isChain_reverse_of hQch) hSpine_ch (fun _ _ => by
        rw [List.getLast_reverse, hSpine_h]; exact hQadj.symm)) (fun v => ?_)
    rw [List.mem_append, List.mem_reverse, hQmem, hSpine_mem]
    rcases hcov_all v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
  · refine hasHamiltonianPath_of_chain (Q₁.reverse ++ Spine ++ Q₂)
      (ak3_nodup_append_three (List.nodup_reverse.mpr hQ1nd) hSpine_nd hQ2nd
        (fun u hu hv => hSpine_disjD u hv ((hQ12mem u).mp (Or.inl (List.mem_reverse.mp hu))))
        (fun u hu hv => hQ12disj u (List.mem_reverse.mp hu) hv)
        (fun u hu hv => hSpine_disjD u hu ((hQ12mem u).mp (Or.inr hv))))
      (isChain_append_adj_of (isChain_append_adj_of (isChain_reverse_of hQ1ch) hSpine_ch (fun _ _ => by
        rw [List.getLast_reverse, hSpine_h]; exact hQ1adj.symm)) hQ2ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hSpine_ne, hSpine_l]; exact hQ2adj)) (fun v => ?_)
    rw [List.mem_append, List.mem_append, List.mem_reverse, hSpine_mem]
    rcases hcov_all v with h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases (hQ12mem v).mpr h with h1 | h2; exact Or.inl (Or.inl h1); exact Or.inr h2
    · exact Or.inl (Or.inr (Or.inr h))

/-- Extract `P₀.Nodup`, `P₀.IsChain G.Adj`, `2 ≤ P₀.length`, and `∀ Q, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length`
from a longest simple cycle `C = none :: P₀.map some` of `joinK1 G`. -/
lemma ak3_noLong_G_of_joinK1 {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some) :
    P₀.Nodup ∧ P₀.IsChain G.Adj ∧ 2 ≤ P₀.length ∧
      ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length := by
  have hP₀_len2 : 2 ≤ P₀.length := by
    have h3 := hC.1; rw [hCeq] at h3; simp at h3; omega
  have hP₀_nd : P₀.Nodup := by
    have hnd := hC.2.1; rw [hCeq] at hnd
    exact List.Nodup.of_map some (List.nodup_cons.mp hnd).2
  have hP₀_ch : P₀.IsChain G.Adj := by
    have hch := hC.2.2.1; rw [hCeq] at hch
    have hmap := (List.isChain_cons.mp hch).2
    have haux : ∀ L : List α, (L.map some).IsChain (joinK1 G).Adj → L.IsChain G.Adj := fun L => by
      induction L with
      | nil => intro _; exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => intro _; exact List.isChain_singleton a
        | cons b s =>
          intro h; simp only [List.map_cons] at h
          obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
          exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
    exact haux P₀ hmap
  refine ⟨hP₀_nd, hP₀_ch, hP₀_len2, fun Q hQnd hQch => ?_⟩
  by_cases hQ2 : 2 ≤ Q.length
  · let C' : List (Option α) := none :: Q.map some
    have hC'len : 3 ≤ C'.length := by simp [C']; omega
    have hC'nd : C'.Nodup := List.nodup_cons.mpr ⟨by simp, hQnd.map (Option.some_injective α)⟩
    have hC'ch : C'.IsChain (joinK1 G).Adj := by
      have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ak3_isChain_cons_of_head (by simp [hQne]) ?_ ?_
      · rw [List.head_map]; exact trivial
      · exact ak3_isChain_map some (fun _ _ h => h) hQch
    have hC'cyc : IsSimpleCycle (joinK1 G) C' := ⟨hC'len, hC'nd, hC'ch, fun _ => by
      have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl : C'.getLast (List.cons_ne_nil _ _) = some (Q.getLast hQne) := by
        simp [C', List.getLast_cons (show Q.map some ≠ [] by simp [hQne]), List.getLast_map]
      rw [hl]; exact trivial⟩
    have hle := hmax C' hC'cyc
    rw [hCeq] at hle; simp [C'] at hle; omega
  · omega

open scoped Classical in
/-- Boundary validity of `X_G = N_G(R) ∩ V(P₀)` on `P₀`: neither endpoint lies in `X_G`,
no two consecutive vertices lie in `X_G`, and every segment in `splitByX X_G P₀` is nonempty. -/
lemma ak3_splitByX_valid_of_comp {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P₀ : List α} (hP₀_ne : P₀ ≠ []) (hP₀_nd : P₀.Nodup) (hP₀_ch : P₀.IsChain G.Adj)
    (hnoLong : ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length)
    {R : Finset α} (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀) :
    let X_G := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
    (∀ T ∈ splitByX X_G P₀, T ≠ []) ∧
    (P₀.filter (fun u => decide (u ∈ X_G))).Nodup ∧
    (P₀.filter (fun u => decide (u ∈ X_G))).length = X_G.card ∧
    (∀ u, u ∈ P₀.filter (fun u => decide (u ∈ X_G)) ↔ u ∈ X_G) := by
  classical
  intro X_G
  have hXsub : X_G ⊆ P₀.toFinset := Finset.filter_subset _ _
  have hxs_nd : (P₀.filter (fun u => decide (u ∈ X_G))).Nodup := hP₀_nd.filter _
  have hxs_mem : ∀ u, u ∈ P₀.filter (fun u => decide (u ∈ X_G)) ↔ u ∈ X_G := fun u => by
    simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hu => List.mem_toFinset.mp (hXsub hu)
  have hxs_len : (P₀.filter (fun u => decide (u ∈ X_G))).length = X_G.card := by
    rw [← List.toFinset_card_of_nodup hxs_nd]; congr 1; ext u; rw [List.mem_toFinset, hxs_mem]
  have hTs_ne : ∀ T ∈ splitByX X_G P₀, T ≠ [] := by
    intro T hT hTe
    have hhead_notX : ∀ hP : P₀ ≠ [], P₀.head hP ∉ X_G := fun hP hhX => by
      obtain ⟨r, hrR, hhr⟩ := (Finset.mem_filter.mp hhX).2
      have hnd : (r :: P₀).Nodup := List.nodup_cons.mpr ⟨hRdisj r hrR, hP₀_nd⟩
      have hch : (r :: P₀).IsChain G.Adj := ak3_isChain_cons_of_head hP hhr.symm hP₀_ch
      have hle := hnoLong (r :: P₀) hnd hch; simp at hle
    have hlast_notX : ∀ hP : P₀ ≠ [], P₀.getLast hP ∉ X_G := fun hP hlX => by
      obtain ⟨r, hrR, hlr⟩ := (Finset.mem_filter.mp hlX).2
      have hnd : (P₀ ++ [r]).Nodup := List.nodup_append.mpr
        ⟨hP₀_nd, List.nodup_singleton r, fun u hu v hv huv => hRdisj r hrR (List.mem_singleton.mp hv ▸ huv ▸ hu)⟩
      have hch : (P₀ ++ [r]).IsChain G.Adj := isChain_append_adj_of hP₀_ch (List.isChain_singleton r) (fun _ _ => by
        rw [List.head_singleton]; exact hlr)
      have hle := hnoLong (P₀ ++ [r]) hnd hch; simp at hle
    have hno_consec : ∀ (i : ℕ) (hi : i + 1 < P₀.length), P₀[i]'(by omega) ∈ X_G → P₀[i + 1]'hi ∉ X_G := by
      intro i hi h1 h2
      obtain ⟨r₁, hr₁R, hx1r1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨r₂, hr₂R, hx2r2⟩ := (Finset.mem_filter.mp h2).2
      obtain ⟨W, hWne, hWnd, hWch, hWsub, hWh, hWl⟩ := ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
      let L := P₀.take (i + 1)
      let S := P₀.drop (i + 1)
      have hPsp : P₀ = L ++ S := (List.take_append_drop (i + 1) P₀).symm
      have hLne : L ≠ [] := by intro h0; have := congrArg List.length h0; simp only [L, List.length_take, List.length_nil] at this; omega
      have hSne : S ≠ [] := by intro h0; have := congrArg List.length h0; simp [S] at this; omega
      have hLlast : L.getLast hLne = P₀[i]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp only [L, List.getElem_take, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P₀.length)]; congr 1
      have hShead : S.head hSne = P₀[i + 1]'hi := by rw [List.head_eq_getElem]; simp [S]
      have hnd_sp := List.nodup_append.mp (hPsp ▸ hP₀_nd)
      have hnd : (L ++ W ++ S).Nodup := ak3_nodup_append_three hnd_sp.1 hWnd hnd_sp.2.1
        (fun u hu hw => hRdisj u (hWsub u hw) (hPsp ▸ List.mem_append_left _ hu))
        (fun u hu hs => hnd_sp.2.2 u hu u hs rfl)
        (fun u hw hs => hRdisj u (hWsub u hw) (hPsp ▸ List.mem_append_right _ hs))
      have hch : (L ++ W ++ S).IsChain G.Adj := isChain_append_adj_of
        (isChain_append_adj_of (isChain_of_append_l_bj (hPsp ▸ hP₀_ch)) hWch (fun _ _ => by rw [hLlast, hWh]; exact hx1r1))
        (isChain_of_append_r_bj (hPsp ▸ hP₀_ch)) (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hWne, hWl, hShead]; exact hx2r2.symm)
      have hle := hnoLong (L ++ W ++ S) hnd hch
      have hlen_sp := congrArg List.length hPsp
      have hWpos : 0 < W.length := List.length_pos_of_ne_nil hWne
      simp only [List.length_append] at hle hlen_sp; omega
    let Ts := splitByX X_G P₀
    let xs := P₀.filter (fun u => decide (u ∈ X_G))
    have hlen : Ts.length = xs.length + 1 := splitByX_length X_G P₀
    have hP₀_eq : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
    have haux : ∀ (Ts' : List (List α)) (xs' : List α), Ts'.length = xs'.length + 1 →
        (∀ x ∈ xs', x ∈ X_G) →
        (∀ (L : List α), L ∈ Ts' → ∀ u ∈ L, u ∉ X_G) →
        [] ∈ Ts' →
        ∀ (hne' : interleave Ts' xs' ≠ []),
          (interleave Ts' xs').head hne' ∈ X_G ∨
          (interleave Ts' xs').getLast hne' ∈ X_G ∨
          ∃ (i : ℕ) (hi : i + 1 < (interleave Ts' xs').length),
            (interleave Ts' xs')[i]'(by omega) ∈ X_G ∧ (interleave Ts' xs')[i + 1]'hi ∈ X_G := by
      intro Ts'
      induction Ts' with
      | nil => intro xs' hlen' _ _ hnil; exact (List.not_mem_nil hnil).elim
      | cons t ts ih =>
        intro xs' hlen' hxs' hdisj' hnil hne'
        cases xs' with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hlen'
          have hts : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hts
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnil
          subst hnil; exact (hne' rfl).elim
        | cons x xs'' =>
          have hlen'' : ts.length = xs''.length + 1 := by simp at hlen'; omega
          have hxX : x ∈ X_G := hxs' x List.mem_cons_self
          rcases List.mem_cons.mp hnil with htnil | hnil_ts
          · subst htnil
            exact Or.inl (by simp [interleave, hxX])
          · by_cases hrest_nil : interleave ts xs'' = []
            · have hlast : (interleave (t :: ts) (x :: xs'')).getLast hne' = x := by
                simp [interleave, hrest_nil]
              exact Or.inr (Or.inl (hlast.symm ▸ hxX))
            · rcases ih xs'' hlen'' (fun u hu => hxs' u (List.mem_cons_of_mem _ hu))
                  (fun L hL => hdisj' L (List.mem_cons_of_mem _ hL)) hnil_ts hrest_nil with h1 | h2 | ⟨i, hi, hi1, hi2⟩
              · refine Or.inr (Or.inr ⟨t.length, ?_, ?_, ?_⟩)
                · simp [interleave]; exact List.length_pos_of_ne_nil hrest_nil
                · simp [interleave, hxX]
                · have hget : (t ++ x :: interleave ts xs'')[t.length + 1]'(by simp; exact List.length_pos_of_ne_nil hrest_nil) =
                      (interleave ts xs'').head hrest_nil := by
                    simp [List.getElem_append_right (by omega : t.length ≤ t.length + 1), List.head_eq_getElem]
                  simpa only [interleave, hget] using h1
              · refine Or.inr (Or.inl ?_)
                have hgl : (t ++ x :: interleave ts xs'').getLast (by simp) = (interleave ts xs'').getLast hrest_nil := by
                  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hrest_nil]
                simpa only [interleave, hgl] using h2
              · refine Or.inr (Or.inr ⟨t.length + 1 + i, ?_, ?_, ?_⟩)
                · simp [interleave]; omega
                · have hget : (t ++ x :: interleave ts xs'')[t.length + 1 + i]'(by simp; omega) =
                      (interleave ts xs'')[i]'(by omega) := by
                    rw [List.getElem_append_right (by omega : t.length ≤ t.length + 1 + i)]
                    have hsub : t.length + 1 + i - t.length = i + 1 := by omega
                    simp only [hsub, List.getElem_cons_succ]
                  simpa only [interleave, hget] using hi1
                · have hget : (t ++ x :: interleave ts xs'')[t.length + 1 + i + 1]'(by simp; omega) =
                      (interleave ts xs'')[i + 1]'hi := by
                    rw [List.getElem_append_right (by omega : t.length ≤ t.length + 1 + i + 1)]
                    have hsub : t.length + 1 + i + 1 - t.length = (i + 1) + 1 := by omega
                    simp only [hsub, List.getElem_cons_succ]
                  simpa only [interleave, hget] using hi2
    have hres := haux Ts xs hlen (fun u hu => (hxs_mem u).mp hu)
      (fun L hL u hu => splitByX_disjoint_X X_G P₀ L hL u hu) (hTe ▸ hT) (hP₀_eq ▸ hP₀_ne)
    rcases hres with h1 | h2 | ⟨i, hi, hi1, hi2⟩
    · have hhd : ∀ {L₁ L₂ : List α} (h : L₁ = L₂) (hn : L₁ ≠ []), L₁.head hn = L₂.head (h ▸ hn) := fun h _ => by subst h; rfl
      exact hhead_notX hP₀_ne ((hhd hP₀_eq hP₀_ne).symm ▸ h1)
    · have hgl : ∀ {L₁ L₂ : List α} (h : L₁ = L₂) (hn : L₁ ≠ []), L₁.getLast hn = L₂.getLast (h ▸ hn) := fun h _ => by subst h; rfl
      exact hlast_notX hP₀_ne ((hgl hP₀_eq hP₀_ne).symm ▸ h2)
    · exact hno_consec i (hP₀_eq ▸ hi) (by simpa only [← hP₀_eq] using hi1) (by simpa only [← hP₀_eq] using hi2)
  exact ⟨hTs_ne, hxs_nd, hxs_len, hxs_mem⟩

open scoped Classical in
/-- **Singleton Segment Forces `|R| = 1`**: if `|N_G(R) ∩ V(P₀)| = k ≥ 4` and `splitByX X_G P₀`
contains a length-1 segment, then `R.card = 1`. -/
lemma ak3_R_card_eq_one_of_singleton_seg {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hκ_eq : vertexConnectivity G = k)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k)
    (hsing : ∃ T ∈ splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)) P₀, T.length = 1) :
    R.card = 1 := by
  classical
  by_contra hne1
  have hR2 : 2 ≤ R.card := by have := Finset.card_pos.mpr hRne; omega
  obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
  let X_G := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
  obtain ⟨hTs_ne, hxs_nd, hxs_len, hxs_mem⟩ := ak3_splitByX_valid_of_comp (List.ne_nil_of_length_pos (by omega)) hP₀_nd hP₀_ch hnoLong hRconn hRdisj
  let Ts := splitByX X_G P₀
  let xs := P₀.filter (fun u => decide (u ∈ X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length X_G P₀
  have hxs_k : xs.length = k := hxs_len.trans hXcard
  obtain ⟨T₀, hT₀mem, hT₀1⟩ := hsing
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT₀mem
  have hi_lt : i < k + 1 := by change i < Ts.length at hi; omega
  have hcase_front : ∀ (Q : List α), Q.Nodup → Q.IsChain G.Adj → Q.length = P₀.length →
      (∀ u, u ∈ Q ↔ u ∈ P₀) →
      (∀ T ∈ splitByX X_G Q, T ≠ []) →
      ((splitByX X_G Q)[0]'(by rw [splitByX_length]; omega)).length = 1 → False := by
    intro Q hQnd hQch hQlen hQmem hQne hQ01
    let TsQ := splitByX X_G Q
    let xsQ := Q.filter (fun u => decide (u ∈ X_G))
    have hxsQ_nd : xsQ.Nodup := hQnd.filter _
    have hxsQ_mem : ∀ u, u ∈ xsQ ↔ u ∈ X_G := fun u => by
      simp only [xsQ, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun hu => (hQmem u).mpr (List.mem_toFinset.mp (Finset.filter_subset _ _ hu))
    have hxsQ_len : xsQ.length = k := by
      rw [← List.toFinset_card_of_nodup hxsQ_nd, show xsQ.toFinset = X_G by ext u; simp [hxsQ_mem], hXcard]
    have hlenQ : TsQ.length = xsQ.length + 1 := splitByX_length X_G Q
    have hxsQ_pos : 0 < xsQ.length := by omega
    obtain ⟨_, _, hQsp, _, _, _, _, hL0, _⟩ := ak3_split_one hlenQ hQne hxsQ_pos
    let R_Q := interleave (TsQ.drop 1) (xsQ.drop 1)
    have hQeq : Q = TsQ[0]'(by omega) ++ xsQ[0]'hxsQ_pos :: R_Q :=
      (interleave_splitByX X_G Q).symm.trans (by simpa only [R_Q, hL0 rfl] using hQsp)
    have hx0_X : xsQ[0]'hxsQ_pos ∈ X_G := (hxsQ_mem _).mp (List.getElem_mem _)
    obtain ⟨r₁, hr₁R, hx0r₁⟩ := (Finset.mem_filter.mp hx0_X).2
    obtain ⟨r', hr'er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr₁R]; omega : 0 < (R.erase r₁).card)
    obtain ⟨W, hWne, _, hWch, hWsub, hWh, hWl⟩ :=
      ak3_exists_chain_in_connected_set hRconn hr₁R (Finset.mem_of_mem_erase hr'er)
    obtain ⟨r₂, hr₂R, hr12, hr1r2⟩ : ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ G.Adj r₁ r₂ := by
      cases W with
      | nil => exact (hWne rfl).elim
      | cons a t =>
        cases t with
        | nil => exact ((Finset.mem_erase.mp hr'er).1 ((by simpa using hWl : a = r').symm.trans (by simpa using hWh))).elim
        | cons b s =>
          have ha : a = r₁ := by simpa using hWh
          have hab : G.Adj r₁ b := ha ▸ (List.isChain_cons_cons.mp hWch).1
          exact ⟨b, hWsub b (List.mem_cons_of_mem _ List.mem_cons_self), hab.ne, hab⟩
    let S_Q := xsQ[0]'hxsQ_pos :: R_Q
    have hSQ_nd : S_Q.Nodup := (List.nodup_append.mp (hQeq ▸ hQnd)).2.1
    have hSQ_ch : S_Q.IsChain G.Adj := isChain_of_append_r_bj (hQeq ▸ hQch)
    let QG := [r₂, r₁] ++ S_Q
    have hQGnd : QG.Nodup := List.nodup_append.mpr ⟨ak3_nodup_two hr12.symm, hSQ_nd, fun a ha b hb h => by
      subst h
      have haR : a ∈ R := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption
      exact hRdisj a haR ((hQmem a).mp (hQeq ▸ List.mem_append_right _ hb))⟩
    have hQGch : QG.IsChain G.Adj := isChain_append_adj_of
      (List.isChain_cons_cons.mpr ⟨hr1r2.symm, List.isChain_singleton _⟩) hSQ_ch (fun _ _ => by simp [S_Q]; exact hx0r₁.symm)
    have hle := hnoLong QG hQGnd hQGch
    have hQsp_len := congrArg List.length hQeq
    have hQ01' : (TsQ[0]'(by omega)).length = 1 := hQ01
    simp only [QG, S_Q, List.length_append, List.length_cons, List.length_nil] at hle hQsp_len
    omega
  by_cases hi0 : i = 0
  · subst hi0; exact hcase_front P₀ hP₀_nd hP₀_ch rfl (fun _ => Iff.rfl) hTs_ne hT₀1
  · by_cases hik : i = k
    · have hrev_Ts : splitByX X_G P₀.reverse = (Ts.reverse).map List.reverse := by
        have hP₀_rev : P₀.reverse = interleave ((Ts.reverse).map List.reverse) xs.reverse := by
          rw [← ak3_interleave_reverse Ts xs hlen, interleave_splitByX]
        have hrev_len : ((Ts.reverse).map List.reverse).length = xs.reverse.length + 1 := by simp [hlen]
        have hrev_disj : ∀ L ∈ (Ts.reverse).map List.reverse, ∀ u ∈ L, u ∉ X_G := fun L hL u hu => by
          obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
          exact splitByX_disjoint_X X_G P₀ M (List.mem_reverse.mp hM) u (List.mem_reverse.mp hu)
        have hrev_xs : ∀ x ∈ xs.reverse, x ∈ X_G := fun x hx => (hxs_mem x).mp (List.mem_reverse.mp hx)
        rw [hP₀_rev, (splitByX_interleave X_G hrev_len hrev_xs hrev_disj).1]
      have hrev_ne : ∀ T ∈ splitByX X_G P₀.reverse, T ≠ [] := fun T hT => by
        rw [hrev_Ts] at hT; obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hT
        exact List.reverse_ne_nil_iff.mpr (hTs_ne M (List.mem_reverse.mp hM))
      have h0r : (splitByX X_G P₀.reverse)[0]'(by rw [splitByX_length]; omega) = (Ts[i]'hi).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      exact hcase_front P₀.reverse (List.nodup_reverse.mpr hP₀_nd) (isChain_reverse_of hP₀_ch)
        List.length_reverse (fun _ => List.mem_reverse) hrev_ne (by rw [h0r, List.length_reverse]; exact hT₀1)
    · have hi1 : 1 ≤ i := by omega
      have hiklt : i < k := by omega
      obtain ⟨L_s, M_s, R_s, _, _, _, hPsp, _, _, _, _, _, _, _, hMeq, _⟩ :=
        ak3_split_two hlen hTs_ne (a := i - 1) (b := i) (by omega) (by omega)
      have hMeq' : M_s = Ts[i]'hi := by simpa [Nat.sub_add_cancel hi1] using hMeq (by omega)
      let A_s := L_s ++ [xs[i - 1]'(by omega)]
      let B_s := xs[i]'(by omega) :: R_s
      have hPeq : P₀ = A_s ++ Ts[i]'hi ++ B_s := by
        have h1 : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
        conv_lhs => rw [h1]
        rw [hPsp, hMeq']; simp [A_s, B_s, List.append_assoc]
      have hxa_X : xs[i - 1]'(by omega) ∈ X_G := (hxs_mem _).mp (List.getElem_mem _)
      have hxb_X : xs[i]'(by omega) ∈ X_G := (hxs_mem _).mp (List.getElem_mem _)
      have hxab : xs[i - 1]'(by omega) ≠ xs[i]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hRX_disj : Disjoint R X_G := Finset.disjoint_left.mpr fun r hr hx =>
        hRdisj r hr (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      have hNR : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ X_G := fun r hr w hrw => by
        rcases hRcomp r hr w hrw with hwR | hwP₀
        · exact Or.inl hwR
        · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwP₀, r, hr, hrw.symm⟩)
      obtain ⟨r₁, hr₁R, r₂, hr₂R, hr12, hxar₁, hxbr₂⟩ := ak3_exists_two_entry_in_comp (k := k)
        (le_of_eq hκ_eq.symm) hR2 hRX_disj hXcard hNR hxa_X hxb_X hxab
        (Finset.mem_filter.mp hxa_X).2 (Finset.mem_filter.mp hxb_X).2
      obtain ⟨M_R, hMR_ne, hMR_nd, hMR_ch, hMR_sub, hMR_h, hMR_l⟩ :=
        ak3_exists_chain_in_connected_set hRconn hr₁R hr₂R
      have hMR_len2 : 2 ≤ M_R.length := by
        cases M_R with
        | nil => exact (hMR_ne rfl).elim
        | cons a t =>
          cases t with
          | nil => exact (hr12 ((by simpa using hMR_h : a = r₁).symm.trans (by simpa using hMR_l))).elim
          | cons _ _ => simp
      have hPnd1 := List.nodup_append.mp (hPeq ▸ hP₀_nd)
      have hPnd2 := List.nodup_append.mp hPnd1.1
      let QG := A_s ++ M_R ++ B_s
      have hQGnd : QG.Nodup := ak3_nodup_append_three hPnd2.1 hMR_nd hPnd1.2.1
        (fun u hu hm => hRdisj u (hMR_sub u hm) (hPeq ▸ List.mem_append_left _ (List.mem_append_left _ hu)))
        (fun u hu hb => hPnd1.2.2 u (List.mem_append_left _ hu) u hb rfl)
        (fun u hm hb => hRdisj u (hMR_sub u hm) (hPeq ▸ List.mem_append_right _ hb))
      have hQGch : QG.IsChain G.Adj := isChain_append_adj_of
        (isChain_append_adj_of (isChain_of_append_l_bj (isChain_of_append_l_bj (hPeq ▸ hP₀_ch))) hMR_ch
          (fun _ _ => by simp only [A_s, List.getLast_append_singleton, hMR_h]; exact hxar₁))
        (isChain_of_append_r_bj (hPeq ▸ hP₀_ch))
        (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hMR_ne, hMR_l]; simp only [B_s, List.head_cons]; exact hxbr₂.symm)
      have hle := hnoLong QG hQGnd hQGch
      have hPsp_len := congrArg List.length hPeq
      have hT1' : (Ts[i]'hi).length = 1 := hT₀1
      simp only [QG, List.length_append] at hle hPsp_len; omega

open scoped Classical in
/-- Helper for Subcase B1: given `R = {r₀}` and a singleton segment `[y₁] ∈ splitByX X_G P₀`,
splits `P₀ = A ++ y₁ :: B` with flanking elements in `X_G`, builds the swapped longest cycle
`C' = none :: (A ++ r₀ :: B).map some`, shows `cycPred C (some y₁)` and `cycSucc C (some y₁)`
both lie in `insert none (X_G.image some)`, and rules out any neighbor `w ∉ P₀` of `y₁` via `hminComp`. -/
lemma ak3_swap_singleton_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {r₀ : α} (hr₀_notP₀ : r₀ ∉ P₀) (hr₀_comp : ∀ w, G.Adj r₀ w → w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => G.Adj x r₀)).card = k)
    {y₁ : α} (hy₁_sing : [y₁] ∈ splitByX (P₀.toFinset.filter (fun x => G.Adj x r₀)) P₀) :
    let X_G := P₀.toFinset.filter (fun x => G.Adj x r₀)
    ∃ (A B : List α),
      P₀ = A ++ y₁ :: B ∧
      (∀ hA : A ≠ [], A.getLast hA ∈ X_G) ∧
      (∀ hB : B ≠ [], B.head hB ∈ X_G) ∧
      IsSimpleCycle (joinK1 G) (none :: (A ++ r₀ :: B).map some) ∧
      (none :: (A ++ r₀ :: B).map some).length = C.length ∧
      cycPred C (some y₁) ∈ insert none (X_G.image some) ∧
      cycSucc C (some y₁) ∈ insert none (X_G.image some) ∧
      (∀ w, G.Adj y₁ w → w ∈ P₀) := by
  classical
  intro X_G
  obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
  have hXeq : X_G = P₀.toFinset.filter (fun x => ∃ r ∈ ({r₀} : Finset α), G.Adj x r) := by
    ext x; simp [X_G]
  have hRconn : (G.induce (({r₀} : Finset α) : Set α)).Connected := by
    have : Nonempty ↥(({r₀} : Finset α) : Set α) := ⟨⟨r₀, Finset.mem_singleton_self _⟩⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      have ha' := Finset.mem_singleton.mp ha; have hb' := Finset.mem_singleton.mp hb
      subst ha'; subst hb'; exact SimpleGraph.Reachable.refl _⟩
  obtain ⟨hTs_ne, _, hxs_len, hxs_mem⟩ := ak3_splitByX_valid_of_comp (List.ne_nil_of_length_pos (by omega)) hP₀_nd hP₀_ch hnoLong hRconn
    (fun r hr => (Finset.mem_singleton.mp hr).symm ▸ hr₀_notP₀)
  rw [← hXeq] at hTs_ne hxs_len hxs_mem
  let Ts := splitByX X_G P₀
  let xs := P₀.filter (fun u => decide (u ∈ X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length X_G P₀
  have hxs_k : xs.length = k := hxs_len.trans hXcard
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hy₁_sing
  have hi_lt : i < k + 1 := by change i < Ts.length at hi; omega
  obtain ⟨A, B, hPsp, hAlast, hBhead⟩ :
      ∃ A B : List α, P₀ = A ++ y₁ :: B ∧ (∀ hA : A ≠ [], A.getLast hA ∈ X_G) ∧ (∀ hB : B ≠ [], B.head hB ∈ X_G) := by
    by_cases hi0 : i = 0
    · obtain ⟨_, _, hsp, _, _, _, _, hL0, _⟩ := ak3_split_one hlen hTs_ne (i := 0) (by omega)
      refine ⟨[], xs[0]'(by omega) :: interleave (Ts.drop 1) (xs.drop 1), ?_, fun h => (h rfl).elim,
        fun _ => by rw [List.head_cons]; exact (hxs_mem _).mp (List.getElem_mem _)⟩
      have h1 : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
      have hT0 : Ts[0]'(by omega) = [y₁] := by simpa [hi0] using hi_eq
      calc P₀ = interleave Ts xs := h1
        _ = interleave (Ts.take 1) (xs.take 0) ++ xs[0]'(by omega) :: interleave (Ts.drop 1) (xs.drop 1) := hsp
        _ = [y₁] ++ xs[0]'(by omega) :: interleave (Ts.drop 1) (xs.drop 1) := by rw [hL0 rfl, hT0]
        _ = [] ++ y₁ :: xs[0]'(by omega) :: interleave (Ts.drop 1) (xs.drop 1) := rfl
    · by_cases hik : i = k
      · obtain ⟨_, _, hsp, _, _, _, _, _, hRlast⟩ := ak3_split_one hlen hTs_ne (i := k - 1) (by omega)
        let L := interleave (Ts.take (k - 1 + 1)) (xs.take (k - 1))
        refine ⟨L ++ [xs[k - 1]'(by omega)], [], ?_,
          fun _ => by rw [List.getLast_append_singleton]; exact (hxs_mem _).mp (List.getElem_mem _),
          fun h => (h rfl).elim⟩
        have h1 : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
        have hTk : Ts[xs.length]'(by omega) = [y₁] := by simpa [hxs_k, hik] using hi_eq
        calc P₀ = interleave Ts xs := h1
          _ = L ++ xs[k - 1]'(by omega) :: interleave (Ts.drop (k - 1 + 1)) (xs.drop (k - 1 + 1)) := hsp
          _ = L ++ xs[k - 1]'(by omega) :: [y₁] := by rw [hRlast (by omega), hTk]
          _ = L ++ [xs[k - 1]'(by omega)] ++ [y₁] := by simp [List.append_assoc]
      · obtain ⟨L_s, M_s, R_s, _, _, _, hsp, _, _, _, _, _, _, _, hMeq, _⟩ :=
          ak3_split_two hlen hTs_ne (a := i - 1) (b := i) (by omega) (by omega)
        have hMeq' : M_s = [y₁] := (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hMeq (by omega) : M_s = Ts[i]'hi).trans hi_eq
        refine ⟨L_s ++ [xs[i - 1]'(by omega)], xs[i]'(by omega) :: R_s, ?_,
          fun _ => by rw [List.getLast_append_singleton]; exact (hxs_mem _).mp (List.getElem_mem _),
          fun _ => by rw [List.head_cons]; exact (hxs_mem _).mp (List.getElem_mem _)⟩
        have h1 : P₀ = interleave Ts xs := (interleave_splitByX X_G P₀).symm
        calc P₀ = interleave Ts xs := h1
          _ = L_s ++ xs[i - 1]'(by omega) :: (M_s ++ xs[i]'(by omega) :: R_s) := hsp
          _ = L_s ++ xs[i - 1]'(by omega) :: ([y₁] ++ xs[i]'(by omega) :: R_s) :=
            congrArg (fun M => L_s ++ xs[i - 1]'(by omega) :: (M ++ xs[i]'(by omega) :: R_s)) hMeq'
          _ = L_s ++ [xs[i - 1]'(by omega)] ++ y₁ :: xs[i]'(by omega) :: R_s := by simp [List.append_assoc]
  -- Build swapped path `P₀' := A ++ r₀ :: B` and cycle `C' := none :: P₀'.map some`.
  let P₀' := A ++ r₀ :: B
  have hPnd_sp := List.nodup_append.mp (hPsp ▸ hP₀_nd)
  have hPnd_c := List.nodup_cons.mp hPnd_sp.2.1
  have hP₀'_nd : P₀'.Nodup := List.nodup_append.mpr ⟨hPnd_sp.1,
    List.nodup_cons.mpr ⟨fun hrB => hr₀_notP₀ (hPsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hrB)), hPnd_c.2⟩,
    fun u hu v hv huv => by
      subst huv; rcases List.mem_cons.mp hv with rfl | hvB
      · exact hr₀_notP₀ (hPsp ▸ List.mem_append_left _ hu)
      · exact hPnd_sp.2.2 u hu u (List.mem_cons_of_mem _ hvB) rfl⟩
  have hP₀'_ch : P₀'.IsChain G.Adj := isChain_append_adj_of (isChain_of_append_l_bj (hPsp ▸ hP₀_ch))
    (by
      cases hB : B with
      | nil => exact List.isChain_singleton r₀
      | cons b bs =>
        have hbX : b ∈ X_G := by simpa [hB] using hBhead (by simp [hB])
        exact List.isChain_cons_cons.mpr ⟨(Finset.mem_filter.mp hbX).2.symm,
          (List.isChain_cons.mp (hB ▸ isChain_of_append_r_bj (hPsp ▸ hP₀_ch))).2⟩)
    (fun hA _ => by rw [List.head_cons]; exact (Finset.mem_filter.mp (hAlast hA)).2)
  have hP₀'_len : P₀'.length = P₀.length := by rw [hPsp]; simp [P₀']
  let C' : List (Option α) := none :: P₀'.map some
  have hC'_len : C'.length = C.length := by rw [hCeq]; simp [C', hP₀'_len]
  have hC'_cyc : IsSimpleCycle (joinK1 G) C' := by
    have hP₀'_ne : P₀' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    refine ⟨by rw [hC'_len]; exact hC.1,
      List.nodup_cons.mpr ⟨by simp, hP₀'_nd.map (Option.some_injective α)⟩,
      ak3_isChain_cons_of_head (by simp [hP₀'_ne]) (by rw [List.head_map]; exact trivial)
        (ak3_isChain_map some (fun _ _ h => h) hP₀'_ch),
      fun _ => by
        have hl : C'.getLast (List.cons_ne_nil _ _) = some (P₀'.getLast hP₀'_ne) := by
          simp [C', List.getLast_cons (show P₀'.map some ≠ [] by simp [hP₀'_ne]), List.getLast_map]
        rw [hl]; exact trivial⟩
  -- Compute `cycPred C (some y₁)` and `cycSucc C (some y₁)` via `cycPred_idx` / `cycSucc_idx`!
  have hC_pos : 0 < C.length := by have := hC.1; omega
  have hC_eq_sp : C = (none :: A.map some) ++ some y₁ :: B.map some := by
    rw [hCeq, hPsp]; simp
  have hidx_lt : A.length + 1 < C.length := by rw [hC_eq_sp]; simp
  have hC_at : C[A.length + 1]'hidx_lt = some y₁ := by
    have : ((none :: A.map some) ++ some y₁ :: B.map some)[A.length + 1]'(by simp) = some y₁ := by
      rw [List.getElem_append_right (by simp)]
      have hlen_l : (none :: A.map some).length = A.length + 1 := by simp
      simp [hlen_l]
    simpa only [← hC_eq_sp] using this
  have hpred_mem : cycPred C (some y₁) ∈ insert none (X_G.image some) := by
    rw [← hC_at, cycPred_idx hC.2.1 hC_pos hidx_lt]
    have hmod : (A.length + 1 + C.length - 1) % C.length = A.length := by
      rw [show A.length + 1 + C.length - 1 = A.length + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    by_cases hAe : A = []
    · have h0eq : C[A.length]'(by omega) = none := by simp [hCeq, hAe]
      rw [h0eq]; exact Finset.mem_insert_self _ _
    · have hAlast_in : A.getLast hAe ∈ X_G := hAlast hAe
      have hApos : 0 < A.length := List.length_pos_of_ne_nil hAe
      have hC_get : C[A.length]'(by omega) = some (A.getLast hAe) := by
        have h1 : ((none :: A.map some) ++ some y₁ :: B.map some)[A.length]'(by rw [← hC_eq_sp]; omega) =
            (none :: A.map some)[A.length]'(by simp) := List.getElem_append_left (by simp)
        have h2 : (none :: A.map some)[A.length]'(by simp) = some (A[A.length - 1]'(by omega)) := by
          have hgl : (none :: A.map some).getLast (List.cons_ne_nil _ _) = some (A.getLast hAe) := by
            rw [List.getLast_cons (by simp [hAe]), List.getLast_map]
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem] at hgl
          simpa only [List.length_cons, List.length_map, Nat.add_sub_cancel] using hgl
        rw [List.getLast_eq_getElem]
        simpa only [← hC_eq_sp] using h1.trans h2
      rw [hC_get]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hAlast_in, rfl⟩)
  have hsucc_mem : cycSucc C (some y₁) ∈ insert none (X_G.image some) := by
    rw [← hC_at, cycSucc_idx hC.2.1 hC_pos hidx_lt]
    by_cases hBe : B = []
    · have hClen : C.length = A.length + 2 := by rw [hC_eq_sp, hBe]; simp
      have hmod : (A.length + 1 + 1) % C.length = 0 := by rw [hClen, Nat.mod_self]
      simp only [hmod]
      have : C[0]'(by omega) = none := by simp [hCeq]
      rw [this]; exact Finset.mem_insert_self _ _
    · have hbX : B.head hBe ∈ X_G := hBhead hBe
      have hBpos : 0 < B.length := List.length_pos_of_ne_nil hBe
      have hlt2 : A.length + 1 + 1 < C.length := by rw [hC_eq_sp]; simp; omega
      have hmod : (A.length + 1 + 1) % C.length = A.length + 2 := Nat.mod_eq_of_lt hlt2
      simp only [hmod]
      have hC_get : C[A.length + 2]'(by omega) = some (B.head hBe) := by
        have hlen_l : (none :: A.map some).length = A.length + 1 := by simp
        have h1 : ((none :: A.map some) ++ some y₁ :: B.map some)[A.length + 2]'(by rw [← hC_eq_sp]; omega) =
            (some y₁ :: B.map some)[A.length + 2 - (none :: A.map some).length]'(by simp; omega) :=
          List.getElem_append_right (by simp)
        have hsub : A.length + 2 - (none :: A.map some).length = 1 := by rw [hlen_l]; omega
        rw [List.head_eq_getElem]
        simpa only [← hC_eq_sp, hsub, List.getElem_cons_succ, List.getElem_map] using h1
      rw [hC_get]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hbX, rfl⟩)
  -- Rule out any neighbor `w ∉ P₀` of `y₁` via `hminComp` on `C'`!
  have hy₁_nbhd : ∀ w, G.Adj y₁ w → w ∈ P₀ := by
    intro w hy₁w
    by_contra hwP₀
    have hy₁P₀ : y₁ ∈ P₀ := hPsp ▸ List.mem_append_right _ List.mem_cons_self
    have hy₁X : y₁ ∉ X_G := splitByX_disjoint_X X_G P₀ [y₁] hy₁_sing y₁ List.mem_cons_self
    have hwr₀ : w ≠ r₀ := fun h => hy₁X (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy₁P₀, h ▸ hy₁w⟩)
    let S : Set (Option α) := (C.toFinset : Set (Option α))ᶜ
    let S' : Set (Option α) := (C'.toFinset : Set (Option α))ᶜ
    let HS := (joinK1 G).induce S
    let HS' := (joinK1 G).induce S'
    have hr₀S : some r₀ ∈ S := fun h => by
      simp only [Finset.mem_coe, List.mem_toFinset, hCeq, List.mem_cons, List.mem_map, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right] at h
      exact hr₀_notP₀ h
    have hy₁S' : some y₁ ∈ S' := fun h => by
      simp only [Finset.mem_coe, List.mem_toFinset, C', List.mem_cons, List.mem_map, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right] at h
      rcases List.mem_append.mp h with hA | hB
      · exact hPnd_sp.2.2 y₁ hA y₁ List.mem_cons_self rfl
      · rcases List.mem_cons.mp hB with heq' | hB'
        · exact hr₀_notP₀ (heq'.symm ▸ hy₁P₀)
        · exact hPnd_c.1 hB'
    have hS_to_S' : ∀ z : Option α, z ∈ S → z ≠ some r₀ → z ∈ S' := fun z hzS hzne => by
      cases z with
      | none => exact (hzS (by simp [hCeq])).elim
      | some a =>
        have haP₀ : a ∉ P₀ := fun h => hzS (by simp [hCeq, h])
        have har₀ : a ≠ r₀ := fun h => hzne (congrArg some h)
        intro h
        simp only [Finset.mem_coe, List.mem_toFinset, C', List.mem_cons, List.mem_map, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right] at h
        rcases List.mem_append.mp h with hA | hB
        · exact haP₀ (hPsp ▸ List.mem_append_left _ hA)
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact har₀ rfl
          · exact haP₀ (hPsp ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hB'))
    have hS'_to_S : ∀ z : Option α, z ∈ S' → z ≠ some y₁ → z ∈ S ∧ z ≠ some r₀ := fun z hzS' hzne => by
      cases z with
      | none => exact (hzS' (by simp [C'])).elim
      | some a =>
        have haP₀' : a ∉ P₀' := fun h => hzS' (by simp [C', h])
        have hay₁ : a ≠ y₁ := fun h => hzne (congrArg some h)
        have har₀ : a ≠ r₀ := fun h => haP₀' (h ▸ List.mem_append_right _ List.mem_cons_self)
        refine ⟨fun h => ?_, fun h => har₀ (Option.some.inj h)⟩
        simp only [Finset.mem_coe, List.mem_toFinset, hCeq, List.mem_cons, List.mem_map, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right] at h
        rcases List.mem_append.mp (hPsp ▸ h) with hA | hB
        · exact haP₀' (List.mem_append_left _ hA)
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact hay₁ rfl
          · exact haP₀' (List.mem_append_right _ (List.mem_cons_of_mem _ hB'))
    have hwS : some w ∈ S := fun h => by
      simp only [Finset.mem_coe, List.mem_toFinset, hCeq, List.mem_cons, List.mem_map, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right] at h
      exact hwP₀ h
    have hwS' : some w ∈ S' := hS_to_S' (some w) hwS (fun h => hwr₀ (Option.some.inj h))
    -- `some r₀` is isolated in `HS`!
    have hr₀_isol : ∀ v : ↥S, ¬ HS.Adj ⟨some r₀, hr₀S⟩ v := fun ⟨v, hvS⟩ hadj => by
      cases v with
      | none => exact hvS (by simp [hCeq])
      | some a => exact hvS (by simp [hCeq, hr₀_comp a hadj])
    let c_r0 : HS.ConnectedComponent := HS.connectedComponentMk ⟨some r₀, hr₀S⟩
    -- Any walk in `HS` avoiding `c_r0` lifts to `HS'`!
    have hcomp_ne_r0 : ∀ z : ↥S, HS.connectedComponentMk z ≠ c_r0 → z.1 ≠ some r₀ := fun z hne hz =>
      hne (congrArg HS.connectedComponentMk (Subtype.ext hz))
    have hlift_reach : ∀ z₁ z₂ : ↥S, HS.Reachable z₁ z₂ → ∀ (h1 : z₁.1 ≠ some r₀) (h2 : z₂.1 ≠ some r₀),
        HS'.Reachable ⟨z₁.1, hS_to_S' z₁.1 z₁.2 h1⟩ ⟨z₂.1, hS_to_S' z₂.1 z₂.2 h2⟩ := by
      intro z₁ z₂ ⟨p⟩ hz₁ hz₂
      have haux : ∀ {u v : ↥S}, HS.Walk u v → ∀ (hu : u.1 ≠ some r₀) (hv : v.1 ≠ some r₀),
          HS'.Reachable ⟨u.1, hS_to_S' u.1 u.2 hu⟩ ⟨v.1, hS_to_S' v.1 v.2 hv⟩ := by
        intro u v q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons u m v hum q' ih =>
          intro hu hv
          have hm : m.1 ≠ some r₀ := fun h => hr₀_isol u ((Subtype.ext h.symm : ⟨some r₀, hr₀S⟩ = m) ▸ hum.symm)
          have hadj' : HS'.Adj ⟨u.1, hS_to_S' u.1 u.2 hu⟩ ⟨m.1, hS_to_S' m.1 m.2 hm⟩ := hum
          exact hadj'.reachable.trans (ih hm hv)
      exact haux p hz₁ hz₂
    -- Build surjective map `ψ : {c : HS.ConnectedComponent // c ≠ c_r0} → HS'.ConnectedComponent`!
    let ψ : {c : HS.ConnectedComponent // c ≠ c_r0} → HS'.ConnectedComponent := fun ⟨c, hc⟩ =>
      let z : ↥S := Classical.choose (Quot.exists_rep c)
      have hz_eq : HS.connectedComponentMk z = c := Classical.choose_spec (Quot.exists_rep c)
      HS'.connectedComponentMk ⟨z.1, hS_to_S' z.1 z.2 (hcomp_ne_r0 z (hz_eq.symm ▸ hc))⟩
    have hψ_surj : Function.Surjective ψ := by
      intro c'
      obtain ⟨⟨u, huS'⟩, rfl⟩ := Quot.exists_rep c'
      by_cases huy : u = some y₁
      · let c_w := HS.connectedComponentMk ⟨some w, hwS⟩
        have hcw_ne : c_w ≠ c_r0 := fun h => by
          have hr : HS.Reachable ⟨some r₀, hr₀S⟩ ⟨some w, hwS⟩ := SimpleGraph.ConnectedComponent.exact h.symm
          obtain ⟨p⟩ := hr
          cases p with
          | nil => exact hwr₀ rfl
          | cons hadj _ => exact hr₀_isol _ hadj
        refine ⟨⟨c_w, hcw_ne⟩, ?_⟩
        dsimp only [ψ]
        set z := Classical.choose (Quot.exists_rep c_w)
        have hz_eq : HS.connectedComponentMk z = c_w := Classical.choose_spec (Quot.exists_rep c_w)
        have hrzw : HS.Reachable z ⟨some w, hwS⟩ := SimpleGraph.ConnectedComponent.exact hz_eq
        have hrzw' := hlift_reach z ⟨some w, hwS⟩ hrzw (hcomp_ne_r0 z (hz_eq.symm ▸ hcw_ne)) (fun h => hwr₀ (Option.some.inj h))
        have hwy' : HS'.Adj ⟨some w, hwS'⟩ ⟨u, huS'⟩ := by
          subst huy; exact hy₁w.symm
        exact SimpleGraph.ConnectedComponent.sound (hrzw'.trans hwy'.reachable)
      · obtain ⟨huS, hune_r0⟩ := hS'_to_S u huS' huy
        let c_u := HS.connectedComponentMk ⟨u, huS⟩
        have hcu_ne : c_u ≠ c_r0 := fun h => by
          have hr : HS.Reachable ⟨some r₀, hr₀S⟩ ⟨u, huS⟩ := SimpleGraph.ConnectedComponent.exact h.symm
          obtain ⟨p⟩ := hr
          cases p with
          | nil => exact hune_r0 rfl
          | cons hadj _ => exact hr₀_isol _ hadj
        refine ⟨⟨c_u, hcu_ne⟩, ?_⟩
        dsimp only [ψ]
        set z := Classical.choose (Quot.exists_rep c_u)
        have hz_eq : HS.connectedComponentMk z = c_u := Classical.choose_spec (Quot.exists_rep c_u)
        have hrzu : HS.Reachable z ⟨u, huS⟩ := SimpleGraph.ConnectedComponent.exact hz_eq
        exact SimpleGraph.ConnectedComponent.sound (hlift_reach z ⟨u, huS⟩ hrzu (hcomp_ne_r0 z (hz_eq.symm ▸ hcu_ne)) hune_r0)
    have : Finite HS.ConnectedComponent := Finite.of_surjective HS.connectedComponentMk Quot.exists_rep
    have : Finite HS'.ConnectedComponent := Finite.of_surjective HS'.connectedComponentMk Quot.exists_rep
    let : Fintype HS.ConnectedComponent := Fintype.ofFinite _
    let : Fintype HS'.ConnectedComponent := Fintype.ofFinite _
    have hle1 : Nat.card HS'.ConnectedComponent ≤ Nat.card {c : HS.ConnectedComponent // c ≠ c_r0} :=
      Nat.card_le_card_of_surjective ψ hψ_surj
    have hcard_sub : Nat.card {c : HS.ConnectedComponent // c ≠ c_r0} = Fintype.card HS.ConnectedComponent - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hcard_S : Nat.card HS.ConnectedComponent = Fintype.card HS.ConnectedComponent := Nat.card_eq_fintype_card
    have hpos_S : 0 < Fintype.card HS.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c_r0⟩
    have hmin : Nat.card HS.ConnectedComponent ≤ Nat.card HS'.ConnectedComponent := hminComp C' hC'_cyc hC'_len
    omega
  exact ⟨A, B, hPsp, hAlast, hBhead, hC'_cyc, hC'_len, hpred_mem, hsucc_mem, hy₁_nbhd⟩

/-- **Subcase B1(b), Branch `u = k + 1`**: `G - X_G'` has `k + 1` components (`1` unique non-clique
`Dstar` + `k` cliques in `K_{k+1, k+1} - M`), closed via `ak3_b_le_two_path_cover` + `ak3_stitch_K_k1_k_minus_M`! -/
private lemma ak3_subcaseB1b_u_eq_k1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (_hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno_ham : ¬ HasHamiltonianPath G)
    {X_G' : Finset α} (hXcard : X_G'.card = k + 1)
    {I_G : Finset α} (hIG_card : I_G.card = k + 3) (hIG_disj : Disjoint I_G X_G')
    (hIG_ind : G.IsIndepSet (I_G : Set α))
    (hu_eq : Nat.card (G.induce ((X_G' : Set α)ᶜ)).ConnectedComponent = k + 1) : False := by
  classical
  let GX := G.induce ((X_G' : Set α)ᶜ)
  have : Finite GX.ConnectedComponent := Finite.of_surjective GX.connectedComponentMk Quot.exists_rep
  let : Fintype GX.ConnectedComponent := Fintype.ofFinite _
  have hu : Fintype.card GX.ConnectedComponent = k + 1 := by rwa [Nat.card_eq_fintype_card] at hu_eq
  let K_of : GX.ConnectedComponent → Finset α := fun c =>
    Finset.univ.filter (fun v => ∃ hv : v ∉ X_G', GX.connectedComponentMk ⟨v, hv⟩ = c)
  have hK_ne : ∀ c, (K_of c).Nonempty := fun c => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
  have hK_disjX : ∀ c, Disjoint (K_of c) X_G' := fun c =>
    Finset.disjoint_left.mpr fun v hv => (Finset.mem_filter.mp hv).2.1
  have hK_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (K_of c₁) (K_of c₂) := fun c₁ c₂ hne =>
    Finset.disjoint_left.mpr fun v h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hK_nbhd : ∀ c, ∀ v ∈ K_of c, ∀ w, G.Adj v w → w ∈ K_of c ∨ w ∈ X_G' := fun c v hv w hvw => by
    obtain ⟨_, hvX, hvc⟩ := Finset.mem_filter.mp hv
    by_cases hwX : w ∈ X_G'
    · exact Or.inr hwX
    · have hvw' : GX.Adj ⟨v, hvX⟩ ⟨w, hwX⟩ := hvw
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX,
        (SimpleGraph.ConnectedComponent.sound hvw'.symm.reachable).trans hvc⟩)
  -- Every component touches `≥ k` vertices of `X_G'` (by `κ(G) = k`, since `u = k + 1 ≥ 5 ≥ 2`!).
  have hcomp_deg : ∀ c : GX.ConnectedComponent, k ≤ (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
    intro c
    obtain ⟨c', hc'ne⟩ : ∃ c' : GX.ConnectedComponent, c' ≠ c := by
      obtain ⟨ca, cb, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card GX.ConnectedComponent)
      by_cases h1 : ca = c; exact ⟨cb, h1 ▸ hne.symm⟩; exact ⟨ca, h1⟩
    obtain ⟨w, hwK'⟩ := hK_ne c'
    let S := X_G'.filter (fun x => adjComp G X_G' x c)
    have hsep : ∀ v ∈ K_of c, ∀ u, G.Adj v u → u ∈ K_of c ∨ u ∈ S := fun v hv u hvu => by
      rcases hK_nbhd c v hv u hvu with huK | huX
      · exact Or.inl huK
      · obtain ⟨_, hvX, hvc⟩ := Finset.mem_filter.mp hv
        exact Or.inr (Finset.mem_filter.mpr ⟨huX, ⟨v, hvX⟩, hvc, hvu.symm⟩)
    by_contra hlt
    have hSlt : S.card < vertexConnectivity G := by rw [hκ_eq]; exact Nat.lt_of_not_ge hlt
    have hconnS := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := S) hSlt
    exact ak3_not_connected_of_sep (hK_ne c) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hK_disjX c))
      hsep (fun hm => Finset.disjoint_left.mp (hK_disj c c' hc'ne.symm) hm hwK')
      (fun hm => Finset.disjoint_left.mp (hK_disjX c') hwK' (Finset.filter_subset _ _ hm)) hconnS
  -- By pigeonhole on `I_G` (`card = k + 3 > k + 1`), there is at least one non-clique component `Dstar`!
  obtain ⟨Dstar, hDstar_nc⟩ : ∃ Dstar : GX.ConnectedComponent, ¬ G.IsClique ((K_of Dstar : Finset α) : Set α) := by
    let : Nonempty GX.ConnectedComponent := Fintype.card_pos_iff.mp (by omega)
    let f : α → GX.ConnectedComponent := fun v =>
      if hv : v ∉ X_G' then GX.connectedComponentMk ⟨v, hv⟩ else Classical.arbitrary _
    obtain ⟨u, huI, v, hvI, huv, hfuv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := I_G) (t := Finset.univ) (f := f) (by rw [Finset.card_univ, hu, hIG_card]; omega)
      (fun _ _ => Finset.mem_univ _)
    have huX : u ∉ X_G' := Finset.disjoint_left.mp hIG_disj huI
    have hvX : v ∉ X_G' := Finset.disjoint_left.mp hIG_disj hvI
    simp only [f, huX, hvX] at hfuv
    refine ⟨GX.connectedComponentMk ⟨u, huX⟩, fun hclq => hIG_ind huI hvI huv (hclq ?_ ?_ huv)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hfuv.symm⟩
  -- Helper: `¬ G.IsClique (K_of c)` ↔ `¬ G.IsClique {v | ∃ hv, GX.connectedComponentMk ⟨v, hv⟩ = c}`.
  have hK_eq_set : ∀ c, ((K_of c : Finset α) : Set α) = {v | ∃ hv : v ∉ X_G', GX.connectedComponentMk ⟨v, hv⟩ = c} := by
    intro c; ext v; simp [K_of]
  have hnc_bound := nonClique_component_nbhd_bound G hTree X_G'
  rw [hκ_eq] at hnc_bound
  have hsum_eq : ∑ x ∈ X_G', (compNbhd G X_G' x).card =
      ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
    calc ∑ x ∈ X_G', (compNbhd G X_G' x).card
        = ∑ x ∈ X_G', ∑ c : GX.ConnectedComponent, if adjComp G X_G' x c then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by rw [Finset.sum_boole, Nat.cast_id]; rfl
      _ = ∑ c : GX.ConnectedComponent, ∑ x ∈ X_G', if adjComp G X_G' x c then 1 else 0 := Finset.sum_comm
      _ = ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card :=
          Finset.sum_congr rfl fun c _ => by rw [Finset.sum_boole, Nat.cast_id]
  have hRHS_ge : (k + 1) * k ≤ ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset GX.ConnectedComponent)) (fun c _ => hcomp_deg c)
    simpa [Finset.sum_const, hu, smul_eq_mul] using this
  -- Every `x ∈ X_G'` has `(compNbhd G X_G' x).card ≤ k`!
  have hdeg_le_k : ∀ x ∈ X_G', (compNbhd G X_G' x).card ≤ k := fun x hx => by
    by_cases hD : adjComp G X_G' x Dstar
    · have h1 : (compNbhd G X_G' x).card + (nonCliqueCompNbhd G X_G' x).card ≤ k + 1 := hnc_bound x hx
      have hD_in : Dstar ∈ nonCliqueCompNbhd G X_G' x :=
        mem_nonCliqueCompNbhd.mpr ⟨hD, hK_eq_set Dstar ▸ hDstar_nc⟩
      have hpos : 1 ≤ (nonCliqueCompNbhd G X_G' x).card := Finset.card_pos.mpr ⟨Dstar, hD_in⟩
      omega
    · have hsub : compNbhd G X_G' x ⊆ Finset.univ.erase Dstar := fun c hc =>
        Finset.mem_erase.mpr ⟨fun heq => hD (heq ▸ mem_compNbhd.mp hc), Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hu] at hle; omega
  have hLHS_le : ∑ x ∈ X_G', (compNbhd G X_G' x).card ≤ (k + 1) * k := by
    have := Finset.sum_le_sum (s := X_G') (g := fun _ => k) hdeg_le_k
    simpa [Finset.sum_const, hXcard, smul_eq_mul] using this
  -- **Exact equality everywhere**: every `c` has `deg(c) = k`, every `x ∈ X_G'` has `|compNbhd x| = k`!
  have hsum_exact : ∑ x ∈ X_G', (compNbhd G X_G' x).card = (k + 1) * k := by omega
  have hdeg_eq_k : ∀ x ∈ X_G', (compNbhd G X_G' x).card = k := fun x hx => by
    by_contra hne
    have hlt : (compNbhd G X_G' x).card < k := lt_of_le_of_ne (hdeg_le_k x hx) hne
    have hrest := Finset.sum_le_sum (s := X_G'.erase x) (g := fun _ => k)
      (fun y hy => hdeg_le_k y (Finset.mem_of_mem_erase hy))
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, hXcard, smul_eq_mul, Nat.add_sub_cancel] at hrest
    have htot := Finset.add_sum_erase X_G' (fun y => (compNbhd G X_G' y).card) hx
    rw [hsum_exact] at htot; nlinarith
  have hcomp_eq_k : ∀ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card = k := fun c => by
    by_contra hne
    have hgt : k < (X_G'.filter (fun x => adjComp G X_G' x c)).card := lt_of_le_of_ne (hcomp_deg c) (Ne.symm hne)
    have hrest := Finset.sum_le_sum (s := (Finset.univ : Finset GX.ConnectedComponent).erase c)
      (f := fun _ => k) (fun c' _ => hcomp_deg c')
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hu, smul_eq_mul, Nat.add_sub_cancel] at hrest
    have htot := Finset.add_sum_erase (Finset.univ : Finset GX.ConnectedComponent)
      (fun c' => (X_G'.filter (fun x => adjComp G X_G' x c')).card) (Finset.mem_univ c)
    rw [← hsum_eq, hsum_exact] at htot; nlinarith
  -- **`Dstar` is the UNIQUE non-clique component**!
  have hother_clq : ∀ c : GX.ConnectedComponent, c ≠ Dstar → G.IsClique ((K_of c : Finset α) : Set α) := by
    intro c hcne; by_contra hnc
    let N1 := X_G'.filter (fun x => adjComp G X_G' x Dstar)
    let N2 := X_G'.filter (fun x => adjComp G X_G' x c)
    have hN1 : N1.card = k := hcomp_eq_k Dstar
    have hN2 : N2.card = k := hcomp_eq_k c
    have hN12 : 0 < (N1 ∩ N2).card := by
      have hu_le : (N1 ∪ N2).card ≤ k + 1 := hXcard ▸ Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hinc := Finset.card_union_add_card_inter N1 N2; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hN12
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    have hxX : x ∈ X_G' := (Finset.mem_filter.mp hx1).1
    have hD1 : Dstar ∈ nonCliqueCompNbhd G X_G' x := mem_nonCliqueCompNbhd.mpr ⟨(Finset.mem_filter.mp hx1).2, hK_eq_set Dstar ▸ hDstar_nc⟩
    have hD2 : c ∈ nonCliqueCompNbhd G X_G' x := mem_nonCliqueCompNbhd.mpr ⟨(Finset.mem_filter.mp hx2).2, hK_eq_set c ▸ hnc⟩
    have hnc2 : 2 ≤ (nonCliqueCompNbhd G X_G' x).card := Finset.one_lt_card.mpr ⟨Dstar, hD1, c, hD2, hcne.symm⟩
    have hbd : (compNbhd G X_G' x).card + (nonCliqueCompNbhd G X_G' x).card ≤ k + 1 := hnc_bound x hxX
    have hdeq := hdeg_eq_k x hxX
    omega
  -- Every `c` misses a UNIQUE `miss c ∈ X_G'`, and `miss` is a BIJECTION `GX.ConnectedComponent → X_G'`!
  have hex_miss : ∀ c : GX.ConnectedComponent, ∃! x, x ∈ X_G' ∧ ¬ adjComp G X_G' x c := fun c => by
    have hcard1 : (X_G' \ X_G'.filter (fun x => adjComp G X_G' x c)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hXcard, hcomp_eq_k c]; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨x, ?_, fun y hy => ?_⟩
    · have hxm : x ∈ X_G' \ X_G'.filter (fun x => adjComp G X_G' x c) := hx_eq.symm ▸ Finset.mem_singleton_self x
      obtain ⟨hxX, hxnot⟩ := Finset.mem_sdiff.mp hxm
      exact ⟨hxX, fun h => hxnot (Finset.mem_filter.mpr ⟨hxX, h⟩)⟩
    · have hym : y ∈ X_G' \ X_G'.filter (fun x => adjComp G X_G' x c) :=
        Finset.mem_sdiff.mpr ⟨hy.1, fun h => hy.2 (Finset.mem_filter.mp h).2⟩
      exact Finset.mem_singleton.mp (hx_eq ▸ hym)
  let miss : GX.ConnectedComponent → α := fun c => (hex_miss c).choose
  have hmiss_spec : ∀ c, miss c ∈ X_G' ∧ ¬ adjComp G X_G' (miss c) c := fun c => (hex_miss c).choose_spec.1
  have hmiss_uniq : ∀ c x, x ∈ X_G' → ¬ adjComp G X_G' x c → x = miss c := fun c x hx hna =>
    (hex_miss c).choose_spec.2 x ⟨hx, hna⟩
  have hmiss_inj : Function.Injective miss := by
    intro c₁ c₂ hEq
    by_contra hne
    let x := miss c₁
    have hxX : x ∈ X_G' := (hmiss_spec c₁).1
    have hna1 : ¬ adjComp G X_G' x c₁ := (hmiss_spec c₁).2
    have hna2 : ¬ adjComp G X_G' x c₂ := by simp only [x, hEq]; exact (hmiss_spec c₂).2
    have hsub : compNbhd G X_G' x ⊆ (Finset.univ.erase c₁).erase c₂ := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => hna2 (h ▸ mem_compNbhd.mp hc),
        Finset.mem_erase.mpr ⟨fun h => hna1 (h ▸ mem_compNbhd.mp hc), Finset.mem_univ _⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hu, hdeg_eq_k x hxX] at hle
    omega
  have hmiss_img : Finset.univ.image miss = X_G' := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact (hmiss_spec c).1)
    (by rw [Finset.card_image_of_injective _ hmiss_inj, Finset.card_univ, hu, hXcard])
  have hadj_iff_ne_miss : ∀ x ∈ X_G', ∀ c : GX.ConnectedComponent, adjComp G X_G' x c ↔ x ≠ miss c := fun x hx c => by
    constructor
    · intro h heq; exact (hmiss_spec c).2 (heq ▸ h)
    · intro hne; by_contra hna; exact hne (hmiss_uniq c x hx hna)
  -- Setup `x₀ := miss Dstar`, `X_D := X_G'.erase x₀`, and `D := K_of Dstar`!
  let x₀ := miss Dstar
  have hx₀ : x₀ ∈ X_G' := (hmiss_spec Dstar).1
  let X_D := X_G'.erase x₀
  have hXD_card : X_D.card = k := by rw [Finset.card_erase_of_mem hx₀, hXcard]; omega
  -- Enumerate `X_D` as `xs₀ : Fin k → α` and lift to components `comp_of : Fin k → GX.ConnectedComponent`!
  let eXD : Fin k ≃ ↥(X_D : Set α) := (Fintype.equivFinOfCardEq (by simp [hXD_card])).symm
  let xs₀ : Fin k → α := fun i => (eXD i).1
  have hxs₀_inj : Function.Injective xs₀ := fun i j hij => eXD.injective (Subtype.ext hij)
  have hxs₀_mem : ∀ i, xs₀ i ∈ X_D := fun i => (eXD i).2
  have hcomp_of_ex : ∀ x ∈ X_D, ∃ c : GX.ConnectedComponent, c ≠ Dstar ∧ miss c = x := fun x hx => by
    obtain ⟨hxne, hxX⟩ := Finset.mem_erase.mp hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hmiss_img.symm ▸ hxX)
    exact ⟨c, fun h => hxne (congrArg miss h), rfl⟩
  let comp_of : ∀ x, x ∈ X_D → GX.ConnectedComponent := fun x hx => (hcomp_of_ex x hx).choose
  have hcomp_of_ne : ∀ x (hx : x ∈ X_D), comp_of x hx ≠ Dstar := fun x hx => (hcomp_of_ex x hx).choose_spec.1
  have hcomp_of_miss : ∀ x (hx : x ∈ X_D), miss (comp_of x hx) = x := fun x hx => (hcomp_of_ex x hx).choose_spec.2
  -- Prove `b(x, K_of Dstar) ≤ 2` for every `x ∈ X_D`, and apply `ak3_b_le_two_path_cover`!
  have hDconn : (G.induce ((K_of Dstar : Finset α) : Set α)).Connected := by
    obtain ⟨d₀, hd₀⟩ := hK_ne Dstar
    have : Nonempty ↥((K_of Dstar : Finset α) : Set α) := ⟨⟨d₀, hd₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    obtain ⟨_, huX, huc⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hvX, hvc⟩ := Finset.mem_filter.mp hv
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ :=
      exists_nodup_chain_in_set_bj (SimpleGraph.ConnectedComponent.exact (huc.trans hvc.symm))
    have hWh' : W.head hWne = u := hWh
    have hWl' : W.getLast hWne = v := hWl
    have hW_in : ∀ w ∈ W, w ∈ K_of Dstar := fun w hw => by
      have hwX : w ∉ X_G' := hWsub w hw
      have hr : GX.Reachable ⟨u, huX⟩ ⟨w, hwX⟩ :=
        CaseACore.ak3_reachable_induce_mem_of_chain (S := ((X_G' : Finset α) : Set α)ᶜ) hWch hWsub (hWh' ▸ List.head_mem hWne) hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, (SimpleGraph.ConnectedComponent.sound hr.symm).trans huc⟩
    exact CaseACore.ak3_reachable_induce_mem_of_chain (S := ((K_of Dstar : Finset α) : Set α)) hWch hW_in
      (hWh' ▸ List.head_mem hWne) (hWl' ▸ List.getLast_mem hWne)
  have hD_nbhd : ∀ d ∈ K_of Dstar, ∀ w, G.Adj d w → w ∈ K_of Dstar ∨ w ∈ X_D := fun d hd w hdw => by
    rcases hK_nbhd Dstar d hd w hdw with hwD | hwX
    · exact Or.inl hwD
    · refine Or.inr (Finset.mem_erase.mpr ⟨fun h => ?_, hwX⟩)
      obtain ⟨_, hdX, hdc⟩ := Finset.mem_filter.mp hd
      exact (hmiss_spec Dstar).2 ⟨⟨d, hdX⟩, hdc, by simpa [x₀, h] using hdw.symm⟩
  have hsep_ge_k : ∀ A S : Finset α, A ⊆ K_of Dstar → A.Nonempty → S ⊆ K_of Dstar ∪ X_D → Disjoint A S →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ S) → k ≤ S.card := by
    intro A S hAD hAne hSsub hdisjAS hsep
    let c0 := comp_of (xs₀ ⟨0, by omega⟩) (hxs₀_mem _)
    obtain ⟨w, hwK0⟩ := hK_ne c0
    have hw_notA : w ∉ A := fun h => Finset.disjoint_left.mp (hK_disj c0 Dstar (hcomp_of_ne (xs₀ ⟨0, by omega⟩) (hxs₀_mem _))) hwK0 (hAD h)
    have hw_notS : w ∉ S := fun h => by
      rcases Finset.mem_union.mp (hSsub h) with hD | hXD
      · exact Finset.disjoint_left.mp (hK_disj c0 Dstar (hcomp_of_ne (xs₀ ⟨0, by omega⟩) (hxs₀_mem _))) hwK0 hD
      · exact Finset.disjoint_left.mp (hK_disjX c0) hwK0 (Finset.mem_of_mem_erase hXD)
    by_contra hlt
    exact ak3_not_connected_of_sep hAne hdisjAS hsep hw_notA hw_notS
      (connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := S) (by omega))
  have hsee_D : ∀ x ∈ X_D, ∃ d ∈ K_of Dstar, G.Adj x d := fun x hx => by
    obtain ⟨hxne, hxX⟩ := Finset.mem_erase.mp hx
    obtain ⟨⟨d, hdX⟩, hdc, hxd⟩ := (hadj_iff_ne_miss x hxX Dstar).mpr hxne
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdX, hdc⟩, hxd⟩
  have hb2 : ∀ x ∈ X_D, ∀ T : Finset α, T ⊆ K_of Dstar →
      (G.induce ((insert x T : Finset α) : Set α)).IsTree → T.card ≤ 2 := by
    intro x hxD T hTD hTtree
    obtain ⟨hxne, hxX⟩ := Finset.mem_erase.mp hxD
    -- Pick one neighbor of `x` in each of the `k - 1` clique components `comp_of y` (`y ∈ X_D.erase x`)!
    have hpick : ∀ y (hy : y ∈ X_D.erase x), ∃ w ∈ K_of (comp_of y (Finset.mem_of_mem_erase hy)), G.Adj x w := fun y hy => by
      obtain ⟨hyne, hyD⟩ := Finset.mem_erase.mp hy
      have hadj : adjComp G X_G' x (comp_of y (Finset.mem_of_mem_erase hy)) :=
        (hadj_iff_ne_miss x hxX _).mpr (by rw [hcomp_of_miss y (Finset.mem_of_mem_erase hy)]; exact hyne.symm)
      obtain ⟨⟨w, hwX⟩, hwc, hxw⟩ := hadj
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hwc⟩, hxw⟩
    let pick : (X_D.erase x) → α := fun ⟨y, hy⟩ => (hpick y hy).choose
    let L : Finset α := Finset.univ.image pick
    have hpick_mem : ∀ p : (X_D.erase x), pick p ∈ K_of (comp_of p.1 (Finset.mem_of_mem_erase p.2)) ∧ G.Adj x (pick p) :=
      fun p => (hpick p.1 p.2).choose_spec
    have hpick_inj : Function.Injective pick := by
      intro p₁ p₂ heq
      by_contra hne
      have hne_val : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have hne_c : comp_of p₁.1 (Finset.mem_of_mem_erase p₁.2) ≠ comp_of p₂.1 (Finset.mem_of_mem_erase p₂.2) :=
        fun hc => hne_val (by rw [← hcomp_of_miss p₁.1 (Finset.mem_of_mem_erase p₁.2), ← hcomp_of_miss p₂.1 (Finset.mem_of_mem_erase p₂.2), hc])
      exact Finset.disjoint_left.mp (hK_disj _ _ hne_c) (hpick_mem p₁).1 (heq ▸ (hpick_mem p₂).1)
    have hLcard : L.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem hxD, hXD_card]
    have hdisjLT : Disjoint L (insert x T) := Finset.disjoint_left.mpr fun w hwL hwIT => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hwL
      rcases Finset.mem_insert.mp hwIT with heq | hwT
      · exact Finset.disjoint_left.mp (hK_disjX _) (hpick_mem p).1 (heq ▸ hxX)
      · exact Finset.disjoint_left.mp (hK_disj (comp_of p.1 (Finset.mem_of_mem_erase p.2)) Dstar (hcomp_of_ne p.1 (Finset.mem_of_mem_erase p.2))) (hpick_mem p).1 (hTD hwT)
    have hLind : G.IsIndepSet (L : Set α) := by
      intro u hu v hv huv hadj
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hv
      have hne_val : p₁.1 ≠ p₂.1 := fun h => huv (congrArg pick (Subtype.ext h))
      have hne_c : comp_of p₁.1 (Finset.mem_of_mem_erase p₁.2) ≠ comp_of p₂.1 (Finset.mem_of_mem_erase p₂.2) :=
        fun hc => hne_val (by rw [← hcomp_of_miss p₁.1 (Finset.mem_of_mem_erase p₁.2), ← hcomp_of_miss p₂.1 (Finset.mem_of_mem_erase p₂.2), hc])
      rcases hK_nbhd _ (pick p₁) (hpick_mem p₁).1 (pick p₂) hadj with h1 | h2
      · exact Finset.disjoint_left.mp (hK_disj _ _ hne_c) h1 (hpick_mem p₂).1
      · exact Finset.disjoint_left.mp (hK_disjX _) (hpick_mem p₂).1 h2
    have hL_adj : ∀ w ∈ L, G.Adj x w := fun w hw => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw; exact (hpick_mem p).2
    have hL_noT : ∀ w ∈ L, ∀ u ∈ T, ¬ G.Adj w u := fun w hw u huT hwu => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
      rcases hK_nbhd _ (pick p) (hpick_mem p).1 u hwu with h1 | h2
      · exact Finset.disjoint_left.mp (hK_disj (comp_of p.1 (Finset.mem_of_mem_erase p.2)) Dstar (hcomp_of_ne p.1 (Finset.mem_of_mem_erase p.2))) h1 (hTD huT)
      · exact Finset.disjoint_left.mp (hK_disjX Dstar) (hTD huT) h2
    have hx_notT : x ∉ T := fun h => Finset.disjoint_left.mp (hK_disjX Dstar) (hTD h) hxX
    have hle := ak3_tree_attach_leaves hTtree hx_notT hdisjLT hLind hL_adj hL_noT
    rw [hLcard] at hle; omega
  -- Helper to stitch via `ak3_stitch_K_k1_k_minus_M` for ANY bijection `xs : Fin k → α` of `X_D`!
  have hstitch : ∀ (xs : Fin k → α), Function.Injective xs → (∀ i, xs i ∈ X_D) →
      ((∃ (Q : List α) (hQ : Q ≠ []), Q.Nodup ∧ Q.IsChain G.Adj ∧
          (∀ v, v ∈ Q ↔ v ∈ K_of Dstar) ∧ G.Adj (xs ⟨0, by omega⟩) (Q.head hQ)) ∨
       (∃ (Q₁ Q₂ : List α) (h₁ : Q₁ ≠ []) (h₂ : Q₂ ≠ []),
          Q₁.Nodup ∧ Q₂.Nodup ∧ Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧
          (∀ v, v ∈ Q₁ → v ∉ Q₂) ∧ (∀ v, (v ∈ Q₁ ∨ v ∈ Q₂) ↔ v ∈ K_of Dstar) ∧
          G.Adj (xs ⟨0, by omega⟩) (Q₁.head h₁) ∧ G.Adj (xs ⟨k - 1, by omega⟩) (Q₂.head h₂))) → False := by
    intro xs hxs_inj hxs_mem hcover
    let C : Fin k → Finset α := fun i => K_of (comp_of (xs i) (hxs_mem i))
    have hC_ne : ∀ i, (C i).Nonempty := fun i => hK_ne _
    have hC_clq : ∀ i, G.IsClique ((C i : Finset α) : Set α) := fun i => hother_clq _ (hcomp_of_ne (xs i) (hxs_mem i))
    have hC_disjX : ∀ i, Disjoint (C i) X_G' := fun i => hK_disjX _
    have hC_disjD : ∀ i, Disjoint (C i) (K_of Dstar) := fun i => hK_disj _ Dstar (hcomp_of_ne (xs i) (hxs_mem i))
    have hC_pair : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j hij =>
      hK_disj _ _ (fun hc => hij (hxs_inj (by rw [← hcomp_of_miss (xs i) (hxs_mem i), ← hcomp_of_miss (xs j) (hxs_mem j), hc])))
    have hxs_img : Finset.univ.image xs = X_D := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hxs_mem i)
      (by rw [Finset.card_image_of_injective _ hxs_inj, Finset.card_univ, Fintype.card_fin, hXD_card])
    have hX_cov : ∀ x ∈ X_G', x = x₀ ∨ ∃ i : Fin k, xs i = x := fun x hx => by
      by_cases h : x = x₀
      · exact Or.inl h
      · have hxD : x ∈ X_D := Finset.mem_erase.mpr ⟨h, hx⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hxs_img.symm ▸ hxD)
        exact Or.inr ⟨i, hi⟩
    have hcov_all : ∀ v : α, v ∈ X_G' ∨ v ∈ K_of Dstar ∨ ∃ i, v ∈ C i := fun v => by
      by_cases hvX : v ∈ X_G'
      · exact Or.inl hvX
      · let c := GX.connectedComponentMk ⟨v, hvX⟩
        by_cases hcD : c = Dstar
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hcD⟩))
        · have hmiss_D : miss c ∈ X_D := Finset.mem_erase.mpr ⟨fun h => hcD (hmiss_inj h), (hmiss_spec c).1⟩
          obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (hxs_img.symm ▸ hmiss_D)
          have hceq : comp_of (xs i) (hxs_mem i) = c := hmiss_inj ((hcomp_of_miss (xs i) (hxs_mem i)).trans hi_eq)
          exact Or.inr (Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hceq.symm⟩⟩)
    have hbridge : ∀ (i : Fin k) (x_a x_b : α), x_a ∈ X_G' → x_b ∈ X_G' → x_a ≠ x_b →
        x_a ≠ xs i → x_b ≠ xs i →
        ∃ (L : List α) (hL : L ≠ []), L.Nodup ∧ L.IsChain G.Adj ∧ (∀ v, v ∈ L ↔ v ∈ C i) ∧
          G.Adj x_a (L.head hL) ∧ G.Adj (L.getLast hL) x_b := by
      intro i x_a x_b hxaX hxbX hxab hxa_ne hxb_ne
      have hsee : ∀ y ∈ X_G', y ≠ xs i → ∃ v ∈ C i, G.Adj y v := fun y hyX hy_ne => by
        obtain ⟨⟨v, hvX⟩, hvc, hyv⟩ := (hadj_iff_ne_miss y hyX (comp_of (xs i) (hxs_mem i))).mpr (by
          rw [hcomp_of_miss (xs i) (hxs_mem i)]; exact hy_ne)
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hvc⟩, hyv⟩
      obtain ⟨va, hva, hxava⟩ := hsee x_a hxaX hxa_ne
      obtain ⟨vb, hvb, hxbvb⟩ := hsee x_b hxbX hxb_ne
      by_cases hcard1 : (C i).card = 1
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
        have hva' : va = v := Finset.mem_singleton.mp (hv_eq ▸ hva)
        have hvb' : vb = v := Finset.mem_singleton.mp (hv_eq ▸ hvb)
        exact ⟨[v], List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v,
          fun w => by rw [List.mem_singleton, hv_eq, Finset.mem_singleton],
          by simpa [hva'] using hxava, by simpa [hvb'] using hxbvb.symm⟩
      · have hcard2 : 2 ≤ (C i).card := by have := Finset.card_pos.mpr (hC_ne i); omega
        let c := comp_of (xs i) (hxs_mem i)
        let X_c := X_G'.erase (xs i)
        have hXc_card : X_c.card = k := by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (hxs_mem i)), hXcard]; omega
        have hNc : ∀ v ∈ C i, ∀ w, G.Adj v w → w ∈ C i ∨ w ∈ X_c := fun v hv w hvw => by
          rcases hK_nbhd c v hv w hvw with hwC | hwX
          · exact Or.inl hwC
          · refine Or.inr (Finset.mem_erase.mpr ⟨fun h => ?_, hwX⟩)
            obtain ⟨_, hvX, hvc⟩ := Finset.mem_filter.mp hv
            exact (hmiss_spec c).2 (by rw [hcomp_of_miss (xs i) (hxs_mem i)]; exact ⟨⟨v, hvX⟩, hvc, h ▸ hvw.symm⟩)
        have hxa_c : x_a ∈ X_c := Finset.mem_erase.mpr ⟨hxa_ne, hxaX⟩
        have hxb_c : x_b ∈ X_c := Finset.mem_erase.mpr ⟨hxb_ne, hxbX⟩
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12, hxa1, hxb2⟩ := ak3_exists_two_entry_in_comp (k := k)
          (le_of_eq hκ_eq.symm) hcard2 (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hC_disjX i))
          hXc_card hNc hxa_c hxb_c hxab ⟨va, hva, hxava⟩ ⟨vb, hvb, hxbvb⟩
        obtain ⟨L, hLne, hLnd, hLch, hLmem, _, hLh, hLl⟩ := ak3_clique_ham_between (hC_clq i) hu₁ hu₂ hu12
        exact ⟨L, hLne, hLnd, hLch, hLmem, hLh.symm ▸ hxa1, (hLl.symm ▸ hxb2).symm⟩
    exact hno_ham (ak3_stitch_K_k1_k_minus_M hk4 hx₀ hxs_inj hxs_mem hX_cov
      hC_pair hC_disjX hC_disjD (hK_disjX Dstar) hcov_all hbridge hcover)
  -- Apply `ak3_b_le_two_path_cover` and permute `xs₀` via `Equiv.swap` to align `x₁` (and `x₂`)!
  rcases ak3_b_le_two_path_cover hk4 (hK_ne Dstar) hDconn hXD_card
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hK_disjX Dstar)) hD_nbhd hsep_ge_k hsee_D hb2 with
      ⟨Q, hQne, x₁, hx1D, hQnd, hQch, hQmem, hQadj⟩ |
      ⟨Q₁, Q₂, hQ1ne, hQ2ne, x₁, x₂, hx1D, hx2D, hx12, hQ1nd, hQ2nd, hQ1ch, hQ2ch, hQ12disj, hQ12mem, hQ1adj, hQ2adj⟩
  · let i₁ : Fin k := eXD.symm ⟨x₁, hx1D⟩
    let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ i₁
    have h0 : xs₀ (σ ⟨0, by omega⟩) = x₁ := by simp [σ, xs₀, i₁]
    exact hstitch (xs₀ ∘ σ) (hxs₀_inj.comp σ.injective) (fun i => hxs₀_mem (σ i))
      (Or.inl ⟨Q, hQne, hQnd, hQch, hQmem, by simpa only [Function.comp_apply, h0] using hQadj⟩)
  · let i₁ : Fin k := eXD.symm ⟨x₁, hx1D⟩
    let i₂ : Fin k := eXD.symm ⟨x₂, hx2D⟩
    have hi12 : i₁ ≠ i₂ := fun h => hx12 (congrArg Subtype.val (eXD.symm.injective h))
    let σ₁ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ i₁
    let j₂ : Fin k := σ₁.symm i₂
    have hj2_ne0 : j₂ ≠ ⟨0, by omega⟩ := fun h => hi12 (by
      have := congrArg σ₁ h; simp only [j₂, Equiv.apply_symm_apply, σ₁, Equiv.swap_apply_left] at this; exact this.symm)
    let σ₂ : Equiv.Perm (Fin k) := Equiv.swap ⟨k - 1, by omega⟩ j₂
    let σ : Equiv.Perm (Fin k) := σ₂.trans σ₁
    have h0_ne_last : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 : xs₀ (σ ⟨0, by omega⟩) = x₁ := by
      have hσ2_0 : σ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_of_ne_of_ne h0_ne_last hj2_ne0.symm
      simp only [σ, Equiv.trans_apply, hσ2_0, σ₁, Equiv.swap_apply_left, xs₀, i₁, Equiv.apply_symm_apply]
    have hl : xs₀ (σ ⟨k - 1, by omega⟩) = x₂ := by
      simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left, j₂, Equiv.apply_symm_apply, xs₀, i₂, Equiv.apply_symm_apply]
    exact hstitch (xs₀ ∘ σ) (hxs₀_inj.comp σ.injective) (fun i => hxs₀_mem (σ i))
      (Or.inr ⟨Q₁, Q₂, hQ1ne, hQ2ne, hQ1nd, hQ2nd, hQ1ch, hQ2ch, hQ12disj, hQ12mem,
        by simpa only [Function.comp_apply, h0] using hQ1adj, by simpa only [Function.comp_apply, hl] using hQ2adj⟩)

/-- **Subcase B1(b), Branch `u ≤ k`**: constructs virtual graph `G_virt` (adding `{r₀, x_new}`,
deleting `{y₁, x_new}`), verifies `PathCore.hnoLong` unconditionally via the 2 detour formulas,
and closes via `CaseACore.ca_false` with `y_exc := some y₁`! -/
private lemma ak3_subcaseB1b_u_le_k {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hκ_eq : vertexConnectivity G = k)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    {P₀ : List α} (hP₀_nd : P₀.Nodup) (hP₀_ch : P₀.IsChain G.Adj) (hP₀_len2 : 2 ≤ P₀.length)
    (hnoLong_G : ∀ Q : List α, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length)
    {r₀ y₁ x_new : α} {X_G X_G' : Finset α}
    (hr₀_notP₀ : r₀ ∉ P₀) (hXcard : X_G'.card = k + 1)
    (hX'_eq : X_G' = insert x_new X_G) (hxnew_notX : x_new ∉ X_G)
    (hX'_sub : X_G' ⊆ P₀.toFinset)
    (hr₀_adj : ∀ u, G.Adj r₀ u ↔ u ∈ X_G)
    (hy₁_mem : y₁ ∈ P₀) (hy₁_notX' : y₁ ∉ X_G') (hy₁_xnew : G.Adj y₁ x_new)
    (hy₁_nbhd : ∀ u, G.Adj y₁ u → u ∈ X_G')
    (hP₀_sp : ∃ A B : List α, P₀ = A ++ y₁ :: B ∧ (∀ hA : A ≠ [], A.getLast hA ∈ X_G) ∧ (∀ hB : B ≠ [], B.head hB ∈ X_G))
    (hu_le_k : Nat.card (G.induce ((X_G' : Set α)ᶜ)).ConnectedComponent ≤ k) : False := by
  classical
  have hr₀_notX' : r₀ ∉ X_G' := fun h => hr₀_notP₀ (List.mem_toFinset.mp (hX'_sub h))
  have hr₀_ne_xnew : r₀ ≠ x_new := fun h => hr₀_notX' (h ▸ hX'_eq.symm ▸ Finset.mem_insert_self _ _)
  have hy₁_ne_r₀ : y₁ ≠ r₀ := fun h => hr₀_notP₀ (h ▸ hy₁_mem)
  have hy₁_ne_xnew : y₁ ≠ x_new := hy₁_xnew.ne
  let G_virt : SimpleGraph α := {
    Adj := fun u v =>
      (u = r₀ ∧ v = x_new) ∨ (u = x_new ∧ v = r₀) ∨
      (G.Adj u v ∧ ¬ ((u = y₁ ∧ v = x_new) ∨ (u = x_new ∧ v = y₁)))
    symm := ⟨fun u v h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hG, hno⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨hG.symm, fun h' => hno (by rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)⟩)⟩
    loopless := ⟨fun u h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hG, _⟩
      · exact hr₀_ne_xnew (h1.symm.trans h2)
      · exact hr₀_ne_xnew (h2.symm.trans h1)
      · exact G.loopless.irrefl u hG⟩
  }
  have hr₀_adj_virt : ∀ u, G_virt.Adj r₀ u ↔ u ∈ X_G' := fun u => by
    rw [hX'_eq, Finset.mem_insert]; constructor
    · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hG, _⟩)
      · exact Or.inl rfl
      · exact (hr₀_ne_xnew h1).elim
      · exact Or.inr ((hr₀_adj u).mp hG)
    · rintro (rfl | huX)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨(hr₀_adj u).mpr huX, fun h => by
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hy₁_ne_r₀ h1.symm; exact hr₀_ne_xnew h1⟩)
  have hGvirt_off_xnew : ∀ u v, u ≠ x_new → v ≠ x_new → (G_virt.Adj u v ↔ G.Adj u v) := fun u v hu hv => by
    constructor
    · rintro (⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨hG, _⟩)
      · exact (hv rfl).elim
      · exact (hu rfl).elim
      · exact hG
    · intro hG
      exact Or.inr (Or.inr ⟨hG, fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hv h2; exact hu h1⟩)
  -- `P₀` is a `G_virt`-chain because `y₁` is flanked by `X_G ∌ x_new` in `P₀`!
  have hP₀_ch_virt : P₀.IsChain G_virt.Adj := by
    obtain ⟨A, B, hPsp, hAlast, hBhead⟩ := hP₀_sp
    have hPnd_sp := List.nodup_append.mp (hPsp ▸ hP₀_nd)
    have hPnd_c := List.nodup_cons.mp hPnd_sp.2.1
    have hlift_no_y1 : ∀ L : List α, y₁ ∉ L → L.IsChain G.Adj → L.IsChain G_virt.Adj := fun L hyL hLch => by
      induction L with
      | nil => exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => exact List.isChain_singleton a
        | cons b s =>
          obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
          refine List.isChain_cons_cons.mpr ⟨Or.inr (Or.inr ⟨hab, fun h => ?_⟩),
            ih (fun hm => hyL (List.mem_cons_of_mem _ hm)) hrest⟩
          rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hyL List.mem_cons_self
          · exact hyL (List.mem_cons_of_mem _ List.mem_cons_self)
    have hAch : A.IsChain G_virt.Adj := hlift_no_y1 A (fun hm => hPnd_sp.2.2 y₁ hm y₁ List.mem_cons_self rfl)
      (isChain_of_append_l_bj (hPsp ▸ hP₀_ch))
    have hBch : B.IsChain G_virt.Adj := hlift_no_y1 B hPnd_c.1
      (List.isChain_cons.mp (isChain_of_append_r_bj (hPsp ▸ hP₀_ch))).2
    have hyBch : (y₁ :: B).IsChain G_virt.Adj := by
      cases hB : B with
      | nil => exact List.isChain_singleton y₁
      | cons b bs =>
        have hbX : b ∈ X_G := by simpa [hB] using hBhead (by simp [hB])
        have hb_ne : b ≠ x_new := fun h => hxnew_notX (h ▸ hbX)
        have hyb : G.Adj y₁ b := (List.isChain_cons_cons.mp (hB ▸ isChain_of_append_r_bj (hPsp ▸ hP₀_ch))).1
        exact List.isChain_cons_cons.mpr ⟨(hGvirt_off_xnew y₁ b hy₁_ne_xnew hb_ne).mpr hyb, hB ▸ hBch⟩
    rw [hPsp]
    refine isChain_append_adj_of hAch hyBch (fun hA _ => ?_)
    have haX : A.getLast hA ∈ X_G := hAlast hA
    have ha_ne : A.getLast hA ≠ x_new := fun h => hxnew_notX (h ▸ haX)
    have hAy : G.Adj (A.getLast hA) y₁ := by
      have h1 := hPsp ▸ hP₀_ch
      have hA_eq : A = A.dropLast ++ [A.getLast hA] := (List.dropLast_append_getLast hA).symm
      rw [hA_eq, List.append_assoc, List.singleton_append] at h1
      exact (List.isChain_cons_cons.mp (isChain_of_append_r_bj h1)).1
    rw [List.head_cons]; exact (hGvirt_off_xnew _ _ ha_ne hy₁_ne_xnew).mpr hAy
  -- Helper: any `G_virt`-chain avoiding `{r₀, x_new}` as an edge is a `G`-chain!
  have hlift_no_rx : ∀ L : List α, (r₀ ∉ L ∨ x_new ∉ L) → L.IsChain G_virt.Adj → L.IsChain G.Adj := fun L hno hLch => by
    induction L with
    | nil => exact List.isChain_nil
    | cons a t ih =>
      cases t with
      | nil => exact List.isChain_singleton a
      | cons b s =>
        obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
        have habG : G.Adj a b := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hG, _⟩
          · rcases hno with h | h; exact (h List.mem_cons_self).elim; exact (h (List.mem_cons_of_mem _ List.mem_cons_self)).elim
          · rcases hno with h | h; exact (h (List.mem_cons_of_mem _ List.mem_cons_self)).elim; exact (h List.mem_cons_self).elim
          · exact hG
        exact List.isChain_cons_cons.mpr ⟨habG, ih (by
          rcases hno with h | h
          · exact Or.inl (fun hm => h (List.mem_cons_of_mem _ hm))
          · exact Or.inr (fun hm => h (List.mem_cons_of_mem _ hm))) hrest⟩
  -- Prove `PathCore.hnoLong` unconditionally for `G_virt` via the 2 detour formulas!
  have hnoLong_virt : ∀ Q : List α, Q.Nodup → Q.IsChain G_virt.Adj →
      (r₀ ∉ Q ∨ P₀.toFinset ⊆ Q.toFinset) → Q.length ≤ P₀.length := by
    -- Helper when `Q = A ++ x_new :: r₀ :: B`!
    have hdetour : ∀ A B : List α, (A ++ x_new :: r₀ :: B).Nodup →
        (A ++ x_new :: r₀ :: B).IsChain G_virt.Adj →
        y₁ ∈ A ++ x_new :: r₀ :: B → (A ++ x_new :: r₀ :: B).length ≤ P₀.length := by
      intro A B hQnd hQch hy₁Q
      have hnd1 := List.nodup_append.mp hQnd
      have hnd2 := List.nodup_cons.mp hnd1.2.1
      have hnd3 := List.nodup_cons.mp hnd2.2
      have hxnew_notA : x_new ∉ A := fun h => hnd1.2.2 x_new h x_new List.mem_cons_self rfl
      have hr₀_notA : r₀ ∉ A := fun h => hnd1.2.2 r₀ h r₀ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      have hxnew_notB : x_new ∉ B := fun h => hnd2.1 (List.mem_cons_of_mem _ h)
      have hr₀_notB : r₀ ∉ B := hnd3.1
      have hA_chG : A.IsChain G.Adj := hlift_no_rx A (Or.inl hr₀_notA) (isChain_of_append_l_bj hQch)
      have hB_chG : B.IsChain G.Adj := hlift_no_rx B (Or.inl hr₀_notB)
        (List.isChain_cons.mp (List.isChain_cons.mp (isChain_of_append_r_bj hQch)).2).2
      have hAx_chG : (A ++ [x_new]).IsChain G.Adj := by
        have hch1 : (A ++ [x_new]).IsChain G_virt.Adj := by
          have : A ++ x_new :: r₀ :: B = (A ++ [x_new]) ++ (r₀ :: B) := by simp
          exact isChain_of_append_l_bj (this ▸ hQch)
        exact hlift_no_rx (A ++ [x_new]) (Or.inl (fun h => by
          rcases List.mem_append.mp h with h1 | h2
          · exact hr₀_notA h1
          · exact hr₀_ne_xnew (List.mem_singleton.mp h2))) hch1
      have hrB_chG : (r₀ :: B).IsChain G.Adj := hlift_no_rx (r₀ :: B)
        (Or.inr (fun h => by rcases List.mem_cons.mp h with h1 | h2; exact hr₀_ne_xnew h1.symm; exact hxnew_notB h2))
        (List.isChain_cons.mp (isChain_of_append_r_bj hQch)).2
      rcases List.mem_append.mp hy₁Q with hy₁A | hy₁rest
      · -- Subcase 2a (`y₁ ∈ A`): `A = A₁ ++ y₁ :: A₂`, `A₂ ≠ []`, `Q' := (A₁ ++ [y₁]) ++ (x_new :: A₂.reverse) ++ (r₀ :: B)`!
        obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hy₁A
        have hA2_ne : A₂ ≠ [] := by
          intro h0; subst h0
          have h1 : (A₁ ++ [y₁]) ++ x_new :: r₀ :: B = A₁ ++ y₁ :: x_new :: r₀ :: B := by simp
          have hyx : G_virt.Adj y₁ x_new := (List.isChain_cons_cons.mp (isChain_of_append_r_bj (h1 ▸ hQch))).1
          rcases hyx with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, hno⟩
          · exact hy₁_ne_r₀ h1'
          · exact hy₁_ne_xnew h1'
          · exact hno (Or.inl ⟨rfl, rfl⟩)
        have hndA1 := List.nodup_append.mp hnd1.1
        have hndA2 := List.nodup_cons.mp hndA1.2.1
        have hA1y_ch : (A₁ ++ [y₁]).IsChain G.Adj := by
          have : A₁ ++ y₁ :: A₂ = (A₁ ++ [y₁]) ++ A₂ := by simp
          exact isChain_of_append_l_bj (this ▸ hA_chG)
        have hA2_ch : A₂.IsChain G.Adj := (List.isChain_cons.mp (isChain_of_append_r_bj hA_chG)).2
        have hy_A2h : G.Adj y₁ (A₂.head hA2_ne) :=
          (ak3_isChain_cons_head_tail hA2_ne (isChain_of_append_r_bj hA_chG)).1
        have hA2h_r0 : G.Adj (A₂.head hA2_ne) r₀ := by
          have hzX' : A₂.head hA2_ne ∈ X_G' := hy₁_nbhd _ hy_A2h
          have hz_ne : A₂.head hA2_ne ≠ x_new := fun h => hxnew_notA (List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ List.head_mem hA2_ne)))
          have hzX : A₂.head hA2_ne ∈ X_G := (Finset.mem_insert.mp (hX'_eq ▸ hzX')).resolve_left hz_ne
          exact ((hr₀_adj _).mpr hzX).symm
        have hA2l_xnew : G.Adj (A₂.getLast hA2_ne) x_new := by
          have hlast_eq : (A₁ ++ y₁ :: A₂).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) = A₂.getLast hA2_ne := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hA2_ne]
          have h1 := hAx_chG
          have hsp := (List.dropLast_append_getLast (List.append_ne_nil_of_right_ne_nil A₁ (List.cons_ne_nil y₁ A₂))).symm
          rw [hlast_eq] at hsp
          rw [hsp, List.append_assoc, List.singleton_append] at h1
          exact (List.isChain_cons_cons.mp (isChain_of_append_r_bj h1)).1
        let Q' := (A₁ ++ [y₁]) ++ (x_new :: A₂.reverse) ++ (r₀ :: B)
        have hQ'_nd : Q'.Nodup := ak3_nodup_append_three
          (List.nodup_append.mpr ⟨hndA1.1, List.nodup_singleton y₁, fun u hu v hv huv =>
            hndA1.2.2 u hu y₁ List.mem_cons_self (huv.trans (List.mem_singleton.mp hv))⟩)
          (List.nodup_cons.mpr ⟨fun hm => hxnew_notA (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hm))),
            List.nodup_reverse.mpr hndA2.2⟩)
          hnd2.2
          (fun u hu hv => by
            rcases List.mem_cons.mp hv with rfl | hvA2
            · exact hxnew_notA (by rcases List.mem_append.mp hu with h1 | h2; exact List.mem_append_left _ h1; rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ List.mem_cons_self)
            · rcases List.mem_append.mp hu with h1 | h2
              · exact hndA1.2.2 u h1 u (List.mem_cons_of_mem _ (List.mem_reverse.mp hvA2)) rfl
              · exact hndA2.1 (List.mem_singleton.mp h2 ▸ List.mem_reverse.mp hvA2))
          (fun u hu hv => hnd1.2.2 u (by
              rcases List.mem_append.mp hu with h1 | h2; exact List.mem_append_left _ h1
              rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ List.mem_cons_self)
            u (List.mem_cons_of_mem _ hv) rfl)
          (fun u hu hv => by
            rcases List.mem_cons.mp hu with rfl | huA2
            · exact hnd2.1 hv
            · exact hnd1.2.2 u (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp huA2))) u (List.mem_cons_of_mem _ hv) rfl)
        have hQ'_ch : Q'.IsChain G.Adj := isChain_append_adj_of
          (isChain_append_adj_of hA1y_ch
            (ak3_isChain_cons_of_head (List.reverse_ne_nil_iff.mpr hA2_ne) (by rw [List.head_reverse]; exact hA2l_xnew.symm) (isChain_reverse_of hA2_ch))
            (fun _ _ => by simp only [List.getLast_append_singleton, List.head_cons]; exact hy₁_xnew))
          hrB_chG (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons (List.reverse_ne_nil_iff.mpr hA2_ne),
              List.getLast_reverse, List.head_cons]; exact hA2h_r0)
        have hle := hnoLong_G Q' hQ'_nd hQ'_ch
        simp only [Q', List.length_append, List.length_cons, List.length_nil, List.length_reverse] at hle ⊢; omega
      · -- Subcase 2b (`y₁ ∈ B`): `B = B₁ ++ y₁ :: B₂`, `B₁ ≠ []`, `Q' := (A ++ [x_new]) ++ (y₁ :: B₁.reverse) ++ (r₀ :: B₂)`!
        have hy₁B : y₁ ∈ B := by
          rcases List.mem_cons.mp hy₁rest with h1 | h2
          · exact (hy₁_ne_xnew h1).elim
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact (hy₁_ne_r₀ h3).elim
            · exact h4
        obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hy₁B
        have hB1_ne : B₁ ≠ [] := by
          intro h0; subst h0
          have hr_y1 : G.Adj r₀ y₁ := (List.isChain_cons_cons.mp hrB_chG).1
          exact hy₁_notX' (hX'_eq.symm ▸ Finset.mem_insert_of_mem ((hr₀_adj y₁).mp hr_y1))
        have hndB1 := List.nodup_append.mp hnd3.2
        have hndB2 := List.nodup_cons.mp hndB1.2.1
        have hB1_ch : B₁.IsChain G.Adj := isChain_of_append_l_bj hB_chG
        have hB2_ch : B₂.IsChain G.Adj := (List.isChain_cons.mp (isChain_of_append_r_bj hB_chG)).2
        have hB1l_y1 : G.Adj (B₁.getLast hB1_ne) y₁ := by
          have h1 := hB_chG
          have hsp := (List.dropLast_append_getLast hB1_ne).symm
          rw [hsp, List.append_assoc, List.singleton_append] at h1
          exact (List.isChain_cons_cons.mp (isChain_of_append_r_bj h1)).1
        have hr0_B1h : G.Adj r₀ (B₁.head hB1_ne) := by
          rw [← List.head_append_of_ne_nil hB1_ne (l' := y₁ :: B₂)]
          exact (ak3_isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hB1_ne _) hrB_chG).1
        have hr0B2_ch : (r₀ :: B₂).IsChain G.Adj := by
          cases hB2 : B₂ with
          | nil => exact List.isChain_singleton r₀
          | cons z zs =>
            have hyz : G.Adj y₁ z := (List.isChain_cons_cons.mp (hB2 ▸ isChain_of_append_r_bj hB_chG)).1
            have hz_ne : z ≠ x_new := fun h => hxnew_notB (List.mem_append_right _ (List.mem_cons_of_mem _ (hB2.symm ▸ h ▸ List.mem_cons_self)))
            have hzX : z ∈ X_G := (Finset.mem_insert.mp (hX'_eq ▸ hy₁_nbhd z hyz)).resolve_left hz_ne
            exact List.isChain_cons_cons.mpr ⟨(hr₀_adj z).mpr hzX, hB2 ▸ hB2_ch⟩
        let Q' := (A ++ [x_new]) ++ (y₁ :: B₁.reverse) ++ (r₀ :: B₂)
        have hQ'_nd : Q'.Nodup := ak3_nodup_append_three
          (List.nodup_append.mpr ⟨hnd1.1, List.nodup_singleton x_new, fun u hu v hv huv =>
            hxnew_notA (List.mem_singleton.mp hv ▸ huv ▸ hu)⟩)
          (List.nodup_cons.mpr ⟨fun hm => hndB1.2.2 y₁ (List.mem_reverse.mp hm) y₁ List.mem_cons_self rfl,
            List.nodup_reverse.mpr hndB1.1⟩)
          (List.nodup_cons.mpr ⟨fun hm => hr₀_notB (List.mem_append_right _ (List.mem_cons_of_mem _ hm)), hndB2.2⟩)
          (fun u hu hv => by
            have hu_in : u ∈ A ∨ u = x_new := by rcases List.mem_append.mp hu with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_singleton.mp h2)
            have hv_in : u ∈ B₁ ++ y₁ :: B₂ := by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ (List.mem_reverse.mp hv')
            rcases hu_in with hA | rfl
            · exact hnd1.2.2 u hA u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv_in)) rfl
            · exact hxnew_notB hv_in)
          (fun u hu hv => by
            rcases List.mem_append.mp hu with hA | hxn
            · rcases List.mem_cons.mp hv with rfl | hvB2
              · exact hr₀_notA hA
              · exact hnd1.2.2 u hA u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hvB2)))) rfl
            · rw [List.mem_singleton.mp hxn] at hv
              rcases List.mem_cons.mp hv with h1 | h2
              · exact hr₀_ne_xnew h1.symm
              · exact hxnew_notB (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
          (fun u hu hv => by
            rcases List.mem_cons.mp hv with rfl | hvB2
            · rcases List.mem_cons.mp hu with h1 | h2
              · exact hy₁_ne_r₀ h1.symm
              · exact hr₀_notB (List.mem_append_left _ (List.mem_reverse.mp h2))
            · rcases List.mem_cons.mp hu with rfl | h2
              · exact hndB2.1 hvB2
              · exact hndB1.2.2 u (List.mem_reverse.mp h2) u (List.mem_cons_of_mem _ hvB2) rfl)
        have hQ'_ch : Q'.IsChain G.Adj := isChain_append_adj_of
          (isChain_append_adj_of hAx_chG
            (ak3_isChain_cons_of_head (List.reverse_ne_nil_iff.mpr hB1_ne) (by rw [List.head_reverse]; exact hB1l_y1.symm) (isChain_reverse_of hB1_ch))
            (fun _ _ => by simp only [List.getLast_append_singleton, List.head_cons]; exact hy₁_xnew.symm))
          hr0B2_ch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons (List.reverse_ne_nil_iff.mpr hB1_ne),
              List.getLast_reverse, List.head_cons]; exact hr0_B1h.symm)
        have hle := hnoLong_G Q' hQ'_nd hQ'_ch
        simp only [Q', List.length_append, List.length_cons, List.length_nil, List.length_reverse] at hle ⊢; omega
    -- Now dispatch on whether `Q` uses the virtual edge `{r₀, x_new}`!
    intro Q hQnd hQch hcond
    by_cases huses : (∃ A B, Q = A ++ x_new :: r₀ :: B) ∨ (∃ A B, Q = A ++ r₀ :: x_new :: B)
    · have hr₀Q : r₀ ∈ Q := by
        rcases huses with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩ <;> simp
      have hsub := hcond.resolve_left (not_not.mpr hr₀Q)
      have hy₁Q : y₁ ∈ Q := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hy₁_mem))
      rcases huses with ⟨A, B, rfl⟩ | ⟨A, B, rfl⟩
      · exact hdetour A B hQnd hQch hy₁Q
      · have hrev_eq : (A ++ r₀ :: x_new :: B).reverse = B.reverse ++ x_new :: r₀ :: A.reverse := by
          simp [List.reverse_append, List.append_assoc]
        have hle := hdetour B.reverse A.reverse
          (hrev_eq ▸ List.nodup_reverse.mpr hQnd) (hrev_eq ▸ isChain_reverse_of hQch)
          (hrev_eq ▸ List.mem_reverse.mpr hy₁Q)
        rw [← hrev_eq, List.length_reverse] at hle; exact hle
    · -- `Q` does NOT contain `x_new, r₀` consecutively in either order ⇒ `Q.IsChain G.Adj`!
      push Not at huses
      have hQch_G : Q.IsChain G.Adj := by
        have haux : ∀ L₁ L₂ : List α, Q = L₁ ++ L₂ → L₂.IsChain G_virt.Adj → L₂.IsChain G.Adj := fun L₁ L₂ => by
          induction L₂ generalizing L₁ with
          | nil => intro _ _; exact List.isChain_nil
          | cons a t ih =>
            cases t with
            | nil => intro _ _; exact List.isChain_singleton a
            | cons b s =>
              intro hQeq hch
              obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
              have habG : G.Adj a b := by
                rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hG, _⟩
                · exact (huses.2 L₁ s hQeq).elim
                · exact (huses.1 L₁ s hQeq).elim
                · exact hG
              refine List.isChain_cons_cons.mpr ⟨habG, ih (L₁ ++ [a]) ?_ hrest⟩
              rw [hQeq, List.append_assoc, List.singleton_append]
        exact haux [] Q rfl hQch
      exact hnoLong_G Q hQnd hQch_G
  -- Build `PathCore` and `CaseACore` on `G_virt`, and close via `CaseACore.ca_false`!
  let Cvirt : PathCore α := {
    G := G_virt
    r₀ := r₀
    X_G := X_G'
    P₀ := P₀
    m := k + 1
    hm2 := by omega
    hXcard := hXcard
    hr₀X := hr₀_notX'
    hr₀_adj := hr₀_adj_virt
    hr₀_notP₀ := hr₀_notP₀
    hP₀_nd := hP₀_nd
    hP₀_ch := hP₀_ch_virt
    hP₀_len2 := hP₀_len2
    hXsub := hX'_sub
    hnoLong := hnoLong_virt
  }
  have hinduce_eq : G_virt.induce ((X_G' : Set α)ᶜ) = G.induce ((X_G' : Set α)ᶜ) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have hux : u ≠ x_new := fun h => hu (h ▸ hX'_eq.symm ▸ Finset.mem_insert_self _ _)
    have hvx : v ≠ x_new := fun h => hv (h ▸ hX'_eq.symm ▸ Finset.mem_insert_self _ _)
    exact hGvirt_off_xnew u v hux hvx
  let A : CaseACore α := {
    C := Cvirt
    k := k
    hk4 := hk4
    hm_eq := rfl
    hα_offX := fun I hdisj hI => by
      have hI_G : G.IsIndepSet (I : Set α) := fun u hu v hv huv hadj => by
        have hux : u ≠ x_new := fun h => Finset.disjoint_left.mp hdisj hu (by simp only [Cvirt, h, hX'_eq, Finset.mem_insert_self])
        have hvx : v ≠ x_new := fun h => Finset.disjoint_left.mp hdisj hv (by simp only [Cvirt, h, hX'_eq, Finset.mem_insert_self])
        exact hI hu hv huv ((hGvirt_off_xnew u v hux hvx).mpr hadj)
      have := hα I hI_G; change I.card ≤ (k + 1) + 2; omega
    hu_le_k := by simpa only [Cvirt, hinduce_eq] using hu_le_k
    y_exc := some y₁
    hy_exc_spec := fun y hy => by
      have hy_eq : y = y₁ := (Option.some.inj hy).symm; subst hy_eq
      refine ⟨hy₁_mem, hy₁_notX', hy₁_ne_r₀, fun w hw => ?_⟩
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hG, _⟩
      · exact (hy₁_ne_r₀ h1).elim
      · exact (hy₁_ne_xnew h1).elim
      · exact hy₁_nbhd w hG
    hnbhd_nonexc := fun A S hAne hdisjAX hr₀A hr₀S hyA hdisjAS hsep => by
      have hsepG : ∀ a ∈ A, ∀ u, G.Adj a u → u ∈ A ∨ u ∈ S := fun a ha u hau => by
        have haX : a ∉ X_G' := Finset.disjoint_left.mp hdisjAX ha
        have har₀ : a ≠ r₀ := fun h => hr₀A (by simpa only [Cvirt, ← h] using ha)
        have hay₁ : a ≠ y₁ := fun h => hyA y₁ rfl (h ▸ ha)
        have hax : a ≠ x_new := fun h => haX (h ▸ hX'_eq.symm ▸ Finset.mem_insert_self _ _)
        have hau_v : G_virt.Adj a u := Or.inr (Or.inr ⟨hau, fun h => by
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hay₁ h1; exact hax h1⟩)
        exact hsep a ha u hau_v
      by_contra hlt
      exact ak3_not_connected_of_sep hAne hdisjAS hsepG hr₀A hr₀S
        (connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := S) (by omega))
  }
  exact A.ca_false

open scoped Classical in
/-- **Subcase B1 of Theorem C (`|X₁| = k + 1`, singleton segment `[y₁]` has a neighbor outside `X_G`,
ALL `k ≥ 4`)**: also directly yields `NO-SINGLETON-U` for Subcase B2! -/
theorem alpha_le_kappa_add_three_subcaseB1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    (hno_ham : ¬ HasHamiltonianPath G)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀)
    (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k)
    (hsing : ∃ T ∈ splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)) P₀,
      T.length = 1 ∧ ∃ y₁ ∈ T, ∃ w, G.Adj y₁ w ∧ w ∉ P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)) :
    False := by
  classical
  -- Step 1: Force `|R| = 1` (`R = {r₀}`).
  obtain ⟨T₀, hT₀mem, hT₀1, y₁, hy₁T₀, x_new, hy₁_xnew, hxnew_notX⟩ := hsing
  have hR1 : R.card = 1 := ak3_R_card_eq_one_of_singleton_seg hk4 hκ_eq hC hmax hCeq
    hRne hRconn hRdisj hRcomp hXcard ⟨T₀, hT₀mem, hT₀1⟩
  obtain ⟨r₀, hReq⟩ := Finset.card_eq_one.mp hR1
  have hr₀_notP₀ : r₀ ∉ P₀ := hRdisj r₀ (hReq.symm ▸ Finset.mem_singleton_self r₀)
  have hr₀_comp : ∀ w, G.Adj r₀ w → w ∈ P₀ := fun w hrw =>
    (hRcomp r₀ (hReq.symm ▸ Finset.mem_singleton_self r₀) w hrw).resolve_left fun hwR =>
      G.loopless.irrefl r₀ ((Finset.mem_singleton.mp (hReq ▸ hwR)) ▸ hrw)
  let X_G : Finset α := P₀.toFinset.filter (fun x => G.Adj x r₀)
  have hXeq : P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r) = X_G := by
    ext x; simp [X_G, hReq]
  rw [hXeq] at hXcard hT₀mem hxnew_notX
  have hT₀_eq : T₀ = [y₁] := by
    cases hT : T₀ with
    | nil => rw [hT] at hT₀1; simp at hT₀1
    | cons a t =>
      cases t with
      | nil => rw [hT] at hy₁T₀; rw [List.mem_singleton.mp hy₁T₀]
      | cons _ _ => rw [hT] at hT₀1; simp at hT₀1
  have hy₁_sing : [y₁] ∈ splitByX X_G P₀ := hT₀_eq ▸ hT₀mem
  -- Step 2: Swap `y₁ ↔ r₀` and rule out `x_new ∉ P₀` via `hminComp`.
  obtain ⟨A, B, hPsp, hAlast, hBhead, hC'_cyc, hC'_len, hpred_mem, hsucc_mem, hy₁_in_P₀⟩ :=
    ak3_swap_singleton_cycle hk4 hC hmax hminComp hCeq hr₀_notP₀ hr₀_comp hXcard hy₁_sing
  obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong_G⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
  -- Step 3: Run Woodall's Hopping Lemma on `(joinK1 G, C, some r₀)`!
  have hvC : (some r₀ : Option α) ∉ C := by
    rw [hCeq]; simp [hr₀_notP₀]
  have hvisol : ∀ w : Option α, (joinK1 G).Adj (some r₀) w → w ∈ C := fun w hw => by
    cases w with
    | none => rw [hCeq]; exact List.mem_cons_self
    | some a => rw [hCeq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, hr₀_comp a hw, rfl⟩)
  obtain ⟨hXsub, _, hclosed, hnoConsec, hXY_disj, _, _, hXpred_ind, hXpred_card⟩ :=
    woodall_hopping_lemma (joinK1 G) hC hmax hminComp hvC hvisol
  let K := C.length
  let Y := hopY (joinK1 G) C (some r₀) K
  let X := hopX (joinK1 G) C (some r₀) (K + 1)
  let X₁ : Finset (Option α) := insert none (X_G.image some)
  have hX₁_eq : hopX (joinK1 G) C (some r₀) 1 = X₁ := by
    ext z; rw [mem_hopX_succ]; simp only [hopY, hopXY, Finset.insert_empty, Finset.mem_singleton, exists_eq_left,
      X₁, Finset.mem_insert, Finset.mem_image]
    cases z with
    | none => simp [joinK1]
    | some a =>
      simp only [Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right, X_G, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h => ⟨hr₀_comp a h, h.symm⟩, fun h => h.2.symm⟩
  have hX₁_sub : X₁ ⊆ X := hX₁_eq ▸ hopX_mono (joinK1 G) C (some r₀) (by omega : 1 ≤ K + 1)
  have hy₁_P₀ : y₁ ∈ P₀ := hPsp ▸ List.mem_append_right _ List.mem_cons_self
  have hy₁_Y1 : some y₁ ∈ hopY (joinK1 G) C (some r₀) 1 :=
    mem_hopY_succ.mpr ⟨by rw [hCeq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y₁, hy₁_P₀, rfl⟩),
      hX₁_eq.symm ▸ hpred_mem, hX₁_eq.symm ▸ hsucc_mem⟩
  have hy₁_Y : some y₁ ∈ Y := hopY_mono (joinK1 G) C (some r₀) (by have := hC.1; omega : 1 ≤ K) hy₁_Y1
  have hxnew_X : some x_new ∈ X := hclosed (some y₁) (Finset.mem_insert_of_mem hy₁_Y) (some x_new) hy₁_xnew
  have hnone_not_img : (none : Option α) ∉ X_G.image some := by simp
  have hxnew_not_X₁ : some x_new ∉ X₁ := by
    simp only [X₁, Finset.mem_insert, Finset.mem_image, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right]
    exact hxnew_notX
  -- Pull back `insert (some r₀) (X.image (cycPred C))` to an independent set `I_G` of `G` of size `X.card + 1`!
  have hpred_not_X : ∀ u ∈ X, cycPred C u ∉ X := fun u hu hmem => by
    have huC : u ∈ C := List.mem_toFinset.mp (hXsub hu)
    have := hnoConsec (cycPred C u) hmem
    rw [cycSucc_cycPred hC.2.1 (by have := hC.1; omega) huC] at this
    exact this hu
  have hnone_in_X : none ∈ X := hX₁_sub (Finset.mem_insert_self _ _)
  let I_opt : Finset (Option α) := insert (some r₀) (X.image (cycPred C))
  have hI_opt_some : ∀ z ∈ I_opt, z ≠ none := fun z hz h0 => by
    subst h0
    rcases Finset.mem_insert.mp hz with h1 | h2
    · exact Option.some_ne_none _ h1.symm
    · obtain ⟨u, huX, hu_eq⟩ := Finset.mem_image.mp h2
      exact hpred_not_X u huX (hu_eq.symm ▸ hnone_in_X)
  let I_G : Finset α := Finset.univ.filter (fun v => some v ∈ I_opt)
  have hIG_img : I_G.image some = I_opt := by
    ext z; simp only [Finset.mem_image, I_G, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z with
    | none => exact ⟨by rintro ⟨a, _, h⟩; exact (Option.some_ne_none a h).elim, fun h => (hI_opt_some none h rfl).elim⟩
    | some a => exact ⟨by rintro ⟨b, hb, h⟩; exact Option.some.inj h ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  have hIG_card : I_G.card = X.card + 1 := by
    have := Finset.card_image_of_injective I_G (Option.some_injective α)
    rw [hIG_img, hXpred_card] at this; exact this.symm
  have hIG_ind : G.IsIndepSet (I_G : Set α) := fun u hu v hv huv hadj =>
    hXpred_ind (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (fun h => huv (Option.some.inj h)) hadj
  have hX_le : X.card ≤ k + 2 := by have := hα I_G hIG_ind; omega
  have hX_ge : k + 2 ≤ X.card := by
    have hsub : insert (some x_new) X₁ ⊆ X := Finset.insert_subset_iff.mpr ⟨hxnew_X, hX₁_sub⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnew_not_X₁, Finset.card_insert_of_notMem hnone_not_img,
      Finset.card_image_of_injective _ (Option.some_injective α), hXcard] at hle
    exact hle
  have hX_eq : X = insert (some x_new) X₁ := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hxnew_X, hX₁_sub⟩) (by
      rw [Finset.card_insert_of_notMem hxnew_not_X₁, Finset.card_insert_of_notMem hnone_not_img,
        Finset.card_image_of_injective _ (Option.some_injective α), hXcard]; omega)).symm
  let X_G' : Finset α := insert x_new X_G
  have hX'_card : X_G'.card = k + 1 := by rw [Finset.card_insert_of_notMem hxnew_notX, hXcard]
  have hX_iff : ∀ a : α, some a ∈ X ↔ a ∈ X_G' := fun a => by
    rw [hX_eq]; simp [X₁, X_G']
  have hIG_disj : Disjoint I_G X_G' := Finset.disjoint_left.mpr fun a haI haX' => by
    have haX : some a ∈ X := (hX_iff a).mpr haX'
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp haI).2 with h1 | h2
    · have hr₀X : some r₀ ∈ X := by rwa [← h1]
      exact hvC (List.mem_toFinset.mp (hXsub hr₀X))
    · obtain ⟨u, huX, hu_eq⟩ := Finset.mem_image.mp h2
      exact hpred_not_X u huX (hu_eq.symm ▸ haX)
  have hIG_k3 : I_G.card = k + 3 := by omega
  have hy₁_nbhd : ∀ u, G.Adj y₁ u → u ∈ X_G' := fun u hu =>
    (hX_iff u).mp (hclosed (some y₁) (Finset.mem_insert_of_mem hy₁_Y) (some u) hu)
  have hX'_sub : X_G' ⊆ P₀.toFinset := fun a ha => by
    have hCmem : some a ∈ C := List.mem_toFinset.mp (hXsub ((hX_iff a).mpr ha))
    rw [hCeq] at hCmem; simp only [List.mem_cons, List.mem_map, Option.some_ne_none, false_or] at hCmem
    obtain ⟨b, hb, hba⟩ := hCmem; exact List.mem_toFinset.mpr (Option.some.inj hba ▸ hb)
  have hy₁_notX' : y₁ ∉ X_G' := fun h =>
    Finset.disjoint_left.mp hXY_disj ((hX_iff y₁).mpr h) hy₁_Y
  -- Step 4: Check `|N_G(y₁)|`: Subcase B1(a) (`k + 1` → Case A on `(C', {y₁})`) vs Subcase B1(b) (`k`).
  let P₀' := A ++ r₀ :: B
  let NY1 : Finset α := P₀'.toFinset.filter (fun x => ∃ r ∈ ({y₁} : Finset α), G.Adj x r)
  have hNY1_sub : NY1 ⊆ X_G' := fun x hx => hy₁_nbhd x (by
    obtain ⟨_, r, hr, hxr⟩ := Finset.mem_filter.mp hx
    exact (Finset.mem_singleton.mp hr ▸ hxr).symm)
  have hNY1_ge_k : k ≤ NY1.card := by
    have hy₁_notP₀' : y₁ ∉ P₀' := by
      have hPnd_sp := List.nodup_append.mp (hPsp ▸ hP₀_nd)
      have hPnd_c := List.nodup_cons.mp hPnd_sp.2.1
      intro h; rcases List.mem_append.mp h with hA | hB
      · exact hPnd_sp.2.2 y₁ hA y₁ List.mem_cons_self rfl
      · rcases List.mem_cons.mp hB with heq | hB'
        · exact hr₀_notP₀ (heq.symm ▸ hy₁_P₀)
        · exact hPnd_c.1 hB'
    have hsep : ∀ a ∈ ({y₁} : Finset α), ∀ w, G.Adj a w → w ∈ ({y₁} : Finset α) ∨ w ∈ NY1 := fun a ha w haw => by
      rw [Finset.mem_singleton.mp ha] at haw
      have hwX' : w ∈ X_G' := hy₁_nbhd w haw
      have hwP₀ : w ∈ P₀ := List.mem_toFinset.mp (hX'_sub hwX')
      have hwP₀' : w ∈ P₀' := by
        rcases List.mem_append.mp (hPsp ▸ hwP₀) with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with hw_eq | hB'
          · exact (G.loopless.irrefl y₁ (hw_eq ▸ haw)).elim
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB')
      exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwP₀', y₁, Finset.mem_singleton_self _, haw.symm⟩)
    by_contra hlt
    have hr₀_not_NY1 : r₀ ∉ NY1 := fun h => hr₀_notP₀ (List.mem_toFinset.mp (hX'_sub (hNY1_sub h)))
    exact ak3_not_connected_of_sep (Finset.singleton_nonempty y₁)
      (Finset.disjoint_singleton_left.mpr fun h => hy₁_notP₀' (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))
      hsep (fun h => hr₀_notP₀ (by rw [Finset.mem_singleton.mp h]; exact hy₁_P₀)) hr₀_not_NY1
      (connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := NY1) (by omega))
  have hNY1_le : NY1.card ≤ k + 1 := hX'_card ▸ Finset.card_le_card hNY1_sub
  by_cases hB1a : NY1.card = k + 1
  · -- **Subcase B1(a)**: directly apply `alpha_le_kappa_add_three_caseA` on `(C', {y₁})`!
    have hy₁_conn : (G.induce (({y₁} : Finset α) : Set α)).Connected := by
      have : Nonempty ↥(({y₁} : Finset α) : Set α) := ⟨⟨y₁, Finset.mem_singleton_self _⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        have ha' : a = y₁ := Finset.mem_singleton.mp ha
        have hb' : b = y₁ := Finset.mem_singleton.mp hb
        subst ha'; subst hb'; exact SimpleGraph.Reachable.refl _⟩
    have hy₁_notP₀' : ∀ r ∈ ({y₁} : Finset α), r ∉ P₀' := fun r hr hmem => by
      rw [Finset.mem_singleton.mp hr] at hmem
      have hPnd_sp := List.nodup_append.mp (hPsp ▸ hP₀_nd)
      have hPnd_c := List.nodup_cons.mp hPnd_sp.2.1
      rcases List.mem_append.mp hmem with hA | hB
      · exact hPnd_sp.2.2 y₁ hA y₁ List.mem_cons_self rfl
      · rcases List.mem_cons.mp hB with heq | hB'
        · exact hr₀_notP₀ (heq.symm ▸ hy₁_P₀)
        · exact hPnd_c.1 hB'
    have hy₁_comp' : ∀ r ∈ ({y₁} : Finset α), ∀ w, G.Adj r w → w ∈ ({y₁} : Finset α) ∨ w ∈ P₀' := fun r hr w hrw => by
      rw [Finset.mem_singleton.mp hr] at hrw
      have hwP₀ : w ∈ P₀ := hy₁_in_P₀ w hrw
      rcases List.mem_append.mp (hPsp ▸ hwP₀) with hA | hB
      · exact Or.inr (List.mem_append_left _ hA)
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact Or.inl (Finset.mem_singleton_self _)
        · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hB'))
    exact alpha_le_kappa_add_three_caseA hk4 hconn hκ_eq hTree hα hC'_cyc
      (fun C'' hC'' => hC'_len.symm ▸ hmax C'' hC'') rfl (Finset.singleton_nonempty y₁) hy₁_conn
      hy₁_notP₀' hy₁_comp' hB1a
  · -- **Subcase B1(b)**: split on `u := c(G - X_G')` (`u = k + 2`, `u = k + 1`, `u ≤ k`)!
    let : Nontrivial α := ⟨⟨r₀, y₁, fun h => hr₀_notP₀ (h ▸ hy₁_P₀)⟩⟩
    have hu_le : Nat.card (G.induce ((X_G' : Set α)ᶜ)).ConnectedComponent ≤ k + 2 := by
      have hsc := (universal_toughness G hconn hTree X_G').1
      rw [hX'_card] at hsc; exact hsc
    by_cases hu_k2 : Nat.card (G.induce ((X_G' : Set α)ᶜ)).ConnectedComponent = k + 2
    · -- Branch 1 (`u = k + 2`): double-count `∑ x ∈ X_G', |compNbhd x|` using `nonClique_component_nbhd_bound`!
      let GX := G.induce ((X_G' : Set α)ᶜ)
      have : Finite GX.ConnectedComponent := Finite.of_surjective GX.connectedComponentMk Quot.exists_rep
      let : Fintype GX.ConnectedComponent := Fintype.ofFinite _
      have hu : Fintype.card GX.ConnectedComponent = k + 2 := by rwa [Nat.card_eq_fintype_card] at hu_k2
      let : Nonempty GX.ConnectedComponent := Fintype.card_pos_iff.mp (by omega)
      let K_of : GX.ConnectedComponent → Finset α := fun c =>
        Finset.univ.filter (fun v => ∃ hv : v ∉ X_G', GX.connectedComponentMk ⟨v, hv⟩ = c)
      have hK_ne : ∀ c, (K_of c).Nonempty := fun c => by
        obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
      have hK_disjX : ∀ c, Disjoint (K_of c) X_G' := fun c =>
        Finset.disjoint_left.mpr fun v hv => (Finset.mem_filter.mp hv).2.1
      have hK_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (K_of c₁) (K_of c₂) := fun c₁ c₂ hne =>
        Finset.disjoint_left.mpr fun v h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      have hcomp_deg : ∀ c : GX.ConnectedComponent, k ≤ (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
        intro c
        obtain ⟨c', hc'ne⟩ : ∃ c' : GX.ConnectedComponent, c' ≠ c := by
          obtain ⟨ca, cb, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card GX.ConnectedComponent)
          by_cases h1 : ca = c; exact ⟨cb, h1 ▸ hne.symm⟩; exact ⟨ca, h1⟩
        obtain ⟨w, hwK'⟩ := hK_ne c'
        let S := X_G'.filter (fun x => adjComp G X_G' x c)
        have hsep : ∀ v ∈ K_of c, ∀ u, G.Adj v u → u ∈ K_of c ∨ u ∈ S := fun v hv u hvu => by
          obtain ⟨_, hvX, hvc⟩ := Finset.mem_filter.mp hv
          by_cases huX : u ∈ X_G'
          · exact Or.inr (Finset.mem_filter.mpr ⟨huX, ⟨v, hvX⟩, hvc, hvu.symm⟩)
          · have hvu' : GX.Adj ⟨u, huX⟩ ⟨v, hvX⟩ := hvu.symm
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX,
              (SimpleGraph.ConnectedComponent.sound hvu'.reachable).trans hvc⟩)
        by_contra hlt
        have hSlt : S.card < vertexConnectivity G := by rw [hκ_eq]; exact Nat.lt_of_not_ge hlt
        exact ak3_not_connected_of_sep (hK_ne c) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hK_disjX c))
          hsep (fun hm => Finset.disjoint_left.mp (hK_disj c c' hc'ne.symm) hm hwK')
          (fun hm => Finset.disjoint_left.mp (hK_disjX c') hwK' (Finset.filter_subset _ _ hm))
          (connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := S) hSlt)
      -- Pigeonhole `I_G` (`card = k + 3 > k + 2`) gives a non-clique component `Dstar`!
      let f : α → GX.ConnectedComponent := fun v =>
        if hv : v ∉ X_G' then GX.connectedComponentMk ⟨v, hv⟩ else Classical.arbitrary _
      obtain ⟨u, huI, v, hvI, huv, hfuv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := I_G) (t := Finset.univ) (f := f) (by rw [Finset.card_univ, hu, hIG_k3]; omega)
        (fun _ _ => Finset.mem_univ _)
      have huX : u ∉ X_G' := Finset.disjoint_left.mp hIG_disj huI
      have hvX : v ∉ X_G' := Finset.disjoint_left.mp hIG_disj hvI
      simp only [f, huX, hvX] at hfuv
      let Dstar := GX.connectedComponentMk ⟨u, huX⟩
      have hDstar_nc : ¬ G.IsClique {w | ∃ hw : w ∉ X_G', GX.connectedComponentMk ⟨w, hw⟩ = Dstar} := fun hclq =>
        hIG_ind huI hvI huv (hclq ⟨huX, rfl⟩ ⟨hvX, hfuv.symm⟩ huv)
      have hnc_bound := nonClique_component_nbhd_bound G hTree X_G'
      rw [hκ_eq] at hnc_bound
      let ND := X_G'.filter (fun x => adjComp G X_G' x Dstar)
      have hND_ge : k ≤ ND.card := hcomp_deg Dstar
      have hND_le : ND.card ≤ k + 1 := hX'_card ▸ Finset.card_le_card (Finset.filter_subset _ _)
      have hsum_eq : ∑ x ∈ X_G', (compNbhd G X_G' x).card =
          ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
        calc ∑ x ∈ X_G', (compNbhd G X_G' x).card
            = ∑ x ∈ X_G', ∑ c : GX.ConnectedComponent, if adjComp G X_G' x c then 1 else 0 :=
              Finset.sum_congr rfl fun x _ => by rw [Finset.sum_boole, Nat.cast_id]; rfl
          _ = ∑ c : GX.ConnectedComponent, ∑ x ∈ X_G', if adjComp G X_G' x c then 1 else 0 := Finset.sum_comm
          _ = ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card :=
              Finset.sum_congr rfl fun c _ => by rw [Finset.sum_boole, Nat.cast_id]
      have hRHS : (k + 2) * k ≤ ∑ c : GX.ConnectedComponent, (X_G'.filter (fun x => adjComp G X_G' x c)).card := by
        simpa [Finset.sum_const, hu, smul_eq_mul] using
          Finset.sum_le_sum (s := (Finset.univ : Finset GX.ConnectedComponent)) (fun c _ => hcomp_deg c)
      have hS1 : ∑ x ∈ ND, (compNbhd G X_G' x).card ≤ ND.card * k := by
        refine le_trans (Finset.sum_le_sum (g := fun _ => k) fun x hx => ?_) (by simp)
        have h1 : (compNbhd G X_G' x).card + (nonCliqueCompNbhd G X_G' x).card ≤ k + 1 := hnc_bound x (Finset.mem_filter.mp hx).1
        have hpos : 1 ≤ (nonCliqueCompNbhd G X_G' x).card := Finset.card_pos.mpr
          ⟨Dstar, mem_nonCliqueCompNbhd.mpr ⟨(Finset.mem_filter.mp hx).2, hDstar_nc⟩⟩
        omega
      have hS2 : ∑ x ∈ X_G' \ ND, (compNbhd G X_G' x).card ≤ (k + 1 - ND.card) * (k + 1) := by
        have hs : (X_G' \ ND).card = k + 1 - ND.card := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hX'_card]
        rw [← hs]
        refine le_trans (Finset.sum_le_sum (g := fun _ => k + 1) fun x hx => ?_) (by simp)
        have h1 := hnc_bound x (Finset.mem_sdiff.mp hx).1; omega
      have hpart : ∑ x ∈ X_G', (compNbhd G X_G' x).card =
          (∑ x ∈ ND, (compNbhd G X_G' x).card) + (∑ x ∈ X_G' \ ND, (compNbhd G X_G' x).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hLHS_le : ND.card * k + (k + 1 - ND.card) * (k + 1) ≤ k * k + (k + 1) := by
        have : ND.card = k ∨ ND.card = k + 1 := by omega
        rcases this with h | h <;> rw [h] <;> simp; nlinarith
      rw [hsum_eq] at hpart; nlinarith
    · by_cases hu_k1 : Nat.card (G.induce ((X_G' : Set α)ᶜ)).ConnectedComponent = k + 1
      · -- Branch 2 (`u = k + 1`)!
        exact ak3_subcaseB1b_u_eq_k1 hk4 hconn hκ_eq hTree hno_ham hX'_card hIG_k3 hIG_disj hIG_ind hu_k1
      · -- Branch 3 (`u ≤ k`)!
        have hr₀_adj_iff : ∀ u, G.Adj r₀ u ↔ u ∈ X_G := fun u =>
          ⟨fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hr₀_comp u h), h.symm⟩,
           fun h => (Finset.mem_filter.mp h).2.symm⟩
        exact ak3_subcaseB1b_u_le_k hk4 hκ_eq hα hP₀_nd hP₀_ch hP₀_len2 hnoLong_G
          hr₀_notP₀ hX'_card rfl hxnew_notX hX'_sub hr₀_adj_iff hy₁_P₀ hy₁_notX' hy₁_xnew hy₁_nbhd
          ⟨A, B, hPsp, hAlast, hBhead⟩ (by omega)

end WOW199
