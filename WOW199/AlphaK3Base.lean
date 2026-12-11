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
# Stage 6 Base: `α(G) ≤ κ(G) + 3` Contraction, `PathCore` Engine & Case C

This module establishes the foundational contraction and `PathCore` infrastructure for the
unconditional `α(G) ≤ κ(G) + 3` closure of WOWII #199 graphs
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, all `κ ≥ 1`), closing `κ ≤ 3` and Case C
and exporting the shared machinery consumed by `WOW199.AlphaK3Subcases` (Case A and Subcase B1) and
`WOW199.AlphaK3Main` (Subcase B2):

1. **Section 0**: Shared list/chain/clique helpers and `κ ≤ 3` traceability
   (`alphaK3_k_le_3_traceable`).
2. **Section 1**: Lex-extremal cycle `(C, R)` on `H = joinK1 G` for `k ≥ 4, α(G) ≤ k + 3`,
   exact 3-way trichotomy (Case C / Case A / Case B), and clique contraction `G^* = G / R`
   (`ak3_comp_contraction`) lifting `hα`, `hscat`, `hconn_away`, and `hnc_bound`.
3. **Section 2**: Shared zero-`hα` `PathCore` engine (`all_cliques_false`, `tight_alpha_false`)
   and complete proof of **Case C** (`alpha_le_kappa_add_three_caseC`: `|X₁| = k + 1, α(R) = 2`,
   all `k ≥ 2`).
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
lemma ak3_tail_nonadj_mid {α : Type*}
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

lemma ak3_nodup_two {β : Type*} {a b : β} (hab : a ≠ b) : [a, b].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton b⟩

lemma ak3_nodup_three {β : Type*} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hab, hac], ak3_nodup_two hbc⟩

lemma ak3_interleave_nodup_props {β : Type*} {Ts : List (List β)} {xs : List β}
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
lemma ak3_split_three_seg {β : Type*} {Ts : List (List β)} {xs : List β}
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

lemma valid_P₀ (C : PathCore β) : C.IsValid C.P₀ :=
  ⟨C.hP₀_nd, C.hP₀_ch, rfl⟩

lemma valid_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.length = C.P₀.length := by
  have h1 := List.toFinset_card_of_nodup hP.1
  have h2 := List.toFinset_card_of_nodup C.hP₀_nd
  rw [hP.2.2] at h1; omega

lemma valid_len2 (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    2 ≤ P.length := by rw [C.valid_len hP]; exact C.hP₀_len2

lemma valid_ne_nil (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P ≠ [] := List.ne_nil_of_length_pos (by have := C.valid_len2 hP; omega)

lemma valid_mem_iff (C : PathCore β) {P Q : List β} (hP : C.IsValid P) (hQ : C.IsValid Q)
    (u : β) : u ∈ P ↔ u ∈ Q := by
  rw [← List.mem_toFinset, hP.2.2, ← hQ.2.2, List.mem_toFinset]

lemma valid_noLong (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {Q : List β} (hQnd : Q.Nodup) (hQch : Q.IsChain C.G.Adj)
    (hcov : C.r₀ ∉ Q ∨ ∀ u ∈ P, u ∈ Q) : Q.length ≤ P.length := by
  rw [C.valid_len hP]
  refine C.hnoLong Q hQnd hQch ?_
  rcases hcov with hr | hsub
  · exact Or.inl hr
  · refine Or.inr (fun u hu => List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp (hP.2.2.symm ▸ hu))))

lemma valid_contradiction (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {Q : List β} (hQnd : Q.Nodup) (hQch : Q.IsChain C.G.Adj)
    (hcov : C.r₀ ∉ Q ∨ ∀ u ∈ P, u ∈ Q) (hlt : P.length < Q.length) : False :=
  Nat.not_le_of_lt hlt (C.valid_noLong hP hQnd hQch hcov)

lemma valid_r₀_not_mem (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.r₀ ∉ P := fun h => C.hr₀_notP₀ (List.mem_toFinset.mp (hP.2.2 ▸ List.mem_toFinset.mpr h))

lemma valid_X_sub (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.X_G ⊆ P.toFinset := hP.2.2.symm ▸ C.hXsub

lemma reverse_valid (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    C.IsValid P.reverse :=
  ⟨List.nodup_reverse.mpr hP.1, isChain_reverse_of hP.2.1, by simp [hP.2.2]⟩

lemma xs_nodup (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (P.filter (fun u => decide (u ∈ C.X_G))).Nodup := hP.1.filter _

lemma xs_mem (C : PathCore β) {P : List β} (hP : C.IsValid P) (u : β) :
    u ∈ P.filter (fun z => decide (z ∈ C.X_G)) ↔ u ∈ C.X_G := by
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (C.valid_X_sub hP h), h⟩⟩

lemma xs_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (P.filter (fun u => decide (u ∈ C.X_G))).length = C.m := by
  have htf : (P.filter (fun u => decide (u ∈ C.X_G))).toFinset = C.X_G := by
    ext u; simp only [List.mem_toFinset]; exact C.xs_mem hP u
  have hc := List.toFinset_card_of_nodup (C.xs_nodup hP)
  rw [htf, C.hXcard] at hc
  exact hc.symm

lemma Ts_len (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    (splitByX C.X_G P).length = C.m + 1 := by
  rw [splitByX_length, C.xs_len hP]

lemma head_not_X (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.head (C.valid_ne_nil hP) ∉ C.X_G := by
  intro hx
  have hnd : (C.r₀ :: P).Nodup := List.nodup_cons.mpr ⟨C.valid_r₀_not_mem hP, hP.1⟩
  have hch : (C.r₀ :: P).IsChain C.G.Adj :=
    ak3_isChain_cons_of_head (C.valid_ne_nil hP) ((C.hr₀_adj _).mpr hx) hP.2.1
  exact C.valid_contradiction hP hnd hch (Or.inr fun u hu => List.mem_cons_of_mem _ hu) (by simp)

lemma last_not_X (C : PathCore β) {P : List β} (hP : C.IsValid P) :
    P.getLast (C.valid_ne_nil hP) ∉ C.X_G := by
  have h := C.head_not_X (C.reverse_valid hP)
  rwa [List.head_reverse] at h

lemma no_consec_X (C : PathCore β) {P : List β} (hP : C.IsValid P)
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

lemma Ts_ne (C : PathCore β) {P : List β} (hP : C.IsValid P) :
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

lemma Ts_nodup (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i < (splitByX C.X_G P).length) : (splitByX C.X_G P)[i].Nodup :=
  (ak3_interleave_nodup_props (splitByX_length C.X_G P)
    ((interleave_splitByX C.X_G P).symm ▸ hP.1)).2.1 i hi

lemma Ts_pair_disj (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i j : ℕ} (hi : i < (splitByX C.X_G P).length) (hj : j < (splitByX C.X_G P).length)
    (hij : i ≠ j) {u : β} (hui : u ∈ (splitByX C.X_G P)[i]) : u ∉ (splitByX C.X_G P)[j] :=
  (ak3_interleave_nodup_props (splitByX_length C.X_G P)
    ((interleave_splitByX C.X_G P).symm ▸ hP.1)).2.2.1 i j hi hj hij u hui

lemma Ts_chain (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {i : ℕ} (hi : i < (splitByX C.X_G P).length) : (splitByX C.X_G P)[i].IsChain C.G.Adj :=
  (ak3_interleave_isChain_decomp (splitByX_length C.X_G P) (C.Ts_ne hP)
    ((interleave_splitByX C.X_G P).symm ▸ hP.2.1)).1 i hi

lemma Ts_adj_xs (C : PathCore β) {P : List β} (hP : C.IsValid P)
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

lemma Ts_mem_P (C : PathCore β) {P : List β} (_hP : C.IsValid P)
    {T : List β} (hT : T ∈ splitByX C.X_G P) {u : β} (hu : u ∈ T) : u ∈ P := by
  rw [← interleave_splitByX C.X_G P]
  exact (mem_interleave (splitByX_length C.X_G P) u).mpr (Or.inl ⟨T, hT, hu⟩)

lemma Ts_not_r₀ (C : PathCore β) {P : List β} (hP : C.IsValid P)
    {T : List β} (hT : T ∈ splitByX C.X_G P) {u : β} (hu : u ∈ T) : u ≠ C.r₀ :=
  fun h => C.valid_r₀_not_mem hP (h ▸ C.Ts_mem_P hP hT hu)

lemma splitByX_reverse (C : PathCore β) {P : List β} (hP : C.IsValid P) :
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

lemma not_adj_head0_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma tails_nonadj (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
noncomputable def I_R (C : PathCore β) {P : List β} (hP : C.IsValid P) : Finset β :=
  insert C.r₀ (Finset.univ.image (fun i : Fin (splitByX C.X_G P).length =>
    (splitByX C.X_G P)[i.1].getLast (C.Ts_ne hP _ (List.getElem_mem i.2))))

lemma I_R_spec (C : PathCore β) {P : List β} (hP : C.IsValid P) :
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

lemma heads_nonadj (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma not_adj_head0_last_pos (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma replace_front (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma reorder_front_clique (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma rotate_at_x0 (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma rotate_at_x (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma front_nonlast_not_adj_last_pos (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma rewire_head0_int (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma ham_cycle_tail_clique {γ : Type*} [DecidableEq γ] {G : SimpleGraph γ}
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
lemma end_chord_front_of_alpha (C : PathCore β)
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
lemma front_clique_of_alpha (C : PathCore β)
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
lemma front_interior_isolated_of_alpha (C : PathCore β)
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
lemma contradict_of_perm (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma contradict_of_perm0 (C : PathCore β) {P Q : List β} (hP : C.IsValid P)
    (hperm : Q.Perm (C.r₀ :: P)) (hQch : Q.IsChain C.G.Adj) : False :=
  C.contradict_of_perm hP (Qint := []) (Qw := []) List.nodup_nil (fun _ h => (List.not_mem_nil h).elim)
    List.nodup_nil (fun _ h => (List.not_mem_nil h).elim) (by simpa using hperm) hQch

/-- Special case of `contradict_of_perm` with `Qw = []`. -/
lemma contradict_of_perm1 (C : PathCore β) {P Q Qint : List β} (hP : C.IsValid P)
    (hQint_nd : Qint.Nodup) (hQint_ext : ∀ q ∈ Qint, q ∉ P ∧ q ≠ C.r₀)
    (hperm : Q.Perm (C.r₀ :: (Qint ++ P))) (hQch : Q.IsChain C.G.Adj) : False :=
  C.contradict_of_perm hP (Qw := []) hQint_nd hQint_ext List.nodup_nil
    (fun _ h => (List.not_mem_nil h).elim) (by simpa using hperm) hQch

/-- Clique chain `H` covering `T` is a `List.Perm` of `T` (for `count_eq` in `List.perm_iff_count`). -/
lemma ak3_perm_of_nodup_toFinset {γ : Type*} [DecidableEq γ] {H T : List γ}
    (hHnd : H.Nodup) (hTnd : T.Nodup) (hmem : ∀ u, u ∈ H ↔ u ∈ T.toFinset) : H.Perm T :=
  (List.perm_ext_iff_of_nodup hHnd hTnd).mpr (fun u => by simpa using hmem u)

lemma iso_all_cliques_j1 (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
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

lemma iso_all_cliques_mid (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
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

lemma iso_all_cliques_last (C : PathCore β) {P1 : List β} (hP1 : C.IsValid P1)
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
lemma front_interior_isolated_of_all_cliques (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma no_pred_bridge (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma coupled_no_far_bridge_last (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma coupled_no_far_bridge_mid (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma contradiction_F8_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma contradiction_F9_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma contradiction_F10_ext (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma stepD_x0_misses_other_comp (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma nbhd_ge_m_of_away (C : PathCore β)
    (hconn_away : ∀ S : Finset β, C.r₀ ∉ S → S.card < C.m → (C.G.induce ((S : Set β)ᶜ)).Connected)
    {A S : Finset β} (hAne : A.Nonempty) (hr₀A : C.r₀ ∉ A) (hr₀S : C.r₀ ∉ S)
    (hdisjAS : Disjoint A S) (hsep : ∀ a ∈ A, ∀ u, C.G.Adj a u → u ∈ A ∨ u ∈ S) :
    C.m ≤ S.card := by
  by_contra hlt; push Not at hlt
  have hconn := hconn_away S hr₀S hlt
  exact ak3_not_connected_of_sep hAne hdisjAS hsep hr₀A hr₀S hconn

/-- Every `x ∈ X_G` sees every component of `G - X_G` other than `{r₀}` under `hconn_away`. -/
lemma x_sees_every_comp_of_away (C : PathCore β)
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
lemma front_Xin_card_of_all_cliques (C : PathCore β)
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

lemma coupled_Xin_full_of_all_cliques (C : PathCore β)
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
lemma allClq_reverse (C : PathCore β) {P : List β} (hP : C.IsValid P)
    (hclq : ∀ T ∈ splitByX C.X_G P, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v) :
    ∀ T ∈ splitByX C.X_G P.reverse, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → C.G.Adj u v := by
  intro T hT u hu v hv huv
  rw [(C.splitByX_reverse hP).1] at hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  exact hclq S (List.mem_reverse.mp hS) u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv) huv

lemma allClq_rotate_at_x (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma all_segments_clique_of_alpha (C : PathCore β)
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
lemma head0_isolated_of_alpha (C : PathCore β)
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
lemma ak3_split_zero_ab {γ : Type*} {Ts : List (List γ)} {xs : List γ}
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
lemma swap_seg1_in_M (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma stepD_gen_F8 (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma stepD_gen_F9 (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma ak3_prefix_eq_of_pivot {γ : Type*} {U V C1 C2 : List γ} {x : γ}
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
lemma stepD_gen_F10 (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma stepD_x0_misses_other_comp_gen (C : PathCore β) {P : List β} (hP : C.IsValid P)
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
lemma ak3_noLong_of_max_cycle {α : Type*} [Fintype α] [DecidableEq α]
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

end WOW199
