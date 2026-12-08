/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Hamiltonicity of 2-Connected `{K_{1,3}, P₅}`-Free Graphs

Proves `clawFree_p5Free_isHamiltonian`: every 2-connected claw-free, `P₅`-free finite simple graph
on at least 3 vertices is Hamiltonian, together with the traceability corollary
`clawFree_p5Free_hasHamiltonianPath`.

The proof is completely self-contained and proceeds in two parts:
1. **Ryjáček local completion** (`localComplete`): completing the neighborhood of an eligible
   vertex preserves `2 ≤ vertexConnectivity`, `IsClawFree`, `IsP5Free`, strictly decreases the
   number of non-edges, and reflects `IsHamiltonian` (via a Type-P potential induction on a
   2-chain decomposition of `G - v`).
2. **Closed 2-connected `{K_{1,3}, P₅}`-free graphs**: maximal cliques intersect in at most one
   vertex, yielding a triangle-free, `P₆`-free root graph `rootGraph` whose line graph is `H`.
   A 3-way structural classification (acyclic → complete graph, 5-cycle → `C₅`, 4-cycle →
   dominating `C₄` with clique attachments) constructs an explicit Hamiltonian cycle.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: List, Chain, and Cycle-List Utilities -/

private lemma isChain_reverse_adj {α : Type*} {G : SimpleGraph α} :
    ∀ {L : List α}, L.IsChain G.Adj → L.reverse.IsChain G.Adj
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have hrec : (b :: t).reverse.IsChain G.Adj := isChain_reverse_adj hc.2
    rw [List.reverse_cons]
    refine List.IsChain.append hrec (List.isChain_singleton a) ?_
    intro x hx y hy
    simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
    subst hy
    have hlast : (b :: t).reverse.getLast? = some b := by
      rw [List.getLast?_reverse, List.head?_cons]
    rw [hlast] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hc.1.symm

private lemma isChain_append_of_adj {α : Type*} {G : SimpleGraph α}
    {L₁ L₂ : List α} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain G.Adj) (hc₂ : L₂.IsChain G.Adj)
    (hadj : G.Adj (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  refine List.IsChain.append hc₁ hc₂ ?_
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast h₁] at hx
  rw [List.head?_eq_some_head h₂] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx; subst hy
  exact hadj

private lemma isChain_support_walk {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (w : G.Walk a b), w.support.IsChain G.Adj
  | _, _, .nil => List.isChain_singleton _
  | _, _, .cons h w => by
    rw [Walk.support_cons]
    cases w with
    | nil => exact List.isChain_cons_cons.mpr ⟨h, List.isChain_singleton _⟩
    | cons h' w' =>
      exact List.isChain_cons_cons.mpr ⟨h, isChain_support_walk (.cons h' w')⟩

private lemma isChain_take {α : Type*} {R : α → α → Prop} {L : List α}
    (hc : L.IsChain R) (k : ℕ) : (L.take k).IsChain R := by
  have h := hc.prefix (List.take_prefix k L)
  exact h

private lemma isChain_drop {α : Type*} {R : α → α → Prop} {L : List α}
    (hc : L.IsChain R) (k : ℕ) : (L.drop k).IsChain R := by
  have h := hc.suffix (List.drop_suffix k L)
  exact h

private lemma isChain_adj_getElem {α : Type*} {G : SimpleGraph α} {L : List α}
    (hc : L.IsChain G.Adj) {i : ℕ} (hi : i + 1 < L.length) :
    G.Adj (L[i]'(by omega)) (L[i + 1]'hi) :=
  List.isChain_iff_getElem.mp hc i hi

private lemma nodup_getElem_ne {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    L[i]'hi ≠ L[j]'hj := by
  intro h
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact hne (congrArg Fin.val this)

/-- A `Nodup` cyclic `G`-chain covering all vertices of `α` (with `|α| ≥ 3`) yields
`G.IsHamiltonian`. -/
private lemma isHamiltonian_of_cycleList {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (C : List α) (hC : C ≠ []) (hnd : C.Nodup) (hc : C.IsChain G.Adj)
    (hcov : ∀ v : α, v ∈ C) (hclose : G.Adj (C.getLast hC) (C.head hC)) :
    G.IsHamiltonian := by
  let p := walkOfChain C hC hc
  have hp : p.IsHamiltonian := by
    intro v
    rw [support_walkOfChain, List.Nodup.count hnd]
    simp [hcov v]
  have hlen : p.length ≠ 1 := by
    have := hp.length_eq
    omega
  exact hp.isHamiltonian_of_adj hclose.symm hlen

/-- Along any walk whose endpoints satisfy `P` and `¬P`, there is an edge crossing from `P` to
`¬P`. -/
private lemma exists_adj_crossing_walk {α : Type*} {G : SimpleGraph α} (P : α → Prop) :
    ∀ {a b : α}, G.Walk a b → P a → ¬P b → ∃ x y : α, G.Adj x y ∧ P x ∧ ¬P y
  | _, _, .nil, ha, hnb => (hnb ha).elim
  | _, _, .cons (v := c) h w, ha, hnb => by
    by_cases hc : P c
    · exact exists_adj_crossing_walk P w hc hnb
    · exact ⟨_, c, h, ha, hc⟩

private lemma exists_adj_crossing {α : Type*} {G : SimpleGraph α} (hG : G.Connected)
    (P : α → Prop) {a b : α} (ha : P a) (hb : ¬P b) :
    ∃ x y : α, G.Adj x y ∧ P x ∧ ¬P y := by
  obtain ⟨w⟩ := hG a b
  exact exists_adj_crossing_walk P w ha hb

/-! ### Section 2: Part 1 — Ryjáček Local Completion -/

/-- Ryjáček local completion at vertex `v`: add all missing edges inside `N_G(v)`. -/
def localComplete {α : Type*} (G : SimpleGraph α) (v : α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ (G.Adj v x ∧ G.Adj v y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm fun ⟨hx, hy⟩ => ⟨hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A vertex `v` is eligible for Ryjáček local completion if `N_G(v)` is connected and not a
clique. -/
def IsEligible {α : Type*} (G : SimpleGraph α) (v : α) : Prop :=
  (G.induce {x | G.Adj v x}).Connected ∧ ¬ G.IsClique {x | G.Adj v x}

/-- Number of ordered non-adjacent distinct pairs in `G`. -/
noncomputable def missingPairs {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun p : α × α => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2).card

lemma le_localComplete {α : Type*} (G : SimpleGraph α) (v : α) :
    G ≤ localComplete G v :=
  fun _ _ h => ⟨h.ne, Or.inl h⟩

private lemma localComplete_adj_self_iff {α : Type*} (G : SimpleGraph α) (v x : α) :
    (localComplete G v).Adj v x ↔ G.Adj v x := by
  constructor
  · rintro ⟨_, h | ⟨hvv, _⟩⟩
    · exact h
    · exact (G.loopless.irrefl v hvv).elim
  · exact fun h => le_localComplete G v h

lemma missingPairs_localComplete_lt {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {v : α} (hnc : ¬G.IsClique {x | G.Adj v x}) :
    missingPairs (localComplete G v) < missingPairs G := by
  classical
  unfold missingPairs
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, fun h => hp.2 (le_localComplete G v h)⟩
  · intro heq
    apply hnc
    intro a ha b hb hab
    by_contra hnab
    have hmem : (a, b) ∈ Finset.univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2) := by
      simp [hab, hnab]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.2 ⟨hab, Or.inr ⟨ha, hb⟩⟩

lemma vertexConnectivity_localComplete {α : Type*} [Fintype α] (G : SimpleGraph α) (v : α) :
    vertexConnectivity G ≤ vertexConnectivity (localComplete G v) :=
  vertexConnectivity_mono (le_localComplete G v)

private lemma localComplete_adj_of_closedN {α : Type*} {G : SimpleGraph α} {v x y : α}
    (hne : x ≠ y) (hx : x = v ∨ G.Adj v x) (hy : y = v ∨ G.Adj v y) :
    (localComplete G v).Adj x y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (hx.trans hy.symm)).elim
  · rw [hx]; exact le_localComplete G v hy
  · rw [hy]; exact le_localComplete G v hx.symm
  · exact ⟨hne, Or.inr ⟨hx, hy⟩⟩

lemma isClawFree_localComplete {α : Type*} {G : SimpleGraph α} (v : α)
    (hclaw : IsClawFree G) : IsClawFree (localComplete G v) := by
  intro w a b c hab hac hbc hwa hwb hwc
  by_contra hno
  push Not at hno
  obtain ⟨hnab, hnac, hnbc⟩ := hno
  have hnabG : ¬G.Adj a b := fun h => hnab (le_localComplete G v h)
  have hnacG : ¬G.Adj a c := fun h => hnac (le_localComplete G v h)
  have hnbcG : ¬G.Adj b c := fun h => hnbc (le_localComplete G v h)
  by_cases hwv : w = v
  · subst hwv
    have hva : G.Adj w a := (localComplete_adj_self_iff G w a).mp hwa
    have hvb : G.Adj w b := (localComplete_adj_self_iff G w b).mp hwb
    exact hnab ⟨hab, Or.inr ⟨hva, hvb⟩⟩
  · by_cases hvw : G.Adj v w
    · -- At most one of {a, b, c} lies in N_G[v], so at least two lie outside N_G[v].
      have hpair : ∀ p q : α, p ≠ q → ¬(localComplete G v).Adj p q →
          (localComplete G v).Adj w p → (localComplete G v).Adj w q →
          ¬(p = v ∨ G.Adj v p) → ¬(q = v ∨ G.Adj v q) → False := by
        intro p q hpq hnpq hwp hwq hpout hqout
        push Not at hpout hqout
        have hwpG : G.Adj w p := by
          rcases hwp.2 with h | ⟨_, hvp⟩
          · exact h
          · exact (hpout.2 hvp).elim
        have hwqG : G.Adj w q := by
          rcases hwq.2 with h | ⟨_, hvq⟩
          · exact h
          · exact (hqout.2 hvq).elim
        have hnpqG : ¬G.Adj p q := fun h => hnpq (le_localComplete G v h)
        rcases hclaw w v p q hpout.1.symm hqout.1.symm hpq hvw.symm hwpG hwqG with h | h | h
        · exact hpout.2 h
        · exact hqout.2 h
        · exact hnpqG h
      by_cases ha : a = v ∨ G.Adj v a
      · have hb : ¬(b = v ∨ G.Adj v b) := fun hb => hnab (localComplete_adj_of_closedN hab ha hb)
        have hc : ¬(c = v ∨ G.Adj v c) := fun hc => hnac (localComplete_adj_of_closedN hac ha hc)
        exact hpair b c hbc hnbc hwb hwc hb hc
      · by_cases hb : b = v ∨ G.Adj v b
        · have hc : ¬(c = v ∨ G.Adj v c) := fun hc => hnbc (localComplete_adj_of_closedN hbc hb hc)
          exact hpair a c hac hnac hwa hwc ha hc
        · exact hpair a b hab hnab hwa hwb ha hb
    · have hwaG : G.Adj w a := by
        rcases hwa.2 with h | ⟨hvw', _⟩
        · exact h
        · exact (hvw hvw').elim
      have hwbG : G.Adj w b := by
        rcases hwb.2 with h | ⟨hvw', _⟩
        · exact h
        · exact (hvw hvw').elim
      have hwcG : G.Adj w c := by
        rcases hwc.2 with h | ⟨hvw', _⟩
        · exact h
        · exact (hvw hvw').elim
      rcases hclaw w a b c hab hac hbc hwaG hwbG hwcG with h | h | h
      · exact hnabG h
      · exact hnacG h
      · exact hnbcG h

lemma isP5Free_localComplete {α : Type*} {G : SimpleGraph α} (v : α)
    (hp5 : IsP5Free G) : IsP5Free (localComplete G v) := by
  intro v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 hn02 hn03 hn04 hn13 hn14 hn24
  by_contra h
  push Not at h
  obtain ⟨hne02, hne03, hne04, hne13, hne14, hne24⟩ := h
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hn02G : ¬G.Adj v₀ v₂ := fun h => hn02 (le_localComplete G v h)
  have hn03G : ¬G.Adj v₀ v₃ := fun h => hn03 (le_localComplete G v h)
  have hn04G : ¬G.Adj v₀ v₄ := fun h => hn04 (le_localComplete G v h)
  have hn13G : ¬G.Adj v₁ v₃ := fun h => hn13 (le_localComplete G v h)
  have hn14G : ¬G.Adj v₁ v₄ := fun h => hn14 (le_localComplete G v h)
  have hn24G : ¬G.Adj v₂ v₄ := fun h => hn24 (le_localComplete G v h)
  have hno_closed : ∀ x y : α, x ≠ y → ¬(localComplete G v).Adj x y →
      G.Adj v x → y ≠ v ∧ ¬G.Adj v y := by
    intro x y hxy hnxy hvx
    refine ⟨fun hy => hnxy (localComplete_adj_of_closedN hxy (Or.inr hvx) (Or.inl hy)),
      fun hvy => hnxy (localComplete_adj_of_closedN hxy (Or.inr hvx) (Or.inr hvy))⟩
  have hreal_of_not_adj_right : ∀ x y : α, (localComplete G v).Adj x y → ¬G.Adj v y → G.Adj x y := by
    intro x y hxy hnvy
    rcases hxy.2 with h | ⟨_, hvy⟩
    · exact h
    · exact (hnvy hvy).elim
  have hreal_of_not_adj_left : ∀ x y : α, (localComplete G v).Adj x y → ¬G.Adj v x → G.Adj x y := by
    intro x y hxy hnvx
    rcases hxy.2 with h | ⟨hvx, _⟩
    · exact h
    · exact (hnvx hvx).elim
  by_cases h01G : G.Adj v₀ v₁
  · by_cases h12G : G.Adj v₁ v₂
    · by_cases h23G : G.Adj v₂ v₃
      · by_cases h34G : G.Adj v₃ v₄
        · rcases hp5 v₀ v₁ v₂ v₃ v₄ h01G h12G h23G h34G hn02G hn03G hn04G hn13G hn14G hn24G with
            rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
        · have ⟨hv3, hv4⟩ : G.Adj v v₃ ∧ G.Adj v v₄ := by
            rcases h34.2 with h | h
            · exact (h34G h).elim
            · exact h
          have ⟨h1v, hnv1⟩ := hno_closed v₄ v₁ hne14.symm (fun h => hn14 h.symm) hv4
          have ⟨h2v, hnv2⟩ := hno_closed v₄ v₂ hne24.symm (fun h => hn24 h.symm) hv4
          have h3v : v₃ ≠ v := hv3.ne.symm
          have h4v : v₄ ≠ v := hv4.ne.symm
          rcases hp5 v₁ v₂ v₃ v v₄ h12G h23G hv3.symm hv4
              hn13G (fun h => hnv1 h.symm) hn14G (fun h => hnv2 h.symm) hn24G h34G with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact hne13 rfl
          · exact h1v rfl
          · exact hne14 rfl
          · exact h2v rfl
          · exact hne24 rfl
          · exact hne34 rfl
      · have ⟨hv2, hv3⟩ : G.Adj v v₂ ∧ G.Adj v v₃ := by
          rcases h23.2 with h | h
          · exact (h23G h).elim
          · exact h
        have ⟨h0v, hnv0⟩ := hno_closed v₃ v₀ hne03.symm (fun h => hn03 h.symm) hv3
        have ⟨h1v, hnv1⟩ := hno_closed v₃ v₁ hne13.symm (fun h => hn13 h.symm) hv3
        rcases hp5 v₀ v₁ v₂ v v₃ h01G h12G hv2.symm hv3
            hn02G (fun h => hnv0 h.symm) hn03G (fun h => hnv1 h.symm) hn13G h23G with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact hne02 rfl
        · exact h0v rfl
        · exact hne03 rfl
        · exact h1v rfl
        · exact hne13 rfl
        · exact hne23 rfl
    · have ⟨hv1, hv2⟩ : G.Adj v v₁ ∧ G.Adj v v₂ := by
        rcases h12.2 with h | h
        · exact (h12G h).elim
        · exact h
      have ⟨h0v, hnv0⟩ := hno_closed v₂ v₀ hne02.symm (fun h => hn02 h.symm) hv2
      have ⟨h3v, hnv3⟩ := hno_closed v₁ v₃ hne13 hn13 hv1
      have h23G : G.Adj v₂ v₃ := hreal_of_not_adj_right v₂ v₃ h23 hnv3
      rcases hp5 v₀ v₁ v v₂ v₃ h01G hv1.symm hv2 h23G
          (fun h => hnv0 h.symm) hn02G hn03G h12G hn13G hnv3 with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0v rfl
      · exact hne02 rfl
      · exact hne03 rfl
      · exact hne12 rfl
      · exact hne13 rfl
      · exact h3v.symm rfl
  · have ⟨hv0, hv1⟩ : G.Adj v v₀ ∧ G.Adj v v₁ := by
      rcases h01.2 with h | h
      · exact (h01G h).elim
      · exact h
    have ⟨h2v, hnv2⟩ := hno_closed v₀ v₂ hne02 hn02 hv0
    have ⟨h3v, hnv3⟩ := hno_closed v₀ v₃ hne03 hn03 hv0
    have h12G : G.Adj v₁ v₂ := hreal_of_not_adj_right v₁ v₂ h12 hnv2
    have h23G : G.Adj v₂ v₃ := hreal_of_not_adj_right v₂ v₃ h23 hnv3
    rcases hp5 v₀ v v₁ v₂ v₃ hv0.symm hv1 h12G h23G
        h01G hn02G hn03G hnv2 hnv3 hn13G with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne01 rfl
    · exact hne02 rfl
    · exact hne03 rfl
    · exact h2v.symm rfl
    · exact h3v.symm rfl
    · exact hne13 rfl

/-! #### Splitting a `G_v`-chain at added edges -/

private def splitNonEdge {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] :
    List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    match splitNonEdge G (y :: rest) with
    | [] => [[x]]
    | p :: ps => if G.Adj x y then (x :: p) :: ps else [x] :: p :: ps

private lemma splitNonEdge_cons_spec {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) :
    ∀ (t : List α) (x : α), (x :: t).IsChain (localComplete G v).Adj →
      ∃ (p : List α) (ps : List (List α)),
        splitNonEdge G (x :: t) = p :: ps ∧
        (p :: ps).flatten = x :: t ∧
        (∃ hp : p ≠ [], p.head hp = x) ∧
        (∀ q ∈ p :: ps, q ≠ [] ∧ q.IsChain G.Adj) ∧
        (∀ q ∈ ps, ∀ hq : q ≠ [], G.Adj v (q.head hq)) ∧
        (∀ q ∈ (p :: ps).dropLast, ∀ hq : q ≠ [], G.Adj v (q.getLast hq)) ∧
        (∀ hlast : (p :: ps).getLast (List.cons_ne_nil p ps) ≠ [],
          ((p :: ps).getLast (List.cons_ne_nil p ps)).getLast hlast =
            (x :: t).getLast (List.cons_ne_nil x t))
  | [], x, _ => by
    refine ⟨[x], [], rfl, by simp, ⟨List.cons_ne_nil x [], rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨List.cons_ne_nil x [], List.isChain_singleton x⟩
    · simp
    · simp
    · intro _; rfl
  | y :: rest, x, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hxy, htail⟩ := hc
    obtain ⟨q, qs, heq, hflat, ⟨hqne, hqhead⟩, hall, hps_head, hdl_last, hlast_eq⟩ :=
      splitNonEdge_cons_spec G v rest y htail
    by_cases hxyG : G.Adj x y
    · refine ⟨x :: q, qs, by rw [splitNonEdge, heq]; simp [hxyG], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [List.flatten_cons] using congrArg (x :: ·) hflat
      · exact ⟨List.cons_ne_nil x q, rfl⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · refine ⟨List.cons_ne_nil x q, ?_⟩
          have hqch : q.IsChain G.Adj := (hall q (List.mem_cons_self ..)).2
          cases q with
          | nil => exact (hqne rfl).elim
          | cons z zs =>
            simp only [List.head_cons] at hqhead
            subst hqhead
            exact List.isChain_cons_cons.mpr ⟨hxyG, hqch⟩
        · exact hall r (List.mem_cons_of_mem q hr')
      · exact hps_head
      · intro r hr hne
        cases qs with
        | nil => simp at hr
        | cons q' qs' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q' qs'), List.mem_cons] at hr
          rcases hr with rfl | hr'
          · rw [List.getLast_cons hqne]
            exact hdl_last q (by simp) hqne
          · exact hdl_last r (by simp [hr']) hne
      · intro hlast
        cases qs with
        | nil =>
          simp only [List.getLast_singleton] at hlast_eq ⊢
          rw [List.getLast_cons hqne, hlast_eq hqne]
          simp
        | cons q' qs' =>
          have hne_qs : q' :: qs' ≠ [] := List.cons_ne_nil q' qs'
          have h1 : ((x :: q) :: q' :: qs').getLast (List.cons_ne_nil _ _) =
              (q' :: qs').getLast hne_qs := List.getLast_cons hne_qs
          have h2 : (q :: q' :: qs').getLast (List.cons_ne_nil _ _) =
              (q' :: qs').getLast hne_qs := List.getLast_cons hne_qs
          have h3 := hlast_eq (by rw [h2]; rw [← h1]; exact hlast)
          simpa [h1, h2] using h3
    · have ⟨hvx, hvy⟩ : G.Adj v x ∧ G.Adj v y := by
        rcases hxy.2 with h | h
        · exact (hxyG h).elim
        · exact h
      refine ⟨[x], q :: qs, by rw [splitNonEdge, heq]; simp [hxyG], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [List.flatten_cons] using congrArg (x :: ·) hflat
      · exact ⟨List.cons_ne_nil x [], rfl⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨List.cons_ne_nil x [], List.isChain_singleton x⟩
        · exact hall r hr'
      · intro r hr hne
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hqhead]; exact hvy
        · exact hps_head r hr' hne
      · intro r hr hne
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q qs), List.mem_cons] at hr
        rcases hr with rfl | hr'
        · simpa using hvx
        · exact hdl_last r hr' hne
      · intro hlast
        have hne_qqs : q :: qs ≠ [] := List.cons_ne_nil q qs
        have h1 : ([x] :: q :: qs).getLast (List.cons_ne_nil _ _) =
            (q :: qs).getLast hne_qqs := List.getLast_cons hne_qqs
        have h3 := hlast_eq (by rw [← h1]; exact hlast)
        simpa [h1] using h3

/-! #### Step 5a, 5b, 5c: Reassembling `G`-chains into a Hamiltonian Cycle of `G` -/

/-- A valid decomposition of `α \ {v}` into nonempty `G`-chains whose endpoints lie in `N_G(v)`. -/
private structure ChainDecomp {α : Type*} (G : SimpleGraph α) (v : α) (Ps : List (List α)) :
    Prop where
  ne_nil : Ps ≠ []
  pieces : ∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧ G.Adj v (P.head hP) ∧ G.Adj v (P.getLast hP)
  nodup : Ps.flatten.Nodup
  not_mem_v : v ∉ Ps.flatten
  cover : ∀ x : α, x ≠ v → x ∈ Ps.flatten

private lemma isHamiltonian_of_single_chain {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {v : α} (hcard : 3 ≤ Fintype.card α)
    {P : List α} (hd : ChainDecomp G v [P]) : G.IsHamiltonian := by
  obtain ⟨hP, hch, hhead, hlast⟩ := hd.pieces P (List.mem_cons_self ..)
  have hndP : P.Nodup := by simpa using hd.nodup
  have hvP : v ∉ P := by simpa using hd.not_mem_v
  have hcovP : ∀ x : α, x ≠ v → x ∈ P := by simpa using hd.cover
  refine isHamiltonian_of_cycleList hcard (v :: P) (List.cons_ne_nil v P)
    (List.nodup_cons.mpr ⟨hvP, hndP⟩) ?_ ?_ ?_
  · cases P with
    | nil => exact (hP rfl).elim
    | cons a t =>
      simp only [List.head_cons] at hhead
      exact List.isChain_cons_cons.mpr ⟨hhead, hch⟩
  · intro x
    by_cases hxv : x = v
    · simp [hxv]
    · exact List.mem_cons_of_mem v (hcovP x hxv)
  · rw [List.getLast_cons hP, List.head_cons]
    exact hlast.symm

private lemma chainDecomp_merge_two {α : Type*} {G : SimpleGraph α} {v : α}
    {P₁ P₂ : List α} {rest : List (List α)}
    (hd : ChainDecomp G v (P₁ :: P₂ :: rest))
    (h1 : P₁ ≠ []) (h2 : P₂ ≠ [])
    (hadj : G.Adj (P₁.head h1) (P₂.head h2)) :
    ChainDecomp G v ((P₁.reverse ++ P₂) :: rest) := by
  obtain ⟨_, hch1, _, hlast1⟩ := hd.pieces P₁ (by simp)
  obtain ⟨_, hch2, _, hlast2⟩ := hd.pieces P₂ (by simp)
  have hrev1 : P₁.reverse ≠ [] := by simpa using h1
  have hmer_ne : P₁.reverse ++ P₂ ≠ [] := List.append_ne_nil_of_right_ne_nil _ h2
  have hmer_ch : (P₁.reverse ++ P₂).IsChain G.Adj := by
    refine isChain_append_of_adj hrev1 h2 (isChain_reverse_adj hch1) hch2 ?_
    rwa [List.getLast_reverse]
  have hmer_head : G.Adj v ((P₁.reverse ++ P₂).head hmer_ne) := by
    rw [List.head_append_of_ne_nil hrev1, List.head_reverse]
    exact hlast1
  have hmer_last : G.Adj v ((P₁.reverse ++ P₂).getLast hmer_ne) := by
    rw [List.getLast_append_of_ne_nil _ h2]
    exact hlast2
  have hperm : ((P₁.reverse ++ P₂) :: rest).flatten.Perm (P₁ :: P₂ :: rest).flatten := by
    simp only [List.flatten_cons, List.append_assoc]
    exact List.Perm.append_right _ (List.reverse_perm P₁)
  refine ⟨List.cons_ne_nil _ _, ?_, hperm.nodup_iff.mpr hd.nodup,
    fun hv => hd.not_mem_v (hperm.mem_iff.mp hv),
    fun x hx => hperm.mem_iff.mpr (hd.cover x hx)⟩
  intro P hP
  rcases List.mem_cons.mp hP with rfl | hP'
  · exact ⟨hmer_ne, hmer_ch, hmer_head, hmer_last⟩
  · exact hd.pieces P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP'))

private lemma chainDecomp_perm {α : Type*} {G : SimpleGraph α} {v : α}
    {Ps Qs : List (List α)} (hperm : Qs.Perm Ps) (hd : ChainDecomp G v Ps) :
    ChainDecomp G v Qs := by
  have hf : Qs.flatten.Perm Ps.flatten := hperm.flatten
  refine ⟨fun h => hd.ne_nil (by subst h; exact hperm.nil_eq.symm),
    fun P hP => hd.pieces P (hperm.mem_iff.mp hP),
    hf.nodup_iff.mpr hd.nodup,
    fun hv => hd.not_mem_v (hf.mem_iff.mp hv),
    fun x hx => hf.mem_iff.mpr (hd.cover x hx)⟩

/-- Reduce any chain decomposition with `≥ 3` chains to one with `1` or `2` chains using
claw-freeness at `v`. -/
private lemma reduce_chainDecomp {α : Type*} {G : SimpleGraph α} {v : α}
    (hclaw : IsClawFree G) :
    ∀ (n : ℕ) (Ps : List (List α)), Ps.length = n → ChainDecomp G v Ps →
      (∃ P, ChainDecomp G v [P]) ∨ (∃ P₁ P₂, ChainDecomp G v [P₁, P₂])
  | 0, Ps, hlen, hd => (hd.ne_nil (List.eq_nil_of_length_eq_zero hlen)).elim
  | 1, Ps, hlen, hd => by
    rcases Ps with _ | ⟨P, _ | ⟨_, _⟩⟩
    · simp at hlen
    · exact Or.inl ⟨P, hd⟩
    · simp at hlen
  | 2, Ps, hlen, hd => by
    rcases Ps with _ | ⟨P₁, _ | ⟨P₂, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · exact Or.inr ⟨P₁, P₂, hd⟩
    · simp at hlen
  | n + 3, Ps, hlen, hd => by
    rcases Ps with _ | ⟨P₁, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · obtain ⟨h1, _, hh1, _⟩ := hd.pieces P₁ (by simp)
      obtain ⟨h2, _, hh2, _⟩ := hd.pieces P₂ (by simp)
      obtain ⟨h3, _, hh3, _⟩ := hd.pieces P₃ (by simp)
      have hnd := hd.nodup
      simp only [List.flatten_cons] at hnd
      have hm1 : P₁.head h1 ∈ P₁ := List.head_mem h1
      have hm2 : P₂.head h2 ∈ P₂ := List.head_mem h2
      have hm3 : P₃.head h3 ∈ P₃ := List.head_mem h3
      have hne12 : P₁.head h1 ≠ P₂.head h2 := by
        intro heq
        have hd1 := List.nodup_append.mp hnd
        exact hd1.2.2 (P₁.head h1) hm1 (P₂.head h2) (List.mem_append_left _ hm2) heq
      have hne13 : P₁.head h1 ≠ P₃.head h3 := by
        intro heq
        have hd1 := List.nodup_append.mp hnd
        exact hd1.2.2 (P₁.head h1) hm1 (P₃.head h3)
          (List.mem_append_right _ (List.mem_append_left _ hm3)) heq
      have hne23 : P₂.head h2 ≠ P₃.head h3 := by
        intro heq
        have hd1 := (List.nodup_append.mp hnd).2.1
        have hd2 := List.nodup_append.mp hd1
        exact hd2.2.2 (P₂.head h2) hm2 (P₃.head h3) (List.mem_append_left _ hm3) heq
      rcases hclaw v (P₁.head h1) (P₂.head h2) (P₃.head h3) hne12 hne13 hne23 hh1 hh2 hh3 with
        hadj12 | hadj13 | hadj23
      · have hd' := chainDecomp_merge_two hd h1 h2 hadj12
        exact reduce_chainDecomp hclaw (n + 2) _ (by simpa using hlen) hd'
      · have hsw : (P₁ :: P₃ :: P₂ :: rest).Perm (P₁ :: P₂ :: P₃ :: rest) :=
          List.Perm.cons P₁ (List.Perm.swap P₂ P₃ rest)
        have hd' := chainDecomp_merge_two (chainDecomp_perm hsw hd) h1 h3 hadj13
        exact reduce_chainDecomp hclaw (n + 2) _ (by simpa using hlen) hd'
      · have hsw : (P₂ :: P₃ :: P₁ :: rest).Perm (P₁ :: P₂ :: P₃ :: rest) := by
          trans (P₂ :: P₁ :: P₃ :: rest)
          · exact List.Perm.cons P₂ (List.Perm.swap P₁ P₃ rest)
          · exact List.Perm.swap P₁ P₂ (P₃ :: rest)
        have hd' := chainDecomp_merge_two (chainDecomp_perm hsw hd) h2 h3 hadj23
        exact reduce_chainDecomp hclaw (n + 2) _ (by simpa using hlen) hd'

/-- Index `i` is a Type-P vertex in `P` (with respect to `v`): strictly internal, in `N_G(v)`,
with both neighbors along `P` outside `N_G(v)`. -/
private def IsTypeP {α : Type*} (G : SimpleGraph α) (v : α) (P : List α) (i : ℕ) : Prop :=
  ∃ (h0 : 0 < i) (h1 : i + 1 < P.length),
    G.Adj v (P[i]'(by omega)) ∧
    ¬G.Adj v (P[i - 1]'(by omega)) ∧
    ¬G.Adj v (P[i + 1]'h1)

private noncomputable def typePCount {α : Type*} (G : SimpleGraph α) (v : α) (P : List α) : ℕ :=
  open scoped Classical in
  ((Finset.range P.length).filter (IsTypeP G v P)).card

private lemma typePCount_cons_le {α : Type*} (G : SimpleGraph α) (v x : α) (P : List α)
    (hvx : G.Adj v x) :
    typePCount G v (x :: P) ≤ typePCount G v P := by
  classical
  unfold typePCount
  refine Finset.card_le_card_of_injOn (fun j => j - 1) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    obtain ⟨_, h0, h1, hcur, hprev, hnext⟩ := hj
    have hj_ne1 : j ≠ 1 := by
      intro h
      subst h
      exact hprev hvx
    have hj2 : 2 ≤ j := by omega
    have hlen : j < P.length := by simpa using h1
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · have heq : (x :: P)[j]'(by simp; omega) = P[j - 1]'(by omega) := by
        rcases j with _ | k
        · omega
        · simp
      rwa [← heq]
    · have heq : (x :: P)[j - 1]'(by simp; omega) = P[j - 1 - 1]'(by omega) := by
        rcases j with _ | _ | k
        · omega
        · omega
        · simp
      rwa [← heq]
    · have heq : (x :: P)[j + 1]'(by simp; omega) = P[j - 1 + 1]'(by omega) := by
        rcases j with _ | k
        · omega
        · simp
      rwa [← heq]
  · intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    obtain ⟨_, h0₁, _⟩ := hj₁
    obtain ⟨_, h0₂, _⟩ := hj₂
    omega

private lemma typePCount_pop_lt {α : Type*} (G : SimpleGraph α) (v : α) (P : List α) (i : ℕ)
    (hTP : IsTypeP G v P i) :
    typePCount G v (P.take i ++ P.drop (i + 1)) < typePCount G v P := by
  classical
  obtain ⟨h0, h1, hcur, hprev, hnext⟩ := hTP
  set P' := P.take i ++ P.drop (i + 1)
  have hlenP' : P'.length = P.length - 1 := by
    simp [P', List.length_take, List.length_drop]
    omega
  have hget_lt : ∀ k (hk : k < i),
      P'[k]'(by omega) = P[k]'(by omega) := by
    intro k hk
    have hkt : k < (P.take i).length := by simp [List.length_take]; omega
    simp [P', List.getElem_append_left hkt]
  have hget_ge : ∀ k (hki : i ≤ k) (hk : k < P'.length),
      P'[k]'(hk) = P[k + 1]'(by omega) := by
    intro k hki hk
    have hlenT : (P.take i).length = i := by simp [List.length_take]; omega
    have hge : (P.take i).length ≤ k := by omega
    rw [List.getElem_append_right hge]
    simp only [List.getElem_drop]
    congr 1
    omega
  unfold typePCount
  have hi_mem : i ∈ (Finset.range P.length).filter (IsTypeP G v P) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h0, h1, hcur, hprev, hnext⟩
  have hcard_lt : ((Finset.range P.length).filter (IsTypeP G v P) |>.erase i).card <
      ((Finset.range P.length).filter (IsTypeP G v P)).card :=
    Finset.card_erase_lt_of_mem hi_mem
  refine lt_of_le_of_lt ?_ hcard_lt
  refine Finset.card_le_card_of_injOn (fun k => if k < i then k else k + 1) ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨_, hk0, hk1, hkcur, hkprev, hknext⟩ := hk
    by_cases hki : k < i
    · have hkne : k + 1 ≠ i := by
        intro heq
        have hkeq : k = i - 1 := by omega
        have := hget_lt k hki
        rw [this] at hkcur
        have : P[k]'(by omega) = P[i - 1]'(by omega) := by congr 1
        exact hprev (this ▸ hkcur)
      have hk1i : k + 1 < i := by omega
      simp only [hki, ↓reduceIte]
      refine ⟨by omega, by omega, hk0, by omega, ?_, ?_, ?_⟩
      · rwa [← hget_lt k hki]
      · rwa [← hget_lt (k - 1) (by omega)]
      · rwa [← hget_lt (k + 1) hk1i]
    · have hkne : k ≠ i := by
        intro heq
        subst heq
        have := hget_ge k (le_refl k) (by omega)
        rw [this] at hkcur
        exact hnext hkcur
      have higt : i < k := by omega
      simp only [hki, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rwa [← hget_ge k (by omega) (by omega)]
      · have := hget_ge (k - 1) (by omega) (by omega)
        have heq : k - 1 + 1 = k := by omega
        have h' : P'[k - 1]'(by omega) = P[k + 1 - 1]'(by omega) := by
          simpa [heq] using this
        rwa [← h']
      · rwa [← hget_ge (k + 1) (by omega) (by omega)]
  · intro k₁ _ k₂ _ heq
    dsimp only at heq
    split_ifs at heq <;> omega

/-- Re-routing a chain `P` (with endpoints in `N_G(v)` and closed into a cycle if `length ≥ 2`)
to start at a chosen `x = P[i] ∈ N_G(v)` and end in `N_G(v)`, OR witnessing that `x` is Type-P
and non-adjacent to both endpoints of `P`. -/
private lemma reroute_or_strict_typeP {α : Type*} {G : SimpleGraph α} {v : α}
    (hclaw : IsClawFree G) {P : List α} (hP : P ≠ []) (hnd : P.Nodup) (hch : P.IsChain G.Adj)
    (hvP : v ∉ P) (hhead : G.Adj v (P.head hP)) (hlast : G.Adj v (P.getLast hP))
    (hcyc : 2 ≤ P.length → G.Adj (P.head hP) (P.getLast hP))
    {i : ℕ} (hi : i < P.length) (hvx : G.Adj v (P[i]'hi)) :
    (∃ Q : List α, ∃ hQ : Q ≠ [], Q.Perm P ∧ Q.IsChain G.Adj ∧
        Q.head hQ = P[i]'hi ∧ G.Adj v (Q.getLast hQ)) ∨
    (∃ hTP : IsTypeP G v P i,
        G.Adj (P[i - 1]'(by omega)) (P[i + 1]'hTP.2.1) ∧
        ¬G.Adj (P[i]'hi) (P.head hP) ∧ ¬G.Adj (P[i]'hi) (P.getLast hP)) := by
  by_cases hi0 : i = 0
  · left
    refine ⟨P, hP, List.Perm.refl P, hch, ?_, hlast⟩
    subst hi0
    exact List.head_eq_getElem_zero hP
  · by_cases hilast : i + 1 = P.length
    · left
      have hrev : P.reverse ≠ [] := by simpa using hP
      refine ⟨P.reverse, hrev, List.reverse_perm P, isChain_reverse_adj hch, ?_, ?_⟩
      · rw [List.head_reverse, List.getLast_eq_getElem hP]
        congr 1; omega
      · rw [List.getLast_reverse]; exact hhead
    · have h0 : 0 < i := by omega
      have h1 : i + 1 < P.length := by omega
      have hlen2 : 2 ≤ P.length := by omega
      have hclose : G.Adj (P.head hP) (P.getLast hP) := hcyc hlen2
      by_cases hprev : G.Adj v (P[i - 1]'(by omega))
      · left
        set L := P.take i
        set R := P.drop i
        have hlenL : L.length = i := by simp [L, List.length_take]; omega
        have hL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
        have hlenR : R.length = P.length - i := by simp [R, List.length_drop]
        have hR : R ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
        have hLR : L ++ R = P := List.take_append_drop i P
        have hRhead : R.head hR = P[i]'hi := by
          rw [List.head_eq_getElem_zero hR]; simp [R]
        have hRlast : R.getLast hR = P.getLast hP := by
          have : (L ++ R).getLast (hLR ▸ hP) = R.getLast hR := List.getLast_append_of_ne_nil _ hR
          rw [← this]; congr 1
        have hLhead : L.head hL = P.head hP := by
          have : (L ++ R).head (hLR ▸ hP) = L.head hL := List.head_append_of_ne_nil hL
          rw [← this]; congr 1
        have hLlast : L.getLast hL = P[i - 1]'(by omega) := by
          rw [List.getLast_eq_getElem hL]
          simp [L, hlenL]
        have hQne : R ++ L ≠ [] := List.append_ne_nil_of_left_ne_nil hR L
        refine ⟨R ++ L, hQne, ?_, ?_, ?_, ?_⟩
        · exact (List.perm_append_comm).trans (hLR ▸ List.Perm.refl P)
        · refine isChain_append_of_adj hR hL (isChain_drop hch i) (isChain_take hch i) ?_
          rw [hRlast, hLhead]; exact hclose.symm
        · rw [List.head_append_of_ne_nil hR, hRhead]
        · rw [List.getLast_append_of_ne_nil _ hL, hLlast]; exact hprev
      · by_cases hnext : G.Adj v (P[i + 1]'h1)
        · left
          set L := P.take (i + 1)
          set R := P.drop (i + 1)
          have hlenL : L.length = i + 1 := by simp [L, List.length_take]; omega
          have hL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL
          have hlenR : R.length = P.length - (i + 1) := by simp [R, List.length_drop]
          have hR : R ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
          have hLR : L ++ R = P := List.take_append_drop (i + 1) P
          have hRhead : R.head hR = P[i + 1]'h1 := by
            rw [List.head_eq_getElem_zero hR]; simp [R]
          have hRlast : R.getLast hR = P.getLast hP := by
            have : (L ++ R).getLast (hLR ▸ hP) = R.getLast hR := List.getLast_append_of_ne_nil _ hR
            rw [← this]; congr 1
          have hLhead : L.head hL = P.head hP := by
            have : (L ++ R).head (hLR ▸ hP) = L.head hL := List.head_append_of_ne_nil hL
            rw [← this]; congr 1
          have hLlast : L.getLast hL = P[i]'hi := by
            rw [List.getLast_eq_getElem hL]
            simp [L, hlenL]
          have hRLne : R ++ L ≠ [] := List.append_ne_nil_of_left_ne_nil hR L
          have hRLch : (R ++ L).IsChain G.Adj := by
            refine isChain_append_of_adj hR hL (isChain_drop hch (i + 1))
              (isChain_take hch (i + 1)) ?_
            rw [hRlast, hLhead]; exact hclose.symm
          have hQne : (R ++ L).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hRLne
          refine ⟨(R ++ L).reverse, hQne, ?_, isChain_reverse_adj hRLch, ?_, ?_⟩
          · exact (List.reverse_perm _).trans ((List.perm_append_comm).trans
              (hLR ▸ List.Perm.refl P))
          · rw [List.head_reverse, List.getLast_append_of_ne_nil _ hL, hLlast]
          · rw [List.getLast_reverse, List.head_append_of_ne_nil hR, hRhead]; exact hnext
        · -- `i` is Type-P! First bridge `P[i-1] ~ P[i+1]` via claw-freeness at `P[i]`.
          have hadj_prev : G.Adj (P[i]'hi) (P[i - 1]'(by omega)) := by
            have := isChain_adj_getElem hch (i := i - 1) (by omega)
            have heq : i - 1 + 1 = i := by omega
            simpa [heq] using this.symm
          have hadj_next : G.Adj (P[i]'hi) (P[i + 1]'h1) := isChain_adj_getElem hch h1
          have hv_ne_prev : v ≠ P[i - 1]'(by omega) := fun h => hvP (h ▸ List.getElem_mem _)
          have hv_ne_next : v ≠ P[i + 1]'h1 := fun h => hvP (h ▸ List.getElem_mem _)
          have hprev_ne_next : P[i - 1]'(by omega) ≠ P[i + 1]'h1 :=
            nodup_getElem_ne hnd (by omega) h1 (by omega)
          have hbridge : G.Adj (P[i - 1]'(by omega)) (P[i + 1]'h1) := by
            rcases hclaw (P[i]'hi) v (P[i - 1]'(by omega)) (P[i + 1]'h1)
                hv_ne_prev hv_ne_next hprev_ne_next hvx.symm hadj_prev hadj_next with h | h | h
            · exact (hprev h).elim
            · exact (hnext h).elim
            · exact h
          -- Build popped chain `P' = P.take i ++ P.drop (i + 1)`.
          set x := P[i]'hi
          set L := P.take i
          set R := P.drop (i + 1)
          set P' := L ++ R
          have hlenL : L.length = i := by simp [L, List.length_take]; omega
          have hL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
          have hlenR : R.length = P.length - (i + 1) := by simp [R, List.length_drop]
          have hR : R ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
          have hP'ne : P' ≠ [] := List.append_ne_nil_of_left_ne_nil hL R
          have hLhead : L.head hL = P.head hP := by
            rw [List.head_eq_getElem_zero hL, List.head_eq_getElem_zero hP]; simp [L]
          have hLlast : L.getLast hL = P[i - 1]'(by omega) := by
            rw [List.getLast_eq_getElem hL]
            simp [L, hlenL]
          have hRhead : R.head hR = P[i + 1]'h1 := by
            rw [List.head_eq_getElem_zero hR]; simp [R]
          have hRlast : R.getLast hR = P.getLast hP := by
            have hEq : P.take (i + 1) ++ R = P := List.take_append_drop (i + 1) P
            have hne : P.take (i + 1) ++ R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hR
            have : (P.take (i + 1) ++ R).getLast hne = R.getLast hR :=
              List.getLast_append_of_ne_nil hne hR
            rw [← this]; congr 1
          have hP'ch : P'.IsChain G.Adj := by
            refine isChain_append_of_adj hL hR (isChain_take hch i) (isChain_drop hch (i + 1)) ?_
            rw [hLlast, hRhead]; exact hbridge
          have hP'head : P'.head hP'ne = P.head hP := by
            rw [List.head_append_of_ne_nil hL, hLhead]
          have hP'last : P'.getLast hP'ne = P.getLast hP := by
            rw [List.getLast_append_of_ne_nil _ hR, hRlast]
          have hperm_pop : (x :: P').Perm P := by
            have hdrop : P.drop i = x :: R := List.drop_eq_getElem_cons hi
            have hsplit : L ++ (x :: R) = P := by
              rw [← hdrop]; exact List.take_append_drop i P
            exact List.perm_middle.symm.trans (hsplit ▸ List.Perm.refl _)
          by_cases hxa : G.Adj x (P.head hP)
          · left
            refine ⟨x :: P', List.cons_ne_nil _ _, hperm_pop, ?_, rfl, ?_⟩
            · cases hP'eq : P' with
              | nil => exact (hP'ne hP'eq).elim
              | cons z zs =>
                have hz : z = P.head hP := by
                  rw [← hP'head]; simp [hP'eq]
                subst hz
                exact List.isChain_cons_cons.mpr ⟨hxa, hP'eq ▸ hP'ch⟩
            · rw [List.getLast_cons hP'ne, hP'last]; exact hlast
          · by_cases hxb : G.Adj x (P.getLast hP)
            · left
              have hP'rev : P'.reverse ≠ [] := by simpa using hP'ne
              refine ⟨x :: P'.reverse, List.cons_ne_nil _ _,
                (List.Perm.cons _ (List.reverse_perm P')).trans hperm_pop, ?_, rfl, ?_⟩
              · cases hreq : P'.reverse with
                | nil => exact (hP'rev hreq).elim
                | cons z zs =>
                  have hz : z = P.getLast hP := by
                    rw [← hP'last, ← List.head_reverse (l := P') hP'rev]
                    simp [hreq]
                  subst hz
                  exact List.isChain_cons_cons.mpr ⟨hxb, hreq ▸ isChain_reverse_adj hP'ch⟩
              · rw [List.getLast_cons hP'rev, List.getLast_reverse, hP'head]; exact hhead
            · right
              exact ⟨⟨h0, h1, hvx, hprev, hnext⟩, hbridge, hxa, hxb⟩

/-- Helper: popping a Type-P vertex `P₁[i]` from `P₁` and prepending it to `P₂` produces a valid
2-chain decomposition with strictly smaller Type-P potential. -/
private lemma pop_typeP_step {α : Type*} {G : SimpleGraph α} {v : α}
    {P₁ P₂ : List α} (hd : ChainDecomp G v [P₁, P₂])
    {i : ℕ} (hTP : IsTypeP G v P₁ i)
    (hbridge : G.Adj (P₁[i - 1]'(by obtain ⟨h0, h1, _⟩ := hTP; omega))
                     (P₁[i + 1]'(by obtain ⟨_, h1, _⟩ := hTP; exact h1)))
    (h2 : P₂ ≠ [])
    (hadj2 : G.Adj (P₁[i]'(by obtain ⟨_, h1, _⟩ := hTP; omega)) (P₂.head h2)) :
    let P₁' := P₁.take i ++ P₁.drop (i + 1)
    let P₂' := (P₁[i]'(by obtain ⟨_, h1, _⟩ := hTP; omega)) :: P₂
    ChainDecomp G v [P₁', P₂'] ∧
    typePCount G v P₁' + typePCount G v P₂' < typePCount G v P₁ + typePCount G v P₂ := by
  have h0 : 0 < i := hTP.1
  have h1 : i + 1 < P₁.length := hTP.2.1
  have hvx : G.Adj v (P₁[i]'(by omega)) := hTP.2.2.1
  obtain ⟨h1ne, hch1, hhead1, hlast1⟩ := hd.pieces P₁ (by simp)
  obtain ⟨_, hch2, _, hlast2⟩ := hd.pieces P₂ (by simp)
  set x := P₁[i]'(by omega)
  set L := P₁.take i
  set R := P₁.drop (i + 1)
  set P₁' := L ++ R
  set P₂' := x :: P₂
  have hlenL : L.length = i := by simp [L, List.length_take]; omega
  have hL : L ≠ [] := by intro h; rw [h] at hlenL; simp at hlenL; omega
  have hlenR : R.length = P₁.length - (i + 1) := by simp [R, List.length_drop]
  have hR : R ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
  have hP₁'ne : P₁' ≠ [] := List.append_ne_nil_of_left_ne_nil hL R
  have hLhead : L.head hL = P₁.head h1ne := by
    rw [List.head_eq_getElem_zero hL, List.head_eq_getElem_zero h1ne]; simp [L]
  have hLlast : L.getLast hL = P₁[i - 1]'(by omega) := by
    rw [List.getLast_eq_getElem hL]
    simp [L, hlenL]
  have hRhead : R.head hR = P₁[i + 1]'h1 := by
    rw [List.head_eq_getElem_zero hR]; simp [R]
  have hRlast : R.getLast hR = P₁.getLast h1ne := by
    have hEq : P₁.take (i + 1) ++ R = P₁ := List.take_append_drop (i + 1) P₁
    have hne : P₁.take (i + 1) ++ R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hR
    have : (P₁.take (i + 1) ++ R).getLast hne = R.getLast hR :=
      List.getLast_append_of_ne_nil hne hR
    rw [← this]; congr 1
  have hP₁'ch : P₁'.IsChain G.Adj := by
    refine isChain_append_of_adj hL hR (isChain_take hch1 i) (isChain_drop hch1 (i + 1)) ?_
    rw [hLlast, hRhead]; exact hbridge
  have hP₂'ch : P₂'.IsChain G.Adj := by
    cases P₂ with
    | nil => exact (h2 rfl).elim
    | cons z zs =>
      simp only [List.head_cons] at hadj2
      exact List.isChain_cons_cons.mpr ⟨hadj2, hch2⟩
  have hperm1 : (x :: P₁').Perm P₁ := by
    have hdrop : P₁.drop i = x :: R := List.drop_eq_getElem_cons (by omega)
    have hsplit : L ++ (x :: R) = P₁ := by rw [← hdrop]; exact List.take_append_drop i P₁
    exact List.perm_middle.symm.trans (hsplit ▸ List.Perm.refl _)
  have hflat_perm : [P₁', P₂'].flatten.Perm [P₁, P₂].flatten := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.perm_middle.trans (List.Perm.append_right P₂ hperm1)
  have hd' : ChainDecomp G v [P₁', P₂'] := by
    refine ⟨List.cons_ne_nil _ _, ?_, hflat_perm.nodup_iff.mpr hd.nodup,
      fun hv => hd.not_mem_v (hflat_perm.mem_iff.mp hv),
      fun u hu => hflat_perm.mem_iff.mpr (hd.cover u hu)⟩
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · refine ⟨hP₁'ne, hP₁'ch, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hL, hLhead]; exact hhead1
      · rw [List.getLast_append_of_ne_nil _ hR, hRlast]; exact hlast1
    · refine ⟨List.cons_ne_nil x P₂, hP₂'ch, hvx, ?_⟩
      rw [List.getLast_cons h2]; exact hlast2
  have hlt1 : typePCount G v P₁' < typePCount G v P₁ := typePCount_pop_lt G v P₁ i hTP
  have hle2 : typePCount G v P₂' ≤ typePCount G v P₂ := typePCount_cons_le G v x P₂ hvx
  exact ⟨hd', by omega⟩

/-- Step 5c: A 2-chain decomposition of `G - v` yields `G.IsHamiltonian`, proved by strong
induction on the Type-P potential `Φ(P₁, P₂)`. -/
private lemma isHamiltonian_of_two_chains {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {v : α} (hcard : 3 ≤ Fintype.card α)
    (hclaw : IsClawFree G) (hconn : (G.induce {x | G.Adj v x}).Connected) :
    ∀ (m : ℕ) (P₁ P₂ : List α), typePCount G v P₁ + typePCount G v P₂ = m →
      ChainDecomp G v [P₁, P₂] → G.IsHamiltonian := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P₁ P₂ hm hd
    obtain ⟨h1, hch1, hh1, hl1⟩ := hd.pieces P₁ (by simp)
    obtain ⟨h2, hch2, hh2, hl2⟩ := hd.pieces P₂ (by simp)
    have hnd12 : (P₁ ++ P₂).Nodup := by simpa using hd.nodup
    have ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp hnd12
    have hv12 : v ∉ P₁ ++ P₂ := by simpa using hd.not_mem_v
    have hv1 : v ∉ P₁ := fun h => hv12 (List.mem_append_left _ h)
    have hv2 : v ∉ P₂ := fun h => hv12 (List.mem_append_right _ h)
    have hcov12 : ∀ u : α, u ≠ v → u ∈ P₁ ∨ u ∈ P₂ := by
      intro u hu
      have := hd.cover u hu
      simpa using this
    set a₁ := P₁.head h1
    set b₁ := P₁.getLast h1
    set a₂ := P₂.head h2
    set b₂ := P₂.getLast h2
    -- Helper to finish when we have a single permutation of `P₁ ++ P₂` that is a chain with endpoints in S
    have hfinish : ∀ (Q : List α) (hQ : Q ≠ []), Q.Perm (P₁ ++ P₂) → Q.IsChain G.Adj →
        G.Adj v (Q.head hQ) → G.Adj v (Q.getLast hQ) → G.IsHamiltonian := by
      intro Q hQ hperm hQch hQh hQl
      apply isHamiltonian_of_single_chain hcard (v := v) (P := Q)
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
      · intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact ⟨hQ, hQch, hQh, hQl⟩
      · simpa using hperm.nodup_iff.mpr hnd12
      · simpa using fun hv => hv12 (hperm.mem_iff.mp hv)
      · intro u hu; simpa using hperm.mem_iff.mpr (by simpa using hd.cover u hu)
    -- Case 1: any endpoint of P₁ is adjacent to any endpoint of P₂.
    by_cases ha1a2 : G.Adj a₁ a₂
    · have hd1 := chainDecomp_merge_two hd h1 h2 ha1a2
      exact isHamiltonian_of_single_chain hcard hd1
    by_cases ha1b2 : G.Adj a₁ b₂
    · exact hfinish (P₂ ++ P₁) (List.append_ne_nil_of_left_ne_nil h2 P₁)
        List.perm_append_comm (isChain_append_of_adj h2 h1 hch2 hch1 ha1b2.symm)
        (by rw [List.head_append_of_ne_nil h2]; exact hh2)
        (by rw [List.getLast_append_of_ne_nil _ h1]; exact hl1)
    by_cases hb1a2 : G.Adj b₁ a₂
    · exact hfinish (P₁ ++ P₂) (List.append_ne_nil_of_left_ne_nil h1 P₂)
        (List.Perm.refl _) (isChain_append_of_adj h1 h2 hch1 hch2 hb1a2)
        (by rw [List.head_append_of_ne_nil h1]; exact hh1)
        (by rw [List.getLast_append_of_ne_nil _ h2]; exact hl2)
    by_cases hb1b2 : G.Adj b₁ b₂
    · have h2r : P₂.reverse ≠ [] := by simpa using h2
      exact hfinish (P₁ ++ P₂.reverse) (List.append_ne_nil_of_left_ne_nil h1 _)
        (List.Perm.append_left P₁ (List.reverse_perm P₂))
        (isChain_append_of_adj h1 h2r hch1 (isChain_reverse_adj hch2)
          (by rw [List.head_reverse]; exact hb1b2))
        (by rw [List.head_append_of_ne_nil h1]; exact hh1)
        (by rw [List.getLast_append_of_ne_nil _ h2r, List.getLast_reverse]; exact hh2)
    -- Case 2: No edges between {a₁, b₁} and {a₂, b₂}.
    have hcyc1 : 2 ≤ P₁.length → G.Adj a₁ b₁ := by
      intro hlen
      have hne_ab : a₁ ≠ b₁ := by
        rw [show a₁ = P₁[0]'(by omega) from List.head_eq_getElem_zero h1,
            show b₁ = P₁[P₁.length - 1]'(by omega) from List.getLast_eq_getElem h1]
        exact nodup_getElem_ne hnd1 (by omega) (by omega) (by omega)
      have hne_a1a2 : a₁ ≠ a₂ := fun h => hdisj a₁ (List.head_mem h1) a₂ (List.head_mem h2) h
      have hne_b1a2 : b₁ ≠ a₂ := fun h => hdisj b₁ (List.getLast_mem h1) a₂ (List.head_mem h2) h
      rcases hclaw v a₁ b₁ a₂ hne_ab hne_a1a2 hne_b1a2 hh1 hl1 hh2 with h | h | h
      · exact h
      · exact (ha1a2 h).elim
      · exact (hb1a2 h).elim
    have hcyc2 : 2 ≤ P₂.length → G.Adj a₂ b₂ := by
      intro hlen
      have hne_ab : a₂ ≠ b₂ := by
        rw [show a₂ = P₂[0]'(by omega) from List.head_eq_getElem_zero h2,
            show b₂ = P₂[P₂.length - 1]'(by omega) from List.getLast_eq_getElem h2]
        exact nodup_getElem_ne hnd2 (by omega) (by omega) (by omega)
      have hne_a2a1 : a₂ ≠ a₁ := fun h => hdisj a₁ (List.head_mem h1) a₂ (List.head_mem h2) h.symm
      have hne_b2a1 : b₂ ≠ a₁ := fun h => hdisj a₁ (List.head_mem h1) b₂ (List.getLast_mem h2) h.symm
      rcases hclaw v a₂ b₂ a₁ hne_ab hne_a2a1 hne_b2a1 hh2 hl2 hh1 with h | h | h
      · exact h
      · exact (ha1a2 h.symm).elim
      · exact (ha1b2 h.symm).elim
    -- Use connectedness of G[N_G(v)] to find an edge x ~ y crossing from P₁ ∩ N_G(v) to P₂ ∩ N_G(v).
    obtain ⟨⟨x, hvx⟩, ⟨y, hvy⟩, hxy, hxP1, hyNotP1⟩ :=
      exists_adj_crossing hconn (fun u => u.1 ∈ P₁)
        (a := ⟨a₁, hh1⟩) (b := ⟨a₂, hh2⟩) (List.head_mem h1)
        (fun h => hdisj a₂ h a₂ (List.head_mem h2) rfl)
    have hyP2 : y ∈ P₂ := by
      rcases hcov12 y hvy.ne.symm with h | h
      · exact (hyNotP1 h).elim
      · exact h
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxP1
    obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hyP2
    have hres1 := reroute_or_strict_typeP hclaw h1 hnd1 hch1 hv1 hh1 hl1 hcyc1 hi (hxi.symm ▸ hvx)
    have hres2 := reroute_or_strict_typeP hclaw h2 hnd2 hch2 hv2 hh2 hl2 hcyc2 hj (hyj.symm ▸ hvy)
    rcases hres1 with ⟨Q₁, hQ₁, hQ₁perm, hQ₁ch, hQ₁head, hQ₁last⟩ | ⟨hTP1, hbr1, hnx_a1, _⟩
    · rcases hres2 with ⟨Q₂, hQ₂, hQ₂perm, hQ₂ch, hQ₂head, hQ₂last⟩ | ⟨hTP2, hbr2, hny_a2, _⟩
      · -- Both re-routable! Join Q₁.reverse ++ Q₂ along x ~ y!
        have hQ₁rev : Q₁.reverse ≠ [] := by simpa using hQ₁
        refine hfinish (Q₁.reverse ++ Q₂) (List.append_ne_nil_of_left_ne_nil hQ₁rev Q₂)
          (((List.reverse_perm Q₁).trans hQ₁perm).append hQ₂perm)
          (isChain_append_of_adj hQ₁rev hQ₂ (isChain_reverse_adj hQ₁ch) hQ₂ch ?_)
          (by rw [List.head_append_of_ne_nil hQ₁rev, List.head_reverse]; exact hQ₁last)
          (by rw [List.getLast_append_of_ne_nil _ hQ₂]; exact hQ₂last)
        rw [List.getLast_reverse, hQ₁head, hQ₂head, hxi, hyj]
        exact hxy
      · -- y is strict Type-P in P₂ → pop y from P₂ and prepend to P₁!
        have hj0 : 0 < j := hTP2.1
        have hy_ne_a2 : P₂[j]'hj ≠ a₂ := by
          rw [show a₂ = P₂[0]'(by omega) from List.head_eq_getElem_zero h2]
          exact nodup_getElem_ne hnd2 hj (by omega) (by omega)
        have hy_ne_a1 : P₂[j]'hj ≠ a₁ := fun h =>
          hdisj a₁ (List.head_mem h1) (P₂[j]'hj) (List.getElem_mem _) h.symm
        have ha2_ne_a1 : a₂ ≠ a₁ := fun h =>
          hdisj a₁ (List.head_mem h1) a₂ (List.head_mem h2) h.symm
        have hy_adj_a1 : G.Adj (P₂[j]'hj) a₁ := by
          rcases hclaw v (P₂[j]'hj) a₂ a₁ hy_ne_a2 hy_ne_a1 ha2_ne_a1
              (hyj.symm ▸ hvy) hh2 hh1 with h | h | h
          · exact (hny_a2 h).elim
          · exact h
          · exact (ha1a2 h.symm).elim
        have hd_sw : ChainDecomp G v [P₂, P₁] :=
          chainDecomp_perm (List.Perm.swap P₁ P₂ []) hd
        have ⟨hd', hlt⟩ := pop_typeP_step hd_sw hTP2 hbr2 h1 hy_adj_a1
        exact ih _ (by omega) _ _ rfl hd'
    · -- x is strict Type-P in P₁ → pop x from P₁ and prepend to P₂!
      have hi0 : 0 < i := hTP1.1
      have hx_ne_a1 : P₁[i]'hi ≠ a₁ := by
        rw [show a₁ = P₁[0]'(by omega) from List.head_eq_getElem_zero h1]
        exact nodup_getElem_ne hnd1 hi (by omega) (by omega)
      have hx_ne_a2 : P₁[i]'hi ≠ a₂ := fun h =>
        hdisj (P₁[i]'hi) (List.getElem_mem _) a₂ (List.head_mem h2) h
      have ha1_ne_a2 : a₁ ≠ a₂ := fun h =>
        hdisj a₁ (List.head_mem h1) a₂ (List.head_mem h2) h
      have hx_adj_a2 : G.Adj (P₁[i]'hi) a₂ := by
        rcases hclaw v (P₁[i]'hi) a₁ a₂ hx_ne_a1 hx_ne_a2 ha1_ne_a2
            (hxi.symm ▸ hvx) hh1 hh2 with h | h | h
        · exact (hnx_a1 h).elim
        · exact h
        · exact (ha1a2 h).elim
      have ⟨hd', hlt⟩ := pop_typeP_step hd hTP1 hbr1 h2 hx_adj_a2
      exact ih _ (by omega) _ _ rfl hd'

/-- **Ryjáček Closure Reflection**: if `G` is claw-free on `≥ 3` vertices, `N_G(v)` is connected,
and `localComplete G v` is Hamiltonian, then `G` is Hamiltonian. -/
lemma isHamiltonian_of_localComplete {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {v : α} (hcard : 3 ≤ Fintype.card α)
    (hclaw : IsClawFree G)
    (hconn : (G.induce {x | G.Adj v x}).Connected)
    (hham : (localComplete G v).IsHamiltonian) :
    G.IsHamiltonian := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp⟩ := hham.exists_isHamiltonianCycle v
  -- Extract `L = p.tail.support.dropLast`, covering `α \ {v}` as a `G_v`-chain.
  set S := p.tail.support
  have hS_nodup : S.Nodup := hp.isHamiltonian_tail.isPath.support_nodup
  have hS_cov : ∀ x : α, x ∈ S := hp.isHamiltonian_tail.mem_support
  have hS_len : S.length = Fintype.card α := by
    have h1 := hp.isHamiltonian_tail.length_add_one_eq
    have h2 : S.length = p.tail.length + 1 := Walk.length_support p.tail
    omega
  have hS_ne : S ≠ [] := by intro h; simp [h] at hS_len; omega
  have hS_last : S.getLast hS_ne = v := Walk.getLast_support p.tail
  have hS_eq : S.dropLast ++ [v] = S := by
    rw [← hS_last]; exact List.dropLast_append_getLast hS_ne
  set L := S.dropLast
  have hL_len : L.length = Fintype.card α - 1 := by
    simp [L, List.length_dropLast, hS_len]
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len; omega
  have hL_nodup : L.Nodup := (List.nodup_append.mp (hS_eq ▸ hS_nodup)).1
  have hv_not_L : v ∉ L := by
    intro hvL
    exact (List.nodup_append.mp (hS_eq ▸ hS_nodup)).2.2 v hvL v (List.mem_singleton_self v) rfl
  have hL_cov : ∀ x : α, x ≠ v → x ∈ L := by
    intro x hxv
    have hxS := hS_cov x
    rw [← hS_eq, List.mem_append, List.mem_singleton] at hxS
    exact hxS.resolve_right hxv
  have hS_ch : S.IsChain (localComplete G v).Adj := isChain_support_walk p.tail
  have hL_ch : L.IsChain (localComplete G v).Adj := by
    have : L <+: S := by rw [← hS_eq]; exact List.prefix_append L [v]
    exact hS_ch.prefix this
  have hL_head_adj : G.Adj v (L.head hL_ne) := by
    have hheadS : S.head hS_ne = p.snd := Walk.head_support p.tail
    have hheadL : L.head hL_ne = S.head hS_ne := by
      have : (L ++ [v]).head (hS_eq ▸ hS_ne) = L.head hL_ne := List.head_append_of_ne_nil hL_ne
      rw [← this]; congr 1
    rw [hheadL, hheadS]
    exact (localComplete_adj_self_iff G v p.snd).mp (p.adj_snd hp.not_nil)
  have hL_last_adj : G.Adj v (L.getLast hL_ne) := by
    have hstep : (localComplete G v).Adj (L.getLast hL_ne) v := by
      have hch_app : (L ++ [v]).IsChain (localComplete G v).Adj := hS_eq ▸ hS_ch
      have hlen_lt : L.length - 1 + 1 < (L ++ [v]).length := by simp; omega
      have hidx := isChain_adj_getElem hch_app hlen_lt
      have h1 : (L ++ [v])[L.length - 1]'(by simp) = L.getLast hL_ne := by
        rw [List.getElem_append_left (by omega)]
        exact (List.getLast_eq_getElem hL_ne).symm
      have h2 : (L ++ [v])[L.length - 1 + 1]'hlen_lt = v := by
        have heq : L.length - 1 + 1 = L.length := by omega
        simp [heq]
      rwa [h1, h2] at hidx
    exact (localComplete_adj_self_iff G v (L.getLast hL_ne)).mp hstep.symm
  -- Split `L` at every added edge to get a `ChainDecomp G v Ps`.
  rcases hLeq : L with _ | ⟨x, t⟩
  · exact (hL_ne hLeq).elim
  · rw [hLeq] at hL_ch hL_nodup hv_not_L hL_cov
    obtain ⟨q, qs, _, hflat, ⟨hqne, hqhead⟩, hall, hps_head, hdl_last, hlast_eq⟩ :=
      splitNonEdge_cons_spec G v t x hL_ch
    have hdecomp : ChainDecomp G v (q :: qs) := by
      refine ⟨List.cons_ne_nil q qs, ?_, hflat ▸ hL_nodup, hflat ▸ hv_not_L,
        fun u hu => hflat ▸ hL_cov u hu⟩
      intro Q hQ
      obtain ⟨hQne, hQch⟩ := hall Q hQ
      refine ⟨hQne, hQch, ?_, ?_⟩
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · rw [hqhead]
          simpa [hLeq] using hL_head_adj
        · exact hps_head Q hQ' hQne
      · have hsplit := List.dropLast_append_getLast (List.cons_ne_nil q qs)
        have hQmem : Q ∈ (q :: qs).dropLast ++ [(q :: qs).getLast (List.cons_ne_nil q qs)] := by
          rwa [hsplit]
        rcases List.mem_append.mp hQmem with hQdl | hQlast
        · exact hdl_last Q hQdl hQne
        · simp only [List.mem_singleton] at hQlast
          subst hQlast
          rw [hlast_eq hQne]
          simpa [hLeq] using hL_last_adj
    rcases reduce_chainDecomp hclaw (q :: qs).length (q :: qs) rfl hdecomp with
      ⟨P, hd1⟩ | ⟨P₁, P₂, hd2⟩
    · exact isHamiltonian_of_single_chain hcard hd1
    · exact isHamiltonian_of_two_chains hcard hclaw hconn _ P₁ P₂ rfl hd2

/-! ### Section 3: Part 2 — Closed 2-Connected `{K_{1,3}, P₅}`-Free Graphs -/

private def IsMaxClique {α : Type*} (H : SimpleGraph α) (Q : Finset α) : Prop :=
  H.IsClique (Q : Set α) ∧ ∀ v : α, v ∉ Q → ∃ u ∈ Q, ¬H.Adj v u

private lemma maxClique_eq_of_subset {α : Type*} {H : SimpleGraph α} {Q Q' : Finset α}
    (hQ : IsMaxClique H Q) (hQ' : H.IsClique (Q' : Set α)) (hsub : Q ⊆ Q') : Q' = Q := by
  apply Finset.Subset.antisymm _ hsub
  intro v hv
  by_contra hvQ
  obtain ⟨u, huQ, hnu⟩ := hQ.2 v hvQ
  have hne : v ≠ u := fun h => hvQ (h ▸ huQ)
  exact hnu (hQ' hv (hsub huQ) hne)

private lemma exists_maxClique_superset {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (C : Finset α) (hC : H.IsClique (C : Set α)) :
    ∃ Q : Finset α, C ⊆ Q ∧ IsMaxClique H Q := by
  classical
  let S : Finset (Finset α) := Finset.univ.filter fun Q => C ⊆ Q ∧ H.IsClique (Q : Set α)
  have hCS : C ∈ S := by simp [S, hC]
  obtain ⟨Q, hQS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨C, hCS⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQS
  refine ⟨Q, hQS.1, hQS.2, ?_⟩
  intro v hvQ
  by_contra hall
  push Not at hall
  have hcl : H.IsClique ((insert v Q : Finset α) : Set α) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hall b hb
    · exact (hall a ha).symm
    · exact hQS.2 ha hb hab
  have hinsS : insert v Q ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.Subset.trans hQS.1 (Finset.subset_insert v Q), hcl⟩
  have hle := hmax (insert v Q) hinsS
  rw [Finset.card_insert_of_notMem hvQ] at hle
  omega

/-- In a closed claw-free graph, two distinct maximal cliques share at most one vertex. -/
private lemma maxClique_inter_le_one {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {Q₁ Q₂ : Finset α} (hQ₁ : IsMaxClique H Q₁) (hQ₂ : IsMaxClique H Q₂) (hne : Q₁ ≠ Q₂)
    {x y : α} (hx₁ : x ∈ Q₁) (hx₂ : x ∈ Q₂) (hy₁ : y ∈ Q₁) (hy₂ : y ∈ Q₂) :
    x = y := by
  by_contra hxy
  have hnsub : ¬(Q₁ ⊆ Q₂) := fun h => hne (maxClique_eq_of_subset hQ₁ hQ₂.1 h).symm
  obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hnsub
  obtain ⟨b, hb₂, hnab⟩ := hQ₂.2 a ha₂
  have hb₁ : b ∉ Q₁ := by
    intro hb₁
    have hab : a ≠ b := fun h => ha₂ (h ▸ hb₂)
    exact hnab (hQ₁.1 ha₁ hb₁ hab)
  have hax : a ≠ x := fun h => ha₂ (h ▸ hx₂)
  have hbx : b ≠ x := fun h => hb₁ (h ▸ hx₁)
  have hay : a ≠ y := fun h => ha₂ (h ▸ hy₂)
  have hby : b ≠ y := fun h => hb₁ (h ▸ hy₁)
  have hab : a ≠ b := fun h => ha₂ (h ▸ hb₂)
  have hxa : H.Adj x a := hQ₁.1 hx₁ ha₁ hax.symm
  have hya : H.Adj y a := hQ₁.1 hy₁ ha₁ hay.symm
  have hxy_adj : H.Adj x y := hQ₁.1 hx₁ hy₁ hxy
  have hxb : H.Adj x b := hQ₂.1 hx₂ hb₂ hbx.symm
  have hyb : H.Adj y b := hQ₂.1 hy₂ hb₂ hby.symm
  have hconn_x : (H.induce {z | H.Adj x z}).Connected := by
    have : Nonempty ↥{z | H.Adj x z} := ⟨⟨y, hxy_adj⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ z : ↥{z | H.Adj x z},
        (H.induce {z | H.Adj x z}).Reachable ⟨y, hxy_adj⟩ z := by
      rintro ⟨z, hxz⟩
      by_cases hza : z = a
      · subst hza; exact SimpleGraph.Adj.reachable hya
      · by_cases hzb : z = b
        · subst hzb; exact SimpleGraph.Adj.reachable hyb
        · rcases hclaw x z a b hza hzb hab hxz hxa hxb with h | h | h
          · exact (SimpleGraph.Adj.reachable (G := H.induce {z | H.Adj x z})
              (u := ⟨y, hxy_adj⟩) (v := ⟨a, hxa⟩) hya).trans
              (SimpleGraph.Adj.reachable h.symm)
          · exact (SimpleGraph.Adj.reachable (G := H.induce {z | H.Adj x z})
              (u := ⟨y, hxy_adj⟩) (v := ⟨b, hxb⟩) hyb).trans
              (SimpleGraph.Adj.reachable h.symm)
          · exact (hnab h).elim
    exact (hreach u).symm.trans (hreach v)
  have hcl_x : H.IsClique {z | H.Adj x z} := by
    by_contra hnc
    exact hclosed x ⟨hconn_x, hnc⟩
  exact hnab (hcl_x hxa hxb hab)

/-- In a closed claw-free graph, each vertex `v` either has a clique neighborhood (lying in a
unique maximal clique `insert v N(v)`), or its neighborhood partitions into two disjoint nonempty
cliques `A, B` with no cross-edges (so `insert v A` and `insert v B` are the exact two maximal
cliques containing `v`). -/
private lemma neighborhood_dichotomy {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) (v : α) :
    (H.IsClique {x | H.Adj v x} ∧
      ∃ Q₀ : Finset α, IsMaxClique H Q₀ ∧ v ∈ Q₀ ∧
        ∀ Q : Finset α, IsMaxClique H Q → v ∈ Q → Q = Q₀) ∨
    (¬H.IsClique {x | H.Adj v x} ∧
      ∃ Q₁ Q₂ : Finset α, Q₁ ≠ Q₂ ∧ IsMaxClique H Q₁ ∧ IsMaxClique H Q₂ ∧ v ∈ Q₁ ∧ v ∈ Q₂ ∧
        (∀ Q : Finset α, IsMaxClique H Q → v ∈ Q → Q = Q₁ ∨ Q = Q₂) ∧
        (∀ x ∈ Q₁, ∀ y ∈ Q₂, x ≠ v → y ≠ v → ¬H.Adj x y)) := by
  classical
  by_cases hcl : H.IsClique {x | H.Adj v x}
  · left
    let Q₀ : Finset α := insert v (Finset.univ.filter (H.Adj v))
    have hQ₀_cl : H.IsClique (Q₀ : Set α) := by
      intro x hx y hy hxy
      simp only [Q₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hy
      · exact hx.symm
      · exact hcl hx hy hxy
    have hQ₀_max : IsMaxClique H Q₀ := by
      refine ⟨hQ₀_cl, fun w hw => ⟨v, Finset.mem_insert_self v _, ?_⟩⟩
      simp only [Q₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hw
      exact fun h => hw.2 h.symm
    refine ⟨hcl, Q₀, hQ₀_max, Finset.mem_insert_self v _, fun Q hQ hvQ => ?_⟩
    have hsub : Q ⊆ Q₀ := by
      intro u hu
      by_cases huv : u = v
      · simp [Q₀, huv]
      · simp only [Q₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (hQ.1 hvQ hu (Ne.symm huv))
    exact (maxClique_eq_of_subset hQ hQ₀_cl hsub).symm
  · right
    have hnc : ¬(H.induce {x | H.Adj v x}).Connected := fun hc => hclosed v ⟨hc, hcl⟩
    have hex : ∃ a b : α, H.Adj v a ∧ H.Adj v b ∧ a ≠ b ∧ ¬H.Adj a b := by
      by_contra h
      push Not at h
      exact hcl fun a ha b hb hab => h a b ha hb hab
    obtain ⟨a, b, hva, hvb, hab, hnab⟩ := hex
    let A : Finset α := Finset.univ.filter fun u => H.Adj v u ∧ (u = a ∨ H.Adj a u)
    let B : Finset α := Finset.univ.filter fun u => H.Adj v u ∧ (u = b ∨ H.Adj b u)
    have haA : a ∈ A := by simp [A, hva]
    have hbB : b ∈ B := by simp [B, hvb]
    have hcov : ∀ u : α, H.Adj v u → u ∈ A ∨ u ∈ B := by
      intro u hvu
      by_cases hua : u = a
      · subst hua; exact Or.inl haA
      · by_cases hub : u = b
        · subst hub; exact Or.inr hbB
        · rcases hclaw v u a b hua hub hab hvu hva hvb with h | h | h
          · exact Or.inl (by simp [A, hvu, h.symm])
          · exact Or.inr (by simp [B, hvu, h.symm])
          · exact (hnab h).elim
    have hreach_a : ∀ u (hu : u ∈ A),
        (H.induce {x | H.Adj v x}).Reachable ⟨a, hva⟩ ⟨u, (Finset.mem_filter.mp hu).2.1⟩ := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      rcases hu'.2 with rfl | h
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    have hreach_b : ∀ u (hu : u ∈ B),
        (H.induce {x | H.Adj v x}).Reachable ⟨b, hvb⟩ ⟨u, (Finset.mem_filter.mp hu).2.1⟩ := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      rcases hu'.2 with rfl | h
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    have hnot_ab_reach : ¬(H.induce {x | H.Adj v x}).Reachable ⟨a, hva⟩ ⟨b, hvb⟩ := by
      intro hrab
      apply hnc
      have : Nonempty ↥{x | H.Adj v x} := ⟨⟨a, hva⟩⟩
      refine ⟨fun x y => ?_⟩
      have hto_a : ∀ z : ↥{x | H.Adj v x}, (H.induce {x | H.Adj v x}).Reachable ⟨a, hva⟩ z := by
        rintro ⟨z, hvz⟩
        rcases hcov z hvz with hzA | hzB
        · exact hreach_a z hzA
        · exact hrab.trans (hreach_b z hzB)
      exact (hto_a x).symm.trans (hto_a y)
    have hdisj : ∀ u ∈ A, u ∉ B := by
      intro u huA huB
      exact hnot_ab_reach ((hreach_a u huA).trans (hreach_b u huB).symm)
    have hno_cross : ∀ x ∈ A, ∀ y ∈ B, ¬H.Adj x y := by
      intro x hxA y hyB hxy
      have hadj' : (H.induce {x | H.Adj v x}).Adj
          ⟨x, (Finset.mem_filter.mp hxA).2.1⟩ ⟨y, (Finset.mem_filter.mp hyB).2.1⟩ := hxy
      exact hnot_ab_reach (((hreach_a x hxA).trans hadj'.reachable).trans
        (hreach_b y hyB).symm)
    have hA_cl : H.IsClique (A : Set α) := by
      intro x hx y hy hxy
      have hvx : H.Adj v x := (Finset.mem_filter.mp hx).2.1
      have hvy : H.Adj v y := (Finset.mem_filter.mp hy).2.1
      have hxb : x ≠ b := fun h => hdisj x hx (h ▸ hbB)
      have hyb : y ≠ b := fun h => hdisj y hy (h ▸ hbB)
      rcases hclaw v x y b hxy hxb hyb hvx hvy hvb with h | h | h
      · exact h
      · exact (hno_cross x hx b hbB h).elim
      · exact (hno_cross y hy b hbB h).elim
    have hB_cl : H.IsClique (B : Set α) := by
      intro x hx y hy hxy
      have hvx : H.Adj v x := (Finset.mem_filter.mp hx).2.1
      have hvy : H.Adj v y := (Finset.mem_filter.mp hy).2.1
      have hxa : x ≠ a := fun h => hdisj a haA (h ▸ hx)
      have hya : y ≠ a := fun h => hdisj a haA (h ▸ hy)
      rcases hclaw v x y a hxy hxa hya hvx hvy hva with h | h | h
      · exact h
      · exact (hno_cross a haA x hx h.symm).elim
      · exact (hno_cross a haA y hy h.symm).elim
    let Q₁ : Finset α := insert v A
    let Q₂ : Finset α := insert v B
    have hQ₁_cl : H.IsClique (Q₁ : Set α) := by
      intro x hx y hy hxy
      simp only [Q₁, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp hy).2.1
      · exact (Finset.mem_filter.mp hx).2.1.symm
      · exact hA_cl hx hy hxy
    have hQ₂_cl : H.IsClique (Q₂ : Set α) := by
      intro x hx y hy hxy
      simp only [Q₂, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp hy).2.1
      · exact (Finset.mem_filter.mp hx).2.1.symm
      · exact hB_cl hx hy hxy
    have hQ₁_max : IsMaxClique H Q₁ := by
      refine ⟨hQ₁_cl, fun w hw => ?_⟩
      by_cases hvw : H.Adj v w
      · rcases hcov w hvw with hwA | hwB
        · exact (hw (Finset.mem_insert_of_mem hwA)).elim
        · exact ⟨a, Finset.mem_insert_of_mem haA, fun h => hno_cross a haA w hwB h.symm⟩
      · exact ⟨v, Finset.mem_insert_self v A, fun h => hvw h.symm⟩
    have hQ₂_max : IsMaxClique H Q₂ := by
      refine ⟨hQ₂_cl, fun w hw => ?_⟩
      by_cases hvw : H.Adj v w
      · rcases hcov w hvw with hwA | hwB
        · exact ⟨b, Finset.mem_insert_of_mem hbB, fun h => hno_cross w hwA b hbB h⟩
        · exact (hw (Finset.mem_insert_of_mem hwB)).elim
      · exact ⟨v, Finset.mem_insert_self v B, fun h => hvw h.symm⟩
    have hne12 : Q₁ ≠ Q₂ := by
      intro heq
      have ha2 : a ∈ Q₂ := heq ▸ Finset.mem_insert_of_mem haA
      rcases Finset.mem_insert.mp ha2 with rfl | haB
      · exact hva.ne rfl
      · exact hdisj a haA haB
    refine ⟨hcl, Q₁, Q₂, hne12, hQ₁_max, hQ₂_max,
      Finset.mem_insert_self v A, Finset.mem_insert_self v B, ?_, ?_⟩
    · intro Q hQ hvQ
      by_cases hexA : ∃ x ∈ Q, x ∈ A
      · left
        obtain ⟨x, hxQ, hxA⟩ := hexA
        have hsub : Q ⊆ Q₁ := by
          intro u hu
          by_cases huv : u = v
          · simp [Q₁, huv]
          · rcases hcov u (hQ.1 hvQ hu (Ne.symm huv)) with huA | huB
            · exact Finset.mem_insert_of_mem huA
            · exfalso
              have hux : u ≠ x := fun h => hdisj x hxA (h ▸ huB)
              exact hno_cross x hxA u huB (hQ.1 hxQ hu hux.symm)
        exact (maxClique_eq_of_subset hQ hQ₁_cl hsub).symm
      · right
        push Not at hexA
        have hsub : Q ⊆ Q₂ := by
          intro u hu
          by_cases huv : u = v
          · simp [Q₂, huv]
          · rcases hcov u (hQ.1 hvQ hu (Ne.symm huv)) with huA | huB
            · exact (hexA u hu huA).elim
            · exact Finset.mem_insert_of_mem huB
        exact (maxClique_eq_of_subset hQ hQ₂_cl hsub).symm
    · intro x hx y hy hxv hyv
      have hxA : x ∈ A := (Finset.mem_insert.mp hx).resolve_left hxv
      have hyB : y ∈ B := (Finset.mem_insert.mp hy).resolve_left hyv
      exact hno_cross x hxA y hyB

/-! #### Root Graph `rootGraph H` on `Finset α ⊕ α` -/

/-- Incidence between an `H`-vertex `v` and a root-graph vertex `w : Finset α ⊕ α`:
maximal cliques containing `v` on the left, plus a pendant copy `Sum.inr v` when `N_H(v)` is a
clique. -/
private def rootInc {α : Type*} (H : SimpleGraph α) (v : α) : Finset α ⊕ α → Prop
  | Sum.inl Q => IsMaxClique H Q ∧ v ∈ Q
  | Sum.inr u => u = v ∧ H.IsClique {x | H.Adj v x}

/-- The root graph `F` on `Finset α ⊕ α` whose line graph (on active edges) is `H`. -/
private def rootGraph {α : Type*} (H : SimpleGraph α) : SimpleGraph (Finset α ⊕ α) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ ∃ v : α, rootInc H v w₁ ∧ rootInc H v w₂
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def rootGraphWithout {α : Type*} (H : SimpleGraph α) (v : α) :
    SimpleGraph (Finset α ⊕ α) where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ ∃ u : α, u ≠ v ∧ rootInc H u w₁ ∧ rootInc H u w₂
  symm := ⟨fun _ _ ⟨hne, u, huv, h1, h2⟩ => ⟨hne.symm, u, huv, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma rootInc_two_endpoints {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v) (v : α) :
    ∃ w₁ w₂ : Finset α ⊕ α, w₁ ≠ w₂ ∧ ∀ w, rootInc H v w ↔ w = w₁ ∨ w = w₂ := by
  rcases neighborhood_dichotomy hclaw hclosed v with
    ⟨hcl, Q₀, hQ₀, hvQ₀, huniq⟩ | ⟨hncl, Q₁, Q₂, hne, hQ₁, hQ₂, hvQ₁, hvQ₂, huniq, _⟩
  · refine ⟨Sum.inl Q₀, Sum.inr v, Sum.inl_ne_inr, fun w => ?_⟩
    cases w with
    | inl Q =>
      simp only [rootInc, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun ⟨hQ, hvQ⟩ => huniq Q hQ hvQ, fun h => h ▸ ⟨hQ₀, hvQ₀⟩⟩
    | inr u =>
      simp only [rootInc, reduceCtorEq, Sum.inr.injEq, false_or]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hcl⟩⟩
  · refine ⟨Sum.inl Q₁, Sum.inl Q₂, fun h => hne (Sum.inl.inj h), fun w => ?_⟩
    cases w with
    | inl Q =>
      simp only [rootInc, Sum.inl.injEq]
      exact ⟨fun ⟨hQ, hvQ⟩ => huniq Q hQ hvQ,
        fun h => h.elim (fun h => h ▸ ⟨hQ₁, hvQ₁⟩) (fun h => h ▸ ⟨hQ₂, hvQ₂⟩)⟩
    | inr u =>
      simp only [rootInc, reduceCtorEq, or_self, iff_false]
      exact fun ⟨_, hcl⟩ => hncl hcl

private lemma rootInc_other_endpoint {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {v : α} {w : Finset α ⊕ α} (hw : rootInc H v w) :
    ∃ w' : Finset α ⊕ α, w' ≠ w ∧ rootInc H v w' ∧
      ∀ z, rootInc H v z ↔ z = w ∨ z = w' := by
  obtain ⟨w₁, w₂, hne, hiff⟩ := rootInc_two_endpoints hclaw hclosed v
  rcases (hiff w).mp hw with rfl | rfl
  · exact ⟨w₂, hne.symm, (hiff w₂).mpr (Or.inr rfl), hiff⟩
  · exact ⟨w₁, hne, (hiff w₁).mpr (Or.inl rfl), fun z => (hiff z).trans or_comm⟩

private lemma rootInc_third_eq {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {v : α} {w₁ w₂ w₃ : Finset α ⊕ α} (h12 : w₁ ≠ w₂)
    (h1 : rootInc H v w₁) (h2 : rootInc H v w₂) (h3 : rootInc H v w₃) :
    w₃ = w₁ ∨ w₃ = w₂ := by
  obtain ⟨w', hne', _, hiff⟩ := rootInc_other_endpoint hclaw hclosed h1
  have h2' : w₂ = w' := ((hiff w₂).mp h2).resolve_left h12.symm
  subst h2'
  exact (hiff w₃).mp h3

private lemma unique_of_rootAdj {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₁ w₂ : Finset α ⊕ α} (hne : w₁ ≠ w₂) {v₁ v₂ : α}
    (h1 : rootInc H v₁ w₁) (h2 : rootInc H v₁ w₂)
    (h3 : rootInc H v₂ w₁) (h4 : rootInc H v₂ w₂) : v₁ = v₂ := by
  cases w₁ with
  | inr u => exact h1.1.symm.trans h3.1
  | inl Q₁ =>
    cases w₂ with
    | inr u => exact h2.1.symm.trans h4.1
    | inl Q₂ =>
      exact maxClique_inter_le_one hclaw hclosed h1.1 h2.1 (fun h => hne (congrArg Sum.inl h))
        h1.2 h2.2 h3.2 h4.2

private lemma adj_iff_exists_rootInc {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {v₁ v₂ : α} (hne : v₁ ≠ v₂) :
    H.Adj v₁ v₂ ↔ ∃ w : Finset α ⊕ α, rootInc H v₁ w ∧ rootInc H v₂ w := by
  constructor
  · intro hadj
    have hcl : H.IsClique (({v₁, v₂} : Finset α) : Set α) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    obtain ⟨Q, hsub, hQmax⟩ := exists_maxClique_superset H {v₁, v₂} hcl
    exact ⟨Sum.inl Q, ⟨hQmax, hsub (by simp)⟩, ⟨hQmax, hsub (by simp)⟩⟩
  · rintro ⟨w, h1, h2⟩
    cases w with
    | inl Q => exact h1.1.1 h1.2 h2.2 hne
    | inr u => exact (hne (h1.1.symm.trans h2.1)).elim

private lemma rootGraph_inr_unique_adj {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {u : α} {w₁ w₂ : Finset α ⊕ α}
    (h1 : (rootGraph H).Adj (Sum.inr u) w₁) (h2 : (rootGraph H).Adj (Sum.inr u) w₂) :
    w₁ = w₂ := by
  obtain ⟨hne1, v₁, hv₁u, hv₁w⟩ := h1
  obtain ⟨hne2, v₂, hv₂u, hv₂w⟩ := h2
  have hu1 : u = v₁ := hv₁u.1
  have hu2 : u = v₂ := hv₂u.1
  subst hu1
  have hv12 : v₂ = u := hu2.symm
  subst hv12
  rcases rootInc_third_eq hclaw hclosed hne1 hv₁u hv₁w hv₂w with h | h
  · exact (hne2 h.symm).elim
  · exact h.symm

/-- `rootGraph H` is triangle-free. -/
private lemma rootGraph_triangle_free {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₁ w₂ w₃ : Finset α ⊕ α}
    (h12 : (rootGraph H).Adj w₁ w₂) (h23 : (rootGraph H).Adj w₂ w₃)
    (h13 : (rootGraph H).Adj w₁ w₃) : False := by
  have hnot_inr : ∀ w : Finset α ⊕ α, ∀ a b : Finset α ⊕ α, a ≠ b →
      (rootGraph H).Adj w a → (rootGraph H).Adj w b → ∃ Q : Finset α, w = Sum.inl Q := by
    intro w a b hab hwa hwb
    cases w with
    | inl Q => exact ⟨Q, rfl⟩
    | inr u => exact (hab (rootGraph_inr_unique_adj hclaw hclosed hwa hwb)).elim
  obtain ⟨Q₁, rfl⟩ := hnot_inr w₁ w₂ w₃ h23.1 h12 h13
  obtain ⟨Q₂, rfl⟩ := hnot_inr w₂ (Sum.inl Q₁) w₃ h13.1 h12.symm h23
  obtain ⟨Q₃, rfl⟩ := hnot_inr w₃ (Sum.inl Q₁) (Sum.inl Q₂) h12.1 h13.symm h23.symm
  obtain ⟨hne12, v₁₂, hv₁₂_1, hv₁₂_2⟩ := h12
  obtain ⟨hne23, v₂₃, hv₂₃_2, hv₂₃_3⟩ := h23
  obtain ⟨hne13, v₁₃, hv₁₃_1, hv₁₃_3⟩ := h13
  have hQ12 : Q₁ ≠ Q₂ := fun h => hne12 (congrArg Sum.inl h)
  have hQ23 : Q₂ ≠ Q₃ := fun h => hne23 (congrArg Sum.inl h)
  have hQ13 : Q₁ ≠ Q₃ := fun h => hne13 (congrArg Sum.inl h)
  have hv_ne1 : v₁₃ ≠ v₁₂ := by
    intro h; subst h
    rcases rootInc_third_eq hclaw hclosed hne12 hv₁₂_1 hv₁₂_2 hv₁₃_3 with heq | heq
    · exact hne13 heq.symm
    · exact hne23 heq.symm
  have hv_ne2 : v₂₃ ≠ v₁₂ := by
    intro h; subst h
    rcases rootInc_third_eq hclaw hclosed hne12 hv₁₂_1 hv₁₂_2 hv₂₃_3 with heq | heq
    · exact hne13 heq.symm
    · exact hne23 heq.symm
  have hv_ne3 : v₁₃ ≠ v₂₃ := by
    intro h; subst h
    rcases rootInc_third_eq hclaw hclosed hne13 hv₁₃_1 hv₁₃_3 hv₂₃_2 with heq | heq
    · exact hne12 heq.symm
    · exact hne23 heq
  rcases neighborhood_dichotomy hclaw hclosed v₁₂ with
    ⟨_, Q₀, _, _, huniq⟩ | ⟨_, A₁, A₂, hneA, _, _, _, _, huniq, hno_cross⟩
  · exact hQ12 ((huniq Q₁ hv₁₂_1.1 hv₁₂_1.2).trans (huniq Q₂ hv₁₂_2.1 hv₁₂_2.2).symm)
  · have hadj : H.Adj v₁₃ v₂₃ := hv₁₃_3.1.1 hv₁₃_3.2 hv₂₃_3.2 hv_ne3
    rcases huniq Q₁ hv₁₂_1.1 hv₁₂_1.2 with rfl | rfl <;>
      rcases huniq Q₂ hv₁₂_2.1 hv₁₂_2.2 with h | h
    · exact hQ12 h.symm
    · subst h; exact hno_cross v₁₃ hv₁₃_1.2 v₂₃ hv₂₃_2.2 hv_ne1 hv_ne2 hadj
    · subst h; exact hno_cross v₂₃ hv₂₃_2.2 v₁₃ hv₁₃_1.2 hv_ne2 hv_ne1 hadj.symm
    · exact hQ12 h.symm

/-- `rootGraph H` contains no 6-vertex simple path (`P₆`), because its 5 edges would induce a `P₅`
in `H`. -/
private lemma rootGraph_no_P6 {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hp5 : IsP5Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₀ w₁ w₂ w₃ w₄ w₅ : Finset α ⊕ α}
    (hnd : [w₀, w₁, w₂, w₃, w₄, w₅].Nodup)
    (h01 : (rootGraph H).Adj w₀ w₁) (h12 : (rootGraph H).Adj w₁ w₂)
    (h23 : (rootGraph H).Adj w₂ w₃) (h34 : (rootGraph H).Adj w₃ w₄)
    (h45 : (rootGraph H).Adj w₄ w₅) : False := by
  obtain ⟨hne01, v₀, hv0_0, hv0_1⟩ := h01
  obtain ⟨hne12, v₁, hv1_1, hv1_2⟩ := h12
  obtain ⟨hne23, v₂, hv2_2, hv2_3⟩ := h23
  obtain ⟨hne34, v₃, hv3_3, hv3_4⟩ := h34
  obtain ⟨hne45, v₄, hv4_4, hv4_5⟩ := h45
  have hne : ∀ (i j : ℕ) (hi : i < 6) (hj : j < 6), i ≠ j →
      ([w₀, w₁, w₂, w₃, w₄, w₅][i]'hi) ≠ ([w₀, w₁, w₂, w₃, w₄, w₅][j]'hj) :=
    fun _ _ hi hj hij => nodup_getElem_ne hnd hi hj hij
  -- Any two edges with disjoint endpoint pairs correspond to distinct non-adjacent H-vertices,
  -- and any two edges with 3 distinct endpoints correspond to distinct H-vertices.
  have hdisj_edge : ∀ {u₁ u₂ : α} {a b c d : Finset α ⊕ α},
      a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      rootInc H u₁ a → rootInc H u₁ b → rootInc H u₂ c → rootInc H u₂ d →
      u₁ ≠ u₂ ∧ ¬H.Adj u₁ u₂ := by
    intro u₁ u₂ a b c d hab _ hac had hbc hbd h1a h1b h2c h2d
    have hune : u₁ ≠ u₂ := by
      intro h; subst h
      rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2c with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
    refine ⟨hune, fun hadj => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := (adj_iff_exists_rootInc hune).mp hadj
    rcases rootInc_third_eq hclaw hclosed hab h1a h1b hw1 with rfl | rfl <;>
      rcases rootInc_third_eq hclaw hclosed ‹c ≠ d› h2c h2d hw2 with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  have hconsec : ∀ {u₁ u₂ : α} {a b c : Finset α ⊕ α},
      a ≠ b → b ≠ c → a ≠ c →
      rootInc H u₁ a → rootInc H u₁ b → rootInc H u₂ b → rootInc H u₂ c →
      H.Adj u₁ u₂ := by
    intro u₁ u₂ a b c hab hbc hac h1a h1b h2b h2c
    have hune : u₁ ≠ u₂ := by
      intro h; subst h
      rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2c with hca | hcb
      · exact hac hca.symm
      · exact hbc hcb.symm
    exact (adj_iff_exists_rootInc hune).mpr ⟨b, h1b, h2b⟩
  have h02 := hdisj_edge (hne 0 1 (by omega) (by omega) (by omega))
    (hne 2 3 (by omega) (by omega) (by omega))
    (hne 0 2 (by omega) (by omega) (by omega)) (hne 0 3 (by omega) (by omega) (by omega))
    (hne 1 2 (by omega) (by omega) (by omega)) (hne 1 3 (by omega) (by omega) (by omega))
    hv0_0 hv0_1 hv2_2 hv2_3
  have h03 := hdisj_edge (hne 0 1 (by omega) (by omega) (by omega))
    (hne 3 4 (by omega) (by omega) (by omega))
    (hne 0 3 (by omega) (by omega) (by omega)) (hne 0 4 (by omega) (by omega) (by omega))
    (hne 1 3 (by omega) (by omega) (by omega)) (hne 1 4 (by omega) (by omega) (by omega))
    hv0_0 hv0_1 hv3_3 hv3_4
  have h04 := hdisj_edge (hne 0 1 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega))
    (hne 0 4 (by omega) (by omega) (by omega)) (hne 0 5 (by omega) (by omega) (by omega))
    (hne 1 4 (by omega) (by omega) (by omega)) (hne 1 5 (by omega) (by omega) (by omega))
    hv0_0 hv0_1 hv4_4 hv4_5
  have h13 := hdisj_edge (hne 1 2 (by omega) (by omega) (by omega))
    (hne 3 4 (by omega) (by omega) (by omega))
    (hne 1 3 (by omega) (by omega) (by omega)) (hne 1 4 (by omega) (by omega) (by omega))
    (hne 2 3 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    hv1_1 hv1_2 hv3_3 hv3_4
  have h14 := hdisj_edge (hne 1 2 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega))
    (hne 1 4 (by omega) (by omega) (by omega)) (hne 1 5 (by omega) (by omega) (by omega))
    (hne 2 4 (by omega) (by omega) (by omega)) (hne 2 5 (by omega) (by omega) (by omega))
    hv1_1 hv1_2 hv4_4 hv4_5
  have h24 := hdisj_edge (hne 2 3 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega))
    (hne 2 4 (by omega) (by omega) (by omega)) (hne 2 5 (by omega) (by omega) (by omega))
    (hne 3 4 (by omega) (by omega) (by omega)) (hne 3 5 (by omega) (by omega) (by omega))
    hv2_2 hv2_3 hv4_4 hv4_5
  have ha01 : H.Adj v₀ v₁ := hconsec (hne 0 1 (by omega) (by omega) (by omega))
    (hne 1 2 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
    hv0_0 hv0_1 hv1_1 hv1_2
  have ha12 : H.Adj v₁ v₂ := hconsec (hne 1 2 (by omega) (by omega) (by omega))
    (hne 2 3 (by omega) (by omega) (by omega)) (hne 1 3 (by omega) (by omega) (by omega))
    hv1_1 hv1_2 hv2_2 hv2_3
  have ha23 : H.Adj v₂ v₃ := hconsec (hne 2 3 (by omega) (by omega) (by omega))
    (hne 3 4 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    hv2_2 hv2_3 hv3_3 hv3_4
  have ha34 : H.Adj v₃ v₄ := hconsec (hne 3 4 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega)) (hne 3 5 (by omega) (by omega) (by omega))
    hv3_3 hv3_4 hv4_4 hv4_5
  rcases hp5 v₀ v₁ v₂ v₃ v₄ ha01 ha12 ha23 ha34
      h02.2 h03.2 h04.2 h13.2 h14.2 h24.2 with
    h | h | h | h | h | h
  · exact h02.1 h
  · exact h03.1 h
  · exact h04.1 h
  · exact h13.1 h
  · exact h14.1 h
  · exact h24.1 h

/-- 2-connectivity transfer: removing a single `H`-vertex `v` leaves `rootGraphWithout H v`
connected across all endpoints of vertices `u ≠ v`. -/
private lemma rootGraphWithout_reachable {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity H) (v : α)
    {x y : α} (hx : x ≠ v) (hy : y ≠ v)
    {w₁ w₂ : Finset α ⊕ α} (hw₁ : rootInc H x w₁) (hw₂ : rootInc H y w₂) :
    (rootGraphWithout H v).Reachable w₁ w₂ := by
  have hconn : (H.induce (({v} : Finset α) : Set α)ᶜ).Connected :=
    connected_induce_compl_of_card_lt_vertexConnectivity (S := {v}) (by simp; omega)
  have hx' : x ∈ (({v} : Finset α) : Set α)ᶜ := by simp [hx]
  have hy' : y ∈ (({v} : Finset α) : Set α)ᶜ := by simp [hy]
  obtain ⟨p⟩ := hconn ⟨x, hx'⟩ ⟨y, hy'⟩
  have aux : ∀ {a b : ↥(({v} : Finset α) : Set α)ᶜ},
      (H.induce (({v} : Finset α) : Set α)ᶜ).Walk a b →
      ∀ {wa wb : Finset α ⊕ α}, rootInc H a.1 wa → rootInc H b.1 wb →
      (rootGraphWithout H v).Reachable wa wb := by
    intro a b q
    induction q with
    | @nil a =>
      intro wa wb hwa hwb
      by_cases heq : wa = wb
      · rw [heq]
      · have hav : a.1 ≠ v := by simpa using a.2
        exact SimpleGraph.Adj.reachable (G := rootGraphWithout H v) ⟨heq, a.1, hav, hwa, hwb⟩
    | @cons a c d hac q' ih =>
      intro wa wd hwa hwd
      have hacH : H.Adj a.1 c.1 := hac
      obtain ⟨w', hwa', hwc'⟩ := (adj_iff_exists_rootInc hacH.ne).mp hacH
      have hstep : (rootGraphWithout H v).Reachable wa w' := by
        by_cases heq : wa = w'
        · rw [heq]
        · have hav : a.1 ≠ v := by simpa using a.2
          exact SimpleGraph.Adj.reachable (G := rootGraphWithout H v) ⟨heq, a.1, hav, hwa, hwa'⟩
      exact hstep.trans (ih hwc' hwd)
  exact aux p hw₁ hw₂

/-- Case 1: If `rootGraph H` is acyclic, then `H` is complete (all vertices share one root
endpoint) and therefore Hamiltonian. -/
private lemma isHamiltonian_of_rootGraph_acyclic {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity H) (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hacyc : (rootGraph H).IsAcyclic) :
    H.IsHamiltonian := by
  have hconnH : H.Connected := connected_of_one_le_vertexConnectivity (by omega)
  -- First show `rootGraph H` has no 4-vertex simple path `w₀ - w₁ - w₂ - w₃`.
  have hnoP4 : ∀ {w₀ w₁ w₂ w₃ : Finset α ⊕ α},
      [w₀, w₁, w₂, w₃].Nodup →
      (rootGraph H).Adj w₀ w₁ → (rootGraph H).Adj w₁ w₂ → (rootGraph H).Adj w₂ w₃ → False := by
    intro w₀ w₁ w₂ w₃ hnd h01 h12 h23
    have ⟨hne01, v₀, hv0_0, hv0_1⟩ := h01
    have ⟨hne12, v₁, hv1_1, hv1_2⟩ := h12
    have ⟨hne23, v₂, hv2_2, hv2_3⟩ := h23
    have h02 : w₀ ≠ w₂ := nodup_getElem_ne hnd (i := 0) (j := 2) (by simp) (by simp) (by omega)
    have h13 : w₁ ≠ w₃ := nodup_getElem_ne hnd (i := 1) (j := 3) (by simp) (by simp) (by omega)
    have hv01 : v₀ ≠ v₁ := by
      intro h; subst h
      rcases rootInc_third_eq hclaw hclosed hne12 hv1_1 hv1_2 hv0_0 with rfl | rfl
      · exact hne01 rfl
      · exact h02 rfl
    have hv21 : v₂ ≠ v₁ := by
      intro h; subst h
      rcases rootInc_third_eq hclaw hclosed hne12 hv1_1 hv1_2 hv2_3 with rfl | rfl
      · exact h13 rfl
      · exact hne23 rfl
    obtain ⟨q⟩ := rootGraphWithout_reachable h2 v₁ hv01 hv21 hv0_1 hv2_2
    let p := q.toPath
    have hle : rootGraphWithout H v₁ ≤ rootGraph H :=
      fun _ _ ⟨hne, u, _, ha, hb⟩ => ⟨hne, u, ha, hb⟩
    let pF : (rootGraph H).Walk w₁ w₂ := p.1.mapLe hle
    have hpF_path : pF.IsPath :=
      (Walk.isPath_map_iff_of_injective (f := Hom.ofLE hle) Function.injective_id).mpr p.2
    have hpF_len : 2 ≤ pF.length := by
      have hlen_eq : pF.length = p.1.length := Walk.length_map _ _
      rw [hlen_eq]
      rcases hpeq : p.1 with _ | ⟨hadj, r⟩
      · exact (hne12 rfl).elim
      · cases r with
        | nil =>
          obtain ⟨_, u, huv, hu1, hu2⟩ := hadj
          exact (huv (unique_of_rootAdj hclaw hclosed hne12 hu1 hu2 hv1_1 hv1_2)).elim
        | cons _ _ => simp
    let c : (rootGraph H).Walk w₂ w₂ := Walk.cons h12.symm pF
    have hc : c.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [c]; omega⟩
      simpa [c] using hpF_path
    exact hacyc c hc
  -- Pick an edge `x₀ ~ y₀` in `H` and its shared root vertex `w*`.
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
  obtain ⟨z₀, hz₀⟩ := exists_ne x₀
  obtain ⟨w_init⟩ := hconnH x₀ z₀
  obtain ⟨y₀, hxy₀⟩ : ∃ y₀, H.Adj x₀ y₀ := by
    cases w_init with
    | nil => exact (hz₀ rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨wstar, hinc_x₀, hinc_y₀⟩ := (adj_iff_exists_rootInc hxy₀.ne).mp hxy₀
  -- Every vertex `z : α` is incident to `wstar`.
  have hall : ∀ z : α, rootInc H z wstar := by
    intro z
    by_contra hnz
    obtain ⟨u, z', huz', hinc_u, hnz'⟩ :=
      exists_adj_crossing hconnH (fun a => rootInc H a wstar) hinc_x₀ hnz
    obtain ⟨w_u, hinc_u_wu, hinc_z'_wu⟩ := (adj_iff_exists_rootInc huz'.ne).mp huz'
    have hwu_ne : w_u ≠ wstar := fun h => hnz' (h ▸ hinc_z'_wu)
    obtain ⟨w_z, hwz_ne_wu, hinc_z'_wz, _⟩ := rootInc_other_endpoint hclaw hclosed hinc_z'_wu
    have hwz_ne_star : w_z ≠ wstar := fun h => hnz' (h ▸ hinc_z'_wz)
    -- Pick u' ∈ {x₀, y₀} with u' ≠ u.
    obtain ⟨u', hu'_ne, hinc_u'⟩ : ∃ u' : α, u' ≠ u ∧ rootInc H u' wstar := by
      by_cases hux : u = x₀
      · exact ⟨y₀, fun h => hxy₀.ne (hux ▸ h.symm), hinc_y₀⟩
      · exact ⟨x₀, fun h => hux h.symm, hinc_x₀⟩
    obtain ⟨w_u', hwu'_ne_star, hinc_u'_wu', _⟩ := rootInc_other_endpoint hclaw hclosed hinc_u'
    have hwu'_ne_wu : w_u' ≠ w_u := fun h =>
      hu'_ne (unique_of_rootAdj hclaw hclosed hwu_ne (h ▸ hinc_u'_wu') hinc_u' hinc_u_wu hinc_u)
    have hwu'_ne_wz : w_u' ≠ w_z := by
      intro h
      subst h
      exact rootGraph_triangle_free hclaw hclosed
        ⟨hwu_ne.symm, u, hinc_u, hinc_u_wu⟩
        ⟨hwz_ne_wu.symm, z', hinc_z'_wu, hinc_z'_wz⟩
        ⟨hwu'_ne_star.symm, u', hinc_u', hinc_u'_wu'⟩
    have hnd4 : [w_u', wstar, w_u, w_z].Nodup := by
      simp [hwu'_ne_star, hwu'_ne_wu, hwu'_ne_wz, hwu_ne.symm, hwz_ne_star.symm, hwz_ne_wu.symm]
    exact hnoP4 hnd4
      ⟨hwu'_ne_star, u', hinc_u'_wu', hinc_u'⟩
      ⟨hwu_ne.symm, u, hinc_u, hinc_u_wu⟩
      ⟨hwz_ne_wu.symm, z', hinc_z'_wu, hinc_z'_wz⟩
  -- Therefore `H` is complete, hence Hamiltonian!
  have hcomp : completeGraph α ≤ H := fun x y hxy =>
    (adj_iff_exists_rootInc hxy).mpr ⟨wstar, hall x, hall y⟩
  exact (isHamiltonian_top hcard).mono hcomp

/-- Case 2a: If `rootGraph H` contains a 5-cycle, then `H` has exactly those 5 vertices and is a
5-cycle (hence Hamiltonian). -/
private lemma isHamiltonian_of_rootGraph_C5 {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity H) (hclaw : IsClawFree H) (hp5 : IsP5Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₀ w₁ w₂ w₃ w₄ : Finset α ⊕ α}
    (hnd : [w₀, w₁, w₂, w₃, w₄].Nodup)
    (h01 : (rootGraph H).Adj w₀ w₁) (h12 : (rootGraph H).Adj w₁ w₂)
    (h23 : (rootGraph H).Adj w₂ w₃) (h34 : (rootGraph H).Adj w₃ w₄)
    (h40 : (rootGraph H).Adj w₄ w₀) :
    H.IsHamiltonian := by
  have hconnH : H.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have ⟨hne01, v₀, hv0_0, hv0_1⟩ := h01
  have ⟨hne12, v₁, hv1_1, hv1_2⟩ := h12
  have ⟨hne23, v₂, hv2_2, hv2_3⟩ := h23
  have ⟨hne34, v₃, hv3_3, hv3_4⟩ := h34
  have ⟨hne40, v₄, hv4_4, hv4_0⟩ := h40
  have hne : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5), i ≠ j →
      ([w₀, w₁, w₂, w₃, w₄][i]'hi) ≠ ([w₀, w₁, w₂, w₃, w₄][j]'hj) :=
    fun _ _ hi hj hij => nodup_getElem_ne hnd hi hj hij
  -- Helper: no vertex `u` can be incident to `a₀` of a 5-cycle `a₀-a₁-a₂-a₃-a₄-a₀` except its two
  -- cycle edges `e₀` (on `a₀a₁`) and `e₄` (on `a₄a₀`).
  have hno_extra : ∀ {a₀ a₁ a₂ a₃ a₄ : Finset α ⊕ α} {e₀ e₄ u : α},
      [a₀, a₁, a₂, a₃, a₄].Nodup →
      (rootGraph H).Adj a₀ a₁ → (rootGraph H).Adj a₁ a₂ → (rootGraph H).Adj a₂ a₃ →
      (rootGraph H).Adj a₃ a₄ → (rootGraph H).Adj a₄ a₀ →
      rootInc H e₀ a₀ → rootInc H e₀ a₁ → rootInc H e₄ a₄ → rootInc H e₄ a₀ →
      rootInc H u a₀ → u = e₀ ∨ u = e₄ := by
    intro a₀ a₁ a₂ a₃ a₄ e₀ e₄ u hnd' g01 g12 g23 g34 g40 he0_0 he0_1 he4_4 he4_0 hu0
    obtain ⟨w', hw'ne, huw', _⟩ := rootInc_other_endpoint hclaw hclosed hu0
    by_cases h1 : w' = a₁
    · exact Or.inl (unique_of_rootAdj hclaw hclosed g01.1 hu0 (h1 ▸ huw') he0_0 he0_1)
    by_cases h4 : w' = a₄
    · exact Or.inr (unique_of_rootAdj hclaw hclosed g40.1.symm hu0 (h4 ▸ huw') he4_0 he4_4)
    by_cases h2 : w' = a₂
    · subst h2; exact (rootGraph_triangle_free hclaw hclosed g01 g12 ⟨hw'ne.symm, u, hu0, huw'⟩).elim
    by_cases h3 : w' = a₃
    · subst h3
      exact (rootGraph_triangle_free hclaw hclosed ⟨hw'ne.symm, u, hu0, huw'⟩ g34 g40.symm).elim
    · exfalso
      have hnd6 : [w', a₀, a₁, a₂, a₃, a₄].Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hnd'⟩
        simp [hw'ne, h1, h2, h3, h4]
      exact rootGraph_no_P6 hclaw hp5 hclosed hnd6 ⟨hw'ne, u, huw', hu0⟩ g01 g12 g23 g34
  -- Every vertex `u : α` lies in `[v₀, v₁, v₂, v₃, v₄]`.
  have hcov : ∀ u : α, u ∈ [v₀, v₁, v₂, v₃, v₄] := by
    intro u
    by_contra hnu
    obtain ⟨x, y, hxy, hx_in, hy_out⟩ :=
      exists_adj_crossing hconnH (fun z => z ∈ [v₀, v₁, v₂, v₃, v₄]) (a := v₀) (by simp) hnu
    obtain ⟨w, hwx, hwy⟩ := (adj_iff_exists_rootInc hxy.ne).mp hxy
    have hw_cyc : w = w₀ ∨ w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
      rcases hx_in with rfl | rfl | rfl | rfl | rfl
      · rcases rootInc_third_eq hclaw hclosed hne01 hv0_0 hv0_1 hwx with rfl | rfl <;> tauto
      · rcases rootInc_third_eq hclaw hclosed hne12 hv1_1 hv1_2 hwx with rfl | rfl <;> tauto
      · rcases rootInc_third_eq hclaw hclosed hne23 hv2_2 hv2_3 hwx with rfl | rfl <;> tauto
      · rcases rootInc_third_eq hclaw hclosed hne34 hv3_3 hv3_4 hwx with rfl | rfl <;> tauto
      · rcases rootInc_third_eq hclaw hclosed hne40 hv4_4 hv4_0 hwx with rfl | rfl <;> tauto
    rcases hw_cyc with hw | hw | hw | hw | hw
    · rw [hw] at hwy
      rcases hno_extra hnd h01 h12 h23 h34 h40 hv0_0 hv0_1 hv4_4 hv4_0 hwy with rfl | rfl <;>
        exact hy_out (by simp)
    · rw [hw] at hwy
      have hnd1 : [w₁, w₂, w₃, w₄, w₀].Nodup := by
        have hp : [w₁, w₂, w₃, w₄, w₀].Perm [w₀, w₁, w₂, w₃, w₄] := by
          simpa using (List.perm_append_comm (l₁ := [w₀]) (l₂ := [w₁, w₂, w₃, w₄])).symm
        exact hp.nodup_iff.mpr hnd
      rcases hno_extra hnd1 h12 h23 h34 h40 h01 hv1_1 hv1_2 hv0_0 hv0_1 hwy with rfl | rfl <;>
        exact hy_out (by simp)
    · rw [hw] at hwy
      have hnd2 : [w₂, w₃, w₄, w₀, w₁].Nodup := by
        have hp : [w₂, w₃, w₄, w₀, w₁].Perm [w₀, w₁, w₂, w₃, w₄] := by
          simpa using (List.perm_append_comm (l₁ := [w₀, w₁]) (l₂ := [w₂, w₃, w₄])).symm
        exact hp.nodup_iff.mpr hnd
      rcases hno_extra hnd2 h23 h34 h40 h01 h12 hv2_2 hv2_3 hv1_1 hv1_2 hwy with rfl | rfl <;>
        exact hy_out (by simp)
    · rw [hw] at hwy
      have hnd3 : [w₃, w₄, w₀, w₁, w₂].Nodup := by
        have hp : [w₃, w₄, w₀, w₁, w₂].Perm [w₀, w₁, w₂, w₃, w₄] := by
          simpa using (List.perm_append_comm (l₁ := [w₀, w₁, w₂]) (l₂ := [w₃, w₄])).symm
        exact hp.nodup_iff.mpr hnd
      rcases hno_extra hnd3 h34 h40 h01 h12 h23 hv3_3 hv3_4 hv2_2 hv2_3 hwy with rfl | rfl <;>
        exact hy_out (by simp)
    · rw [hw] at hwy
      have hnd4 : [w₄, w₀, w₁, w₂, w₃].Nodup := by
        have hp : [w₄, w₀, w₁, w₂, w₃].Perm [w₀, w₁, w₂, w₃, w₄] := by
          simpa using (List.perm_append_comm (l₁ := [w₀, w₁, w₂, w₃]) (l₂ := [w₄])).symm
        exact hp.nodup_iff.mpr hnd
      rcases hno_extra hnd4 h40 h01 h12 h23 h34 hv4_4 hv4_0 hv3_3 hv3_4 hwy with rfl | rfl <;>
        exact hy_out (by simp)
  -- Show `v₀, v₁, v₂, v₃, v₄` are pairwise distinct and form a 5-cycle in `H`.
  have hv_ne : ∀ {u₁ u₂ : α} {a b c d : Finset α ⊕ α},
      a ≠ b → (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b) →
      rootInc H u₁ a → rootInc H u₁ b → rootInc H u₂ c → rootInc H u₂ d → u₁ ≠ u₂ := by
    intro u₁ u₂ a b c d hab hdiff h1a h1b h2c h2d heq
    subst heq
    rcases hdiff with ⟨hca, hcb⟩ | ⟨hda, hdb⟩
    · rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2c with rfl | rfl
      · exact hca rfl
      · exact hcb rfl
    · rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2d with rfl | rfl
      · exact hda rfl
      · exact hdb rfl
  have hne_01 : v₀ ≠ v₁ := hv_ne hne01 (Or.inr ⟨hne 2 0 (by omega) (by omega) (by omega),
    hne 2 1 (by omega) (by omega) (by omega)⟩) hv0_0 hv0_1 hv1_1 hv1_2
  have hne_02 : v₀ ≠ v₂ := hv_ne hne01 (Or.inl ⟨hne 2 0 (by omega) (by omega) (by omega),
    hne 2 1 (by omega) (by omega) (by omega)⟩) hv0_0 hv0_1 hv2_2 hv2_3
  have hne_03 : v₀ ≠ v₃ := hv_ne hne01 (Or.inl ⟨hne 3 0 (by omega) (by omega) (by omega),
    hne 3 1 (by omega) (by omega) (by omega)⟩) hv0_0 hv0_1 hv3_3 hv3_4
  have hne_04 : v₀ ≠ v₄ := hv_ne hne01 (Or.inl ⟨hne 4 0 (by omega) (by omega) (by omega),
    hne 4 1 (by omega) (by omega) (by omega)⟩) hv0_0 hv0_1 hv4_4 hv4_0
  have hne_12 : v₁ ≠ v₂ := hv_ne hne12 (Or.inr ⟨hne 3 1 (by omega) (by omega) (by omega),
    hne 3 2 (by omega) (by omega) (by omega)⟩) hv1_1 hv1_2 hv2_2 hv2_3
  have hne_13 : v₁ ≠ v₃ := hv_ne hne12 (Or.inl ⟨hne 3 1 (by omega) (by omega) (by omega),
    hne 3 2 (by omega) (by omega) (by omega)⟩) hv1_1 hv1_2 hv3_3 hv3_4
  have hne_14 : v₁ ≠ v₄ := hv_ne hne12 (Or.inl ⟨hne 4 1 (by omega) (by omega) (by omega),
    hne 4 2 (by omega) (by omega) (by omega)⟩) hv1_1 hv1_2 hv4_4 hv4_0
  have hne_23 : v₂ ≠ v₃ := hv_ne hne23 (Or.inr ⟨hne 4 2 (by omega) (by omega) (by omega),
    hne 4 3 (by omega) (by omega) (by omega)⟩) hv2_2 hv2_3 hv3_3 hv3_4
  have hne_24 : v₂ ≠ v₄ := hv_ne hne23 (Or.inl ⟨hne 4 2 (by omega) (by omega) (by omega),
    hne 4 3 (by omega) (by omega) (by omega)⟩) hv2_2 hv2_3 hv4_4 hv4_0
  have hne_34 : v₃ ≠ v₄ := hv_ne hne34 (Or.inr ⟨hne 0 3 (by omega) (by omega) (by omega),
    hne 0 4 (by omega) (by omega) (by omega)⟩) hv3_3 hv3_4 hv4_4 hv4_0
  have hnd_v : [v₀, v₁, v₂, v₃, v₄].Nodup := by
    simp [hne_01, hne_02, hne_03, hne_04, hne_12, hne_13, hne_14, hne_23, hne_24, hne_34]
  have ha01 : H.Adj v₀ v₁ := (adj_iff_exists_rootInc hne_01).mpr ⟨w₁, hv0_1, hv1_1⟩
  have ha12 : H.Adj v₁ v₂ := (adj_iff_exists_rootInc hne_12).mpr ⟨w₂, hv1_2, hv2_2⟩
  have ha23 : H.Adj v₂ v₃ := (adj_iff_exists_rootInc hne_23).mpr ⟨w₃, hv2_3, hv3_3⟩
  have ha34 : H.Adj v₃ v₄ := (adj_iff_exists_rootInc hne_34).mpr ⟨w₄, hv3_4, hv4_4⟩
  have ha40 : H.Adj v₄ v₀ := (adj_iff_exists_rootInc hne_04.symm).mpr ⟨w₀, hv4_0, hv0_0⟩
  have hch : [v₀, v₁, v₂, v₃, v₄].IsChain H.Adj := by
    simp [ha01, ha12, ha23, ha34]
  exact isHamiltonian_of_cycleList hcard [v₀, v₁, v₂, v₃, v₄] (List.cons_ne_nil _ _)
    hnd_v hch hcov (by simpa using ha40)

private lemma isChain_append_middle {α : Type*} {R : α → α → Prop} :
    ∀ {A B : List α} {b : α}, (A ++ [b]).IsChain R → (b :: B).IsChain R →
      (A ++ b :: B).IsChain R
  | [], _, _, _, hB => hB
  | [a], _, _, hA, hB => by
    rw [List.singleton_append, List.isChain_cons_cons] at hA
    exact List.isChain_cons_cons.mpr ⟨hA.1, hB⟩
  | a₁ :: a₂ :: t, _, b, hA, hB => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hA
    rw [List.cons_append, List.cons_append]
    have hA' : ((a₂ :: t) ++ [b]).IsChain R := hA.2
    exact List.isChain_cons_cons.mpr ⟨hA.1, isChain_append_middle hA' hB⟩

/-- Case 2b: If `rootGraph H` contains a 4-cycle, then the 4-cycle dominates every edge of
`rootGraph H`, yielding an explicit Hamiltonian cycle `[a₀] ++ L₁ ++ [a₁] ++ L₂ ++ [a₂] ++ L₃ ++
[a₃] ++ L₀` of `H`. -/
private lemma isHamiltonian_of_rootGraph_C4 {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity H) (hclaw : IsClawFree H) (hp5 : IsP5Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₀ w₁ w₂ w₃ : Finset α ⊕ α}
    (hnd : [w₀, w₁, w₂, w₃].Nodup)
    (h01 : (rootGraph H).Adj w₀ w₁) (h12 : (rootGraph H).Adj w₁ w₂)
    (h23 : (rootGraph H).Adj w₂ w₃) (h30 : (rootGraph H).Adj w₃ w₀) :
    H.IsHamiltonian := by
  classical
  have hconnH : H.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have ⟨hne01, a₀, ha0_0, ha0_1⟩ := h01
  have ⟨hne12, a₁, ha1_1, ha1_2⟩ := h12
  have ⟨hne23, a₂, ha2_2, ha2_3⟩ := h23
  have ⟨hne30, a₃, ha3_3, ha3_0⟩ := h30
  have hne : ∀ (i j : ℕ) (hi : i < 4) (hj : j < 4), i ≠ j →
      ([w₀, w₁, w₂, w₃][i]'hi) ≠ ([w₀, w₁, w₂, w₃][j]'hj) :=
    fun _ _ hi hj hij => nodup_getElem_ne hnd hi hj hij
  -- Dominating C₄ claim: every H-vertex is incident to at least one of {w₀, w₁, w₂, w₃}.
  have hdom : ∀ u : α,
      rootInc H u w₀ ∨ rootInc H u w₁ ∨ rootInc H u w₂ ∨ rootInc H u w₃ := by
    intro u
    by_contra hnu
    let P : α → Prop := fun z =>
      rootInc H z w₀ ∨ rootInc H z w₁ ∨ rootInc H z w₂ ∨ rootInc H z w₃
    obtain ⟨y, x, hyx, hyP, hnxP⟩ :=
      exists_adj_crossing hconnH P (a := a₀) (b := u) (Or.inl ha0_0) hnu
    obtain ⟨p, hyp, hxp⟩ := (adj_iff_exists_rootInc hyx.ne).mp hyx
    have hp_out : p ≠ w₀ ∧ p ≠ w₁ ∧ p ≠ w₂ ∧ p ≠ w₃ := by
      refine ⟨fun h => hnxP (Or.inl (h ▸ hxp)), fun h => hnxP (Or.inr (Or.inl (h ▸ hxp))),
        fun h => hnxP (Or.inr (Or.inr (Or.inl (h ▸ hxp)))),
        fun h => hnxP (Or.inr (Or.inr (Or.inr (h ▸ hxp))))⟩
    obtain ⟨q, hqp, hxq, _⟩ := rootInc_other_endpoint hclaw hclosed hxp
    have hq_out : q ≠ w₀ ∧ q ≠ w₁ ∧ q ≠ w₂ ∧ q ≠ w₃ := by
      refine ⟨fun h => hnxP (Or.inl (h ▸ hxq)), fun h => hnxP (Or.inr (Or.inl (h ▸ hxq))),
        fun h => hnxP (Or.inr (Or.inr (Or.inl (h ▸ hxq)))),
        fun h => hnxP (Or.inr (Or.inr (Or.inr (h ▸ hxq))))⟩
    have hqp_adj : (rootGraph H).Adj q p := ⟨hqp, x, hxq, hxp⟩
    have hkill : ∀ {c₀ c₁ c₂ c₃ : Finset α ⊕ α}, [c₀, c₁, c₂, c₃].Nodup →
        (rootGraph H).Adj c₀ c₁ → (rootGraph H).Adj c₁ c₂ → (rootGraph H).Adj c₂ c₃ →
        p ≠ c₀ → p ≠ c₁ → p ≠ c₂ → p ≠ c₃ →
        q ≠ c₀ → q ≠ c₁ → q ≠ c₂ → q ≠ c₃ →
        rootInc H y c₀ → False := by
      intro c₀ c₁ c₂ c₃ hnd' g01 g12 g23 hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hyc0
      have hnd6 : [q, p, c₀, c₁, c₂, c₃].Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨by simp [hqp, hq0, hq1, hq2, hq3], by simp [hp0, hp1, hp2, hp3], hnd'⟩
      exact rootGraph_no_P6 hclaw hp5 hclosed hnd6 hqp_adj ⟨hp0, y, hyp, hyc0⟩ g01 g12 g23
    rcases hyP with hy0 | hy1 | hy2 | hy3
    · exact hkill hnd h01 h12 h23 hp_out.1 hp_out.2.1 hp_out.2.2.1 hp_out.2.2.2
        hq_out.1 hq_out.2.1 hq_out.2.2.1 hq_out.2.2.2 hy0
    · have hnd1 : [w₁, w₂, w₃, w₀].Nodup :=
        (show [w₁, w₂, w₃, w₀].Perm [w₀, w₁, w₂, w₃] by
          simpa using (List.perm_append_comm (l₁ := [w₀]) (l₂ := [w₁, w₂, w₃])).symm).nodup_iff.mpr hnd
      exact hkill hnd1 h12 h23 h30 hp_out.2.1 hp_out.2.2.1 hp_out.2.2.2 hp_out.1
        hq_out.2.1 hq_out.2.2.1 hq_out.2.2.2 hq_out.1 hy1
    · have hnd2 : [w₂, w₃, w₀, w₁].Nodup :=
        (show [w₂, w₃, w₀, w₁].Perm [w₀, w₁, w₂, w₃] by
          simpa using (List.perm_append_comm (l₁ := [w₀, w₁]) (l₂ := [w₂, w₃])).symm).nodup_iff.mpr hnd
      exact hkill hnd2 h23 h30 h01 hp_out.2.2.1 hp_out.2.2.2 hp_out.1 hp_out.2.1
        hq_out.2.2.1 hq_out.2.2.2 hq_out.1 hq_out.2.1 hy2
    · have hnd3 : [w₃, w₀, w₁, w₂].Nodup :=
        (show [w₃, w₀, w₁, w₂].Perm [w₀, w₁, w₂, w₃] by
          simpa using (List.perm_append_comm (l₁ := [w₀, w₁, w₂]) (l₂ := [w₃])).symm).nodup_iff.mpr hnd
      exact hkill hnd3 h30 h01 h12 hp_out.2.2.2 hp_out.1 hp_out.2.1 hp_out.2.2.1
        hq_out.2.2.2 hq_out.1 hq_out.2.1 hq_out.2.2.1 hy3
  -- Distinctness of `a₀, a₁, a₂, a₃`.
  have hv_ne : ∀ {u₁ u₂ : α} {a b c d : Finset α ⊕ α},
      a ≠ b → (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b) →
      rootInc H u₁ a → rootInc H u₁ b → rootInc H u₂ c → rootInc H u₂ d → u₁ ≠ u₂ := by
    intro u₁ u₂ a b c d hab hdiff h1a h1b h2c h2d heq
    subst heq
    rcases hdiff with ⟨hca, hcb⟩ | ⟨hda, hdb⟩
    · rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2c with rfl | rfl
      · exact hca rfl
      · exact hcb rfl
    · rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2d with rfl | rfl
      · exact hda rfl
      · exact hdb rfl
  have hne_01 : a₀ ≠ a₁ := hv_ne hne01 (Or.inr ⟨hne 2 0 (by omega) (by omega) (by omega),
    hne 2 1 (by omega) (by omega) (by omega)⟩) ha0_0 ha0_1 ha1_1 ha1_2
  have hne_02 : a₀ ≠ a₂ := hv_ne hne01 (Or.inl ⟨hne 2 0 (by omega) (by omega) (by omega),
    hne 2 1 (by omega) (by omega) (by omega)⟩) ha0_0 ha0_1 ha2_2 ha2_3
  have hne_03 : a₀ ≠ a₃ := hv_ne hne01 (Or.inl ⟨hne 3 0 (by omega) (by omega) (by omega),
    hne 3 1 (by omega) (by omega) (by omega)⟩) ha0_0 ha0_1 ha3_3 ha3_0
  have hne_12 : a₁ ≠ a₂ := hv_ne hne12 (Or.inr ⟨hne 3 1 (by omega) (by omega) (by omega),
    hne 3 2 (by omega) (by omega) (by omega)⟩) ha1_1 ha1_2 ha2_2 ha2_3
  have hne_13 : a₁ ≠ a₃ := hv_ne hne12 (Or.inl ⟨hne 3 1 (by omega) (by omega) (by omega),
    hne 3 2 (by omega) (by omega) (by omega)⟩) ha1_1 ha1_2 ha3_3 ha3_0
  have hne_23 : a₂ ≠ a₃ := hv_ne hne23 (Or.inr ⟨hne 0 2 (by omega) (by omega) (by omega),
    hne 0 3 (by omega) (by omega) (by omega)⟩) ha2_2 ha2_3 ha3_3 ha3_0
  -- Partition `univ \ {a₀, a₁, a₂, a₃}` into 4 disjoint sets `S₀, S₁, S₂, S₃` assigned to
  -- `w₀, w₁, w₂, w₃`.
  let base : Finset α := {a₀, a₁, a₂, a₃}
  let R : Finset α := Finset.univ \ base
  let S₀ : Finset α := R.filter fun u => rootInc H u w₀
  let S₁ : Finset α := (R \ S₀).filter fun u => rootInc H u w₁
  let S₂ : Finset α := ((R \ S₀) \ S₁).filter fun u => rootInc H u w₂
  let S₃ : Finset α := (((R \ S₀) \ S₁) \ S₂).filter fun u => rootInc H u w₃
  let L₀ : List α := S₀.toList
  let L₁ : List α := S₁.toList
  let L₂ : List α := S₂.toList
  let L₃ : List α := S₃.toList
  have hS0_inc : ∀ x ∈ L₀, rootInc H x w₀ := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hS1_inc : ∀ x ∈ L₁, rootInc H x w₁ := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hS2_inc : ∀ x ∈ L₂, rootInc H x w₂ := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hS3_inc : ∀ x ∈ L₃, rootInc H x w₃ := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hnot_base : ∀ {x : α} {S : Finset α}, S ⊆ R → x ∈ S → x ∉ base := by
    intro x S hSR hx
    exact (Finset.mem_sdiff.mp (hSR hx)).2
  have hS0R : S₀ ⊆ R := Finset.filter_subset _ _
  have hS1R : S₁ ⊆ R := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hS2R : S₂ ⊆ R := Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have hS3R : S₃ ⊆ R := Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.Subset.trans Finset.sdiff_subset
      (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
  have hd01 : ∀ x ∈ L₀, x ∉ L₁ := fun x hx0 hx1 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx1)).1).2
      (Finset.mem_toList.mp hx0)
  have hd02 : ∀ x ∈ L₀, x ∉ L₂ := fun x hx0 hx2 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx2)).1).1).2 (Finset.mem_toList.mp hx0)
  have hd03 : ∀ x ∈ L₀, x ∉ L₃ := fun x hx0 hx3 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx3)).1).1).1).2 (Finset.mem_toList.mp hx0)
  have hd12 : ∀ x ∈ L₁, x ∉ L₂ := fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx2)).1).2
      (Finset.mem_toList.mp hx1)
  have hd13 : ∀ x ∈ L₁, x ∉ L₃ := fun x hx1 hx3 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx3)).1).1).2 (Finset.mem_toList.mp hx1)
  have hd23 : ∀ x ∈ L₂, x ∉ L₃ := fun x hx2 hx3 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx3)).1).2
      (Finset.mem_toList.mp hx2)
  have hbase_disj : ∀ {a : α}, a ∈ base →
      a ∉ L₀ ∧ a ∉ L₁ ∧ a ∉ L₂ ∧ a ∉ L₃ := by
    intro a ha
    exact ⟨fun h => hnot_base hS0R (Finset.mem_toList.mp h) ha,
      fun h => hnot_base hS1R (Finset.mem_toList.mp h) ha,
      fun h => hnot_base hS2R (Finset.mem_toList.mp h) ha,
      fun h => hnot_base hS3R (Finset.mem_toList.mp h) ha⟩
  have hb0 := hbase_disj (a := a₀) (by simp [base])
  have hb1 := hbase_disj (a := a₁) (by simp [base])
  have hb2 := hbase_disj (a := a₂) (by simp [base])
  have hb3 := hbase_disj (a := a₃) (by simp [base])
  -- Helper: any `Nodup` list whose elements are all incident to `w` is an `H`-chain.
  have hchain_of_inc : ∀ (w : Finset α ⊕ α) (M : List α),
      M.Nodup → (∀ x ∈ M, rootInc H x w) → M.IsChain H.Adj := by
    intro w M hMnd hMinc
    rw [List.isChain_iff_getElem]
    intro i hi
    have hne' : M[i]'(by omega) ≠ M[i + 1]'hi := nodup_getElem_ne hMnd (by omega) hi (by omega)
    exact (adj_iff_exists_rootInc hne').mpr
      ⟨w, hMinc _ (List.getElem_mem _), hMinc _ (List.getElem_mem _)⟩
  -- Assemble the 4 clique bridges.
  have hB1 : ((a₀ :: L₁) ++ [a₁]).IsChain H.Adj := by
    refine hchain_of_inc w₁ _ ?_ ?_
    · rw [List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨by simp [hb0.2.1, hne_01], S₁.nodup_toList, List.nodup_singleton a₁, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hxy; subst hy
      exact hb1.2.1 hx
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hx) | rfl
      · exact ha0_1
      · exact hS1_inc x hx
      · exact ha1_1
  have hB2 : (a₁ :: (L₂ ++ [a₂])).IsChain H.Adj := by
    refine hchain_of_inc w₂ _ ?_ ?_
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨by simp [hb1.2.2.1, hne_12], S₂.nodup_toList, List.nodup_singleton a₂, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hxy; subst hy
      exact hb2.2.2.1 hx
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ha1_2
      · exact hS2_inc x hx
      · exact ha2_2
  have hB3 : (a₂ :: (L₃ ++ [a₃])).IsChain H.Adj := by
    refine hchain_of_inc w₃ _ ?_ ?_
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨by simp [hb2.2.2.2, hne_23], S₃.nodup_toList, List.nodup_singleton a₃, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hxy; subst hy
      exact hb3.2.2.2 hx
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ha2_3
      · exact hS3_inc x hx
      · exact ha3_3
  have hB4 : (a₃ :: L₀).IsChain H.Adj := by
    refine hchain_of_inc w₀ _ (List.nodup_cons.mpr ⟨hb3.1, S₀.nodup_toList⟩) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha3_0
    · exact hS0_inc x hx
  -- Chain all four pieces together!
  let C : List α := (a₀ :: L₁) ++ (a₁ :: L₂) ++ (a₂ :: L₃) ++ (a₃ :: L₀)
  have hC12 : ((a₀ :: L₁) ++ a₁ :: (L₂ ++ [a₂])).IsChain H.Adj :=
    isChain_append_middle hB1 hB2
  have hC12' : (((a₀ :: L₁) ++ (a₁ :: L₂)) ++ [a₂]).IsChain H.Adj := by
    simpa [List.append_assoc] using hC12
  have hC123 : (((a₀ :: L₁) ++ (a₁ :: L₂)) ++ a₂ :: (L₃ ++ [a₃])).IsChain H.Adj :=
    isChain_append_middle hC12' hB3
  have hC123' : ((((a₀ :: L₁) ++ (a₁ :: L₂)) ++ (a₂ :: L₃)) ++ [a₃]).IsChain H.Adj := by
    simpa [List.append_assoc] using hC123
  have hC_ch : C.IsChain H.Adj := isChain_append_middle hC123' hB4
  have hC_ne : C ≠ [] := by simp [C]
  have hC_nodup : C.Nodup := by
    have hnd_a0 : (a₀ :: L₁).Nodup := List.nodup_cons.mpr ⟨hb0.2.1, S₁.nodup_toList⟩
    have hnd_a1 : (a₁ :: L₂).Nodup := List.nodup_cons.mpr ⟨hb1.2.2.1, S₂.nodup_toList⟩
    have hnd_a2 : (a₂ :: L₃).Nodup := List.nodup_cons.mpr ⟨hb2.2.2.2, S₃.nodup_toList⟩
    have hnd_a3 : (a₃ :: L₀).Nodup := List.nodup_cons.mpr ⟨hb3.1, S₀.nodup_toList⟩
    simp only [C, List.nodup_append]
    refine ⟨⟨⟨hnd_a0, hnd_a1, ?_⟩, hnd_a2, ?_⟩, hnd_a3, ?_⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hne_01 rfl
      · exact hb0.2.2.1 hy
      · exact hb1.2.1 hx
      · exact hd12 x hx hy
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons] at hx hy
      rcases hx with (rfl | hx) | (rfl | hx) <;> rcases hy with rfl | hy
      · exact hne_02 rfl
      · exact hb0.2.2.2 hy
      · exact hb2.2.1 hx
      · exact hd13 x hx hy
      · exact hne_12 rfl
      · exact hb1.2.2.2 hy
      · exact hb2.2.2.1 hx
      · exact hd23 x hx hy
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_cons] at hx hy
      rcases hx with ((rfl | hx) | (rfl | hx)) | (rfl | hx) <;> rcases hy with rfl | hy
      · exact hne_03 rfl
      · exact hb0.1 hy
      · exact hb3.2.1 hx
      · exact hd01 x hy hx
      · exact hne_13 rfl
      · exact hb1.1 hy
      · exact hb3.2.2.1 hx
      · exact hd02 x hy hx
      · exact hne_23 rfl
      · exact hb2.1 hy
      · exact hb3.2.2.2 hx
      · exact hd03 x hy hx
  have hC_cov : ∀ u : α, u ∈ C := by
    intro u
    simp only [C, List.mem_append, List.mem_cons]
    by_cases hu : u ∈ base
    · simp only [base, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> tauto
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      by_cases h0 : rootInc H u w₀
      · right; right; exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨huR, h0⟩)
      · have hnot0 : u ∉ S₀ := fun h => h0 (Finset.mem_filter.mp h).2
        by_cases h1 : rootInc H u w₁
        · left; left; left; right
          exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnot0⟩, h1⟩)
        · have hnot1 : u ∉ S₁ := fun h => h1 (Finset.mem_filter.mp h).2
          by_cases h2 : rootInc H u w₂
          · left; left; right; right
            exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnot0⟩, hnot1⟩, h2⟩)
          · have hnot2 : u ∉ S₂ := fun h => h2 (Finset.mem_filter.mp h).2
            have h3 : rootInc H u w₃ := by
              rcases hdom u with h | h | h | h
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact (h2 h).elim
              · exact h
            left; right; right
            exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnot0⟩, hnot1⟩,
                hnot2⟩, h3⟩)
  have hC_head : C.head hC_ne = a₀ := by
    simp [C]
  have hC_last_mem : C.getLast hC_ne ∈ a₃ :: L₀ := by
    have hlast : C.getLast hC_ne = (a₃ :: L₀).getLast (List.cons_ne_nil a₃ L₀) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil a₃ L₀)
    rw [hlast]
    exact List.getLast_mem _
  have hC_close : H.Adj (C.getLast hC_ne) (C.head hC_ne) := by
    rw [hC_head]
    rcases List.mem_cons.mp hC_last_mem with heq | hmem
    · rw [heq]
      exact (adj_iff_exists_rootInc hne_03.symm).mpr ⟨w₀, ha3_0, ha0_0⟩
    · have hne' : C.getLast hC_ne ≠ a₀ := fun h => hb0.1 (h ▸ hmem)
      exact (adj_iff_exists_rootInc hne').mpr ⟨w₀, hS0_inc _ hmem, ha0_0⟩
  exact isHamiltonian_of_cycleList hcard C hC_ne hC_nodup hC_ch hC_cov hC_close

/-- **Part 2**: Every closed 2-connected `{K_{1,3}, P₅}`-free graph on `≥ 3` vertices is
Hamiltonian. -/
private lemma isHamiltonian_of_closed {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity H) (hclaw : IsClawFree H) (hp5 : IsP5Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v) :
    H.IsHamiltonian := by
  by_cases hacyc : (rootGraph H).IsAcyclic
  · exact isHamiltonian_of_rootGraph_acyclic hcard h2 hclaw hclosed hacyc
  · unfold SimpleGraph.IsAcyclic at hacyc
    push Not at hacyc
    obtain ⟨w, c, hc⟩ := hacyc
    set L := c.support.tail
    have hL_eq : L = c.tail.support := (Walk.support_tail_of_not_nil c hc.not_nil).symm
    have hL_nodup : L.Nodup := hL_eq ▸ hc.isPath_tail.support_nodup
    have hL_ch : L.IsChain (rootGraph H).Adj := hL_eq ▸ isChain_support_walk c.tail
    have hL_len : L.length = c.length := by
      have h1 : c.support.length = c.length + 1 := Walk.length_support c
      simp [L, h1]
    have hlen3 : 3 ≤ L.length := by rw [hL_len]; exact hc.three_le_length
    have hL_ne : L ≠ [] := by intro h; simp [h] at hlen3
    have hL_head : L.head hL_ne = c.snd := by
      simp [hL_eq]
    have hL_last : L.getLast hL_ne = w := by
      simp [hL_eq]
    have hclose : (rootGraph H).Adj (L.getLast hL_ne) (L.head hL_ne) := by
      rw [hL_last, hL_head]
      exact c.adj_snd hc.not_nil
    by_cases hlen6 : 6 ≤ L.length
    · exfalso
      have hne_i : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
          L[i]'hi ≠ L[j]'hj := fun _ _ hi hj hij => nodup_getElem_ne hL_nodup hi hj hij
      have hnd6 : [L[0]'(by omega), L[1]'(by omega), L[2]'(by omega),
          L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne_i 0 1 (by omega) (by omega) (by omega),
          hne_i 0 2 (by omega) (by omega) (by omega), hne_i 0 3 (by omega) (by omega) (by omega),
          hne_i 0 4 (by omega) (by omega) (by omega), hne_i 0 5 (by omega) (by omega) (by omega)⟩,
          ⟨hne_i 1 2 (by omega) (by omega) (by omega), hne_i 1 3 (by omega) (by omega) (by omega),
          hne_i 1 4 (by omega) (by omega) (by omega), hne_i 1 5 (by omega) (by omega) (by omega)⟩,
          ⟨hne_i 2 3 (by omega) (by omega) (by omega), hne_i 2 4 (by omega) (by omega) (by omega),
          hne_i 2 5 (by omega) (by omega) (by omega)⟩,
          ⟨hne_i 3 4 (by omega) (by omega) (by omega), hne_i 3 5 (by omega) (by omega) (by omega)⟩,
          hne_i 4 5 (by omega) (by omega) (by omega)⟩
      exact rootGraph_no_P6 hclaw hp5 hclosed hnd6
        (isChain_adj_getElem hL_ch (i := 0) (by omega))
        (isChain_adj_getElem hL_ch (i := 1) (by omega))
        (isChain_adj_getElem hL_ch (i := 2) (by omega))
        (isChain_adj_getElem hL_ch (i := 3) (by omega))
        (isChain_adj_getElem hL_ch (i := 4) (by omega))
    · have hcases : L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := by omega
      have hclose_idx : (rootGraph H).Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega)) := by
        rwa [← List.getLast_eq_getElem hL_ne, ← List.head_eq_getElem_zero hL_ne]
      rcases hcases with h3 | h4 | h5
      · rcases hLeq : L with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [hLeq] at h3
        have hch' : [w₀, w₁, w₂].IsChain (rootGraph H).Adj := hLeq ▸ hL_ch
        have hcl' : (rootGraph H).Adj w₂ w₀ := by
          have : L[2]'(by omega) = w₂ := by simp [hLeq]
          have h0 : L[0]'(by omega) = w₀ := by simp [hLeq]
          simpa [hLeq] using hclose_idx
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch'
        exact (rootGraph_triangle_free hclaw hclosed hch'.1 hch'.2 hcl'.symm).elim
      · rcases hLeq : L with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
          simp [hLeq] at h4
        have hnd' : [w₀, w₁, w₂, w₃].Nodup := hLeq ▸ hL_nodup
        have hch' : [w₀, w₁, w₂, w₃].IsChain (rootGraph H).Adj := hLeq ▸ hL_ch
        have hcl' : (rootGraph H).Adj w₃ w₀ := by simpa [hLeq] using hclose_idx
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch'
        exact isHamiltonian_of_rootGraph_C4 hcard h2 hclaw hp5 hclosed hnd'
          hch'.1 hch'.2.1 hch'.2.2 hcl'
      · rcases hLeq : L with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨w₄, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
          simp [hLeq] at h5
        have hnd' : [w₀, w₁, w₂, w₃, w₄].Nodup := hLeq ▸ hL_nodup
        have hch' : [w₀, w₁, w₂, w₃, w₄].IsChain (rootGraph H).Adj := hLeq ▸ hL_ch
        have hcl' : (rootGraph H).Adj w₄ w₀ := by simpa [hLeq] using hclose_idx
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch'
        exact isHamiltonian_of_rootGraph_C5 hcard h2 hclaw hp5 hclosed hnd'
          hch'.1 hch'.2.1 hch'.2.2.1 hch'.2.2.2 hcl'

/-! ### Section 4: Headline Theorems -/

/-- **Claw-Free `P₅`-Free Hamiltonicity**: Every 2-connected `{K_{1,3}, P₅}`-free finite simple
graph on at least 3 vertices is Hamiltonian. -/
theorem clawFree_p5Free_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp5 : IsP5Free G) :
    G.IsHamiltonian := by
  have hmain : ∀ m : ℕ, ∀ G : SimpleGraph α, missingPairs G = m →
      2 ≤ vertexConnectivity G → IsClawFree G → IsP5Free G → G.IsHamiltonian := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G hm h2G hclawG hp5G
      by_cases hex : ∃ v : α, IsEligible G v
      · obtain ⟨v, hconn, hnc⟩ := hex
        have hlt : missingPairs (localComplete G v) < m :=
          hm ▸ missingPairs_localComplete_lt hnc
        have hham' : (localComplete G v).IsHamiltonian :=
          ih _ hlt (localComplete G v) rfl
            (le_trans h2G (vertexConnectivity_localComplete G v))
            (isClawFree_localComplete v hclawG)
            (isP5Free_localComplete v hp5G)
        exact isHamiltonian_of_localComplete hcard hclawG hconn hham'
      · push Not at hex
        exact isHamiltonian_of_closed hcard h2G hclawG hp5G hex
  exact hmain (missingPairs G) G rfl h2 hclaw hp5

/-- **Corollary**: Every 2-connected `{K_{1,3}, P₅}`-free finite simple graph has a Hamiltonian
path. -/
theorem clawFree_p5Free_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp5 : IsP5Free G) :
    HasHamiltonianPath G := by
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  obtain ⟨a, p, hp⟩ := (clawFree_p5Free_isHamiltonian G hcard h2 hclaw hp5) (by omega)
  exact ⟨p.snd, a, p.tail, hp.isHamiltonian_tail⟩

end WOW199
