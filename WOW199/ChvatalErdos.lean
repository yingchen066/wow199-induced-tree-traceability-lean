/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Chvátal–Erdős Traceability, `α ≤ 2` Structure, and Base Cases of Conjecture 199

This file proves:
- `chain_of_clique`: every finite clique admits a spanning `Nodup` adjacency chain.
- `alpha_le_two_connected_chain`: every connected induced subgraph with `α ≤ 2` has a spanning
  adjacency chain.
- `alpha_le_two_partition`: every nonempty finite induced subgraph with `α ≤ 2` either has a
  spanning adjacency chain or partitions into two nonempty cliques.
- `chvatal_erdos_traceable`: Chvátal–Erdős traceability theorem (`α(G) ≤ κ(G) + 1 → traceable`),
  proved directly via a longest path without Menger's theorem.
- `largestInducedTreeSize_le_three_traceable`: connected graphs with `t(G) ≤ 3` are traceable.
- `conjecture199_of_universal_vertex`: Conjecture 199 for graphs with a universal vertex.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Private Helpers on Chains, Paths, and Boundary Edges -/

private lemma isChain_append_of_adj {α : Type*} {G : SimpleGraph α}
    {L₁ L₂ : List α} (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  induction L₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact List.isChain_singleton a
      | cons b s =>
        exact List.isChain_cons_cons.mpr ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h₂⟩
    | cons b t' =>
      rw [List.cons_append]
      have ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h₁
      refine List.isChain_cons_cons.mpr ⟨hab, ih hbt ?_⟩
      intro _ hne₂
      simpa using hlink (List.cons_ne_nil _ _) hne₂

private lemma isChain_of_append_left {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₁.IsChain R := by
  induction L₁ with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      rw [List.cons_append, List.cons_append] at h
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

private lemma isChain_of_append_right {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₂.IsChain R := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    rw [List.cons_append] at h
    cases h' : t ++ L₂ with
    | nil =>
      have : L₂ = [] := (List.append_eq_nil_iff.mp h').2
      subst this
      exact List.isChain_nil
    | cons b s =>
      rw [h'] at h
      have hrest := (List.isChain_cons_cons.mp h).2
      rw [← h'] at hrest
      exact ih hrest

private lemma isChain_reverse {α : Type*} {G : SimpleGraph α}
    {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => simp
    | cons b t' =>
      have ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h
      refine isChain_append_of_adj (ih hbt) (List.isChain_singleton a) ?_
      intro hne₁ _
      have hlast : (b :: t').reverse.getLast hne₁ = b := by
        simp [List.reverse_cons]
      rw [hlast]
      exact hab.symm

private lemma isChain_walk_support {α : Type*} {G : SimpleGraph α}
    {u v : α} (p : G.Walk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | @cons a b c hab p' ih =>
    have hne : p'.support ≠ [] := Walk.support_ne_nil p'
    cases hs : p'.support with
    | nil => exact (hne hs).elim
    | cons x xs =>
      have hxb : x = b := by
        have := Walk.head_support p'
        simp [hs] at this
        exact this
      subst hxb
      rw [Walk.support_cons, hs]
      rw [hs] at ih
      exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

private lemma exists_chain_in_connected {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {H : Finset α} (hconn : (G.induce (H : Set α)).Connected)
    {u v : α} (hu : u ∈ H) (hv : v ∈ H) :
    ∃ (Q : List α) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head hQ = u ∧ Q.getLast hQ = v ∧ ∀ x ∈ Q, x ∈ H := by
  obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  let p := w.toPath
  let e : G.induce (H : Set α) ↪g G := SimpleGraph.Embedding.induce (H : Set α)
  let q := p.1.map e.toHom
  refine ⟨q.support, Walk.support_ne_nil q, ?_, isChain_walk_support q,
    Walk.head_support q, Walk.getLast_support q, ?_⟩
  · dsimp [q]
    rw [Walk.support_map]
    exact p.2.support_nodup.map e.injective
  · intro x hx
    dsimp [q] at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property

private lemma exists_boundary_edge {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S A : Finset α} (hconn : (G.induce (S : Set α)).Connected)
    {u w : α} (huS : u ∈ S) (hwS : w ∈ S) (huA : u ∈ A) (hwA : w ∉ A) :
    ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ G.Adj a b := by
  obtain ⟨p⟩ := hconn ⟨u, huS⟩ ⟨w, hwS⟩
  have haux : ∀ {x y : (S : Set α)} (q : (G.induce (S : Set α)).Walk x y),
      x.1 ∈ A → y.1 ∉ A → ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ G.Adj a b := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact (hy hx).elim
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hy : y.1 ∈ A
      · exact ih hy hz
      · exact ⟨x.1, hx, y.1, y.2, hy, hxy⟩
  exact haux p huA hwA

private lemma nodup_length_le_finset_card {α : Type*} [DecidableEq α]
    {L : List α} {S : Finset α} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) :
    L.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro x hx
  exact hsub x (List.mem_toFinset.mp hx)

private lemma eq_singleton_of_head_eq_getLast {α : Type*}
    {L : List α} (hL : L ≠ []) (hnd : L.Nodup) (heq : L.head hL = L.getLast hL) :
    L = [L.head hL] := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' =>
      exfalso
      have hmem : (a :: b :: t').getLast hL ∈ b :: t' := by
        simp
      rw [← heq] at hmem
      exact (List.nodup_cons.mp hnd).1 hmem

/-! ### 1. Spanning Chain of a Clique -/

lemma chain_of_clique {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (hS : G.IsClique (S : Set α)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : α, v ∈ L ↔ v ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], List.nodup_nil, List.isChain_nil, by simp⟩
  | @insert a s has ih =>
    have hSs : G.IsClique (s : Set α) := fun x hx y hy hne =>
      hS (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hne
    obtain ⟨L, hnd, hch, hmem⟩ := ih hSs
    refine ⟨a :: L, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, hnd⟩
      intro haL
      exact has ((hmem a).mp haL)
    · cases L with
      | nil => exact List.isChain_singleton a
      | cons b t =>
        refine List.isChain_cons_cons.mpr ⟨?_, hch⟩
        have hbs : b ∈ s := (hmem b).mp (List.mem_cons_self)
        have hne : a ≠ b := fun h => has (h ▸ hbs)
        exact hS (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs) hne
    · intro v
      simp [hmem]

/-! ### 2. Connected Induced Subgraph with `α ≤ 2` -/

lemma alpha_le_two_connected_chain {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (hconn : (G.induce (S : Set α)).Connected)
    (hα : ∀ I : Finset α, I ⊆ S → G.IsIndepSet (I : Set α) → I.card ≤ 2) :
    ∃ L : List α, L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : α, v ∈ L ↔ v ∈ S := by
  classical
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
  let P : ℕ → Prop := fun k =>
    ∃ L : List α, L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have hP1 : P 1 := ⟨[v₀], rfl, List.nodup_singleton v₀, List.isChain_singleton v₀,
    by intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ hv₀⟩
  have h1le : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v₀, hv₀⟩
  let m := Nat.findGreatest P S.card
  have hm_ge : 1 ≤ m := Nat.le_findGreatest h1le hP1
  have hPm : P m := Nat.findGreatest_spec (m := 1) h1le hP1
  obtain ⟨L, hLlen, hnd, hch, hsub⟩ := hPm
  have hL : L ≠ [] := by
    intro heq
    simp [heq] at hLlen
    omega
  have hmax : ∀ L' : List α, L'.Nodup → L'.IsChain G.Adj → (∀ x ∈ L', x ∈ S) →
      L'.length ≤ L.length := by
    intro L' hnd' hch' hsub'
    rw [hLlen]
    exact Nat.le_findGreatest (nodup_length_le_finset_card hnd' hsub')
      ⟨L', rfl, hnd', hch', hsub'⟩
  refine ⟨L, hnd, hch, fun v => ⟨hsub v, fun hvS => ?_⟩⟩
  by_contra hvL
  -- `v` cannot be adjacent to either endpoint of `L`.
  have hnhead : ¬G.Adj v (L.head hL) := by
    intro hadj
    have hle := hmax (v :: L) (List.nodup_cons.mpr ⟨hvL, hnd⟩)
      (by
        cases L with
        | nil => exact (hL rfl).elim
        | cons a t => exact List.isChain_cons_cons.mpr ⟨hadj, hch⟩)
      (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact hvS
        · exact hsub x hxL)
    simp at hle
  have hnlast : ¬G.Adj (L.getLast hL) v := by
    intro hadj
    have hle := hmax (L ++ [v])
      (List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, by
        intro x hxL y hyv hxy
        simp only [List.mem_singleton] at hyv
        subst hyv
        subst hxy
        exact hvL hxL⟩)
      (isChain_append_of_adj hch (List.isChain_singleton v) (fun _ _ => hadj))
      (by
        intro x hx
        rcases List.mem_append.mp hx with hxL | hxv
        · exact hsub x hxL
        · simp only [List.mem_singleton] at hxv
          exact hxv ▸ hvS)
    simp at hle
  by_cases heq_end : L.head hL = L.getLast hL
  · -- `L` has a single vertex `u`; pick a neighbor of `u` in `S` to get length 2.
    have hsing : L = [L.head hL] := eq_singleton_of_head_eq_getLast hL hnd heq_end
    set u := L.head hL
    have huS : u ∈ S := hsub u (List.head_mem hL)
    have hv_not_u : v ∉ ({u} : Finset α) := by
      simp only [Finset.mem_singleton]
      intro hvu
      exact hvL (hvu ▸ List.head_mem hL)
    obtain ⟨a, ha, z, hzS, hz_not_u, haz⟩ :=
      exists_boundary_edge hconn huS hvS (Finset.mem_singleton_self u) hv_not_u
    have hau : a = u := Finset.mem_singleton.mp ha
    rw [hau] at haz
    have hne : u ≠ z := fun h => hz_not_u (Finset.mem_singleton.mpr h.symm)
    have hle := hmax [u, z]
      (by simp [hne])
      (List.isChain_cons_cons.mpr ⟨haz, List.isChain_singleton z⟩)
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact huS
        · exact hzS)
    rw [hsing] at hle
    simp at hle
  · -- `L.head hL ≠ L.getLast hL`: by `α ≤ 2`, the two endpoints must be adjacent, closing a cycle!
    set a := L.head hL
    set b := L.getLast hL
    have haL : a ∈ L := List.head_mem hL
    have hbL : b ∈ L := List.getLast_mem hL
    have hab_adj : G.Adj a b := by
      by_contra hnab
      let I : Finset α := {v, a, b}
      have hIS : I ⊆ S := by
        intro x hx
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hvS
        · exact hsub a haL
        · exact hsub b hbL
      have hva : v ≠ a := fun h => hvL (h ▸ haL)
      have hvb : v ≠ b := fun h => hvL (h ▸ hbL)
      have hIind : G.IsIndepSet (I : Set α) := by
        intro x hx y hy hne hxy
        simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact hne rfl
          | exact hnhead hxy | exact hnhead hxy.symm
          | exact hnlast hxy | exact hnlast hxy.symm
          | exact hnab hxy | exact hnab hxy.symm
      have hIcard : I.card = 3 := by simp [I, hva, hvb, heq_end]
      have := hα I hIS hIind
      omega
    -- Take a boundary edge `u ~ z` with `u ∈ L` and `z ∈ S \ L`.
    have hv_not_toFin : v ∉ L.toFinset := by simpa using hvL
    obtain ⟨u, huFin, z, hzS, hzFin, huz⟩ :=
      exists_boundary_edge hconn (hsub a haL) hvS (List.mem_toFinset.mpr haL) hv_not_toFin
    have huL : u ∈ L := List.mem_toFinset.mp huFin
    have hzL : z ∉ L := by simpa using hzFin
    obtain ⟨L₁, L₂, hLsplit⟩ := List.append_of_mem huL
    let R : List α := L₁ ++ [u]
    have hL_eq : L = R ++ L₂ := by
      simp [R, hLsplit]
    have hRne : R ≠ [] := by simp [R]
    have hR_ch : R.IsChain G.Adj := isChain_of_append_left (hL_eq ▸ hch)
    have hL₂_ch : L₂.IsChain G.Adj := isChain_of_append_right (hL_eq ▸ hch)
    have hR_last : R.getLast hRne = u := by simp [R]
    have hR_head : R.head hRne = a := by
      have hhead : (R ++ L₂).head (hL_eq ▸ hL) = R.head hRne := List.head_append_of_ne_nil hRne
      calc R.head hRne = (R ++ L₂).head (hL_eq ▸ hL) := hhead.symm
        _ = L.head hL := by congr 1; exact hL_eq.symm
    have hL₂R_ch : (L₂ ++ R).IsChain G.Adj := by
      refine isChain_append_of_adj hL₂_ch hR_ch ?_
      intro hL₂ne _
      have hL₂_last : L₂.getLast hL₂ne = b := by
        have hlast : (R ++ L₂).getLast (hL_eq ▸ hL) = L₂.getLast hL₂ne :=
          List.getLast_append_of_ne_nil (hL_eq ▸ hL) hL₂ne
        calc L₂.getLast hL₂ne = (R ++ L₂).getLast (hL_eq ▸ hL) := hlast.symm
          _ = L.getLast hL := by congr 1; exact hL_eq.symm
      rw [hL₂_last, hR_head]
      exact hab_adj.symm
    have hL₂R_last : (L₂ ++ R).getLast (by simp [hRne]) = u := by
      rw [List.getLast_append_of_ne_nil (by simp [hRne]) hRne, hR_last]
    have hL'_ch : ((L₂ ++ R) ++ [z]).IsChain G.Adj := by
      refine isChain_append_of_adj hL₂R_ch (List.isChain_singleton z) ?_
      intro _ _
      rw [hL₂R_last]
      exact huz
    have hnd_split := List.nodup_append.mp (hL_eq ▸ hnd)
    have hL₂R_nd : (L₂ ++ R).Nodup :=
      List.nodup_append.mpr ⟨hnd_split.2.1, hnd_split.1,
        fun x hx₂ y hyR hxy => hnd_split.2.2 y hyR x hx₂ hxy.symm⟩
    have hL'_nd : ((L₂ ++ R) ++ [z]).Nodup := by
      refine List.nodup_append.mpr ⟨hL₂R_nd, List.nodup_singleton z, ?_⟩
      intro x hx y hyz hxy
      simp only [List.mem_singleton] at hyz
      subst hyz
      subst hxy
      have : x ∈ L := by
        rw [hL_eq, List.mem_append]
        rcases List.mem_append.mp hx with hx₂ | hxR
        · exact Or.inr hx₂
        · exact Or.inl hxR
      exact hzL this
    have hL'_sub : ∀ x ∈ (L₂ ++ R) ++ [z], x ∈ S := by
      intro x hx
      rcases List.mem_append.mp hx with hx' | hxz
      · apply hsub
        rw [hL_eq, List.mem_append]
        rcases List.mem_append.mp hx' with hx₂ | hxR
        · exact Or.inr hx₂
        · exact Or.inl hxR
      · simp only [List.mem_singleton] at hxz
        exact hxz ▸ hzS
    have hle := hmax ((L₂ ++ R) ++ [z]) hL'_nd hL'_ch hL'_sub
    have hlen : ((L₂ ++ R) ++ [z]).length = L.length + 1 := by
      rw [hL_eq]
      simp only [List.length_append, List.length_singleton]
      omega
    omega

/-! ### 3. Partition of an `α ≤ 2` Induced Subgraph -/

lemma alpha_le_two_partition {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (hS : S.Nonempty)
    (hα : ∀ I : Finset α, I ⊆ S → G.IsIndepSet (I : Set α) → I.card ≤ 2) :
    (∃ L : List α, L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v : α, v ∈ L ↔ v ∈ S) ∨
    (∃ S₁ S₂ : Finset α, S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = S ∧ G.IsClique (S₁ : Set α) ∧ G.IsClique (S₂ : Set α)) := by
  classical
  by_cases hconn : (G.induce (S : Set α)).Connected
  · exact Or.inl (alpha_le_two_connected_chain S hconn hα)
  · right
    obtain ⟨u, hu⟩ := hS
    let S₁ : Finset α :=
      S.filter (fun v => ∃ hv : v ∈ S, (G.induce (S : Set α)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
    let S₂ : Finset α := S \ S₁
    have hS₁sub : S₁ ⊆ S := Finset.filter_subset _ S
    have hS₂sub : S₂ ⊆ S := Finset.sdiff_subset
    have hS₁ne : S₁.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu, hu, SimpleGraph.Reachable.refl _⟩⟩
    have hS₂ne : S₂.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hconn
      have : Nonempty (S : Set α) := ⟨⟨u, hu⟩⟩
      refine ⟨fun a b => ?_⟩
      have hreach : ∀ x : (S : Set α), (G.induce (S : Set α)).Reachable ⟨u, hu⟩ x := by
        intro x
        have hxS₁ : x.1 ∈ S₁ := by
          by_contra hxnot
          have : x.1 ∈ S₂ := Finset.mem_sdiff.mpr ⟨x.2, hxnot⟩
          simp [hempty] at this
        obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hxS₁
        exact hr
      exact (hreach a).symm.trans (hreach b)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
    have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁sub
    have hno_cross : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬G.Adj a b := by
      intro a ha b hb hab
      obtain ⟨haS, _, hra⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hbnot⟩ := Finset.mem_sdiff.mp hb
      have hadj' : (G.induce (S : Set α)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hab
      exact hbnot (Finset.mem_filter.mpr ⟨hbS, hbS, hra.trans hadj'.reachable⟩)
    have hclq₁ : G.IsClique (S₁ : Set α) := by
      intro a ha b hb hne
      by_contra hnab
      obtain ⟨c, hc⟩ := hS₂ne
      have hac : a ≠ c := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hc)
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj hb (h ▸ hc)
      have hnac : ¬G.Adj a c := hno_cross a ha c hc
      have hnbc : ¬G.Adj b c := hno_cross b hb c hc
      let I : Finset α := {a, b, c}
      have hIS : I ⊆ S := by
        intro x hx
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hS₁sub ha
        · exact hS₁sub hb
        · exact hS₂sub hc
      have hIind : G.IsIndepSet (I : Set α) := by
        intro x hx y hy hxyne hxy
        simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact hxyne rfl
          | exact hnab hxy | exact hnab hxy.symm
          | exact hnac hxy | exact hnac hxy.symm
          | exact hnbc hxy | exact hnbc hxy.symm
      have hIcard : I.card = 3 := by simp [I, hne, hac, hbc]
      have := hα I hIS hIind
      omega
    have hclq₂ : G.IsClique (S₂ : Set α) := by
      intro a ha b hb hne
      by_contra hnab
      obtain ⟨c, hc⟩ := hS₁ne
      have hac : a ≠ c := fun h => Finset.disjoint_right.mp hdisj ha (h ▸ hc)
      have hbc : b ≠ c := fun h => Finset.disjoint_right.mp hdisj hb (h ▸ hc)
      have hnac : ¬G.Adj a c := fun h => hno_cross c hc a ha h.symm
      have hnbc : ¬G.Adj b c := fun h => hno_cross c hc b hb h.symm
      let I : Finset α := {a, b, c}
      have hIS : I ⊆ S := by
        intro x hx
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hS₂sub ha
        · exact hS₂sub hb
        · exact hS₁sub hc
      have hIind : G.IsIndepSet (I : Set α) := by
        intro x hx y hy hxyne hxy
        simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact hxyne rfl
          | exact hnab hxy | exact hnab hxy.symm
          | exact hnac hxy | exact hnac hxy.symm
          | exact hnbc hxy | exact hnbc hxy.symm
      have hIcard : I.card = 3 := by simp [I, hne, hac, hbc]
      have := hα I hIS hIind
      omega
    exact ⟨S₁, S₂, hS₁ne, hS₂ne, hdisj, hunion, hclq₁, hclq₂⟩

/-! ### 4. Chvátal–Erdős Traceability Theorem (Menger-Free Proof) -/

theorem chvatal_erdos_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 1) :
    HasHamiltonianPath G := by
  classical
  have _ := h
  obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
  let P : ℕ → Prop := fun k => ∃ L : List α, L.length = k ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP1 : P 1 := ⟨[v₀], rfl, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  have h1le : 1 ≤ Fintype.card α := Fintype.card_pos
  let m := Nat.findGreatest P (Fintype.card α)
  have hm_ge : 1 ≤ m := Nat.le_findGreatest h1le hP1
  obtain ⟨L, hLlen, hnd, hch⟩ := Nat.findGreatest_spec (m := 1) h1le hP1
  have hLpos : 0 < L.length := by omega
  have hL : L ≠ [] := List.ne_nil_of_length_pos hLpos
  have hmax : ∀ L' : List α, L'.Nodup → L'.IsChain G.Adj → L'.length ≤ L.length := by
    intro L' hnd' hch'
    rw [hLlen]
    have hle_card : L'.length ≤ Fintype.card α := by
      simpa using nodup_length_le_finset_card hnd' (S := Finset.univ) (fun _ _ => Finset.mem_univ _)
    exact Nat.le_findGreatest hle_card ⟨L', rfl, hnd', hch'⟩
  -- If `L` covers all vertices we are done; otherwise derive a contradiction.
  by_cases hcov : ∀ v : α, v ∈ L
  · exact hasHamiltonianPath_of_chain L hnd hch hcov
  · exfalso
    push Not at hcov
    obtain ⟨w, hwL⟩ := hcov
    -- Let `H` be the connected component of `w` in `G - L`.
    let U : Set α := {x | x ∉ L}
    let H : Finset α :=
      Finset.univ.filter (fun x => ∃ hx : x ∈ U, (G.induce U).Reachable ⟨w, hwL⟩ ⟨x, hx⟩)
    have hwH : w ∈ H := by
      simp [H, U, hwL]
    have hH_not_L : ∀ x ∈ H, x ∉ L := by
      intro x hx
      obtain ⟨_, hxU, _⟩ := Finset.mem_filter.mp hx
      exact hxU
    have hH_closed : ∀ x ∈ H, ∀ y : α, G.Adj x y → y ∉ L → y ∈ H := by
      intro x hx y hxy hyL
      obtain ⟨_, hxU, hrx⟩ := Finset.mem_filter.mp hx
      have hadjU : (G.induce U).Adj ⟨x, hxU⟩ ⟨y, hyL⟩ := hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyL, hrx.trans hadjU.reachable⟩
    have hH_conn : (G.induce (H : Set α)).Connected := by
      have : Nonempty (H : Set α) := ⟨⟨w, hwH⟩⟩
      refine ⟨fun a b => ?_⟩
      have hreach_w : ∀ x : (H : Set α), (G.induce (H : Set α)).Reachable ⟨w, hwH⟩ x := by
        intro x
        obtain ⟨_, hxU, ⟨p⟩⟩ := Finset.mem_filter.mp x.2
        have hlift : ∀ {s t : U} (q : (G.induce U).Walk s t)
            (hsH : s.1 ∈ H) (htH : t.1 ∈ H),
            (G.induce (H : Set α)).Reachable ⟨s.1, hsH⟩ ⟨t.1, htH⟩ := by
          intro s t q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons s y t hsy q' ih =>
            intro hsH htH
            have hyH : y.1 ∈ H := hH_closed s.1 hsH y.1 hsy y.2
            have hadjH : (G.induce (H : Set α)).Adj ⟨s.1, hsH⟩ ⟨y.1, hyH⟩ := hsy
            exact hadjH.reachable.trans (ih hyH htH)
        exact hlift p hwH x.2
      exact (hreach_w a).symm.trans (hreach_w b)
    -- Let `N_L` be the set of neighbors of `H` on `L`.
    let N_L : Finset α := L.toFinset.filter (fun u => ∃ h ∈ H, G.Adj u h)
    have hhead_not_NL : L.head hL ∉ N_L := by
      intro hmem
      obtain ⟨_, h, hhH, hadj⟩ := Finset.mem_filter.mp hmem
      have hhL : h ∉ L := hH_not_L h hhH
      have hle := hmax (h :: L) (List.nodup_cons.mpr ⟨hhL, hnd⟩) (by
        cases L with
        | nil => exact (hL rfl).elim
        | cons a t => exact List.isChain_cons_cons.mpr ⟨hadj.symm, hch⟩)
      simp at hle
    have hlast_not_NL : L.getLast hL ∉ N_L := by
      intro hmem
      obtain ⟨_, h, hhH, hadj⟩ := Finset.mem_filter.mp hmem
      have hhL : h ∉ L := hH_not_L h hhH
      have hle := hmax (L ++ [h])
        (List.nodup_append.mpr ⟨hnd, List.nodup_singleton h, by
          intro x hxL y hyh hxy
          simp only [List.mem_singleton] at hyh
          subst hyh
          subst hxy
          exact hhL hxL⟩)
        (isChain_append_of_adj hch (List.isChain_singleton h) (fun _ _ => hadj))
      simp at hle
    -- `N_L` separates `w ∈ H` from `L.head hL`, hence `κ(G) ≤ N_L.card`.
    have hw_not_NL : w ∉ N_L := by
      intro hmem
      exact hwL (List.mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
    have hnot_conn : ¬(G.induce ((N_L : Set α)ᶜ)).Connected := by
      intro hc
      obtain ⟨p⟩ := hc ⟨w, hw_not_NL⟩ ⟨L.head hL, hhead_not_NL⟩
      have hstay : ∀ {a b : ↥((N_L : Set α)ᶜ)} (q : (G.induce ((N_L : Set α)ᶜ)).Walk a b),
          a.1 ∈ H → b.1 ∈ H := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a y b hay q' ih =>
          intro haH
          have hyL : y.1 ∉ L := by
            intro hyin
            apply y.2
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyin, a.1, haH, hay.symm⟩
          exact ih (hH_closed a.1 haH y.1 hay hyL)
      exact hH_not_L (L.head hL) (hstay p hwH) (List.head_mem hL)
    have hκ_le : vertexConnectivity G ≤ N_L.card :=
      vertexConnectivity_le_of_not_connected_compl hnot_conn
    -- Index `N_L` by positions along `L`.
    let idx_N : Finset (Fin L.length) := Finset.univ.filter (fun i => L[i.val] ∈ N_L)
    have hidx_card : idx_N.card = N_L.card := by
      let f : Fin L.length → α := fun i => L[i.val]
      have hfinj : Function.Injective f := by
        intro i j hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
      have himg : idx_N.image f = N_L := by
        ext u
        simp only [Finset.mem_image, idx_N, Finset.mem_filter, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hu
          have huL : u ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hu).1
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp huL
          exact ⟨⟨k, hk⟩, hu, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj]
    have hidx_succ_lt : ∀ i ∈ idx_N, i.val + 1 < L.length := by
      intro i hi
      by_contra hge
      have heq : i.val = L.length - 1 := by omega
      have hiN : L[i.val] ∈ N_L := (Finset.mem_filter.mp hi).2
      have hlast_eq : L[i.val] = L.getLast hL := by
        simp [heq, List.getLast_eq_getElem]
      exact hlast_not_NL (hlast_eq ▸ hiN)
    have hidx_succ_not_NL : ∀ i ∈ idx_N, ∀ (hlt : i.val + 1 < L.length), L[i.val + 1] ∉ N_L := by
      intro i hi hlt hsuccN
      have hiN : L[i.val] ∈ N_L := (Finset.mem_filter.mp hi).2
      obtain ⟨_, h₁, hh₁, hadj₁⟩ := Finset.mem_filter.mp hiN
      obtain ⟨_, h₂, hh₂, hadj₂⟩ := Finset.mem_filter.mp hsuccN
      obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQH⟩ :=
        exists_chain_in_connected hH_conn hh₁ hh₂
      let P₁ := L.take (i.val + 1)
      let P₂ := L.drop (i.val + 1)
      have hsplit : P₁ ++ P₂ = L := List.take_append_drop (i.val + 1) L
      have hP₁ne : P₁ ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [P₁] at this
      have hP₂ne : P₂ ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [P₂] at this
        omega
      have hP₁_last : P₁.getLast hP₁ne = L[i.val] := by
        rw [List.getLast_eq_getElem]
        have hlen1 : P₁.length = i.val + 1 := List.length_take_of_le (by omega)
        simp [P₁, hlen1]
      have hP₂_head : P₂.head hP₂ne = L[i.val + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [P₂]
      have hnd_sp := List.nodup_append.mp (hsplit ▸ hnd)
      have hP₁_ch : P₁.IsChain G.Adj := isChain_of_append_left (hsplit ▸ hch)
      have hP₂_ch : P₂.IsChain G.Adj := isChain_of_append_right (hsplit ▸ hch)
      have hQ_disj_L : ∀ x ∈ Q, x ∉ L := fun x hx => hH_not_L x (hQH x hx)
      have hP₁Q_ch : (P₁ ++ Q).IsChain G.Adj := by
        refine isChain_append_of_adj hP₁_ch hQch ?_
        intro _ _
        rw [hP₁_last, hQhead]
        exact hadj₁
      have hL'_ch : ((P₁ ++ Q) ++ P₂).IsChain G.Adj := by
        refine isChain_append_of_adj hP₁Q_ch hP₂_ch ?_
        intro hne _
        rw [List.getLast_append_of_ne_nil hne hQne, hQlast, hP₂_head]
        exact hadj₂.symm
      have hP₁Q_nd : (P₁ ++ Q).Nodup := by
        refine List.nodup_append.mpr ⟨hnd_sp.1, hQnd, fun x hx₁ y hyQ hxy => ?_⟩
        subst hxy
        exact hQ_disj_L x hyQ (hsplit ▸ List.mem_append_left P₂ hx₁)
      have hL'_nd : ((P₁ ++ Q) ++ P₂).Nodup := by
        refine List.nodup_append.mpr ⟨hP₁Q_nd, hnd_sp.2.1, fun x hx₁Q y hy₂ hxy => ?_⟩
        subst hxy
        rcases List.mem_append.mp hx₁Q with hx₁ | hxQ
        · exact hnd_sp.2.2 x hx₁ x hy₂ rfl
        · exact hQ_disj_L x hxQ (hsplit ▸ List.mem_append_right P₁ hy₂)
      have hle := hmax ((P₁ ++ Q) ++ P₂) hL'_nd hL'_ch
      have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
      have hlen_eq : ((P₁ ++ Q) ++ P₂).length = L.length + Q.length := by
        have h12 : P₁.length + P₂.length = L.length := by
          rw [← List.length_append, hsplit]
        simp only [List.length_append]
        omega
      omega
    -- Construct the independent set `J = {w, L[0]} ∪ {L[i+1] | i ∈ idx_N}`.
    let succVert : Fin L.length → α :=
      fun i => if hlt : i.val + 1 < L.length then L[i.val + 1] else L[0]
    let S_succ : Finset α := idx_N.image succVert
    have hsucc_eq : ∀ i ∈ idx_N, ∀ (hlt : i.val + 1 < L.length), succVert i = L[i.val + 1] := by
      intro i _ hlt
      simp [succVert, hlt]
    have hsucc_inj : Set.InjOn succVert (idx_N : Set (Fin L.length)) := by
      intro i hi j hj hij
      have hlti := hidx_succ_lt i hi
      have hltj := hidx_succ_lt j hj
      rw [hsucc_eq i hi hlti, hsucc_eq j hj hltj] at hij
      have heq := (List.Nodup.getElem_inj_iff hnd).mp hij
      exact Fin.ext (by omega)
    have hS_succ_card : S_succ.card = N_L.card := by
      rw [Finset.card_image_of_injOn hsucc_inj, hidx_card]
    have hL0_not_succ : L[0] ∉ S_succ := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
      have hlt := hidx_succ_lt i hi
      rw [hsucc_eq i hi hlt] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    have hw_not_ins : w ∉ insert L[0] S_succ := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hsucc
      · exact hwL (List.getElem_mem hLpos)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hsucc
        have hlt := hidx_succ_lt i hi
        rw [hsucc_eq i hi hlt] at hwL
        exact hwL (List.getElem_mem hlt)
    let J : Finset α := insert w (insert L[0] S_succ)
    have hJ_card : J.card = N_L.card + 2 := by
      rw [Finset.card_insert_of_notMem hw_not_ins,
          Finset.card_insert_of_notMem hL0_not_succ, hS_succ_card]
    -- Show `J` is an independent set.
    have hno_L0_succ : ∀ i ∈ idx_N, ∀ (hlt : i.val + 1 < L.length), ¬G.Adj L[0] L[i.val + 1] := by
      intro i hi hlt hadj0
      have hiN : L[i.val] ∈ N_L := (Finset.mem_filter.mp hi).2
      obtain ⟨_, h, hhH, hadjh⟩ := Finset.mem_filter.mp hiN
      have hhL : h ∉ L := hH_not_L h hhH
      let P₁ := L.take (i.val + 1)
      let P₂ := L.drop (i.val + 1)
      have hsplit : P₁ ++ P₂ = L := List.take_append_drop (i.val + 1) L
      have hP₁ne : P₁ ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp [P₁] at this
      have hP₂ne : P₂ ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp [P₂] at this
        omega
      have hP₁rev_ne : P₁.reverse ≠ [] := by simp [hP₁ne]
      have hP₁_head : P₁.head hP₁ne = L[0] := by
        rw [List.head_eq_getElem_zero]
        simp [P₁]
      have hP₁_last : P₁.getLast hP₁ne = L[i.val] := by
        rw [List.getLast_eq_getElem]
        have hlen1 : P₁.length = i.val + 1 := List.length_take_of_le (by omega)
        simp [P₁, hlen1]
      have hP₂_head : P₂.head hP₂ne = L[i.val + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [P₂]
      have hP₁_ch : P₁.IsChain G.Adj := isChain_of_append_left (hsplit ▸ hch)
      have hP₂_ch : P₂.IsChain G.Adj := isChain_of_append_right (hsplit ▸ hch)
      have hnd_sp := List.nodup_append.mp (hsplit ▸ hnd)
      have hrev_last : P₁.reverse.getLast hP₁rev_ne = L[0] := by
        rw [List.getLast_reverse, hP₁_head]
      have hrev_head : P₁.reverse.head hP₁rev_ne = L[i.val] := by
        rw [List.head_reverse, hP₁_last]
      have hbody_ch : (P₁.reverse ++ P₂).IsChain G.Adj := by
        refine isChain_append_of_adj (isChain_reverse hP₁_ch) hP₂_ch ?_
        intro _ _
        rw [hrev_last, hP₂_head]
        exact hadj0
      have hbody_ne : P₁.reverse ++ P₂ ≠ [] := by simp [hP₁rev_ne]
      have hbody_head : (P₁.reverse ++ P₂).head hbody_ne = L[i.val] := by
        rw [List.head_append_of_ne_nil hP₁rev_ne, hrev_head]
      have hL'_ch : (h :: (P₁.reverse ++ P₂)).IsChain G.Adj := by
        refine isChain_append_of_adj (L₁ := [h]) (List.isChain_singleton h) hbody_ch ?_
        intro _ _
        simpa [hbody_head] using hadjh.symm
      have hbody_nd : (P₁.reverse ++ P₂).Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd_sp.1, hnd_sp.2.1, ?_⟩
        intro x hx₁ hx₂
        exact hnd_sp.2.2 x (List.mem_reverse.mp hx₁) hx₂
      have hL'_nd : (h :: (P₁.reverse ++ P₂)).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, hbody_nd⟩
        intro hhmem
        apply hhL
        rw [← hsplit, List.mem_append]
        rcases List.mem_append.mp hhmem with hx₁ | hx₂
        · exact Or.inl (List.mem_reverse.mp hx₁)
        · exact Or.inr hx₂
      have hle := hmax (h :: (P₁.reverse ++ P₂)) hL'_nd hL'_ch
      have hlen_eq : (h :: (P₁.reverse ++ P₂)).length = L.length + 1 := by
        have h12 : P₁.length + P₂.length = L.length := by
          rw [← List.length_append, hsplit]
        simp only [List.length_cons, List.length_append, List.length_reverse]
        omega
      omega
    have hno_succ_succ : ∀ i ∈ idx_N, ∀ j ∈ idx_N, i.val < j.val →
        ∀ (hlti : i.val + 1 < L.length) (hltj : j.val + 1 < L.length),
        ¬G.Adj L[i.val + 1] L[j.val + 1] := by
      intro i hi j hj hij hlti hltj hadjij
      have hiN : L[i.val] ∈ N_L := (Finset.mem_filter.mp hi).2
      have hjN : L[j.val] ∈ N_L := (Finset.mem_filter.mp hj).2
      obtain ⟨_, h₁, hh₁, hadj₁⟩ := Finset.mem_filter.mp hiN
      obtain ⟨_, h₂, hh₂, hadj₂⟩ := Finset.mem_filter.mp hjN
      obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQH⟩ :=
        exists_chain_in_connected hH_conn hh₁ hh₂
      let P₁ := L.take (i.val + 1)
      let P₂ := (L.drop (i.val + 1)).take (j.val - i.val)
      let P₃ := L.drop (j.val + 1)
      have hdrop_eq : (L.drop (i.val + 1)).drop (j.val - i.val) = P₃ := by
        rw [List.drop_drop]
        congr 1
        omega
      have hP₂₃ : P₂ ++ P₃ = L.drop (i.val + 1) := by
        rw [← hdrop_eq]
        exact List.take_append_drop (j.val - i.val) (L.drop (i.val + 1))
      have hsplit : P₁ ++ (P₂ ++ P₃) = L := by
        rw [hP₂₃]
        exact List.take_append_drop (i.val + 1) L
      have hP₁len : P₁.length = i.val + 1 := List.length_take_of_le (by omega)
      have hP₂len : P₂.length = j.val - i.val := by
        dsimp [P₂]
        rw [List.length_take_of_le]
        rw [List.length_drop]
        omega
      have hP₃len : P₃.length = L.length - (j.val + 1) := List.length_drop
      have hP₁ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP₂ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP₃ne : P₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hP₂rev_ne : P₂.reverse ≠ [] := by simp [hP₂ne]
      have hP₁_last : P₁.getLast hP₁ne = L[i.val] := by
        rw [List.getLast_eq_getElem]
        simp [P₁, hP₁len]
      have hP₂_head : P₂.head hP₂ne = L[i.val + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [P₂]
      have hP₂_last : P₂.getLast hP₂ne = L[j.val] := by
        rw [List.getLast_eq_getElem]
        simp only [P₂, List.getElem_take, List.getElem_drop, hP₂len]
        congr 1
        omega
      have hP₃_head : P₃.head hP₃ne = L[j.val + 1] := by
        rw [List.head_eq_getElem_zero]
        simp [P₃]
      have hP₁_ch : P₁.IsChain G.Adj := isChain_of_append_left (hsplit ▸ hch)
      have hP₂₃_ch : (P₂ ++ P₃).IsChain G.Adj := isChain_of_append_right (hsplit ▸ hch)
      have hP₂_ch : P₂.IsChain G.Adj := isChain_of_append_left hP₂₃_ch
      have hP₃_ch : P₃.IsChain G.Adj := isChain_of_append_right hP₂₃_ch
      have hP₁Q_ch : (P₁ ++ Q).IsChain G.Adj := by
        refine isChain_append_of_adj hP₁_ch hQch ?_
        intro _ _
        rw [hP₁_last, hQhead]
        exact hadj₁
      have hP₁QP₂_ch : ((P₁ ++ Q) ++ P₂.reverse).IsChain G.Adj := by
        refine isChain_append_of_adj hP₁Q_ch (isChain_reverse hP₂_ch) ?_
        intro hne _
        rw [List.getLast_append_of_ne_nil hne hQne, hQlast, List.head_reverse, hP₂_last]
        exact hadj₂.symm
      have hL'_ch : (((P₁ ++ Q) ++ P₂.reverse) ++ P₃).IsChain G.Adj := by
        refine isChain_append_of_adj hP₁QP₂_ch hP₃_ch ?_
        intro hne _
        rw [List.getLast_append_of_ne_nil hne hP₂rev_ne,
            List.getLast_reverse, hP₂_head, hP₃_head]
        exact hadjij
      -- Nodup of `(((P₁ ++ Q) ++ P₂.reverse) ++ P₃)`.
      have hnd1 := List.nodup_append.mp (hsplit ▸ hnd)
      have hnd23 := List.nodup_append.mp hnd1.2.1
      have hQ_not_L : ∀ x ∈ Q, x ∉ L := fun x hx => hH_not_L x (hQH x hx)
      have hP₁_in_L : ∀ x ∈ P₁, x ∈ L := fun x hx => hsplit ▸ List.mem_append_left _ hx
      have hP₂_in_L : ∀ x ∈ P₂, x ∈ L :=
        fun x hx => hsplit ▸ List.mem_append_right _ (List.mem_append_left _ hx)
      have hP₃_in_L : ∀ x ∈ P₃, x ∈ L :=
        fun x hx => hsplit ▸ List.mem_append_right _ (List.mem_append_right _ hx)
      have hP₁Q_nd : (P₁ ++ Q).Nodup :=
        List.nodup_append.mpr ⟨hnd1.1, hQnd, fun x hx₁ y hyQ hxy =>
          hQ_not_L y hyQ (hxy ▸ hP₁_in_L x hx₁)⟩
      have hP₁QP₂_nd : ((P₁ ++ Q) ++ P₂.reverse).Nodup := by
        refine List.nodup_append.mpr ⟨hP₁Q_nd, List.nodup_reverse.mpr hnd23.1, ?_⟩
        intro x hx₁Q y hy₂r hxy
        subst hxy
        have hx₂ : x ∈ P₂ := List.mem_reverse.mp hy₂r
        rcases List.mem_append.mp hx₁Q with hx₁ | hxQ
        · exact hnd1.2.2 x hx₁ x (List.mem_append_left P₃ hx₂) rfl
        · exact hQ_not_L x hxQ (hP₂_in_L x hx₂)
      have hL'_nd : (((P₁ ++ Q) ++ P₂.reverse) ++ P₃).Nodup := by
        refine List.nodup_append.mpr ⟨hP₁QP₂_nd, hnd23.2.1, ?_⟩
        intro x hx₁Q₂ y hy₃ hxy
        subst hxy
        rcases List.mem_append.mp hx₁Q₂ with hx₁Q | hx₂r
        · rcases List.mem_append.mp hx₁Q with hx₁ | hxQ
          · exact hnd1.2.2 x hx₁ x (List.mem_append_right P₂ hy₃) rfl
          · exact hQ_not_L x hxQ (hP₃_in_L x hy₃)
        · exact hnd23.2.2 x (List.mem_reverse.mp hx₂r) x hy₃ rfl
      have hle := hmax (((P₁ ++ Q) ++ P₂.reverse) ++ P₃) hL'_nd hL'_ch
      have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
      have hlen_eq : (((P₁ ++ Q) ++ P₂.reverse) ++ P₃).length = L.length + Q.length := by
        have h123 : P₁.length + (P₂.length + P₃.length) = L.length := by
          rw [← List.length_append, ← List.length_append, hsplit]
        simp only [List.length_append, List.length_reverse]
        omega
      omega
    have hJ_ind : G.IsIndepSet (J : Set α) := by
      intro x hx y hy hne hxy
      simp only [J, Finset.mem_coe, Finset.mem_insert] at hx hy
      have hno_w_L0 : ¬G.Adj w L[0] := by
        intro h
        apply hhead_not_NL
        rw [List.head_eq_getElem_zero]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hLpos), w, hwH, h.symm⟩
      have hno_w_succ : ∀ z ∈ S_succ, ¬G.Adj w z := by
        intro z hz hwz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        have hlt := hidx_succ_lt i hi
        rw [hsucc_eq i hi hlt] at hwz
        apply hidx_succ_not_NL i hi hlt
        exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem hlt), w, hwH, hwz.symm⟩
      rcases hx with rfl | rfl | hxS <;> rcases hy with rfl | rfl | hyS
      · exact hne rfl
      · exact hno_w_L0 hxy
      · exact hno_w_succ _ hyS hxy
      · exact hno_w_L0 hxy.symm
      · exact hne rfl
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyS
        have hlt := hidx_succ_lt i hi
        rw [hsucc_eq i hi hlt] at hxy
        exact hno_L0_succ i hi hlt hxy
      · exact hno_w_succ _ hxS hxy.symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
        have hlt := hidx_succ_lt i hi
        rw [hsucc_eq i hi hlt] at hxy
        exact hno_L0_succ i hi hlt hxy.symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyS
        have hlti := hidx_succ_lt i hi
        have hltj := hidx_succ_lt j hj
        have hij_ne : i ≠ j := fun h => hne (congrArg succVert h)
        rw [hsucc_eq i hi hlti, hsucc_eq j hj hltj] at hxy
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
        · exact hno_succ_succ i hi j hj hlt hlti hltj hxy
        · exact hno_succ_succ j hj i hi hgt hltj hlti hxy.symm
    have hJ_le := hα J hJ_ind
    omega

/-! ### 5. Connected Graphs with `largestInducedTreeSize G ≤ 3` -/

private lemma no_p4_of_tree_le_three {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 3)
    {v₀ v₁ v₂ v₃ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (hn02 : ¬G.Adj v₀ v₂) (hn03 : ¬G.Adj v₀ v₃) (hn13 : ¬G.Adj v₁ v₃)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne13 : v₁ ≠ v₃) : False := by
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hT0 : (G.induce (({v₀} : Finset α) : Set α)).IsTree := isTree_induce_singleton G v₀
  have hT1 : (G.induce ((insert v₁ {v₀} : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT0 (by simp [hne01.symm]) (by simp) h01.symm (by
      intro b hb _; simpa using hb)
  have hT2 : (G.induce ((insert v₂ (insert v₁ {v₀}) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT1 (by simp [hne12.symm, hne02.symm])
      (by simp) h12.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · rfl
      · exact (hn02 hvb.symm).elim)
  have hT3 : (G.induce ((insert v₃ (insert v₂ (insert v₁ {v₀})) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT2 (by simp [hne23.symm, hne13.symm, hne03.symm])
      (by simp) h23.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rfl
      · exact (hn13 hvb.symm).elim
      · exact (hn03 hvb.symm).elim)
  have hcard : ({v₃, v₂, v₁, v₀} : Finset α).card = 4 := by
    simp [hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm]
  have hle := card_le_largestInducedTreeSize hT3
  omega

private lemma no_claw_of_tree_le_three {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 3)
    {c a b d : α}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hcd : G.Adj c d)
    (hnab : ¬G.Adj a b) (hnad : ¬G.Adj a d) (hnbd : ¬G.Adj b d) : False := by
  let I : Finset α := {a, b, d}
  have hIcard : I.card = 3 := by simp [I, hab, had, hbd]
  have hle : I.card + 1 ≤ largestInducedTreeSize G :=
    card_add_one_le_largestInducedTreeSize_of_star c I (by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by
      intro x hx y hy hne hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hnab hadj | exact hnab hadj.symm
        | exact hnad hadj | exact hnad hadj.symm
        | exact hnbd hadj | exact hnbd hadj.symm)
  omega

private lemma exists_common_neighbor_of_tree_le_three {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h : G.Connected) (ht : largestInducedTreeSize G ≤ 3)
    {u v : α} (hne : u ≠ v) (hnadj : ¬G.Adj u v) :
    ∃ x : α, G.Adj u x ∧ G.Adj v x := by
  classical
  have hex : ∃ n : ℕ, ∃ p : G.Walk u v, p.length = n := by
    obtain ⟨p⟩ := h u v
    exact ⟨p.length, p, rfl⟩
  let n := Nat.find hex
  obtain ⟨p, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk u v, p.length ≤ q.length := by
    intro q
    rw [hplen]
    exact Nat.find_min' hex ⟨q, rfl⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ v₁ _ h01 p₁ =>
    cases p₁ with
    | nil => exact (hnadj h01).elim
    | @cons _ v₂ _ h12 p₂ =>
      cases p₂ with
      | nil => exact ⟨v₁, h01, h12.symm⟩
      | @cons _ v₃ _ h23 rest =>
        exfalso
        have hn02 : ¬G.Adj u v₂ := fun hadj => by
          have := hmin (Walk.cons hadj (Walk.cons h23 rest))
          simp at this
        have hn03 : ¬G.Adj u v₃ := fun hadj => by
          have := hmin (Walk.cons hadj rest)
          simp at this
        have hn13 : ¬G.Adj v₁ v₃ := fun hadj => by
          have := hmin (Walk.cons h01 (Walk.cons hadj rest))
          simp at this
        have hne02 : u ≠ v₂ := fun heq => by
          subst heq
          have := hmin (Walk.cons h23 rest)
          simp at this
        have hne03 : u ≠ v₃ := fun heq => by
          subst heq
          have := hmin rest
          simp at this
          omega
        have hne13 : v₁ ≠ v₃ := fun heq => by
          subst heq
          have := hmin (Walk.cons h01 rest)
          simp at this
        exact no_p4_of_tree_le_three ht h01 h12 h23 hn02 hn03 hn13 hne02 hne03 hne13

theorem largestInducedTreeSize_le_three_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (ht : largestInducedTreeSize G ≤ 3) :
    HasHamiltonianPath G := by
  have hκ : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected h
  refine chvatal_erdos_traceable G h (fun I hI => ?_)
  have hI_le : I.card ≤ 2 := by
    by_contra hgt
    have h2lt : 2 < I.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
    have hnab : ¬G.Adj a b := hI ha hb hab
    have hnac : ¬G.Adj a c := hI ha hc hac
    have hnbc : ¬G.Adj b c := hI hb hc hbc
    obtain ⟨x, hax, hbx⟩ := exists_common_neighbor_of_tree_le_three h ht hab hnab
    obtain ⟨y, hay, hcy⟩ := exists_common_neighbor_of_tree_le_three h ht hac hnac
    by_cases hxc : G.Adj x c
    · exact no_claw_of_tree_le_three ht hab hac hbc hax.symm hbx.symm hxc hnab hnac hnbc
    · by_cases hyb : G.Adj y b
      · exact no_claw_of_tree_le_three ht hab hac hbc hay.symm hyb hcy.symm hnab hnac hnbc
      · have hxy_ne : x ≠ y := fun heq => hxc (heq ▸ hcy.symm)
        have hxc_ne : x ≠ c := fun heq => hnac (heq ▸ hax)
        have hyb_ne : y ≠ b := fun heq => hnab (heq ▸ hay)
        by_cases hxy : G.Adj x y
        · exact no_p4_of_tree_le_three ht hbx hxy hcy.symm
            (fun h => hyb h.symm) hnbc hxc hyb_ne.symm hbc hxc_ne
        · exact no_p4_of_tree_le_three ht hbx hax.symm hay
            (fun h => hnab h.symm) (fun h => hyb h.symm) hxy hab.symm hyb_ne.symm hxy_ne
  omega

/-! ### 6. Conjecture 199 with a Universal Vertex -/

theorem conjecture199_of_universal_vertex
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (hu : ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  obtain ⟨u, hu⟩ := hu
  have hconn : G.Connected := by
    have : Nonempty α := inferInstance
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ v : α, G.Reachable u v := fun v => by
      by_cases hvu : v = u
      · subst hvu
        exact SimpleGraph.Reachable.refl _
      · exact (hu v hvu).reachable
    exact (hreach a).symm.trans (hreach b)
  refine chvatal_erdos_traceable G hconn (fun I hI => ?_)
  by_cases huI : u ∈ I
  · have hsub : I ⊆ {u} := by
      intro v hv
      rw [Finset.mem_singleton]
      by_contra hvu
      exact hI huI hv (Ne.symm hvu) (hu v hvu)
    have hcard : I.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · have hadj : ∀ x ∈ I, G.Adj u x := fun x hx => hu x (fun hxu => huI (hxu ▸ hx))
    have hstar : I.card + 1 ≤ largestInducedTreeSize G :=
      card_add_one_le_largestInducedTreeSize_of_star u I hadj hI
    omega

end WOW199
