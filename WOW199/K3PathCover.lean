/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3Assembly

/-!
# Universal Good-Endpoint Path Cover Theorem (`k ≤ 3`)

Extends `WOW199.goodEndpoint_hamiltonianPath_of_twoConnected` from `2`-connected graphs to ALL
finite simple graphs `H` (including disconnected graphs and graphs with cut-vertices):

- **`goodEndpoint_pathCover`**: Let `H` be a finite simple graph covered by `A ∪ Q₀ = V(H)` such
  that:
  1. `α(H) ≤ k` for some `k ≤ 3`,
  2. `α(Q₀) ≤ min 2 k`,
  3. no vertex set `X` of size `≤ 2` separates any `q ∈ Q₀ \ X` from `A \ X` in `H`.

  Then `V(H)` partitions into `Ps.length ≤ k` vertex-disjoint paths whose BOTH endpoints all lie
  in `A`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Elementary Clique-Path, Splicing & Component Helpers -/

private lemma isChain_append_adj_pc {α : Type*} {G : SimpleGraph α}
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

private lemma isChain_reverse_symm {α : Type*} {G : SimpleGraph α}
    {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      refine isChain_append_adj_pc (ih hrest) (List.isChain_singleton a) ?_
      intro hne _
      rw [List.getLast_reverse, List.head_cons, List.head_singleton]
      exact hab.symm

private lemma head_ne_getLast_of_nodup_length_ge_two {α : Type*} {L : List α}
    (hL : L ≠ []) (hnd : L.Nodup) (hlen : 2 ≤ L.length) :
    L.head hL ≠ L.getLast hL := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a t =>
    have ht : t ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    rw [List.head_cons, List.getLast_cons ht]
    exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.getLast_mem ht)

/-- Any clique `S` with two distinct vertices `a ≠ b` has a Hamiltonian chain from `a` to `b`. -/
private lemma clique_chain_between {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {S : Finset α} (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain H.Adj ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧ L.head hL = a ∧ L.getLast hL = b := by
  let M : List α := (S \ {a, b}).toList
  let L : List α := a :: (M ++ [b])
  have hMnd : M.Nodup := Finset.nodup_toList _
  have ha_notM : a ∉ M := fun h => by
    have := (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2
    exact this (Finset.mem_insert_self a _)
  have hb_notM : b ∉ M := fun h => by
    have := (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2
    exact this (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hLnd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hMnd, List.nodup_singleton b, ?_⟩⟩
    · intro hmem; rcases List.mem_append.mp hmem with h1 | h2
      · exact ha_notM h1
      · exact hab (List.mem_singleton.mp h2)
    · intro x hx y hy hxy; subst hxy
      exact hb_notM ((List.mem_singleton.mp hy) ▸ hx)
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := by
    intro x
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, M, Finset.mem_toList,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro (rfl | ⟨hxS, _⟩ | rfl) <;> assumption
    · intro hxS
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr hxb)
        · exact Or.inr (Or.inl ⟨hxS, hxa, hxb⟩)
  have hLch : L.IsChain H.Adj := by
    have haux : ∀ (K : List α), K.Nodup → (∀ x ∈ K, x ∈ S) → K.IsChain H.Adj := by
      intro K
      induction K with
      | nil => intro _ _; exact List.isChain_nil
      | cons x t ih =>
        intro hnd hsub
        cases t with
        | nil => exact List.isChain_singleton x
        | cons y s =>
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
          exact List.isChain_cons_cons.mpr
            ⟨hclique x (hsub x List.mem_cons_self) y (hsub y (List.mem_cons_of_mem _ List.mem_cons_self)) hxy,
             ih (List.nodup_cons.mp hnd).2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
    exact haux L hLnd (fun x hx => (hLmem x).mp hx)
  refine ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl, ?_⟩
  simp [L]

/-- Splicing a vertex `v ∉ S` into a clique `S` between two distinct neighbors `x ≠ y ∈ S` while
starting at `a ∈ S` and ending at `b ∈ S` (`a ≠ b`), provided `S = {a, b}` OR `{x, y} ≠ {a, b}`. -/
private lemma clique_chain_splice_vertex {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {S : Finset α} (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v)
    {v : α} (hv_notS : v ∉ S)
    {x y : α} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hvx : H.Adj v x) (hvy : H.Adj v y)
    {a b : α} (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (hroom : S = {a, b} ∨ ({x, y} : Finset α) ≠ {a, b}) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain H.Adj ∧ (∀ z, z ∈ L ↔ z ∈ insert v S) ∧ L.head hL = a ∧ L.getLast hL = b := by
  have hchain_S : ∀ (K : List α), K.Nodup → (∀ z ∈ K, z ∈ S) → K.IsChain H.Adj := by
    intro K
    induction K with
    | nil => intro _ _; exact List.isChain_nil
    | cons u t ih =>
      intro hnd hsub
      cases t with
      | nil => exact List.isChain_singleton u
      | cons w s =>
        have huw : u ≠ w := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        exact List.isChain_cons_cons.mpr
          ⟨hclique u (hsub u List.mem_cons_self) w (hsub w (List.mem_cons_of_mem _ List.mem_cons_self)) huw,
           ih (List.nodup_cons.mp hnd).2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩
  -- Orient `(x, y)` so that `x ≠ b ∧ y ≠ a` (always possible since `a ≠ b` and `x ≠ y`!).
  have horient : ∃ x' y', x' ∈ S ∧ y' ∈ S ∧ x' ≠ y' ∧ H.Adj v x' ∧ H.Adj v y' ∧
      x' ≠ b ∧ y' ≠ a ∧ (S = {a, b} ∨ ¬(x' = a ∧ y' = b)) := by
    by_cases hxb : x = b
    · refine ⟨y, x, hyS, hxS, hxy.symm, hvy, hvx, hxb ▸ hxy.symm, hxb ▸ hab.symm, ?_⟩
      rcases hroom with hS | hne
      · exact Or.inl hS
      · right; rintro ⟨rfl, rfl⟩
        exact hne (by ext z; simp [Finset.mem_insert, Finset.mem_singleton, or_comm])
    · by_cases hya : y = a
      · refine ⟨y, x, hyS, hxS, hxy.symm, hvy, hvx, hya ▸ hab, hya ▸ hxy, ?_⟩
        rcases hroom with hS | hne
        · exact Or.inl hS
        · right; rintro ⟨rfl, rfl⟩; exact hxb rfl
      · refine ⟨x, y, hxS, hyS, hxy, hvx, hvy, hxb, hya, ?_⟩
        rcases hroom with hS | hne
        · exact Or.inl hS
        · right; rintro ⟨rfl, rfl⟩; exact hne rfl
  obtain ⟨x', y', hx'S, hy'S, hxy', hvx', hvy', hx'b, hy'a, hroom'⟩ := horient
  let R : List α := (S \ {a, b, x', y'}).toList
  have hR_nd : R.Nodup := Finset.nodup_toList _
  have hR_prop : ∀ z ∈ R, z ∈ S ∧ z ≠ a ∧ z ≠ b ∧ z ≠ x' ∧ z ≠ y' := by
    intro z hz
    have hm := Finset.mem_sdiff.mp (Finset.mem_toList.mp hz)
    have h2 := hm.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    exact ⟨hm.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  have hR_notv : v ∉ R := fun h => hv_notS (hR_prop v h).1
  by_cases hax : a = x'
  · by_cases hby : b = y'
    · -- `a = x'` and `b = y'`, so `S = {a, b}` and `L = [a, v, b]`!
      have hSeq : S = {a, b} := hroom'.resolve_right (fun h => h ⟨hax.symm, hby.symm⟩)
      have hv_nea : v ≠ a := fun h => hv_notS (h ▸ haS)
      have hv_neb : v ≠ b := fun h => hv_notS (h ▸ hbS)
      refine ⟨[a, v, b], List.cons_ne_nil _ _, by simp [hv_nea.symm, hab, hv_neb],
        by simp [hax ▸ hvx'.symm, hby ▸ hvy'], ?_, rfl, rfl⟩
      intro z; rw [hSeq]; simp [or_comm, or_left_comm]
    · -- `a = x'` and `b ≠ y'`: `L = [a, v] ++ (y' :: R ++ [b])`!
      let L2 : List α := y' :: (R ++ [b])
      have hL2nd : L2.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hR_nd, List.nodup_singleton b, ?_⟩⟩
        · intro hm; rcases List.mem_append.mp hm with h1 | h2
          · exact (hR_prop y' h1).2.2.2.2 rfl
          · exact hby (List.mem_singleton.mp h2).symm
        · intro u hu w hw huw; subst huw; exact (hR_prop u hu).2.2.1 (List.mem_singleton.mp hw)
      have hL2sub : ∀ z ∈ L2, z ∈ S := fun z hz => by
        simp only [L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hzR | rfl
        · exact hy'S
        · exact (hR_prop z hzR).1
        · exact hbS
      have hL2ch : L2.IsChain H.Adj := hchain_S L2 hL2nd hL2sub
      let L : List α := a :: v :: L2
      have hLnd : L.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hL2nd⟩⟩
        · intro hm; simp only [L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact hv_notS (h1 ▸ haS)
          · exact hy'a h2.symm
          · exact (hR_prop a h3).2.1 rfl
          · exact hab h4
        · intro hm; exact hv_notS (hL2sub v hm)
      have hLch : L.IsChain H.Adj :=
        List.isChain_cons_cons.mpr ⟨hax ▸ hvx'.symm, List.isChain_cons_cons.mpr ⟨hvy', hL2ch⟩⟩
      have hLmem : ∀ z, z ∈ L ↔ z ∈ insert v S := by
        intro z
        simp only [L, L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Finset.mem_insert,
          R, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_singleton, not_or]
        constructor
        · rintro (rfl | rfl | rfl | ⟨hzS, _⟩ | rfl)
          · exact Or.inr haS
          · exact Or.inl rfl
          · exact Or.inr hy'S
          · exact Or.inr hzS
          · exact Or.inr hbS
        · rintro (rfl | hzS)
          · exact Or.inr (Or.inl rfl)
          · by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzb : z = b
              · exact Or.inr (Or.inr (Or.inr (Or.inr hzb)))
              · by_cases hzy : z = y'
                · exact Or.inr (Or.inr (Or.inl hzy))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hzS, hza, hzb, hax ▸ hza, hzy⟩)))
      refine ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl, ?_⟩
      simp [L, L2]
  · -- `a ≠ x'`!
    by_cases hby : b = y'
    · -- `a ≠ x'`, `b = y'`: `L = (a :: R ++ [x']) ++ [v, b]`!
      let L1 : List α := a :: (R ++ [x'])
      have hL1ne : L1 ≠ [] := List.cons_ne_nil _ _
      have hL1nd : L1.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hR_nd, List.nodup_singleton x', ?_⟩⟩
        · intro hm; rcases List.mem_append.mp hm with h1 | h2
          · exact (hR_prop a h1).2.1 rfl
          · exact hax (List.mem_singleton.mp h2)
        · intro u hu w hw huw; subst huw; exact (hR_prop u hu).2.2.2.1 (List.mem_singleton.mp hw)
      have hL1sub : ∀ z ∈ L1, z ∈ S := fun z hz => by
        simp only [L1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hzR | rfl
        · exact haS
        · exact (hR_prop z hzR).1
        · exact hx'S
      have hL1ch : L1.IsChain H.Adj := hchain_S L1 hL1nd hL1sub
      let L : List α := L1 ++ [v, b]
      have hLnd : L.Nodup := by
        refine List.nodup_append.mpr ⟨hL1nd, by simp [show v ≠ b from fun h => hv_notS (h ▸ hbS)], ?_⟩
        intro z hz1 w hw2 hzw; subst hzw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
        rcases hw2 with hzv | hzb
        · rw [hzv] at hz1; exact hv_notS (hL1sub v hz1)
        · rw [hzb] at hz1
          simp only [L1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz1
          rcases hz1 with h1 | h2 | h3
          · exact hab h1.symm
          · exact (hR_prop b h2).2.2.1 rfl
          · exact hx'b h3.symm
      have hLch : L.IsChain H.Adj := by
        refine isChain_append_adj_pc hL1ch (by simp [hby ▸ hvy']) ?_
        intro _ _
        have hl : L1.getLast hL1ne = x' := by simp [L1]
        rw [hl, List.head_cons]; exact hvx'.symm
      have hLmem : ∀ z, z ∈ L ↔ z ∈ insert v S := by
        intro z
        simp only [L, L1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
          R, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_singleton, not_or]
        constructor
        · rintro ((rfl | ⟨hzS, _⟩ | rfl) | (rfl | rfl))
          · exact Or.inr haS
          · exact Or.inr hzS
          · exact Or.inr hx'S
          · exact Or.inl rfl
          · exact Or.inr hbS
        · rintro (rfl | hzS)
          · exact Or.inr (Or.inl rfl)
          · by_cases hza : z = a
            · exact Or.inl (Or.inl hza)
            · by_cases hzb : z = b
              · exact Or.inr (Or.inr hzb)
              · by_cases hzx : z = x'
                · exact Or.inl (Or.inr (Or.inr hzx))
                · exact Or.inl (Or.inr (Or.inl ⟨hzS, hza, hzb, hzx, hby ▸ hzb⟩))
      refine ⟨L, List.append_ne_nil_of_left_ne_nil hL1ne _, hLnd, hLch, hLmem, ?_, ?_⟩
      · simp [L, L1]
      · simp [L]
    · -- `a ≠ x'` and `b ≠ y'`: `L = [a, x', v] ++ (y' :: R ++ [b])`!
      let L2 : List α := y' :: (R ++ [b])
      have hL2nd : L2.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hR_nd, List.nodup_singleton b, ?_⟩⟩
        · intro hm; rcases List.mem_append.mp hm with h1 | h2
          · exact (hR_prop y' h1).2.2.2.2 rfl
          · exact hby (List.mem_singleton.mp h2).symm
        · intro u hu w hw huw; subst huw; exact (hR_prop u hu).2.2.1 (List.mem_singleton.mp hw)
      have hL2sub : ∀ z ∈ L2, z ∈ S := fun z hz => by
        simp only [L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hzR | rfl
        · exact hy'S
        · exact (hR_prop z hzR).1
        · exact hbS
      have hL2ch : L2.IsChain H.Adj := hchain_S L2 hL2nd hL2sub
      let L : List α := a :: x' :: v :: L2
      have hLnd : L.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hL2nd⟩⟩⟩
        · intro hm; simp only [L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h2 | h3 | h4 | h5
          · exact hax h1
          · exact hv_notS (h2 ▸ haS)
          · exact hy'a h3.symm
          · exact (hR_prop a h4).2.1 rfl
          · exact hab h5
        · intro hm; simp only [L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h2 | h3 | h4
          · exact hv_notS (h1 ▸ hx'S)
          · exact hxy' h2
          · exact (hR_prop x' h3).2.2.2.1 rfl
          · exact hx'b h4
        · intro hm; exact hv_notS (hL2sub v hm)
      have hLch : L.IsChain H.Adj :=
        List.isChain_cons_cons.mpr ⟨hclique a haS x' hx'S hax,
          List.isChain_cons_cons.mpr ⟨hvx'.symm, List.isChain_cons_cons.mpr ⟨hvy', hL2ch⟩⟩⟩
      have hLmem : ∀ z, z ∈ L ↔ z ∈ insert v S := by
        intro z
        simp only [L, L2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Finset.mem_insert,
          R, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_singleton, not_or]
        constructor
        · rintro (rfl | rfl | rfl | rfl | ⟨hzS, _⟩ | rfl)
          · exact Or.inr haS
          · exact Or.inr hx'S
          · exact Or.inl rfl
          · exact Or.inr hy'S
          · exact Or.inr hzS
          · exact Or.inr hbS
        · rintro (rfl | hzS)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzx : z = x'
              · exact Or.inr (Or.inl hzx)
              · by_cases hzy : z = y'
                · exact Or.inr (Or.inr (Or.inr (Or.inl hzy)))
                · by_cases hzb : z = b
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hzb))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hzS, hza, hzb, hzx, hzy⟩))))
      refine ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl, ?_⟩
      simp [L, L2]

/-- If `U ⊆ Finset.univ.erase v` has no edges to `Finset.univ \ insert v U` in `H` (e.g., `U` is
a union of connected components of `H - v`), and `U ⊈ A`, then `2 ≤ (U ∩ A).card`. -/
private lemma cutComp_two_good {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩)
    {v : α} {U : Finset α} (hv_notU : v ∉ U)
    (hnoEdge : ∀ u ∈ U, ∀ w : α, H.Adj u w → w = v ∨ w ∈ U)
    {q : α} (hqU : q ∈ U) (hq_notA : q ∉ A) :
    2 ≤ (U ∩ A).card := by
  by_contra hlt
  have hle1 : (U ∩ A).card ≤ 1 := by omega
  let X : Finset α := insert v (U ∩ A)
  have hXle2 : X.card ≤ 2 := by
    have : X.card ≤ (U ∩ A).card + 1 := Finset.card_insert_le v (U ∩ A)
    omega
  have hqQ : q ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ q)).resolve_left hq_notA
  have hq_notX : q ∉ X := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
    · exact hv_notU hqU
    · exact hq_notA (Finset.mem_inter.mp h2).2
  obtain ⟨a, haA, ha_notX, ⟨p⟩⟩ := hnoSep X hXle2 q hqQ hq_notX
  have hstay : ∀ {x y : ↥((X : Set α)ᶜ)} (w : (H.induce ((X : Set α)ᶜ)).Walk x y),
      x.1 ∈ U → y.1 ∈ U := by
    intro x y w
    induction w with
    | nil => intro hx; exact hx
    | @cons x₁ y₁ z₁ hxy _ ih =>
      intro hxU
      rcases hnoEdge x₁.1 hxU y₁.1 hxy with hy_v | hyU
      · exact (y₁.2 (hy_v ▸ Finset.mem_insert_self v _)).elim
      · exact ih hyU
  have haU : a ∈ U := hstay p hqU
  exact ha_notX (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨haU, haA⟩))

/-- Any nonempty clique `C` isolated behind a cut-vertex `v` (`v ∉ C`, no edges out of `insert v C`)
admits:
1. a Hamiltonian chain `P` with BOTH endpoints in `A`, and
2. given any `x ∈ C` adjacent to `v`, a Hamiltonian chain `Q` with `Q.head = x` and `Q.getLast ∈ A`. -/
private lemma clique_cutComp_covers {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩)
    {v : α} {C : Finset α} (hCne : C.Nonempty) (hv_notC : v ∉ C)
    (hnoEdge : ∀ u ∈ C, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C)
    (hclique : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → H.Adj u w) :
    (∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain H.Adj ∧ (∀ z, z ∈ P ↔ z ∈ C) ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) ∧
    (∀ x ∈ C, ∃ (Q : List α) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain H.Adj ∧ (∀ z, z ∈ Q ↔ z ∈ C) ∧ Q.head hQ = x ∧ Q.getLast hQ ∈ A) := by
  have hgood2_of_ge2 : 2 ≤ C.card → 2 ≤ (C ∩ A).card := by
    intro hC2
    by_cases hsub : C ⊆ A
    · rw [Finset.inter_eq_left.mpr hsub]; exact hC2
    · obtain ⟨q, hqC, hq_notA⟩ := Finset.not_subset.mp hsub
      exact cutComp_two_good hpart hnoSep hv_notC hnoEdge hqC hq_notA
  by_cases hC1 : C.card = 1
  · obtain ⟨u, hCeq⟩ := Finset.card_eq_one.mp hC1
    have huC : u ∈ C := hCeq ▸ Finset.mem_singleton_self u
    have huA : u ∈ A := by
      by_contra hnot
      have h2 := cutComp_two_good hpart hnoSep hv_notC hnoEdge huC hnot
      have hle : (C ∩ A).card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
      omega
    refine ⟨⟨[u], List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u,
      fun z => by rw [hCeq]; simp, huA, huA⟩, fun x hx => ?_⟩
    have hxu : x = u := Finset.mem_singleton.mp (hCeq ▸ hx)
    subst hxu
    exact ⟨[x], List.cons_ne_nil _ _, List.nodup_singleton x, List.isChain_singleton x,
      fun z => by rw [hCeq]; simp, rfl, huA⟩
  · have hC2 : 2 ≤ C.card := by have := Finset.card_pos.mpr hCne; omega
    have hCA2 : 2 ≤ (C ∩ A).card := hgood2_of_ge2 hC2
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (C ∩ A).card)
    obtain ⟨P, hP, hPnd, hPch, hPmem, hPh, hPl⟩ :=
      clique_chain_between hclique (Finset.mem_inter.mp ha₁).1 (Finset.mem_inter.mp ha₂).1 ha12
    refine ⟨⟨P, hP, hPnd, hPch, hPmem, hPh ▸ (Finset.mem_inter.mp ha₁).2, hPl ▸ (Finset.mem_inter.mp ha₂).2⟩,
      fun x hx => ?_⟩
    obtain ⟨b, hb, hbx⟩ := Finset.exists_mem_ne (by omega : 1 < (C ∩ A).card) x
    obtain ⟨Q, hQ, hQnd, hQch, hQmem, hQh, hQl⟩ :=
      clique_chain_between hclique hx (Finset.mem_inter.mp hb).1 hbx.symm
    exact ⟨Q, hQ, hQnd, hQch, hQmem, hQh, hQl ▸ (Finset.mem_inter.mp hb).2⟩

/-- Clique component `C₂` of `H - v` combined with `v` itself admits a SINGLE Hamiltonian chain of
`insert v C₂` with BOTH endpoints in `A`, whenever `v ∈ A` OR `v` has `≥ 2` neighbors in `C₂`! -/
private lemma clique_cutComp_with_vertex_path {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩)
    {v : α} {C₂ : Finset α} (hC2ne : C₂.Nonempty) (hv_notC2 : v ∉ C₂)
    (hnoEdge : ∀ u ∈ C₂, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C₂)
    (hclique : ∀ u ∈ C₂, ∀ w ∈ C₂, u ≠ w → H.Adj u w)
    (hvx_ex : ∃ x ∈ C₂, H.Adj v x)
    (hv_ok : v ∈ A ∨ open scoped Classical in 2 ≤ (C₂.filter (H.Adj v)).card) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain H.Adj ∧ (∀ z, z ∈ L ↔ z ∈ insert v C₂) ∧ L.head hL ∈ A ∧ L.getLast hL ∈ A := by
  classical
  rcases hv_ok with hvA | hdeg2
  · obtain ⟨x, hxC2, hvx⟩ := hvx_ex
    obtain ⟨_, hQex⟩ := clique_cutComp_covers hpart hnoSep hC2ne hv_notC2 hnoEdge hclique
    obtain ⟨Q, hQne, hQnd, hQch, hQmem, hQh, hQl⟩ := hQex x hxC2
    refine ⟨v :: Q, List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨fun hm => hv_notC2 ((hQmem v).mp hm), hQnd⟩,
      ?_, fun z => by simp [hQmem z], hvA, by rwa [List.getLast_cons hQne]⟩
    refine isChain_append_adj_pc (List.isChain_singleton v) hQch ?_
    intro _ _; rw [List.getLast_singleton, hQh]; exact hvx
  · have hC2_ge2 : 2 ≤ C₂.card := by
      have := Finset.card_le_card (Finset.filter_subset (H.Adj v) C₂); omega
    have hCA2 : 2 ≤ (C₂ ∩ A).card := by
      by_cases hsub : C₂ ⊆ A
      · rw [Finset.inter_eq_left.mpr hsub]; exact hC2_ge2
      · obtain ⟨q, hqC, hq_notA⟩ := Finset.not_subset.mp hsub
        exact cutComp_two_good hpart hnoSep hv_notC2 hnoEdge hqC hq_notA
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (C₂.filter (H.Adj v)).card)
    have hxC : x ∈ C₂ := (Finset.mem_filter.mp hx).1
    have hyC : y ∈ C₂ := (Finset.mem_filter.mp hy).1
    have hvx : H.Adj v x := (Finset.mem_filter.mp hx).2
    have hvy : H.Adj v y := (Finset.mem_filter.mp hy).2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (C₂ ∩ A).card)
    have haC : a ∈ C₂ := (Finset.mem_inter.mp ha).1
    have haA : a ∈ A := (Finset.mem_inter.mp ha).2
    have hbC : b ∈ C₂ := (Finset.mem_inter.mp hb).1
    have hbA : b ∈ A := (Finset.mem_inter.mp hb).2
    -- Show we can find `(a', b')` in `C₂ ∩ A` and `(x', y')` in `N_{C₂}(v)` with `C₂ = {a', b'} ∨ {x', y'} ≠ {a', b'}`!
    by_cases hpair : C₂ = {a, b} ∨ ({x, y} : Finset α) ≠ {a, b}
    · obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
        clique_chain_splice_vertex hclique hv_notC2 hxC hyC hxy hvx hvy haC hbC hab hpair
      exact ⟨L, hL, hLnd, hLch, hLmem, hLh ▸ haA, hLl ▸ hbA⟩
    · push Not at hpair
      have hne_pair : C₂ ≠ {a, b} := hpair.1
      have hxy_eq : ({x, y} : Finset α) = {a, b} := hpair.2
      have hsub_ab : ({a, b} : Finset α) ⊆ C₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hrem_ne : (C₂ \ {a, b}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        exact hne_pair (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hsub_ab)
      obtain ⟨w, hw⟩ := hrem_ne
      have hwC : w ∈ C₂ := (Finset.mem_sdiff.mp hw).1
      have hw_notab : w ∉ ({a, b} : Finset α) := (Finset.mem_sdiff.mp hw).2
      have hwa : w ≠ a := fun h => hw_notab (by rw [h]; exact Finset.mem_insert_self a {b})
      have hwb : w ≠ b := fun h => hw_notab (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      -- Either `∃ w' ∈ C₂ \ {a, b}` with `w' ∈ A` (replace `b` by `w'`), OR `∃ w' ∈ C₂ \ {a, b}` with `v ~ w'`
      -- (replace `y` by `w'`), OR `X = {a, b}` isolates `w ∈ Q₀` from `A \ X`!
      by_cases hexA : ∃ w' ∈ C₂ \ {a, b}, w' ∈ A
      · obtain ⟨w', hw', hw'A⟩ := hexA
        have hw'C : w' ∈ C₂ := (Finset.mem_sdiff.mp hw').1
        have hw'not := (Finset.mem_sdiff.mp hw').2
        have hw'a : a ≠ w' := fun h => hw'not (h ▸ Finset.mem_insert_self a _)
        have hdiff : ({x, y} : Finset α) ≠ {a, w'} := by
          rw [hxy_eq]; intro heq
          have : w' ∈ ({a, b} : Finset α) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w')
          exact hw'not this
        obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
          clique_chain_splice_vertex hclique hv_notC2 hxC hyC hxy hvx hvy haC hw'C hw'a (Or.inr hdiff)
        exact ⟨L, hL, hLnd, hLch, hLmem, hLh ▸ haA, hLl ▸ hw'A⟩
      · by_cases hexV : ∃ w' ∈ C₂ \ {a, b}, H.Adj v w'
        · obtain ⟨w', hw', hvw'⟩ := hexV
          have hw'C : w' ∈ C₂ := (Finset.mem_sdiff.mp hw').1
          have hw'not := (Finset.mem_sdiff.mp hw').2
          have hxw' : x ≠ w' := fun h => hw'not (h ▸ hxy_eq ▸ Finset.mem_insert_self x _)
          have hdiff : ({x, w'} : Finset α) ≠ {a, b} := fun heq =>
            hw'not (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w'))
          obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
            clique_chain_splice_vertex hclique hv_notC2 hxC hw'C hxw' hvx hvw' haC hbC hab (Or.inr hdiff)
          exact ⟨L, hL, hLnd, hLch, hLmem, hLh ▸ haA, hLl ▸ hbA⟩
        · exfalso
          push Not at hexA hexV
          have hw_notA : w ∉ A := hexA w hw
          have hwQ : w ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ w)).resolve_left hw_notA
          let X : Finset α := {a, b}
          have hX2 : X.card ≤ 2 := by rw [Finset.card_pair hab]
          obtain ⟨a', ha'A, ha'_notX, ⟨p⟩⟩ := hnoSep X hX2 w hwQ hw_notab
          have hstay : ∀ {u₁ u₂ : ↥((X : Set α)ᶜ)} (q : (H.induce ((X : Set α)ᶜ)).Walk u₁ u₂),
              u₁.1 ∈ C₂ \ {a, b} → u₂.1 ∈ C₂ \ {a, b} := by
            intro u₁ u₂ q
            induction q with
            | nil => intro h1; exact h1
            | @cons p₁ p₂ p₃ h12 _ ih =>
              intro hp1
              rcases hnoEdge p₁.1 (Finset.mem_sdiff.mp hp1).1 p₂.1 h12 with hp2v | hp2C
              · exact (hexV p₁.1 hp1 (hp2v ▸ h12.symm)).elim
              · exact ih (Finset.mem_sdiff.mpr ⟨hp2C, by simpa [X] using p₂.2⟩)
          exact hexA a' (hstay p hw) ha'A

/-! ### Section 2: Connected Graph Decomposition (`k ≤ 3`) -/

/-- Exact independence number of a finset `S` in `H` (the maximum cardinality of an independent
subset of `S`). -/
private noncomputable def finsetAlpha {α : Type*} [DecidableEq α]
    (H : SimpleGraph α) (S : Finset α) : ℕ :=
  open scoped Classical in
  (S.powerset.filter (fun I : Finset α => H.IsIndepSet (I : Set α))).sup Finset.card

private lemma card_le_finsetAlpha {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} {S I : Finset α} (hIS : I ⊆ S) (hIind : H.IsIndepSet (I : Set α)) :
    I.card ≤ finsetAlpha H S := by
  unfold finsetAlpha
  open scoped Classical in
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIS, hIind⟩)

private lemma exists_indepSet_card_eq_finsetAlpha {α : Type*} [DecidableEq α]
    (H : SimpleGraph α) (S : Finset α) :
    ∃ I ⊆ S, H.IsIndepSet (I : Set α) ∧ I.card = finsetAlpha H S := by
  classical
  let F := S.powerset.filter (fun I : Finset α => H.IsIndepSet (I : Set α))
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), by simp⟩⟩
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
  have hIeq : I.card = F.sup Finset.card := by
    apply le_antisymm
    · exact Finset.le_sup hIF
    · exact Finset.sup_le (fun J hJ => hImax J hJ)
  exact ⟨I, Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1, (Finset.mem_filter.mp hIF).2, hIeq⟩

private lemma finsetAlpha_pos_of_nonempty {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} {S : Finset α} (hSne : S.Nonempty) :
    1 ≤ finsetAlpha H S := by
  obtain ⟨u, hu⟩ := hSne
  have hle := card_le_finsetAlpha (H := H) (S := S) (I := {u})
    (Finset.singleton_subset_iff.mpr hu) (by simp)
  simpa using hle

private lemma isClique_of_finsetAlpha_le_one {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} {S : Finset α} (h1 : finsetAlpha H S ≤ 1) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v := by
  intro u hu v hv huv
  by_contra hnadj
  have hind : H.IsIndepSet (({u, v} : Finset α) : Set α) := by
    intro x hx y hy hne hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact hnadj hxy
    · exact hnadj hxy.symm
    · exact hne rfl
  have hsub : ({u, v} : Finset α) ⊆ S := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := card_le_finsetAlpha hsub hind
  rw [Finset.card_pair huv] at hle; omega

private lemma finsetAlpha_add_le_of_noEdge {α : Type*} [DecidableEq α]
    {H : SimpleGraph α} {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂)
    (hnoEdge : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬H.Adj u v) :
    finsetAlpha H S₁ + finsetAlpha H S₂ ≤ finsetAlpha H (S₁ ∪ S₂) := by
  obtain ⟨I₁, hI₁S, hI₁ind, hI₁c⟩ := exists_indepSet_card_eq_finsetAlpha H S₁
  obtain ⟨I₂, hI₂S, hI₂ind, hI₂c⟩ := exists_indepSet_card_eq_finsetAlpha H S₂
  have hI12_disj : Disjoint I₁ I₂ := hdisj.mono hI₁S hI₂S
  have hI12_ind : H.IsIndepSet ((I₁ ∪ I₂ : Finset α) : Set α) := by
    intro x hx y hy hne hxy
    simp only [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · exact hI₁ind hx1 hy1 hne hxy
    · exact hnoEdge x (hI₁S hx1) y (hI₂S hy2) hxy
    · exact hnoEdge y (hI₁S hy1) x (hI₂S hx2) hxy.symm
    · exact hI₂ind hx2 hy2 hne hxy
  have hle := card_le_finsetAlpha (Finset.union_subset_union hI₁S hI₂S) hI12_ind
  rw [Finset.card_union_of_disjoint hI12_disj, hI₁c, hI₂c] at hle
  exact hle

/-- Extracting connected components of `H.induce S` when `H.induce S` is disconnected: returns a
nonempty proper subset `D ⊂ S` that is a single connected component of `H.induce S`, with zero
edges to `S \ D`. -/
private lemma exists_component_split_of_not_connected {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} {S : Finset α} (hSne : S.Nonempty)
    (hnot : ¬(H.induce (S : Set α)).Connected) :
    ∃ D : Finset α, D.Nonempty ∧ (S \ D).Nonempty ∧ D ⊆ S ∧
      (H.induce (D : Set α)).Connected ∧
      (∀ u ∈ D, ∀ w ∈ S \ D, ¬H.Adj u w) := by
  classical
  obtain ⟨v₀, hv₀S⟩ := hSne
  let D : Finset α := S.filter (fun u => ∃ hu : u ∈ S,
    (H.induce (S : Set α)).Reachable ⟨v₀, hv₀S⟩ ⟨u, hu⟩)
  have hDsub : D ⊆ S := Finset.filter_subset _ _
  have hv₀D : v₀ ∈ D := Finset.mem_filter.mpr ⟨hv₀S, hv₀S, SimpleGraph.Reachable.refl _⟩
  have hDne : D.Nonempty := ⟨v₀, hv₀D⟩
  have hrem_ne : (S \ D).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    apply hnot
    have : Nonempty ↥(S : Set α) := ⟨⟨v₀, hv₀S⟩⟩
    refine ⟨fun u v => ?_⟩
    have huD : u.1 ∈ D := hemp u.2
    have hvD : v.1 ∈ D := hemp v.2
    exact (Finset.mem_filter.mp huD).2.2.symm.trans (Finset.mem_filter.mp hvD).2.2
  have hnoEdge : ∀ u ∈ D, ∀ w ∈ S \ D, ¬H.Adj u w := by
    intro u huD w hw hadj
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwNotD := (Finset.mem_sdiff.mp hw).2
    obtain ⟨huS, hr⟩ := (Finset.mem_filter.mp huD).2
    have hstep : (H.induce (S : Set α)).Adj ⟨u, huS⟩ ⟨w, hwS⟩ := hadj
    exact hwNotD (Finset.mem_filter.mpr ⟨hwS, hwS, hr.trans hstep.reachable⟩)
  have hDconn : (H.induce (D : Set α)).Connected := by
    have : Nonempty ↥(D : Set α) := ⟨⟨v₀, hv₀D⟩⟩
    have hreach : ∀ u : ↥(D : Set α), (H.induce (D : Set α)).Reachable ⟨v₀, hv₀D⟩ u := by
      intro u
      obtain ⟨huS, ⟨p⟩⟩ := (Finset.mem_filter.mp u.2).2
      have hlift : ∀ {x y : ↥(S : Set α)} (q : (H.induce (S : Set α)).Walk x y)
          (hxD : x.1 ∈ D),
          ∃ hyD : y.1 ∈ D, (H.induce (D : Set α)).Reachable ⟨x.1, hxD⟩ ⟨y.1, hyD⟩ := by
        intro x y q
        induction q with
        | nil => intro hxD; exact ⟨hxD, SimpleGraph.Reachable.refl _⟩
        | @cons x₁ y₁ z₁ hxy _ ih =>
          intro hx₁D
          have hy₁D : y₁.1 ∈ D := by
            by_contra hnotD
            exact hnoEdge x₁.1 hx₁D y₁.1 (Finset.mem_sdiff.mpr ⟨y₁.2, hnotD⟩) hxy
          obtain ⟨hz₁D, hr'⟩ := ih hy₁D
          have hstep : (H.induce (D : Set α)).Adj ⟨x₁.1, hx₁D⟩ ⟨y₁.1, hy₁D⟩ := hxy
          exact ⟨hz₁D, hstep.reachable.trans hr'⟩
      obtain ⟨_, hr⟩ := hlift p hv₀D
      exact hr
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  exact ⟨D, hDne, hrem_ne, hDsub, hDconn, hnoEdge⟩

/-- Connected case of `goodEndpoint_pathCover`: covers any connected finite simple graph `H` with
`α(H) ≤ k ≤ 3`, `α(Q₀) ≤ min 2 k`, and `hnoSep` by at most `k` vertex-disjoint paths whose both
endpoints lie in `A`. -/
private theorem goodEndpoint_pathCover_connected
    {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hconn : H.Connected)
    {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    {k : ℕ} (hk3 : k ≤ 3)
    (hαH : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ k)
    (hαQ : ∀ I : Finset α, I ⊆ Q₀ → H.IsIndepSet (I : Set α) → I.card ≤ min 2 k)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩) :
    ∃ Ps : List (List α),
      Ps.length ≤ k ∧
      Ps.flatten.Nodup ∧
      (∀ v : α, v ∈ Ps.flatten) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
  classical
  obtain ⟨v_init⟩ := hconn.nonempty
  have hk1 : 1 ≤ k := by
    have := hαH {v_init} (by simp); simpa using this
  -- Base case `|α| ≤ 2`: `hnoSep` forces `A = Finset.univ`, so a single path covers `H`!
  by_cases hcard2 : Fintype.card α ≤ 2
  · have hallA : ∀ u : α, u ∈ A := by
      intro u
      by_contra hu_notA
      have huQ : u ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ u)).resolve_left hu_notA
      let X : Finset α := Finset.univ.erase u
      have hX2 : X.card ≤ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
      obtain ⟨a, _, ha_notX, _⟩ := hnoSep X hX2 u huQ (Finset.notMem_erase u _)
      have hau : a = u := by
        by_contra hne; exact ha_notX (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
      exact hu_notA (hau ▸ ‹a ∈ A›)
    by_cases hcard1 : Fintype.card α = 1
    · refine ⟨[[v_init]], by simp; omega, by simp, fun v => ?_, fun P hP => ?_⟩
      · have hv_eq : v = v_init := Fintype.card_le_one_iff.mp (by omega) v v_init
        simp [hv_eq]
      · rw [List.mem_singleton.mp hP]
        exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _, hallA v_init, hallA v_init⟩
    · have hcardEq2 : Fintype.card α = 2 := by have := Fintype.card_pos_iff.mpr hconn.nonempty; omega
      obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset α).card = 2 by simpa using hcardEq2)
      have huv_adj : H.Adj u v := by
        obtain ⟨p⟩ := hconn u v
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ w _ huw _ =>
          have hwu : w = v := by
            have hm : w ∈ ({u, v} : Finset α) := huniv ▸ Finset.mem_univ w
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm.resolve_left huw.ne.symm
          exact hwu ▸ huw
      refine ⟨[[u, v]], by simp; omega, by simp [huv], fun z => ?_, fun P hP => ?_⟩
      · have hm : z ∈ ({u, v} : Finset α) := huniv ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        simp [hm]
      · rw [List.mem_singleton.mp hP]
        exact ⟨List.cons_ne_nil _ _, by simp [huv_adj], hallA u, hallA v⟩
  -- Now `3 ≤ Fintype.card α`!
  have hcard3 : 3 ≤ Fintype.card α := by omega
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Case 1: `2 ≤ vertexConnectivity H` → `goodEndpoint_hamiltonianPath_of_twoConnected` gives 1 path!
  by_cases h2conn : 2 ≤ vertexConnectivity H
  · obtain ⟨L, hL, hLnd, hLch, hLcov, hLh, hLl⟩ :=
      goodEndpoint_hamiltonianPath_of_twoConnected H h2conn hpart
        (fun I hI => by have := hαH I hI; omega)
        (fun I hIQ hI => by have := hαQ I hIQ hI; omega) hnoSep
    refine ⟨[L], by simp; omega, by simpa using hLnd, by simpa using hLcov, fun P hP => ?_⟩
    rw [List.mem_singleton.mp hP]; exact ⟨hL, hLch, hLh, hLl⟩
  -- Case 2: `H` has a cut-vertex `v`!
  have hcut : ∃ v : α, ¬(H.induce ((({v} : Finset α) : Set α)ᶜ)).Connected := by
    by_contra hnone
    push Not at hnone
    apply h2conn
    refine card_le_vertexConnectivity_of_forall_connected (by omega) ?_
    intro S hSlt
    have hSle1 : S.card ≤ 1 := by omega
    by_cases hS0 : S.card = 0
    · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSemp
      have : Nonempty ↥(((∅ : Finset α) : Set α)ᶜ) := ⟨⟨v_init, by simp⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := hconn x.1 y.1
      have hlift : ∀ {a b : α} (q : H.Walk a b),
          (H.induce (((∅ : Finset α) : Set α)ᶜ)).Reachable ⟨a, by simp⟩ ⟨b, by simp⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ b₁ c₁ hab _ ih =>
          have hstep : (H.induce (((∅ : Finset α) : Set α)ᶜ)).Adj ⟨a₁, by simp⟩ ⟨b₁, by simp⟩ := hab
          exact hstep.reachable.trans ih
      exact hlift p
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      exact hnone v
  obtain ⟨v, hv_cut⟩ := hcut
  -- Split `Finset.univ.erase v` into a connected component `C_a` and its nonempty complement `Rem`!
  have hv_cut' : ¬(H.induce ((Finset.univ.erase v : Finset α) : Set α)).Connected := by
    have heq : ((Finset.univ.erase v : Finset α) : Set α) = (({v} : Finset α) : Set α)ᶜ := by
      ext u; simp
    rwa [heq]
  have herase_ne : (Finset.univ.erase v).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  obtain ⟨C_a, hCane, hRemne, hCaSub, hCaConn, hCaNoEdge⟩ :=
    exists_component_split_of_not_connected herase_ne hv_cut'
  let Rem : Finset α := (Finset.univ.erase v) \ C_a
  have hCa_notv : v ∉ C_a := fun h => (Finset.mem_erase.mp (hCaSub h)).1 rfl
  have hRem_notv : v ∉ Rem := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hCaRem_disj : Disjoint C_a Rem := Finset.disjoint_sdiff
  have hCaRem_part : C_a ∪ Rem = Finset.univ.erase v := Finset.union_sdiff_of_subset hCaSub
  have hCa_out : ∀ u ∈ C_a, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C_a := by
    intro u hu w hadj
    by_cases hwv : w = v
    · exact Or.inl hwv
    · by_cases hwC : w ∈ C_a
      · exact Or.inr hwC
      · exact (hCaNoEdge u hu w (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, hwC⟩) hadj).elim
  have hRem_out : ∀ u ∈ Rem, ∀ w : α, H.Adj u w → w = v ∨ w ∈ Rem := by
    intro u hu w hadj
    by_cases hwv : w = v
    · exact Or.inl hwv
    · by_cases hwC : w ∈ C_a
      · exact (hCaNoEdge w hwC u hu hadj.symm).elim
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, hwC⟩)
  -- Helper: any union of components `U` (nonempty, `v₀ ∉ U`, `U` closed under edges except `v₀`) has a neighbor of `v₀`.
  have hex_adj_v : ∀ (v₀ : α) (U : Finset α), U.Nonempty → v₀ ∉ U →
      (∀ u ∈ U, ∀ w : α, H.Adj u w → w = v₀ ∨ w ∈ U) → ∃ x ∈ U, H.Adj v₀ x := by
    intro v₀ U hUne hvNotU hUout
    obtain ⟨u₀, hu₀⟩ := hUne
    obtain ⟨p⟩ := hconn u₀ v₀
    have haux : ∀ {a b : α} (q : H.Walk a b), a ∈ U → b = v₀ → ∃ x ∈ U, H.Adj v₀ x := by
      intro a b q
      induction q with
      | nil => intro ha hv; exact (hvNotU (hv ▸ ha)).elim
      | @cons a₁ b₁ c₁ hab _ ih =>
        intro ha₁ hcv
        rcases hUout a₁ ha₁ b₁ hab with hb_v | hb₁
        · exact ⟨a₁, ha₁, hb_v ▸ hab.symm⟩
        · exact ih hb₁ hcv
    exact haux p hu₀ rfl
  -- Bound `α(C_a) + α(Rem) ≤ α(univ) ≤ k ≤ 3`!
  have hα_sum : finsetAlpha H C_a + finsetAlpha H Rem ≤ k := by
    have h1 := finsetAlpha_add_le_of_noEdge hCaRem_disj hCaNoEdge
    obtain ⟨I, _, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H (C_a ∪ Rem)
    have h2 := hαH I hIind; omega
  have hαCa_pos : 1 ≤ finsetAlpha H C_a := finsetAlpha_pos_of_nonempty hCane
  have hαRem_pos : 1 ≤ finsetAlpha H Rem := finsetAlpha_pos_of_nonempty hRemne
  -- Helper: handle 2-clique partition (`C_1, C_2` disjoint cliques partitioning `univ.erase v`, no edges between them)!
  have htwo_cliques : ∀ (C₁ C₂ : Finset α),
      C₁.Nonempty → C₂.Nonempty → v ∉ C₁ → v ∉ C₂ → Disjoint C₁ C₂ →
      C₁ ∪ C₂ = Finset.univ.erase v →
      (∀ u ∈ C₁, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C₁) →
      (∀ u ∈ C₂, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C₂) →
      (∀ u ∈ C₁, ∀ w ∈ C₁, u ≠ w → H.Adj u w) →
      (∀ u ∈ C₂, ∀ w ∈ C₂, u ≠ w → H.Adj u w) →
      ∃ Ps : List (List α),
        Ps.length ≤ k ∧ Ps.flatten.Nodup ∧ (∀ z : α, z ∈ Ps.flatten) ∧
        (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
    intro C₁ C₂ h1ne h2ne hv1 hv2 h12dj h12part h1out h2out h1cl h2cl
    obtain ⟨x₁, hx₁, hvx₁⟩ := hex_adj_v v C₁ h1ne hv1 h1out
    obtain ⟨x₂, hx₂, hvx₂⟩ := hex_adj_v v C₂ h2ne hv2 h2out
    obtain ⟨⟨P₁, hP1, hP1nd, hP1ch, hP1mem, hP1h, hP1l⟩, hQ1ex⟩ :=
      clique_cutComp_covers hpart hnoSep h1ne hv1 h1out h1cl
    obtain ⟨⟨P₂, hP2, hP2nd, hP2ch, hP2mem, hP2h, hP2l⟩, hQ2ex⟩ :=
      clique_cutComp_covers hpart hnoSep h2ne hv2 h2out h2cl
    obtain ⟨Q₁, hQ1, hQ1nd, hQ1ch, hQ1mem, hQ1h, hQ1l⟩ := hQ1ex x₁ hx₁
    obtain ⟨Q₂, hQ2, hQ2nd, hQ2ch, hQ2mem, hQ2h, hQ2l⟩ := hQ2ex x₂ hx₂
    -- Bridge `Q₁.reverse ++ [v] ++ Q₂` — ONE SINGLE HAMILTONIAN PATH OF ALL OF `H` WITH BOTH ENDS IN `A`!!
    let L : List α := Q₁.reverse ++ (v :: Q₂)
    have hQ1rev_ne : Q₁.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQ1
    have hLnd : L.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hQ1nd,
        List.nodup_cons.mpr ⟨fun hm => hv2 ((hQ2mem v).mp hm), hQ2nd⟩, fun a ha b hb hab => ?_⟩
      subst hab
      have ha1 : a ∈ C₁ := (hQ1mem a).mp (List.mem_reverse.mp ha)
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hv1 ha1
      · exact Finset.disjoint_left.mp h12dj ha1 ((hQ2mem a).mp hb2)
    have hLch : L.IsChain H.Adj := by
      have hvQ2 : (v :: Q₂).IsChain H.Adj := by
        refine isChain_append_adj_pc (List.isChain_singleton v) hQ2ch ?_
        intro _ _; rw [List.getLast_singleton, hQ2h]; exact hvx₂
      refine isChain_append_adj_pc (isChain_reverse_symm hQ1ch) hvQ2 ?_
      intro _ _
      rw [List.getLast_reverse, hQ1h, List.head_cons]; exact hvx₁.symm
    have hLcov : ∀ z : α, z ∈ L := by
      intro z
      by_cases hzv : z = v
      · subst hzv; simp [L]
      · have hzU : z ∈ C₁ ∪ C₂ := h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩
        rcases Finset.mem_union.mp hzU with hz1 | hz2
        · exact List.mem_append_left _ (List.mem_reverse.mpr ((hQ1mem z).mpr hz1))
        · exact List.mem_append_right _ (List.mem_cons_of_mem v ((hQ2mem z).mpr hz2))
    have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1rev_ne _
    have hLh : L.head hLne ∈ A := by
      dsimp only [L]; rw [List.head_append_of_ne_nil hQ1rev_ne, List.head_reverse]; exact hQ1l
    have hLl : L.getLast hLne ∈ A := by
      dsimp only [L]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hQ2]; exact hQ2l
    refine ⟨[L], by simp; omega, by simpa using hLnd, by simpa using hLcov, fun P hP => ?_⟩
    rw [List.mem_singleton.mp hP]; exact ⟨hLne, hLch, hLh, hLl⟩
  -- Helper: handle the `(α(C₁) = 2, α(C₂) = 1)` split where `C₁` is connected (`k = 3`)!
  have h21_case : ∀ (C₁ C₂ : Finset α),
      k = 3 →
      C₁.Nonempty → C₂.Nonempty → v ∉ C₁ → v ∉ C₂ → Disjoint C₁ C₂ →
      C₁ ∪ C₂ = Finset.univ.erase v →
      (H.induce (C₁ : Set α)).Connected →
      finsetAlpha H C₁ = 2 → finsetAlpha H C₂ = 1 →
      (∀ u ∈ C₁, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C₁) →
      (∀ u ∈ C₂, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C₂) →
      ∃ Ps : List (List α),
        Ps.length ≤ k ∧ Ps.flatten.Nodup ∧ (∀ z : α, z ∈ Ps.flatten) ∧
        (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
    intro C₁ C₂ hkEq3 h1ne h2ne hv1 hv2 h12dj h12part h1conn hα1 hα2 h1out h2out
    have h2cl : ∀ u ∈ C₂, ∀ w ∈ C₂, u ≠ w → H.Adj u w := isClique_of_finsetAlpha_le_one (by omega)
    obtain ⟨x₂, hx₂, hvx₂⟩ := hex_adj_v v C₂ h2ne hv2 h2out
    obtain ⟨⟨P₂, hP2, hP2nd, hP2ch, hP2mem, hP2h, hP2l⟩, hQ2ex⟩ :=
      clique_cutComp_covers hpart hnoSep h2ne hv2 h2out h2cl
    obtain ⟨Q₂, hQ2, hQ2nd, hQ2ch, hQ2mem, hQ2h, hQ2l⟩ := hQ2ex x₂ hx₂
    -- Consider `H₁ := H.induce (insert v C₁)`!
    let V₁ : Finset α := insert v C₁
    let H₁ : SimpleGraph ↥(V₁ : Set α) := H.induce (V₁ : Set α)
    have hC1_ge2 : 2 ≤ C₁.card := by
      obtain ⟨I, hIC, _, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H C₁
      have := Finset.card_le_card hIC; omega
    have hV1_card : Fintype.card ↥(V₁ : Set α) = C₁.card + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe, V₁, Finset.card_insert_of_notMem hv1]
    have hV1_ge3 : 3 ≤ Fintype.card ↥(V₁ : Set α) := by omega
    have hH1_conn : H₁.Connected := by
      obtain ⟨x₁, hx₁, hvx₁⟩ := hex_adj_v v C₁ h1ne hv1 h1out
      have : Nonempty ↥(V₁ : Set α) := ⟨⟨v, Finset.mem_insert_self v C₁⟩⟩
      have hreach_v : ∀ u : ↥(V₁ : Set α), H₁.Reachable ⟨v, Finset.mem_insert_self v C₁⟩ u := by
        intro u
        rcases Finset.mem_insert.mp u.2 with huv | huC1
        · exact (Subtype.ext huv.symm : ⟨v, Finset.mem_insert_self v C₁⟩ = u) ▸ SimpleGraph.Reachable.refl _
        · obtain ⟨p⟩ := h1conn ⟨x₁, hx₁⟩ ⟨u.1, huC1⟩
          have hlift : ∀ {a b : ↥(C₁ : Set α)} (q : (H.induce (C₁ : Set α)).Walk a b),
              H₁.Reachable ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ := by
            intro a b q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a₁ b₁ c₁ hab _ ih =>
              have hstep : H₁.Adj ⟨a₁.1, Finset.mem_insert_of_mem a₁.2⟩ ⟨b₁.1, Finset.mem_insert_of_mem b₁.2⟩ := hab
              exact hstep.reachable.trans ih
          have hstep0 : H₁.Adj ⟨v, Finset.mem_insert_self v C₁⟩ ⟨x₁, Finset.mem_insert_of_mem hx₁⟩ := hvx₁
          exact hstep0.reachable.trans (hlift p)
      exact ⟨fun u w => (hreach_v u).symm.trans (hreach_v w)⟩
    -- Helper: lift a `goodEndpoint_hamiltonianPath_of_twoConnected` call on `H₁` when `2 ≤ κ(H₁)`!
    by_cases hH1_2conn : 2 ≤ vertexConnectivity H₁
    · let A₁ : Finset ↥(V₁ : Set α) := Finset.univ.filter (fun u => u.1 = v ∨ u.1 ∈ A)
      let Q₁ : Finset ↥(V₁ : Set α) := Finset.univ.filter (fun u => u.1 ∈ C₁ ∧ u.1 ∉ A)
      have hpart1 : A₁ ∪ Q₁ = Finset.univ := by
        ext u; simp only [A₁, Q₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases Finset.mem_insert.mp u.2 with huv | huC1
        · exact Or.inl (Or.inl huv)
        · by_cases huA : u.1 ∈ A
          · exact Or.inl (Or.inr huA)
          · exact Or.inr ⟨huC1, huA⟩
      have hαH1 : ∀ I : Finset ↥(V₁ : Set α), H₁.IsIndepSet (I : Set ↥(V₁ : Set α)) → I.card ≤ 3 := by
        intro I hIind
        have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
          intro a ha b hb hne hab
          obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact hIind hxI hyI (fun h => hne (congrArg Subtype.val h)) hab
        have hle := hαH (I.image Subtype.val) himg
        rw [Finset.card_image_of_injective I Subtype.val_injective] at hle; omega
      have hαQ1 : ∀ I : Finset ↥(V₁ : Set α), I ⊆ Q₁ → H₁.IsIndepSet (I : Set ↥(V₁ : Set α)) → I.card ≤ 2 := by
        intro I hIQ hIind
        have himg_sub : I.image Subtype.val ⊆ C₁ := fun a ha => by
          obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (hIQ hxI)).2.1
        have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
          intro a ha b hb hne hab
          obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact hIind hxI hyI (fun h => hne (congrArg Subtype.val h)) hab
        have hle := card_le_finsetAlpha himg_sub himg
        rw [Finset.card_image_of_injective I Subtype.val_injective, hα1] at hle; exact hle
      have hnoSep1 : ∀ X : Finset ↥(V₁ : Set α), X.card ≤ 2 → ∀ q ∈ Q₁, ∀ hqX : q ∉ X,
          ∃ a ∈ A₁, ∃ haX : a ∉ X,
            (H₁.induce ((X : Set ↥(V₁ : Set α))ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩ := by
        intro X hX2 q hqQ1 hqX
        let XG : Finset α := X.image Subtype.val
        have hXG2 : XG.card ≤ 2 := by
          rw [Finset.card_image_of_injective X Subtype.val_injective]; exact hX2
        have hqC1 : q.1 ∈ C₁ := (Finset.mem_filter.mp hqQ1).2.1
        have hq_notA : q.1 ∉ A := (Finset.mem_filter.mp hqQ1).2.2
        have hqQ0 : q.1 ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ q.1)).resolve_left hq_notA
        have hq_notXG : q.1 ∉ XG := fun hm => by
          obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hm
          exact hqX (Subtype.ext hxq ▸ hxX)
        obtain ⟨a, haA, ha_notXG, ⟨p⟩⟩ := hnoSep XG hXG2 q.1 hqQ0 hq_notXG
        -- Walk along `p`: stop at the first hit of `v` (if any), else stay inside `C₁` and reach `a`!
        have hwalk : ∀ {x y : ↥((XG : Set α)ᶜ)} (w : (H.induce ((XG : Set α)ᶜ)).Walk x y)
            (hxC : x.1 ∈ C₁), y.1 ∈ A →
            ∃ b ∈ A₁, ∃ hbX : b ∉ X,
              (H₁.induce ((X : Set ↥(V₁ : Set α))ᶜ)).Reachable
                ⟨⟨x.1, Finset.mem_insert_of_mem hxC⟩,
                  fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
                ⟨b, by simpa using hbX⟩ := by
          intro x y w
          induction w with
          | @nil x =>
            intro hxC hxA
            have hx_notX : (⟨x.1, Finset.mem_insert_of_mem hxC⟩ : ↥(V₁ : Set α)) ∉ X :=
              fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)
            exact ⟨⟨x.1, Finset.mem_insert_of_mem hxC⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxA⟩, hx_notX, SimpleGraph.Reachable.refl _⟩
          | @cons x₁ y₁ z₁ hxy _ ih =>
            intro hx₁C hzA
            have hx₁_notX : (⟨x₁.1, Finset.mem_insert_of_mem hx₁C⟩ : ↥(V₁ : Set α)) ∉ X :=
              fun hxX => x₁.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)
            rcases h1out x₁.1 hx₁C y₁.1 hxy with hy_v | hy₁C
            · have hv_notX : (⟨v, Finset.mem_insert_self v C₁⟩ : ↥(V₁ : Set α)) ∉ X :=
                fun hvX => y₁.2 (hy_v ▸ Finset.mem_image.mpr ⟨_, hvX, rfl⟩)
              have hstep : (H₁.induce ((X : Set ↥(V₁ : Set α))ᶜ)).Adj
                  ⟨⟨x₁.1, Finset.mem_insert_of_mem hx₁C⟩, by simpa using hx₁_notX⟩
                  ⟨⟨v, Finset.mem_insert_self v C₁⟩, by simpa using hv_notX⟩ := by
                show H.Adj x₁.1 v; rw [← hy_v]; exact hxy
              exact ⟨⟨v, Finset.mem_insert_self v C₁⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, hv_notX, hstep.reachable⟩
            · obtain ⟨b, hbA₁, hbX, hr⟩ := ih hy₁C hzA
              have hy₁_notX : (⟨y₁.1, Finset.mem_insert_of_mem hy₁C⟩ : ↥(V₁ : Set α)) ∉ X :=
                fun hyX => y₁.2 (Finset.mem_image.mpr ⟨_, hyX, rfl⟩)
              have hstep : (H₁.induce ((X : Set ↥(V₁ : Set α))ᶜ)).Adj
                  ⟨⟨x₁.1, Finset.mem_insert_of_mem hx₁C⟩, by simpa using hx₁_notX⟩
                  ⟨⟨y₁.1, Finset.mem_insert_of_mem hy₁C⟩, by simpa using hy₁_notX⟩ := hxy
              exact ⟨b, hbA₁, hbX, hstep.reachable.trans hr⟩
        exact hwalk p hqC1 haA
      obtain ⟨Lsub, hLsub_ne, hLsub_nd, hLsub_ch, hLsub_cov, hLsub_h, hLsub_l⟩ :=
        goodEndpoint_hamiltonianPath_of_twoConnected H₁ hH1_2conn hpart1 hαH1 hαQ1 hnoSep1
      let L₁ : List α := Lsub.map Subtype.val
      have hL1ne : L₁ ≠ [] := fun h => hLsub_ne (List.map_eq_nil_iff.mp h)
      have hL1nd : L₁.Nodup := hLsub_nd.map Subtype.val_injective
      have hL1ch : L₁.IsChain H.Adj := by
        have haux : ∀ (M : List ↥(V₁ : Set α)), M.IsChain H₁.Adj → (M.map Subtype.val).IsChain H.Adj := by
          intro M; induction M with
          | nil => intro _; exact List.isChain_nil
          | cons a t ih =>
            intro hM; cases t with
            | nil => exact List.isChain_singleton _
            | cons b s =>
              have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hM
              exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
        exact haux Lsub hLsub_ch
      have hL1mem : ∀ z, z ∈ L₁ ↔ z ∈ V₁ := fun z =>
        ⟨fun hm => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2,
         fun hz => List.mem_map.mpr ⟨⟨z, hz⟩, hLsub_cov ⟨z, hz⟩, rfl⟩⟩
      have hL1h_in : L₁.head hL1ne = v ∨ L₁.head hL1ne ∈ A := by
        rw [show L₁.head hL1ne = (Lsub.head hLsub_ne).1 from List.head_map ..]
        exact (Finset.mem_filter.mp hLsub_h).2
      have hL1l_in : L₁.getLast hL1ne = v ∨ L₁.getLast hL1ne ∈ A := by
        rw [show L₁.getLast hL1ne = (Lsub.getLast hLsub_ne).1 from List.getLast_map ..]
        exact (Finset.mem_filter.mp hLsub_l).2
      have hL1_ends_ne : L₁.head hL1ne ≠ L₁.getLast hL1ne := by
        have hlen : 2 ≤ L₁.length := by
          have : L₁.length = V₁.card := by
            rw [← List.toFinset_card_of_nodup hL1nd]
            congr 1; ext z; simp [hL1mem z]
          rw [this, show V₁.card = C₁.card + 1 from Finset.card_insert_of_notMem hv1]; omega
        exact head_ne_getLast_of_nodup_length_ge_two hL1ne hL1nd hlen
      -- Helper: if `L'` is a Hamiltonian path of `V₁` ending at `v` with `L'.head ∈ A`, attach `Q₂`!
      have hattach : ∀ (L' : List α) (hL' : L' ≠ []),
          L'.Nodup → L'.IsChain H.Adj → (∀ z, z ∈ L' ↔ z ∈ V₁) →
          L'.head hL' ∈ A → L'.getLast hL' = v →
          ∃ Ps : List (List α),
            Ps.length ≤ k ∧ Ps.flatten.Nodup ∧ (∀ z : α, z ∈ Ps.flatten) ∧
            (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
        intro L' hL' hL'nd hL'ch hL'mem hL'h hL'l
        let L := L' ++ Q₂
        have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hL' _
        have hLnd : L.Nodup := by
          refine List.nodup_append.mpr ⟨hL'nd, hQ2nd, fun a ha b hb hab => ?_⟩
          subst hab
          have ha2 : a ∈ C₂ := (hQ2mem a).mp hb
          rcases Finset.mem_insert.mp ((hL'mem a).mp ha) with rfl | ha1
          · exact hv2 ha2
          · exact Finset.disjoint_left.mp h12dj ha1 ha2
        have hLch : L.IsChain H.Adj := by
          refine isChain_append_adj_pc hL'ch hQ2ch ?_
          intro _ _; rw [hL'l, hQ2h]; exact hvx₂
        have hLcov : ∀ z : α, z ∈ L := fun z => by
          by_cases hzv : z = v
          · rw [hzv]; exact List.mem_append_left _ ((hL'mem v).mpr (Finset.mem_insert_self v C₁))
          · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
            · exact List.mem_append_left _ ((hL'mem z).mpr (Finset.mem_insert_of_mem hz1))
            · exact List.mem_append_right _ ((hQ2mem z).mpr hz2)
        refine ⟨[L], by simp; omega, by simpa using hLnd, by simpa using hLcov, fun P hP => ?_⟩
        rw [List.mem_singleton.mp hP]
        exact ⟨hLne, hLch, by dsimp only [L]; rw [List.head_append_of_ne_nil hL']; exact hL'h,
          by dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hQ2]; exact hQ2l⟩
      rcases hL1l_in with hl_v | hlA
      · have hhA : L₁.head hL1ne ∈ A := hL1h_in.resolve_left (fun hh => hL1_ends_ne (hh.trans hl_v.symm))
        exact hattach L₁ hL1ne hL1nd hL1ch hL1mem hhA hl_v
      · rcases hL1h_in with hh_v | hhA
        · exact hattach L₁.reverse (List.reverse_ne_nil_iff.mpr hL1ne) (List.nodup_reverse.mpr hL1nd)
            (isChain_reverse_symm hL1ch) (fun z => by rw [List.mem_reverse]; exact hL1mem z)
            (by rw [List.head_reverse]; exact hlA) (by rw [List.getLast_reverse]; exact hh_v)
        · -- Both endpoints of `L₁` are in `A`! Take `[L₁, P₂]` (`2 ≤ 3` paths)!
          refine ⟨[L₁, P₂], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            refine List.nodup_append.mpr ⟨hL1nd, hP2nd, fun a ha b hb hab => ?_⟩
            subst hab
            have ha2 : a ∈ C₂ := (hP2mem a).mp hb
            rcases Finset.mem_insert.mp ((hL1mem a).mp ha) with rfl | ha1
            · exact hv2 ha2
            · exact Finset.disjoint_left.mp h12dj ha1 ha2
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
            by_cases hzv : z = v
            · rw [hzv]; exact Or.inl ((hL1mem v).mpr (Finset.mem_insert_self v C₁))
            · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
              · exact Or.inl ((hL1mem z).mpr (Finset.mem_insert_of_mem hz1))
              · exact Or.inr ((hP2mem z).mpr hz2)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
            rcases hP with rfl | rfl
            · exact ⟨hL1ne, hL1ch, hhA, hlA⟩
            · exact ⟨hP2, hP2ch, hP2h, hP2l⟩
    -- Otherwise `H₁` has a cut-vertex `v' ∈ C₁` (cannot be `v`, since `H₁ - v = H[C₁]` is connected!)!
    have hH1_cut : ∃ v' ∈ C₁, ¬(H.induce (((V₁.erase v' : Finset α) : Set α))).Connected := by
      have hcut_sub : ∃ u : ↥(V₁ : Set α), ¬(H₁.induce ((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Connected := by
        by_contra hnone; push Not at hnone; apply hH1_2conn
        have : Nontrivial ↥(V₁ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        refine card_le_vertexConnectivity_of_forall_connected (by omega) ?_
        intro S hSlt
        by_cases hS0 : S.card = 0
        · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
          subst hSemp
          have : Nonempty ↥(((∅ : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ) :=
            ⟨⟨⟨v, Finset.mem_insert_self v C₁⟩, by simp⟩⟩
          refine ⟨fun a b => ?_⟩
          obtain ⟨p⟩ := hH1_conn a.1 b.1
          have hlift : ∀ {x y : ↥(V₁ : Set α)} (q : H₁.Walk x y),
              (H₁.induce (((∅ : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Reachable ⟨x, by simp⟩ ⟨y, by simp⟩ := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x₁ y₁ z₁ hxy _ ih =>
              have hstep : (H₁.induce (((∅ : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Adj ⟨x₁, by simp⟩ ⟨y₁, by simp⟩ := hxy
              exact hstep.reachable.trans ih
          exact hlift p
        · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
          exact hnone u
      obtain ⟨u, hu_cut⟩ := hcut_sub
      have hu_nev : u.1 ≠ v := by
        intro huv; apply hu_cut
        have hne1 : Nonempty ↥((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ) := by
          obtain ⟨c, hc⟩ := h1ne
          have hc_nev : c ≠ v := fun h => hv1 (h ▸ hc)
          refine ⟨⟨⟨c, Finset.mem_insert_of_mem hc⟩, fun hm => ?_⟩⟩
          have : c = u.1 := congrArg Subtype.val (Finset.mem_singleton.mp hm)
          exact hc_nev (this.trans huv)
        refine ⟨fun a b => ?_⟩
        have haC : a.1.1 ∈ C₁ := (Finset.mem_insert.mp a.1.2).resolve_left
          (fun h => a.2 (Finset.mem_singleton.mpr (Subtype.ext (h.trans huv.symm))))
        have hbC : b.1.1 ∈ C₁ := (Finset.mem_insert.mp b.1.2).resolve_left
          (fun h => b.2 (Finset.mem_singleton.mpr (Subtype.ext (h.trans huv.symm))))
        obtain ⟨p⟩ := h1conn ⟨a.1.1, haC⟩ ⟨b.1.1, hbC⟩
        have hlift : ∀ {x y : ↥(C₁ : Set α)} (q : (H.induce (C₁ : Set α)).Walk x y),
            (H₁.induce ((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Reachable
              ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun hm => hv1 ((congrArg Subtype.val (Finset.mem_singleton.mp hm) |>.trans huv) ▸ x.2)⟩
              ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩, fun hm => hv1 ((congrArg Subtype.val (Finset.mem_singleton.mp hm) |>.trans huv) ▸ y.2)⟩ := by
          intro x y q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ y₁ z₁ hxy _ ih =>
            have hstep : (H₁.induce ((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Adj
                ⟨⟨x₁.1, Finset.mem_insert_of_mem x₁.2⟩, fun hm => hv1 ((congrArg Subtype.val (Finset.mem_singleton.mp hm) |>.trans huv) ▸ x₁.2)⟩
                ⟨⟨y₁.1, Finset.mem_insert_of_mem y₁.2⟩, fun hm => hv1 ((congrArg Subtype.val (Finset.mem_singleton.mp hm) |>.trans huv) ▸ y₁.2)⟩ := hxy
            exact hstep.reachable.trans ih
        exact hlift p
      have huC1 : u.1 ∈ C₁ := (Finset.mem_insert.mp u.2).resolve_left hu_nev
      refine ⟨u.1, huC1, fun hconn' => hu_cut ?_⟩
      have hne_sub : Nonempty ↥((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ) := by
        obtain ⟨⟨w, hw⟩⟩ := hconn'.nonempty
        exact ⟨⟨⟨w, (Finset.mem_erase.mp hw).2⟩, fun hm => (Finset.mem_erase.mp hw).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩⟩
      refine ⟨fun a b => ?_⟩
      have haE : a.1.1 ∈ V₁.erase u.1 := Finset.mem_erase.mpr ⟨fun h => a.2 (Finset.mem_singleton.mpr (Subtype.ext h)), a.1.2⟩
      have hbE : b.1.1 ∈ V₁.erase u.1 := Finset.mem_erase.mpr ⟨fun h => b.2 (Finset.mem_singleton.mpr (Subtype.ext h)), b.1.2⟩
      obtain ⟨p⟩ := hconn' ⟨a.1.1, haE⟩ ⟨b.1.1, hbE⟩
      have hlift : ∀ {x y : ↥((V₁.erase u.1 : Finset α) : Set α)}
          (q : (H.induce ((V₁.erase u.1 : Finset α) : Set α)).Walk x y),
          (H₁.induce ((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Reachable
            ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩, fun hm => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩
            ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun hm => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩ := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ y₁ z₁ hxy _ ih =>
          have hstep : (H₁.induce ((({u} : Finset ↥(V₁ : Set α)) : Set ↥(V₁ : Set α))ᶜ)).Adj
              ⟨⟨x₁.1, (Finset.mem_erase.mp x₁.2).2⟩, fun hm => (Finset.mem_erase.mp x₁.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩
              ⟨⟨y₁.1, (Finset.mem_erase.mp y₁.2).2⟩, fun hm => (Finset.mem_erase.mp y₁.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩ := hxy
          exact hstep.reachable.trans ih
      exact hlift p
    obtain ⟨v', hv'C1, hv'_cut⟩ := hH1_cut
    have hv'_nev : v' ≠ v := fun h => hv1 (h ▸ hv'C1)
    -- Let `D_v` be the component of `v` in `H[V₁.erase v']`, `K_a := D_v.erase v`, `K_b := (V₁.erase v') \ D_v`!
    have hv_in_E : v ∈ V₁.erase v' := Finset.mem_erase.mpr ⟨hv'_nev.symm, Finset.mem_insert_self v C₁⟩
    let D_v : Finset α := (V₁.erase v').filter (fun u => ∃ hu : u ∈ V₁.erase v',
      (H.induce ((V₁.erase v' : Finset α) : Set α)).Reachable ⟨v, hv_in_E⟩ ⟨u, hu⟩)
    let K_a : Finset α := D_v.erase v
    let K_b : Finset α := (V₁.erase v') \ D_v
    have hDv_sub : D_v ⊆ V₁.erase v' := Finset.filter_subset _ _
    have hv_in_Dv : v ∈ D_v := Finset.mem_filter.mpr ⟨hv_in_E, hv_in_E, SimpleGraph.Reachable.refl _⟩
    have hKb_ne : K_b.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      apply hv'_cut
      have : Nonempty ↥((V₁.erase v' : Finset α) : Set α) := ⟨⟨v, hv_in_E⟩⟩
      exact ⟨fun a b => (Finset.mem_filter.mp (hemp a.2)).2.2.symm.trans (Finset.mem_filter.mp (hemp b.2)).2.2⟩
    have hDv_noEdge_Kb : ∀ u ∈ D_v, ∀ w ∈ K_b, ¬H.Adj u w := by
      intro u huD w hwK hadj
      obtain ⟨huE, hr⟩ := (Finset.mem_filter.mp huD).2
      have hwE := (Finset.mem_sdiff.mp hwK).1
      have hstep : (H.induce ((V₁.erase v' : Finset α) : Set α)).Adj ⟨u, huE⟩ ⟨w, hwE⟩ := hadj
      exact (Finset.mem_sdiff.mp hwK).2 (Finset.mem_filter.mpr ⟨hwE, hwE, hr.trans hstep.reachable⟩)
    have hKa_sub_C1 : K_a ⊆ C₁.erase v' := fun u hu => by
      have huE := hDv_sub (Finset.mem_erase.mp hu).2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE).1,
        (Finset.mem_insert.mp (Finset.mem_erase.mp huE).2).resolve_left (Finset.mem_erase.mp hu).1⟩
    have hKb_sub_C1 : K_b ⊆ C₁.erase v' := fun u hu => by
      have huE := (Finset.mem_sdiff.mp hu).1
      have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hv_in_Dv)
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE).1,
        (Finset.mem_insert.mp (Finset.mem_erase.mp huE).2).resolve_left huv⟩
    have hKb_out : ∀ u ∈ K_b, ∀ w : α, H.Adj u w → w = v' ∨ w ∈ K_b := by
      intro u hu w hadj
      have huC1 : u ∈ C₁ := (Finset.mem_erase.mp (hKb_sub_C1 hu)).2
      rcases h1out u huC1 w hadj with hwv | hwC1
      · exact (hDv_noEdge_Kb v hv_in_Dv u hu (hwv ▸ hadj.symm)).elim
      · by_cases hwv' : w = v'
        · exact Or.inl hwv'
        · have hwE : w ∈ V₁.erase v' := Finset.mem_erase.mpr ⟨hwv', Finset.mem_insert_of_mem hwC1⟩
          by_cases hwD : w ∈ D_v
          · exact (hDv_noEdge_Kb w hwD u hu hadj.symm).elim
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hwE, hwD⟩)
    have hKa_Kb_part : K_a ∪ K_b = C₁.erase v' := by
      ext u
      simp only [Finset.mem_union, K_a, K_b, Finset.mem_erase, Finset.mem_sdiff, V₁, Finset.mem_insert]
      constructor
      · rintro (⟨huv, huD⟩ | ⟨⟨huv', huv | huC1⟩, huNotD⟩)
        · have huE := hDv_sub huD
          exact ⟨(Finset.mem_erase.mp huE).1, (Finset.mem_insert.mp (Finset.mem_erase.mp huE).2).resolve_left huv⟩
        · exact (huNotD (huv.symm ▸ hv_in_Dv)).elim
        · exact ⟨huv', huC1⟩
      · rintro ⟨huv', huC1⟩
        have huv : u ≠ v := fun h => hv1 (h ▸ huC1)
        by_cases huD : u ∈ D_v
        · exact Or.inl ⟨huv, huD⟩
        · exact Or.inr ⟨⟨huv', Or.inr huC1⟩, huD⟩
    -- Now split on `K_a.Nonempty` (3-clique chain `C₂ — v — K_a — v' — K_b`) vs `K_a = ∅` (`N_{C₁}(v) = {v'}`)!
    by_cases hKane : K_a.Nonempty
    · -- **Subcase 3B-1 (`K_a.Nonempty`)**: `K_a` and `K_b` are BOTH cliques (`α(K_a) = α(K_b) = 1`)!
      have hKaKb_disj : Disjoint K_a K_b := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) Finset.disjoint_sdiff
      have hKa_noEdge_Kb : ∀ u ∈ K_a, ∀ w ∈ K_b, ¬H.Adj u w :=
        fun u hu w hw => hDv_noEdge_Kb u (Finset.mem_erase.mp hu).2 w hw
      have hα_ab : finsetAlpha H K_a + finsetAlpha H K_b ≤ 2 := by
        have h1 := finsetAlpha_add_le_of_noEdge hKaKb_disj hKa_noEdge_Kb
        obtain ⟨I, hIsub, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H (K_a ∪ K_b)
        have h2 := card_le_finsetAlpha (hIsub.trans (hKa_Kb_part ▸ Finset.erase_subset v' C₁)) hIind
        omega
      have hKa_cl : ∀ u ∈ K_a, ∀ w ∈ K_a, u ≠ w → H.Adj u w :=
        isClique_of_finsetAlpha_le_one (S := K_a) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := K_b) hKb_ne; omega)
      have hKb_cl : ∀ u ∈ K_b, ∀ w ∈ K_b, u ≠ w → H.Adj u w :=
        isClique_of_finsetAlpha_le_one (S := K_b) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := K_a) hKane; omega)
      have hv'_notKb : v' ∉ K_b := fun h => (Finset.mem_erase.mp (hKb_sub_C1 h)).1 rfl
      have hv'_notKa : v' ∉ K_a := fun h => (Finset.mem_erase.mp (hKa_sub_C1 h)).1 rfl
      -- `K_a` has a neighbor `xa` of `v` (since `D_v` is connected) and a neighbor `ya` of `v'` (since `C₁` is connected),
      -- and `K_b` has a neighbor `xb` of `v'` (since `C₁` is connected)!
      have hxa_ex : ∃ xa ∈ K_a, H.Adj v xa := by
        obtain ⟨u₀, hu₀⟩ := hKane
        obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₀).2).2
        have haux : ∀ {a b : ↥((V₁.erase v' : Finset α) : Set α)}
            (q : (H.induce ((V₁.erase v' : Finset α) : Set α)).Walk a b),
            a.1 = v → b.1 ∈ K_a → ∃ xa ∈ K_a, H.Adj v xa := by
          intro a b q
          induction q with
          | nil => intro hav hb; rw [hav] at hb; exact (Finset.notMem_erase v D_v hb).elim
          | @cons a₁ b₁ c₁ hab _ ih =>
            intro ha₁ hc
            by_cases hb₁v : b₁.1 = v
            · exact ih hb₁v hc
            · have hb₁D : b₁.1 ∈ D_v := by
                have hstep : (H.induce ((V₁.erase v' : Finset α) : Set α)).Adj ⟨v, hv_in_E⟩ b₁ := by
                  show H.Adj v b₁.1; rw [← ha₁]; exact hab
                exact Finset.mem_filter.mpr ⟨b₁.2, b₁.2, hstep.reachable⟩
              exact ⟨b₁.1, Finset.mem_erase.mpr ⟨hb₁v, hb₁D⟩, by rw [← ha₁]; exact hab⟩
        exact haux p rfl hu₀
      have hya_ex : ∃ ya ∈ K_a, H.Adj ya v' := by
        obtain ⟨u₀, hu₀⟩ := hKane
        obtain ⟨p⟩ := h1conn ⟨u₀, (Finset.mem_erase.mp (hKa_sub_C1 hu₀)).2⟩ ⟨v', hv'C1⟩
        have haux : ∀ {a b : ↥(C₁ : Set α)} (q : (H.induce (C₁ : Set α)).Walk a b),
            a.1 ∈ K_a → b.1 = v' → ∃ ya ∈ K_a, H.Adj ya v' := by
          intro a b q
          induction q with
          | nil => intro ha hbv'; exact (hv'_notKa (hbv' ▸ ha)).elim
          | @cons a₁ b₁ c₁ hab _ ih =>
            intro ha₁ hc
            by_cases hb₁v' : b₁.1 = v'
            · exact ⟨a₁.1, ha₁, hb₁v' ▸ hab⟩
            · have hb₁E : b₁.1 ∈ C₁.erase v' := Finset.mem_erase.mpr ⟨hb₁v', b₁.2⟩
              rcases Finset.mem_union.mp (hKa_Kb_part ▸ hb₁E) with hb₁a | hb₁b
              · exact ih hb₁a hc
              · exact (hKa_noEdge_Kb a₁.1 ha₁ b₁.1 hb₁b hab).elim
        exact haux p hu₀ rfl
      have hxb_ex : ∃ xb ∈ K_b, H.Adj v' xb := hex_adj_v v' K_b hKb_ne hv'_notKb hKb_out
      obtain ⟨xb, hxb, hv'xb⟩ := hxb_ex
      obtain ⟨_, hQb_ex⟩ := clique_cutComp_covers hpart hnoSep hKb_ne hv'_notKb hKb_out hKb_cl
      obtain ⟨Q_b, hQb, hQbnd, hQbch, hQbmem, hQbh, hQbl⟩ := hQb_ex xb hxb
      -- Disjointness facts for assembling `Q₂.reverse ++ [v] ++ M_a ++ [v'] ++ Q_b`!
      have hKa_disj_C2 : Disjoint K_a C₂ :=
        Finset.disjoint_of_subset_left (hKa_sub_C1.trans (Finset.erase_subset _ _)) h12dj
      have hKb_disj_C2 : Disjoint K_b C₂ :=
        Finset.disjoint_of_subset_left (hKb_sub_C1.trans (Finset.erase_subset _ _)) h12dj
      have hv'_notC2 : v' ∉ C₂ := Finset.disjoint_left.mp h12dj hv'C1
      -- Helper: given a nonempty chain `M_a` covering `S_a ⊆ K_a` from `xa` (`v ~ xa`) to `ya` (`ya ~ v'`),
      -- build the chain `L := Q₂.reverse ++ [v] ++ M_a ++ [v'] ++ Q_b` covering `C₂ ∪ {v} ∪ S_a ∪ {v'} ∪ K_b`!
      have hbuild_bridge : ∀ (S_a : Finset α) (M_a : List α) (hMa : M_a ≠ []),
          S_a ⊆ K_a → M_a.Nodup → M_a.IsChain H.Adj → (∀ z, z ∈ M_a ↔ z ∈ S_a) →
          H.Adj v (M_a.head hMa) → H.Adj (M_a.getLast hMa) v' →
          ∃ (L : List α) (hL : L ≠ []),
            L.Nodup ∧ L.IsChain H.Adj ∧
            (∀ z, z ∈ L ↔ z ∈ C₂ ∨ z = v ∨ z ∈ S_a ∨ z = v' ∨ z ∈ K_b) ∧
            L.head hL ∈ A ∧ L.getLast hL ∈ A := by
        intro S_a M_a hMa hSaSub hMand hMach hMamem hvMa hMav'
        let L : List α := (Q₂.reverse ++ [v]) ++ (M_a ++ (v' :: Q_b))
        have hQ2rev_ne : Q₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQ2
        have hL1ne : Q₂.reverse ++ [v] ≠ [] := List.append_ne_nil_of_left_ne_nil hQ2rev_ne _
        have hL2ne : M_a ++ (v' :: Q_b) ≠ [] := List.append_ne_nil_of_left_ne_nil hMa _
        have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne _
        have hLnd : L.Nodup := by
          have h1 : (Q₂.reverse ++ [v]).Nodup := List.nodup_append.mpr
            ⟨List.nodup_reverse.mpr hQ2nd, List.nodup_singleton v, fun a ha b hb hab => by
              subst hab; rw [List.mem_singleton.mp hb] at ha; exact hv2 ((hQ2mem v).mp (List.mem_reverse.mp ha))⟩
          have h2 : (v' :: Q_b).Nodup := List.nodup_cons.mpr ⟨fun hm => hv'_notKb ((hQbmem v').mp hm), hQbnd⟩
          have h3 : (M_a ++ (v' :: Q_b)).Nodup := List.nodup_append.mpr ⟨hMand, h2, fun a ha b hb hab => by
            subst hab
            have haKa : a ∈ K_a := hSaSub ((hMamem a).mp ha)
            rcases List.mem_cons.mp hb with rfl | hbKb
            · exact hv'_notKa haKa
            · exact Finset.disjoint_left.mp hKaKb_disj haKa ((hQbmem a).mp hbKb)⟩
          refine List.nodup_append.mpr ⟨h1, h3, fun a ha b hb hab => ?_⟩
          subst hab
          rcases List.mem_append.mp ha with ha2 | hav
          · have haC2 : a ∈ C₂ := (hQ2mem a).mp (List.mem_reverse.mp ha2)
            rcases List.mem_append.mp hb with haM | hbvQ
            · exact Finset.disjoint_left.mp hKa_disj_C2 (hSaSub ((hMamem a).mp haM)) haC2
            · rcases List.mem_cons.mp hbvQ with rfl | haKb
              · exact hv'_notC2 haC2
              · exact Finset.disjoint_left.mp hKb_disj_C2 ((hQbmem a).mp haKb) haC2
          · rw [List.mem_singleton.mp hav] at hb
            rcases List.mem_append.mp hb with hvM | hvvQ
            · exact Finset.notMem_erase v D_v (hSaSub ((hMamem v).mp hvM))
            · rcases List.mem_cons.mp hvvQ with hvEq | hvKb
              · exact hv'_nev hvEq.symm
              · exact hv1 (Finset.mem_erase.mp (hKb_sub_C1 ((hQbmem v).mp hvKb))).2
        have hLch : L.IsChain H.Adj := by
          have hc1 : (Q₂.reverse ++ [v]).IsChain H.Adj := by
            refine isChain_append_adj_pc (isChain_reverse_symm hQ2ch) (List.isChain_singleton v) ?_
            intro _ _; rw [List.getLast_reverse, hQ2h, List.head_singleton]; exact hvx₂.symm
          have hc2 : (v' :: Q_b).IsChain H.Adj := by
            refine isChain_append_adj_pc (List.isChain_singleton v') hQbch ?_
            intro _ _; rw [List.getLast_singleton, hQbh]; exact hv'xb
          have hc3 : (M_a ++ (v' :: Q_b)).IsChain H.Adj := by
            refine isChain_append_adj_pc hMach hc2 ?_
            intro _ _; rw [List.head_cons]; exact hMav'
          refine isChain_append_adj_pc hc1 hc3 ?_
          intro _ _
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
            List.head_append_of_ne_nil hMa]
          exact hvMa
        have hLmem : ∀ z, z ∈ L ↔ z ∈ C₂ ∨ z = v ∨ z ∈ S_a ∨ z = v' ∨ z ∈ K_b := fun z => by
          simp only [L, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false,
            hQ2mem z, hMamem z, hQbmem z]
          exact ⟨fun h => by rcases h with (h1 | h2) | (h3 | (h4 | h5))
                             · exact Or.inl h1
                             · exact Or.inr (Or.inl h2)
                             · exact Or.inr (Or.inr (Or.inl h3))
                             · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
                             · exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
                 fun h => by rcases h with h1 | h2 | h3 | h4 | h5
                             · exact Or.inl (Or.inl h1)
                             · exact Or.inl (Or.inr h2)
                             · exact Or.inr (Or.inl h3)
                             · exact Or.inr (Or.inr (Or.inl h4))
                             · exact Or.inr (Or.inr (Or.inr h5))⟩
        have hLh : L.head hLne ∈ A := by
          dsimp only [L]
          rw [List.head_append_of_ne_nil hL1ne, List.head_append_of_ne_nil hQ2rev_ne, List.head_reverse]
          exact hQ2l
        have hLl : L.getLast hLne ∈ A := by
          dsimp only [L]
          rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons hQb]
          exact hQbl
        exact ⟨L, hLne, hLnd, hLch, hLmem, hLh, hLl⟩
      -- Split on whether `∃ xa ∈ K_a, ∃ ya ∈ K_a, xa ≠ ya ∧ H.Adj v xa ∧ H.Adj ya v'`!
      by_cases hdiff_ends : ∃ xa ∈ K_a, ∃ ya ∈ K_a, xa ≠ ya ∧ H.Adj v xa ∧ H.Adj ya v'
      · obtain ⟨xa, hxa, ya, hya, hne_xy, hvxa, hyav'⟩ := hdiff_ends
        obtain ⟨M_a, hMa, hMand, hMach, hMamem, hMah, hMal⟩ := clique_chain_between hKa_cl hxa hya hne_xy
        obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
          hbuild_bridge K_a M_a hMa (Finset.Subset.refl _) hMand hMach hMamem (hMah ▸ hvxa) (hMal ▸ hyav')
        refine ⟨[L], by simp; omega, by simpa using hLnd, fun z => ?_, fun P hP => ?_⟩
        · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hLmem z]
          by_cases hzv : z = v
          · exact Or.inr (Or.inl hzv)
          · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
            · by_cases hzv' : z = v'
              · exact Or.inr (Or.inr (Or.inr (Or.inl hzv')))
              · rcases Finset.mem_union.mp (hKa_Kb_part ▸ Finset.mem_erase.mpr ⟨hzv', hz1⟩) with hza | hzb
                · exact Or.inr (Or.inr (Or.inl hza))
                · exact Or.inr (Or.inr (Or.inr (Or.inr hzb)))
            · exact Or.inl hz2
        · rw [List.mem_singleton.mp hP]; exact ⟨hL, hLch, hLh, hLl⟩
      · -- `N_{K_a}(v) = N_{K_a}(v') = {xa}`!
        push Not at hdiff_ends
        obtain ⟨xa, hxa, hvxa⟩ := hxa_ex
        obtain ⟨ya, hya, hyav'⟩ := hya_ex
        have hxy_eq : xa = ya := by
          by_contra hne; exact hdiff_ends xa hxa ya hya hne hvxa hyav'
        have hxav' : H.Adj xa v' := hxy_eq ▸ hyav'
        obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
          hbuild_bridge {xa} [xa] (List.cons_ne_nil _ _) (Finset.singleton_subset_iff.mpr hxa)
            (List.nodup_singleton xa) (List.isChain_singleton xa) (fun z => by simp) hvxa hxav'
        by_cases hKa1 : K_a = {xa}
        · refine ⟨[L], by simp; omega, by simpa using hLnd, fun z => ?_, fun P hP => ?_⟩
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hLmem z]
            by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
              · by_cases hzv' : z = v'
                · exact Or.inr (Or.inr (Or.inr (Or.inl hzv')))
                · rcases Finset.mem_union.mp (hKa_Kb_part ▸ Finset.mem_erase.mpr ⟨hzv', hz1⟩) with hza | hzb
                  · rw [hKa1] at hza; exact Or.inr (Or.inr (Or.inl hza))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr hzb)))
              · exact Or.inl hz2
          · rw [List.mem_singleton.mp hP]; exact ⟨hL, hLch, hLh, hLl⟩
        · -- `K_a' := K_a.erase xa` is a nonempty clique isolated behind cut-vertex `xa`!
          let K_a' : Finset α := K_a.erase xa
          have hKa'ne : K_a'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp
            apply hKa1
            refine Finset.Subset.antisymm (fun z hz => ?_) (Finset.singleton_subset_iff.mpr hxa)
            by_contra hz_ne
            have : z ∈ K_a' := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hz_ne, hz⟩
            rw [hemp] at this; exact Finset.notMem_empty z this
          have hKa'_out : ∀ u ∈ K_a', ∀ w : α, H.Adj u w → w = xa ∨ w ∈ K_a' := by
            intro u hu w hadj
            have huKa : u ∈ K_a := (Finset.mem_erase.mp hu).2
            have hu_nexa : u ≠ xa := (Finset.mem_erase.mp hu).1
            have huC1 : u ∈ C₁ := (Finset.mem_erase.mp (hKa_sub_C1 huKa)).2
            rcases h1out u huC1 w hadj with rfl | hwC1
            · exact (hdiff_ends u huKa xa hxa hu_nexa hadj.symm hxav').elim
            · by_cases hwv' : w = v'
              · exact (hdiff_ends xa hxa u huKa hu_nexa.symm hvxa (hwv' ▸ hadj)).elim
              · rcases Finset.mem_union.mp (hKa_Kb_part ▸ Finset.mem_erase.mpr ⟨hwv', hwC1⟩) with hwKa | hwKb
                · by_cases hwxa : w = xa
                  · exact Or.inl hwxa
                  · exact Or.inr (Finset.mem_erase.mpr ⟨hwxa, hwKa⟩)
                · exact (hKa_noEdge_Kb u huKa w hwKb hadj).elim
          have hKa'_cl : ∀ u ∈ K_a', ∀ w ∈ K_a', u ≠ w → H.Adj u w :=
            fun u hu w hw => hKa_cl u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hw).2
          obtain ⟨⟨P_a', hPa', hPa'nd, hPa'ch, hPa'mem, hPa'h, hPa'l⟩, _⟩ :=
            clique_cutComp_covers hpart hnoSep hKa'ne (Finset.notMem_erase xa K_a) hKa'_out hKa'_cl
          refine ⟨[L, P_a'], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            refine List.nodup_append.mpr ⟨hLnd, hPa'nd, fun a ha b hb hab => ?_⟩
            subst hab
            have haKa' : a ∈ K_a' := (hPa'mem a).mp hb
            have haKa : a ∈ K_a := (Finset.mem_erase.mp haKa').2
            rcases (hLmem a).mp ha with ha2 | hav | ha_xa | hav' | haKb
            · exact Finset.disjoint_left.mp hKa_disj_C2 haKa ha2
            · rw [hav] at haKa; exact Finset.notMem_erase v D_v haKa
            · exact (Finset.mem_erase.mp haKa').1 (Finset.mem_singleton.mp ha_xa)
            · rw [hav'] at haKa; exact hv'_notKa haKa
            · exact Finset.disjoint_left.mp hKaKb_disj haKa haKb
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, hLmem z, hPa'mem z]
            by_cases hzv : z = v
            · exact Or.inl (Or.inr (Or.inl hzv))
            · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
              · by_cases hzv' : z = v'
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hzv'))))
                · rcases Finset.mem_union.mp (hKa_Kb_part ▸ Finset.mem_erase.mpr ⟨hzv', hz1⟩) with hza | hzb
                  · by_cases hzxa : z = xa
                    · exact Or.inl (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr hzxa))))
                    · exact Or.inr (Finset.mem_erase.mpr ⟨hzxa, hza⟩)
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hzb))))
              · exact Or.inl (Or.inl hz2)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
            rcases hP with rfl | rfl
            · exact ⟨hL, hLch, hLh, hLl⟩
            · exact ⟨hPa', hPa'ch, hPa'h, hPa'l⟩
    · -- **Subcase 3B-2 (`K_a = ∅`, i.e., `N_{C₁}(v) = {v'}`!)**:
      have hKa_emp : K_a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hKane
      have hNv_C1 : ∀ u ∈ C₁, H.Adj v u → u = v' := by
        intro u huC1 hvu
        by_contra huv'
        have huE : u ∈ V₁.erase v' := Finset.mem_erase.mpr ⟨huv', Finset.mem_insert_of_mem huC1⟩
        have hstep : (H.induce ((V₁.erase v' : Finset α) : Set α)).Adj ⟨v, hv_in_E⟩ ⟨u, huE⟩ := hvu
        have huD : u ∈ D_v := Finset.mem_filter.mpr ⟨huE, huE, hstep.reachable⟩
        have huv : u ≠ v := fun h => hv1 (h ▸ huC1)
        have huKa : u ∈ K_a := Finset.mem_erase.mpr ⟨huv, huD⟩
        rw [hKa_emp] at huKa; exact Finset.notMem_empty u huKa
      have hvv' : H.Adj v v' := by
        obtain ⟨x₁, hx₁, hvx₁⟩ := hex_adj_v v C₁ h1ne hv1 h1out
        exact hNv_C1 x₁ hx₁ hvx₁ ▸ hvx₁
      -- First: `insert v C₂` ALWAYS has a 1-path cover `L_vC2` with BOTH endpoints in `A`!
      have hv_ok : v ∈ A ∨ 2 ≤ (C₂.filter (H.Adj v)).card := by
        by_cases hvA : v ∈ A
        · exact Or.inl hvA
        · right
          by_contra hlt
          have hle1 : (C₂.filter (H.Adj v)).card ≤ 1 := by omega
          let X : Finset α := insert v' (C₂.filter (H.Adj v))
          have hX2 : X.card ≤ 2 := by
            have : X.card ≤ (C₂.filter (H.Adj v)).card + 1 := Finset.card_insert_le v' (C₂.filter (H.Adj v))
            omega
          have hvQ : v ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ v)).resolve_left hvA
          have hv_notX : v ∉ X := by
            intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hv'_nev h1.symm
            · exact hv2 (Finset.mem_filter.mp h2).1
          obtain ⟨a, haA, ha_notX, ⟨p⟩⟩ := hnoSep X hX2 v hvQ hv_notX
          cases p with
          | nil => exact hvA haA
          | @cons _ w _ hvw _ =>
            have hwn : w.1 ≠ v := fun h => hvw.ne (Subtype.ext h.symm)
            rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hwn, Finset.mem_univ w.1⟩) with hw1 | hw2
            · exact w.2 (hNv_C1 w.1 hw1 hvw ▸ Finset.mem_insert_self v' _)
            · exact w.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw2, hvw⟩))
      obtain ⟨LvC2, hLvC2ne, hLvC2nd, hLvC2ch, hLvC2mem, hLvC2h, hLvC2l⟩ :=
        clique_cutComp_with_vertex_path hpart hnoSep h2ne hv2 h2out h2cl ⟨x₂, hx₂, hvx₂⟩ hv_ok
      -- Now analyze `H_C1 := H.induce (C₁ : Set α)` (`α(C₁) = 2`, connected, `|C₁| ≥ 2`)!
      let H_C1 := H.induce (C₁ : Set α)
      have hC1_2_or_cut : 2 ≤ vertexConnectivity H_C1 ∨
          (∃ w ∈ C₁, ¬(H.induce ((C₁.erase w : Finset α) : Set α)).Connected) ∨ C₁.card = 2 := by
        by_cases hC1eq2 : C₁.card = 2
        · exact Or.inr (Or.inr hC1eq2)
        · by_cases h2c : 2 ≤ vertexConnectivity H_C1
          · exact Or.inl h2c
          · right; left
            have hC1_3 : 3 ≤ Fintype.card ↥(C₁ : Set α) := by simp only [Finset.coe_sort_coe, Fintype.card_coe]; omega
            have : Nontrivial ↥(C₁ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            have hex_cut : ∃ w : ↥(C₁ : Set α), ¬(H_C1.induce ((({w} : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ)).Connected := by
              by_contra hnone; push Not at hnone; apply h2c
              refine card_le_vertexConnectivity_of_forall_connected (by omega) ?_
              intro S hSlt
              by_cases hS0 : S.card = 0
              · have hSemp : S = ∅ := Finset.card_eq_zero.mp hS0
                subst hSemp
                obtain ⟨c₀, hc₀⟩ := h1ne
                have : Nonempty ↥(((∅ : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ) := ⟨⟨⟨c₀, hc₀⟩, by simp⟩⟩
                refine ⟨fun a b => ?_⟩
                obtain ⟨p⟩ := h1conn a.1 b.1
                have hlift : ∀ {x y : ↥(C₁ : Set α)} (q : H_C1.Walk x y),
                    (H_C1.induce (((∅ : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ)).Reachable ⟨x, by simp⟩ ⟨y, by simp⟩ := by
                  intro x y q
                  induction q with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons x₁ y₁ z₁ hxy _ ih =>
                    have hstep : (H_C1.induce (((∅ : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ)).Adj ⟨x₁, by simp⟩ ⟨y₁, by simp⟩ := hxy
                    exact hstep.reachable.trans ih
                exact hlift p
              · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
                exact hnone w
            obtain ⟨w, hw_cut⟩ := hex_cut
            refine ⟨w.1, w.2, fun hconn' => hw_cut ?_⟩
            have hne' : Nonempty ↥((({w} : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ) := by
              obtain ⟨⟨z, hz⟩⟩ := hconn'.nonempty
              exact ⟨⟨⟨z, (Finset.mem_erase.mp hz).2⟩, fun hm => (Finset.mem_erase.mp hz).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩⟩
            refine ⟨fun a b => ?_⟩
            have haE : a.1.1 ∈ C₁.erase w.1 := Finset.mem_erase.mpr ⟨fun h => a.2 (Finset.mem_singleton.mpr (Subtype.ext h)), a.1.2⟩
            have hbE : b.1.1 ∈ C₁.erase w.1 := Finset.mem_erase.mpr ⟨fun h => b.2 (Finset.mem_singleton.mpr (Subtype.ext h)), b.1.2⟩
            obtain ⟨p⟩ := hconn' ⟨a.1.1, haE⟩ ⟨b.1.1, hbE⟩
            have hlift : ∀ {x y : ↥((C₁.erase w.1 : Finset α) : Set α)}
                (q : (H.induce ((C₁.erase w.1 : Finset α) : Set α)).Walk x y),
                (H_C1.induce ((({w} : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ)).Reachable
                  ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩, fun hm => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩
                  ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun hm => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x₁ y₁ z₁ hxy _ ih =>
                have hstep : (H_C1.induce ((({w} : Finset ↥(C₁ : Set α)) : Set ↥(C₁ : Set α))ᶜ)).Adj
                    ⟨⟨x₁.1, (Finset.mem_erase.mp x₁.2).2⟩, fun hm => (Finset.mem_erase.mp x₁.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩
                    ⟨⟨y₁.1, (Finset.mem_erase.mp y₁.2).2⟩, fun hm => (Finset.mem_erase.mp y₁.2).1 (congrArg Subtype.val (Finset.mem_singleton.mp hm))⟩ := hxy
                exact hstep.reachable.trans ih
            exact hlift p
      rcases hC1_2_or_cut with hC1_2conn | ⟨w, hwC1, hw_cut⟩ | hC1eq2
      · -- `H[C₁]` is `2`-connected! Apply `goodEndpoint_hamiltonianPath_of_twoConnected` with `A_sub = C₁ ∩ A ∪ {v'}`!
        let A_sub : Finset ↥(C₁ : Set α) := Finset.univ.filter (fun u => u.1 = v' ∨ u.1 ∈ A)
        let Q_sub : Finset ↥(C₁ : Set α) := Finset.univ.filter (fun u => u.1 ≠ v' ∧ u.1 ∉ A)
        have hpart_sub : A_sub ∪ Q_sub = Finset.univ := by
          ext u; simp only [A_sub, Q_sub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h1 : u.1 = v'
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : u.1 ∈ A
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨h1, h2⟩
        have hα_sub : ∀ I : Finset ↥(C₁ : Set α), H_C1.IsIndepSet (I : Set ↥(C₁ : Set α)) → I.card ≤ 2 := by
          intro I hIind
          have himg_sub : I.image Subtype.val ⊆ C₁ := fun a ha => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
          have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
            intro a ha b hb hne hab
            obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
            obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
            exact hIind hxI hyI (fun h => hne (congrArg Subtype.val h)) hab
          have hle := card_le_finsetAlpha himg_sub himg
          rw [Finset.card_image_of_injective I Subtype.val_injective, hα1] at hle; exact hle
        have hnoSep_sub : ∀ X : Finset ↥(C₁ : Set α), X.card ≤ 2 → ∀ q ∈ Q_sub, ∀ hqX : q ∉ X,
            ∃ a ∈ A_sub, ∃ haX : a ∉ X,
              (H_C1.induce ((X : Set ↥(C₁ : Set α))ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩ := by
          intro X hX2 q hqQ hqX
          let XG : Finset α := X.image Subtype.val
          have hXG2 : XG.card ≤ 2 := by rw [Finset.card_image_of_injective X Subtype.val_injective]; exact hX2
          have hq_notA : q.1 ∉ A := (Finset.mem_filter.mp hqQ).2.2
          have hqQ0 : q.1 ∈ Q₀ := (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ q.1)).resolve_left hq_notA
          have hq_notXG : q.1 ∉ XG := fun hm => by
            obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hm; exact hqX (Subtype.ext hxq ▸ hxX)
          obtain ⟨a, haA, ha_notXG, ⟨p⟩⟩ := hnoSep XG hXG2 q.1 hqQ0 hq_notXG
          have hwalk : ∀ {x y : ↥((XG : Set α)ᶜ)} (q' : (H.induce ((XG : Set α)ᶜ)).Walk x y)
              (hxC : x.1 ∈ C₁), y.1 ∈ A →
              ∃ b ∈ A_sub, ∃ hbX : b ∉ X,
                (H_C1.induce ((X : Set ↥(C₁ : Set α))ᶜ)).Reachable
                  ⟨⟨x.1, hxC⟩, fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
                  ⟨b, by simpa using hbX⟩ := by
            intro x y q'
            induction q' with
            | @nil x =>
              intro hxC hxA
              have hx_notX : (⟨x.1, hxC⟩ : ↥(C₁ : Set α)) ∉ X := fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)
              exact ⟨⟨x.1, hxC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxA⟩, hx_notX, SimpleGraph.Reachable.refl _⟩
            | @cons x₁ y₁ z₁ hxy _ ih =>
              intro hx₁C hzA
              have hx₁_notX : (⟨x₁.1, hx₁C⟩ : ↥(C₁ : Set α)) ∉ X := fun hxX => x₁.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)
              rcases h1out x₁.1 hx₁C y₁.1 hxy with hy_v | hy₁C
              · have hx₁_v' : x₁.1 = v' := hNv_C1 x₁.1 hx₁C (hy_v ▸ hxy.symm)
                exact ⟨⟨x₁.1, hx₁C⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx₁_v'⟩,
                  hx₁_notX, SimpleGraph.Reachable.refl _⟩
              · obtain ⟨b, hbA, hbX, hr⟩ := ih hy₁C hzA
                have hy₁_notX : (⟨y₁.1, hy₁C⟩ : ↥(C₁ : Set α)) ∉ X := fun hyX => y₁.2 (Finset.mem_image.mpr ⟨_, hyX, rfl⟩)
                have hstep : (H_C1.induce ((X : Set ↥(C₁ : Set α))ᶜ)).Adj
                    ⟨⟨x₁.1, hx₁C⟩, by simpa using hx₁_notX⟩
                    ⟨⟨y₁.1, hy₁C⟩, by simpa using hy₁_notX⟩ := hxy
                exact ⟨b, hbA, hbX, hstep.reachable.trans hr⟩
          exact hwalk p q.2 haA
        obtain ⟨Lsub, hLsub_ne, hLsub_nd, hLsub_ch, hLsub_cov, hLsub_h, hLsub_l⟩ :=
          goodEndpoint_hamiltonianPath_of_twoConnected H_C1 hC1_2conn hpart_sub
            (fun I hI => by have := hα_sub I hI; omega) (fun I _ hI => hα_sub I hI) hnoSep_sub
        let L₁ : List α := Lsub.map Subtype.val
        have hL1ne : L₁ ≠ [] := fun h => hLsub_ne (List.map_eq_nil_iff.mp h)
        have hL1nd : L₁.Nodup := hLsub_nd.map Subtype.val_injective
        have hL1ch : L₁.IsChain H.Adj := by
          have haux : ∀ (M : List ↥(C₁ : Set α)), M.IsChain H_C1.Adj → (M.map Subtype.val).IsChain H.Adj := by
            intro M; induction M with
            | nil => intro _; exact List.isChain_nil
            | cons a t ih =>
              intro hM; cases t with
              | nil => exact List.isChain_singleton _
              | cons b s =>
                have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hM
                exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
          exact haux Lsub hLsub_ch
        have hL1mem : ∀ z, z ∈ L₁ ↔ z ∈ C₁ := fun z =>
          ⟨fun hm => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2,
           fun hz => List.mem_map.mpr ⟨⟨z, hz⟩, hLsub_cov ⟨z, hz⟩, rfl⟩⟩
        have hL1h_in : L₁.head hL1ne = v' ∨ L₁.head hL1ne ∈ A := by
          rw [show L₁.head hL1ne = (Lsub.head hLsub_ne).1 from List.head_map ..]
          exact (Finset.mem_filter.mp hLsub_h).2
        have hL1l_in : L₁.getLast hL1ne = v' ∨ L₁.getLast hL1ne ∈ A := by
          rw [show L₁.getLast hL1ne = (Lsub.getLast hLsub_ne).1 from List.getLast_map ..]
          exact (Finset.mem_filter.mp hLsub_l).2
        have hL1_ends_ne : L₁.head hL1ne ≠ L₁.getLast hL1ne := by
          have hlen : 2 ≤ L₁.length := by
            have : L₁.length = C₁.card := by
              rw [← List.toFinset_card_of_nodup hL1nd]; congr 1; ext z; simp [hL1mem z]
            omega
          exact head_ne_getLast_of_nodup_length_ge_two hL1ne hL1nd hlen
        have hattach_v' : ∀ (L' : List α) (hL' : L' ≠ []),
            L'.Nodup → L'.IsChain H.Adj → (∀ z, z ∈ L' ↔ z ∈ C₁) →
            L'.head hL' ∈ A → L'.getLast hL' = v' →
            ∃ Ps : List (List α),
              Ps.length ≤ k ∧ Ps.flatten.Nodup ∧ (∀ z : α, z ∈ Ps.flatten) ∧
              (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
          intro L' hL' hL'nd hL'ch hL'mem hL'h hL'l
          let L := L' ++ (v :: Q₂)
          have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hL' _
          have hLnd : L.Nodup := by
            refine List.nodup_append.mpr ⟨hL'nd, List.nodup_cons.mpr ⟨fun hm => hv2 ((hQ2mem v).mp hm), hQ2nd⟩,
              fun a ha b hb hab => ?_⟩
            subst hab
            have ha1 : a ∈ C₁ := (hL'mem a).mp ha
            rcases List.mem_cons.mp hb with rfl | ha2
            · exact hv1 ha1
            · exact Finset.disjoint_left.mp h12dj ha1 ((hQ2mem a).mp ha2)
          have hLch : L.IsChain H.Adj := by
            have hvQ2 : (v :: Q₂).IsChain H.Adj := by
              refine isChain_append_adj_pc (List.isChain_singleton v) hQ2ch ?_
              intro _ _; rw [List.getLast_singleton, hQ2h]; exact hvx₂
            refine isChain_append_adj_pc hL'ch hvQ2 ?_
            intro _ _; rw [hL'l, List.head_cons]; exact hvv'.symm
          have hLcov : ∀ z : α, z ∈ L := fun z => by
            by_cases hzv : z = v
            · subst hzv; exact List.mem_append_right _ List.mem_cons_self
            · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
              · exact List.mem_append_left _ ((hL'mem z).mpr hz1)
              · exact List.mem_append_right _ (List.mem_cons_of_mem v ((hQ2mem z).mpr hz2))
          refine ⟨[L], by simp; omega, by simpa using hLnd, by simpa using hLcov, fun P hP => ?_⟩
          rw [List.mem_singleton.mp hP]
          exact ⟨hLne, hLch, by dsimp only [L]; rw [List.head_append_of_ne_nil hL']; exact hL'h,
            by dsimp only [L]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hQ2]; exact hQ2l⟩
        rcases hL1l_in with hl_v' | hlA
        · exact hattach_v' L₁ hL1ne hL1nd hL1ch hL1mem (hL1h_in.resolve_left (fun hh => hL1_ends_ne (hh.trans hl_v'.symm))) hl_v'
        · rcases hL1h_in with hh_v' | hhA
          · exact hattach_v' L₁.reverse (List.reverse_ne_nil_iff.mpr hL1ne) (List.nodup_reverse.mpr hL1nd)
              (isChain_reverse_symm hL1ch) (fun z => by rw [List.mem_reverse]; exact hL1mem z)
              (by rw [List.head_reverse]; exact hlA) (by rw [List.getLast_reverse]; exact hh_v')
          · -- Both ends of `L₁` are in `A`! Take `[L₁, LvC2]` (`2 ≤ 3` paths)!
            refine ⟨[L₁, LvC2], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
            · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
              refine List.nodup_append.mpr ⟨hL1nd, hLvC2nd, fun a ha b hb hab => ?_⟩
              subst hab
              have ha1 : a ∈ C₁ := (hL1mem a).mp ha
              rcases Finset.mem_insert.mp ((hLvC2mem a).mp hb) with rfl | ha2
              · exact hv1 ha1
              · exact Finset.disjoint_left.mp h12dj ha1 ha2
            · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, hL1mem z, hLvC2mem z]
              by_cases hzv : z = v
              · exact Or.inr (Finset.mem_insert.mpr (Or.inl hzv))
              · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
                · exact Or.inl hz1
                · exact Or.inr (Finset.mem_insert_of_mem hz2)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact ⟨hL1ne, hL1ch, hhA, hlA⟩
              · exact ⟨hLvC2ne, hLvC2ch, hLvC2h, hLvC2l⟩
      · -- `H[C₁]` has a cut-vertex `w ∈ C₁`! Split `C₁.erase w` into TWO cliques `M₁, M₂`!
        have hC1ew_ne : (C₁.erase w).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwC1]; omega)
        obtain ⟨M₁, hM1ne, hM2ne, hM1sub, _, hM12_noEdge⟩ :=
          exists_component_split_of_not_connected hC1ew_ne hw_cut
        let M₂ : Finset α := (C₁.erase w) \ M₁
        have hM12_disj : Disjoint M₁ M₂ := Finset.disjoint_sdiff
        have hM12_part : M₁ ∪ M₂ = C₁.erase w := Finset.union_sdiff_of_subset hM1sub
        have hαM : finsetAlpha H M₁ + finsetAlpha H M₂ ≤ 2 := by
          have h1 := finsetAlpha_add_le_of_noEdge hM12_disj hM12_noEdge
          obtain ⟨I, hIsub, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H (M₁ ∪ M₂)
          have h2 := card_le_finsetAlpha (hIsub.trans (hM12_part ▸ Finset.erase_subset w C₁)) hIind
          omega
        have hM1_cl : ∀ u ∈ M₁, ∀ z ∈ M₁, u ≠ z → H.Adj u z :=
          isClique_of_finsetAlpha_le_one (S := M₁) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := M₂) hM2ne; omega)
        have hM2_cl : ∀ u ∈ M₂, ∀ z ∈ M₂, u ≠ z → H.Adj u z :=
          isClique_of_finsetAlpha_le_one (S := M₂) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := M₁) hM1ne; omega)
        have hw_notM1 : w ∉ M₁ := fun h => (Finset.mem_erase.mp (hM1sub h)).1 rfl
        have hw_notM2 : w ∉ M₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hM1_sub_C1 : M₁ ⊆ C₁ := hM1sub.trans (Finset.erase_subset w C₁)
        have hM2_sub_C1 : M₂ ⊆ C₁ := Finset.sdiff_subset.trans (Finset.erase_subset w C₁)
        -- Both `M₁` and `M₂` have neighbors of `w` (since `C₁` is connected!).
        have hM1_adj_w : ∃ y₁ ∈ M₁, H.Adj w y₁ := by
          obtain ⟨u₀, hu₀⟩ := hM1ne
          obtain ⟨p⟩ := h1conn ⟨u₀, hM1_sub_C1 hu₀⟩ ⟨w, hwC1⟩
          have haux : ∀ {a b : ↥(C₁ : Set α)} (q : (H.induce (C₁ : Set α)).Walk a b),
              a.1 ∈ M₁ → b.1 = w → ∃ y₁ ∈ M₁, H.Adj w y₁ := by
            intro a b q
            induction q with
            | nil => intro ha hbw; exact (hw_notM1 (hbw ▸ ha)).elim
            | @cons a₁ b₁ c₁ hab _ ih =>
              intro ha₁ hcw
              by_cases hb₁w : b₁.1 = w
              · exact ⟨a₁.1, ha₁, hb₁w ▸ hab.symm⟩
              · rcases Finset.mem_union.mp (hM12_part ▸ Finset.mem_erase.mpr ⟨hb₁w, b₁.2⟩) with hb1 | hb2
                · exact ih hb1 hcw
                · exact (hM12_noEdge a₁.1 ha₁ b₁.1 hb2 hab).elim
          exact haux p hu₀ rfl
        have hM2_adj_w : ∃ y₂ ∈ M₂, H.Adj w y₂ := by
          obtain ⟨u₀, hu₀⟩ := hM2ne
          obtain ⟨p⟩ := h1conn ⟨u₀, hM2_sub_C1 hu₀⟩ ⟨w, hwC1⟩
          have haux : ∀ {a b : ↥(C₁ : Set α)} (q : (H.induce (C₁ : Set α)).Walk a b),
              a.1 ∈ M₂ → b.1 = w → ∃ y₂ ∈ M₂, H.Adj w y₂ := by
            intro a b q
            induction q with
            | nil => intro ha hbw; exact (hw_notM2 (hbw ▸ ha)).elim
            | @cons a₁ b₁ c₁ hab _ ih =>
              intro ha₁ hcw
              by_cases hb₁w : b₁.1 = w
              · exact ⟨a₁.1, ha₁, hb₁w ▸ hab.symm⟩
              · rcases Finset.mem_union.mp (hM12_part ▸ Finset.mem_erase.mpr ⟨hb₁w, b₁.2⟩) with hb1 | hb2
                · exact (hM12_noEdge b₁.1 hb1 a₁.1 ha₁ hab.symm).elim
                · exact ih hb2 hcw
          exact haux p hu₀ rfl
        by_cases hwv' : w = v'
        · -- `w = v'`: both `M₁` and `M₂` are clique components of `H - v'`!
          -- Bridge `Q_{M1}.reverse ++ [v'] ++ Q_{M2}` covers `C₁` in 1 path, PLUS `LvC2` = **2 paths**!
          subst hwv'
          have hM1_out : ∀ u ∈ M₁, ∀ z : α, H.Adj u z → z = w ∨ z ∈ M₁ := by
            intro u hu z hadj
            rcases h1out u (hM1_sub_C1 hu) z hadj with rfl | hzC1
            · exact (hw_notM1 ((hNv_C1 u (hM1_sub_C1 hu) hadj.symm) ▸ hu)).elim
            · by_cases hzw : z = w
              · exact Or.inl hzw
              · rcases Finset.mem_union.mp (hM12_part ▸ Finset.mem_erase.mpr ⟨hzw, hzC1⟩) with hz1 | hz2
                · exact Or.inr hz1
                · exact (hM12_noEdge u hu z hz2 hadj).elim
          have hM2_out : ∀ u ∈ M₂, ∀ z : α, H.Adj u z → z = w ∨ z ∈ M₂ := by
            intro u hu z hadj
            rcases h1out u (hM2_sub_C1 hu) z hadj with rfl | hzC1
            · exact (hw_notM2 ((hNv_C1 u (hM2_sub_C1 hu) hadj.symm) ▸ hu)).elim
            · by_cases hzw : z = w
              · exact Or.inl hzw
              · rcases Finset.mem_union.mp (hM12_part ▸ Finset.mem_erase.mpr ⟨hzw, hzC1⟩) with hz1 | hz2
                · exact (hM12_noEdge z hz1 u hu hadj.symm).elim
                · exact Or.inr hz2
          obtain ⟨y₁, hy₁, hwy₁⟩ := hM1_adj_w
          obtain ⟨y₂, hy₂, hwy₂⟩ := hM2_adj_w
          obtain ⟨_, hQM1ex⟩ := clique_cutComp_covers hpart hnoSep hM1ne hw_notM1 hM1_out hM1_cl
          obtain ⟨_, hQM2ex⟩ := clique_cutComp_covers hpart hnoSep hM2ne hw_notM2 hM2_out hM2_cl
          obtain ⟨QM1, hQM1, hQM1nd, hQM1ch, hQM1mem, hQM1h, hQM1l⟩ := hQM1ex y₁ hy₁
          obtain ⟨QM2, hQM2, hQM2nd, hQM2ch, hQM2mem, hQM2h, hQM2l⟩ := hQM2ex y₂ hy₂
          let L₁ : List α := QM1.reverse ++ (w :: QM2)
          have hQM1rev_ne : QM1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQM1
          have hL1ne : L₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hQM1rev_ne _
          have hL1nd : L₁.Nodup := by
            refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hQM1nd,
              List.nodup_cons.mpr ⟨fun hm => hw_notM2 ((hQM2mem w).mp hm), hQM2nd⟩, fun a ha b hb hab => ?_⟩
            subst hab
            have ha1 : a ∈ M₁ := (hQM1mem a).mp (List.mem_reverse.mp ha)
            rcases List.mem_cons.mp hb with rfl | ha2
            · exact hw_notM1 ha1
            · exact Finset.disjoint_left.mp hM12_disj ha1 ((hQM2mem a).mp ha2)
          have hL1ch : L₁.IsChain H.Adj := by
            have hwM2 : (w :: QM2).IsChain H.Adj := by
              refine isChain_append_adj_pc (List.isChain_singleton w) hQM2ch ?_
              intro _ _; rw [List.getLast_singleton, hQM2h]; exact hwy₂
            refine isChain_append_adj_pc (isChain_reverse_symm hQM1ch) hwM2 ?_
            intro _ _; rw [List.getLast_reverse, hQM1h, List.head_cons]; exact hwy₁.symm
          have hL1mem : ∀ z, z ∈ L₁ ↔ z ∈ C₁ := fun z => by
            simp only [L₁, List.mem_append, List.mem_reverse, List.mem_cons, hQM1mem z, hQM2mem z]
            constructor
            · rintro (hz1 | rfl | hz2)
              · exact hM1_sub_C1 hz1
              · exact hwC1
              · exact hM2_sub_C1 hz2
            · intro hzC1
              by_cases hzw : z = w
              · exact Or.inr (Or.inl hzw)
              · rcases Finset.mem_union.mp (hM12_part ▸ Finset.mem_erase.mpr ⟨hzw, hzC1⟩) with hz1 | hz2
                · exact Or.inl hz1
                · exact Or.inr (Or.inr hz2)
          have hL1h : L₁.head hL1ne ∈ A := by
            dsimp only [L₁]; rw [List.head_append_of_ne_nil hQM1rev_ne, List.head_reverse]; exact hQM1l
          have hL1l : L₁.getLast hL1ne ∈ A := by
            dsimp only [L₁]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hQM2]; exact hQM2l
          refine ⟨[L₁, LvC2], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            refine List.nodup_append.mpr ⟨hL1nd, hLvC2nd, fun a ha b hb hab => ?_⟩
            subst hab
            have ha1 : a ∈ C₁ := (hL1mem a).mp ha
            rcases Finset.mem_insert.mp ((hLvC2mem a).mp hb) with rfl | ha2
            · exact hv1 ha1
            · exact Finset.disjoint_left.mp h12dj ha1 ha2
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, hL1mem z, hLvC2mem z]
            by_cases hzv : z = v
            · exact Or.inr (Finset.mem_insert.mpr (Or.inl hzv))
            · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
              · exact Or.inl hz1
              · exact Or.inr (Finset.mem_insert_of_mem hz2)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
            rcases hP with rfl | rfl
            · exact ⟨hL1ne, hL1ch, hL1h, hL1l⟩
            · exact ⟨hLvC2ne, hLvC2ch, hLvC2h, hLvC2l⟩
        · -- `w ≠ v'`: WLOG `v' ∈ M_a`, `M_b` is the other clique (`M_b — w — M_a — v' — v — C₂`)!
          have h3chain : ∀ (Ma Mb : Finset α),
              Ma.Nonempty → Mb.Nonempty → v' ∈ Ma → w ∉ Ma → w ∉ Mb → Disjoint Ma Mb →
              Ma ∪ Mb = C₁.erase w →
              (∀ u ∈ Ma, ∀ z ∈ Mb, ¬H.Adj u z) →
              (∀ u ∈ Ma, ∀ z ∈ Ma, u ≠ z → H.Adj u z) →
              (∀ u ∈ Mb, ∀ z ∈ Mb, u ≠ z → H.Adj u z) →
              (∃ y_a ∈ Ma, H.Adj w y_a) → (∃ y_b ∈ Mb, H.Adj w y_b) →
              ∃ Ps : List (List α),
                Ps.length ≤ k ∧ Ps.flatten.Nodup ∧ (∀ z : α, z ∈ Ps.flatten) ∧
                (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
            intro Ma Mb _ hMbne hv'Ma hwMa hwMb hMab_dj hMab_part hMab_no hMacl hMbcl hy_a_ex hy_b_ex
            have hMa_sub : Ma ⊆ C₁ := fun u hu => (Finset.mem_erase.mp (hMab_part ▸ Finset.mem_union_left Mb hu)).2
            have hMb_sub : Mb ⊆ C₁ := fun u hu => (Finset.mem_erase.mp (hMab_part ▸ Finset.mem_union_right Ma hu)).2
            have hMb_out : ∀ u ∈ Mb, ∀ z : α, H.Adj u z → z = w ∨ z ∈ Mb := by
              intro u hu z hadj
              rcases h1out u (hMb_sub hu) z hadj with rfl | hzC1
              · have huv' := hNv_C1 u (hMb_sub hu) hadj.symm
                exact (Finset.disjoint_left.mp hMab_dj hv'Ma (huv' ▸ hu)).elim
              · by_cases hzw : z = w
                · exact Or.inl hzw
                · rcases Finset.mem_union.mp (hMab_part ▸ Finset.mem_erase.mpr ⟨hzw, hzC1⟩) with hza | hzb
                  · exact (hMab_no z hza u hu hadj.symm).elim
                  · exact Or.inr hzb
            obtain ⟨y_b, hy_b, hwy_b⟩ := hy_b_ex
            obtain ⟨_, hQMb_ex⟩ := clique_cutComp_covers hpart hnoSep hMbne hwMb hMb_out hMbcl
            obtain ⟨Q_Mb, hQMb, hQMbnd, hQMbch, hQMbmem, hQMb_h, hQMb_l⟩ := hQMb_ex y_b hy_b
            have hMa_disj_C2 : Disjoint Ma C₂ := Finset.disjoint_of_subset_left hMa_sub h12dj
            have hMb_disj_C2 : Disjoint Mb C₂ := Finset.disjoint_of_subset_left hMb_sub h12dj
            have hw_notC2 : w ∉ C₂ := Finset.disjoint_left.mp h12dj hwC1
            have hw_nev : w ≠ v := fun h => hv1 (h ▸ hwC1)
            -- Helper: given a nonempty chain `P_a` covering `S_a ⊆ Ma` with `w ~ P_a.head` and `P_a.getLast = v'`,
            -- build `L := Q_Mb.reverse ++ [w] ++ P_a ++ [v] ++ Q₂`!
            have hbuild3 : ∀ (S_a : Finset α) (P_a : List α) (hPa : P_a ≠ []),
                S_a ⊆ Ma → P_a.Nodup → P_a.IsChain H.Adj → (∀ z, z ∈ P_a ↔ z ∈ S_a) →
                H.Adj w (P_a.head hPa) → P_a.getLast hPa = v' →
                ∃ (L : List α) (hL : L ≠ []),
                  L.Nodup ∧ L.IsChain H.Adj ∧
                  (∀ z, z ∈ L ↔ z ∈ Mb ∨ z = w ∨ z ∈ S_a ∨ z = v ∨ z ∈ C₂) ∧
                  L.head hL ∈ A ∧ L.getLast hL ∈ A := by
              intro S_a P_a hPa hSaSub hPand hPach hPamem hwPa hPav'
              let L : List α := (Q_Mb.reverse ++ [w]) ++ (P_a ++ (v :: Q₂))
              have hQMbrev : Q_Mb.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQMb
              have hL1ne : Q_Mb.reverse ++ [w] ≠ [] := List.append_ne_nil_of_left_ne_nil hQMbrev _
              have hL2ne : P_a ++ (v :: Q₂) ≠ [] := List.append_ne_nil_of_left_ne_nil hPa _
              have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hL1ne _
              have hLnd : L.Nodup := by
                have h1 : (Q_Mb.reverse ++ [w]).Nodup := List.nodup_append.mpr
                  ⟨List.nodup_reverse.mpr hQMbnd, List.nodup_singleton w, fun a ha b hb hab => by
                    subst hab; rw [List.mem_singleton.mp hb] at ha; exact hwMb ((hQMbmem w).mp (List.mem_reverse.mp ha))⟩
                have h2 : (v :: Q₂).Nodup := List.nodup_cons.mpr ⟨fun hm => hv2 ((hQ2mem v).mp hm), hQ2nd⟩
                have h3 : (P_a ++ (v :: Q₂)).Nodup := List.nodup_append.mpr ⟨hPand, h2, fun a ha b hb hab => by
                  subst hab
                  have haMa : a ∈ Ma := hSaSub ((hPamem a).mp ha)
                  rcases List.mem_cons.mp hb with rfl | haC2
                  · exact hv1 (hMa_sub haMa)
                  · exact Finset.disjoint_left.mp hMa_disj_C2 haMa ((hQ2mem a).mp haC2)⟩
                refine List.nodup_append.mpr ⟨h1, h3, fun a ha b hb hab => ?_⟩
                subst hab
                rcases List.mem_append.mp ha with haMb | haw
                · have haMb' : a ∈ Mb := (hQMbmem a).mp (List.mem_reverse.mp haMb)
                  rcases List.mem_append.mp hb with haPa | havQ
                  · exact Finset.disjoint_left.mp hMab_dj (hSaSub ((hPamem a).mp haPa)) haMb'
                  · rcases List.mem_cons.mp havQ with rfl | haC2
                    · exact hv1 (hMb_sub haMb')
                    · exact Finset.disjoint_left.mp hMb_disj_C2 haMb' ((hQ2mem a).mp haC2)
                · rw [List.mem_singleton.mp haw] at hb
                  rcases List.mem_append.mp hb with hwPa | hwvQ
                  · exact hwMa (hSaSub ((hPamem w).mp hwPa))
                  · rcases List.mem_cons.mp hwvQ with hwEq | hwC2
                    · exact hw_nev hwEq
                    · exact hw_notC2 ((hQ2mem w).mp hwC2)
              have hLch : L.IsChain H.Adj := by
                have hc1 : (Q_Mb.reverse ++ [w]).IsChain H.Adj := by
                  refine isChain_append_adj_pc (isChain_reverse_symm hQMbch) (List.isChain_singleton w) ?_
                  intro _ _; rw [List.getLast_reverse, hQMb_h, List.head_singleton]; exact hwy_b.symm
                have hc2 : (v :: Q₂).IsChain H.Adj := by
                  refine isChain_append_adj_pc (List.isChain_singleton v) hQ2ch ?_
                  intro _ _; rw [List.getLast_singleton, hQ2h]; exact hvx₂
                have hc3 : (P_a ++ (v :: Q₂)).IsChain H.Adj := by
                  refine isChain_append_adj_pc hPach hc2 ?_
                  intro _ _; rw [hPav', List.head_cons]; exact hvv'.symm
                refine isChain_append_adj_pc hc1 hc3 ?_
                intro _ _
                rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
                  List.head_append_of_ne_nil hPa]
                exact hwPa
              have hLmem : ∀ z, z ∈ L ↔ z ∈ Mb ∨ z = w ∨ z ∈ S_a ∨ z = v ∨ z ∈ C₂ := fun z => by
                simp only [L, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false,
                  hQMbmem z, hPamem z, hQ2mem z]
                exact ⟨fun h => by rcases h with (h1 | h2) | (h3 | (h4 | h5))
                                   · exact Or.inl h1
                                   · exact Or.inr (Or.inl h2)
                                   · exact Or.inr (Or.inr (Or.inl h3))
                                   · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
                                   · exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
                       fun h => by rcases h with h1 | h2 | h3 | h4 | h5
                                   · exact Or.inl (Or.inl h1)
                                   · exact Or.inl (Or.inr h2)
                                   · exact Or.inr (Or.inl h3)
                                   · exact Or.inr (Or.inr (Or.inl h4))
                                   · exact Or.inr (Or.inr (Or.inr h5))⟩
              have hLh : L.head hLne ∈ A := by
                dsimp only [L]
                rw [List.head_append_of_ne_nil hL1ne, List.head_append_of_ne_nil hQMbrev, List.head_reverse]
                exact hQMb_l
              have hLl : L.getLast hLne ∈ A := by
                dsimp only [L]
                rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                  List.getLast_cons hQ2]
                exact hQ2l
              exact ⟨L, hLne, hLnd, hLch, hLmem, hLh, hLl⟩
            by_cases hex_ne : ∃ y_a ∈ Ma, y_a ≠ v' ∧ H.Adj w y_a
            · obtain ⟨y_a, hy_a, hy_ne, hwy_a⟩ := hex_ne
              obtain ⟨P_a, hPa, hPand, hPach, hPamem, hPah, hPal⟩ := clique_chain_between hMacl hy_a hv'Ma hy_ne
              obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
                hbuild3 Ma P_a hPa (Finset.Subset.refl _) hPand hPach hPamem (hPah ▸ hwy_a) hPal
              refine ⟨[L], by simp; omega, by simpa using hLnd, fun z => ?_, fun P hP => ?_⟩
              · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hLmem z]
                by_cases hzv : z = v
                · exact Or.inr (Or.inr (Or.inr (Or.inl hzv)))
                · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
                  · by_cases hzw : z = w
                    · exact Or.inr (Or.inl hzw)
                    · rcases Finset.mem_union.mp (hMab_part ▸ Finset.mem_erase.mpr ⟨hzw, hz1⟩) with hza | hzb
                      · exact Or.inr (Or.inr (Or.inl hza))
                      · exact Or.inl hzb
                  · exact Or.inr (Or.inr (Or.inr (Or.inr hz2)))
              · rw [List.mem_singleton.mp hP]; exact ⟨hL, hLch, hLh, hLl⟩
            · -- `N_{Ma}(w) = {v'}`!
              push Not at hex_ne
              obtain ⟨y_a, hy_a, hwy_a⟩ := hy_a_ex
              have hy_eq : y_a = v' := by by_contra hne; exact hex_ne y_a hy_a hne hwy_a
              have hwv'_adj : H.Adj w v' := hy_eq ▸ hwy_a
              obtain ⟨L, hL, hLnd, hLch, hLmem, hLh, hLl⟩ :=
                hbuild3 {v'} [v'] (List.cons_ne_nil _ _) (Finset.singleton_subset_iff.mpr hv'Ma)
                  (List.nodup_singleton v') (List.isChain_singleton v') (fun z => by simp) hwv'_adj rfl
              by_cases hMa1 : Ma = {v'}
              · refine ⟨[L], by simp; omega, by simpa using hLnd, fun z => ?_, fun P hP => ?_⟩
                · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hLmem z]
                  by_cases hzv : z = v
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hzv)))
                  · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
                    · by_cases hzw : z = w
                      · exact Or.inr (Or.inl hzw)
                      · rcases Finset.mem_union.mp (hMab_part ▸ Finset.mem_erase.mpr ⟨hzw, hz1⟩) with hza | hzb
                        · rw [hMa1] at hza; exact Or.inr (Or.inr (Or.inl hza))
                        · exact Or.inl hzb
                    · exact Or.inr (Or.inr (Or.inr (Or.inr hz2)))
                · rw [List.mem_singleton.mp hP]; exact ⟨hL, hLch, hLh, hLl⟩
              · let Ma' : Finset α := Ma.erase v'
                have hMa'ne : Ma'.Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hMa1
                  refine Finset.Subset.antisymm (fun z hz => ?_) (Finset.singleton_subset_iff.mpr hv'Ma)
                  by_contra hne
                  have : z ∈ Ma' := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hz⟩
                  rw [hemp] at this; exact Finset.notMem_empty z this
                have hMa'_out : ∀ u ∈ Ma', ∀ z : α, H.Adj u z → z = v' ∨ z ∈ Ma' := by
                  intro u hu z hadj
                  have huMa : u ∈ Ma := (Finset.mem_erase.mp hu).2
                  have hu_nev' : u ≠ v' := (Finset.mem_erase.mp hu).1
                  rcases h1out u (hMa_sub huMa) z hadj with rfl | hzC1
                  · exact (hu_nev' (hNv_C1 u (hMa_sub huMa) hadj.symm)).elim
                  · by_cases hzw : z = w
                    · exact (hex_ne u huMa hu_nev' (hzw ▸ hadj.symm)).elim
                    · rcases Finset.mem_union.mp (hMab_part ▸ Finset.mem_erase.mpr ⟨hzw, hzC1⟩) with hza | hzb
                      · by_cases hzv' : z = v'
                        · exact Or.inl hzv'
                        · exact Or.inr (Finset.mem_erase.mpr ⟨hzv', hza⟩)
                      · exact (hMab_no u huMa z hzb hadj).elim
                have hMa'_cl : ∀ u ∈ Ma', ∀ z ∈ Ma', u ≠ z → H.Adj u z :=
                  fun u hu z hz => hMacl u (Finset.mem_erase.mp hu).2 z (Finset.mem_erase.mp hz).2
                obtain ⟨⟨P_a', hPa', hPa'nd, hPa'ch, hPa'mem, hPa'h, hPa'l⟩, _⟩ :=
                  clique_cutComp_covers hpart hnoSep hMa'ne (Finset.notMem_erase v' Ma) hMa'_out hMa'_cl
                refine ⟨[L, P_a'], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
                · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                  refine List.nodup_append.mpr ⟨hLnd, hPa'nd, fun a ha b hb hab => ?_⟩
                  subst hab
                  have haMa' : a ∈ Ma' := (hPa'mem a).mp hb
                  have haMa : a ∈ Ma := (Finset.mem_erase.mp haMa').2
                  rcases (hLmem a).mp ha with haMb | rfl | ha_v' | rfl | haC2
                  · exact Finset.disjoint_left.mp hMab_dj haMa haMb
                  · exact hwMa haMa
                  · exact (Finset.mem_erase.mp haMa').1 (Finset.mem_singleton.mp ha_v')
                  · exact hv1 (hMa_sub haMa)
                  · exact Finset.disjoint_left.mp hMa_disj_C2 haMa haC2
                · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, hLmem z, hPa'mem z]
                  by_cases hzv : z = v
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hzv))))
                  · rcases Finset.mem_union.mp (h12part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hz1 | hz2
                    · by_cases hzw : z = w
                      · exact Or.inl (Or.inr (Or.inl hzw))
                      · rcases Finset.mem_union.mp (hMab_part ▸ Finset.mem_erase.mpr ⟨hzw, hz1⟩) with hza | hzb
                        · by_cases hzv' : z = v'
                          · exact Or.inl (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr hzv'))))
                          · exact Or.inr (Finset.mem_erase.mpr ⟨hzv', hza⟩)
                        · exact Or.inl (Or.inl hzb)
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hz2))))
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
                  rcases hP with rfl | rfl
                  · exact ⟨hL, hLch, hLh, hLl⟩
                  · exact ⟨hPa', hPa'ch, hPa'h, hPa'l⟩
          have hv'_in_er : v' ∈ C₁.erase w := Finset.mem_erase.mpr ⟨Ne.symm hwv', hv'C1⟩
          rcases Finset.mem_union.mp (hM12_part ▸ hv'_in_er) with hv'M1 | hv'M2
          · exact h3chain M₁ M₂ hM1ne hM2ne hv'M1 hw_notM1 hw_notM2 hM12_disj hM12_part
              hM12_noEdge hM1_cl hM2_cl hM1_adj_w hM2_adj_w
          · exact h3chain M₂ M₁ hM2ne hM1ne hv'M2 hw_notM2 hw_notM1 hM12_disj.symm
              (Finset.union_comm M₂ M₁ ▸ hM12_part) (fun u hu z hz h => hM12_noEdge z hz u hu h.symm)
              hM2_cl hM1_cl hM2_adj_w hM1_adj_w
      · -- `C₁.card = 2`: Impossible since `H[C₁]` is connected with `α(C₁) = 2`!
        obtain ⟨u, w, huw, hC1eq⟩ := Finset.card_eq_two.mp hC1eq2
        have hu1 : u ∈ C₁ := hC1eq ▸ Finset.mem_insert_self u _
        have hw1 : w ∈ C₁ := hC1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        obtain ⟨p⟩ := h1conn ⟨u, hu1⟩ ⟨w, hw1⟩
        have huw_adj : H.Adj u w := by
          cases p with
          | nil => exact (huw rfl).elim
          | @cons _ z _ huz _ =>
            have hzw : z.1 = w := by
              have hm : z.1 ∈ ({u, w} : Finset α) := hC1eq ▸ z.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left (fun h => huz.ne (Subtype.ext h.symm))
            exact hzw ▸ huz
        have hC1_cl : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → H.Adj a b := fun a ha b hb hab => by
          rw [hC1eq] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact huw_adj
          · exact huw_adj.symm
          · exact (hab rfl).elim
        obtain ⟨I, hIC, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H C₁
        rw [hα1] at hIc
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
        exact (hIind ha hb hab (hC1_cl a (hIC ha) b (hIC hb) hab)).elim
  -- Now dispatch the 3 cases of `(finsetAlpha H C_a, finsetAlpha H Rem)`!
  by_cases hRem1 : finsetAlpha H Rem = 1
  · by_cases hCa1 : finsetAlpha H C_a = 1
    · exact htwo_cliques C_a Rem hCane hRemne hCa_notv hRem_notv hCaRem_disj hCaRem_part hCa_out hRem_out
        (isClique_of_finsetAlpha_le_one (by omega)) (isClique_of_finsetAlpha_le_one (by omega))
    · have hCa2 : finsetAlpha H C_a = 2 := by omega
      have hkEq3 : k = 3 := by omega
      exact h21_case C_a Rem hkEq3 hCane hRemne hCa_notv hRem_notv hCaRem_disj hCaRem_part
        hCaConn hCa2 hRem1 hCa_out hRem_out
  · -- `finsetAlpha H Rem = 2` and `finsetAlpha H C_a = 1`, `k = 3`!
    have hRem2 : finsetAlpha H Rem = 2 := by omega
    have hCa1 : finsetAlpha H C_a = 1 := by omega
    have hkEq3 : k = 3 := by omega
    by_cases hRem_conn : (H.induce (Rem : Set α)).Connected
    · exact h21_case Rem C_a hkEq3 hRemne hCane hRem_notv hCa_notv hCaRem_disj.symm
        (Finset.union_comm Rem C_a ▸ hCaRem_part) hRem_conn hRem2 hCa1 hRem_out hCa_out
    · -- `Rem` is disconnected → splits into TWO cliques `C_b` and `C_c` (3 cliques total: `C_a, C_b, C_c`)!
      obtain ⟨C_b, hCbne, hCcne, hCbSub, _, hCb_noEdge_Cc⟩ :=
        exists_component_split_of_not_connected hRemne hRem_conn
      let C_c : Finset α := Rem \ C_b
      have hCbCc_disj : Disjoint C_b C_c := Finset.disjoint_sdiff
      have hCbCc_part : C_b ∪ C_c = Rem := Finset.union_sdiff_of_subset hCbSub
      have hα_bc : finsetAlpha H C_b + finsetAlpha H C_c ≤ 2 := by
        have h1 := finsetAlpha_add_le_of_noEdge hCbCc_disj hCb_noEdge_Cc
        rw [hCbCc_part, hRem2] at h1; exact h1
      have hCa_cl : ∀ u ∈ C_a, ∀ w ∈ C_a, u ≠ w → H.Adj u w := isClique_of_finsetAlpha_le_one (by omega)
      have hCb_cl : ∀ u ∈ C_b, ∀ w ∈ C_b, u ≠ w → H.Adj u w :=
        isClique_of_finsetAlpha_le_one (S := C_b) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := C_c) hCcne; omega)
      have hCc_cl : ∀ u ∈ C_c, ∀ w ∈ C_c, u ≠ w → H.Adj u w :=
        isClique_of_finsetAlpha_le_one (S := C_c) (by have := finsetAlpha_pos_of_nonempty (H := H) (S := C_b) hCbne; omega)
      have hv_notCb : v ∉ C_b := fun h => hRem_notv (hCbSub h)
      have hv_notCc : v ∉ C_c := fun h => hRem_notv (Finset.mem_sdiff.mp h).1
      have hCb_out : ∀ u ∈ C_b, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C_b := by
        intro u hu w hadj
        rcases hRem_out u (hCbSub hu) w hadj with rfl | hwR
        · exact Or.inl rfl
        · rcases Finset.mem_union.mp (hCbCc_part ▸ hwR) with hwb | hwc
          · exact Or.inr hwb
          · exact (hCb_noEdge_Cc u hu w hwc hadj).elim
      have hCc_out : ∀ u ∈ C_c, ∀ w : α, H.Adj u w → w = v ∨ w ∈ C_c := by
        intro u hu w hadj
        rcases hRem_out u (Finset.mem_sdiff.mp hu).1 w hadj with rfl | hwR
        · exact Or.inl rfl
        · rcases Finset.mem_union.mp (hCbCc_part ▸ hwR) with hwb | hwc
          · exact (hCb_noEdge_Cc w hwb u hu hadj.symm).elim
          · exact Or.inr hwc
      obtain ⟨xa, hxa, hvxa⟩ := hex_adj_v v C_a hCane hCa_notv hCa_out
      obtain ⟨xb, hxb, hvxb⟩ := hex_adj_v v C_b hCbne hv_notCb hCb_out
      obtain ⟨_, hQa_ex⟩ := clique_cutComp_covers hpart hnoSep hCane hCa_notv hCa_out hCa_cl
      obtain ⟨_, hQb_ex⟩ := clique_cutComp_covers hpart hnoSep hCbne hv_notCb hCb_out hCb_cl
      obtain ⟨⟨Pc, hPc, hPcnd, hPcch, hPcmem, hPch, hPcl⟩, _⟩ :=
        clique_cutComp_covers hpart hnoSep hCcne hv_notCc hCc_out hCc_cl
      obtain ⟨Qa, hQa, hQand, hQach, hQamem, hQah, hQal⟩ := hQa_ex xa hxa
      obtain ⟨Qb, hQb, hQbnd, hQbch, hQbmem, hQbh, hQbl⟩ := hQb_ex xb hxb
      -- Bridge `C_a` and `C_b` through `v`, PLUS `Pc` → **2 paths (`≤ 3`)**!!
      let Lab : List α := Qa.reverse ++ (v :: Qb)
      have hQarev : Qa.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hQa
      have hLab_ne : Lab ≠ [] := List.append_ne_nil_of_left_ne_nil hQarev _
      have hCaCb_disj : Disjoint C_a C_b := Finset.disjoint_of_subset_right hCbSub hCaRem_disj
      have hCaCc_disj : Disjoint C_a C_c := Finset.disjoint_of_subset_right Finset.sdiff_subset hCaRem_disj
      have hLab_nd : Lab.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hQand,
          List.nodup_cons.mpr ⟨fun hm => hv_notCb ((hQbmem v).mp hm), hQbnd⟩, fun a ha b hb hab => ?_⟩
        subst hab
        have haa : a ∈ C_a := (hQamem a).mp (List.mem_reverse.mp ha)
        rcases List.mem_cons.mp hb with rfl | hab'
        · exact hCa_notv haa
        · exact Finset.disjoint_left.mp hCaCb_disj haa ((hQbmem a).mp hab')
      have hLab_ch : Lab.IsChain H.Adj := by
        have hvQb : (v :: Qb).IsChain H.Adj := by
          refine isChain_append_adj_pc (List.isChain_singleton v) hQbch ?_
          intro _ _; rw [List.getLast_singleton, hQbh]; exact hvxb
        refine isChain_append_adj_pc (isChain_reverse_symm hQach) hvQb ?_
        intro _ _; rw [List.getLast_reverse, hQah, List.head_cons]; exact hvxa.symm
      have hLab_h : Lab.head hLab_ne ∈ A := by
        dsimp only [Lab]; rw [List.head_append_of_ne_nil hQarev, List.head_reverse]; exact hQal
      have hLab_l : Lab.getLast hLab_ne ∈ A := by
        dsimp only [Lab]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hQb]; exact hQbl
      refine ⟨[Lab, Pc], by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨hLab_nd, hPcnd, fun a ha b hb hab => ?_⟩
        subst hab
        have hac : a ∈ C_c := (hPcmem a).mp hb
        simp only [Lab, List.mem_append, List.mem_reverse, List.mem_cons] at ha
        rcases ha with haa | rfl | hab'
        · exact Finset.disjoint_left.mp hCaCc_disj ((hQamem a).mp haa) hac
        · exact hv_notCc hac
        · exact Finset.disjoint_left.mp hCbCc_disj ((hQbmem a).mp hab') hac
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
          Lab, List.mem_reverse, List.mem_cons, hQamem z, hQbmem z, hPcmem z]
        by_cases hzv : z = v
        · exact Or.inl (Or.inr (Or.inl hzv))
        · rcases Finset.mem_union.mp (hCaRem_part ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) with hza | hzR
          · exact Or.inl (Or.inl hza)
          · rcases Finset.mem_union.mp (hCbCc_part ▸ hzR) with hzb | hzc
            · exact Or.inl (Or.inr (Or.inr hzb))
            · exact Or.inr hzc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact ⟨hLab_ne, hLab_ch, hLab_h, hLab_l⟩
        · exact ⟨hPc, hPcch, hPch, hPcl⟩

/-! ### Section 3: Main Theorem `goodEndpoint_pathCover` (Arbitrary Finite Graph, `k ≤ 3`) -/

/-- **Universal Good-Endpoint Path Cover Theorem (`k ≤ 3`)**:
Let `H` be ANY finite simple graph covered by `A ∪ Q₀ = V(H)` such that:
1. `α(H) ≤ k` with `k ≤ 3`,
2. `α(Q₀) ≤ min 2 k`,
3. no vertex set `X` of size `≤ 2` separates any `q ∈ Q₀ \ X` from `A \ X` in `H`.

Then `V(H)` partitions into `Ps.length ≤ k` vertex-disjoint paths whose BOTH endpoints all lie
in `A`. -/
theorem goodEndpoint_pathCover
    {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    {k : ℕ} (hk3 : k ≤ 3)
    (hαH : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ k)
    (hαQ : ∀ I : Finset α, I ⊆ Q₀ → H.IsIndepSet (I : Set α) → I.card ≤ min 2 k)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩) :
    ∃ Ps : List (List α),
      Ps.length ≤ k ∧
      Ps.flatten.Nodup ∧
      (∀ v : α, v ∈ Ps.flatten) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
  classical
  -- Induction on `n = Fintype.card α` (disconnecting splits into strictly smaller components with smaller `k`!).
  by_cases hemp : IsEmpty α
  · exact ⟨[], by simp, by simp, fun v => (hemp.false v).elim, by simp⟩
  have hne : Nonempty α := not_isEmpty_iff.mp hemp
  by_cases hconn : H.Connected
  · exact goodEndpoint_pathCover_connected H hconn hpart hk3 hαH hαQ hnoSep
  -- Helper: restrict `(H, A, Q₀)` to any connected component `D ⊆ Finset.univ` (`D.Nonempty`, no edges leaving `D`)!
  have hcomp_cover : ∀ (D : Finset α), D.Nonempty → (H.induce (D : Set α)).Connected →
      (∀ u ∈ D, ∀ w : α, H.Adj u w → w ∈ D) →
      ∃ Ps : List (List α),
        Ps.length ≤ finsetAlpha H D ∧
        Ps.flatten.Nodup ∧
        (∀ z, z ∈ Ps.flatten ↔ z ∈ D) ∧
        (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain H.Adj ∧ P.head hP ∈ A ∧ P.getLast hP ∈ A) := by
    intro D _ hDconn hDclosed
    let HD := H.induce (D : Set α)
    let AD : Finset ↥(D : Set α) := Finset.univ.filter (fun u => u.1 ∈ A)
    let QD : Finset ↥(D : Set α) := Finset.univ.filter (fun u => u.1 ∈ Q₀)
    have hpartD : AD ∪ QD = Finset.univ := by
      ext u; simp only [AD, QD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ u.1)
    have hkD_le : finsetAlpha H D ≤ 3 := by
      obtain ⟨I, _, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H D
      have := hαH I hIind; omega
    have hαHD : ∀ I : Finset ↥(D : Set α), HD.IsIndepSet (I : Set ↥(D : Set α)) → I.card ≤ finsetAlpha H D := by
      intro I hIind
      have himg_sub : I.image Subtype.val ⊆ D := fun a ha => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
      have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
        intro a ha b hb hne' hab
        obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        exact hIind hxI hyI (fun h => hne' (congrArg Subtype.val h)) hab
      have hle := card_le_finsetAlpha himg_sub himg
      rwa [Finset.card_image_of_injective I Subtype.val_injective] at hle
    have hαQD : ∀ I : Finset ↥(D : Set α), I ⊆ QD → HD.IsIndepSet (I : Set ↥(D : Set α)) →
        I.card ≤ min 2 (finsetAlpha H D) := by
      intro I hIQ hIind
      have h1 := hαHD I hIind
      have himg_sub : I.image Subtype.val ⊆ Q₀ := fun a ha => by
        obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp (hIQ hxI)).2
      have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
        intro a ha b hb hne' hab
        obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        exact hIind hxI hyI (fun h => hne' (congrArg Subtype.val h)) hab
      have h2 := hαQ (I.image Subtype.val) himg_sub himg
      rw [Finset.card_image_of_injective I Subtype.val_injective] at h2
      omega
    have hnoSepD : ∀ X : Finset ↥(D : Set α), X.card ≤ 2 → ∀ q ∈ QD, ∀ hqX : q ∉ X,
        ∃ a ∈ AD, ∃ haX : a ∉ X,
          (HD.induce ((X : Set ↥(D : Set α))ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩ := by
      intro X hX2 q hqQD hqX
      let XG : Finset α := X.image Subtype.val
      have hXG2 : XG.card ≤ 2 := by rw [Finset.card_image_of_injective X Subtype.val_injective]; exact hX2
      have hqQ0 : q.1 ∈ Q₀ := (Finset.mem_filter.mp hqQD).2
      have hq_notXG : q.1 ∉ XG := fun hm => by
        obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hm; exact hqX (Subtype.ext hxq ▸ hxX)
      obtain ⟨a, haA, ha_notXG, ⟨p⟩⟩ := hnoSep XG hXG2 q.1 hqQ0 hq_notXG
      have hwalk : ∀ {x y : ↥((XG : Set α)ᶜ)} (w : (H.induce ((XG : Set α)ᶜ)).Walk x y)
          (hxD : x.1 ∈ D),
          ∃ hyD : y.1 ∈ D,
            (HD.induce ((X : Set ↥(D : Set α))ᶜ)).Reachable
              ⟨⟨x.1, hxD⟩, fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
              ⟨⟨y.1, hyD⟩, fun hyX => y.2 (Finset.mem_image.mpr ⟨_, hyX, rfl⟩)⟩ := by
        intro x y w
        induction w with
        | nil => intro hxD; exact ⟨hxD, SimpleGraph.Reachable.refl _⟩
        | @cons x₁ y₁ z₁ hxy _ ih =>
          intro hx₁D
          have hy₁D : y₁.1 ∈ D := hDclosed x₁.1 hx₁D y₁.1 hxy
          obtain ⟨hz₁D, hr⟩ := ih hy₁D
          have hstep : (HD.induce ((X : Set ↥(D : Set α))ᶜ)).Adj
              ⟨⟨x₁.1, hx₁D⟩, fun hxX => x₁.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
              ⟨⟨y₁.1, hy₁D⟩, fun hyX => y₁.2 (Finset.mem_image.mpr ⟨_, hyX, rfl⟩)⟩ := hxy
          exact ⟨hz₁D, hstep.reachable.trans hr⟩
      obtain ⟨haD, hr⟩ := hwalk p q.2
      exact ⟨⟨a, haD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA⟩,
        fun haX => ha_notXG (Finset.mem_image.mpr ⟨_, haX, rfl⟩), hr⟩
    obtain ⟨PsSub, hPsLen, hPsNd, hPsCov, hPsPr⟩ :=
      goodEndpoint_pathCover_connected HD hDconn hpartD hkD_le hαHD hαQD hnoSepD
    let Ps : List (List α) := PsSub.map (List.map Subtype.val)
    have hflat_eq : Ps.flatten = PsSub.flatten.map Subtype.val := by
      have haux : ∀ L : List (List ↥(D : Set α)), (L.map (List.map Subtype.val)).flatten = L.flatten.map Subtype.val := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      exact haux PsSub
    refine ⟨Ps, by simp [Ps, hPsLen], by rw [hflat_eq]; exact hPsNd.map Subtype.val_injective, fun z => ?_, fun P hP => ?_⟩
    · rw [hflat_eq]
      constructor
      · intro hm; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2
      · intro hzD; exact List.mem_map.mpr ⟨⟨z, hzD⟩, hPsCov ⟨z, hzD⟩, rfl⟩
    · obtain ⟨Psub, hPsub, rfl⟩ := List.mem_map.mp hP
      obtain ⟨hPsub_ne, hPsub_ch, hPsub_h, hPsub_l⟩ := hPsPr Psub hPsub
      have hPne : Psub.map Subtype.val ≠ [] := fun h => hPsub_ne (List.map_eq_nil_iff.mp h)
      have hPch : (Psub.map Subtype.val).IsChain H.Adj := by
        have haux : ∀ (M : List ↥(D : Set α)), M.IsChain HD.Adj → (M.map Subtype.val).IsChain H.Adj := by
          intro M; induction M with
          | nil => intro _; exact List.isChain_nil
          | cons a t ih =>
            intro hM; cases t with
            | nil => exact List.isChain_singleton _
            | cons b s =>
              have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hM
              exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
        exact haux Psub hPsub_ch
      refine ⟨hPne, hPch, ?_, ?_⟩
      · rw [List.head_map]; exact (Finset.mem_filter.mp hPsub_h).2
      · rw [List.getLast_map]; exact (Finset.mem_filter.mp hPsub_l).2
  -- Since `H` is disconnected and `α(H) ≤ k ≤ 3`, `H` has EITHER 2 or 3 connected components!
  have huniv_not : ¬(H.induce ((Finset.univ : Finset α) : Set α)).Connected := by
    intro hc; apply hconn
    have : Nonempty α := hne
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hc ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩
    have hlift : ∀ {x y : ↥((Finset.univ : Finset α) : Set α)}
        (q : (H.induce ((Finset.univ : Finset α) : Set α)).Walk x y), H.Reachable x.1 y.1 := by
      intro x y q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ y₁ z₁ hxy _ ih => exact (SimpleGraph.Adj.reachable (G := H) hxy).trans ih
    exact hlift p
  obtain ⟨D₁, hD1ne, hRemne, _, hD1conn, hD1_noEdge⟩ :=
    exists_component_split_of_not_connected Finset.univ_nonempty huniv_not
  let Rem : Finset α := Finset.univ \ D₁
  have hD1_closed : ∀ u ∈ D₁, ∀ w : α, H.Adj u w → w ∈ D₁ := fun u hu w hadj => by
    by_contra hnot; exact hD1_noEdge u hu w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩) hadj
  have hRem_closed : ∀ u ∈ Rem, ∀ w : α, H.Adj u w → w ∈ Rem := fun u hu w hadj => by
    by_contra hnot
    have hwD1 : w ∈ D₁ := by
      by_contra hnot1; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot1⟩)
    exact hD1_noEdge w hwD1 u hu hadj.symm
  have hα_1R : finsetAlpha H D₁ + finsetAlpha H Rem ≤ k := by
    have h1 : finsetAlpha H D₁ + finsetAlpha H Rem ≤ finsetAlpha H (D₁ ∪ Rem) :=
      finsetAlpha_add_le_of_noEdge Finset.disjoint_sdiff hD1_noEdge
    obtain ⟨I, _, hIind, hIc⟩ := exists_indepSet_card_eq_finsetAlpha H (D₁ ∪ Rem)
    have := hαH I hIind; omega
  obtain ⟨Ps₁, hPs1len, hPs1nd, hPs1mem, hPs1pr⟩ := hcomp_cover D₁ hD1ne hD1conn hD1_closed
  by_cases hRem_conn : (H.induce (Rem : Set α)).Connected
  · obtain ⟨Ps₂, hPs2len, hPs2nd, hPs2mem, hPs2pr⟩ := hcomp_cover Rem hRemne hRem_conn hRem_closed
    refine ⟨Ps₁ ++ Ps₂, by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
    · rw [List.flatten_append]
      refine List.nodup_append.mpr ⟨hPs1nd, hPs2nd, fun a ha b hb hab => ?_⟩
      subst hab
      exact (Finset.mem_sdiff.mp ((hPs2mem a).mp hb)).2 ((hPs1mem a).mp ha)
    · rw [List.flatten_append, List.mem_append, hPs1mem z, hPs2mem z]
      by_cases h : z ∈ D₁
      · exact Or.inl h
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩)
    · rcases List.mem_append.mp hP with h1 | h2
      · exact hPs1pr P h1
      · exact hPs2pr P h2
  · -- `Rem` is disconnected: splits into `D₂` and `D₃` (both connected since `α(D₁) + α(D₂) + α(D₃) ≤ 3`)!
    obtain ⟨D₂, hD2ne, hD3ne, hD2sub, hD2conn, hD2_noEdge⟩ :=
      exists_component_split_of_not_connected hRemne hRem_conn
    let D₃ : Finset α := Rem \ D₂
    have hD23_disj : Disjoint D₂ D₃ := Finset.disjoint_sdiff
    have hD23_part : D₂ ∪ D₃ = Rem := Finset.union_sdiff_of_subset hD2sub
    have hα_23 : finsetAlpha H D₂ + finsetAlpha H D₃ ≤ finsetAlpha H Rem := by
      have h1 := finsetAlpha_add_le_of_noEdge hD23_disj hD2_noEdge
      rwa [hD23_part] at h1
    have hαD1_pos : 1 ≤ finsetAlpha H D₁ := finsetAlpha_pos_of_nonempty (S := D₁) hD1ne
    have hαD2_pos : 1 ≤ finsetAlpha H D₂ := finsetAlpha_pos_of_nonempty (S := D₂) hD2ne
    have hαD3_pos : 1 ≤ finsetAlpha H D₃ := finsetAlpha_pos_of_nonempty (S := D₃) hD3ne
    have hD3_cl : ∀ u ∈ D₃, ∀ w ∈ D₃, u ≠ w → H.Adj u w :=
      isClique_of_finsetAlpha_le_one (by omega)
    have hD3_conn : (H.induce (D₃ : Set α)).Connected := by
      obtain ⟨d₀, hd₀⟩ := hD3ne
      have : Nonempty ↥(D₃ : Set α) := ⟨⟨d₀, hd₀⟩⟩
      refine ⟨fun u v => ?_⟩
      by_cases huv : u = v
      · rw [huv]
      · exact SimpleGraph.Adj.reachable (G := H.induce (D₃ : Set α)) (hD3_cl u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)))
    have hD2_closed : ∀ u ∈ D₂, ∀ w : α, H.Adj u w → w ∈ D₂ := fun u hu w hadj => by
      have hwR := hRem_closed u (hD2sub hu) w hadj
      rcases Finset.mem_union.mp (hD23_part ▸ hwR) with h2 | h3
      · exact h2
      · exact (hD2_noEdge u hu w h3 hadj).elim
    have hD3_closed : ∀ u ∈ D₃, ∀ w : α, H.Adj u w → w ∈ D₃ := fun u hu w hadj => by
      have hwR := hRem_closed u (Finset.mem_sdiff.mp hu).1 w hadj
      rcases Finset.mem_union.mp (hD23_part ▸ hwR) with h2 | h3
      · exact (hD2_noEdge w h2 u hu hadj.symm).elim
      · exact h3
    obtain ⟨Ps₂, hPs2len, hPs2nd, hPs2mem, hPs2pr⟩ := hcomp_cover D₂ hD2ne hD2conn hD2_closed
    obtain ⟨Ps₃, hPs3len, hPs3nd, hPs3mem, hPs3pr⟩ := hcomp_cover D₃ hD3ne hD3_conn hD3_closed
    refine ⟨Ps₁ ++ (Ps₂ ++ Ps₃), by simp; omega, ?_, fun z => ?_, fun P hP => ?_⟩
    · rw [List.flatten_append, List.flatten_append]
      refine List.nodup_append.mpr ⟨hPs1nd, List.nodup_append.mpr ⟨hPs2nd, hPs3nd, fun a ha b hb hab => ?_⟩, fun a ha b hb hab => ?_⟩
      · subst hab; exact Finset.disjoint_left.mp hD23_disj ((hPs2mem a).mp ha) ((hPs3mem a).mp hb)
      · subst hab
        have ha1 : a ∈ D₁ := (hPs1mem a).mp ha
        rcases List.mem_append.mp hb with ha2 | ha3
        · exact (Finset.mem_sdiff.mp (hD2sub ((hPs2mem a).mp ha2))).2 ha1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ((hPs3mem a).mp ha3)).1).2 ha1
    · rw [List.flatten_append, List.flatten_append, List.mem_append, List.mem_append, hPs1mem z, hPs2mem z, hPs3mem z]
      by_cases h1 : z ∈ D₁
      · exact Or.inl h1
      · have hzR : z ∈ Rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h1⟩
        rcases Finset.mem_union.mp (hD23_part ▸ hzR) with h2 | h3
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
    · rcases List.mem_append.mp hP with h1 | h23
      · exact hPs1pr P h1
      · rcases List.mem_append.mp h23 with h2 | h3
        · exact hPs2pr P h2
        · exact hPs3pr P h3

end WOW199
