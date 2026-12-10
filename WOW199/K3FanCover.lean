/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.K3PathCover

/-!
# Induced Path Covers, Cut-Edge Splitting, and Multipartite Fan Covers

Reusable combinatorial building blocks built on top of `WOW199.goodEndpoint_pathCover`:

1. **`indep_pathCover_subset`**: Any induced subset `S : Finset α` with `α(G[S]) ≤ k ≤ 3` partitions
   into `≤ k` vertex-disjoint nonempty paths in `G`.
2. **`block_one_and_two_pathCover`** (**Cut-Edge Splitting Lemma**): For any disjoint `F_b, K_b`
   where `K_b` is a (possibly empty) clique completely joined to `F_b` and `α(G[F_b]) ≤ 2`:
   - if `2 ≤ F_b.card` (or `K_b = ∅` and `F_b.Nonempty`), `F_b ∪ K_b` has a `1`-path cover with
     both endpoints in `F_b` (when `K_b.Nonempty`, `2 ≤ F_b.card` suffices);
   - if `3 ≤ F_b.card`, then `F_b` contains an edge `y₁ ~ y₂` AND `F_b ∪ K_b` has BOTH a `1`-path
     cover AND a `2`-path cover with all endpoints in `F_b`.
3. **`multipartite_fan_covers`**: Any nonempty family of pairwise-disjoint blocks `(V_b, F_b)`
   whose `F_b` are completely joined across distinct indices, each admitting a `1`-path cover with
   endpoints in `F_b` (and if only one block, also a `2`-path cover and an edge in `F_b`), admits
   a global `1`-path cover, a global `2`-path cover with all endpoints in `F = ⋃ F_b`, and an edge
   `y₁ ~ y₂` in `F`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Chain & Clique List Utilities -/

/-- Append two adjacency chains across a connecting edge between the tail of `L₁` and head of `L₂`. -/
lemma isChain_append_adj_of {α : Type*} {G : SimpleGraph α}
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

/-- Reversing an adjacency chain in an undirected `SimpleGraph` yields an adjacency chain. -/
lemma isChain_reverse_of {α : Type*} {G : SimpleGraph α}
    {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      refine isChain_append_adj_of (ih hrest) (List.isChain_singleton a) ?_
      intro _ _
      rw [List.getLast_reverse, List.head_cons, List.head_singleton]
      exact hab.symm

/-- Any `Nodup` list whose vertices all lie in a clique `K` is an adjacency chain. -/
lemma isChain_of_clique_list {α : Type*} {G : SimpleGraph α} {K : Finset α}
    (hclique : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    {L : List α} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ K) :
    L.IsChain G.Adj := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b s =>
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      exact List.isChain_cons_cons.mpr
        ⟨hclique a (hsub a List.mem_cons_self) b (hsub b (List.mem_cons_of_mem _ List.mem_cons_self)) hab,
         ih (List.nodup_cons.mp hnd).2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩

/-! ### Section 2: Induced Subset Path Cover (`α(G[S]) ≤ k ≤ 3`) -/

/-- **Induced Subset Path Cover (`k ≤ 3`)**: Any finite subset `S : Finset α` with independence
number `α(G[S]) ≤ k ≤ 3` partitions into `Ps.length ≤ k` vertex-disjoint nonempty paths in `G`. -/
theorem indep_pathCover_subset
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) {k : ℕ} (hk3 : k ≤ 3)
    (hα : ∀ I : Finset α, I ⊆ S → G.IsIndepSet (I : Set α) → I.card ≤ k) :
    ∃ Ps : List (List α),
      Ps.length ≤ k ∧
      Ps.flatten.Nodup ∧
      (∀ z, z ∈ Ps.flatten ↔ z ∈ S) ∧
      (∀ P ∈ Ps, ∃ _ : P ≠ [], P.IsChain G.Adj) := by
  classical
  let HS : SimpleGraph ↥(S : Set α) := G.induce (S : Set α)
  have hαH : ∀ I : Finset ↥(S : Set α), HS.IsIndepSet (I : Set ↥(S : Set α)) → I.card ≤ k := by
    intro I hIind
    have himg_sub : I.image Subtype.val ⊆ S := fun a ha => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
    have himg : G.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
      intro a ha b hb hne hab
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact hIind hxI hyI (fun h => hne (congrArg Subtype.val h)) hab
    have hle := hα (I.image Subtype.val) himg_sub himg
    rwa [Finset.card_image_of_injective I Subtype.val_injective] at hle
  obtain ⟨PsSub, hlen, hnd, hcov, hpr⟩ :=
    goodEndpoint_pathCover HS (A := Finset.univ) (Q₀ := ∅) (by simp) hk3 hαH
      (fun I hI _ => by
        have hIemp : I = ∅ := Finset.subset_empty.mp hI
        subst hIemp; simp)
      (fun _ _ q hq _ => (Finset.notMem_empty q hq).elim)
  let Ps : List (List α) := PsSub.map (List.map Subtype.val)
  have hflat : Ps.flatten = PsSub.flatten.map Subtype.val := by
    have haux : ∀ L : List (List ↥(S : Set α)),
        (L.map (List.map Subtype.val)).flatten = L.flatten.map Subtype.val := by
      intro L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    exact haux PsSub
  refine ⟨Ps, by simpa [Ps] using hlen, by rw [hflat]; exact hnd.map Subtype.val_injective,
    fun z => ?_, fun P hP => ?_⟩
  · rw [hflat]
    constructor
    · intro hm; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm; exact u.2
    · intro hz; exact List.mem_map.mpr ⟨⟨z, hz⟩, hcov ⟨z, hz⟩, rfl⟩
  · obtain ⟨Psub, hPsub, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hPsub_ne, hPsub_ch, _, _⟩ := hpr Psub hPsub
    have hPne : Psub.map Subtype.val ≠ [] := fun h => hPsub_ne (List.map_eq_nil_iff.mp h)
    have hPch : (Psub.map Subtype.val).IsChain G.Adj := by
      have haux : ∀ (M : List ↥(S : Set α)), M.IsChain HS.Adj → (M.map Subtype.val).IsChain G.Adj := by
        intro M
        induction M with
        | nil => intro _; exact List.isChain_nil
        | cons a t ih =>
          intro hM; cases t with
          | nil => exact List.isChain_singleton _
          | cons b s =>
            have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hM
            exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
      exact haux Psub hPsub_ch
    exact ⟨hPne, hPch⟩

/-! ### Section 3: Cut-Edge Splitting Lemma (Single Block `F_b ∪ K_b`) -/

/-- Helper: splice a (possibly empty) clique list `KL` between two nonempty chains `A, B` whose
endpoints lie in `F_b`, when `K_b` is disjoint from `F_b` and completely joined to `F_b`. -/
private lemma splice_clique_between {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {F_b K_b : Finset α}
    (hdisj : Disjoint F_b K_b)
    (hKcl : ∀ u ∈ K_b, ∀ v ∈ K_b, u ≠ v → G.Adj u v)
    (hjoin : ∀ u ∈ K_b, ∀ y ∈ F_b, G.Adj u y)
    {A B : List α} (hAne : A ≠ []) (hBne : B ≠ [])
    (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hAch : A.IsChain G.Adj) (hBch : B.IsChain G.Adj)
    (hAsub : ∀ z ∈ A, z ∈ F_b) (hBsub : ∀ z ∈ B, z ∈ F_b)
    (hABdisj : ∀ z ∈ A, z ∉ B)
    (hlink_empty : K_b = ∅ → G.Adj (A.getLast hAne) (B.head hBne)) :
    let KL := K_b.toList
    let L := A ++ (KL ++ B)
    ∃ hL : L ≠ [],
      L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ z, z ∈ L ↔ z ∈ A ∨ z ∈ K_b ∨ z ∈ B) ∧
      L.head hL = A.head hAne ∧ L.getLast hL = B.getLast hBne := by
  intro KL L
  have hKLnd : KL.Nodup := Finset.nodup_toList K_b
  have hKLch : KL.IsChain G.Adj := isChain_of_clique_list hKcl hKLnd (fun z hz => Finset.mem_toList.mp hz)
  have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hAne _
  have hKLB_ne : KL ++ B ≠ [] := List.append_ne_nil_of_right_ne_nil _ hBne
  have hLnd : L.Nodup := by
    refine List.nodup_append.mpr ⟨hAnd, List.nodup_append.mpr ⟨hKLnd, hBnd, ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      exact Finset.disjoint_left.mp hdisj (hBsub x hy) (Finset.mem_toList.mp hx)
    · intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hy with hxK | hxB
      · exact Finset.disjoint_left.mp hdisj (hAsub x hx) (Finset.mem_toList.mp hxK)
      · exact hABdisj x hx hxB
  have hLch : L.IsChain G.Adj := by
    by_cases hKemp : K_b = ∅
    · have hKLnil : KL = [] := by simp [KL, hKemp]
      have : L = A ++ B := by simp [L, hKLnil]
      rw [this]
      refine isChain_append_adj_of hAch hBch ?_
      intro _ _; exact hlink_empty hKemp
    · have hKLne : KL ≠ [] := by
        intro hnil; apply hKemp
        ext z; simp only [Finset.notMem_empty, iff_false]
        intro hz; have : z ∈ KL := Finset.mem_toList.mpr hz; rw [hnil] at this; exact List.not_mem_nil this
      have hKLB_ch : (KL ++ B).IsChain G.Adj := by
        refine isChain_append_adj_of hKLch hBch ?_
        intro _ _
        exact hjoin (KL.getLast hKLne) (Finset.mem_toList.mp (List.getLast_mem hKLne))
          (B.head hBne) (hBsub _ (List.head_mem hBne))
      refine isChain_append_adj_of hAch hKLB_ch ?_
      intro _ _
      rw [List.head_append_of_ne_nil hKLne]
      exact (hjoin (KL.head hKLne) (Finset.mem_toList.mp (List.head_mem hKLne))
        (A.getLast hAne) (hAsub _ (List.getLast_mem hAne))).symm
  have hLmem : ∀ z, z ∈ L ↔ z ∈ A ∨ z ∈ K_b ∨ z ∈ B := fun z => by
    simp only [L, KL, List.mem_append, Finset.mem_toList]
  have hLh : L.head hLne = A.head hAne := List.head_append_of_ne_nil hAne
  have hLl : L.getLast hLne = B.getLast hBne := by
    dsimp only [L]
    rw [List.getLast_append_of_ne_nil _ hKLB_ne, List.getLast_append_of_ne_nil _ hBne]
  exact ⟨hLne, hLnd, hLch, hLmem, hLh, hLl⟩

/-- **Single-Block 1-Path Cover (`α(F_b) ≤ 2`, `2 ≤ |F_b|`, `K_b` clique completely joined to `F_b`)**:
Covers `F_b ∪ K_b` by ONE Hamiltonian path whose BOTH endpoints lie in `F_b`. -/
theorem block_one_pathCover
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) {F_b K_b : Finset α}
    (hdisj : Disjoint F_b K_b)
    (hFb2 : 2 ≤ F_b.card)
    (hαFb : ∀ I : Finset α, I ⊆ F_b → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hKcl : ∀ u ∈ K_b, ∀ v ∈ K_b, u ≠ v → G.Adj u v)
    (hjoin : ∀ u ∈ K_b, ∀ y ∈ F_b, G.Adj u y)
    (hKb_or_conn : K_b.Nonempty ∨ ∃ (L : List α) (_ : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ F_b)) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ F_b ∪ K_b) ∧
      P.head hP ∈ F_b ∧ P.getLast hP ∈ F_b := by
  obtain ⟨Ps, hPsLen, hPsNd, hPsMem, hPsPr⟩ := indep_pathCover_subset G F_b (k := 2) (by omega) hαFb
  match Ps with
  | [] =>
    exfalso
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < F_b.card)
    exact List.not_mem_nil ((hPsMem y).mpr hy)
  | [L] =>
    obtain ⟨hLne, hLch⟩ := hPsPr L List.mem_cons_self
    have hLnd : L.Nodup := by simpa using hPsNd
    have hLmem : ∀ z, z ∈ L ↔ z ∈ F_b := fun z => by simpa using hPsMem z
    have hLlen : 2 ≤ L.length := by
      have : L.length = F_b.card := by
        rw [← List.toFinset_card_of_nodup hLnd]; congr 1; ext z; simp [hLmem z]
      omega
    cases L with
    | nil => exact (hLne rfl).elim
    | cons x t =>
      have htne : t ≠ [] := by intro h0; rw [h0] at hLlen; simp at hLlen
      have hxF : x ∈ F_b := (hLmem x).mp List.mem_cons_self
      have htsub : ∀ z ∈ t, z ∈ F_b := fun z hz => (hLmem z).mp (List.mem_cons_of_mem x hz)
      have hx_not_t : x ∉ t := (List.nodup_cons.mp hLnd).1
      have htnd : t.Nodup := (List.nodup_cons.mp hLnd).2
      have htch : t.IsChain G.Adj := by
        cases t with
        | nil => exact (htne rfl).elim
        | cons y s => exact (List.isChain_cons_cons.mp hLch).2
      have hxt_adj : G.Adj x (t.head htne) := by
        cases t with
        | nil => exact (htne rfl).elim
        | cons y s => exact (List.isChain_cons_cons.mp hLch).1
      obtain ⟨hPne, hPnd, hPch, hPmem, hPh, hPl⟩ :=
        splice_clique_between hdisj hKcl hjoin (List.cons_ne_nil x []) htne
          (List.nodup_singleton x) htnd (List.isChain_singleton x) htch
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxF) htsub
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hx_not_t)
          (fun _ => by simpa using hxt_adj)
      refine ⟨[x] ++ (K_b.toList ++ t), hPne, hPnd, hPch, fun z => ?_, ?_, ?_⟩
      · rw [hPmem z, Finset.mem_union, ← hLmem z, List.mem_singleton, List.mem_cons]
        tauto
      · rw [hPh]; exact hxF
      · rw [hPl]; exact htsub _ (List.getLast_mem htne)
  | [L₁, L₂] =>
    rcases hKb_or_conn with hKbne | ⟨L, hLne, hLnd, hLch, hLmem⟩
    · have hL12_nd : (L₁ ++ L₂).Nodup := by simpa using hPsNd
      have hL1nd : L₁.Nodup := (List.nodup_append.mp hL12_nd).1
      have hL2nd : L₂.Nodup := (List.nodup_append.mp hL12_nd).2.1
      have h12disj : ∀ z ∈ L₁, z ∉ L₂ := fun z hz1 hz2 => (List.nodup_append.mp hL12_nd).2.2 z hz1 z hz2 rfl
      obtain ⟨hL1ne, hL1ch⟩ := hPsPr L₁ List.mem_cons_self
      obtain ⟨hL2ne, hL2ch⟩ := hPsPr L₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hL12mem : ∀ z, z ∈ L₁ ∨ z ∈ L₂ ↔ z ∈ F_b := fun z => by
        simpa [List.flatten_cons, List.mem_append] using hPsMem z
      have hL1sub : ∀ z ∈ L₁, z ∈ F_b := fun z hz => (hL12mem z).mp (Or.inl hz)
      have hL2sub : ∀ z ∈ L₂, z ∈ F_b := fun z hz => (hL12mem z).mp (Or.inr hz)
      obtain ⟨hPne, hPnd, hPch, hPmem, hPh, hPl⟩ :=
        splice_clique_between hdisj hKcl hjoin hL1ne hL2ne hL1nd hL2nd hL1ch hL2ch
          hL1sub hL2sub h12disj (fun hemp => (Finset.nonempty_iff_ne_empty.mp hKbne hemp).elim)
      refine ⟨L₁ ++ (K_b.toList ++ L₂), hPne, hPnd, hPch, fun z => ?_, ?_, ?_⟩
      · rw [hPmem z, Finset.mem_union, ← hL12mem z]; tauto
      · rw [hPh]; exact hL1sub _ (List.head_mem hL1ne)
      · rw [hPl]; exact hL2sub _ (List.getLast_mem hL2ne)
    · have hLlen : 2 ≤ L.length := by
        have : L.length = F_b.card := by
          rw [← List.toFinset_card_of_nodup hLnd]; congr 1; ext z; simp [hLmem z]
        omega
      cases L with
      | nil => exact (hLne rfl).elim
      | cons x t =>
        have htne : t ≠ [] := by intro h0; rw [h0] at hLlen; simp at hLlen
        have hxF : x ∈ F_b := (hLmem x).mp List.mem_cons_self
        have htsub : ∀ z ∈ t, z ∈ F_b := fun z hz => (hLmem z).mp (List.mem_cons_of_mem x hz)
        have hx_not_t : x ∉ t := (List.nodup_cons.mp hLnd).1
        have htnd : t.Nodup := (List.nodup_cons.mp hLnd).2
        have htch : t.IsChain G.Adj := by
          cases t with
          | nil => exact (htne rfl).elim
          | cons y s => exact (List.isChain_cons_cons.mp hLch).2
        have hxt_adj : G.Adj x (t.head htne) := by
          cases t with
          | nil => exact (htne rfl).elim
          | cons y s => exact (List.isChain_cons_cons.mp hLch).1
        obtain ⟨hPne, hPnd, hPch, hPmem, hPh, hPl⟩ :=
          splice_clique_between hdisj hKcl hjoin (List.cons_ne_nil x []) htne
            (List.nodup_singleton x) htnd (List.isChain_singleton x) htch
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxF) htsub
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact hx_not_t)
            (fun _ => by simpa using hxt_adj)
        refine ⟨[x] ++ (K_b.toList ++ t), hPne, hPnd, hPch, fun z => ?_, ?_, ?_⟩
        · rw [hPmem z, Finset.mem_union, ← hLmem z, List.mem_singleton, List.mem_cons]; tauto
        · rw [hPh]; exact hxF
        · rw [hPl]; exact htsub _ (List.getLast_mem htne)
  | _ :: _ :: _ :: _ => simp at hPsLen

/-- **Cut-Edge Splitting Lemma (Single-Block 1-Path & 2-Path Cover + Edge)**:
If `K_b` is a nonempty clique completely joined to `F_b` (disjoint), `3 ≤ F_b.card`, and
`α(G[F_b]) ≤ 2`, then:
1. `F_b` contains an edge `y₁ ~ y₂`;
2. `F_b ∪ K_b` admits a `1`-path cover `P` with both endpoints in `F_b`;
3. `F_b ∪ K_b` admits a `2`-path cover `(P₁, P₂)` with all 4 endpoints in `F_b`. -/
theorem block_one_and_two_pathCover
    {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) {F_b K_b : Finset α}
    (hdisj : Disjoint F_b K_b)
    (hKb_ne : K_b.Nonempty)
    (hFb3 : 3 ≤ F_b.card)
    (hαFb : ∀ I : Finset α, I ⊆ F_b → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hKcl : ∀ u ∈ K_b, ∀ v ∈ K_b, u ≠ v → G.Adj u v)
    (hjoin : ∀ u ∈ K_b, ∀ y ∈ F_b, G.Adj u y) :
    (∃ y₁ ∈ F_b, ∃ y₂ ∈ F_b, G.Adj y₁ y₂) ∧
    (∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ F_b ∪ K_b) ∧
      P.head hP ∈ F_b ∧ P.getLast hP ∈ F_b) ∧
    (∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ F_b ∪ K_b) ∧
      P₁.head hP1 ∈ F_b ∧ P₁.getLast hP1 ∈ F_b ∧
      P₂.head hP2 ∈ F_b ∧ P₂.getLast hP2 ∈ F_b) := by
  -- 1. Edge in `F_b` (since `|F_b| ≥ 3` and `α(F_b) ≤ 2`).
  have hedge : ∃ y₁ ∈ F_b, ∃ y₂ ∈ F_b, G.Adj y₁ y₂ := by
    by_contra hnone
    push Not at hnone
    have hind : G.IsIndepSet (F_b : Set α) := fun u hu v hv _ => hnone u hu v hv
    have := hαFb F_b (Finset.Subset.refl _) hind
    omega
  -- 2. 1-path cover via `block_one_pathCover`.
  have h1 := block_one_pathCover G hdisj (by omega) hαFb hKcl hjoin (Or.inl hKb_ne)
  -- 3. 2-path cover via a `≤ 2`-path cover of `F_b` and splicing `K_b` into a length `≥ 2` piece!
  have h2 : ∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ F_b ∪ K_b) ∧
      P₁.head hP1 ∈ F_b ∧ P₁.getLast hP1 ∈ F_b ∧
      P₂.head hP2 ∈ F_b ∧ P₂.getLast hP2 ∈ F_b := by
    obtain ⟨Ps, hPsLen, hPsNd, hPsMem, hPsPr⟩ := indep_pathCover_subset G F_b (k := 2) (by omega) hαFb
    match Ps with
    | [] =>
      exfalso
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < F_b.card)
      exact List.not_mem_nil ((hPsMem y).mpr hy)
    | [L] =>
      obtain ⟨hLne, hLch⟩ := hPsPr L List.mem_cons_self
      have hLnd : L.Nodup := by simpa using hPsNd
      have hLmem : ∀ z, z ∈ L ↔ z ∈ F_b := fun z => by simpa using hPsMem z
      have hLlen : 3 ≤ L.length := by
        have : L.length = F_b.card := by
          rw [← List.toFinset_card_of_nodup hLnd]; congr 1; ext z; simp [hLmem z]
        omega
      match L with
      | x₁ :: x₂ :: t =>
        have htne : t ≠ [] := by intro h0; rw [h0] at hLlen; simp at hLlen
        have hx1F : x₁ ∈ F_b := (hLmem x₁).mp List.mem_cons_self
        have hx2F : x₂ ∈ F_b := (hLmem x₂).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        have htsub : ∀ z ∈ t, z ∈ F_b := fun z hz => (hLmem z).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        have hx12 : x₁ ≠ x₂ := fun h => (List.nodup_cons.mp hLnd).1 (h ▸ List.mem_cons_self)
        have hx1t : x₁ ∉ t := fun h => (List.nodup_cons.mp hLnd).1 (List.mem_cons_of_mem _ h)
        have hx2t : x₂ ∉ t := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).1
        have htnd : t.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hLnd).2).2
        have htch : t.IsChain G.Adj := by
          cases t with
          | nil => exact (htne rfl).elim
          | cons y s => exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLch).2).2
        obtain ⟨hP1ne, hP1nd, hP1ch, hP1mem, hP1h, hP1l⟩ :=
          splice_clique_between hdisj hKcl hjoin (List.cons_ne_nil x₁ []) (List.cons_ne_nil x₂ [])
            (List.nodup_singleton x₁) (List.nodup_singleton x₂)
            (List.isChain_singleton x₁) (List.isChain_singleton x₂)
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact hx1F)
            (fun z hz => by rw [List.mem_singleton.mp hz]; exact hx2F)
            (fun z hz hz' => hx12 ((List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp hz')))
            (fun hemp => (Finset.nonempty_iff_ne_empty.mp hKb_ne hemp).elim)
        let P₁ := [x₁] ++ (K_b.toList ++ [x₂])
        refine ⟨P₁, t, hP1ne, htne, ?_, hP1ch, htch, fun z => ?_, ?_, ?_, htsub _ (List.head_mem htne), htsub _ (List.getLast_mem htne)⟩
        · refine List.nodup_append.mpr ⟨hP1nd, htnd, fun a ha b hb hab => ?_⟩
          subst hab
          rcases (hP1mem a).mp ha with h1' | hK' | h2'
          · exact hx1t (List.mem_singleton.mp h1' ▸ hb)
          · exact Finset.disjoint_left.mp hdisj (htsub a hb) hK'
          · exact hx2t (List.mem_singleton.mp h2' ▸ hb)
        · rw [List.mem_append, hP1mem z, Finset.mem_union, ← hLmem z]
          simp only [List.mem_cons]; tauto
        · rw [hP1h]; exact hx1F
        · rw [hP1l]; exact hx2F
      | [] | [_] => simp at hLlen
    | [L₁, L₂] =>
      have hL12_nd : (L₁ ++ L₂).Nodup := by simpa using hPsNd
      have hL1nd : L₁.Nodup := (List.nodup_append.mp hL12_nd).1
      have hL2nd : L₂.Nodup := (List.nodup_append.mp hL12_nd).2.1
      have h12disj : ∀ z ∈ L₁, z ∉ L₂ := fun z hz1 hz2 => (List.nodup_append.mp hL12_nd).2.2 z hz1 z hz2 rfl
      obtain ⟨hL1ne, hL1ch⟩ := hPsPr L₁ List.mem_cons_self
      obtain ⟨hL2ne, hL2ch⟩ := hPsPr L₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hL12mem : ∀ z, z ∈ L₁ ∨ z ∈ L₂ ↔ z ∈ F_b := fun z => by
        simpa [List.flatten_cons, List.mem_append] using hPsMem z
      have hL1sub : ∀ z ∈ L₁, z ∈ F_b := fun z hz => (hL12mem z).mp (Or.inl hz)
      have hL2sub : ∀ z ∈ L₂, z ∈ F_b := fun z hz => (hL12mem z).mp (Or.inr hz)
      have hsum3 : 3 ≤ L₁.length + L₂.length := by
        have : (L₁ ++ L₂).length = F_b.card := by
          rw [← List.toFinset_card_of_nodup hL12_nd]; congr 1; ext z
          simp only [List.mem_toFinset, List.mem_append, hL12mem z]
        rw [List.length_append] at this; omega
      -- Helper: if `A` has length `≥ 2`, splice `K_b` inside `A` and keep `B` untouched!
      have hsplice_into : ∀ (A B : List α) (hAne : A ≠ []) (hBne : B ≠ []),
          2 ≤ A.length → A.Nodup → B.Nodup → A.IsChain G.Adj → B.IsChain G.Adj →
          (∀ z ∈ A, z ∈ F_b) → (∀ z ∈ B, z ∈ F_b) → (∀ z ∈ A, z ∉ B) →
          (∀ z, z ∈ A ∨ z ∈ B ↔ z ∈ F_b) →
          ∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
            (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
            (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ F_b ∪ K_b) ∧
            P₁.head hP1 ∈ F_b ∧ P₁.getLast hP1 ∈ F_b ∧
            P₂.head hP2 ∈ F_b ∧ P₂.getLast hP2 ∈ F_b := by
        intro A B hAne hBne hAlen hAnd hBnd hAch hBch hAsub hBsub hABdj hABcov
        cases A with
        | nil => exact (hAne rfl).elim
        | cons x t =>
          have htne : t ≠ [] := by intro h0; rw [h0] at hAlen; simp at hAlen
          have hxF : x ∈ F_b := hAsub x List.mem_cons_self
          have htsub : ∀ z ∈ t, z ∈ F_b := fun z hz => hAsub z (List.mem_cons_of_mem x hz)
          have hx_not_t : x ∉ t := (List.nodup_cons.mp hAnd).1
          have htnd : t.Nodup := (List.nodup_cons.mp hAnd).2
          have htch : t.IsChain G.Adj := by
            cases t with
            | nil => exact (htne rfl).elim
            | cons y s => exact (List.isChain_cons_cons.mp hAch).2
          obtain ⟨hP1ne, hP1nd, hP1ch, hP1mem, hP1h, hP1l⟩ :=
            splice_clique_between hdisj hKcl hjoin (List.cons_ne_nil x []) htne
              (List.nodup_singleton x) htnd (List.isChain_singleton x) htch
              (fun z hz => by rw [List.mem_singleton.mp hz]; exact hxF) htsub
              (fun z hz => by rw [List.mem_singleton.mp hz]; exact hx_not_t)
              (fun hemp => (Finset.nonempty_iff_ne_empty.mp hKb_ne hemp).elim)
          let P₁ := [x] ++ (K_b.toList ++ t)
          refine ⟨P₁, B, hP1ne, hBne, ?_, hP1ch, hBch, fun z => ?_, ?_, ?_, hBsub _ (List.head_mem hBne), hBsub _ (List.getLast_mem hBne)⟩
          · refine List.nodup_append.mpr ⟨hP1nd, hBnd, fun a ha b hb hab => ?_⟩
            subst hab
            rcases (hP1mem a).mp ha with h1' | hK' | ht'
            · exact hABdj a (List.mem_singleton.mp h1' ▸ List.mem_cons_self) hb
            · exact Finset.disjoint_left.mp hdisj (hBsub a hb) hK'
            · exact hABdj a (List.mem_cons_of_mem x ht') hb
          · rw [List.mem_append, hP1mem z, Finset.mem_union, ← hABcov z, List.mem_singleton, List.mem_cons]; tauto
          · rw [hP1h]; exact hxF
          · rw [hP1l]; exact htsub _ (List.getLast_mem htne)
      by_cases hL1_2 : 2 ≤ L₁.length
      · exact hsplice_into L₁ L₂ hL1ne hL2ne hL1_2 hL1nd hL2nd hL1ch hL2ch hL1sub hL2sub h12disj hL12mem
      · exact hsplice_into L₂ L₁ hL2ne hL1ne (by omega) hL2nd hL1nd hL2ch hL1ch hL2sub hL1sub
          (fun z hz2 hz1 => h12disj z hz1 hz2) (fun z => by rw [or_comm]; exact hL12mem z)
    | _ :: _ :: _ :: _ => simp at hPsLen
  exact ⟨hedge, h1, h2⟩

/-! ### Section 4: Complete Multipartite Fan Cover Merging (`|L| ≥ 1`) -/

/-- Helper: chain a nonempty `Nodup` list of block indices `bs` whose blocks are pairwise disjoint
and whose `F_b`-endpoints are completely joined across distinct indices. -/
lemma chain_multipartite_blocks
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α)
    (V F : β → Finset α)
    (P : β → List α)
    (hdisj : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (V b₁) (V b₂))
    (hcross : ∀ b₁ b₂, b₁ ≠ b₂ → ∀ y₁ ∈ F b₁, ∀ y₂ ∈ F b₂, G.Adj y₁ y₂)
    {bs : List β} (hbs_ne : bs ≠ []) (hbs_nd : bs.Nodup)
    (hP_ok : ∀ b ∈ bs, ∃ hP : P b ≠ [],
      (P b).Nodup ∧ (P b).IsChain G.Adj ∧ (∀ z, z ∈ P b ↔ z ∈ V b) ∧
      (P b).head hP ∈ F b ∧ (P b).getLast hP ∈ F b) :
    let L := (bs.map P).flatten
    ∃ hL : L ≠ [],
      L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ z, z ∈ L ↔ ∃ b ∈ bs, z ∈ V b) ∧
      (∃ b ∈ bs, L.head hL ∈ F b) ∧
      (∃ b ∈ bs, L.getLast hL ∈ F b) := by
  induction bs with
  | nil => exact (hbs_ne rfl).elim
  | cons b t ih =>
    obtain ⟨hPb_ne, hPb_nd, hPb_ch, hPb_mem, hPb_h, hPb_l⟩ := hP_ok b List.mem_cons_self
    have hb_not_t : b ∉ t := (List.nodup_cons.mp hbs_nd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hbs_nd).2
    cases t with
    | nil =>
      refine ⟨by simpa using hPb_ne, by simpa using hPb_nd, by simpa using hPb_ch, fun z => ?_, ?_, ?_⟩
      · simp [hPb_mem z]
      · exact ⟨b, List.mem_cons_self, by simpa using hPb_h⟩
      · exact ⟨b, List.mem_cons_self, by simpa using hPb_l⟩
    | cons b' s =>
      have ht_ne : b' :: s ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hLt_ne, hLt_nd, hLt_ch, hLt_mem, ⟨bh, hbh_t, hLh_F⟩, ⟨bl, hbl_t, hLl_F⟩⟩ :=
        ih ht_ne ht_nd (fun c hc => hP_ok c (List.mem_cons_of_mem b hc))
      let Lt := ((b' :: s).map P).flatten
      let L := P b ++ Lt
      have hL_eq : ((b :: b' :: s).map P).flatten = L := by simp [L, Lt]
      have hLne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hPb_ne _
      have hLnd : L.Nodup := by
        refine List.nodup_append.mpr ⟨hPb_nd, hLt_nd, fun x hx y hy hxy => ?_⟩
        subst hxy
        have hxVb : x ∈ V b := (hPb_mem x).mp hx
        obtain ⟨c, hc_t, hxVc⟩ := (hLt_mem x).mp hy
        have hbc : b ≠ c := fun h => hb_not_t (h ▸ hc_t)
        exact Finset.disjoint_left.mp (hdisj b c hbc) hxVb hxVc
      have hLch : L.IsChain G.Adj := by
        refine isChain_append_adj_of hPb_ch hLt_ch ?_
        intro _ _
        have hbbh : b ≠ bh := fun h => hb_not_t (h ▸ hbh_t)
        exact hcross b bh hbbh _ hPb_l _ hLh_F
      have hLmem : ∀ z, z ∈ L ↔ ∃ c ∈ b :: b' :: s, z ∈ V c := fun z => by
        rw [List.mem_append, hPb_mem z, hLt_mem z]
        constructor
        · rintro (hzb | ⟨c, hc, hzc⟩)
          · exact ⟨b, List.mem_cons_self, hzb⟩
          · exact ⟨c, List.mem_cons_of_mem b hc, hzc⟩
        · rintro ⟨c, hc, hzc⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl hzc
          · exact Or.inr ⟨c, hc', hzc⟩
      have hLh : L.head hLne ∈ F b := by
        dsimp only [L]; rw [List.head_append_of_ne_nil hPb_ne]; exact hPb_h
      have hLl : L.getLast hLne ∈ F bl := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hLt_ne]; exact hLl_F
      rw [hL_eq]
      exact ⟨hLne, hLnd, hLch, hLmem, ⟨b, List.mem_cons_self, hLh⟩, ⟨bl, List.mem_cons_of_mem b hbl_t, hLl⟩⟩

/-- **Complete Multipartite Fan Cover Theorem (`|L| ≥ 1`)**:
Given a nonempty finite family `L : Finset β` indexing pairwise-disjoint blocks `V b` with active
sub-blocks `F b ⊆ V b` completely joined across distinct indices `b₁ ≠ b₂ ∈ L`, such that every
`b ∈ L` has a `1`-path cover of `V b` with endpoints in `F b` (and if `L.card = 1`, that unique
block also has an edge in `F b` and a `2`-path cover with endpoints in `F b`):
Let `F_all := L.biUnion V` and `F_act := L.biUnion F`. Then:
1. `F_act` contains an edge `y₁ ~ y₂`;
2. `F_all` admits a `1`-path cover `P_F` with both endpoints in `F_act`;
3. `F_all` admits a `2`-path cover `(P_F1, P_F2)` with all 4 endpoints in `F_act`. -/
theorem multipartite_fan_covers
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (L : Finset β) (hLne : L.Nonempty)
    (V F : β → Finset α)
    (hdisj : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → Disjoint (V b₁) (V b₂))
    (hcross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → ∀ y₁ ∈ F b₁, ∀ y₂ ∈ F b₂, G.Adj y₁ y₂)
    (h1block : ∀ b ∈ L, ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ V b) ∧
      P.head hP ∈ F b ∧ P.getLast hP ∈ F b)
    (hsingle : L.card = 1 → ∀ b ∈ L,
      (∃ y₁ ∈ F b, ∃ y₂ ∈ F b, G.Adj y₁ y₂) ∧
      (∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
        (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
        (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ V b) ∧
        P₁.head hP1 ∈ F b ∧ P₁.getLast hP1 ∈ F b ∧
        P₂.head hP2 ∈ F b ∧ P₂.getLast hP2 ∈ F b)) :
    let F_all := L.biUnion V
    let F_act := L.biUnion F
    (∃ y₁ ∈ F_act, ∃ y₂ ∈ F_act, G.Adj y₁ y₂) ∧
    (∃ (P_F : List α) (hPF : P_F ≠ []),
      P_F.Nodup ∧ P_F.IsChain G.Adj ∧ (∀ z, z ∈ P_F ↔ z ∈ F_all) ∧
      P_F.head hPF ∈ F_act ∧ P_F.getLast hPF ∈ F_act) ∧
    (∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ F_all) ∧
      P₁.head hP1 ∈ F_act ∧ P₁.getLast hP1 ∈ F_act ∧
      P₂.head hP2 ∈ F_act ∧ P₂.getLast hP2 ∈ F_act) := by
  classical
  intro F_all F_act
  -- Choose a `1`-path cover `P b` for each `b ∈ L` (empty outside `L`).
  let P : β → List α := fun b =>
    if hb : b ∈ L then (h1block b hb).choose else []
  have hP_spec : ∀ b ∈ L, ∃ hP : P b ≠ [],
      (P b).Nodup ∧ (P b).IsChain G.Adj ∧ (∀ z, z ∈ P b ↔ z ∈ V b) ∧
      (P b).head hP ∈ F b ∧ (P b).getLast hP ∈ F b := fun b hb => by
    have hspec := (h1block b hb).choose_spec
    simpa only [P, hb, ↓reduceDIte] using hspec
  -- Helper: restrict `V, F` to `L` so `chain_multipartite_blocks` accepts global `hdisj`/`hcross`.
  let VL : β → Finset α := fun b => if b ∈ L then V b else ∅
  let FL : β → Finset α := fun b => if b ∈ L then F b else ∅
  have hdisjL : ∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (VL b₁) (VL b₂) := fun b₁ b₂ hne => by
    by_cases h1 : b₁ ∈ L
    · by_cases h2 : b₂ ∈ L
      · simp only [VL, h1, h2, ↓reduceIte]; exact hdisj b₁ h1 b₂ h2 hne
      · simp [VL, h2]
    · simp [VL, h1]
  have hcrossL : ∀ b₁ b₂, b₁ ≠ b₂ → ∀ y₁ ∈ FL b₁, ∀ y₂ ∈ FL b₂, G.Adj y₁ y₂ := fun b₁ b₂ hne y₁ hy1 y₂ hy2 => by
    by_cases h1 : b₁ ∈ L
    · by_cases h2 : b₂ ∈ L
      · simp only [FL, h1, h2, ↓reduceIte] at hy1 hy2
        exact hcross b₁ h1 b₂ h2 hne y₁ hy1 y₂ hy2
      · simp [FL, h2] at hy2
    · simp [FL, h1] at hy1
  have hPL_ok : ∀ b ∈ L, ∃ hP : P b ≠ [],
      (P b).Nodup ∧ (P b).IsChain G.Adj ∧ (∀ z, z ∈ P b ↔ z ∈ VL b) ∧
      (P b).head hP ∈ FL b ∧ (P b).getLast hP ∈ FL b := fun b hb => by
    simp only [VL, FL, hb, ↓reduceIte]; exact hP_spec b hb
  -- 1-path cover for ALL of `L` via `L.toList`!
  have hLlist_ne : L.toList ≠ [] := by
    obtain ⟨b₀, hb₀⟩ := hLne
    intro h0; have := Finset.mem_toList.mpr hb₀; rw [h0] at this; exact List.not_mem_nil this
  obtain ⟨hPFne, hPFnd, hPFch, hPFmem, ⟨bh, hbh, hPFh⟩, ⟨bl, hbl, hPFl⟩⟩ :=
    chain_multipartite_blocks G VL FL P hdisjL hcrossL hLlist_ne (Finset.nodup_toList L)
      (fun b hb => hPL_ok b (Finset.mem_toList.mp hb))
  have h1cover : ∃ (P_F : List α) (hPF : P_F ≠ []),
      P_F.Nodup ∧ P_F.IsChain G.Adj ∧ (∀ z, z ∈ P_F ↔ z ∈ F_all) ∧
      P_F.head hPF ∈ F_act ∧ P_F.getLast hPF ∈ F_act := by
    refine ⟨(L.toList.map P).flatten, hPFne, hPFnd, hPFch, fun z => ?_, ?_, ?_⟩
    · rw [hPFmem z]
      simp only [F_all, Finset.mem_biUnion, Finset.mem_toList]
      constructor
      · rintro ⟨b, hb, hz⟩; simp only [VL, hb, ↓reduceIte] at hz; exact ⟨b, hb, hz⟩
      · rintro ⟨b, hb, hz⟩; exact ⟨b, hb, by simp only [VL, hb, ↓reduceIte]; exact hz⟩
    · have hbhL := Finset.mem_toList.mp hbh
      simp only [FL, hbhL, ↓reduceIte] at hPFh
      exact Finset.mem_biUnion.mpr ⟨bh, hbhL, hPFh⟩
    · have hblL := Finset.mem_toList.mp hbl
      simp only [FL, hblL, ↓reduceIte] at hPFl
      exact Finset.mem_biUnion.mpr ⟨bl, hblL, hPFl⟩
  by_cases hL1 : L.card = 1
  · obtain ⟨b₀, hLeq⟩ := Finset.card_eq_one.mp hL1
    have hb₀ : b₀ ∈ L := hLeq ▸ Finset.mem_singleton_self b₀
    obtain ⟨⟨y₁, hy1, y₂, hy2, hy12⟩, ⟨P₁, P₂, hP1, hP2, hnd12, hch1, hch2, hmem12, h1h, h1l, h2h, h2l⟩⟩ :=
      hsingle hL1 b₀ hb₀
    have hFall_eq : F_all = V b₀ := by simp [F_all, hLeq]
    have hFact_eq : F_act = F b₀ := by simp [F_act, hLeq]
    exact ⟨⟨y₁, hFact_eq ▸ hy1, y₂, hFact_eq ▸ hy2, hy12⟩, h1cover,
      ⟨P₁, P₂, hP1, hP2, hnd12, hch1, hch2, fun z => by rw [hFall_eq]; exact hmem12 z,
        hFact_eq ▸ h1h, hFact_eq ▸ h1l, hFact_eq ▸ h2h, hFact_eq ▸ h2l⟩⟩
  · -- `2 ≤ L.card`: pick `b₀ ∈ L` and chain `L.erase b₀` separately!
    have hL2 : 2 ≤ L.card := by have := Finset.card_pos.mpr hLne; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    obtain ⟨hP1ne, _, _, _, hP1h, _⟩ := hP_spec b₁ hb₁
    obtain ⟨hP2ne, _, _, _, hP2h, _⟩ := hP_spec b₂ hb₂
    have hedge : ∃ y₁ ∈ F_act, ∃ y₂ ∈ F_act, G.Adj y₁ y₂ :=
      ⟨(P b₁).head hP1ne, Finset.mem_biUnion.mpr ⟨b₁, hb₁, hP1h⟩,
       (P b₂).head hP2ne, Finset.mem_biUnion.mpr ⟨b₂, hb₂, hP2h⟩,
       hcross b₁ hb₁ b₂ hb₂ hb12 _ hP1h _ hP2h⟩
    let L' := L.erase b₁
    have hL'ne : L'.Nonempty := ⟨b₂, Finset.mem_erase.mpr ⟨hb12.symm, hb₂⟩⟩
    have hL'list_ne : L'.toList ≠ [] := by
      obtain ⟨c, hc⟩ := hL'ne
      intro h0; have := Finset.mem_toList.mpr hc; rw [h0] at this; exact List.not_mem_nil this
    obtain ⟨hPb1_ne, hPb1_nd, hPb1_ch, hPb1_mem, hPb1_h, hPb1_l⟩ := hP_spec b₁ hb₁
    obtain ⟨hP2_ne, hP2_nd, hP2_ch, hP2_mem, ⟨bh', hbh', hP2_h⟩, ⟨bl', hbl', hP2_l⟩⟩ :=
      chain_multipartite_blocks G VL FL P hdisjL hcrossL hL'list_ne (Finset.nodup_toList L')
        (fun b hb => hPL_ok b (Finset.mem_erase.mp (Finset.mem_toList.mp hb)).2)
    let P₁ := P b₁
    let P₂ := (L'.toList.map P).flatten
    have h2cover : ∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
        (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
        (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ F_all) ∧
        P₁.head hP1 ∈ F_act ∧ P₁.getLast hP1 ∈ F_act ∧
        P₂.head hP2 ∈ F_act ∧ P₂.getLast hP2 ∈ F_act := by
      refine ⟨P₁, P₂, hPb1_ne, hP2_ne, ?_, hPb1_ch, hP2_ch, fun z => ?_,
        Finset.mem_biUnion.mpr ⟨b₁, hb₁, hPb1_h⟩, Finset.mem_biUnion.mpr ⟨b₁, hb₁, hPb1_l⟩, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hPb1_nd, hP2_nd, fun x hx y hy hxy => ?_⟩
        subst hxy
        have hx1 : x ∈ V b₁ := (hPb1_mem x).mp hx
        obtain ⟨c, hc, hxc⟩ := (hP2_mem x).mp hy
        have hcL' := Finset.mem_toList.mp hc
        have hcb1 : b₁ ≠ c := (Finset.mem_erase.mp hcL').1.symm
        have hcL : c ∈ L := (Finset.mem_erase.mp hcL').2
        simp only [VL, hcL, ↓reduceIte] at hxc
        exact Finset.disjoint_left.mp (hdisj b₁ hb₁ c hcL hcb1) hx1 hxc
      · rw [List.mem_append, hPb1_mem z, hP2_mem z]
        simp only [F_all, Finset.mem_biUnion, Finset.mem_toList, L', Finset.mem_erase]
        constructor
        · rintro (hz1 | ⟨c, ⟨_, hcL⟩, hzc⟩)
          · exact ⟨b₁, hb₁, hz1⟩
          · simp only [VL, hcL, ↓reduceIte] at hzc; exact ⟨c, hcL, hzc⟩
        · rintro ⟨c, hcL, hzc⟩
          by_cases hcb1 : c = b₁
          · exact Or.inl (hcb1 ▸ hzc)
          · exact Or.inr ⟨c, ⟨hcb1, hcL⟩, by simp only [VL, hcL, ↓reduceIte]; exact hzc⟩
      · have hbh'L : bh' ∈ L := (Finset.mem_erase.mp (Finset.mem_toList.mp hbh')).2
        simp only [FL, hbh'L, ↓reduceIte] at hP2_h
        exact Finset.mem_biUnion.mpr ⟨bh', hbh'L, hP2_h⟩
      · have hbl'L : bl' ∈ L := (Finset.mem_erase.mp (Finset.mem_toList.mp hbl')).2
        simp only [FL, hbl'L, ↓reduceIte] at hP2_l
        exact Finset.mem_biUnion.mpr ⟨bl', hbl'L, hP2_l⟩
    exact ⟨hedge, h1cover, h2cover⟩

end WOW199
