/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ClawFreeP5Free
public import WOW199.K3Structure
public import WOW199.WoodallHopping

/-!
# Chvátal–Erdős Hamiltonicity and `κ = 3` Inductive Assembly Theorems

This file formalizes key structural and assembly theorems for general `κ` and `κ = 3`:

1. **`chvatal_erdos_hamiltonian`**: The classical Chvátal–Erdős Hamiltonicity theorem — every
   `2`-connected finite simple graph `G` with `α(G) ≤ κ(G)` is Hamiltonian (`G.IsHamiltonian`),
   proved directly from `WoodallHopping.path_of_cycle_open` and `path_of_cycle_succ_adj`.
2. **`k3_module_fan_reduction`**: The **2-Vertex Inductive Module-Fan Reduction** — if a
   `3`-connected graph `G` partitions into a connected base `H_A` (`|H_A| ≥ 2`) and a fan
   `F_all` (`|F_all| ≥ 3`) with an exact module `F ⊆ F_all` containing an edge `y₁ ~ y₂` such that
   `F_all` admits both a `1`-path cover and a `2`-path cover with all endpoints in `F`, then the
   strictly smaller induced subgraph `G** = G[H_A ∪ {y₁, y₂}]` satisfies
   `tree(G**) ≤ tree(G)`, `3 ≤ κ(G**)`, `|V(G**)| < |V(G)|`, and
   `HasHamiltonianPath G** → HasHamiltonianPath G`.
3. **`k3_threeCore_propagation`**: **3-Core Arbitrary-Distance Propagation (`ℓ ≥ 1`)** — in any
   connected graph `G` with `tree(G) ≤ 5` and a 3-Core `K ⊆ I` (`|K| = 3`, `L = I \ K`, every
   `z ∈ S₄` contains `K`, with at least two distinct `S₄`-neighborhoods `K ∪ {b₁}, K ∪ {b₂}`),
   no vertex `x ∉ I` at ANY graph distance `ℓ ≥ 1` from `S₄` can see `≥ 2` leaves in `L`, except
   possibly when `|ℱ₄| = 2` and `M(x) = {a₀, b₁, b₂}` (`a₀ ∈ K`).
4. **`goodEndpoint_hamiltonianPath_of_twoConnected`**: **2-Connected Good-Endpoint Hamiltonian
   Path Theorem** — if a `2`-connected graph `H` is covered by `A ∪ Q₀ = V(H)` with `α(H) ≤ 3`,
   `α(Q₀) ≤ 2`, and no `≤ 2`-cut separates `Q₀` from `A`, then `H` has a Hamiltonian path whose
   BOTH endpoints lie in `A` (proved cleanly via `chvatal_erdos_hamiltonian` on `H⁺ = H + w*`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Shared Private Helpers on Chains and Induced Walks -/

private lemma isChain_append_adj {α : Type*} {G : SimpleGraph α}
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

private lemma isChain_of_append_l {α : Type*} {R : α → α → Prop}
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

private lemma isChain_of_append_r {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₂.IsChain R := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    rw [List.cons_append] at h
    cases h' : t ++ L₂ with
    | nil =>
      have : L₂ = [] := (List.append_eq_nil_iff.mp h').2
      subst this; exact List.isChain_nil
    | cons b s =>
      rw [h'] at h
      have hrest := (List.isChain_cons_cons.mp h).2
      rw [← h'] at hrest
      exact ih hrest

private lemma isChain_walk_support' {α : Type*} {G : SimpleGraph α}
    {u v : α} (p : G.Walk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | @cons a b c hab p' ih =>
    have hne : p'.support ≠ [] := Walk.support_ne_nil p'
    cases hs : p'.support with
    | nil => exact (hne hs).elim
    | cons x xs =>
      have hxb : x = b := by
        have := Walk.head_support p'; simp [hs] at this; exact this
      subst hxb
      rw [Walk.support_cons, hs]
      rw [hs] at ih
      exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

/-- Extract a `Nodup` adjacency chain from `u` to `v` staying inside a subset `S` from an induced
reachability proof in `G.induce S`. -/
private lemma exists_nodup_chain_in_set {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Set α} {u v : ↥S} (hr : (G.induce S).Reachable u v) :
    ∃ (Q : List α) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head hQ = u.1 ∧ Q.getLast hQ = v.1 ∧
      ∀ x ∈ Q, x ∈ S := by
  obtain ⟨p0⟩ := hr
  let p := p0.toPath
  have hnd_sub : p.1.support.Nodup := p.2.support_nodup
  have hch_sub : p.1.support.IsChain (G.induce S).Adj := isChain_walk_support' p.1
  let Q := p.1.support.map Subtype.val
  have hQ : Q ≠ [] := by
    simp only [Q, ne_eq, List.map_eq_nil_iff]
    exact Walk.support_ne_nil p.1
  refine ⟨Q, hQ, hnd_sub.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · have haux : ∀ (L : List ↥S), L.IsChain (G.induce S).Adj → (L.map Subtype.val).IsChain G.Adj := by
      intro L
      induction L with
      | nil => intro _; exact List.isChain_nil
      | cons a t ih =>
        intro hL
        cases t with
        | nil => exact List.isChain_singleton _
        | cons b s =>
          have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hL
          exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
    exact haux p.1.support hch_sub
  · change (p.1.support.map Subtype.val).head _ = u.1
    rw [List.head_map, Walk.head_support]
  · change (p.1.support.map Subtype.val).getLast _ = v.1
    rw [List.getLast_map, Walk.getLast_support]
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2

/-! ### Section 1: Chvátal–Erdős Hamiltonicity Theorem (`2 ≤ κ(G)`, `α(G) ≤ κ(G)`) -/

/-- Every `2`-connected finite graph has a simple cycle of length `≥ 3`. -/
private lemma exists_simpleCycle_of_two_connected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity G) :
    ∃ C : List α, IsSimpleCycle G C := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
  -- `v₀` must have at least 2 distinct neighbors in `G` (else `N(v₀)` of size `≤ 1 < 2` disconnects `v₀`).
  let Nv : Finset α := Finset.univ.filter (G.Adj v₀)
  have hNv2 : 2 ≤ Nv.card := by
    by_contra hlt
    have hconnNv := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := Nv) (by omega)
    -- Pick a vertex `w ∉ insert v₀ Nv` (exists since `|(insert v₀ Nv)| ≤ 2 < 3 ≤ |V|`).
    have hne_rem : (Finset.univ \ insert v₀ Nv).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset α) ⊆ insert v₀ Nv := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le v₀ Nv
      rw [Finset.card_univ] at hle; omega
    obtain ⟨w, hw⟩ := hne_rem
    have hw_not_ins : w ∉ insert v₀ Nv := (Finset.mem_sdiff.mp hw).2
    have hw_nev0 : w ≠ v₀ := fun h => hw_not_ins (h ▸ Finset.mem_insert_self v₀ Nv)
    have hw_notNv : w ∉ Nv := fun h => hw_not_ins (Finset.mem_insert_of_mem h)
    have hv0_notNv : v₀ ∉ Nv := fun h => (Finset.mem_filter.mp h).2.ne rfl
    obtain ⟨p⟩ := hconnNv ⟨v₀, by simpa using hv0_notNv⟩ ⟨w, by simpa using hw_notNv⟩
    cases p with
    | nil => exact hw_nev0 rfl
    | @cons a b c hab _ =>
      have hbNv : b.1 ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      exact b.2 hbNv
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Nv.card)
  have hvx : G.Adj v₀ x := (Finset.mem_filter.mp hx).2
  have hvy : G.Adj v₀ y := (Finset.mem_filter.mp hy).2
  have hconn_v0 := connected_induce_compl_of_card_lt_vertexConnectivity
    (G := G) (S := {v₀}) (by simp; omega)
  have hr := hconn_v0 ⟨x, by simp [hvx.ne.symm]⟩ ⟨y, by simp [hvy.ne.symm]⟩
  obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQsub⟩ := exists_nodup_chain_in_set hr
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hlt
    have hlen1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
    cases Q with
    | nil => exact hQne rfl
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hQhead hQlast
        exact hxy (hQhead.symm.trans hQlast)
      | cons b s => simp at hlen1
  have hv0_notQ : v₀ ∉ Q := fun h => by
    have := hQsub v₀ h
    simp at this
  refine ⟨v₀ :: Q, by simp; omega, List.nodup_cons.mpr ⟨hv0_notQ, hQnd⟩, ?_, ?_⟩
  · cases hQeq : Q with
    | nil => exact (hQne hQeq).elim
    | cons a t =>
      have ha : a = x := by have h := hQhead; simp [hQeq] at h; exact h
      exact List.isChain_cons_cons.mpr ⟨ha ▸ hvx, hQeq ▸ hQch⟩
  · intro _
    rw [List.getLast_cons hQne, List.head_cons, hQlast]
    exact hvy.symm

/-- **Chvátal–Erdős Hamiltonicity Theorem (1972)**:
Every `2`-connected finite simple graph `G` with `α(G) ≤ κ(G)` is Hamiltonian (`G.IsHamiltonian`). -/
theorem chvatal_erdos_hamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G) :
    G.IsHamiltonian := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  obtain ⟨C₀, hC₀⟩ := exists_simpleCycle_of_two_connected h2
  let lens : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter (fun m => ∃ C, IsSimpleCycle G C ∧ C.length = m)
  have hC0_le : C₀.length ≤ Fintype.card α := by
    calc C₀.length = C₀.toFinset.card := (List.toFinset_card_of_nodup hC₀.2.1).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
  have hlens_ne : lens.Nonempty := ⟨C₀.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), C₀, hC₀, rfl⟩⟩
  let mMax := lens.max' hlens_ne
  have hmMax_mem : mMax ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨C, hC, hClen⟩ := (Finset.mem_filter.mp hmMax_mem).2
  have hmax : ∀ C' : List α, IsSimpleCycle G C' → C'.length ≤ C.length := by
    intro C' hC'
    have hC'_le : C'.length ≤ Fintype.card α := by
      calc C'.length = C'.toFinset.card := (List.toFinset_card_of_nodup hC'.2.1).symm
        _ ≤ Fintype.card α := Finset.card_le_univ _
    have hmem : C'.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), C', hC', rfl⟩
    rw [hClen]
    exact Finset.le_max' lens C'.length hmem
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- If `C` covers all vertices, `isHamiltonian_of_cycleList` concludes directly!
  by_cases hcov : ∀ v : α, v ∈ C
  · exact isHamiltonian_of_cycleList hcard3 C hCne hCnd hC.2.2.1 hcov (hC.2.2.2 hCne)
  -- Otherwise pick `r ∉ C`, let `R` be the component of `r` in `G - C`, and `A = N_C(R)`.
  exfalso
  push Not at hcov
  obtain ⟨r, hrC⟩ := hcov
  let rSub : ↥((C.toFinset : Set α)ᶜ) := ⟨r, by simpa using hrC⟩
  let R : Finset α := Finset.univ.filter (fun w => ∃ hw : w ∉ C,
    (G.induce ((C.toFinset : Set α)ᶜ)).Reachable rSub ⟨w, by simpa using hw⟩)
  have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrC, SimpleGraph.Reachable.refl _⟩
  have hR_notC : ∀ w ∈ R, w ∉ C := fun w hw => (Finset.mem_filter.mp hw).2.1
  have hR_chain : ∀ w₁ ∈ R, ∀ w₂ ∈ R,
      ∃ (Q : List α) (hQ : Q ≠ []), Q.Nodup ∧ Q.IsChain G.Adj ∧
        Q.head hQ = w₁ ∧ Q.getLast hQ = w₂ ∧ ∀ x ∈ Q, x ∉ C := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨h1, hr1⟩ := (Finset.mem_filter.mp hw₁).2
    obtain ⟨h2, hr2⟩ := (Finset.mem_filter.mp hw₂).2
    obtain ⟨Q, hQ, hQnd, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set (hr1.symm.trans hr2)
    exact ⟨Q, hQ, hQnd, hQch, hQh, hQl, fun x hx => by have := hQsub x hx; simpa using this⟩
  let A : Finset α := C.toFinset.filter (fun u => ∃ w ∈ R, G.Adj u w)
  have hAsub : A ⊆ C.toFinset := Finset.filter_subset _ _
  -- Step 1: `A` contains NO two consecutive vertices of `C`.
  have hnoConsec : ∀ u ∈ A, cycSucc C u ∉ A := by
    intro u hu hus
    have huC : u ∈ C := List.mem_toFinset.mp (hAsub hu)
    obtain ⟨w₁, hw₁, huw₁⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨w₂, hw₂, husw₂⟩ := (Finset.mem_filter.mp hus).2
    obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQnotC⟩ := hR_chain w₁ hw₁ w₂ hw₂
    obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, _⟩ := path_of_cycle_open hC huC
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let C' := P ++ Q
    have hC'nd : C'.Nodup := by
      refine List.nodup_append.mpr ⟨hPnd, hQnd, fun x hx y hy hxy => ?_⟩
      subst hxy; exact hQnotC x hy ((hPmem x).mp hx)
    have hC'ch : C'.IsChain G.Adj := by
      refine isChain_append_adj hPch hQch ?_
      intro _ _
      rw [hPlast, hQhead]; exact huw₁
    have hC'cl : ∀ h : C' ≠ [], G.Adj (C'.getLast h) (C'.head h) := by
      intro _
      rw [show C'.getLast _ = Q.getLast hQne from List.getLast_append_of_ne_nil _ hQne,
        show C'.head _ = P.head hPne from List.head_append_of_ne_nil hPne,
        hQlast, hPhead]
      exact husw₂.symm
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
    have hC'cyc : IsSimpleCycle G C' := ⟨by simp [C']; omega, hC'nd, hC'ch, hC'cl⟩
    have hle := hmax C' hC'cyc
    simp only [C', List.length_append, hPlen] at hle
    omega
  -- Step 2: `C.toFinset \ A` is nonempty (if `A = ∅` then `C.toFinset` is nonempty; if `u ∈ A`, `cycSucc C u ∈ C \ A`).
  have hCA_ne : ∃ z ∈ C, z ∉ A := by
    by_cases hAemp : A = ∅
    · exact ⟨C.head hCne, List.head_mem hCne, by simp [hAemp]⟩
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hAemp
      exact ⟨cycSucc C u, cycSucc_mem (by omega) u, hnoConsec u hu⟩
  obtain ⟨z₀, hz₀C, hz₀A⟩ := hCA_ne
  -- Step 3: `A` separates `r` from `z₀` in `G`, so `vertexConnectivity G ≤ A.card`.
  have hA_sep : ¬(G.induce ((A : Set α)ᶜ)).Connected := by
    intro hconnA
    have hrA : r ∉ A := fun h => hrC (List.mem_toFinset.mp (hAsub h))
    obtain ⟨p⟩ := hconnA ⟨r, by simpa using hrA⟩ ⟨z₀, by simpa using hz₀A⟩
    -- Walk along `p` from `r ∈ R` to `z₀ ∈ C`: let the first step into `C` be `x → y` (`x ∈ R, y ∈ C \ A`), contradiction!
    have haux : ∀ {a b : ↥((A : Set α)ᶜ)} (q : (G.induce ((A : Set α)ᶜ)).Walk a b),
        a.1 ∈ R → b.1 ∈ C → False := by
      intro a b q
      induction q with
      | @nil x => intro hxR hxC; exact hR_notC x.1 hxR hxC
      | @cons x y z hxy q ih =>
        intro hxR hzC
        by_cases hyC : y.1 ∈ C
        · have hyA : y.1 ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyC, x.1, hxR, hxy.symm⟩
          exact y.2 hyA
        · have hyR : y.1 ∈ R := by
            obtain ⟨hxC, hrx⟩ := (Finset.mem_filter.mp hxR).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC, ?_⟩
            have hadjC : (G.induce ((C.toFinset : Set α)ᶜ)).Adj
                ⟨x.1, by simpa using hxC⟩ ⟨y.1, by simpa using hyC⟩ := hxy
            exact hrx.trans hadjC.reachable
          exact ih hyR hzC
    exact haux p hrR hz₀C
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hκ_le_A : vertexConnectivity G ≤ A.card :=
    vertexConnectivity_le_of_not_connected_compl hA_sep
  -- Step 4: `I := insert r (A.image (cycSucc C))` is an independent set of size `A.card + 1`!
  let I : Finset α := insert r (A.image (cycSucc C))
  have hr_not_img : r ∉ A.image (cycSucc C) := by
    intro hmem
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hrC (cycSucc_mem (by omega) a)
  have hIcard : I.card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hr_not_img, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have h1 := congrArg (cycPred C) hab
    rwa [cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hAsub ha)),
      cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hAsub hb))] at h1
  have hIind : G.IsIndepSet (I : Set α) := by
    intro x hx y hy hne hxy
    simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with hxr | ⟨a₁, ha₁, rfl⟩
    · rcases hy with hyr | ⟨a₂, ha₂, rfl⟩
      · exact hne (hxr.trans hyr.symm)
      · have ha₂sA : cycSucc C a₂ ∈ A :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (cycSucc_mem (by omega) a₂),
            r, hrR, (hxr ▸ hxy).symm⟩
        exact hnoConsec a₂ ha₂ ha₂sA
    · rcases hy with hyr | ⟨a₂, ha₂, rfl⟩
      · have ha₁sA : cycSucc C a₁ ∈ A :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (cycSucc_mem (by omega) a₁),
            r, hrR, hyr ▸ hxy⟩
        exact hnoConsec a₁ ha₁ ha₁sA
      · -- `a₁, a₂ ∈ A`, `cycSucc C a₁ ~ cycSucc C a₂`! Use `path_of_cycle_succ_adj` + `Q` in `R`!
        have ha1C : a₁ ∈ C := List.mem_toFinset.mp (hAsub ha₁)
        have ha2C : a₂ ∈ C := List.mem_toFinset.mp (hAsub ha₂)
        have ha12_ne : a₁ ≠ a₂ := fun h => hne (congrArg (cycSucc C) h)
        have ha2_ns : a₂ ≠ cycSucc C a₁ := fun h => hnoConsec a₁ ha₁ (h ▸ ha₂)
        have ha2_np : a₂ ≠ cycPred C a₁ := fun h => by
          have : cycSucc C a₂ = a₁ := by rw [h, cycSucc_cycPred hCnd (by omega) ha1C]
          exact hnoConsec a₂ ha₂ (this ▸ ha₁)
        obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPhead, hPlast, _⟩ :=
          path_of_cycle_succ_adj hC ha1C ha2C ha12_ne ha2_ns ha2_np hxy
        obtain ⟨w₁, hw₁, ha₁w₁⟩ := (Finset.mem_filter.mp ha₁).2
        obtain ⟨w₂, hw₂, ha₂w₂⟩ := (Finset.mem_filter.mp ha₂).2
        obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQnotC⟩ := hR_chain w₂ hw₂ w₁ hw₁
        have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
        let C' := P ++ Q
        have hC'nd : C'.Nodup := by
          refine List.nodup_append.mpr ⟨hPnd, hQnd, fun u hu v hv huv => ?_⟩
          subst huv; exact hQnotC u hv ((hPmem u).mp hu)
        have hC'ch : C'.IsChain G.Adj := by
          refine isChain_append_adj hPch hQch ?_
          intro _ _
          rw [hPlast, hQhead]; exact ha₂w₂
        have hC'cl : ∀ h : C' ≠ [], G.Adj (C'.getLast h) (C'.head h) := by
          intro _
          rw [show C'.getLast _ = Q.getLast hQne from List.getLast_append_of_ne_nil _ hQne,
            show C'.head _ = P.head hPne from List.head_append_of_ne_nil hPne,
            hQlast, hPhead]
          exact ha₁w₁.symm
        have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
        have hC'cyc : IsSimpleCycle G C' := ⟨by simp [C']; omega, hC'nd, hC'ch, hC'cl⟩
        have hle := hmax C' hC'cyc
        simp only [C', List.length_append, hPlen] at hle
        omega
  have hIle := hα I hIind
  omega

/-! ### Section 2: The 2-Vertex Inductive Module-Fan Reduction (Master Hammer) -/

/-- **2-Vertex Inductive Module-Fan Reduction (Master Hammer)**:
Let `G` be a `3`-connected graph with vertex partition `V(G) = H_A ⊔ F_all` (`|H_A| ≥ 2`,
`|F_all| ≥ 3`) and an exact module `F ⊆ F_all` with respect to `H_A`:
- `G[H_A]` is connected;
- every `v ∈ H_A` either sees all of `F` or misses all of `F_all`;
- `y₁, y₂ ∈ F` satisfy `G.Adj y₁ y₂`;
- `F_all` admits a `1`-path cover `P_F` and a `2`-path cover `(P_F1, P_F2)` whose endpoints all lie
  in `F`.

Then the strictly smaller induced subgraph `G** := G.induce (H_A ∪ {y₁, y₂})` satisfies:
1. `largestInducedTreeSize G** ≤ largestInducedTreeSize G`,
2. `3 ≤ vertexConnectivity G**`,
3. `Fintype.card ↥((H_A ∪ {y₁, y₂} : Finset α) : Set α) < Fintype.card α`,
4. `HasHamiltonianPath G** → HasHamiltonianPath G`. -/
theorem k3_module_fan_reduction
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G)
    (H_A F_all F : Finset α)
    (hdisj : Disjoint H_A F_all)
    (hpart : H_A ∪ F_all = Finset.univ)
    (hFsub : F ⊆ F_all)
    (hHA2 : 2 ≤ H_A.card)
    (hFall3 : 3 ≤ F_all.card)
    (hHA_conn : (G.induce (H_A : Set α)).Connected)
    (hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y))
    {y₁ y₂ : α} (hy₁ : y₁ ∈ F) (hy₂ : y₂ ∈ F) (hy12 : G.Adj y₁ y₂)
    -- 1-path cover `P_F` of `F_all` with endpoints in `F`
    (P_F : List α) (hPFne : P_F ≠ []) (hPFnd : P_F.Nodup) (hPFch : P_F.IsChain G.Adj)
    (hPFcov : ∀ x, x ∈ P_F ↔ x ∈ F_all)
    (hPFh : P_F.head hPFne ∈ F) (hPFl : P_F.getLast hPFne ∈ F)
    -- 2-path cover `(P_F1, P_F2)` of `F_all` with all 4 endpoints in `F`
    (P_F1 P_F2 : List α) (hPF1ne : P_F1 ≠ []) (hPF2ne : P_F2 ≠ [])
    (hPF1nd : P_F1.Nodup) (hPF2nd : P_F2.Nodup)
    (hPF12disj : List.Disjoint P_F1 P_F2)
    (hPF1ch : P_F1.IsChain G.Adj) (hPF2ch : P_F2.IsChain G.Adj)
    (hPF12cov : ∀ x, x ∈ P_F1 ∨ x ∈ P_F2 ↔ x ∈ F_all)
    (hPF1h : P_F1.head hPF1ne ∈ F) (hPF1l : P_F1.getLast hPF1ne ∈ F)
    (hPF2h : P_F2.head hPF2ne ∈ F) (hPF2l : P_F2.getLast hPF2ne ∈ F) :
    let Vstar : Finset α := H_A ∪ {y₁, y₂}
    let Gstar := G.induce (Vstar : Set α)
    largestInducedTreeSize Gstar ≤ largestInducedTreeSize G ∧
    3 ≤ vertexConnectivity Gstar ∧
    Fintype.card ↥(Vstar : Set α) < Fintype.card α ∧
    (HasHamiltonianPath Gstar → HasHamiltonianPath G) := by
  classical
  intro Vstar Gstar
  have hy12_ne : y₁ ≠ y₂ := hy12.ne
  have hy1_Fall : y₁ ∈ F_all := hFsub hy₁
  have hy2_Fall : y₂ ∈ F_all := hFsub hy₂
  have hy1_notHA : y₁ ∉ H_A := Finset.disjoint_right.mp hdisj hy1_Fall
  have hy2_notHA : y₂ ∉ H_A := Finset.disjoint_right.mp hdisj hy2_Fall
  have hVcard : Fintype.card ↥(Vstar : Set α) = H_A.card + 2 := by
    have hcoe : Fintype.card ↥(Vstar : Set α) = Vstar.card := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [hcoe]
    have hdisjY : Disjoint H_A ({y₁, y₂} : Finset α) := by
      rw [Finset.disjoint_right]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    rw [Finset.card_union_of_disjoint hdisjY, Finset.card_pair hy12_ne]
  have hTotCard : Fintype.card α = H_A.card + F_all.card := by
    rw [← Finset.card_univ, ← hpart, Finset.card_union_of_disjoint hdisj]
  have hlt_card : Fintype.card ↥(Vstar : Set α) < Fintype.card α := by omega
  have hcard4 : 4 ≤ Fintype.card ↥(Vstar : Set α) := by omega
  have : Nontrivial ↥(Vstar : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Helper: any `v ∈ H_A` adjacent to `y ∈ F_all` is completely joined to `F`!
  have hgood_of_adj : ∀ v ∈ H_A, ∀ y ∈ F_all, G.Adj v y → ∀ z ∈ F, G.Adj v z := by
    intro v hv y hy hvy
    rcases hmod v hv with hgood | hbad
    · exact hgood
    · exact (hbad y hy hvy).elim
  -- 1. `tree(G**) ≤ tree(G)` (heredity of induced subgraphs!).
  have htree : largestInducedTreeSize Gstar ≤ largestInducedTreeSize G :=
    largestInducedTreeSize_induce_le G (Vstar : Set α)
  -- 2. `3 ≤ vertexConnectivity G**`.
  have hκ3 : 3 ≤ vertexConnectivity Gstar := by
    refine card_le_vertexConnectivity_of_forall_connected (by omega) ?_
    intro X hXlt
    have hXle2 : X.card ≤ 2 := by omega
    have hy1V : y₁ ∈ Vstar := Finset.mem_union_right H_A (by simp)
    have hy2V : y₂ ∈ Vstar := Finset.mem_union_right H_A (by simp)
    let y1Sub : ↥(Vstar : Set α) := ⟨y₁, hy1V⟩
    let y2Sub : ↥(Vstar : Set α) := ⟨y₂, hy2V⟩
    by_cases hboth : y1Sub ∈ X ∧ y2Sub ∈ X
    · -- `X = {y1Sub, y2Sub}`: `G** - X = G[H_A]`, which is connected!
      have hXeq : X = {y1Sub, y2Sub} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hboth.1
          · exact hboth.2
        · have hne_sub : y1Sub ≠ y2Sub := fun h => hy12_ne (congrArg Subtype.val h)
          rw [Finset.card_pair hne_sub]; exact hXle2
      have hnotX_of_HA : ∀ a : α, (ha : a ∈ H_A) → (⟨a, Finset.mem_union_left _ ha⟩ : ↥(Vstar : Set α)) ∉ X := by
        intro a ha hm
        rw [hXeq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · have heq : a = y₁ := congrArg Subtype.val h1; exact hy1_notHA (heq ▸ ha)
        · have heq : a = y₂ := congrArg Subtype.val h2; exact hy2_notHA (heq ▸ ha)
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < H_A.card)
      have : Nonempty ↥((X : Set ↥(Vstar : Set α))ᶜ) :=
        ⟨⟨⟨a₀, Finset.mem_union_left _ ha₀⟩, by simpa using hnotX_of_HA a₀ ha₀⟩⟩
      refine ⟨fun u v => ?_⟩
      have hmemHA : ∀ w : ↥((X : Set ↥(Vstar : Set α))ᶜ), w.1.1 ∈ H_A := by
        intro w
        rcases Finset.mem_union.mp w.1.2 with h | h
        · exact h
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h1 | h2
          · have hw1 : w.1 = y1Sub := Subtype.ext h1
            exact w.2 (by rw [hw1, hXeq]; exact Finset.mem_insert_self y1Sub _)
          · have hw2 : w.1 = y2Sub := Subtype.ext h2
            exact w.2 (by rw [hw2, hXeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y2Sub))
      have huHA : u.1.1 ∈ H_A := hmemHA u
      have hvHA : v.1.1 ∈ H_A := hmemHA v
      obtain ⟨p⟩ := hHA_conn ⟨u.1.1, huHA⟩ ⟨v.1.1, hvHA⟩
      have hlift : ∀ {a b : ↥(H_A : Set α)} (q : (G.induce (H_A : Set α)).Walk a b),
          (Gstar.induce ((X : Set ↥(Vstar : Set α))ᶜ)).Reachable
            ⟨⟨a.1, Finset.mem_union_left _ a.2⟩, by simpa using hnotX_of_HA a.1 a.2⟩
            ⟨⟨b.1, Finset.mem_union_left _ b.2⟩, by simpa using hnotX_of_HA b.1 b.2⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hstep : (Gstar.induce ((X : Set ↥(Vstar : Set α))ᶜ)).Adj
              ⟨⟨x.1, Finset.mem_union_left _ x.2⟩, by simpa using hnotX_of_HA x.1 x.2⟩
              ⟨⟨y.1, Finset.mem_union_left _ y.2⟩, by simpa using hnotX_of_HA y.1 y.2⟩ := hxy
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hstep) ih
      exact hlift p
    · -- WLOG some `y₀ ∈ {y1Sub, y2Sub}` is NOT in `X`! Every vertex of `G** - X` reaches `y₀`.
      have hy0_ex : ∃ (y0 : α) (hy0F : y0 ∈ F) (hy0V : y0 ∈ Vstar),
          (⟨y0, hy0V⟩ : ↥(Vstar : Set α)) ∉ X ∧
          (∀ y ∈ ({y₁, y₂} : Finset α), y ≠ y0 → G.Adj y y0) := by
        by_cases h1 : y1Sub ∈ X
        · have h2 : y2Sub ∉ X := fun h2 => hboth ⟨h1, h2⟩
          refine ⟨y₂, hy₂, hy2V, h2, fun y hy hne => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hy12
          · exact (hne rfl).elim
        · refine ⟨y₁, hy₁, hy1V, h1, fun y hy hne => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact (hne rfl).elim
          · exact hy12.symm
      obtain ⟨y0, hy0F, hy0V, hy0_notX, hy0_adj_other⟩ := hy0_ex
      let y0Out : ↥((X : Set ↥(Vstar : Set α))ᶜ) := ⟨⟨y0, hy0V⟩, by simpa using hy0_notX⟩
      have : Nonempty ↥((X : Set ↥(Vstar : Set α))ᶜ) := ⟨y0Out⟩
      -- Show every `u ∈ G** - X` reaches `y0Out`.
      have hreach_y0 : ∀ u : ↥((X : Set ↥(Vstar : Set α))ᶜ),
          (Gstar.induce ((X : Set ↥(Vstar : Set α))ᶜ)).Reachable u y0Out := by
        intro u
        by_cases huY : u.1.1 ∈ ({y₁, y₂} : Finset α)
        · by_cases huy0 : u.1.1 = y0
          · have : u = y0Out := Subtype.ext (Subtype.ext huy0)
            rw [this]
          · exact SimpleGraph.Adj.reachable (hy0_adj_other u.1.1 huY huy0)
        · have huHA : u.1.1 ∈ H_A := (Finset.mem_union.mp u.1.2).resolve_right huY
          -- Project `X` down to `X_G := X.image Subtype.val ∩ H_A` of size `≤ 2 < 3 ≤ κ(G)`!
          let XG : Finset α := (X.image Subtype.val) ∩ H_A
          have hXG_lt : XG.card < vertexConnectivity G := by
            have h1 : XG.card ≤ (X.image Subtype.val).card := Finset.card_le_card Finset.inter_subset_left
            have h2 : (X.image Subtype.val).card ≤ X.card := Finset.card_image_le
            omega
          have hconnG := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := XG) hXG_lt
          have hu_notXG : u.1.1 ∉ XG := by
            intro hm
            obtain ⟨x, hxX, hxu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hm).1
            exact u.2 (Subtype.ext hxu ▸ hxX)
          have hy0_notXG : y0 ∉ XG := fun hm =>
            Finset.disjoint_right.mp hdisj (hFsub hy0F) (Finset.mem_inter.mp hm).2
          obtain ⟨p⟩ := hconnG ⟨u.1.1, by simpa using hu_notXG⟩ ⟨y0, by simpa using hy0_notXG⟩
          -- Walk along `p` until the first step leaving `H_A` (entering `F_all`): the vertex just before
          -- lies in `H_A \ XG ⊆ Vstar \ X` and is adjacent to `F_all`, hence adjacent to `y0 ∈ F`!
          have hwalk_reach : ∀ {a b : ↥((XG : Set α)ᶜ)} (q : (G.induce ((XG : Set α)ᶜ)).Walk a b)
              (haHA : a.1 ∈ H_A), b.1 ∈ F_all →
              (Gstar.induce ((X : Set ↥(Vstar : Set α))ᶜ)).Reachable
                ⟨⟨a.1, Finset.mem_union_left _ haHA⟩, by
                  intro haX; exact a.2 (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, haX, rfl⟩, haHA⟩)⟩
                y0Out := by
            intro a b q
            induction q with
            | @nil x => intro hxHA hxF; exact (Finset.disjoint_left.mp hdisj hxHA hxF).elim
            | @cons x y z hxy q ih =>
              intro hxHA hzF
              by_cases hyHA : y.1 ∈ H_A
              · have hx_notX : (⟨x.1, Finset.mem_union_left _ hxHA⟩ : ↥(Vstar : Set α)) ∉ X :=
                  fun hxX => x.2 (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hxX, rfl⟩, hxHA⟩)
                have hy_notX : (⟨y.1, Finset.mem_union_left _ hyHA⟩ : ↥(Vstar : Set α)) ∉ X :=
                  fun hyX => y.2 (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hyX, rfl⟩, hyHA⟩)
                have hstep : (Gstar.induce ((X : Set ↥(Vstar : Set α))ᶜ)).Adj
                    ⟨⟨x.1, Finset.mem_union_left _ hxHA⟩, by simpa using hx_notX⟩
                    ⟨⟨y.1, Finset.mem_union_left _ hyHA⟩, by simpa using hy_notX⟩ := hxy
                exact (SimpleGraph.Adj.reachable hstep).trans (ih hyHA hzF)
              · have hyF : y.1 ∈ F_all := by
                  have := Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ y.1)
                  exact this.resolve_left hyHA
                have hxy0 : G.Adj x.1 y0 := hgood_of_adj x.1 hxHA y.1 hyF hxy y0 hy0F
                exact SimpleGraph.Adj.reachable hxy0
          exact hwalk_reach p huHA (hFsub hy0F)
      exact ⟨fun u v => (hreach_y0 u).trans (hreach_y0 v).symm⟩
  -- 3. `HasHamiltonianPath G** → HasHamiltonianPath G` (2-case splice with `P_F` or `(P_F1, P_F2)`!).
  have htrace : HasHamiltonianPath Gstar → HasHamiltonianPath G := by
    intro ⟨a, b, p, hp⟩
    let L : List α := p.support.map Subtype.val
    have hLnd : L.Nodup := hp.isPath.support_nodup.map Subtype.val_injective
    have hLch : L.IsChain G.Adj := by
      have hsub := isChain_walk_support' p
      have haux : ∀ (M : List ↥(Vstar : Set α)), M.IsChain Gstar.Adj → (M.map Subtype.val).IsChain G.Adj := by
        intro M
        induction M with
        | nil => intro _; exact List.isChain_nil
        | cons x t ih =>
          intro hM
          cases t with
          | nil => exact List.isChain_singleton _
          | cons y s =>
            have ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hM
            exact List.isChain_cons_cons.mpr ⟨hxy, ih hrest⟩
      exact haux p.support hsub
    have hLmem : ∀ x, x ∈ L ↔ x ∈ Vstar := by
      intro x
      constructor
      · intro hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
      · intro hx
        have hmem_sup : (⟨x, hx⟩ : ↥(Vstar : Set α)) ∈ p.support := hp.mem_support ⟨x, hx⟩
        exact List.mem_map.mpr ⟨⟨x, hx⟩, hmem_sup, rfl⟩
    -- Locate `y₁` and `y₂` in `L`; WLOG `y_a` appears before `y_b` (`{y_a, y_b} = {y₁, y₂}`).
    have hy1L : y₁ ∈ L := (hLmem y₁).mpr (Finset.mem_union_right H_A (by simp))
    have hy2L : y₂ ∈ L := (hLmem y₂).mpr (Finset.mem_union_right H_A (by simp))
    have hsplit_two : ∃ (ya yb : α) (R₁ R₂ R₃ : List α),
        ((ya = y₁ ∧ yb = y₂) ∨ (ya = y₂ ∧ yb = y₁)) ∧
        L = R₁ ++ ya :: (R₂ ++ yb :: R₃) := by
      obtain ⟨A₁, B₁, h1⟩ := List.append_of_mem hy1L
      have hy2_split : y₂ ∈ A₁ ∨ y₂ ∈ B₁ := by
        have h2 := hy2L
        rw [h1] at h2; simp only [List.mem_append, List.mem_cons] at h2
        rcases h2 with hA | rfl | hB
        · exact Or.inl hA
        · exact (hy12_ne rfl).elim
        · exact Or.inr hB
      rcases hy2_split with hy2A | hy2B
      · obtain ⟨R₁, R₂, hA⟩ := List.append_of_mem hy2A
        exact ⟨y₂, y₁, R₁, R₂, B₁, Or.inr ⟨rfl, rfl⟩, by rw [h1, hA]; simp [List.append_assoc]⟩
      · obtain ⟨R₂, R₃, hB⟩ := List.append_of_mem hy2B
        exact ⟨y₁, y₂, A₁, R₂, R₃, Or.inl ⟨rfl, rfl⟩, by rw [h1, hB]⟩
    obtain ⟨ya, yb, R₁, R₂, R₃, hyab_eq, hLsplit⟩ := hsplit_two
    have hya_Fall : ya ∈ F_all := by rcases hyab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyb_Fall : yb ∈ F_all := by rcases hyab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hLnd' := hLnd
    rw [hLsplit, List.nodup_append, List.nodup_cons, List.nodup_append, List.nodup_cons] at hLnd'
    obtain ⟨hR1nd, ⟨hya_not, hR2nd, ⟨hyb_not, hR3nd⟩, hR23disj⟩, hR1_disj⟩ := hLnd'
    -- Every vertex of `R₁, R₂, R₃` lies in `H_A`!
    have hR_in_HA : ∀ x, x ∈ R₁ ∨ x ∈ R₂ ∨ x ∈ R₃ → x ∈ H_A := by
      intro x hx
      have hxV : x ∈ Vstar := (hLmem x).mp (by rw [hLsplit]; simp only [List.mem_append, List.mem_cons]; tauto)
      have hne_a : x ≠ ya := by
        intro hx_eq; rw [hx_eq] at hx
        rcases hx with h1 | h2 | h3
        · exact hR1_disj ya h1 ya List.mem_cons_self rfl
        · exact hya_not (List.mem_append_left _ h2)
        · exact hya_not (List.mem_append_right _ (List.mem_cons_of_mem yb h3))
      have hne_b : x ≠ yb := by
        intro hx_eq; rw [hx_eq] at hx
        rcases hx with h1 | h2 | h3
        · exact hR1_disj yb h1 yb (List.mem_cons_of_mem ya (List.mem_append_right _ List.mem_cons_self)) rfl
        · exact hR23disj yb h2 yb List.mem_cons_self rfl
        · exact hyb_not h3
      rcases Finset.mem_union.mp hxV with hHA | hY
      · exact hHA
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hyab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with rfl | rfl <;>
          first | exact hne_a rfl | exact hne_b rfl
    have hHA_cov : ∀ x ∈ H_A, x ∈ R₁ ∨ x ∈ R₂ ∨ x ∈ R₃ := by
      intro x hxHA
      have hxL : x ∈ L := (hLmem x).mpr (Finset.mem_union_left _ hxHA)
      rw [hLsplit] at hxL
      simp only [List.mem_append, List.mem_cons] at hxL
      rcases hxL with h1 | rfl | h2 | rfl | h3
      · exact Or.inl h1
      · exact (Finset.disjoint_left.mp hdisj hxHA hya_Fall).elim
      · exact Or.inr (Or.inl h2)
      · exact (Finset.disjoint_left.mp hdisj hxHA hyb_Fall).elim
      · exact Or.inr (Or.inr h3)
    -- Extract chains and boundary adjacencies to `ya` / `yb`!
    have hR1ch : R₁.IsChain G.Adj := isChain_of_append_l (hLsplit ▸ hLch)
    have hya_rest_ch : (ya :: (R₂ ++ yb :: R₃)).IsChain G.Adj := isChain_of_append_r (hLsplit ▸ hLch)
    have hR2_rest_ch : (R₂ ++ yb :: R₃).IsChain G.Adj := (List.isChain_cons.mp hya_rest_ch).2
    have hR2ch : R₂.IsChain G.Adj := isChain_of_append_l hR2_rest_ch
    have hybR3_ch : (yb :: R₃).IsChain G.Adj := isChain_of_append_r hR2_rest_ch
    have hR3ch : R₃.IsChain G.Adj := (List.isChain_cons.mp hybR3_ch).2
    have hR1_adj_ya : ∀ h : R₁ ≠ [], G.Adj (R₁.getLast h) ya := by
      intro hR1ne
      have h1 := List.isChain_append.mp (hLsplit ▸ hLch)
      exact h1.2.2 (R₁.getLast hR1ne) (by rw [Option.mem_def, List.getLast?_eq_some_getLast hR1ne])
        ya (by simp)
    have hR3_adj_yb : ∀ h : R₃ ≠ [], G.Adj yb (R₃.head h) := by
      intro hR3ne
      have haux : ∀ (u : α) (M : List α) (hM : M ≠ []), (u :: M).IsChain G.Adj → G.Adj u (M.head hM) := by
        intro u M hM hc; cases M with | nil => exact (hM rfl).elim | cons c s => exact (List.isChain_cons_cons.mp hc).1
      exact haux yb R₃ hR3ne hybR3_ch
    have hR2_head_ya : ∀ h : R₂ ≠ [], G.Adj ya (R₂.head h) := by
      intro hR2ne
      have haux : ∀ (u : α) (M : List α) (hM : M ≠ []), (u :: M).IsChain G.Adj → G.Adj u (M.head hM) := by
        intro u M hM hc; cases M with | nil => exact (hM rfl).elim | cons c s => exact (List.isChain_cons_cons.mp hc).1
      have h1 := haux ya (R₂ ++ yb :: R₃) (List.append_ne_nil_of_left_ne_nil hR2ne _) hya_rest_ch
      rwa [List.head_append_of_ne_nil hR2ne] at h1
    have hR2_last_yb : ∀ h : R₂ ≠ [], G.Adj (R₂.getLast h) yb := by
      intro hR2ne
      have h1 := List.isChain_append.mp hR2_rest_ch
      exact h1.2.2 (R₂.getLast hR2ne) (by rw [Option.mem_def, List.getLast?_eq_some_getLast hR2ne])
        yb (by simp)
    have hR13disj : List.Disjoint R₁ R₃ := fun x hx1 hx3 =>
      hR1_disj x hx1 x (List.mem_cons_of_mem ya (List.mem_append_right _ (List.mem_cons_of_mem yb hx3))) rfl
    have hR12disj : List.Disjoint R₁ R₂ := fun x hx1 hx2 =>
      hR1_disj x hx1 x (List.mem_cons_of_mem ya (List.mem_append_left _ hx2)) rfl
    have hR23disj' : List.Disjoint R₂ R₃ := fun x hx2 hx3 =>
      hR23disj x hx2 x (List.mem_cons_of_mem yb hx3) rfl
    -- Now split on `R₂ = []` (Case 1: splice `P_F`) vs `R₂ ≠ []` (Case 2: splice `P_F1, P_F2`)!
    by_cases hR2 : R₂ = []
    · subst hR2
      let Q := R₁ ++ P_F ++ R₃
      have hQnd : Q.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hR1nd, hPFnd, fun x hx1 y hxF hxy => ?_⟩, hR3nd, ?_⟩
        · subst hxy
          exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inl hx1)) ((hPFcov x).mp hxF)
        · intro x hx y hy hxy; subst hxy
          rcases List.mem_append.mp hx with hx1 | hxF
          · exact hR13disj hx1 hy
          · exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inr (Or.inr hy))) ((hPFcov x).mp hxF)
      have hQch : Q.IsChain G.Adj := by
        have h1 : (R₁ ++ P_F).IsChain G.Adj := by
          refine isChain_append_adj hR1ch hPFch ?_
          intro hR1ne _
          exact hgood_of_adj (R₁.getLast hR1ne) (hR_in_HA _ (Or.inl (List.getLast_mem hR1ne)))
            ya hya_Fall (hR1_adj_ya hR1ne) (P_F.head hPFne) hPFh
        refine isChain_append_adj h1 hR3ch ?_
        intro _ hR3ne
        rw [List.getLast_append_of_ne_nil _ hPFne]
        exact (hgood_of_adj (R₃.head hR3ne) (hR_in_HA _ (Or.inr (Or.inr (List.head_mem hR3ne))))
          yb hyb_Fall (hR3_adj_yb hR3ne).symm (P_F.getLast hPFne) hPFl).symm
      have hQcov : ∀ x : α, x ∈ Q := by
        intro x
        rcases Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ x) with hxHA | hxF
        · rcases hHA_cov x hxHA with h1 | h2 | h3
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · simp at h2
          · exact List.mem_append_right _ h3
        · exact List.mem_append_left _ (List.mem_append_right _ ((hPFcov x).mpr hxF))
      exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov
    · -- Case 2 (`R₂ ≠ []`): `Q := R₁ ++ P_F1 ++ R₂ ++ P_F2 ++ R₃`!
      let Q := (R₁ ++ P_F1) ++ (R₂ ++ (P_F2 ++ R₃))
      have hQnd : Q.Nodup := by
        have h1 : (R₁ ++ P_F1).Nodup := List.nodup_append.mpr ⟨hR1nd, hPF1nd, fun x hx1 y hxF hxy => by
          subst hxy; exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inl hx1)) ((hPF12cov x).mp (Or.inl hxF))⟩
        have h2 : (P_F2 ++ R₃).Nodup := List.nodup_append.mpr ⟨hPF2nd, hR3nd, fun x hxF y hx3 hxy => by
          subst hxy; exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inr (Or.inr hx3))) ((hPF12cov x).mp (Or.inr hxF))⟩
        have h3 : (R₂ ++ (P_F2 ++ R₃)).Nodup := List.nodup_append.mpr ⟨hR2nd, h2, fun x hx2 y hxR hxy => by
          subst hxy
          rcases List.mem_append.mp hxR with hxF | hx3
          · exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inr (Or.inl hx2))) ((hPF12cov x).mp (Or.inr hxF))
          · exact hR23disj' hx2 hx3⟩
        refine List.nodup_append.mpr ⟨h1, h3, fun x hxL y hxR hxy => ?_⟩
        subst hxy
        rcases List.mem_append.mp hxL with hx1 | hxF1
        · rcases List.mem_append.mp hxR with hx2 | hx23
          · exact hR12disj hx1 hx2
          · rcases List.mem_append.mp hx23 with hxF2 | hx3
            · exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inl hx1)) ((hPF12cov x).mp (Or.inr hxF2))
            · exact hR13disj hx1 hx3
        · rcases List.mem_append.mp hxR with hx2 | hx23
          · exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inr (Or.inl hx2))) ((hPF12cov x).mp (Or.inl hxF1))
          · rcases List.mem_append.mp hx23 with hxF2 | hx3
            · exact hPF12disj hxF1 hxF2
            · exact Finset.disjoint_left.mp hdisj (hR_in_HA x (Or.inr (Or.inr hx3))) ((hPF12cov x).mp (Or.inl hxF1))
      have hQch : Q.IsChain G.Adj := by
        have h1 : (R₁ ++ P_F1).IsChain G.Adj := by
          refine isChain_append_adj hR1ch hPF1ch ?_
          intro hR1ne _
          exact hgood_of_adj (R₁.getLast hR1ne) (hR_in_HA _ (Or.inl (List.getLast_mem hR1ne)))
            ya hya_Fall (hR1_adj_ya hR1ne) (P_F1.head hPF1ne) hPF1h
        have h2 : (P_F2 ++ R₃).IsChain G.Adj := by
          refine isChain_append_adj hPF2ch hR3ch ?_
          intro _ hR3ne
          exact (hgood_of_adj (R₃.head hR3ne) (hR_in_HA _ (Or.inr (Or.inr (List.head_mem hR3ne))))
            yb hyb_Fall (hR3_adj_yb hR3ne).symm (P_F2.getLast hPF2ne) hPF2l).symm
        have h3 : (R₂ ++ (P_F2 ++ R₃)).IsChain G.Adj := by
          refine isChain_append_adj hR2ch h2 ?_
          intro hR2ne _
          rw [List.head_append_of_ne_nil hPF2ne]
          exact hgood_of_adj (R₂.getLast hR2ne) (hR_in_HA _ (Or.inr (Or.inl (List.getLast_mem hR2ne))))
            yb hyb_Fall (hR2_last_yb hR2ne) (P_F2.head hPF2ne) hPF2h
        refine isChain_append_adj h1 h3 ?_
        intro _ _
        rw [List.getLast_append_of_ne_nil _ hPF1ne, List.head_append_of_ne_nil hR2]
        exact (hgood_of_adj (R₂.head hR2) (hR_in_HA _ (Or.inr (Or.inl (List.head_mem hR2))))
          ya hya_Fall (hR2_head_ya hR2).symm (P_F1.getLast hPF1ne) hPF1l).symm
      have hQcov : ∀ x : α, x ∈ Q := by
        intro x
        rcases Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ x) with hxHA | hxF
        · rcases hHA_cov x hxHA with h1 | h2 | h3
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ (List.mem_append_left _ h2)
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h3))
        · rcases (hPF12cov x).mpr hxF with hF1 | hF2
          · exact List.mem_append_left _ (List.mem_append_right _ hF1)
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hF2))
      exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov
  exact ⟨htree, hκ3, hlt_card, htrace⟩

/-! ### Section 3: 3-Core Arbitrary-Distance Propagation (`ℓ ≥ 1`, `tree(G) ≤ 5`) -/

/-- Helper: attaching a finset `L` of mutually non-adjacent pendant leaves to a single vertex `r ∈ S`
of an induced tree `G[S]` preserves `IsTree`. -/
private lemma isTree_induce_attach_leaves {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {S L : Finset α} {r : α}
    (hT : (G.induce (S : Set α)).IsTree) (hr : r ∈ S)
    (hdisj : Disjoint L S) (hind : G.IsIndepSet (L : Set α))
    (hadj : ∀ u ∈ L, G.Adj u r)
    (huniq : ∀ u ∈ L, ∀ w ∈ S, G.Adj u w → w = r) :
    (G.induce ((L ∪ S : Finset α) : Set α)).IsTree := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.empty_union]; exact hT
  | @insert a L' ha ih =>
    have hdisj' : Disjoint L' S := Finset.disjoint_of_subset_left (Finset.subset_insert a L') hdisj
    have hind' : G.IsIndepSet (L' : Set α) := hind.mono (Finset.coe_subset.mpr (Finset.subset_insert a L'))
    have hadj' : ∀ u ∈ L', G.Adj u r := fun u hu => hadj u (Finset.mem_insert_of_mem hu)
    have huniq' : ∀ u ∈ L', ∀ w ∈ S, G.Adj u w → w = r :=
      fun u hu => huniq u (Finset.mem_insert_of_mem hu)
    have hT' := ih hdisj' hind' hadj' huniq'
    have ha_notU : a ∉ L' ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact ha h1
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a L') h2
    have hins := isTree_induce_insert_of_unique_adj hT' ha_notU (Finset.mem_union_right L' hr)
      (hadj a (Finset.mem_insert_self a L')) (fun w hw haw => by
        rcases Finset.mem_union.mp hw with hwL | hwS
        · exfalso
          have hne : a ≠ w := fun h => ha (h ▸ hwL)
          exact hind (Finset.mem_coe.mpr (Finset.mem_insert_self a L'))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hwL)) hne haw
        · exact huniq a (Finset.mem_insert_self a L') w hwS haw)
    rw [Finset.insert_union]; exact hins

/-- **3-Core Arbitrary-Distance Propagation Theorem (`ℓ ≥ 1`)**:
Let `G` be a connected graph with `largestInducedTreeSize G ≤ 5`, let `I` be an independent set
containing a `3`-element core `K ⊆ I` (`L := I \ K`), and let
`S₄ := {z ∉ I | |(indepNbhd G I z)| = 4}`. Suppose:
- every `z ∈ S₄` satisfies `K ⊆ indepNbhd G I z` (so `indepNbhd G I z = insert b_z K` for a unique
  leaf `b_z ∈ L`), and
- there exist `z₁, z₂ ∈ S₄` with distinct leaves `b₁ ≠ b₂ ∈ L` (`indepNbhd G I z₁ = insert b₁ K`,
  `indepNbhd G I z₂ = insert b₂ K`).

Then for EVERY vertex `x ∉ I` (at ANY graph distance `ℓ ≥ 1` from `S₄`):
if `2 ≤ (indepNbhd G I x ∩ L).card`, then NECESSARILY:
1. `indepNbhd G I x ∩ L = {b₁, b₂}`,
2. `(indepNbhd G I x ∩ K).card = 1` (hence `|(indepNbhd G I x)| = 3`), and
3. `∀ z ∈ S₄, indepNbhd G I z = insert b₁ K ∨ indepNbhd G I z = insert b₂ K` (so `|ℱ₄| = 2`). -/
theorem k3_threeCore_propagation
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hK3 : K.card = 3)
    {z₁ z₂ : α} (hz₁_notI : z₁ ∉ I) (hz₂_notI : z₂ ∉ I)
    {b₁ b₂ : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hz₁M : indepNbhd G I z₁ = insert b₁ K)
    (hz₂M : indepNbhd G I z₂ = insert b₂ K)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    {x : α} (hx_notI : x ∉ I) (hxL2 : 2 ≤ (indepNbhd G I x ∩ (I \ K)).card) :
    indepNbhd G I x ∩ (I \ K) = {b₁, b₂} ∧
    (indepNbhd G I x ∩ K).card = 1 ∧
    (∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 →
      indepNbhd G I z = insert b₁ K ∨ indepNbhd G I z = insert b₂ K) := by
  classical
  let L : Finset α := I \ K
  let M (v : α) : Finset α := indepNbhd G I v
  let S4 (z : α) : Prop := z ∉ I ∧ (M z).card = 4
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  have hM_le4 : ∀ v, v ∉ I → (M v).card ≤ 4 := by
    intro v hv
    have hT := isTree_induce_star (G := G) v (M v)
      (fun a ha => (mem_indepNbhd.mp ha).2)
      (hIind.mono (Finset.coe_subset.mpr (hMsub v)))
    have hle := card_le_largestInducedTreeSize hT
    rw [Finset.card_insert_of_notMem (fun h => hv (hMsub v h))] at hle
    omega
  have hMpart : ∀ v, (M v).card = (M v ∩ K).card + (M v ∩ L).card := by
    intro v
    have heq : M v = (M v ∩ K) ∪ (M v ∩ L) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, L, Finset.mem_sdiff]
      constructor
      · intro ha; by_cases haK : a ∈ K
        · exact Or.inl ⟨ha, haK⟩
        · exact Or.inr ⟨ha, hMsub v ha, haK⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hdj : Disjoint (M v ∩ K) (M v ∩ L) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [heq]
    exact Finset.card_union_of_disjoint hdj
  have hz₁S4 : S4 z₁ := ⟨hz₁_notI, by
    change (indepNbhd G I z₁).card = 4
    rw [hz₁M, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb₁L).2, hK3]⟩
  have hz₂S4 : S4 z₂ := ⟨hz₂_notI, by
    change (indepNbhd G I z₂).card = 4
    rw [hz₂M, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb₂L).2, hK3]⟩
  have hS4_leaf : ∀ z, S4 z → ∃ bz ∈ L, M z = insert bz K := by
    intro z hz
    have hKz : K ⊆ M z := hS4_core z hz.1 hz.2
    have hcard_sdiff : (M z \ K).card = 1 := by
      rw [Finset.card_sdiff_of_subset hKz, hz.2, hK3]
    obtain ⟨bz, hbz_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hbz_mem : bz ∈ M z \ K := hbz_eq ▸ Finset.mem_singleton_self bz
    have hbzL : bz ∈ L := Finset.mem_sdiff.mpr ⟨hMsub z (Finset.mem_sdiff.mp hbz_mem).1,
      (Finset.mem_sdiff.mp hbz_mem).2⟩
    refine ⟨bz, hbzL, ?_⟩
    ext a
    simp only [Finset.mem_insert]
    constructor
    · intro ha
      by_cases haK : a ∈ K
      · exact Or.inr haK
      · left; exact Finset.mem_singleton.mp (hbz_eq ▸ Finset.mem_sdiff.mpr ⟨ha, haK⟩)
    · rintro (rfl | haK)
      · exact (Finset.mem_sdiff.mp hbz_mem).1
      · exact hKz haK
  -- Classification of ANY vertex `v ∉ I` with `2 ≤ (M v ∩ L).card`:
  -- EITHER `v` is the exact `|ℱ₄| = 2` exception (`M v ∩ L = {b₁, b₂}`, `|M v ∩ K| = 1`),
  -- OR `v ∈ B_bad` (`M v ⊆ L`, `2 ≤ |M v| ≤ 3`, and `∀ z, S4 z → Disjoint (M v) (M z)`).
  let Bad (v : α) : Prop := v ∉ I ∧ M v ⊆ L ∧ 2 ≤ (M v).card ∧ ∀ z, S4 z → Disjoint (M v) (M z)
  have hclass : ∀ v, v ∉ I → 2 ≤ (M v ∩ L).card →
      (M v ∩ L = {b₁, b₂} ∧ (M v ∩ K).card = 1 ∧
        (∀ z, S4 z → M z = insert b₁ K ∨ M z = insert b₂ K)) ∨ Bad v := by
    intro v hv hvL2
    have hv4 : (M v).card ≤ 4 := hM_le4 v hv
    have hv_notS4 : (M v).card ≠ 4 := by
      intro h4
      have hKv : K ⊆ M v := hS4_core v hv h4
      have hKinter : M v ∩ K = K := Finset.inter_eq_right.mpr hKv
      have hp := hMpart v
      rw [hKinter, hK3] at hp; omega
    have hv3 : (M v).card ≤ 3 := by omega
    have hp := hMpart v
    have hK_cases : (M v ∩ K).card = 0 ∨ (M v ∩ K).card = 1 := by omega
    rcases hK_cases with hK0 | hK1
    · -- `M v ∩ K = ∅`, so `M v ⊆ L` and `2 ≤ |M v| ≤ 3`. Show `∀ z, S4 z → Disjoint (M v) (M z)`.
      right
      have hMvL : M v ⊆ L := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨hMsub v ha, fun haK => ?_⟩
        have hpos : 0 < (M v ∩ K).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, haK⟩⟩
        omega
      have hMv2 : 2 ≤ (M v).card := by omega
      refine ⟨hv, hMvL, hMv2, fun z hz => ?_⟩
      obtain ⟨bz, hbzL, hMz⟩ := hS4_leaf z hz
      rw [Finset.disjoint_left]
      intro a hav haz
      have haL := hMvL hav
      have ha_notK : a ∉ K := (Finset.mem_sdiff.mp haL).2
      have hne_vz : v ≠ z := fun h => hv_notS4 (h ▸ hz.2)
      -- `M v ∩ M z ⊆ {bz}` (since `M v ⊆ L` and `M z = insert bz K`), so `|M z \ M v| ≥ 3` and `|M v \ M z| ≥ 1`,
      -- giving `|M v △ M z| ≥ 4 > 3`, contradicting `indepNbhd_symmDiff_bounds`!
      have hKsub : K ⊆ M z \ M v := fun c hc =>
        Finset.mem_sdiff.mpr ⟨hMz ▸ Finset.mem_insert_of_mem hc, fun hm => (Finset.mem_sdiff.mp (hMvL hm)).2 hc⟩
      have h1 : 3 ≤ (M z \ M v).card := by have := Finset.card_le_card hKsub; omega
      have hcap_sub : M v ∩ M z ⊆ {bz} := by
        intro c hc
        have hcv := (Finset.mem_inter.mp hc).1
        have hcz := (Finset.mem_inter.mp hc).2
        rw [hMz] at hcz
        rcases Finset.mem_insert.mp hcz with h | hcK
        · rw [h]; exact Finset.mem_singleton_self bz
        · exact ((Finset.mem_sdiff.mp (hMvL hcv)).2 hcK).elim
      have hcap_le1 : (M v ∩ M z).card ≤ 1 := by
        have := Finset.card_le_card hcap_sub; simpa using this
      have hpart_v := Finset.card_sdiff_add_card_inter (M v) (M z)
      have h2 : 1 ≤ (M v \ M z).card := by omega
      have hbd := indepNbhd_symmDiff_bounds ht5 hIind hv hz.1 hne_vz
      by_cases hadj : G.Adj v z
      · have hle3 : (M v \ M z).card + (M z \ M v).card ≤ 3 := hbd.1 hadj
        omega
      · have hle2 : (M v \ M z).card + (M z \ M v).card ≤ 2 :=
          hbd.2 hadj ⟨a, Finset.mem_inter.mpr ⟨hav, haz⟩⟩
        omega
    · -- `|M v ∩ K| = 1` and `|M v ∩ L| = 2`: every `z ∈ S4` has `a₀ ∈ M v ∩ M z` forcing `bz ∈ M v ∩ L`!
      left
      obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hK1
      have ha₀_mem : a₀ ∈ M v ∩ K := ha₀_eq ▸ Finset.mem_singleton_self a₀
      have ha₀v : a₀ ∈ M v := (Finset.mem_inter.mp ha₀_mem).1
      have ha₀K : a₀ ∈ K := (Finset.mem_inter.mp ha₀_mem).2
      have hleaf_in : ∀ z, S4 z → ∀ bz ∈ L, M z = insert bz K → bz ∈ M v ∩ L := by
        intro z hz bz hbzL hMz
        by_contra hnot
        have hbz_notMv : bz ∉ M v := fun hm => hnot (Finset.mem_inter.mpr ⟨hm, hbzL⟩)
        have hne_vz : v ≠ z := fun h => hv_notS4 (h ▸ hz.2)
        have hcap_sub : M v ∩ M z ⊆ {a₀} := by
          intro c hc
          have hcv := (Finset.mem_inter.mp hc).1
          have hcz := (Finset.mem_inter.mp hc).2
          rw [hMz] at hcz
          rcases Finset.mem_insert.mp hcz with rfl | hcK
          · exact (hbz_notMv hcv).elim
          · exact ha₀_eq ▸ Finset.mem_inter.mpr ⟨hcv, hcK⟩
        have hcap_le1 : (M v ∩ M z).card ≤ 1 := by
          have := Finset.card_le_card hcap_sub; simpa using this
        have hpv := Finset.card_sdiff_add_card_inter (M v) (M z)
        have hpz := Finset.card_sdiff_add_card_inter (M z) (M v)
        have hcomm : (M z ∩ M v).card = (M v ∩ M z).card := by rw [Finset.inter_comm]
        have hbd := indepNbhd_symmDiff_bounds ht5 hIind hv hz.1 hne_vz
        have ha₀_cap : a₀ ∈ M v ∩ M z :=
          Finset.mem_inter.mpr ⟨ha₀v, hMz ▸ Finset.mem_insert_of_mem ha₀K⟩
        by_cases hadj : G.Adj v z
        · have hle3 : (M v \ M z).card + (M z \ M v).card ≤ 3 := hbd.1 hadj
          omega
        · have hle2 : (M v \ M z).card + (M z \ M v).card ≤ 2 := hbd.2 hadj ⟨a₀, ha₀_cap⟩
          omega
      have hb1_in : b₁ ∈ M v ∩ L := hleaf_in z₁ hz₁S4 b₁ hb₁L hz₁M
      have hb2_in : b₂ ∈ M v ∩ L := hleaf_in z₂ hz₂S4 b₂ hb₂L hz₂M
      have hMvL_eq : M v ∩ L = {b₁, b₂} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_pair hb12]; omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      refine ⟨hMvL_eq, hK1, fun z hz => ?_⟩
      obtain ⟨bz, hbzL, hMz⟩ := hS4_leaf z hz
      have hbz_in : bz ∈ ({b₁, b₂} : Finset α) := hMvL_eq ▸ hleaf_in z hz bz hbzL hMz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbz_in
      rcases hbz_in with rfl | rfl
      · exact Or.inl hMz
      · exact Or.inr hMz
  -- Now prove `∀ v, ¬Bad v` via shortest path to `S4`!
  have hnoBad : ∀ v, ¬Bad v := by
    intro v₀ hv₀Bad
    -- `G` is connected, so there exists a chain from `Bad` (`v₀`) to `S4` (`z₁`).
    have hEx : ∃ (P : List α) (hP : P ≠ []), P.IsChain G.Adj ∧ Bad (P.head hP) ∧ S4 (P.getLast hP) := by
      obtain ⟨w⟩ := hconn v₀ z₁
      let p := w.toPath
      have hne : p.1.support ≠ [] := Walk.support_ne_nil p.1
      refine ⟨p.1.support, hne, isChain_walk_support' p.1, ?_, ?_⟩
      · rw [Walk.head_support]; exact hv₀Bad
      · rw [Walk.getLast_support]; exact hz₁S4
    obtain ⟨P, hPne, hPnd, hPch, hPhead, hPlast, hnoS, hnoG, hnoChord, hminLen⟩ :=
      exists_min_chain_rel G.Adj Bad S4 hEx
    -- Key lemma: NO shortest `Bad`-to-`S4` chain (of length `P.length`) can have its 2nd vertex in `I`!
    have hno_step1_in_I : ∀ (Q : List α) (hQne : Q ≠ []),
        Q.length = P.length → Q.IsChain G.Adj → Bad (Q.head hQne) → S4 (Q.getLast hQne) →
        (hQ2 : 2 ≤ Q.length) → Q[1]'(by omega) ∉ I := by
      intro Q hQne hQlen hQch hQhead hQlast hQ2 hq1I
      have hQmin : ∀ (R : List α) (hR : R ≠ []), R.IsChain G.Adj → Bad (R.head hR) → S4 (R.getLast hR) →
          Q.length ≤ R.length := fun R hR hRc hRh hRl => hQlen ▸ hminLen R hR hRc hRh hRl
      have hQchord : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 2 ≤ j → ¬G.Adj Q[i] Q[j] := by
        intro i j hi hj hij hadj
        let R := Q.take (i + 1) ++ Q.drop j
        have hR1len : (Q.take (i + 1)).length = i + 1 := by simp; omega
        have hR2len : (Q.drop j).length = Q.length - j := List.length_drop
        have hR1ne : Q.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hR2ne : Q.drop j ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hRne : R ≠ [] := List.append_ne_nil_of_left_ne_nil hR1ne _
        have hRch : R.IsChain G.Adj := by
          refine isChain_append_adj (hQch.prefix (List.take_prefix _ Q)) (hQch.suffix (List.drop_suffix _ Q)) ?_
          intro _ _
          have hl : (Q.take (i + 1)).getLast hR1ne = Q[i]'hi := by
            rw [List.getLast_eq_getElem hR1ne]; simp [hR1len]
          have hh : (Q.drop j).head hR2ne = Q[j]'hj := by
            rw [List.head_eq_getElem_zero hR2ne]; simp
          rw [hl, hh]; exact hadj
        have hRh : R.head hRne = Q.head hQne := by
          rw [List.head_append_of_ne_nil hR1ne, List.head_eq_getElem_zero hR1ne, List.head_eq_getElem_zero hQne]
          simp
        have hRl : R.getLast hRne = Q.getLast hQne := by
          rw [List.getLast_append_of_ne_nil _ hR2ne, List.getLast_eq_getElem hR2ne, List.getLast_eq_getElem hQne]
          simp only [hR2len, List.getElem_drop]; congr 1; omega
        have hle := hQmin R hRne hRch (hRh ▸ hQhead) (hRl ▸ hQlast)
        simp only [R, List.length_append, hR1len, hR2len] at hle; omega
      have hQnoS : ∀ (i : ℕ) (hi : i < Q.length), 0 < i → ¬Bad Q[i] := by
        intro i hi hi0 hbi
        let R := Q.drop i
        have hRne : R ≠ [] := List.ne_nil_of_length_pos (by simp [R]; omega)
        have hRh : R.head hRne = Q[i]'hi := by rw [List.head_eq_getElem_zero hRne]; simp [R]
        have hRl : R.getLast hRne = Q.getLast hQne := by
          rw [List.getLast_eq_getElem hRne, List.getLast_eq_getElem hQne]
          simp only [R, List.length_drop, List.getElem_drop]; congr 1; omega
        have hle := hQmin R hRne (hQch.suffix (List.drop_suffix i Q)) (hRh ▸ hbi) (hRl ▸ hQlast)
        simp only [R, List.length_drop] at hle; omega
      set q0 := Q[0]'(by omega)
      set q1 := Q[1]'(by omega)
      have hq0Bad : Bad q0 := by
        change Bad Q[0]; rw [← List.head_eq_getElem_zero hQne]; exact hQhead
      have hq01 : G.Adj q0 q1 := List.isChain_iff_getElem.mp hQch 0 (by omega)
      -- Since `q1 ∈ I` and `Q.getLast ∈ S4` (`∉ I`), `Q.length ≥ 3`!
      have hQ3 : 3 ≤ Q.length := by
        by_contra hlt
        have hlen2 : Q.length = 2 := by omega
        have hlastEq : Q.getLast hQne = q1 := by
          rw [List.getLast_eq_getElem hQne]; simp [q1, hlen2]
        exact (hlastEq ▸ hQlast).1 hq1I
      set q2 := Q[2]'(by omega)
      have hq12 : G.Adj q1 q2 := List.isChain_iff_getElem.mp hQch 1 (by omega)
      have hq0_nadj_q2 : ¬G.Adj q0 q2 := hQchord 0 2 (by omega) (by omega) (by omega)
      have hq2_notI : q2 ∉ I := fun h2I => hIind hq1I h2I hq12.ne hq12
      have hq1_Mq0 : q1 ∈ M q0 := mem_indepNbhd.mpr ⟨hq1I, hq01⟩
      have hq1_Mq2 : q1 ∈ M q2 := mem_indepNbhd.mpr ⟨hq1I, hq12.symm⟩
      -- Pick `c₂ ∈ M q0` with `c₂ ≠ q1` (exists since `2 ≤ (M q0).card`).
      obtain ⟨c₂, hc₂_Mq0, hc₂_ne_q1⟩ := Finset.exists_mem_ne (by have := hq0Bad.2.2.1; omega : 1 < (M q0).card) q1
      have hc₂I : c₂ ∈ I := hMsub q0 hc₂_Mq0
      have hq0_c2 : G.Adj q0 c₂ := (mem_indepNbhd.mp hc₂_Mq0).2
      -- Prove `M q2 = {q1}`!
      have hMq2_eq : M q2 = {q1} := by
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · intro ha
          by_contra ha_ne
          -- `q1 ∈ M q2` and `a ∈ M q2` (`a ≠ q1`)!
          have haI : a ∈ I := hMsub q2 ha
          have hq1L : q1 ∈ L := hq0Bad.2.1 hq1_Mq0
          have hq1_not_b1 : q1 ≠ b₁ := fun h =>
            Finset.disjoint_left.mp (hq0Bad.2.2.2 z₁ hz₁S4) hq1_Mq0
              (by change q1 ∈ indepNbhd G I z₁; rw [h, hz₁M]; exact Finset.mem_insert_self b₁ K)
          have hq1_not_b2 : q1 ≠ b₂ := fun h =>
            Finset.disjoint_left.mp (hq0Bad.2.2.2 z₂ hz₂S4) hq1_Mq0
              (by change q1 ∈ indepNbhd G I z₂; rw [h, hz₂M]; exact Finset.mem_insert_self b₂ K)
          by_cases haL : a ∈ L
          · -- `q1, a ∈ M q2 ∩ L` so `2 ≤ (M q2 ∩ L).card`!
            have h2L : 2 ≤ (M q2 ∩ L).card := by
              have hsub : ({q1, a} : Finset α) ⊆ M q2 ∩ L := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hq1_Mq2, hq1L⟩
                · exact Finset.mem_inter.mpr ⟨ha, haL⟩
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm ha_ne)] at hle; omega
            rcases hclass q2 hq2_notI h2L with ⟨hL_eq, _, _⟩ | hq2Bad
            · have : q1 ∈ ({b₁, b₂} : Finset α) := hL_eq ▸ Finset.mem_inter.mpr ⟨hq1_Mq2, hq1L⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h
              · exact hq1_not_b1 h
              · exact hq1_not_b2 h
            · exact hQnoS 2 (by omega) (by omega) hq2Bad
          · -- `a ∈ K`! Then `a ∈ M q2 ∩ M z₁` and `q1 ∈ M q2 \ M z₁`!
            have haK : a ∈ K := by
              by_contra hnotK; exact haL (Finset.mem_sdiff.mpr ⟨haI, hnotK⟩)
            -- `q0 ≁ q2` and `q1 ∈ M q0 ∩ M q2` ⇒ `|M q0 △ M q2| ≤ 2`, forcing `M q2 \ M q0 ⊆ {a}` (size ≤ 1)
            -- so `M q2 = {q1, a}` (if `c₂ ∈ M q2`, already killed by `a ∈ L`? No, if `c₂ ∈ M q2` then `2 ≤ |M q2 ∩ L|`!).
            have hc2_not_q2 : c₂ ∉ M q2 := by
              intro hc2_Mq2
              have h2L : 2 ≤ (M q2 ∩ L).card := by
                have hsub : ({q1, c₂} : Finset α) ⊆ M q2 ∩ L := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨hq1_Mq2, hq1L⟩
                  · exact Finset.mem_inter.mpr ⟨hc2_Mq2, hq0Bad.2.1 hc₂_Mq0⟩
                have hle := Finset.card_le_card hsub; rw [Finset.card_pair hc₂_ne_q1.symm] at hle; omega
              rcases hclass q2 hq2_notI h2L with ⟨hL_eq, _, _⟩ | hq2Bad
              · have : q1 ∈ ({b₁, b₂} : Finset α) := hL_eq ▸ Finset.mem_inter.mpr ⟨hq1_Mq2, hq1L⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h
                · exact hq1_not_b1 h
                · exact hq1_not_b2 h
              · exact hQnoS 2 (by omega) (by omega) hq2Bad
            have hq0_ne_q2 : q0 ≠ q2 := by
              intro heq; exact hq0_c2.ne (by
                have := hc2_not_q2; rw [← heq] at this; exact (this hc₂_Mq0).elim)
            have hbd02 : (M q0 \ M q2).card + (M q2 \ M q0).card ≤ 2 :=
              (indepNbhd_symmDiff_bounds ht5 hIind hq0Bad.1 hq2_notI hq0_ne_q2).2
                hq0_nadj_q2 ⟨q1, Finset.mem_inter.mpr ⟨hq1_Mq0, hq1_Mq2⟩⟩
            have hc2_sd : c₂ ∈ M q0 \ M q2 := Finset.mem_sdiff.mpr ⟨hc₂_Mq0, hc2_not_q2⟩
            have ha_sd : a ∈ M q2 \ M q0 := Finset.mem_sdiff.mpr ⟨ha, fun hm =>
              (Finset.mem_sdiff.mp (hq0Bad.2.1 hm)).2 haK⟩
            have hsd1 : 1 ≤ (M q0 \ M q2).card := Finset.card_pos.mpr ⟨c₂, hc2_sd⟩
            -- Hence `(M q2 \ M q0).card ≤ 1`, so `M q2 \ M q0 = {a}`, and `M q2 ∩ M z₁ = {a}`!
            have hsd2_eq : M q2 \ M q0 = {a} := by
              symm
              refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha_sd) (by simp; omega)
            have hcap1_sub : M q2 ∩ M z₁ ⊆ {a} := by
              intro w hw
              have hw2 := (Finset.mem_inter.mp hw).1
              have hwz := (Finset.mem_inter.mp hw).2
              have hw_not0 : w ∉ M q0 := fun hm => Finset.disjoint_left.mp (hq0Bad.2.2.2 z₁ hz₁S4) hm hwz
              exact hsd2_eq ▸ Finset.mem_sdiff.mpr ⟨hw2, hw_not0⟩
            have hcap1_le : (M q2 ∩ M z₁).card ≤ 1 := by
              have := Finset.card_le_card hcap1_sub; simpa using this
            have hq2_ne_z1 : q2 ≠ z₁ := fun heq =>
              Finset.disjoint_left.mp (hq0Bad.2.2.2 z₁ hz₁S4) hq1_Mq0 (heq ▸ hq1_Mq2)
            have hbd2z := indepNbhd_symmDiff_bounds ht5 hIind hq2_notI hz₁_notI hq2_ne_z1
            have hq1_sdz : q1 ∈ M q2 \ M z₁ := Finset.mem_sdiff.mpr ⟨hq1_Mq2, fun hm =>
              Finset.disjoint_left.mp (hq0Bad.2.2.2 z₁ hz₁S4) hq1_Mq0 hm⟩
            have h1_2z : 1 ≤ (M q2 \ M z₁).card := Finset.card_pos.mpr ⟨q1, hq1_sdz⟩
            have hpz := Finset.card_sdiff_add_card_inter (M z₁) (M q2)
            have hcomm : (M z₁ ∩ M q2).card = (M q2 ∩ M z₁).card := by rw [Finset.inter_comm]
            have hz1c : (M z₁).card = 4 := hz₁S4.2
            have ha_cap : a ∈ M q2 ∩ M z₁ :=
              Finset.mem_inter.mpr ⟨ha, by change a ∈ indepNbhd G I z₁; rw [hz₁M]; exact Finset.mem_insert_of_mem haK⟩
            by_cases hadj2z : G.Adj q2 z₁
            · have hle3 : (M q2 \ M z₁).card + (M z₁ \ M q2).card ≤ 3 := hbd2z.1 hadj2z
              omega
            · have hle2 : (M q2 \ M z₁).card + (M z₁ \ M q2).card ≤ 2 := hbd2z.2 hadj2z ⟨a, ha_cap⟩
              omega
        · rintro rfl; exact hq1_Mq2
      -- Since `M q2 = {q1}` is disjoint from `M (Q.getLast)` (size 4), `q2` cannot be adjacent to `Q.getLast`,
      -- nor equal to `Q.getLast` (`1 ≠ 4`), so `Q.length ≥ 5`!
      have hQ5 : 5 ≤ Q.length := by
        by_contra hlt
        have hcases : Q.length = 3 ∨ Q.length = 4 := by omega
        rcases hcases with hlen3 | hlen4
        · have hlastEq : Q.getLast hQne = q2 := by rw [List.getLast_eq_getElem hQne]; simp [q2, hlen3]
          have h4 : (M q2).card = 4 := hlastEq ▸ hQlast.2
          rw [hMq2_eq, Finset.card_singleton] at h4; omega
        · set q3 := Q[3]'(by omega)
          have hlastEq : Q.getLast hQne = q3 := by rw [List.getLast_eq_getElem hQne]; simp [q3, hlen4]
          have hq3S4 : S4 q3 := hlastEq ▸ hQlast
          have hq23 : G.Adj q2 q3 := List.isChain_iff_getElem.mp hQch 2 (by omega)
          have hbd := (indepNbhd_symmDiff_bounds ht5 hIind hq2_notI hq3S4.1 hq23.ne).1 hq23
          have hq1_not_q3 : q1 ∉ M q3 := fun hm =>
            Finset.disjoint_left.mp (hq0Bad.2.2.2 q3 hq3S4) hq1_Mq0 hm
          have hsd1 : M q2 \ M q3 = {q1} := by
            rw [hMq2_eq]; ext a; simp only [Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hq1_not_q3⟩⟩
          have hsd2 : M q3 \ M q2 = M q3 := by
            rw [hMq2_eq]; ext a; simp only [Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, fun heq => hq1_not_q3 (heq ▸ h)⟩⟩
          rw [hsd1, hsd2, Finset.card_singleton, hq3S4.2] at hbd; omega
      -- Now `[c₂, q0, q1, q2, q3, q4]` is an induced `P₆`!
      set q3 := Q[3]'(by omega)
      set q4 := Q[4]'(by omega)
      have hq23 : G.Adj q2 q3 := List.isChain_iff_getElem.mp hQch 2 (by omega)
      have hq34 : G.Adj q3 q4 := List.isChain_iff_getElem.mp hQch 3 (by omega)
      have hc2_nadj_q1 : ¬G.Adj c₂ q1 := fun h => hIind hc₂I hq1I hc₂_ne_q1 h
      have hc2_nadj_q2 : ¬G.Adj c₂ q2 := fun h => by
        have hm : c₂ ∈ M q2 := mem_indepNbhd.mpr ⟨hc₂I, h.symm⟩
        rw [hMq2_eq, Finset.mem_singleton] at hm; exact hc₂_ne_q1 hm
      have hc2_nadj_ge3 : ∀ (j : ℕ) (hj : j < Q.length), 3 ≤ j → ¬G.Adj c₂ Q[j] := by
        intro j hj hj3 hadj
        let R := q0 :: c₂ :: Q.drop j
        have hRne : R ≠ [] := List.cons_ne_nil _ _
        have hdrop_ne : Q.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        have hRch : R.IsChain G.Adj := by
          refine List.isChain_cons_cons.mpr ⟨hq0_c2, ?_⟩
          refine isChain_append_adj (List.isChain_singleton c₂) (hQch.suffix (List.drop_suffix j Q)) ?_
          intro _ _
          rw [List.getLast_singleton, List.head_eq_getElem_zero hdrop_ne]; simpa using hadj
        have hRl : R.getLast hRne = Q.getLast hQne := by
          dsimp only [R]
          rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hdrop_ne,
            List.getLast_eq_getElem hdrop_ne, List.getLast_eq_getElem hQne]
          simp only [List.length_drop, List.getElem_drop]; congr 1; omega
        have hle := hQmin R hRne hRch hq0Bad (hRl ▸ hQlast)
        simp only [R, List.length_cons, List.length_drop] at hle; omega
      have hq_ne : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length), i + 2 ≤ j → Q[i] ≠ Q[j] := by
        intro i j hi hj hij heq
        let R := Q.take i ++ Q.drop j
        have hR2ne : Q.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        have hRne : R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hR2ne
        have hRch : R.IsChain G.Adj := by
          refine isChain_append_adj (hQch.prefix (List.take_prefix i Q)) (hQch.suffix (List.drop_suffix j Q)) ?_
          intro h1ne _
          have hi0 : 0 < i := by
            by_contra h0; have : i = 0 := by omega
            exact h1ne (by simp [this])
          have hR1len : (Q.take i).length = i := by simp; omega
          rw [List.getLast_eq_getElem h1ne, List.head_eq_getElem_zero hR2ne]
          simp only [hR1len, List.getElem_take, List.getElem_drop, Nat.add_zero, ← heq]
          simpa [show i - 1 + 1 = i by omega] using List.isChain_iff_getElem.mp hQch (i - 1) (by omega)
        have hRh : R.head hRne = Q.head hQne := by
          cases i with
          | zero =>
            simp only [R, List.take_zero, List.nil_append]
            rw [List.head_eq_getElem_zero hR2ne, List.head_eq_getElem_zero hQne]
            simpa using heq.symm
          | succ i' =>
            have h1ne : Q.take (i' + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.head_append_of_ne_nil h1ne, List.head_eq_getElem_zero h1ne, List.head_eq_getElem_zero hQne]; simp
        have hRl : R.getLast hRne = Q.getLast hQne := by
          rw [List.getLast_append_of_ne_nil _ hR2ne, List.getLast_eq_getElem hR2ne, List.getLast_eq_getElem hQne]
          simp only [List.length_drop, List.getElem_drop]; congr 1; omega
        have hle := hQmin R hRne hRch (hRh ▸ hQhead) (hRl ▸ hQlast)
        simp only [R, List.length_append, List.length_take, List.length_drop] at hle; omega
      have hc2_ne_ge2 : ∀ (j : ℕ) (hj : j < Q.length), 2 ≤ j → c₂ ≠ Q[j] := fun j hj hj2 heq =>
        hQchord 0 j (by omega) hj hj2 (heq ▸ hq0_c2)
      exact no_P6_of_tree_le_five ht5 hq0_c2.symm hq01 hq12 hq23 hq34
        hc2_nadj_q1 hc2_nadj_q2 (hc2_nadj_ge3 3 (by omega) (by omega)) (hc2_nadj_ge3 4 (by omega) (by omega))
        hq0_nadj_q2 (hQchord 0 3 (by omega) (by omega) (by omega)) (hQchord 0 4 (by omega) (by omega) (by omega))
        (hQchord 1 3 (by omega) (by omega) (by omega)) (hQchord 1 4 (by omega) (by omega) (by omega))
        (hQchord 2 4 (by omega) (by omega) (by omega))
        hc₂_ne_q1 (hc2_ne_ge2 2 (by omega) (by omega)) (hc2_ne_ge2 3 (by omega) (by omega)) (hc2_ne_ge2 4 (by omega) (by omega))
        (hq_ne 0 2 (by omega) (by omega) (by omega)) (hq_ne 0 3 (by omega) (by omega) (by omega)) (hq_ne 0 4 (by omega) (by omega) (by omega))
        (hq_ne 1 3 (by omega) (by omega) (by omega)) (hq_ne 1 4 (by omega) (by omega) (by omega))
        (hq_ne 2 4 (by omega) (by omega) (by omega))
    -- Now analyze `P.length` (`P.length ≥ 2`, since `Bad p0` and `S4 p_last` are disjoint: `|M p0| ≤ 3 < 4`)!
    set p0 := P[0]'(List.length_pos_of_ne_nil hPne)
    have hp0Bad : Bad p0 := by
      change Bad (P[0]'(List.length_pos_of_ne_nil hPne))
      rw [← List.head_eq_getElem_zero hPne]; exact hPhead
    have hP2 : 2 ≤ P.length := by
      by_contra hlt
      have hlen1 : P.length = 1 := by have := List.length_pos_of_ne_nil hPne; omega
      have hlastEq : P.getLast hPne = p0 := by rw [List.getLast_eq_getElem hPne]; simp [p0, hlen1]
      have h4 : (M p0).card = 4 := (hlastEq ▸ hPlast).2
      have h3 : (M p0).card ≤ 3 := by
        have hle := hM_le4 p0 hp0Bad.1
        have hnot4 : (M p0).card ≠ 4 := fun h => by
          have hK := hS4_core p0 hp0Bad.1 h
          obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
          exact (Finset.mem_sdiff.mp (hp0Bad.2.1 (hK haK))).2 haK
        omega
      omega
    set p1 := P[1]'(by omega)
    have hp01 : G.Adj p0 p1 := List.isChain_iff_getElem.mp hPch 0 (by omega)
    have hp1_notI : p1 ∉ I := hno_step1_in_I P hPne rfl hPch hPhead hPlast hP2
    -- Case `P.length = 2` (`p0 ~ p1 ∈ S4`): `|M p0 △ M p1| ≥ 2 + 4 = 6 > 3`, contradiction!
    by_cases hlen2 : P.length = 2
    · have hp1S4 : S4 p1 := by
        have hlastEq : P.getLast hPne = p1 := by rw [List.getLast_eq_getElem hPne]; simp [p1, hlen2]
        exact hlastEq ▸ hPlast
      have hdj := hp0Bad.2.2.2 p1 hp1S4
      have hbd := (indepNbhd_symmDiff_bounds ht5 hIind hp0Bad.1 hp1S4.1 hp01.ne).1 hp01
      rw [Finset.sdiff_eq_self_of_disjoint hdj, Finset.sdiff_eq_self_of_disjoint hdj.symm, hp1S4.2] at hbd
      have := hp0Bad.2.2.1; omega
    have hP3 : 3 ≤ P.length := by omega
    set p2 := P[2]'(by omega)
    have hp12 : G.Adj p1 p2 := List.isChain_iff_getElem.mp hPch 1 (by omega)
    have hp0_nadj_p2 : ¬G.Adj p0 p2 := hnoChord 0 2 (by omega) (by omega) (by omega)
    have hp1_notS4 : ¬S4 p1 := hnoG 1 (by omega) (by omega)
    have hp1_le3 : (M p1).card ≤ 3 := by
      have := hM_le4 p1 hp1_notI
      have hne4 : (M p1).card ≠ 4 := fun h => hp1_notS4 ⟨hp1_notI, h⟩
      omega
    -- Case `P.length = 3` (`p0 ~ p1 ~ p2 ∈ S4`): `{p0, p1, p2} ∪ ((M p0 ∪ M p2) \ M p1)` is an induced tree of size ≥ 6!
    by_cases hlen3 : P.length = 3
    · have hp2S4 : S4 p2 := by
        have hlastEq : P.getLast hPne = p2 := by rw [List.getLast_eq_getElem hPne]; simp [p2, hlen3]
        exact hlastEq ▸ hPlast
      have hdj := hp0Bad.2.2.2 p2 hp2S4
      have hp0_ne_p2 : p0 ≠ p2 := fun h => by
        have h1 := List.nodup_iff_injective_getElem.mp hPnd
          (show P[(⟨0, by omega⟩ : Fin P.length)] = P[(⟨2, by omega⟩ : Fin P.length)] from h)
        simp at h1
      let P3 : Finset α := {p2, p1, p0}
      have hT0 := isTree_induce_singleton G p0
      have hT1 := isTree_induce_insert_of_unique_adj hT0 (by simp [hp01.ne.symm]) (by simp) hp01.symm
        (fun w hw _ => by simpa using hw)
      have hT2 : (G.induce (P3 : Set α)).IsTree :=
        isTree_induce_insert_of_unique_adj hT1 (by simp [hp12.ne.symm, hp0_ne_p2.symm]) (by simp) hp12.symm
          (fun w hw hwp2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · rfl
            · exact (hp0_nadj_p2 hwp2.symm).elim)
      let U0 : Finset α := M p0 \ M p1
      let U2 : Finset α := M p2 \ M p1
      have hU0_I : U0 ⊆ I := Finset.sdiff_subset.trans (hMsub p0)
      have hU2_I : U2 ⊆ I := Finset.sdiff_subset.trans (hMsub p2)
      have hU0_disj_P3 : Disjoint U0 P3 := by
        rw [Finset.disjoint_left]; intro u hu hu3
        simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hu3
        rcases hu3 with rfl | rfl | rfl
        · exact hp2S4.1 (hU0_I hu)
        · exact hp1_notI (hU0_I hu)
        · exact hp0Bad.1 (hU0_I hu)
      have hT3 := isTree_induce_attach_leaves hT2 (by simp [P3]) hU0_disj_P3
        (hIind.mono (Finset.coe_subset.mpr hU0_I))
        (fun u hu => (mem_indepNbhd.mp (Finset.mem_sdiff.mp hu).1).2.symm)
        (fun u hu w hw huw => by
          simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exfalso; exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mp hu).1
              (mem_indepNbhd.mpr ⟨hU0_I hu, huw.symm⟩)
          · exfalso; exact (Finset.mem_sdiff.mp hu).2 (mem_indepNbhd.mpr ⟨hU0_I hu, huw.symm⟩)
          · rfl)
      have hU2_disj : Disjoint U2 (U0 ∪ P3) := by
        rw [Finset.disjoint_left]; intro u hu hu'
        rcases Finset.mem_union.mp hu' with hu0 | hu3
        · exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mp hu0).1 (Finset.mem_sdiff.mp hu).1
        · simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hu3
          rcases hu3 with rfl | rfl | rfl
          · exact hp2S4.1 (hU2_I hu)
          · exact hp1_notI (hU2_I hu)
          · exact hp0Bad.1 (hU2_I hu)
      have hT4 := isTree_induce_attach_leaves hT3 (by simp [P3]) hU2_disj
        (hIind.mono (Finset.coe_subset.mpr hU2_I))
        (fun u hu => (mem_indepNbhd.mp (Finset.mem_sdiff.mp hu).1).2.symm)
        (fun u hu w hw huw => by
          rcases Finset.mem_union.mp hw with hw0 | hw3
          · exfalso; exact hIind (hU2_I hu) (hU0_I hw0) huw.ne huw
          · simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hw3
            rcases hw3 with rfl | rfl | rfl
            · rfl
            · exfalso; exact (Finset.mem_sdiff.mp hu).2 (mem_indepNbhd.mpr ⟨hU2_I hu, huw.symm⟩)
            · exfalso; exact Finset.disjoint_left.mp hdj
                (mem_indepNbhd.mpr ⟨hU2_I hu, huw.symm⟩) (Finset.mem_sdiff.mp hu).1)
      have hle := card_le_largestInducedTreeSize hT4
      have hU02_disj : Disjoint U0 U2 := hdj.mono Finset.sdiff_subset Finset.sdiff_subset
      have hU02_union : U0 ∪ U2 = (M p0 ∪ M p2) \ M p1 := by
        ext a; simp only [U0, U2, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hU_card : 3 ≤ U0.card + U2.card := by
        rw [← Finset.card_union_of_disjoint hU02_disj, hU02_union]
        have hsub : M p0 ∪ M p2 ⊆ ((M p0 ∪ M p2) \ M p1) ∪ M p1 := by
          intro a ha; by_cases h : a ∈ M p1
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        have hle1 := Finset.card_le_card hsub
        have hle2 := Finset.card_union_le ((M p0 ∪ M p2) \ M p1) (M p1)
        rw [Finset.card_union_of_disjoint hdj, hp2S4.2] at hle1
        have := hp0Bad.2.2.1; omega
      have hP3_card : P3.card = 3 := by simp [P3, hp01.ne.symm, hp12.ne.symm, hp0_ne_p2.symm]
      rw [Finset.card_union_of_disjoint hU2_disj, Finset.card_union_of_disjoint hU0_disj_P3, hP3_card] at hle
      omega
    -- Now `P.length ≥ 4`! Pick `c₂ ∈ M p0 \ M p1` (if `M p0 ⊆ M p1`, then `p1 ∈ Bad` contradicts `hnoS`).
    have hP4 : 4 ≤ P.length := by omega
    have hnot_sub : ¬(M p0 ⊆ M p1) := by
      intro hsub
      have h2L : 2 ≤ (M p1 ∩ L).card := by
        have hsub' : M p0 ⊆ M p1 ∩ L := fun a ha => Finset.mem_inter.mpr ⟨hsub ha, hp0Bad.2.1 ha⟩
        have hle := Finset.card_le_card hsub'; have := hp0Bad.2.2.1; omega
      rcases hclass p1 hp1_notI h2L with ⟨hL_eq, _, _⟩ | hp1Bad
      · obtain ⟨a, ha0⟩ := Finset.card_pos.mp (by have := hp0Bad.2.2.1; omega : 0 < (M p0).card)
        have ha12 : a ∈ ({b₁, b₂} : Finset α) := hL_eq ▸ Finset.mem_inter.mpr ⟨hsub ha0, hp0Bad.2.1 ha0⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha12
        rcases ha12 with h | h
        · exact Finset.disjoint_left.mp (hp0Bad.2.2.2 z₁ hz₁S4) ha0
            (by change a ∈ indepNbhd G I z₁; rw [h, hz₁M]; exact Finset.mem_insert_self b₁ K)
        · exact Finset.disjoint_left.mp (hp0Bad.2.2.2 z₂ hz₂S4) ha0
            (by change a ∈ indepNbhd G I z₂; rw [h, hz₂M]; exact Finset.mem_insert_self b₂ K)
      · exact hnoS 1 (by omega) (by omega) hp1Bad
    obtain ⟨c₂, hc₂_Mq0, hc₂_not_Mp1⟩ := Finset.not_subset.mp hnot_sub
    have hc₂I : c₂ ∈ I := hMsub p0 hc₂_Mq0
    have hp0_c2 : G.Adj p0 c₂ := (mem_indepNbhd.mp hc₂_Mq0).2
    have hc2_nadj_p1 : ¬G.Adj c₂ p1 := fun h => hc₂_not_Mp1 (mem_indepNbhd.mpr ⟨hc₂I, h.symm⟩)
    -- `c₂ ≁ p2` (otherwise `[p0, c₂] ++ P.drop 2` has length `P.length` and 2nd vertex `c₂ ∈ I`, contradicting `hno_step1_in_I`!)
    have hc2_nadj_p2 : ¬G.Adj c₂ p2 := by
      intro hadj
      let Q := p0 :: c₂ :: P.drop 2
      have hdrop_ne : P.drop 2 ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hQne : Q ≠ [] := List.cons_ne_nil _ _
      have hQlen : Q.length = P.length := by simp [Q]; omega
      have hQch : Q.IsChain G.Adj := by
        refine List.isChain_cons_cons.mpr ⟨hp0_c2, ?_⟩
        refine isChain_append_adj (List.isChain_singleton c₂) (hPch.suffix (List.drop_suffix 2 P)) ?_
        intro _ _
        rw [List.getLast_singleton, List.head_eq_getElem_zero hdrop_ne]; simpa [p2] using hadj
      have hQl : Q.getLast hQne = P.getLast hPne := by
        dsimp only [Q]
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hdrop_ne,
          List.getLast_eq_getElem hdrop_ne, List.getLast_eq_getElem hPne]
        simp only [List.length_drop, List.getElem_drop]; congr 1; omega
      exact hno_step1_in_I Q hQne hQlen hQch hp0Bad (hQl ▸ hPlast) (by omega) hc₂I
    have hc2_nadj_ge3 : ∀ (j : ℕ) (hj : j < P.length), 3 ≤ j → ¬G.Adj c₂ P[j] := by
      intro j hj hj3 hadj
      let R := p0 :: c₂ :: P.drop j
      have hdrop_ne : P.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hRch : R.IsChain G.Adj := by
        refine List.isChain_cons_cons.mpr ⟨hp0_c2, ?_⟩
        refine isChain_append_adj (List.isChain_singleton c₂) (hPch.suffix (List.drop_suffix j P)) ?_
        intro _ _
        rw [List.getLast_singleton, List.head_eq_getElem_zero hdrop_ne]; simpa using hadj
      have hRl : R.getLast hRne = P.getLast hPne := by
        dsimp only [R]
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hdrop_ne,
          List.getLast_eq_getElem hdrop_ne, List.getLast_eq_getElem hPne]
        simp only [List.length_drop, List.getElem_drop]; congr 1; omega
      have hle := hminLen R hRne hRch hp0Bad (hRl ▸ hPlast)
      simp only [R, List.length_cons, List.length_drop] at hle; omega
    have hp_ne : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
      fun i j hi hj hij heq => hij (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hPnd
        (show P[(⟨i, hi⟩ : Fin P.length)] = P[(⟨j, hj⟩ : Fin P.length)] from heq)))
    have hc2_ne_p1 : c₂ ≠ p1 := fun h => hp1_notI (h ▸ hc₂I)
    have hc2_ne_ge2 : ∀ (j : ℕ) (hj : j < P.length), 2 ≤ j → c₂ ≠ P[j] := fun j hj hj2 heq =>
      hnoChord 0 j (by omega) hj hj2 (heq ▸ hp0_c2)
    set p3 := P[3]'(by omega)
    have hp23 : G.Adj p2 p3 := List.isChain_iff_getElem.mp hPch 2 (by omega)
    -- If `P.length ≥ 5`, `[c₂, p0, p1, p2, p3, p4]` is an induced `P₆`!
    by_cases hP5 : 5 ≤ P.length
    · set p4 := P[4]'(by omega)
      have hp34 : G.Adj p3 p4 := List.isChain_iff_getElem.mp hPch 3 (by omega)
      exact no_P6_of_tree_le_five ht5 hp0_c2.symm hp01 hp12 hp23 hp34
        hc2_nadj_p1 hc2_nadj_p2 (hc2_nadj_ge3 3 (by omega) (by omega)) (hc2_nadj_ge3 4 (by omega) (by omega))
        hp0_nadj_p2 (hnoChord 0 3 (by omega) (by omega) (by omega)) (hnoChord 0 4 (by omega) (by omega) (by omega))
        (hnoChord 1 3 (by omega) (by omega) (by omega)) (hnoChord 1 4 (by omega) (by omega) (by omega))
        (hnoChord 2 4 (by omega) (by omega) (by omega))
        hc2_ne_p1 (hc2_ne_ge2 2 (by omega) (by omega)) (hc2_ne_ge2 3 (by omega) (by omega)) (hc2_ne_ge2 4 (by omega) (by omega))
        (hp_ne 0 2 (by omega) (by omega) (by omega)) (hp_ne 0 3 (by omega) (by omega) (by omega)) (hp_ne 0 4 (by omega) (by omega) (by omega))
        (hp_ne 1 3 (by omega) (by omega) (by omega)) (hp_ne 1 4 (by omega) (by omega) (by omega))
        (hp_ne 2 4 (by omega) (by omega) (by omega))
    -- Remaining case: `P.length = 4`, so `p3 = P.getLast ∈ S4`!
    have hlen4 : P.length = 4 := by omega
    have hp3S4 : S4 p3 := by
      have hlastEq : P.getLast hPne = p3 := by rw [List.getLast_eq_getElem hPne]; simp [p3, hlen4]
      exact hlastEq ▸ hPlast
    -- If `∃ a ∈ M p3 \ (M p1 ∪ M p2)`, `[c₂, p0, p1, p2, p3, a]` is an induced `P₆`!
    by_cases hcov : M p3 ⊆ M p1 ∪ M p2
    · -- `M p3 ⊆ M p1 ∪ M p2`!
      -- First `p2 ∉ I` (if `p2 ∈ I`, `M p2 = ∅`, so `M p3 ⊆ M p1`, forcing `p1 ∈ S4`, contradicting `hp1_notS4`).
      have hp2_notI : p2 ∉ I := by
        intro hp2I
        have hMp2_emp : M p2 = ∅ := by
          ext a; simp only [Finset.notMem_empty, iff_false]
          intro ha; exact hIind hp2I (hMsub p2 ha) (mem_indepNbhd.mp ha).2.ne (mem_indepNbhd.mp ha).2
        rw [hMp2_emp, Finset.union_empty] at hcov
        have hle := Finset.card_le_card hcov
        rw [hp3S4.2] at hle; omega
      have hp2_notS4 : ¬S4 p2 := hnoG 2 (by omega) (by omega)
      have hp2_le3 : (M p2).card ≤ 3 := by
        have := hM_le4 p2 hp2_notI
        have hne4 : (M p2).card ≠ 4 := fun h => hp2_notS4 ⟨hp2_notI, h⟩
        omega
      -- Since `|M p3| = 4` and `|M p2| ≤ 3` and `M p3 ⊆ M p1 ∪ M p2`, `(M p1 ∩ M p3).Nonempty`!
      have hcap13_ne : (M p1 ∩ M p3).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub2 : M p3 ⊆ M p2 := fun a ha => by
          rcases Finset.mem_union.mp (hcov ha) with h1 | h2
          · exfalso; have : a ∈ M p1 ∩ M p3 := Finset.mem_inter.mpr ⟨h1, ha⟩
            rw [hemp] at this; exact Finset.notMem_empty a this
          · exact h2
        have hle := Finset.card_le_card hsub2; rw [hp3S4.2] at hle; omega
      -- Now the 1-line arithmetic contradiction from `p1 ≁ p3` (`≤ 2`) and `p0 ~ p1` (`≤ 3`)!
      have hbd13 : (M p1 \ M p3).card + (M p3 \ M p1).card ≤ 2 :=
        (indepNbhd_symmDiff_bounds ht5 hIind hp1_notI hp3S4.1
          (hp_ne 1 3 (by omega) (by omega) (by omega))).2 (hnoChord 1 3 (by omega) (by omega) (by omega)) hcap13_ne
      have hbd01 : (M p0 \ M p1).card + (M p1 \ M p0).card ≤ 3 :=
        (indepNbhd_symmDiff_bounds ht5 hIind hp0Bad.1 hp1_notI hp01.ne).1 hp01
      have hdj03 := hp0Bad.2.2.2 p3 hp3S4
      have hleA : (M p0 ∩ M p1).card ≤ (M p1 \ M p3).card := Finset.card_le_card (fun a ha =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2, fun h3 =>
          Finset.disjoint_left.mp hdj03 (Finset.mem_inter.mp ha).1 h3⟩)
      have hleB : (M p3 ∩ M p1).card ≤ (M p1 \ M p0).card := Finset.card_le_card (fun a ha =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2, fun h0 =>
          Finset.disjoint_left.mp hdj03 h0 (Finset.mem_inter.mp ha).1⟩)
      have hp0_eq := Finset.card_sdiff_add_card_inter (M p0) (M p1)
      have hp3_eq := Finset.card_sdiff_add_card_inter (M p3) (M p1)
      have hp0_ge2 := hp0Bad.2.2.1
      have hp3_eq4 := hp3S4.2
      omega
    · -- `∃ a ∈ M p3 \ (M p1 ∪ M p2)`: `[c₂, p0, p1, p2, p3, a]` is an induced `P₆`!
      obtain ⟨a, ha3, ha_not12⟩ := Finset.not_subset.mp hcov
      have haI : a ∈ I := hMsub p3 ha3
      have hp3a : G.Adj p3 a := (mem_indepNbhd.mp ha3).2
      have ha_not1 : a ∉ M p1 := fun h => ha_not12 (Finset.mem_union_left _ h)
      have ha_not2 : a ∉ M p2 := fun h => ha_not12 (Finset.mem_union_right _ h)
      have hdj03 := hp0Bad.2.2.2 p3 hp3S4
      have ha_ne_c2 : c₂ ≠ a := fun h => Finset.disjoint_left.mp hdj03 hc₂_Mq0 (h ▸ ha3)
      have ha_ne_p0 : p0 ≠ a := fun h => hp0Bad.1 (h ▸ haI)
      have ha_ne_p1 : p1 ≠ a := fun h => hp1_notI (h ▸ haI)
      have ha_ne_p2 : p2 ≠ a := fun h => ha_not1 (mem_indepNbhd.mpr ⟨haI, h ▸ hp12⟩)
      have ha_nadj_c2 : ¬G.Adj c₂ a := fun h => hIind hc₂I haI ha_ne_c2 h
      have ha_nadj_p0 : ¬G.Adj p0 a := fun h => Finset.disjoint_left.mp hdj03 (mem_indepNbhd.mpr ⟨haI, h⟩) ha3
      have ha_nadj_p1 : ¬G.Adj p1 a := fun h => ha_not1 (mem_indepNbhd.mpr ⟨haI, h⟩)
      have ha_nadj_p2 : ¬G.Adj p2 a := fun h => ha_not2 (mem_indepNbhd.mpr ⟨haI, h⟩)
      exact no_P6_of_tree_le_five ht5 hp0_c2.symm hp01 hp12 hp23 hp3a
        hc2_nadj_p1 hc2_nadj_p2 (hc2_nadj_ge3 3 (by omega) (by omega)) ha_nadj_c2
        hp0_nadj_p2 (hnoChord 0 3 (by omega) (by omega) (by omega)) ha_nadj_p0
        (hnoChord 1 3 (by omega) (by omega) (by omega)) ha_nadj_p1
        ha_nadj_p2
        hc2_ne_p1 (hc2_ne_ge2 2 (by omega) (by omega)) (hc2_ne_ge2 3 (by omega) (by omega)) ha_ne_c2
        (hp_ne 0 2 (by omega) (by omega) (by omega)) (hp_ne 0 3 (by omega) (by omega) (by omega)) ha_ne_p0
        (hp_ne 1 3 (by omega) (by omega) (by omega)) ha_ne_p1
        ha_ne_p2
  -- Apply `hclass` and `hnoBad` directly to `x`!
  rcases hclass x hx_notI hxL2 with hres | hxBad
  · exact ⟨hres.1, hres.2.1, fun z hzI hz4 => hres.2.2 z ⟨hzI, hz4⟩⟩
  · exact (hnoBad x hxBad).elim

/-! ### Section 4: 2-Connected Good-Endpoint Hamiltonian Path Theorem (`H⁺ = H + w*`) -/

/-- Auxiliary graph `H⁺` on `Option α` obtained by adjoining a vertex `none` whose neighborhood is
exactly `A ⊆ V(H)`. -/
def apexGraph {α : Type*} [DecidableEq α] (H : SimpleGraph α) (A : Finset α) :
    SimpleGraph (Option α) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => v ∈ A
    | some v, none => v ∈ A
    | some u, some v => H.Adj u v
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h => by cases x; exact h; exact H.loopless.irrefl _ h⟩

/-- **2-Connected Good-Endpoint Hamiltonian Path Theorem**:
Let `H` be a `2`-connected finite graph covered by `A ∪ Q₀ = V(H)` such that:
1. `α(H) ≤ 3`,
2. `α(Q₀) ≤ 2`,
3. no vertex set `X` of size `≤ 2` separates any `q ∈ Q₀ \ X` from `A \ X` in `H`.

Then `H` admits a Hamiltonian path (as a `Nodup` `H.Adj`-chain `L` covering all vertices of `α`)
whose BOTH endpoints (`L.head` and `L.getLast`) lie in `A`. -/
theorem goodEndpoint_hamiltonianPath_of_twoConnected
    {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (h2 : 2 ≤ vertexConnectivity H)
    {A Q₀ : Finset α} (hpart : A ∪ Q₀ = Finset.univ)
    (hαH : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ 3)
    (hαQ : ∀ I : Finset α, I ⊆ Q₀ → H.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hnoSep : ∀ X : Finset α, X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set α)ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain H.Adj ∧ (∀ v : α, v ∈ L) ∧ L.head hL ∈ A ∧ L.getLast hL ∈ A := by
  classical
  let Hplus := apexGraph H A
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  have hcard4 : 4 ≤ Fintype.card (Option α) := by simp [Fintype.card_option]; omega
  have : Nontrivial (Option α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Step 1: `3 ≤ vertexConnectivity Hplus`.
  have hκ3 : 3 ≤ vertexConnectivity Hplus := by
    refine card_le_vertexConnectivity_of_forall_connected (by omega) ?_
    intro X hXlt
    have hXle2 : X.card ≤ 2 := by omega
    let S : Finset α := Finset.univ.filter (fun v : α => some v ∈ X)
    by_cases hnone : none ∈ X
    · -- `none ∈ X`, so `S.card ≤ 1 < 2 ≤ κ(H)`, and `Hplus - X ≃ H - S` is connected!
      have hS_lt : S.card < vertexConnectivity H := by
        have hsub : insert (none : Option α) (S.image Option.some) ⊆ X := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxm
          · exact hnone
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxm
            exact (Finset.mem_filter.mp hv).2
        have hle := Finset.card_le_card hsub
        have hnot : (none : Option α) ∉ S.image Option.some := by
          intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm; exact Option.some_ne_none v hv
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective S (Option.some_injective α)] at hle
        omega
      have hconnS := connected_induce_compl_of_card_lt_vertexConnectivity (G := H) (S := S) hS_lt
      have hne_out : Nonempty ↥((X : Set (Option α))ᶜ) := by
        obtain ⟨⟨v, hv⟩⟩ := hconnS.nonempty
        have hv_notS : v ∉ S := by simpa using hv
        exact ⟨⟨some v, fun h => hv_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)⟩⟩
      refine ⟨fun u v => ?_⟩
      cases hu : u.1 with
      | none => exact (u.2 (hu ▸ hnone)).elim
      | some a =>
        cases hv : v.1 with
        | none => exact (v.2 (hv ▸ hnone)).elim
        | some b =>
          have haS : a ∉ S := fun hm => u.2 (hu ▸ (Finset.mem_filter.mp hm).2)
          have hbS : b ∉ S := fun hm => v.2 (hv ▸ (Finset.mem_filter.mp hm).2)
          obtain ⟨p⟩ := hconnS ⟨a, by simpa using haS⟩ ⟨b, by simpa using hbS⟩
          have hlift : ∀ {x y : ↥((S : Set α)ᶜ)} (q : (H.induce ((S : Set α)ᶜ)).Walk x y),
              (Hplus.induce ((X : Set (Option α))ᶜ)).Reachable
                ⟨some x.1, fun hm => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hm⟩)⟩
                ⟨some y.1, fun hm => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, hm⟩)⟩ := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x₁ y₁ z₁ hxy _ ih =>
              have hstep : (Hplus.induce ((X : Set (Option α))ᶜ)).Adj
                  ⟨some x₁.1, fun hm => x₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁.1, hm⟩)⟩
                  ⟨some y₁.1, fun hm => y₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁.1, hm⟩)⟩ := hxy
              exact (SimpleGraph.Adj.reachable hstep).trans ih
          have hr := hlift p
          have huEq : u = ⟨some a, fun hm => haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hm⟩)⟩ := Subtype.ext hu
          have hvEq : v = ⟨some b, fun hm => hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hm⟩)⟩ := Subtype.ext hv
          rw [huEq, hvEq]; exact hr
    · -- `none ∉ X`, so `S.card ≤ X.card ≤ 2`; every vertex in `Hplus - X` reaches `none`!
      have hSle2 : S.card ≤ 2 := by
        have hsub : S.image Option.some ⊆ X := by
          intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hv).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective S (Option.some_injective α)] at hle; omega
      let noneOut : ↥((X : Set (Option α))ᶜ) := ⟨none, by simpa using hnone⟩
      have : Nonempty ↥((X : Set (Option α))ᶜ) := ⟨noneOut⟩
      have hreach_none : ∀ u : ↥((X : Set (Option α))ᶜ),
          (Hplus.induce ((X : Set (Option α))ᶜ)).Reachable u noneOut := by
        intro u
        cases hu : u.1 with
        | none => exact (Subtype.ext hu : u = noneOut) ▸ SimpleGraph.Reachable.refl _
        | some v =>
          have hvS : v ∉ S := fun hm => u.2 (hu ▸ (Finset.mem_filter.mp hm).2)
          have huEq : u = ⟨some v, fun hm => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm⟩)⟩ := Subtype.ext hu
          rw [huEq]
          rcases Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ v) with hvA | hvQ
          · have hstep : (Hplus.induce ((X : Set (Option α))ᶜ)).Adj
                ⟨some v, fun hm => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm⟩)⟩ noneOut := hvA
            exact SimpleGraph.Adj.reachable hstep
          · obtain ⟨a, haA, haS, hr⟩ := hnoSep S hSle2 v hvQ hvS
            obtain ⟨p⟩ := hr
            have hlift : ∀ {x y : ↥((S : Set α)ᶜ)} (q : (H.induce ((S : Set α)ᶜ)).Walk x y),
                (Hplus.induce ((X : Set (Option α))ᶜ)).Reachable
                  ⟨some x.1, fun hm => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hm⟩)⟩
                  ⟨some y.1, fun hm => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, hm⟩)⟩ := by
              intro x y q
              induction q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x₁ y₁ z₁ hxy _ ih =>
                have hstep : (Hplus.induce ((X : Set (Option α))ᶜ)).Adj
                    ⟨some x₁.1, fun hm => x₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁.1, hm⟩)⟩
                    ⟨some y₁.1, fun hm => y₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁.1, hm⟩)⟩ := hxy
                exact (SimpleGraph.Adj.reachable hstep).trans ih
            have hstepA : (Hplus.induce ((X : Set (Option α))ᶜ)).Adj
                ⟨some a, fun hm => haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hm⟩)⟩ noneOut := haA
            exact (hlift p).trans (SimpleGraph.Adj.reachable hstepA)
      exact ⟨fun u v => (hreach_none u).trans (hreach_none v).symm⟩
  -- Step 2: `α(Hplus) ≤ 3 ≤ vertexConnectivity Hplus`!
  have hαPlus : ∀ I : Finset (Option α), Hplus.IsIndepSet (I : Set (Option α)) → I.card ≤ vertexConnectivity Hplus := by
    intro I hIind
    let J : Finset α := Finset.univ.filter (fun v : α => some v ∈ I)
    have hJind : H.IsIndepSet (J : Set α) := by
      intro u hu v hv hne huv
      have huI : some u ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hvI : some v ∈ I := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      exact hIind huI hvI (fun h => hne (Option.some.inj h)) huv
    by_cases hnone : (none : Option α) ∈ I
    · have hJQ : J ⊆ Q₀ := by
        intro v hv
        have hvI : some v ∈ I := (Finset.mem_filter.mp hv).2
        have hv_notA : v ∉ A := fun hvA =>
          hIind (Finset.mem_coe.mpr hnone) (Finset.mem_coe.mpr hvI) (Option.some_ne_none v).symm hvA
        exact (Finset.mem_union.mp (hpart.symm ▸ Finset.mem_univ v)).resolve_left hv_notA
      have hJle2 := hαQ J hJQ hJind
      have hIeq : I = insert none (J.image Option.some) := by
        ext x; cases x with
        | none => simp [hnone]
        | some v => simp [J]
      have hnot : (none : Option α) ∉ J.image Option.some := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm; exact Option.some_ne_none v hv
      have hIcard : I.card = J.card + 1 := by
        rw [hIeq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective J (Option.some_injective α)]
      omega
    · have hIeq : I = J.image Option.some := by
        ext x; cases x with
        | none => simp [hnone]
        | some v => simp [J]
      have hIcard : I.card = J.card := by
        rw [hIeq, Finset.card_image_of_injective J (Option.some_injective α)]
      have hJle3 := hαH J hJind
      omega
  -- Step 3: Apply `chvatal_erdos_hamiltonian Hplus` and delete `none` from the Hamiltonian cycle!
  have hham : Hplus.IsHamiltonian := chvatal_erdos_hamiltonian Hplus (by omega) hαPlus
  obtain ⟨v₀, p₀, hp₀⟩ := hham (by omega)
  have hnone_mem : (none : Option α) ∈ p₀.support := by
    have hmem_tail : (none : Option α) ∈ p₀.tail.support := by
      have hcnt := hp₀.isHamiltonian_tail none
      by_contra hn
      have h0 : @List.count (Option α) instBEqOfDecidableEq none p₀.tail.support = 0 :=
        @List.count_eq_zero (Option α) instBEqOfDecidableEq _ _ _ |>.mpr hn
      omega
    rw [Walk.support_tail_of_not_nil p₀ hp₀.not_nil] at hmem_tail
    exact List.mem_of_mem_tail hmem_tail
  let p : Hplus.Walk none none := p₀.rotate none hnone_mem
  have hp : p.IsHamiltonianCycle := hp₀.rotate hnone_mem
  cases hp_eq : p with
  | nil => exact (hp.isCycle.ne_nil hp_eq).elim
  | @cons _ u _ h_start q =>
    cases u with
    | none => exact False.elim h_start
    | some a₁ =>
      have ha₁A : a₁ ∈ A := h_start
      cases hqrev : q.reverse with
      | @cons _ w _ h_end r =>
        cases w with
        | none => exact False.elim h_end
        | some a₂ =>
          have ha₂A : a₂ ∈ A := h_end
          have hq_eq : q = r.reverse.concat h_end.symm := by
            have h1 := congrArg Walk.reverse hqrev
            rw [Walk.reverse_reverse, Walk.reverse_cons] at h1
            exact h1
          have hsup_eq : p.support = none :: (r.reverse.support ++ [none]) := by
            rw [hp_eq, Walk.support_cons, hq_eq, Walk.support_concat]
          have htail_nd : (r.reverse.support ++ [none]).Nodup := by
            have hnd := hp.isCycle.support_nodup
            rw [hsup_eq] at hnd
            simpa using hnd
          have hnone_not : (none : Option α) ∉ r.reverse.support := by
            have hdisj_nd := (List.nodup_append.mp htail_nd).2.2
            exact fun hm => hdisj_nd none hm none (List.mem_singleton_self none) rfl
          have hr_nd : r.reverse.support.Nodup := (List.nodup_append.mp htail_nd).1
          have hr_ch : r.reverse.support.IsChain Hplus.Adj := isChain_walk_support' r.reverse
          let L : List α := r.reverse.support.map (fun x => x.getD a₁)
          have hLne : L ≠ [] := by
            simp only [L, ne_eq, List.map_eq_nil_iff]
            exact Walk.support_ne_nil r.reverse
          have hLnd : L.Nodup := by
            refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hr_nd
            cases x with
            | none => exact (hnone_not hx).elim
            | some vx =>
              cases y with
              | none => exact (hnone_not hy).elim
              | some vy => simp at hxy; rw [hxy]
          have hLch : L.IsChain H.Adj := by
            have haux : ∀ (M : List (Option α)), M.IsChain Hplus.Adj →
                (∀ x ∈ M, x ≠ none) → (M.map (fun x => x.getD a₁)).IsChain H.Adj := by
              intro M
              induction M with
              | nil => intro _ _; exact List.isChain_nil
              | cons x t ih =>
                intro hM hneM
                cases t with
                | nil => exact List.isChain_singleton _
                | cons y s =>
                  have ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hM
                  cases x with
                  | none => exact (hneM none List.mem_cons_self rfl).elim
                  | some vx =>
                    cases y with
                    | none => exact (hneM none (List.mem_cons_of_mem _ List.mem_cons_self) rfl).elim
                    | some vy =>
                      exact List.isChain_cons_cons.mpr ⟨hxy, ih hrest (fun z hz => hneM z (List.mem_cons_of_mem _ hz))⟩
            exact haux r.reverse.support hr_ch (fun x hx heq => hnone_not (heq ▸ hx))
          have hLcov : ∀ v : α, v ∈ L := by
            intro v
            have hmem_tail : (some v : Option α) ∈ p.tail.support := by
              have hcnt := hp.isHamiltonian_tail (some v)
              by_contra hn
              have h0 : @List.count (Option α) instBEqOfDecidableEq (some v) p.tail.support = 0 :=
                @List.count_eq_zero (Option α) instBEqOfDecidableEq _ _ _ |>.mpr hn
              omega
            rw [Walk.support_tail_of_not_nil p hp.not_nil, hsup_eq, List.tail_cons] at hmem_tail
            simp only [List.mem_append, List.mem_singleton] at hmem_tail
            rcases hmem_tail with h2 | h3
            · exact List.mem_map.mpr ⟨some v, h2, rfl⟩
            · exact (Option.some_ne_none v h3).elim
          have hLhead : L.head hLne ∈ A := by
            change (r.reverse.support.map (fun x => x.getD a₁)).head _ ∈ A
            rw [List.head_map, Walk.head_support]; exact ha₁A
          have hLlast : L.getLast hLne ∈ A := by
            change (r.reverse.support.map (fun x => x.getD a₁)).getLast _ ∈ A
            rw [List.getLast_map, Walk.getLast_support]; exact ha₂A
          exact ⟨L, hLne, hLnd, hLch, hLcov, hLhead, hLlast⟩

end WOW199
