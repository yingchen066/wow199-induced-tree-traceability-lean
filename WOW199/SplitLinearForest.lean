/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.SplitTraceable
public import WOW199.K3Structure
public import WOW199.SplitAllKappa

/-!
# Linear-Forest 1-Swap Theorem for Split Graphs (All `κ ≥ 1`)

This file proves the pure graph-theoretic Stage 1 engine (`split_linearForest_oneSwap`) for the
complete all-`κ` resolution of Written on the Wall II Conjecture 199 on split graphs `G = (K, I)`:

1. **General Linear-Forest Path Decomposition**:
   - Acyclicity preservation under edge deletion (`isAcyclic_of_le`) and under bridging two
     distinct connected components (`isAcyclic_of_add_bridge`).
   - Exact path decomposition of every connected component of a finite acyclic graph with
     maximum degree `≤ 2` (`linearForest_component_path`), showing that every component is a
     simple path whose internal vertices have degree `2`, endpoints have degree `≤ 1`, and
     deleting any edge `L[i] - L[i+1]` disconnects the prefix `L.take (i + 1)` from `L[i + 1]`.
2. **Bipartite Linear Forests in `G⁺ = joinK1 G`**:
   - If every `u ∈ I` has degree `2` in a bipartite linear forest `F ⊆ B(G⁺)`, then every
     path component of `F` has both endpoints in the clique `K⁺ = K ∪ {none}`; chaining the
     components yields a Hamiltonian cycle of `G⁺`, hence `HasHamiltonianPath G`.
3. **Cherry-Closure Lemma (`K₀(F) = ∅`)**:
   - Choosing a bipartite linear forest `F` of `B(G⁺)` maximizing `|E(F)|` and then minimizing
     `|K₀(F)|` (isolated vertices in `K⁺`), alternating cherry shifts and `split_twoHall_reduction`
     force `K₀(F) = ∅`, whence `|A_F| ≤ 2 * |I| - |K| - 2` where `A_F = {x ∈ K⁺ : deg_F(x) = 2}`.
4. **Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`)**:
   - Fixing `u₀ ∈ I` with `deg_F(u₀) ≤ 1`, orienting the component of `u₀` from `u₀` and every
     other component arbitrarily, the predecessor map `x ↦ pred(x)` injects
     `N₀ := N_{K⁺}(u₀) ∩ A_F` (`|N₀| ≥ k`) into `I`.
   - Every vertex `v` in the image admits a 0- or 1-edge swap preserving `|E(F)|`, `K₀ = ∅`,
     and `A_F` while lowering `deg(v) ≤ 1`, forcing `|N_{K \ A_K}(v)| = 0` (when `none ∉ A_F`)
     or `|N_{K \ A_K}(v)| ≤ 1` (when `none ∈ A_F`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Edge-Set Linear Forests, Acyclicity, and Component Path Decomposition -/

section LinearForestBasic

private lemma lf_isChain_append {V : Type*} {R : V → V → Prop} {L₁ L₂ : List V}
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

/-- A walk in `H` avoiding edge `e` lifts to a walk in `F` whenever every edge of `H` other
than `e` is an edge of `F`. -/
private lemma reachable_of_walk_avoid_edge {V : Type*} {F H : SimpleGraph V} {e : Sym2 V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ e → F.Adj u v)
    {u v : V} (w : H.Walk u v) (havoid : e ∉ w.edges) :
    F.Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hne : s(x, y) ≠ e := fun h => havoid (by simp [h])
    have hav' : e ∉ w'.edges := fun h => havoid (by simp [h])
    exact (SimpleGraph.Adj.reachable (hsub x y hxy hne)).trans (ih hav')

/-- If `w : H.Walk u v` has `Nodup` edges and contains the bridge edge `s(a, b)`, then in `F`
(all edges of `H` other than `s(a, b)`), `u` and `v` reach `{a, b}` in opposite order. -/
private lemma reachable_split_of_mem_edges {V : Type*} {F H : SimpleGraph V} {a b : V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ s(a, b) → F.Adj u v)
    {u v : V} (w : H.Walk u v) (hnd : w.edges.Nodup) (hmem : s(a, b) ∈ w.edges) :
    (F.Reachable u a ∧ F.Reachable b v) ∨ (F.Reachable u b ∧ F.Reachable a v) := by
  induction w with
  | nil => simp at hmem
  | @cons x y z hxy w' ih =>
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with heq | hmem'
    · have hav : s(a, b) ∉ w'.edges := heq ▸ hnd.1
      have hr : F.Reachable y z := reachable_of_walk_avoid_edge hsub w' hav
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hr⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hr⟩
    · have hne : s(x, y) ≠ s(a, b) := fun h => hnd.1 (h ▸ hmem')
      have hxyF : F.Adj x y := hsub x y hxy hne
      rcases ih hnd.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(SimpleGraph.Adj.reachable hxyF).trans h1, h2⟩
      · exact Or.inr ⟨(SimpleGraph.Adj.reachable hxyF).trans h1, h2⟩

/-- Lift a walk avoiding `e` to a walk in `F` with identical `support` and `edges`. -/
private lemma walk_lift_of_avoid_edge {V : Type*} {F H : SimpleGraph V} {e : Sym2 V}
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ e → F.Adj u v)
    {u v : V} (w : H.Walk u v) (havoid : e ∉ w.edges) :
    ∃ w₀ : F.Walk u v, w₀.support = w.support ∧ w₀.edges = w.edges := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y z hxy w' ih =>
    have hne : s(x, y) ≠ e := fun h => havoid (by simp [h])
    have hav' : e ∉ w'.edges := fun h => havoid (by simp [h])
    obtain ⟨w₀, hsupp, hedges⟩ := ih hav'
    exact ⟨Walk.cons (hsub x y hxy hne) w₀, by simp [hsupp], by simp [hedges]⟩

/-- Adding an edge `s(a, b)` between vertices in distinct components of an acyclic graph `F`
preserves acyclicity. -/
private lemma isAcyclic_of_add_bridge {V : Type*} {F H : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b : V} (hnr : ¬F.Reachable a b)
    (hsub : ∀ u v, H.Adj u v → s(u, v) ≠ s(a, b) → F.Adj u v) :
    H.IsAcyclic := by
  intro x c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · rcases reachable_split_of_mem_edges hsub c hc.isTrail.edges_nodup hmem with
        ⟨hxa, hbx⟩ | ⟨hxb, hax⟩
    · exact hnr (hxa.symm.trans hbx.symm)
    · exact hnr (hax.trans hxb)
  · obtain ⟨c₀, hsupp, hedges⟩ := walk_lift_of_avoid_edge hsub c hmem
    have hc₀ : c₀.IsCycle := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Walk.isTrail_def, hedges]; exact hc.isTrail.edges_nodup
      · intro hnil
        have hlen : c.length = 0 := by
          have h1 : c.support.length = 1 := by rw [← hsupp, hnil]; rfl
          have h2 := c.length_support
          omega
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hlen
      · rw [hsupp]
        exact hc.support_nodup
    exact hacyc c₀ hc₀

/-- Subgraphs of acyclic graphs are acyclic. -/
private lemma isAcyclic_of_le {V : Type*} {F₁ F₂ : SimpleGraph V} (hle : F₁ ≤ F₂)
    (hacyc : F₂.IsAcyclic) : F₁.IsAcyclic := by
  intro x c hc
  let f : F₁ →g F₂ := SimpleGraph.Hom.ofLE hle
  have hmap_cyc : (c.map f).IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_map]
      have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective (fun _ _ h => h)
      exact List.Nodup.map hinj hc.isTrail.edges_nodup
    · intro hnil
      have hlen : c.length = 0 := by
        have h1 : (c.map f).length = 0 := by rw [hnil]; rfl
        rwa [Walk.length_map] at h1
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    · rw [Walk.support_map]
      have hid : c.support.map f = c.support := by
        change c.support.map id = c.support; simp
      rw [hid]
      exact hc.support_nodup
  exact hacyc (c.map f) hmap_cyc

/-- Build a cycle from a simple closed chain of length `≥ 3` to contradict `F.IsAcyclic`. -/
private lemma not_closed_chain_of_isAcyclic {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {M : List V} (hM3 : 3 ≤ M.length) (hMnd : M.Nodup) (hMch : M.IsChain F.Adj)
    (hMcl : ∀ h : M ≠ [], F.Adj (M.getLast h) (M.head h)) : False := by
  have hMne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  let p := walkOfChain M hMne hMch
  have hp_supp : p.support = M := support_walkOfChain M hMne hMch
  let cyc : F.Walk (M.head hMne) (M.head hMne) := p.concat (hMcl hMne)
  have hcyc_supp : cyc.support = M ++ [M.head hMne] := by
    simp [cyc, Walk.support_concat, hp_supp]
  have hcyc_ne_nil : cyc ≠ Walk.nil := by
    intro hnil
    have h1 : cyc.support.length = 1 := by rw [hnil]; rfl
    rw [hcyc_supp, List.length_append, List.length_singleton] at h1
    omega
  have hcyc_tail_perm : cyc.support.tail.Perm M := by
    rw [hcyc_supp]
    cases M with
    | nil => exact (hMne rfl).elim
    | cons a t =>
      simp only [List.cons_append, List.tail_cons, List.head_cons]
      exact List.perm_append_singleton a t
  have hcyc_isCycle : cyc.IsCycle := by
    refine ⟨⟨?_, hcyc_ne_nil⟩, hcyc_tail_perm.nodup_iff.mpr hMnd⟩
    have hp_path : p.IsPath := Walk.IsPath.mk' (hp_supp.symm ▸ hMnd)
    rw [Walk.isTrail_def]
    simp only [cyc, Walk.edges_concat, List.concat_eq_append, List.nodup_append,
      List.nodup_singleton, true_and]
    refine ⟨hp_path.isTrail.edges_nodup, fun e he e' he' => ?_⟩
    rw [List.mem_singleton.mp he']
    intro heq
    subst heq
    have hmem_zip : s(M.getLast hMne, M.head hMne) ∈
        p.support.zipWith (fun x y => s(x, y)) p.support.tail := by
      rwa [← Walk.edges_eq_zipWith_support]
    rw [hp_supp, List.mem_iff_getElem] at hmem_zip
    obtain ⟨j, hj, hj_eq⟩ := hmem_zip
    have hj_lt : j + 1 < M.length := by
      simp only [List.length_zipWith, List.length_tail] at hj; omega
    simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, Sym2.eq_iff] at hj_eq
    rcases hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (List.Nodup.getElem_inj_iff hMnd).mp h1; omega
    · have hi1 := (List.Nodup.getElem_inj_iff hMnd).mp h1
      have hi2 := (List.Nodup.getElem_inj_iff hMnd).mp h2
      omega
  exact hacyc cyc hcyc_isCycle

/-- **Path Decomposition of a Linear Forest Component**:
In a finite acyclic graph `F` with maximum degree `≤ 2`, every vertex `v₀` lies in a connected
component that is a simple path `L : List V` with:
- `L ≠ []`, `L.Nodup`, `L.IsChain F.Adj`,
- `∀ x, x ∈ L ↔ F.Reachable v₀ x`,
- For all `i, j < L.length`, `F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i`,
- `F.degree (L.head hne) ≤ 1` and `F.degree (L.getLast hne) ≤ 1`. -/
private lemma linearForest_component_path {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic)
    (hdeg2 : open scoped Classical in ∀ v : V, F.degree v ≤ 2) (v₀ : V) :
    open scoped Classical in
    ∃ L : List V, ∃ hne : L ≠ [],
      L.Nodup ∧ L.IsChain F.Adj ∧
      (∀ x, x ∈ L ↔ F.Reachable v₀ x) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
      F.degree (L.head hne) ≤ 1 ∧ F.degree (L.getLast hne) ≤ 1 := by
  classical
  let valid : ℕ → Prop := fun n =>
    ∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain F.Adj ∧ ∀ x ∈ L, F.Reachable v₀ x
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter valid
  have hS1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [v₀], rfl, List.cons_ne_nil _ _,
      List.nodup_singleton _, List.isChain_singleton _, fun x hx => ?_⟩
    · have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    · rw [List.mem_singleton.mp hx]
  obtain ⟨nmax, hnmax_mem, hnmax_max⟩ := Finset.exists_max_image S id ⟨1, hS1⟩
  obtain ⟨L, hLlen, hLne, hLnd, hLch, hLreach⟩ := (Finset.mem_filter.mp hnmax_mem).2
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hLmax : ∀ L' : List V, L' ≠ [] → L'.Nodup → L'.IsChain F.Adj →
      (∀ x ∈ L', F.Reachable v₀ x) → L'.length ≤ L.length := by
    intro L' hne' hnd' hch' hr'
    have hle_card : L'.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd']
      exact Finset.card_le_univ _
    have hmemS : L'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), L', rfl, hne', hnd', hch', hr'⟩
    have := hnmax_max L'.length hmemS
    simpa [hLlen] using this
  -- Fact 1: No vertex in `L` has an `F`-neighbor outside `L`!
  have hclosed : ∀ x ∈ L, ∀ y : V, F.Adj x y → y ∈ L := by
    intro x hx y hxy
    by_contra hyL
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hyreach : F.Reachable v₀ y := (hLreach L[i] hx).trans (SimpleGraph.Adj.reachable hxy)
    by_cases hi0 : i = 0
    · subst hi0
      let L' := y :: L
      have hch' : L'.IsChain F.Adj := by
        cases hLeq : L with
        | nil => exact (hLne hLeq).elim
        | cons a t =>
          have ha : a = L[0] := by simp [hLeq]
          dsimp only [L']
          rw [hLeq]
          exact List.isChain_cons_cons.mpr ⟨ha ▸ hxy.symm, hLeq ▸ hLch⟩
      have hle := hLmax L' (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨hyL, hLnd⟩) hch'
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzL
          · exact hyreach
          · exact hLreach z hzL)
      simp only [L', List.length_cons] at hle
      omega
    · by_cases hilast : i + 1 = L.length
      · let L' := L ++ [y]
        have hch' : L'.IsChain F.Adj := by
          refine lf_isChain_append hLch (List.isChain_singleton _) (fun _ _ => ?_)
          rw [List.getLast_eq_getElem, List.head_singleton]
          have heq : L.length - 1 = i := by omega
          simpa [heq] using hxy
        have hnd' : L'.Nodup :=
          List.nodup_append.mpr ⟨hLnd, List.nodup_singleton y, fun a ha b hb hab => by
            rw [List.mem_singleton.mp hb] at hab
            exact hyL (hab ▸ ha)⟩
        have hle := hLmax L' (by simp [L']) hnd' hch' (fun z hz => by
          rcases List.mem_append.mp hz with hzL | hzy
          · exact hLreach z hzL
          · rw [List.mem_singleton.mp hzy]; exact hyreach)
        simp only [L', List.length_append, List.length_singleton] at hle
        omega
      · have h1 : F.Adj L[i - 1] L[i] := by
          have := List.isChain_iff_getElem.mp hLch (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        have h2 : F.Adj L[i] L[i + 1] := List.isChain_iff_getElem.mp hLch i (by omega)
        have hne12 : L[i - 1] ≠ L[i + 1] := fun h => by
          have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        have hne1y : L[i - 1] ≠ y := fun h => hyL (h ▸ List.getElem_mem (by omega))
        have hne2y : L[i + 1] ≠ y := fun h => hyL (h ▸ List.getElem_mem (by omega))
        have hsub : ({L[i - 1], L[i + 1], y} : Finset V) ⊆ F.neighborFinset L[i] := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact h1.symm
          · exact h2
          · exact hxy
        have hcard3 : ({L[i - 1], L[i + 1], y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne1y]), Finset.card_pair hne2y]
        have hdeg3 : 3 ≤ F.degree L[i] := by
          rw [← F.card_neighborFinset_eq_degree, ← hcard3]
          exact Finset.card_le_card hsub
        have := hdeg2 L[i]
        omega
  -- Fact 2: `x ∈ L ↔ F.Reachable v₀ x`!
  have hLmem_iff : ∀ x : V, x ∈ L ↔ F.Reachable v₀ x := by
    intro x
    refine ⟨hLreach x, fun hrx => ?_⟩
    have hwalk_closed : ∀ {a b : V}, a ∈ L → F.Reachable a b → b ∈ L := by
      intro a b ha hreach
      obtain ⟨w⟩ := hreach
      induction w with
      | nil => exact ha
      | @cons p q r hpq _ ih => exact ih (hclosed p ha q hpq)
    have hhead_mem : L.head hLne ∈ L := List.head_mem hLne
    exact hwalk_closed hhead_mem ((hLreach _ hhead_mem).symm.trans hrx)
  -- Fact 3: No chords in `L`!
  have hnochord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj
    constructor
    · intro hadj
      by_contra hnot
      have hne_ij : i ≠ j := by
        intro h; subst h; exact F.loopless.irrefl L[i] hadj
      have hcontra_lt : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          a + 1 < b → F.Adj L[a] L[b] → False := by
        intro a b ha hb hlt hab
        let M := (L.drop a).take (b - a + 1)
        have hMlen : M.length = b - a + 1 := by
          simp only [M, List.length_take, List.length_drop]; omega
        have hMnd : M.Nodup := (hLnd.drop).take
        have hMch : M.IsChain F.Adj := (hLch.drop a).take (b - a + 1)
        have hMcl : ∀ h : M ≠ [], F.Adj (M.getLast h) (M.head h) := by
          intro h
          rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          have hget : ∀ (t : ℕ) (ht : t < M.length), M[t] = L[a + t]'(by omega) := by
            intro t ht
            simp only [M, List.getElem_take, List.getElem_drop]
          rw [hget (M.length - 1) (by omega), hget 0 (by omega)]
          have h1 : a + (M.length - 1) = b := by omega
          have h2 : a + 0 = a := Nat.add_zero a
          simpa [h1, h2] using hab.symm
        exact not_closed_chain_of_isAcyclic hacyc (by omega) hMnd hMch hMcl
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact hcontra_lt i j hi hj (by omega) hadj
      · exact hcontra_lt j i hj hi (by omega) hadj.symm
    · rintro (rfl | rfl)
      · exact List.isChain_iff_getElem.mp hLch i hj
      · exact (List.isChain_iff_getElem.mp hLch j hi).symm
  -- Fact 4: Endpoints have degree `≤ 1`!
  have hdeg_head : F.degree (L.head hLne) ≤ 1 := by
    rw [← F.card_neighborFinset_eq_degree, List.head_eq_getElem_zero]
    by_cases h1 : L.length = 1
    · have hemp : F.neighborFinset (L[0]'hLpos) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        have hyL : y ∈ L := hclosed (L[0]'hLpos) (List.getElem_mem hLpos) y hadj
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
        have := (hnochord 0 j hLpos hj).mp hadj
        omega
      simp [hemp]
    · have hsub : F.neighborFinset (L[0]'hLpos) ⊆ {L[1]'(by omega)} := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        have hyL : y ∈ L := hclosed (L[0]'hLpos) (List.getElem_mem hLpos) y hadj
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
        have h0j := (hnochord 0 j hLpos hj).mp hadj
        have hj1 : j = 1 := by omega
        subst hj1; exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hdeg_last : F.degree (L.getLast hLne) ≤ 1 := by
    rw [← F.card_neighborFinset_eq_degree, List.getLast_eq_getElem]
    have hlast_lt : L.length - 1 < L.length := by omega
    by_cases h1 : L.length = 1
    · have hemp : F.neighborFinset (L[L.length - 1]'hlast_lt) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        have hyL : y ∈ L := hclosed _ (List.getElem_mem hlast_lt) y hadj
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
        have := (hnochord (L.length - 1) j hlast_lt hj).mp hadj
        omega
      simp [hemp]
    · have hsub : F.neighborFinset (L[L.length - 1]'hlast_lt) ⊆ {L[L.length - 2]'(by omega)} := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset F _ _).mp hy
        have hyL : y ∈ L := hclosed _ (List.getElem_mem hlast_lt) y hadj
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
        have h0j := (hnochord (L.length - 1) j hlast_lt hj).mp hadj
        have hj1 : j = L.length - 2 := by omega
        subst hj1; exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (by simp)
  exact ⟨L, hLne, hLnd, hLch, hLmem_iff, hnochord, hdeg_head, hdeg_last⟩

/-- Orienting a component path `L` so that a degree-`≤ 1` vertex `v₀` is at index `0`. -/
private lemma linearForest_component_path_from_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic)
    (hdeg2 : open scoped Classical in ∀ v : V, F.degree v ≤ 2) {v₀ : V}
    (hv₀ : open scoped Classical in F.degree v₀ ≤ 1) :
    open scoped Classical in
    ∃ L : List V, ∃ hne : L ≠ [],
      L.head hne = v₀ ∧
      L.Nodup ∧ L.IsChain F.Adj ∧
      (∀ x, x ∈ L ↔ F.Reachable v₀ x) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        F.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
      F.degree (L.getLast hne) ≤ 1 := by
  classical
  obtain ⟨L, hne, hnd, hch, hmem, hnochord, hdh, hdl⟩ :=
    linearForest_component_path F hacyc hdeg2 v₀
  have hv₀L : v₀ ∈ L := (hmem v₀).mpr (SimpleGraph.Reachable.refl v₀)
  obtain ⟨idx, hidx, hv₀eq⟩ := List.mem_iff_getElem.mp hv₀L
  by_cases h0 : idx = 0
  · refine ⟨L, hne, ?_, hnd, hch, hmem, hnochord, hdl⟩
    rw [List.head_eq_getElem_zero]; simpa [h0] using hv₀eq
  · by_cases hlast : idx + 1 = L.length
    · let R := L.reverse
      have hRne : R ≠ [] := by simp [R, hne]
      have hRlen : R.length = L.length := List.length_reverse
      have hRhead : R.head hRne = v₀ := by
        rw [List.head_reverse, List.getLast_eq_getElem]
        have : L.length - 1 = idx := by omega
        simpa [this] using hv₀eq
      have hRlast : R.getLast hRne = L.head hne := List.getLast_reverse hRne
      have hRch : R.IsChain F.Adj := by
        rw [List.isChain_reverse]
        exact hch.imp (fun _ _ h => h.symm)
      have hRnochord : ∀ (i j : ℕ) (hi : i < R.length) (hj : j < R.length),
          F.Adj R[i] R[j] ↔ i + 1 = j ∨ j + 1 = i := by
        intro i j hi hj
        simp only [R, List.getElem_reverse]
        rw [hnochord (L.length - 1 - i) (L.length - 1 - j) (by omega) (by omega)]
        omega
      refine ⟨R, hRne, hRhead, List.nodup_reverse.mpr hnd, hRch,
        fun x => by simp [R, hmem x], hRnochord, ?_⟩
      rw [hRlast]; exact hdh
    · have h1 : F.Adj L[idx - 1] L[idx] :=
        (hnochord (idx - 1) idx (by omega) hidx).mpr (Or.inl (by omega))
      have h2 : F.Adj L[idx] L[idx + 1] :=
        (hnochord idx (idx + 1) hidx (by omega)).mpr (Or.inl rfl)
      have hne12 : L[idx - 1] ≠ L[idx + 1] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      have hsub : ({L[idx - 1], L[idx + 1]} : Finset V) ⊆ F.neighborFinset v₀ := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset, ← hv₀eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1.symm
        · exact h2
      have hdeg2' : 2 ≤ F.degree v₀ := by
        rw [← F.card_neighborFinset_eq_degree, ← Finset.card_pair hne12]
        exact Finset.card_le_card hsub
      omega

/-- Deleting the edge `s(L[i], L[i + 1])` from a component path `L` separates `L.take (i + 1)`
from `L[i + 1]`. -/
private lemma not_reachable_after_erase_path_edge {V : Type*} {F F' : SimpleGraph V}
    {L : List V} (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ ∀ y ∈ L, F.Reachable y x)
    (hnochord : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      F.Adj L[a] L[b] ↔ a + 1 = b ∨ b + 1 = a)
    {i : ℕ} (hi : i + 1 < L.length)
    (hF' : ∀ u v, F'.Adj u v → F.Adj u v ∧ s(u, v) ≠ s(L[i], L[i + 1]))
    {a : ℕ} (ha : a ≤ i) :
    ¬F'.Reachable L[a] L[i + 1] := by
  intro ⟨w⟩
  have hstay : ∀ {u v : V} (p : F'.Walk u v), u ∈ L.take (i + 1) → v ∈ L.take (i + 1) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      have hxyF := (hF' x y hxy).1
      have hxy_ne := (hF' x y hxy).2
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
      have hj_le : j < i + 1 := by simp only [List.length_take] at hj; omega
      have hxj' : L[j]'(by omega) = x := by simpa [List.getElem_take] using hxj
      have hyL : y ∈ L := (hmem y).mpr (fun q hq =>
        ((hmem x).mp (List.mem_of_mem_take hx) q hq).trans (SimpleGraph.Adj.reachable hxyF))
      obtain ⟨r, hr, hry⟩ := List.mem_iff_getElem.mp hyL
      have hstep := (hnochord j r (by omega) hr).mp (hxj'.symm ▸ hry.symm ▸ hxyF)
      have hr_lt : r < i + 1 := by
        rcases hstep with rfl | rfl
        · by_cases hji : j = i
          · subst hji
            exact (hxy_ne (by rw [← hxj', ← hry])).elim
          · omega
        · omega
      refine List.mem_iff_getElem.mpr ⟨r, by simp only [List.length_take]; omega, ?_⟩
      simpa [List.getElem_take] using hry
  have hstart : L[a]'(by omega) ∈ L.take (i + 1) :=
    List.mem_iff_getElem.mpr ⟨a, by simp only [List.length_take]; omega, by simp⟩
  have hend : L[i + 1] ∈ L.take (i + 1) := hstay w hstart
  obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hend
  have hr_lt : r < i + 1 := by simp only [List.length_take] at hr; omega
  have hreq' : L[r]'(by omega) = L[i + 1] := by simpa [List.getElem_take] using hreq
  have := (List.Nodup.getElem_inj_iff hnd).mp hreq'
  omega

end LinearForestBasic

/-! ### Section 2: Bipartite Linear Forests of `G⁺ = joinK1 G` and Traceability -/

section SplitBipLinearForest

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The extended clique `K⁺ = insert none (K.image some)` in `Option α`. -/
private def splitKplus (K : Finset α) : Finset (Option α) :=
  insert none (K.image some)

/-- The embedded independent set `Iopt = I.image some` in `Option α`. -/
private def splitIopt (I : Finset α) : Finset (Option α) :=
  I.image some

/-- The bipartite subgraph `B(G⁺)` of `joinK1 G` consisting of all edges between `K⁺` and `Iopt`. -/
private def splitBipGraph (G : SimpleGraph α) (K I : Finset α) : SimpleGraph (Option α) where
  Adj a b := (joinK1 G).Adj a b ∧
    ((a ∈ splitKplus K ∧ b ∈ splitIopt I) ∨ (a ∈ splitIopt I ∧ b ∈ splitKplus K))
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm,
    h2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩⟩
  loopless := ⟨fun a ⟨h1, _⟩ => (joinK1 G).loopless.irrefl a h1⟩

private lemma splitKplus_disjoint_splitIopt {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I) :
    Disjoint (splitKplus K) (splitIopt I) := by
  rw [Finset.disjoint_left]
  intro v hvK hvI
  obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hvI
  rcases Finset.mem_insert.mp hvK with h | h
  · exact Option.some_ne_none u h
  · obtain ⟨x, hxK, hxu⟩ := Finset.mem_image.mp h
    exact hS.not_mem_I_of_mem_K hxK (Option.some.inj hxu ▸ huI)

private lemma splitKplus_union_splitIopt {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I) :
    splitKplus K ∪ splitIopt I = Finset.univ := by
  ext v
  simp only [Finset.mem_union, splitKplus, splitIopt, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, iff_true]
  cases v with
  | none => exact Or.inl (Or.inl rfl)
  | some a =>
    rcases hS.mem_K_or_I a with haK | haI
    · exact Or.inl (Or.inr ⟨a, haK, rfl⟩)
    · exact Or.inr ⟨a, haI, rfl⟩

omit [Fintype α] in
private lemma splitKplus_card (K : Finset α) : (splitKplus K).card = K.card + 1 := by
  rw [splitKplus, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective K (Option.some_injective α)]

omit [Fintype α] in
private lemma splitIopt_card (I : Finset α) : (splitIopt I).card = I.card :=
  Finset.card_image_of_injective I (Option.some_injective α)

private lemma splitKplus_isClique {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I) :
    (joinK1 G).IsClique (splitKplus K : Set (Option α)) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, splitKplus, Finset.mem_insert, Finset.mem_image] at ha hb
  rcases ha with rfl | ⟨x, hxK, rfl⟩
  · rcases hb with rfl | ⟨y, hyK, rfl⟩
    · exact (hab rfl).elim
    · exact joinK1_adj_none_some G y
  · rcases hb with rfl | ⟨y, hyK, rfl⟩
    · exact joinK1_adj_some_none G x
    · exact hS.clique hxK hyK (fun h => hab (congrArg some h))

omit [Fintype α] in
private lemma splitBipGraph_adj_none_some {G : SimpleGraph α} {K I : Finset α}
    {u : α} (hu : u ∈ I) :
    (splitBipGraph G K I).Adj none (some u) :=
  ⟨joinK1_adj_none_some G u, Or.inl ⟨Finset.mem_insert_self none _, Finset.mem_image_of_mem some hu⟩⟩

omit [Fintype α] in
private lemma splitBipGraph_adj_some_some {G : SimpleGraph α} {K I : Finset α}
    {x u : α} (hx : x ∈ K) (hu : u ∈ I) (h : G.Adj x u) :
    (splitBipGraph G K I).Adj (some x) (some u) :=
  ⟨h, Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hx),
    Finset.mem_image_of_mem some hu⟩⟩

/-- Every bipartite linear forest `F ≤ splitBipGraph G K I` where every `u ∈ Iopt` has
`F.degree u = 2` yields a Hamiltonian path of `G`! -/
private lemma split_hasHamiltonianPath_of_deg_two_on_I [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {F : SimpleGraph (Option α)} (hle : F ≤ splitBipGraph G K I)
    (hacyc : F.IsAcyclic) (hdeg2 : open scoped Classical in ∀ v, F.degree v ≤ 2)
    (hIdeg : open scoped Classical in ∀ u ∈ splitIopt I, F.degree u = 2) :
    HasHamiltonianPath G := by
  classical
  have hcover : ∀ (U : Finset (Option α)),
      (∀ x ∈ U, ∀ y, F.Reachable x y → y ∈ U) →
      ∃ C : List (Option α),
        C.Nodup ∧ C.IsChain (joinK1 G).Adj ∧
        (∀ v, v ∈ C ↔ v ∈ U) ∧
        (∀ hne : C ≠ [], C.head hne ∈ splitKplus K ∧ C.getLast hne ∈ splitKplus K) := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | _ m ih =>
      intro hUcl
      by_cases hUemp : U = ∅
      · exact ⟨[], List.nodup_nil, List.isChain_nil, by simp [hUemp], fun h => (h rfl).elim⟩
      · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
        obtain ⟨L, hLne, hLnd, hLch, hLmem, _, hdh, hdl⟩ :=
          linearForest_component_path F hacyc hdeg2 v₀
        have hLsubU : L.toFinset ⊆ U := by
          intro x hx
          exact hUcl v₀ hv₀ x ((hLmem x).mp (List.mem_toFinset.mp hx))
        have hL_headK : L.head hLne ∈ splitKplus K := by
          have hmem_u : L.head hLne ∈ splitKplus K ∪ splitIopt I :=
            (splitKplus_union_splitIopt hS).symm ▸ Finset.mem_univ _
          exact (Finset.mem_union.mp hmem_u).resolve_right (fun hI => by have := hIdeg _ hI; omega)
        have hL_lastK : L.getLast hLne ∈ splitKplus K := by
          have hmem_u : L.getLast hLne ∈ splitKplus K ∪ splitIopt I :=
            (splitKplus_union_splitIopt hS).symm ▸ Finset.mem_univ _
          exact (Finset.mem_union.mp hmem_u).resolve_right (fun hI => by have := hIdeg _ hI; omega)
        have hLch_join : L.IsChain (joinK1 G).Adj := hLch.imp (fun a b h => (hle h).1)
        let U' := U \ L.toFinset
        have hU'card : U'.card < m := by
          rw [← hcard, Finset.card_sdiff_of_subset hLsubU]
          have hpos : 0 < L.toFinset.card := Finset.card_pos.mpr ⟨v₀, List.mem_toFinset.mpr
            ((hLmem v₀).mpr (SimpleGraph.Reachable.refl v₀))⟩
          have hle_u : L.toFinset.card ≤ U.card := Finset.card_le_card hLsubU
          omega
        have hU'cl : ∀ x ∈ U', ∀ y, F.Reachable x y → y ∈ U' := by
          intro x hx y hxy
          refine Finset.mem_sdiff.mpr ⟨hUcl x (Finset.mem_sdiff.mp hx).1 y hxy, fun hyL => ?_⟩
          have hrx : F.Reachable v₀ x := ((hLmem y).mp (List.mem_toFinset.mp hyL)).trans hxy.symm
          exact (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr ((hLmem x).mpr hrx))
        obtain ⟨C', hC'nd, hC'ch, hC'mem, hC'end⟩ := ih U'.card hU'card U' rfl hU'cl
        by_cases hC'emp : C' = []
        · refine ⟨L, hLnd, hLch_join, fun v => ?_, fun _ => ⟨hL_headK, hL_lastK⟩⟩
          constructor
          · intro hv; exact hLsubU (List.mem_toFinset.mpr hv)
          · intro hv
            by_contra hvL
            have hvU' : v ∈ U' := Finset.mem_sdiff.mpr ⟨hv, fun h => hvL (List.mem_toFinset.mp h)⟩
            have := (hC'mem v).mpr hvU'
            simp [hC'emp] at this
        · have hdisj : ∀ a ∈ L, ∀ b ∈ C', a ≠ b := by
            intro a ha b hb hab
            subst hab
            exact (Finset.mem_sdiff.mp ((hC'mem a).mp hb)).2 (List.mem_toFinset.mpr ha)
          refine ⟨L ++ C', List.nodup_append.mpr ⟨hLnd, hC'nd, hdisj⟩, ?_, fun v => ?_, fun hne => ?_⟩
          · refine lf_isChain_append hLch_join hC'ch (fun _ _ => ?_)
            exact splitKplus_isClique hS hL_lastK (hC'end hC'emp).1
              (hdisj _ (List.getLast_mem hLne) _ (List.head_mem hC'emp))
          · rw [List.mem_append, hC'mem]
            constructor
            · rintro (hv | hv)
              · exact hLsubU (List.mem_toFinset.mpr hv)
              · exact (Finset.mem_sdiff.mp hv).1
            · intro hv
              by_cases hvL : v ∈ L
              · exact Or.inl hvL
              · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, fun h => hvL (List.mem_toFinset.mp h)⟩)
          · rw [List.head_append_of_ne_nil hLne, List.getLast_append_right hC'emp]
            exact ⟨hL_headK, (hC'end hC'emp).2⟩
  obtain ⟨C, hCnd, hCch, hCmem, hCend⟩ := hcover Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have hCcov : ∀ v : Option α, v ∈ C := fun v => (hCmem v).mpr (Finset.mem_univ v)
  have hCne : C ≠ [] := List.ne_nil_of_mem (hCcov none)
  obtain ⟨P₁, P₂, hCeq⟩ := List.append_of_mem (hCcov none)
  have hC_nd' : (P₁ ++ none :: P₂).Nodup := hCeq ▸ hCnd
  have hC_ch' : (P₁ ++ none :: P₂).IsChain (joinK1 G).Adj := hCeq ▸ hCch
  have hP1nd : P₁.Nodup := (List.nodup_append.mp hC_nd').1
  have hP2nd : P₂.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hC_nd').2.1).2
  have hnoneP1 : none ∉ P₁ := fun h => (List.nodup_append.mp hC_nd').2.2 none h none (List.mem_cons_self ..) rfl
  have hnoneP2 : none ∉ P₂ := (List.nodup_cons.mp (List.nodup_append.mp hC_nd').2.1).1
  have hdisj12 : ∀ a ∈ P₂, ∀ b ∈ P₁, a ≠ b := fun a ha b hb hab =>
    (List.nodup_append.mp hC_nd').2.2 b hb a (List.mem_cons_of_mem none ha) hab.symm
  have hP1ch : P₁.IsChain (joinK1 G).Adj := (List.isChain_append.mp hC_ch').1
  have hP2ch : P₂.IsChain (joinK1 G).Adj := (List.isChain_cons.mp (List.isChain_append.mp hC_ch').2.1).2
  let Qopt := P₂ ++ P₁
  have hQnd : Qopt.Nodup := List.nodup_append.mpr ⟨hP2nd, hP1nd, hdisj12⟩
  have hQch : Qopt.IsChain (joinK1 G).Adj := by
    by_cases hP2e : P₂ = []
    · simpa [Qopt, hP2e] using hP1ch
    · by_cases hP1e : P₁ = []
      · simpa [Qopt, hP1e] using hP2ch
      · refine lf_isChain_append hP2ch hP1ch (fun _ _ => ?_)
        have hlast_eq : C.getLast hCne = P₂.getLast hP2e := by
          have h1 : C.getLast? = P₂.getLast? := by
            have : C = (P₁ ++ [none]) ++ P₂ := by simp [hCeq]
            rw [this, List.getLast?_append_of_ne_nil _ hP2e]
          rw [List.getLast?_eq_some_getLast hCne, List.getLast?_eq_some_getLast hP2e] at h1
          exact Option.some.inj h1
        have hhead_eq : C.head hCne = P₁.head hP1e := by
          have h1 : C.head? = P₁.head? := by
            rw [hCeq, List.head?_append_of_ne_nil _ hP1e]
          rw [List.head?_eq_some_head hCne, List.head?_eq_some_head hP1e] at h1
          exact Option.some.inj h1
        rw [← hlast_eq, ← hhead_eq]
        exact splitKplus_isClique hS (hCend hCne).2 (hCend hCne).1
          (fun h => hdisj12 _ (List.getLast_mem hP2e) _ (List.head_mem hP1e) (hlast_eq.symm.trans (h.trans hhead_eq)))
  have hnoneQ : none ∉ Qopt := by
    intro h
    rcases List.mem_append.mp h with h2 | h1
    · exact hnoneP2 h2
    · exact hnoneP1 h1
  have hQcov_some : ∀ a : α, some a ∈ Qopt := by
    intro a
    have hm := hCcov (some a)
    rw [hCeq, List.mem_append, List.mem_cons] at hm
    rcases hm with h1 | hEq | h2
    · exact List.mem_append_right P₂ h1
    · exact (Option.some_ne_none a hEq).elim
    · exact List.mem_append_left P₁ h2
  let L : List α := Qopt.filterMap id
  have hmapL : L.map some = Qopt := by
    have haux : ∀ (M : List (Option α)), none ∉ M → (M.filterMap id).map some = M := by
      intro M
      induction M with
      | nil => intro _; rfl
      | cons x t ih =>
        intro hnm
        cases x with
        | none => exact (hnm (List.mem_cons_self ..)).elim
        | some a =>
          simp only [List.filterMap_cons, id_eq, List.map_cons]
          congr 1
          exact ih (fun h => hnm (List.mem_cons_of_mem _ h))
    exact haux Qopt hnoneQ
  have hLnd : L.Nodup := List.Nodup.of_map some (hmapL.symm ▸ hQnd)
  have hLch : L.IsChain G.Adj := by
    have h1 : (L.map some).IsChain (joinK1 G).Adj := hmapL.symm ▸ hQch
    rwa [List.isChain_map] at h1
  have hLcov : ∀ a : α, a ∈ L := by
    intro a
    have hm : some a ∈ L.map some := hmapL.symm ▸ hQcov_some a
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact Option.some.inj hba ▸ hb
  exact hasHamiltonianPath_of_chain L hLnd hLch hLcov

/-! ### Section 3: Edge-Set Encoding, Maximality, and Cherry-Closure (`K₀(F) = ∅`) -/

/-- Graph built from a finite subset `E` of edges of `splitBipGraph G K I`. -/
private def bipGraphOfEdges (E : Finset (Sym2 (Option α))) : SimpleGraph (Option α) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Option α)))

/-- Predicate that `E ⊆ (splitBipGraph G K I).edgeFinset` defines a bipartite linear forest. -/
private def IsValidLF (G : SimpleGraph α) (K I : Finset α)
    (E : Finset (Sym2 (Option α))) : Prop :=
  open scoped Classical in
  E ⊆ (splitBipGraph G K I).edgeFinset ∧
    (bipGraphOfEdges E).IsAcyclic ∧
    ∀ v : Option α, (bipGraphOfEdges E).degree v ≤ 2

/-- Isolated vertices of `K⁺` in `bipGraphOfEdges E`. -/
private noncomputable def lfK0 (K : Finset α) (E : Finset (Sym2 (Option α))) : Finset (Option α) :=
  open scoped Classical in
  (splitKplus K).filter (fun x => (bipGraphOfEdges E).degree x = 0)

/-- Degree-2 vertices of `K⁺` in `bipGraphOfEdges E`. -/
private noncomputable def lfAF (K : Finset α) (E : Finset (Sym2 (Option α))) : Finset (Option α) :=
  open scoped Classical in
  (splitKplus K).filter (fun x => (bipGraphOfEdges E).degree x = 2)

/-- Degree-1 vertices of `K⁺` in `bipGraphOfEdges E`. -/
private noncomputable def lfK1 (K : Finset α) (E : Finset (Sym2 (Option α))) : Finset (Option α) :=
  open scoped Classical in
  (splitKplus K).filter (fun x => (bipGraphOfEdges E).degree x = 1)

private lemma bipGraphOfEdges_adj_iff {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))}
    (hE : open scoped Classical in E ⊆ (splitBipGraph G K I).edgeFinset)
    {u v : Option α} :
    (bipGraphOfEdges E).Adj u v ↔ s(u, v) ∈ E := by
  classical
  simp only [bipGraphOfEdges, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro hmem heq
  subst heq
  have h1 := SimpleGraph.mem_edgeFinset.mp (hE hmem)
  exact (splitBipGraph G K I).loopless.irrefl u h1

private lemma bipGraphOfEdges_le {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))}
    (hE : open scoped Classical in E ⊆ (splitBipGraph G K I).edgeFinset) :
    bipGraphOfEdges E ≤ splitBipGraph G K I := by
  classical
  intro u v huv
  have hmem : s(u, v) ∈ E := (bipGraphOfEdges_adj_iff hE).mp huv
  exact SimpleGraph.mem_edgeFinset.mp (hE hmem)

private lemma bipGraphOfEdges_edgeFinset {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))}
    (hE : open scoped Classical in E ⊆ (splitBipGraph G K I).edgeFinset) :
    open scoped Classical in (bipGraphOfEdges E).edgeFinset = E := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipGraphOfEdges_adj_iff hE]

/-- Bipartite handshake: `E.card = ∑ x ∈ splitKplus K, deg(x) = ∑ u ∈ splitIopt I, deg(u)`. -/
private lemma bipGraphOfEdges_card_eq_sum_Kplus {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I) {E : Finset (Sym2 (Option α))}
    (hE : open scoped Classical in E ⊆ (splitBipGraph G K I).edgeFinset) :
    open scoped Classical in
    E.card = ∑ x ∈ splitKplus K, (bipGraphOfEdges E).degree x ∧
    E.card = ∑ u ∈ splitIopt I, (bipGraphOfEdges E).degree u := by
  classical
  set F := bipGraphOfEdges E
  have hle : F ≤ splitBipGraph G K I := bipGraphOfEdges_le hE
  have hdisj := splitKplus_disjoint_splitIopt hS
  have hunion := splitKplus_union_splitIopt hS
  have hhand : ∑ v : Option α, F.degree v = 2 * E.card := by
    rw [← bipGraphOfEdges_edgeFinset hE]
    exact F.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : Option α, F.degree v =
      ∑ x ∈ splitKplus K, F.degree x + ∑ u ∈ splitIopt I, F.degree u := by
    rw [← Finset.sum_union hdisj, hunion]
  have hKeqI : ∑ x ∈ splitKplus K, F.degree x = ∑ u ∈ splitIopt I, F.degree u := by
    have hdegK : ∀ x ∈ splitKplus K, F.degree x = ((splitIopt I).filter (F.Adj x)).card := by
      intro x hx
      rw [← F.card_neighborFinset_eq_degree]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun hxy => ⟨?_, hxy⟩, fun h => h.2⟩
      rcases (hle hxy).2 with ⟨_, hyI⟩ | ⟨hxI, _⟩
      · exact hyI
      · exact (Finset.disjoint_left.mp hdisj hx hxI).elim
    have hdegI : ∀ u ∈ splitIopt I, F.degree u = ((splitKplus K).filter (F.Adj u)).card := by
      intro u hu
      rw [← F.card_neighborFinset_eq_degree]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun huy => ⟨?_, huy⟩, fun h => h.2⟩
      rcases (hle huy).2 with ⟨huK, _⟩ | ⟨_, hyK⟩
      · exact (Finset.disjoint_left.mp hdisj huK hu).elim
      · exact hyK
    rw [Finset.sum_congr rfl hdegK, Finset.sum_congr rfl hdegI]
    exact split_sum_deg_eq F (splitKplus K) (splitIopt I)
  omega

/-- Degree update when erasing edge `s(a, b) ∈ E` and inserting edge `s(a, c) ∉ E` (with `c ≠ b`). -/
private lemma bipGraphOfEdges_swap_degree {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))}
    (hE : open scoped Classical in E ⊆ (splitBipGraph G K I).edgeFinset)
    {a b c : Option α} (hab : s(a, b) ∈ E) (hac_bip : (splitBipGraph G K I).Adj a c)
    (hac_not : s(a, c) ∉ E) (hbc : b ≠ c) :
    open scoped Classical in
    let E' := insert s(a, c) (E.erase s(a, b))
    E' ⊆ (splitBipGraph G K I).edgeFinset ∧
    E'.card = E.card ∧
    (bipGraphOfEdges E').degree a = (bipGraphOfEdges E).degree a ∧
    (bipGraphOfEdges E').degree b + 1 = (bipGraphOfEdges E).degree b ∧
    (bipGraphOfEdges E').degree c = (bipGraphOfEdges E).degree c + 1 ∧
    (∀ v, v ≠ a → v ≠ b → v ≠ c →
      (bipGraphOfEdges E').neighborFinset v = (bipGraphOfEdges E).neighborFinset v ∧
      (bipGraphOfEdges E').degree v = (bipGraphOfEdges E).degree v) := by
  classical
  intro E'
  have hE'sub : E' ⊆ (splitBipGraph G K I).edgeFinset :=
    Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hac_bip)
      (Finset.Subset.trans (Finset.erase_subset _ _) hE)
  have hnot_er : s(a, c) ∉ E.erase s(a, b) := fun h => hac_not (Finset.mem_of_mem_erase h)
  have hcard : E'.card = E.card := by
    rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hab]
    have : 1 ≤ E.card := Finset.card_pos.mpr ⟨s(a, b), hab⟩
    omega
  have hab_adj : (bipGraphOfEdges E).Adj a b := (bipGraphOfEdges_adj_iff hE).mpr hab
  have hab_ne : a ≠ b := hab_adj.ne
  have hac_ne : a ≠ c := hac_bip.ne
  have hnb_a : (bipGraphOfEdges E').neighborFinset a =
      insert c (((bipGraphOfEdges E).neighborFinset a).erase b) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
      bipGraphOfEdges_adj_iff hE'sub, bipGraphOfEdges_adj_iff hE, E']
    constructor
    · rintro (h1 | ⟨hne, hvE⟩)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
        · exact Or.inl rfl
        · exact (hac_ne h2).elim
      · exact Or.inr ⟨fun h => hne (by rw [h]), hvE⟩
    · rintro (rfl | ⟨hvb, hvE⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨fun h => ?_, hvE⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvb h2
        · exact hab_ne h1
  have hnb_b : (bipGraphOfEdges E').neighborFinset b =
      ((bipGraphOfEdges E).neighborFinset b).erase a := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
      bipGraphOfEdges_adj_iff hE'sub, bipGraphOfEdges_adj_iff hE, E', Finset.mem_insert]
    constructor
    · rintro (h1 | ⟨hne, hvE⟩)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact (hab_ne h2.symm).elim
        · exact (hbc h2).elim
      · exact ⟨fun h => hne (by rw [h, Sym2.eq_swap]), hvE⟩
    · rintro ⟨hva, hvE⟩
      refine Or.inr ⟨fun h => ?_, hvE⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hab_ne h1.symm
      · exact hva h2
  have hnb_c : (bipGraphOfEdges E').neighborFinset c =
      insert a ((bipGraphOfEdges E).neighborFinset c) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      bipGraphOfEdges_adj_iff hE'sub, bipGraphOfEdges_adj_iff hE, E', Finset.mem_erase]
    constructor
    · rintro (h1 | ⟨_, hvE⟩)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h2, _⟩ | ⟨_, rfl⟩
        · exact (hac_ne h2.symm).elim
        · exact Or.inl rfl
      · exact Or.inr hvE
    · rintro (rfl | hvE)
      · exact Or.inl Sym2.eq_swap
      · refine Or.inr ⟨fun h => ?_, hvE⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hac_ne h1.symm
        · exact hbc h1.symm
  have hda : (bipGraphOfEdges E').degree a = (bipGraphOfEdges E).degree a := by
    rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree, hnb_a,
      ← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
    have hc_not : c ∉ ((bipGraphOfEdges E).neighborFinset a).erase b := fun h =>
      hac_not ((bipGraphOfEdges_adj_iff hE).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase h)))
    have hb_in : b ∈ (bipGraphOfEdges E).neighborFinset a :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hab_adj
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_erase_of_mem hb_in]
    have : 1 ≤ ((bipGraphOfEdges E).neighborFinset a).card := Finset.card_pos.mpr ⟨b, hb_in⟩
    omega
  have hdb : (bipGraphOfEdges E').degree b + 1 = (bipGraphOfEdges E).degree b := by
    rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree, hnb_b,
      ← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
    have ha_in : a ∈ (bipGraphOfEdges E).neighborFinset b :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hab_adj.symm
    rw [Finset.card_erase_of_mem ha_in]
    have : 1 ≤ ((bipGraphOfEdges E).neighborFinset b).card := Finset.card_pos.mpr ⟨a, ha_in⟩
    omega
  have hdc : (bipGraphOfEdges E').degree c = (bipGraphOfEdges E).degree c + 1 := by
    rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree, hnb_c,
      ← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
    have ha_not : a ∉ (bipGraphOfEdges E).neighborFinset c := fun h =>
      hac_not ((bipGraphOfEdges_adj_iff hE).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp h).symm)
    rw [Finset.card_insert_of_notMem ha_not]
  have hother : ∀ v, v ≠ a → v ≠ b → v ≠ c →
      (bipGraphOfEdges E').neighborFinset v = (bipGraphOfEdges E).neighborFinset v ∧
      (bipGraphOfEdges E').degree v = (bipGraphOfEdges E).degree v := by
    intro v hva hvb hvc
    have hnb : (bipGraphOfEdges E').neighborFinset v = (bipGraphOfEdges E).neighborFinset v := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, bipGraphOfEdges_adj_iff hE'sub,
        bipGraphOfEdges_adj_iff hE, E', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h1 | ⟨_, hz⟩)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact (hva h2).elim
          · exact (hvc h2).elim
        · exact hz
      · intro hz
        refine Or.inr ⟨fun h => ?_, hz⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hva h1
        · exact hvb h1
    refine ⟨hnb, ?_⟩
    rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree,
      ← (bipGraphOfEdges E).card_neighborFinset_eq_degree, hnb]
  exact ⟨hE'sub, hcard, hda, hdb, hdc, hother⟩

/-- Adding a single edge `s(a, b) ∉ E` between vertices `a, b` with `deg(a) ≤ 1, deg(b) ≤ 1`
and `¬ Reachable a b` yields a strictly larger valid linear forest! -/
private lemma isValidLF_insert_bridge {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))} (hV : IsValidLF G K I E)
    {a b : Option α} (hab_bip : (splitBipGraph G K I).Adj a b)
    (hnot : s(a, b) ∉ E)
    (hda : open scoped Classical in (bipGraphOfEdges E).degree a ≤ 1)
    (hdb : open scoped Classical in (bipGraphOfEdges E).degree b ≤ 1)
    (hnr : ¬(bipGraphOfEdges E).Reachable a b) :
    IsValidLF G K I (insert s(a, b) E) ∧ (insert s(a, b) E).card = E.card + 1 := by
  classical
  set E' := insert s(a, b) E
  have hE'sub : E' ⊆ (splitBipGraph G K I).edgeFinset :=
    Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr hab_bip) hV.1
  have hacyc' : (bipGraphOfEdges E').IsAcyclic := by
    refine isAcyclic_of_add_bridge hV.2.1 hnr (fun u v huv hne => ?_)
    have hm := (bipGraphOfEdges_adj_iff hE'sub).mp huv
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact (hne h1).elim
    · exact (bipGraphOfEdges_adj_iff hV.1).mpr h2
  have hdeg2' : ∀ v : Option α, (bipGraphOfEdges E').degree v ≤ 2 := by
    intro v
    rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
    by_cases hva : v = a
    · subst hva
      have hsub : (bipGraphOfEdges E').neighborFinset v ⊆ insert b ((bipGraphOfEdges E).neighborFinset v) := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset, bipGraphOfEdges_adj_iff hE'sub] at hz
        rcases Finset.mem_insert.mp hz with h1 | h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨h2, _⟩
          · exact Finset.mem_insert_self _ _
          · exact (hab_bip.ne h2).elim
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((bipGraphOfEdges_adj_iff hV.1).mpr h2))
      have hle := Finset.card_le_card hsub
      have := Finset.card_insert_le b ((bipGraphOfEdges E).neighborFinset v)
      rw [(bipGraphOfEdges E).card_neighborFinset_eq_degree] at this
      omega
    · by_cases hvb : v = b
      · subst hvb
        have hsub : (bipGraphOfEdges E').neighborFinset v ⊆ insert a ((bipGraphOfEdges E).neighborFinset v) := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset, bipGraphOfEdges_adj_iff hE'sub] at hz
          rcases Finset.mem_insert.mp hz with h1 | h2
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h2, _⟩ | ⟨_, rfl⟩
            · exact (hab_bip.ne h2.symm).elim
            · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((bipGraphOfEdges_adj_iff hV.1).mpr h2))
        have hle := Finset.card_le_card hsub
        have := Finset.card_insert_le a ((bipGraphOfEdges E).neighborFinset v)
        rw [(bipGraphOfEdges E).card_neighborFinset_eq_degree] at this
        omega
      · have hsub : (bipGraphOfEdges E').neighborFinset v ⊆ (bipGraphOfEdges E).neighborFinset v := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset, bipGraphOfEdges_adj_iff hE'sub] at hz
          rcases Finset.mem_insert.mp hz with h1 | h2
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩
            · exact (hva h2).elim
            · exact (hvb h2).elim
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((bipGraphOfEdges_adj_iff hV.1).mpr h2)
        have hle := Finset.card_le_card hsub
        rw [(bipGraphOfEdges E).card_neighborFinset_eq_degree] at hle
        have := hV.2.2 v
        omega
  exact ⟨⟨hE'sub, hacyc', hdeg2'⟩, Finset.card_insert_of_notMem hnot⟩

/-- A cherry in `E`: a vertex `w ∈ splitIopt I` of degree `2` whose two `E`-neighbors both
have degree `1` in `E`. -/
private def IsCherry (I : Finset α) (E : Finset (Sym2 (Option α))) (w : Option α) : Prop :=
  open scoped Classical in
  w ∈ splitIopt I ∧ (bipGraphOfEdges E).degree w = 2 ∧
    ∀ y, (bipGraphOfEdges E).Adj w y → (bipGraphOfEdges E).degree y = 1

/-- Single cherry shift. -/
private lemma cherryShift_step {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I)
    {E : Finset (Sym2 (Option α))} (hV : IsValidLF G K I E)
    {x_prev w x_next : Option α}
    (hx_prevK : x_prev ∈ splitKplus K)
    (hx_prev0 : open scoped Classical in (bipGraphOfEdges E).degree x_prev = 0)
    (hw_ch : IsCherry I E w) (h_adj_bip : (splitBipGraph G K I).Adj x_prev w)
    (h_leaf : (bipGraphOfEdges E).Adj w x_next) :
    open scoped Classical in
    let E' := insert s(w, x_prev) (E.erase s(w, x_next))
    IsValidLF G K I E' ∧
    E'.card = E.card ∧
    (lfK0 K E').card = (lfK0 K E).card ∧
    x_next ∈ splitKplus K ∧
    (bipGraphOfEdges E').degree x_next = 0 ∧
    (∀ v, v ≠ w → v ≠ x_next → v ≠ x_prev →
      (bipGraphOfEdges E').neighborFinset v = (bipGraphOfEdges E).neighborFinset v ∧
      (bipGraphOfEdges E').degree v = (bipGraphOfEdges E).degree v) ∧
    (∀ w', w' ≠ w → IsCherry I E w' →
      IsCherry I E' w' ∧ (bipGraphOfEdges E').neighborFinset w' = (bipGraphOfEdges E).neighborFinset w') := by
  classical
  intro E'
  have hdisj := splitKplus_disjoint_splitIopt hS
  have hx_nextK : x_next ∈ splitKplus K := by
    rcases (bipGraphOfEdges_le hV.1 h_leaf).2 with ⟨hwK, _⟩ | ⟨_, hxK⟩
    · exact (Finset.disjoint_left.mp hdisj hwK hw_ch.1).elim
    · exact hxK
  have hleaf_mem : s(w, x_next) ∈ E := (bipGraphOfEdges_adj_iff hV.1).mp h_leaf
  have hdeg_xnext : (bipGraphOfEdges E).degree x_next = 1 := hw_ch.2.2 x_next h_leaf
  have hne_prev_next : x_next ≠ x_prev := fun h => by rw [h, hx_prev0] at hdeg_xnext; omega
  have hnot_mem : s(w, x_prev) ∉ E := fun h => by
    have hadj : (bipGraphOfEdges E).Adj x_prev w := ((bipGraphOfEdges_adj_iff hV.1).mpr h).symm
    have hpos : 0 < (bipGraphOfEdges E).degree x_prev := by
      rw [← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    omega
  obtain ⟨hE'sub, hcard, hdw, hdxnext, hdxprev, hother⟩ :=
    bipGraphOfEdges_swap_degree hV.1 hleaf_mem h_adj_bip.symm hnot_mem hne_prev_next
  change (bipGraphOfEdges E').degree w = (bipGraphOfEdges E).degree w at hdw
  change (bipGraphOfEdges E').degree x_next + 1 = (bipGraphOfEdges E).degree x_next at hdxnext
  change (bipGraphOfEdges E').degree x_prev = (bipGraphOfEdges E).degree x_prev + 1 at hdxprev
  have hdxnext0 : (bipGraphOfEdges E').degree x_next = 0 := by omega
  have hdxprev1 : (bipGraphOfEdges E').degree x_prev = 1 := by omega
  have hacyc_er : (bipGraphOfEdges (E.erase s(w, x_next))).IsAcyclic := by
    refine isAcyclic_of_le (fun u v huv => ?_) hV.2.1
    exact (bipGraphOfEdges_adj_iff hV.1).mpr
      (Finset.mem_of_mem_erase ((bipGraphOfEdges_adj_iff
        (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mp huv))
  have hnr : ¬(bipGraphOfEdges (E.erase s(w, x_next))).Reachable w x_prev := by
    intro ⟨p⟩
    cases p.reverse with
    | nil => exact h_adj_bip.ne rfl
    | @cons _ y _ hxy _ =>
      have hxyE : (bipGraphOfEdges E).Adj x_prev y :=
        (bipGraphOfEdges_adj_iff hV.1).mpr (Finset.mem_of_mem_erase
          ((bipGraphOfEdges_adj_iff (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mp hxy))
      have hpos : 0 < (bipGraphOfEdges E).degree x_prev := by
        rw [← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxyE⟩
      omega
  have hacyc' : (bipGraphOfEdges E').IsAcyclic := by
    refine isAcyclic_of_add_bridge hacyc_er hnr (fun u v huv hne => ?_)
    have hm := (bipGraphOfEdges_adj_iff hE'sub).mp huv
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact (hne h1).elim
    · exact (bipGraphOfEdges_adj_iff (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mpr h2
  have hdeg2' : ∀ v : Option α, (bipGraphOfEdges E').degree v ≤ 2 := by
    intro v
    by_cases h1 : v = w
    · subst h1; have := hV.2.2 v; omega
    · by_cases h2 : v = x_next
      · subst h2; omega
      · by_cases h3 : v = x_prev
        · subst h3; omega
        · rw [(hother v h1 h2 h3).2]; exact hV.2.2 v
  have hK0eq : lfK0 K E' = insert x_next ((lfK0 K E).erase x_prev) := by
    ext v
    simp only [lfK0, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hvK, hdv0⟩
      by_cases hvn : v = x_next
      · exact Or.inl hvn
      · have hvp : v ≠ x_prev := fun h => by rw [h, hdxprev1] at hdv0; omega
        have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hdisj hvK (h ▸ hw_ch.1)
        refine Or.inr ⟨hvp, hvK, ?_⟩
        rw [← (hother v hvw hvn hvp).2]; exact hdv0
    · rintro (rfl | ⟨hvp, hvK, hdv0⟩)
      · exact ⟨hx_nextK, hdxnext0⟩
      · have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hdisj hvK (h ▸ hw_ch.1)
        have hvn : v ≠ x_next := fun h => by rw [h, hdeg_xnext] at hdv0; omega
        exact ⟨hvK, (hother v hvw hvn hvp).2.symm ▸ hdv0⟩
  have hK0card : (lfK0 K E').card = (lfK0 K E).card := by
    have hprev_in : x_prev ∈ lfK0 K E := Finset.mem_filter.mpr ⟨hx_prevK, hx_prev0⟩
    have hnext_not : x_next ∉ (lfK0 K E).erase x_prev := fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2; omega
    rw [hK0eq, Finset.card_insert_of_notMem hnext_not, Finset.card_erase_of_mem hprev_in]
    have : 1 ≤ (lfK0 K E).card := Finset.card_pos.mpr ⟨x_prev, hprev_in⟩
    omega
  have hch_keep : ∀ w', w' ≠ w → IsCherry I E w' →
      IsCherry I E' w' ∧ (bipGraphOfEdges E').neighborFinset w' = (bipGraphOfEdges E).neighborFinset w' := by
    intro w' hw'ne hw'ch
    have hw'n : w' ≠ x_next := fun h => Finset.disjoint_left.mp hdisj hx_nextK (h ▸ hw'ch.1)
    have hw'p : w' ≠ x_prev := fun h => Finset.disjoint_left.mp hdisj hx_prevK (h ▸ hw'ch.1)
    have ⟨hnbw', hdw'⟩ := hother w' hw'ne hw'n hw'p
    refine ⟨⟨hw'ch.1, hdw'.symm ▸ hw'ch.2.1, fun y hy => ?_⟩, hnbw'⟩
    have hyE : (bipGraphOfEdges E).Adj w' y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (hnbw' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
    have hyK : y ∈ splitKplus K := by
      rcases (bipGraphOfEdges_le hV.1 hyE).2 with ⟨hwK, _⟩ | ⟨_, hyK⟩
      · exact (Finset.disjoint_left.mp hdisj hwK hw'ch.1).elim
      · exact hyK
    have hyw : y ≠ w := fun h => Finset.disjoint_left.mp hdisj hyK (h ▸ hw_ch.1)
    have hyp : y ≠ x_prev := fun h => by
      have := hw'ch.2.2 y hyE; rw [h, hx_prev0] at this; omega
    have hyn : y ≠ x_next := by
      intro h; subst h
      have hsub : ({w, w'} : Finset (Option α)) ⊆ (bipGraphOfEdges E).neighborFinset y := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h_leaf.symm
        · exact hyE.symm
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hw'ne.symm, (bipGraphOfEdges E).card_neighborFinset_eq_degree] at h2
      omega
    rw [(hother y hyw hyn hyp).2]
    exact hw'ch.2.2 y hyE
  exact ⟨⟨hE'sub, hacyc', hdeg2'⟩, hcard, hK0card, hx_nextK, hdxnext0, hother, hch_keep⟩

/-- Multi-step cherry shift along a list of distinct cherries `[(w₁, x₁), ..., (wₜ, xₜ)]`! -/
private lemma cherryShift_chain {G : SimpleGraph α} {K I : Finset α}
    (hS : IsSplitGraph G K I) :
    ∀ (steps : List (Option α × Option α))
      {E : Finset (Sym2 (Option α))} (_hV : IsValidLF G K I E)
      {x₀ : Option α} (_hx₀K : x₀ ∈ splitKplus K)
      (_hx₀0 : open scoped Classical in (bipGraphOfEdges E).degree x₀ = 0),
      (steps.map Prod.fst).Nodup →
      (∀ p ∈ steps, IsCherry I E p.1 ∧ (bipGraphOfEdges E).Adj p.1 p.2) →
      (∀ (j : ℕ) (hj : j < steps.length),
        let prev := if _hj0 : j = 0 then x₀ else (steps[j - 1]'(by omega)).2
        (splitBipGraph G K I).Adj prev steps[j].1) →
      open scoped Classical in
      let x_end := match steps.getLast? with | none => x₀ | some p => p.2
      ∃ E' : Finset (Sym2 (Option α)),
        IsValidLF G K I E' ∧
        E'.card = E.card ∧
        (lfK0 K E').card = (lfK0 K E).card ∧
        x_end ∈ splitKplus K ∧
        (bipGraphOfEdges E').degree x_end = 0 ∧
        (∀ w, w ∈ splitIopt I → w ∉ steps.map Prod.fst →
          (bipGraphOfEdges E').neighborFinset w = (bipGraphOfEdges E).neighborFinset w ∧
          (bipGraphOfEdges E').degree w = (bipGraphOfEdges E).degree w ∧
          ∀ y, (bipGraphOfEdges E').Adj w y →
            (bipGraphOfEdges E').degree y = (bipGraphOfEdges E).degree y) := by
  classical
  intro steps
  induction steps with
  | nil =>
    intro E hV x₀ hx₀K hx₀0 _ _ _
    refine ⟨E, hV, rfl, rfl, hx₀K, hx₀0, fun w _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩⟩
  | cons p rest ih =>
    intro E hV x₀ hx₀K hx₀0 hnd hch hadj
    rcases p with ⟨w₁, x₁⟩
    have hw₁_ch : IsCherry I E w₁ := (hch (w₁, x₁) (List.mem_cons_self ..)).1
    have hw₁_leaf : (bipGraphOfEdges E).Adj w₁ x₁ := (hch (w₁, x₁) (List.mem_cons_self ..)).2
    have h_adj0 : (splitBipGraph G K I).Adj x₀ w₁ := by
      have h := hadj 0 (by simp)
      simpa using h
    obtain ⟨hV₁, hcard₁, hK0₁, hx₁K, hx₁0, hother₁, hkeep₁⟩ :=
      cherryShift_step hS hV hx₀K hx₀0 hw₁_ch h_adj0 hw₁_leaf
    set E₁ := insert s(w₁, x₀) (E.erase s(w₁, x₁))
    have hnd_cons := List.nodup_cons.mp hnd
    have hrest_ch : ∀ q ∈ rest, IsCherry I E₁ q.1 ∧ (bipGraphOfEdges E₁).Adj q.1 q.2 := by
      intro q hq
      have hqE := hch q (List.mem_cons_of_mem _ hq)
      have hqne : q.1 ≠ w₁ := fun h => hnd_cons.1 (List.mem_map.mpr ⟨q, hq, h⟩)
      obtain ⟨hch', hnb'⟩ := hkeep₁ q.1 hqne hqE.1
      refine ⟨hch', (SimpleGraph.mem_neighborFinset _ _ _).mp
        (hnb'.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hqE.2)⟩
    have hrest_adj : ∀ (j : ℕ) (hj : j < rest.length),
        let prev := if hj0 : j = 0 then x₁ else (rest[j - 1]'(by omega)).2
        (splitBipGraph G K I).Adj prev rest[j].1 := by
      intro j hj
      have h := hadj (j + 1) (by simp; omega)
      by_cases hj0 : j = 0
      · subst hj0; simpa using h
      · have hj1 : j - 1 + 1 = j := by omega
        have hget : ((w₁, x₁) :: rest)[j]'(by simp; omega) = rest[j - 1]'(by omega) := by
          cases j with
          | zero => exact (hj0 rfl).elim
          | succ m => simp
        simpa [hj0, hget] using h
    obtain ⟨E', hV', hcard', hK0', hxendK, hxend0, hpres'⟩ :=
      ih hV₁ hx₁K hx₁0 hnd_cons.2 hrest_ch hrest_adj
    have hxend_eq : (match ((w₁, x₁) :: rest).getLast? with | none => x₀ | some q => q.2) =
        (match rest.getLast? with | none => x₁ | some q => q.2) := by
      cases rest with
      | nil => rfl
      | cons q t =>
        have hne : q :: t ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
    rw [hxend_eq]
    refine ⟨E', hV', hcard'.trans hcard₁, hK0'.trans hK0₁, hxendK, hxend0, fun w hwI hwnot => ?_⟩
    have hww₁ : w ≠ w₁ := fun h => hwnot (by simp [h])
    have hwnot_rest : w ∉ rest.map Prod.fst := fun h => hwnot (by simp [h])
    obtain ⟨hnb', hdeg', hydeg'⟩ := hpres' w hwI hwnot_rest
    have hdisj := splitKplus_disjoint_splitIopt hS
    have hwx₁ : w ≠ x₁ := fun h => Finset.disjoint_left.mp hdisj hx₁K (h ▸ hwI)
    have hwx₀ : w ≠ x₀ := fun h => Finset.disjoint_left.mp hdisj hx₀K (h ▸ hwI)
    obtain ⟨hnb₁, hdeg₁⟩ := hother₁ w hww₁ hwx₁ hwx₀
    refine ⟨hnb'.trans hnb₁, hdeg'.trans hdeg₁, fun y hy' => ?_⟩
    have hyE₁ : (bipGraphOfEdges E₁).Adj w y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (hnb' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hy')
    have hyE : (bipGraphOfEdges E).Adj w y :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (hnb₁ ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hyE₁)
    have hyK : y ∈ splitKplus K := by
      rcases (bipGraphOfEdges_le hV.1 hyE).2 with ⟨hwK, _⟩ | ⟨_, hyK⟩
      · exact (Finset.disjoint_left.mp hdisj hwK hwI).elim
      · exact hyK
    have hyw₁ : y ≠ w₁ := fun h => Finset.disjoint_left.mp hdisj hyK (h ▸ hw₁_ch.1)
    have hyx₀ : y ≠ x₀ := fun h => by
      have hpos : 0 < (bipGraphOfEdges E).degree x₀ := by
        rw [← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ hyE.symm)⟩
      omega
    have hyx₁ : y ≠ x₁ := by
      intro h; subst h
      have hdeg_x1 : (bipGraphOfEdges E).degree y = 1 := hw₁_ch.2.2 y hw₁_leaf
      have hsub : ({w₁, w} : Finset (Option α)) ⊆ (bipGraphOfEdges E).neighborFinset y := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hw₁_leaf.symm
        · exact hyE.symm
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hww₁.symm, (bipGraphOfEdges E).card_neighborFinset_eq_degree] at h2
      omega
    rw [hydeg' y hy', (hother₁ y hyw₁ hyx₁ hyx₀).2]

/-- Single-step cherry reachability on `K⁺`. -/
private def CherryStep (G : SimpleGraph α) (K I : Finset α)
    (E : Finset (Sym2 (Option α))) (x y : Option α) : Prop :=
  ∃ w, IsCherry I E w ∧ (splitBipGraph G K I).Adj x w ∧ (bipGraphOfEdges E).Adj w y

/-- Extract a shortest cherry-step chain (with pairwise distinct cherries!) from `lfK0 K E` to
any `x` reachable via `Relation.ReflTransGen (CherryStep G K I E)`. -/
private lemma exists_distinct_cherry_chain {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))}
    {x : Option α}
    (hreach : ∃ x₀ ∈ lfK0 K E, Relation.ReflTransGen (CherryStep G K I E) x₀ x) :
    ∃ (x₀ : Option α) (steps : List (Option α × Option α)),
      x₀ ∈ lfK0 K E ∧
      (steps.map Prod.fst).Nodup ∧
      (∀ p ∈ steps, IsCherry I E p.1 ∧ (bipGraphOfEdges E).Adj p.1 p.2) ∧
      (∀ (j : ℕ) (hj : j < steps.length),
        let prev := if _hj0 : j = 0 then x₀ else (steps[j - 1]'(by omega)).2
        (splitBipGraph G K I).Adj prev steps[j].1) ∧
      (match steps.getLast? with | none => x₀ | some p => p.2) = x := by
  classical
  have hex_any : ∃ (n : ℕ) (x₀ : Option α) (steps : List (Option α × Option α)),
      steps.length = n ∧ x₀ ∈ lfK0 K E ∧
      (∀ p ∈ steps, IsCherry I E p.1 ∧ (bipGraphOfEdges E).Adj p.1 p.2) ∧
      (∀ (j : ℕ) (hj : j < steps.length),
        let prev := if _hj0 : j = 0 then x₀ else (steps[j - 1]'(by omega)).2
        (splitBipGraph G K I).Adj prev steps[j].1) ∧
      (match steps.getLast? with | none => x₀ | some p => p.2) = x := by
    obtain ⟨x₀, hx₀, hr⟩ := hreach
    induction hr with
    | refl =>
      exact ⟨0, x₀, [], rfl, hx₀, fun _ h => by simp at h, fun _ hj => by simp at hj, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨n, x₀', steps, hlen, hx₀', hch, hadj, hlast⟩ := ih
      obtain ⟨w, hwch, hyw, hwz⟩ := hyz
      refine ⟨n + 1, x₀', steps ++ [(w, z)], by simp [hlen], hx₀', ?_, ?_, by simp⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hch p hp1
        · rw [List.mem_singleton.mp hp2]; exact ⟨hwch, hwz⟩
      · intro j hj
        by_cases hlt : j < steps.length
        · have hprev := hadj j hlt
          by_cases hj0 : j = 0
          · subst hj0; simpa [List.getElem_append_left hlt] using hprev
          · have hj1 : j - 1 < steps.length := by omega
            simpa [hj0, List.getElem_append_left hlt, List.getElem_append_left hj1] using hprev
        · have hjeq : j = steps.length := by simp at hj; omega
          subst hjeq
          by_cases h0 : steps.length = 0
          · have hemp : steps = [] := List.eq_nil_of_length_eq_zero h0
            subst hemp
            simp only [List.getLast?_nil] at hlast
            subst hlast
            simpa using hyw
          · have hlast_eq : (steps[steps.length - 1]'(by omega)).2 = y := by
              rw [← hlast]
              have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
            have hj1 : steps.length - 1 < steps.length := by omega
            simpa [h0, List.getElem_append_left hj1, List.getElem_append_right (le_refl _), hlast_eq] using hyw
  let P : ℕ → Prop := fun n =>
    ∃ (x₀ : Option α) (steps : List (Option α × Option α)),
      steps.length = n ∧ x₀ ∈ lfK0 K E ∧
      (∀ p ∈ steps, IsCherry I E p.1 ∧ (bipGraphOfEdges E).Adj p.1 p.2) ∧
      (∀ (j : ℕ) (hj : j < steps.length),
        let prev := if hj0 : j = 0 then x₀ else (steps[j - 1]'(by omega)).2
        (splitBipGraph G K I).Adj prev steps[j].1) ∧
      (match steps.getLast? with | none => x₀ | some p => p.2) = x
  have hPex : ∃ n, P n := hex_any
  let nmin := Nat.find hPex
  obtain ⟨x₀, steps, hlen, hx₀, hch, hadj, hlast⟩ := Nat.find_spec hPex
  have hnd : (steps.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.length_map] at ha hb
    simp only [List.getElem_map] at hab
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Fin.ext h)
    have hshort : ∀ (i j : ℕ) (hi : i < steps.length) (hj : j < steps.length),
        i < j → steps[i].1 = steps[j].1 → False := by
      intro i j hi hj hij heqw
      let steps' := steps.take i ++ steps.drop j
      have hlen' : steps'.length < nmin := by
        simp only [steps', List.length_append, List.length_take, List.length_drop]; omega
      have hP' : P steps'.length := by
        refine ⟨x₀, steps', rfl, hx₀, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hch p (List.mem_of_mem_take hp1)
          · exact hch p (List.mem_of_mem_drop hp2)
        · intro r hr
          have htake_len : (steps.take i).length = i := List.length_take_of_le (by omega)
          by_cases hri : r < i
          · have h1 := hadj r (by omega)
            by_cases hr0 : r = 0
            · subst hr0
              simpa [steps', List.getElem_append_left (by omega : 0 < (steps.take i).length)] using h1
            · simpa [steps', hr0, List.getElem_append_left (by omega : r < (steps.take i).length),
                List.getElem_append_left (by omega : r - 1 < (steps.take i).length)] using h1
          · by_cases hreq : r = i
            · subst hreq
              have h1 := hadj r hi
              rw [heqw] at h1
              have hget_r : steps'[r] = steps[j] := by
                simp [steps', List.getElem_append_right (by omega : (steps.take r).length ≤ r), htake_len]
              by_cases hr0 : r = 0
              · subst hr0; simpa [hget_r] using h1
              · have hget_prev : steps'[r - 1]'(by omega) = steps[r - 1]'(by omega) := by
                  simp [steps', List.getElem_append_left (by omega : r - 1 < (steps.take r).length)]
                simpa [hr0, hget_r, hget_prev] using h1
            · have hrgt : i < r := by omega
              have hidx : j + (r - i) < steps.length := by
                simp only [steps', List.length_append, List.length_take, List.length_drop] at hr; omega
              have h1 := hadj (j + (r - i)) hidx
              have hne0 : ¬(j + (r - i) = 0) := by omega
              have hrne0 : ¬(r = 0) := by omega
              dsimp only at h1 ⊢
              rw [dite_eq_right hne0] at h1
              rw [dite_eq_right hrne0]
              have hget_r : steps'[r] = steps[j + (r - i)] := by
                simp [steps', List.getElem_append_right (by omega : (steps.take i).length ≤ r), htake_len]
              have hget_prev : steps'[r - 1]'(by omega) = steps[j + (r - i) - 1]'(by omega) := by
                have hle_p : (steps.take i).length ≤ r - 1 := by omega
                have heq_idx : j + (r - 1 - i) = j + (r - i) - 1 := by omega
                simp [steps', List.getElem_append_right hle_p, htake_len, heq_idx]
              rw [hget_r, hget_prev]
              exact h1
        · have hdrop_ne : steps.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          have hsteps_ne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_eq : steps'.getLast? = steps.getLast? := by
            rw [List.getLast?_eq_some_getLast (List.append_ne_nil_of_right_ne_nil _ hdrop_ne),
              List.getLast?_eq_some_getLast hsteps_ne]
            congr 1
            rw [List.getLast_append_right hdrop_ne, List.getLast_drop hdrop_ne]
          rw [hlast_eq]; exact hlast
      exact Nat.find_min hPex hlen' hP'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hshort a b ha hb hlt hab
    · exact hshort b a hb ha hgt hab.symm
  exact ⟨x₀, steps, hx₀, hnd, hch, hadj, hlast⟩

/-- **Cherry-Closure Lemma (`K₀(F) = ∅`)**. -/
private lemma split_linearForest_K0_empty [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hNKI : splitNbhdK G K I = K)
    (h2Hall : ∀ W ⊆ I, W.card < I.card →
      K.card - (splitNbhdK G K W).card + 1 ≤ 2 * (I.card - W.card))
    (hnoham : ¬HasHamiltonianPath G)
    {E : Finset (Sym2 (Option α))} (hV : IsValidLF G K I E)
    (hmax : ∀ E', IsValidLF G K I E' → E'.card ≤ E.card)
    (hminK0 : ∀ E', IsValidLF G K I E' → E'.card = E.card →
      open scoped Classical in (lfK0 K E).card ≤ (lfK0 K E').card) :
    open scoped Classical in
    lfK0 K E = ∅ := by
  classical
  have hdisj := splitKplus_disjoint_splitIopt hS
  have hex_u0 : ∃ u₀ ∈ I, (bipGraphOfEdges E).degree (some u₀) ≤ 1 := by
    by_contra hall
    push Not at hall
    refine hnoham (split_hasHamiltonianPath_of_deg_two_on_I hS (bipGraphOfEdges_le hV.1)
      hV.2.1 hV.2.2 (fun v hv => ?_))
    obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hall u huI
    have h2 := hV.2.2 (some u)
    omega
  obtain ⟨u₀, hu₀I, hu₀deg⟩ := hex_u0
  by_contra hK0ne
  have hK0pos : 0 < (lfK0 K E).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK0ne)
  let Kbad : Finset (Option α) :=
    (splitKplus K).filter (fun x => ∃ x₀ ∈ lfK0 K E, Relation.ReflTransGen (CherryStep G K I E) x₀ x)
  let Ibad : Finset (Option α) :=
    (splitIopt I).filter (fun w => IsCherry I E w ∧ ∃ x ∈ Kbad, (splitBipGraph G K I).Adj x w)
  have hclaim2 : ∀ x ∈ Kbad, ∀ w ∈ splitIopt I, (splitBipGraph G K I).Adj x w → IsCherry I E w := by
    intro x hx w hwI hxwbip
    obtain ⟨x₀, steps, hx₀, hnd, hch, hadj, hlast⟩ :=
      exists_distinct_cherry_chain (Finset.mem_filter.mp hx).2
    by_cases hwin : w ∈ steps.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hwin
      exact (hch p hp).1
    · obtain ⟨E', hV', hcard', hK0', hxK', hx0', hpres'⟩ :=
        cherryShift_chain hS steps hV (Finset.mem_filter.mp hx₀).1 (Finset.mem_filter.mp hx₀).2
          hnd hch hadj
      rw [hlast] at hxK' hx0'
      obtain ⟨hnbw, hdegw, hydeg⟩ := hpres' w hwI hwin
      have hdegw2 : (bipGraphOfEdges E').degree w = 2 := by
        by_contra hne2
        have hdw1 : (bipGraphOfEdges E').degree w ≤ 1 := by have := hV'.2.2 w; omega
        have hnot_xw : s(x, w) ∉ E' := fun h => by
          have hadj' := (bipGraphOfEdges_adj_iff hV'.1).mpr h
          have hpos : 0 < (bipGraphOfEdges E').degree x := by
            rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj'⟩
          omega
        have hnr_xw : ¬(bipGraphOfEdges E').Reachable x w := by
          intro ⟨p⟩
          cases p with
          | nil => exact hxwbip.ne rfl
          | @cons _ y _ hxy _ =>
            have hpos : 0 < (bipGraphOfEdges E').degree x := by
              rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy⟩
            omega
        obtain ⟨hV'', hcard''⟩ := isValidLF_insert_bridge hV' hxwbip hnot_xw (by omega) hdw1 hnr_xw
        have hle := hmax _ hV''
        omega
      have hleaves1 : ∀ y, (bipGraphOfEdges E').Adj w y → (bipGraphOfEdges E').degree y = 1 := by
        intro y hwy'
        have hypos : 1 ≤ (bipGraphOfEdges E').degree y := by
          rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwy'.symm⟩
        by_contra hne1
        have hdy2 : (bipGraphOfEdges E').degree y = 2 := by have := hV'.2.2 y; omega
        have hyx : y ≠ x := fun h => by rw [h, hx0'] at hdy2; omega
        have hnot_wx : s(w, x) ∉ E' := fun h => by
          have hadj' := ((bipGraphOfEdges_adj_iff hV'.1).mpr h).symm
          have hpos : 0 < (bipGraphOfEdges E').degree x := by
            rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj'⟩
          omega
        obtain ⟨hE''sub, hcard'', hdw'', hdy'', hdx'', hother''⟩ :=
          bipGraphOfEdges_swap_degree hV'.1 ((bipGraphOfEdges_adj_iff hV'.1).mp hwy')
            hxwbip.symm hnot_wx hyx
        set E'' := insert s(w, x) (E'.erase s(w, y))
        change (bipGraphOfEdges E'').degree w = (bipGraphOfEdges E').degree w at hdw''
        change (bipGraphOfEdges E'').degree y + 1 = (bipGraphOfEdges E').degree y at hdy''
        change (bipGraphOfEdges E'').degree x = (bipGraphOfEdges E').degree x + 1 at hdx''
        have hacyc_er : (bipGraphOfEdges (E'.erase s(w, y))).IsAcyclic := by
          refine isAcyclic_of_le (fun u v huv => ?_) hV'.2.1
          exact (bipGraphOfEdges_adj_iff hV'.1).mpr
            (Finset.mem_of_mem_erase ((bipGraphOfEdges_adj_iff
              (Finset.Subset.trans (Finset.erase_subset _ _) hV'.1)).mp huv))
        have hnr : ¬(bipGraphOfEdges (E'.erase s(w, y))).Reachable w x := by
          intro ⟨p⟩
          cases p.reverse with
          | nil => exact hxwbip.ne rfl
          | @cons _ z _ hxz _ =>
            have hxz' : (bipGraphOfEdges E').Adj x z :=
              (bipGraphOfEdges_adj_iff hV'.1).mpr (Finset.mem_of_mem_erase
                ((bipGraphOfEdges_adj_iff
                  (Finset.Subset.trans (Finset.erase_subset _ _) hV'.1)).mp hxz))
            have hpos : 0 < (bipGraphOfEdges E').degree x := by
              rw [← (bipGraphOfEdges E').card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz'⟩
            omega
        have hacyc'' : (bipGraphOfEdges E'').IsAcyclic := by
          refine isAcyclic_of_add_bridge hacyc_er hnr (fun u v huv hne => ?_)
          have hm := (bipGraphOfEdges_adj_iff hE''sub).mp huv
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact (hne h1).elim
          · exact (bipGraphOfEdges_adj_iff
              (Finset.Subset.trans (Finset.erase_subset _ _) hV'.1)).mpr h2
        have hdeg2'' : ∀ v, (bipGraphOfEdges E'').degree v ≤ 2 := by
          intro v
          by_cases h1 : v = w
          · subst h1; omega
          · by_cases h2 : v = y
            · subst h2; omega
            · by_cases h3 : v = x
              · subst h3; omega
              · rw [(hother'' v h1 h2 h3).2]; exact hV'.2.2 v
        have hV'' : IsValidLF G K I E'' := ⟨hE''sub, hacyc'', hdeg2''⟩
        have hK0sub : lfK0 K E'' ⊆ (lfK0 K E').erase x := by
          intro v hv
          obtain ⟨hvK, hdv0⟩ := Finset.mem_filter.mp hv
          have hvx : v ≠ x := fun h => by rw [h] at hdv0; omega
          have hvy : v ≠ y := fun h => by rw [h] at hdv0; omega
          have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hdisj hvK (h ▸ hwI)
          refine Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvK, ?_⟩⟩
          rw [← (hother'' v hvw hvy hvx).2]; exact hdv0
        have hx_in : x ∈ lfK0 K E' := Finset.mem_filter.mpr ⟨hxK', hx0'⟩
        have hlt_K0 : (lfK0 K E'').card < (lfK0 K E').card := by
          calc (lfK0 K E'').card ≤ ((lfK0 K E').erase x).card := Finset.card_le_card hK0sub
            _ = (lfK0 K E').card - 1 := Finset.card_erase_of_mem hx_in
            _ < (lfK0 K E').card := by
              have : 1 ≤ (lfK0 K E').card := Finset.card_pos.mpr ⟨x, hx_in⟩; omega
        have hmin_le := hminK0 E'' hV'' (hcard''.trans hcard')
        omega
      refine ⟨hwI, hdegw ▸ hdegw2, fun y hy => ?_⟩
      have hy' : (bipGraphOfEdges E').Adj w y :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (hnbw.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
      rw [← hydeg y hy']; exact hleaves1 y hy'
  have hnone_not_Kbad : none ∉ Kbad := fun h => by
    have hch := hclaim2 none h (some u₀) (Finset.mem_image_of_mem some hu₀I)
      (splitBipGraph_adj_none_some hu₀I)
    have h2 : (bipGraphOfEdges E).degree (some u₀) = 2 := hch.2.1
    omega
  have hK0_sub_Kbad : lfK0 K E ⊆ Kbad := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, x, hx, Relation.ReflTransGen.refl⟩
  have hKbad_sdiff : Kbad \ lfK0 K E = Ibad.biUnion (fun w => (bipGraphOfEdges E).neighborFinset w) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hyKbad, hyNK0⟩
      obtain ⟨hyK, x₀, hx₀, hr⟩ := Finset.mem_filter.mp hyKbad
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨x, hrx, w, hwch, hxwbip, hwy⟩
      · exact (hyNK0 (heq ▸ hx₀)).elim
      · have hxK : x ∈ splitKplus K := by
          rcases hxwbip.2 with ⟨hxK, _⟩ | ⟨_, hwK⟩
          · exact hxK
          · exact (Finset.disjoint_left.mp hdisj hwK hwch.1).elim
        have hxKbad : x ∈ Kbad := Finset.mem_filter.mpr ⟨hxK, x₀, hx₀, hrx⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hwch.1, hwch, x, hxKbad, hxwbip⟩, hwy⟩
    · rintro ⟨w, hwIbad, hwy⟩
      obtain ⟨_, hwch, x, hxKbad, hxwbip⟩ := Finset.mem_filter.mp hwIbad
      obtain ⟨_, x₀, hx₀, hrx⟩ := Finset.mem_filter.mp hxKbad
      have hyK : y ∈ splitKplus K := by
        rcases (bipGraphOfEdges_le hV.1 hwy).2 with ⟨hwK, _⟩ | ⟨_, hyK⟩
        · exact (Finset.disjoint_left.mp hdisj hwK hwch.1).elim
        · exact hyK
      have hydeg1 : (bipGraphOfEdges E).degree y = 1 := hwch.2.2 y hwy
      refine ⟨Finset.mem_filter.mpr ⟨hyK, x₀, hx₀, hrx.tail ⟨w, hwch, hxwbip, hwy⟩⟩, fun hy0 => ?_⟩
      have hydeg0 : (bipGraphOfEdges E).degree y = 0 := (Finset.mem_filter.mp hy0).2
      omega
  have hKbad_card : Kbad.card = (lfK0 K E).card + 2 * Ibad.card := by
    have hdisj_bi : (Ibad : Set (Option α)).PairwiseDisjoint (fun w => (bipGraphOfEdges E).neighborFinset w) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 : (bipGraphOfEdges E).Adj w₁ y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
      have h2 : (bipGraphOfEdges E).Adj w₂ y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
      have hdy1 : (bipGraphOfEdges E).degree y = 1 := (Finset.mem_filter.mp hw₁).2.1.2.2 y h1
      have hsub : ({w₁, w₂} : Finset (Option α)) ⊆ (bipGraphOfEdges E).neighborFinset y := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1.symm
        · exact h2.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne, (bipGraphOfEdges E).card_neighborFinset_eq_degree] at hle
      omega
    have hcard_sdiff : (Kbad \ lfK0 K E).card = 2 * Ibad.card := by
      rw [hKbad_sdiff, Finset.card_biUnion hdisj_bi]
      calc ∑ w ∈ Ibad, ((bipGraphOfEdges E).neighborFinset w).card
          = ∑ _w ∈ Ibad, 2 := Finset.sum_congr rfl (fun w hw => by
              rw [(bipGraphOfEdges E).card_neighborFinset_eq_degree]
              exact (Finset.mem_filter.mp hw).2.1.2.1)
        _ = 2 * Ibad.card := by simp [Nat.mul_comm]
    have hsdiff := Finset.card_sdiff_of_subset hK0_sub_Kbad
    have hle := Finset.card_le_card hK0_sub_Kbad
    omega
  let Kbad_proj : Finset α := K.filter (fun x => some x ∈ Kbad)
  let Ibad_proj : Finset α := I.filter (fun u => some u ∈ Ibad)
  have hKbad_proj_card : Kbad_proj.card = Kbad.card := by
    refine Finset.card_bij (fun x _ => some x)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Option.some.inj h)
      (fun z hz => ?_)
    cases z with
    | none => exact (hnone_not_Kbad hz).elim
    | some a =>
      have haK : a ∈ K := by
        have h1 := (Finset.mem_filter.mp hz).1
        rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact (Option.some_ne_none a h2).elim
        · obtain ⟨b, hbK, hba⟩ := Finset.mem_image.mp h2
          exact Option.some.inj hba ▸ hbK
      exact ⟨a, Finset.mem_filter.mpr ⟨haK, hz⟩, rfl⟩
  have hIbad_proj_card : Ibad_proj.card = Ibad.card := by
    refine Finset.card_bij (fun u _ => some u)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Option.some.inj h)
      (fun z hz => ?_)
    obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    exact ⟨u, Finset.mem_filter.mpr ⟨huI, hz⟩, rfl⟩
  have hIbad_pos : 0 < Ibad_proj.card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Kbad_proj.card)
    have hxK : x ∈ K := (Finset.mem_filter.mp hx).1
    have hxKbad : some x ∈ Kbad := (Finset.mem_filter.mp hx).2
    obtain ⟨_, u, huI, hux⟩ := mem_splitNbhdK.mp (hNKI.symm ▸ hxK)
    have hbip := splitBipGraph_adj_some_some hxK huI hux.symm
    have hch := hclaim2 (some x) hxKbad (some u) (Finset.mem_image_of_mem some huI) hbip
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huI,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem some huI, hch, some x, hxKbad, hbip⟩⟩⟩
  let W := I \ Ibad_proj
  have hWI : W ⊆ I := Finset.sdiff_subset
  have hWcard : W.card = I.card - Ibad_proj.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ I)
  have hWlt : W.card < I.card := by
    have hle : Ibad_proj.card ≤ I.card := Finset.card_le_card (Finset.filter_subset _ I)
    omega
  have hdisj_NW : Disjoint Kbad_proj (splitNbhdK G K W) := by
    rw [Finset.disjoint_left]
    intro x hxKbad hxN
    obtain ⟨hxK, u, huW, hux⟩ := mem_splitNbhdK.mp hxN
    have huI : u ∈ I := (Finset.mem_sdiff.mp huW).1
    have huNbad : u ∉ Ibad_proj := (Finset.mem_sdiff.mp huW).2
    have hbip := splitBipGraph_adj_some_some hxK huI hux.symm
    have hxKbad' : some x ∈ Kbad := (Finset.mem_filter.mp hxKbad).2
    have hch := hclaim2 (some x) hxKbad' (some u) (Finset.mem_image_of_mem some huI) hbip
    exact huNbad (Finset.mem_filter.mpr ⟨huI,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem some huI, hch, some x, hxKbad', hbip⟩⟩)
  have hKbad_le_rem : Kbad_proj.card ≤ K.card - (splitNbhdK G K W).card := by
    have hsub : Kbad_proj ∪ splitNbhdK G K W ⊆ K :=
      Finset.union_subset (Finset.filter_subset _ K) (splitNbhdK_subset G K W)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_NW] at hle
    omega
  have h2H := h2Hall W hWI hWlt
  have hIbad_le : Ibad_proj.card ≤ I.card := Finset.card_le_card (Finset.filter_subset _ I)
  omega

/-! ### Section 4: The Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`) -/

/-- **Single-Vertex Low-Degree Bound**: In any maximum bipartite linear forest `E` with
`lfK0 K E = ∅`, any `v ∈ Iopt` with `deg_E(v) ≤ 1` has at most ONE `B(G⁺)`-neighbor outside
`lfAF K E` (namely the other endpoint of `v`'s path component). -/
private lemma split_lf_at_most_one_K1_nbhd
    {G : SimpleGraph α} {K I : Finset α}
    {E : Finset (Sym2 (Option α))} (hV : IsValidLF G K I E)
    (hmax : ∀ E', IsValidLF G K I E' → E'.card ≤ E.card)
    (hK0 : open scoped Classical in lfK0 K E = ∅)
    {v : Option α}
    (hvdeg : open scoped Classical in (bipGraphOfEdges E).degree v ≤ 1) :
    open scoped Classical in
    (((splitKplus K) \ lfAF K E).filter (fun x => (splitBipGraph G K I).Adj v x)).card ≤ 1 := by
  classical
  obtain ⟨L, hLne, hLhead, hLnd, hLch, hLmem, _, _⟩ :=
    linearForest_component_path_from_endpoint (bipGraphOfEdges E) hV.2.1 hV.2.2 hvdeg
  have hsub : ((splitKplus K) \ lfAF K E).filter (fun x => (splitBipGraph G K I).Adj v x) ⊆
      {L.getLast hLne} := by
    intro x hx
    have hxK : x ∈ splitKplus K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    have hxNA : x ∉ lfAF K E := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hvxbip : (splitBipGraph G K I).Adj v x := (Finset.mem_filter.mp hx).2
    have hdx1 : (bipGraphOfEdges E).degree x = 1 := by
      have h0 : (bipGraphOfEdges E).degree x ≠ 0 := fun h => by
        have hm : x ∈ lfK0 K E := Finset.mem_filter.mpr ⟨hxK, h⟩
        rw [hK0] at hm; simp at hm
      have h2 : (bipGraphOfEdges E).degree x ≠ 2 := fun h => hxNA (Finset.mem_filter.mpr ⟨hxK, h⟩)
      have hle2 := hV.2.2 x
      omega
    have hreach : (bipGraphOfEdges E).Reachable v x := by
      by_contra hnr
      have hnot_vx : s(v, x) ∉ E := fun h =>
        hnr (SimpleGraph.Adj.reachable ((bipGraphOfEdges_adj_iff hV.1).mpr h))
      obtain ⟨hV', hcard'⟩ := isValidLF_insert_bridge hV hvxbip hnot_vx hvdeg (by omega) hnr
      have := hmax _ hV'
      omega
    have hxL : x ∈ L := (hLmem x).mpr hreach
    obtain ⟨idx, hidx, hxeq⟩ := List.mem_iff_getElem.mp hxL
    have hx_ne_v : x ≠ v := hvxbip.ne.symm
    have hidx_ne0 : idx ≠ 0 := by
      intro h0; subst h0
      have : L[0] = v := by rw [← List.head_eq_getElem_zero hLne, hLhead]
      exact hx_ne_v (hxeq.symm.trans this)
    have hidx_last : idx + 1 = L.length := by
      by_contra hlt
      have h1 : (bipGraphOfEdges E).Adj L[idx - 1] L[idx] := by
        have := List.isChain_iff_getElem.mp hLch (idx - 1) (by omega)
        simpa [show idx - 1 + 1 = idx by omega] using this
      have h2 : (bipGraphOfEdges E).Adj L[idx] L[idx + 1] := List.isChain_iff_getElem.mp hLch idx (by omega)
      have hne12 : L[idx - 1] ≠ L[idx + 1] := fun h => by
        have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      have hsub2 : ({L[idx - 1], L[idx + 1]} : Finset (Option α)) ⊆ (bipGraphOfEdges E).neighborFinset x := by
        intro z hz; rw [SimpleGraph.mem_neighborFinset, ← hxeq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1.symm
        · exact h2
      have hle2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne12, (bipGraphOfEdges E).card_neighborFinset_eq_degree] at hle2
      omega
    rw [Finset.mem_singleton, List.getLast_eq_getElem, ← hxeq]
    congr 1; omega
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **HEADLINE STAGE 1 THEOREM (Linear-Forest 1-Swap Theorem for All `κ ≥ 1`)**:
In any non-traceable split graph `G = (K, I)` with `splitNbhdK G K I = K`, `∀ u ∈ I, k ≤ d_K(u)`,
and 2-Hall reduction, there exist `A_K ⊆ K` and `W ⊆ I` (`|W| = k`) such that:
1. `K.card + k + 2 ≤ 2 * I.card`, AND
2. Either:
   - **Case I (`none ∉ A_F`)**: `k ≤ A_K.card`, `A_K.card + K.card + 2 ≤ 2 * I.card`, and
     every `v ∈ W` has `0` neighbors in `K \ A_K`; OR
   - **Case II (`none ∈ A_F`)**: `k - 1 ≤ A_K.card`, `A_K.card + K.card + 3 ≤ 2 * I.card`, and
     every `v ∈ W` has `≤ 1` neighbor in `K \ A_K`. -/
theorem split_linearForest_oneSwap [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ}
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    (hNKI : splitNbhdK G K I = K)
    (h2Hall : ∀ W ⊆ I, W.card < I.card →
      K.card - (splitNbhdK G K W).card + 1 ≤ 2 * (I.card - W.card))
    (hnoham : ¬HasHamiltonianPath G) :
    open scoped Classical in
    ∃ A_K ⊆ K, ∃ W ⊆ I, W.card = k ∧
      K.card + k + 2 ≤ 2 * I.card ∧
      ((k ≤ A_K.card ∧ A_K.card + K.card + 2 ≤ 2 * I.card ∧
          ∀ v ∈ W, ((K \ A_K).filter (G.Adj v)).card = 0) ∨
       (k - 1 ≤ A_K.card ∧ A_K.card + K.card + 3 ≤ 2 * I.card ∧
          ∀ v ∈ W, ((K \ A_K).filter (G.Adj v)).card ≤ 1)) := by
  classical
  let AllLF : Finset (Finset (Sym2 (Option α))) :=
    (splitBipGraph G K I).edgeFinset.powerset.filter (IsValidLF G K I)
  have hemp_sub : (∅ : Finset (Sym2 (Option α))) ⊆ (splitBipGraph G K I).edgeFinset :=
    Finset.empty_subset _
  have hemp_valid : IsValidLF G K I ∅ := by
    refine ⟨hemp_sub, ?_, fun v => ?_⟩
    · intro x c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | @cons _ y _ hxy _ =>
        exact (Finset.notMem_empty _ ((bipGraphOfEdges_adj_iff hemp_sub).mp hxy))
    · have hemp : (bipGraphOfEdges (∅ : Finset (Sym2 (Option α)))).neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        exact Finset.notMem_empty _ ((bipGraphOfEdges_adj_iff hemp_sub).mp
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hy))
      rw [← (bipGraphOfEdges _).card_neighborFinset_eq_degree, hemp]; simp
  have hAll_ne : AllLF.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hemp_sub, hemp_valid⟩⟩
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image AllLF Finset.card hAll_ne
  let MaxLF := AllLF.filter (fun E => E.card = E₀.card)
  have hMax_ne : MaxLF.Nonempty := ⟨E₀, Finset.mem_filter.mpr ⟨hE₀_mem, rfl⟩⟩
  obtain ⟨E, hE_mem, hE_minK0⟩ := Finset.exists_min_image MaxLF (fun E => (lfK0 K E).card) hMax_ne
  have hV : IsValidLF G K I E := (Finset.mem_filter.mp (Finset.mem_filter.mp hE_mem).1).2
  have hEcard_eq : E.card = E₀.card := (Finset.mem_filter.mp hE_mem).2
  have hmax : ∀ E', IsValidLF G K I E' → E'.card ≤ E.card := by
    intro E' hV'
    have hm : E' ∈ AllLF := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV'.1, hV'⟩
    rw [hEcard_eq]; exact hE₀_max E' hm
  have hminK0 : ∀ E', IsValidLF G K I E' → E'.card = E.card → (lfK0 K E).card ≤ (lfK0 K E').card := by
    intro E' hV' hce
    have hm : E' ∈ MaxLF := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV'.1, hV'⟩, hce.trans hEcard_eq⟩
    exact hE_minK0 E' hm
  have hK0 : lfK0 K E = ∅ := split_linearForest_K0_empty hS hNKI h2Hall hnoham hV hmax hminK0
  have hdisj := splitKplus_disjoint_splitIopt hS
  have hex_u0 : ∃ u₀ ∈ I, (bipGraphOfEdges E).degree (some u₀) ≤ 1 := by
    by_contra hall
    push Not at hall
    refine hnoham (split_hasHamiltonianPath_of_deg_two_on_I hS (bipGraphOfEdges_le hV.1)
      hV.2.1 hV.2.2 (fun v hv => ?_))
    obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hall u huI
    have h2 := hV.2.2 (some u)
    omega
  obtain ⟨u₀, hu₀I, hu₀deg⟩ := hex_u0
  have hu₀opt : some u₀ ∈ splitIopt I := Finset.mem_image_of_mem some hu₀I
  have hAF_ub : (lfAF K E).card + K.card + 2 ≤ 2 * I.card := by
    obtain ⟨hsumK, hsumI⟩ := bipGraphOfEdges_card_eq_sum_Kplus hS hV.1
    have hE_le : E.card ≤ 2 * I.card - 1 := by
      have h1 : ∑ u ∈ splitIopt I, (bipGraphOfEdges E).degree u ≤ 2 * I.card - 1 := by
        rw [← Finset.add_sum_erase (splitIopt I) _ hu₀opt]
        have hrest : ∑ u ∈ (splitIopt I).erase (some u₀), (bipGraphOfEdges E).degree u ≤ 2 * (I.card - 1) := by
          calc ∑ u ∈ (splitIopt I).erase (some u₀), (bipGraphOfEdges E).degree u
              ≤ ∑ _u ∈ (splitIopt I).erase (some u₀), 2 :=
                Finset.sum_le_sum (fun u _ => hV.2.2 u)
            _ = ((splitIopt I).erase (some u₀)).card * 2 := by simp
            _ = 2 * (I.card - 1) := by
                rw [Finset.card_erase_of_mem hu₀opt, splitIopt_card, Nat.mul_comm]
        have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨u₀, hu₀I⟩
        omega
      omega
    have hKpart : lfAF K E ∪ lfK1 K E = splitKplus K := by
      ext x
      simp only [Finset.mem_union, lfAF, lfK1, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have h0 : (bipGraphOfEdges E).degree x ≠ 0 := fun h => by
          have hm : x ∈ lfK0 K E := Finset.mem_filter.mpr ⟨hx, h⟩
          rw [hK0] at hm; simp at hm
        have hle2 := hV.2.2 x
        by_cases h2 : (bipGraphOfEdges E).degree x = 2
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hKdisj : Disjoint (lfAF K E) (lfK1 K E) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have d1 : (bipGraphOfEdges E).degree x = 2 := (Finset.mem_filter.mp h1).2
      have d2 : (bipGraphOfEdges E).degree x = 1 := (Finset.mem_filter.mp h2).2
      omega
    have hcard_sum : (lfAF K E).card + (lfK1 K E).card = K.card + 1 := by
      rw [← Finset.card_union_of_disjoint hKdisj, hKpart, splitKplus_card]
    have hdeg_sum : E.card = 2 * (lfAF K E).card + (lfK1 K E).card := by
      rw [hsumK, ← hKpart, Finset.sum_union hKdisj]
      have s2 : ∑ x ∈ lfAF K E, (bipGraphOfEdges E).degree x = 2 * (lfAF K E).card := by
        calc ∑ x ∈ lfAF K E, (bipGraphOfEdges E).degree x = ∑ _x ∈ lfAF K E, 2 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = 2 * (lfAF K E).card := by simp [Nat.mul_comm]
      have s1 : ∑ x ∈ lfK1 K E, (bipGraphOfEdges E).degree x = (lfK1 K E).card := by
        calc ∑ x ∈ lfK1 K E, (bipGraphOfEdges E).degree x = ∑ _x ∈ lfK1 K E, 1 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = (lfK1 K E).card := by simp
      omega
    omega
  let N₀ : Finset (Option α) := (lfAF K E).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x)
  have hN₀_ge : k ≤ N₀.card := by
    have htot_ge : k + 1 ≤ ((splitKplus K).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x)).card := by
      let S_u0 : Finset (Option α) := insert none ((K.filter (G.Adj u₀)).image some)
      have hsub : S_u0 ⊆ (splitKplus K).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self none _, (splitBipGraph_adj_none_some hu₀I).symm⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_filter.mp hx).1),
             (splitBipGraph_adj_some_some (Finset.mem_filter.mp hx).1 hu₀I (Finset.mem_filter.mp hx).2.symm).symm⟩
      have hScard : S_u0.card = (K.filter (G.Adj u₀)).card + 1 := by
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (Option.some_injective α)]
      have h1 := hdegI u₀ hu₀I
      have h2 := Finset.card_le_card hsub
      omega
    have hrem_le : (((splitKplus K) \ lfAF K E).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x)).card ≤ 1 :=
      split_lf_at_most_one_K1_nbhd hV hmax hK0 hu₀deg
    have hsplit : (splitKplus K).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x) =
        N₀ ∪ ((splitKplus K) \ lfAF K E).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x) := by
      ext x
      simp only [N₀, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxK, hadj⟩
        by_cases hxA : x ∈ lfAF K E
        · exact Or.inl ⟨hxA, hadj⟩
        · exact Or.inr ⟨⟨hxK, hxA⟩, hadj⟩
      · rintro (⟨hxA, hadj⟩ | ⟨⟨hxK, _⟩, hadj⟩)
        · exact ⟨(Finset.mem_filter.mp hxA).1, hadj⟩
        · exact ⟨hxK, hadj⟩
    have hle_u := Finset.card_union_le N₀
      (((splitKplus K) \ lfAF K E).filter (fun x => (splitBipGraph G K I).Adj (some u₀) x))
    rw [← hsplit] at hle_u
    omega
  have hK_k_le_2I : K.card + k + 2 ≤ 2 * I.card := by
    have hle : N₀.card ≤ (lfAF K E).card := Finset.card_filter_le _ _
    omega
  obtain ⟨L₀, hL₀ne, hL₀head, hL₀nd, hL₀ch, hL₀mem, hL₀nc, _⟩ :=
    linearForest_component_path_from_endpoint (bipGraphOfEdges E) hV.2.1 hV.2.2 hu₀deg
  have hex_comp : ∀ c : (bipGraphOfEdges E).ConnectedComponent,
      ∃ L : List (Option α), ∃ hne : L ≠ [],
        L.Nodup ∧ L.IsChain (bipGraphOfEdges E).Adj ∧
        (∀ z, z ∈ L ↔ (bipGraphOfEdges E).connectedComponentMk z = c) ∧
        (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
          (bipGraphOfEdges E).Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i) ∧
        (c = (bipGraphOfEdges E).connectedComponentMk (some u₀) → L.head hne = some u₀) := by
    intro c
    by_cases hc0 : c = (bipGraphOfEdges E).connectedComponentMk (some u₀)
    · subst hc0
      refine ⟨L₀, hL₀ne, hL₀nd, hL₀ch, fun z => ?_, hL₀nc, fun _ => hL₀head⟩
      rw [hL₀mem z, SimpleGraph.ConnectedComponent.eq]
      exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
    · obtain ⟨v, hv⟩ := Quot.exists_rep c
      have hceq : c = (bipGraphOfEdges E).connectedComponentMk v := hv.symm
      subst hceq
      obtain ⟨L, hne, hnd, hch, hmem, hnc, _, _⟩ :=
        linearForest_component_path (bipGraphOfEdges E) hV.2.1 hV.2.2 v
      refine ⟨L, hne, hnd, hch, fun z => ?_, hnc, fun h => (hc0 h).elim⟩
      rw [hmem z, SimpleGraph.ConnectedComponent.eq]
      exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
  choose compPath compNe compNd compCh compMem compNc compHead0 using hex_comp
  have hpred_spec : ∀ x ∈ N₀,
      ∃ idx : ℕ, ∃ hidx : idx < (compPath ((bipGraphOfEdges E).connectedComponentMk x)).length,
        0 < idx ∧ (compPath ((bipGraphOfEdges E).connectedComponentMk x))[idx] = x ∧
        (compPath ((bipGraphOfEdges E).connectedComponentMk x))[idx - 1]'(by omega) ∈ splitIopt I ∧
        (bipGraphOfEdges E).Adj x ((compPath ((bipGraphOfEdges E).connectedComponentMk x))[idx - 1]'(by omega)) := by
    intro x hx
    set c := (bipGraphOfEdges E).connectedComponentMk x
    set L := compPath c
    have hxL : x ∈ L := (compMem c x).mpr rfl
    obtain ⟨idx, hidx, hxeq⟩ := List.mem_iff_getElem.mp hxL
    have hdx2 : (bipGraphOfEdges E).degree x = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      subst hi0
      have hdeg0 : (bipGraphOfEdges E).degree x ≤ 1 := by
        rw [← (bipGraphOfEdges E).card_neighborFinset_eq_degree]
        by_cases hlen1 : L.length = 1
        · have hemp : (bipGraphOfEdges E).neighborFinset x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            have hyL : y ∈ L := (compMem c y).mpr (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable hadj.symm))
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
            have hadj0 : (bipGraphOfEdges E).Adj L[0] L[j] := hxeq.symm ▸ hadj
            have := (compNc c 0 j hidx hj).mp hadj0
            omega
          simp [hemp]
        · have hsub : (bipGraphOfEdges E).neighborFinset x ⊆ {L[1]'(by omega)} := by
            intro y hy
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
            have hyL : y ∈ L := (compMem c y).mpr (SimpleGraph.ConnectedComponent.eq.mpr
              (SimpleGraph.Adj.reachable hadj.symm))
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyL
            have hadj0 : (bipGraphOfEdges E).Adj L[0] L[j] := hxeq.symm ▸ hadj
            have hstep := (compNc c 0 j hidx hj).mp hadj0
            have hj1 : j = 1 := by omega
            subst hj1; exact Finset.mem_singleton_self _
          exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    have hLlen : L.length = (compPath c).length := rfl
    have hadj_prev_idx : (bipGraphOfEdges E).Adj L[idx] (L[idx - 1]'(by omega)) :=
      (compNc c idx (idx - 1) hidx (by omega)).mpr (Or.inr (by omega))
    have hadj_prev : (bipGraphOfEdges E).Adj x (L[idx - 1]'(by omega)) :=
      Eq.mp (congrArg (fun a => (bipGraphOfEdges E).Adj a (L[idx - 1]'(by omega))) hxeq) hadj_prev_idx
    have hxK : x ∈ splitKplus K := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hprevI : L[idx - 1]'(by omega) ∈ splitIopt I := by
      rcases (bipGraphOfEdges_le hV.1 hadj_prev).2 with ⟨_, hI⟩ | ⟨hxI, _⟩
      · exact hI
      · exact (Finset.disjoint_left.mp hdisj hxK hxI).elim
    exact ⟨idx, hidx, hidx_pos, hxeq, hprevI, hadj_prev⟩
  let predOpt : Option α → Option α := fun x =>
    if hx : x ∈ N₀ then
      (compPath ((bipGraphOfEdges E).connectedComponentMk x))[(hpred_spec x hx).choose - 1]'(by
        have := (hpred_spec x hx).choose_spec.choose; omega)
    else some u₀
  have hpred_inj : Set.InjOn predOpt (N₀ : Set (Option α)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ N₀ := hx₁
    have hx₂' : x₂ ∈ N₀ := hx₂
    simp only [predOpt, hx₁', hx₂', ↓reduceDIte] at heq
    have hs₁ := (hpred_spec x₁ hx₁').choose_spec
    have hs₂ := (hpred_spec x₂ hx₂').choose_spec
    have hi₁_lt : (hpred_spec x₁ hx₁').choose < (compPath ((bipGraphOfEdges E).connectedComponentMk x₁)).length :=
      hs₁.choose
    have hi₂_lt : (hpred_spec x₂ hx₂').choose < (compPath ((bipGraphOfEdges E).connectedComponentMk x₂)).length :=
      hs₂.choose
    have hc_eq : (bipGraphOfEdges E).connectedComponentMk x₁ = (bipGraphOfEdges E).connectedComponentMk x₂ := by
      have hm1 : (compPath ((bipGraphOfEdges E).connectedComponentMk x₁))[(hpred_spec x₁ hx₁').choose - 1]'(by omega) ∈
          compPath ((bipGraphOfEdges E).connectedComponentMk x₁) := List.getElem_mem _
      have hm2 : (compPath ((bipGraphOfEdges E).connectedComponentMk x₂))[(hpred_spec x₂ hx₂').choose - 1]'(by omega) ∈
          compPath ((bipGraphOfEdges E).connectedComponentMk x₂) := List.getElem_mem _
      rw [← (compMem _ _).mp hm1, heq, (compMem _ _).mp hm2]
    have haux : ∀ (c₁ c₂ : (bipGraphOfEdges E).ConnectedComponent) (hc : c₁ = c₂)
        (j₁ j₂ : ℕ) (hj₁ : j₁ < (compPath c₁).length) (hj₂ : j₂ < (compPath c₂).length),
        0 < j₁ → 0 < j₂ →
        (compPath c₁)[j₁ - 1]'(by omega) = (compPath c₂)[j₂ - 1]'(by omega) →
        (compPath c₁)[j₁] = (compPath c₂)[j₂] := by
      rintro c₁ _ rfl j₁ j₂ hj₁ hj₂ hp₁ hp₂ heq'
      have hsub := (List.Nodup.getElem_inj_iff (compNd c₁)).mp heq'
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; rfl
    have hval_eq := haux _ _ hc_eq _ _ hi₁_lt hi₂_lt hs₁.choose_spec.1 hs₂.choose_spec.1 heq
    rw [hs₁.choose_spec.2.1, hs₂.choose_spec.2.1] at hval_eq
    exact hval_eq
  have hpred_low : ∀ x ∈ N₀,
      predOpt x ∈ splitIopt I ∧
      (((splitKplus K) \ lfAF K E).filter (fun z => (splitBipGraph G K I).Adj (predOpt x) z)).card ≤ 1 := by
    intro x hx
    simp only [predOpt, hx, ↓reduceDIte]
    set c := (bipGraphOfEdges E).connectedComponentMk x
    set L := compPath c
    set idx := (hpred_spec x hx).choose
    have hs := (hpred_spec x hx).choose_spec
    have hidx : idx < L.length := hs.choose
    have hidx_pos : 0 < idx := hs.choose_spec.1
    have hxeq : L[idx] = x := hs.choose_spec.2.1
    have hLpos : 0 < L.length := List.length_pos_of_ne_nil (compNe c)
    set v := L[idx - 1]'(by omega)
    have hvI : v ∈ splitIopt I := hs.choose_spec.2.2.1
    have hxvF : (bipGraphOfEdges E).Adj x v := hs.choose_spec.2.2.2
    refine ⟨hvI, ?_⟩
    by_cases hvu0 : v = some u₀
    · rw [hvu0]; exact split_lf_at_most_one_K1_nbhd hV hmax hK0 hu₀deg
    · have hxu0_bip : (splitBipGraph G K I).Adj x (some u₀) :=
        (Finset.mem_filter.mp hx).2.symm
      have hnot_xu0 : s(x, some u₀) ∉ E := by
        intro hmem
        have hadj_u0 : (bipGraphOfEdges E).Adj x (some u₀) := (bipGraphOfEdges_adj_iff hV.1).mpr hmem
        have hc0 : c = (bipGraphOfEdges E).connectedComponentMk (some u₀) :=
          SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj_u0)
        have hL0 : L[0]'hLpos = some u₀ := by
          rw [← List.head_eq_getElem_zero (compNe c)]
          exact compHead0 c hc0
        have hadj_idx0 : (bipGraphOfEdges E).Adj L[idx] (L[0]'hLpos) := by
          rw [hxeq, hL0]; exact hadj_u0
        have hstep := (compNc c idx 0 hidx hLpos).mp hadj_idx0
        have hidx1 : idx = 1 := by omega
        apply hvu0
        have hsub0 : idx - 1 = 0 := by omega
        have hv0 : v = L[0]'hLpos := by dsimp [v]; congr 1
        rw [hv0, hL0]
      obtain ⟨hE'sub, hcard', hdx', hdv', hdu0', hother'⟩ :=
        bipGraphOfEdges_swap_degree hV.1 ((bipGraphOfEdges_adj_iff hV.1).mp hxvF)
          hxu0_bip hnot_xu0 hvu0
      set E' := insert s(x, some u₀) (E.erase s(x, v))
      change (bipGraphOfEdges E').degree x = (bipGraphOfEdges E).degree x at hdx'
      change (bipGraphOfEdges E').degree v + 1 = (bipGraphOfEdges E).degree v at hdv'
      change (bipGraphOfEdges E').degree (some u₀) = (bipGraphOfEdges E).degree (some u₀) + 1 at hdu0'
      have hacyc_er : (bipGraphOfEdges (E.erase s(x, v))).IsAcyclic := by
        refine isAcyclic_of_le (fun a b hab => ?_) hV.2.1
        exact (bipGraphOfEdges_adj_iff hV.1).mpr
          (Finset.mem_of_mem_erase ((bipGraphOfEdges_adj_iff
            (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mp hab))
      have hnr : ¬(bipGraphOfEdges (E.erase s(x, v))).Reachable x (some u₀) := by
        by_cases hc0 : c = (bipGraphOfEdges E).connectedComponentMk (some u₀)
        · have hL0 : L[0]'hLpos = some u₀ := by
            rw [← List.head_eq_getElem_zero (compNe c)]
            exact compHead0 c hc0
          intro hreach
          have hmemL : ∀ z, z ∈ L ↔ ∀ y ∈ L, (bipGraphOfEdges E).Reachable y z := by
            intro z
            constructor
            · intro hz y hy
              exact SimpleGraph.ConnectedComponent.exact
                (((compMem c y).mp hy).trans ((compMem c z).mp hz).symm)
            · intro hall
              have h1 := hall x ((compMem c x).mpr rfl)
              exact (compMem c z).mpr (SimpleGraph.ConnectedComponent.eq.mpr h1.symm)
          have hidx_step : idx - 1 + 1 = idx := by omega
          have hLstep : L[idx - 1 + 1]'(by omega) = x := by
            have h1 : L[idx - 1 + 1]'(by omega) = L[idx] := by congr 1
            exact h1.trans hxeq
          have hF' : ∀ a b, (bipGraphOfEdges (E.erase s(x, v))).Adj a b →
              (bipGraphOfEdges E).Adj a b ∧
                s(a, b) ≠ s(L[idx - 1]'(by omega), L[idx - 1 + 1]'(by omega)) := by
            intro a b hab
            have hm := (bipGraphOfEdges_adj_iff
              (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mp hab
            have hne := (Finset.mem_erase.mp hm).1
            refine ⟨(bipGraphOfEdges_adj_iff hV.1).mpr (Finset.mem_of_mem_erase hm), fun heq => ?_⟩
            apply hne
            rw [heq, hLstep, Sym2.eq_swap]
          have hLlen : L.length = (compPath c).length := rfl
          have hsep := not_reachable_after_erase_path_edge (compNd c) hmemL (compNc c)
            (i := idx - 1) (by omega) hF' (a := 0) (Nat.zero_le _)
          apply hsep
          change (bipGraphOfEdges (E.erase s(x, v))).Reachable (L[0]'hLpos) (L[idx - 1 + 1]'(by omega))
          rw [hL0, hLstep]
          exact hreach.symm
        · intro hreach
          have hFreach : (bipGraphOfEdges E).Reachable x (some u₀) := by
            obtain ⟨p⟩ := hreach
            exact ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab =>
              (bipGraphOfEdges_adj_iff hV.1).mpr (Finset.mem_of_mem_erase
                ((bipGraphOfEdges_adj_iff
                  (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mp hab))))⟩
          exact hc0 (SimpleGraph.ConnectedComponent.eq.mpr hFreach)
      have hacyc' : (bipGraphOfEdges E').IsAcyclic := by
        refine isAcyclic_of_add_bridge hacyc_er hnr (fun a b hab hne => ?_)
        have hm := (bipGraphOfEdges_adj_iff hE'sub).mp hab
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact (hne h1).elim
        · exact (bipGraphOfEdges_adj_iff
            (Finset.Subset.trans (Finset.erase_subset _ _) hV.1)).mpr h2
      have hdeg2' : ∀ z, (bipGraphOfEdges E').degree z ≤ 2 := by
        intro z
        by_cases h1 : z = x
        · subst h1; have := hV.2.2 z; omega
        · by_cases h2 : z = v
          · rw [h2]; have := hV.2.2 v; omega
          · by_cases h3 : z = some u₀
            · subst h3; omega
            · rw [(hother' z h1 h2 h3).2]; exact hV.2.2 z
      have hV' : IsValidLF G K I E' := ⟨hE'sub, hacyc', hdeg2'⟩
      have hmax' : ∀ E'', IsValidLF G K I E'' → E''.card ≤ E'.card := fun E'' hV'' =>
        hcard'.symm ▸ hmax E'' hV''
      have hdegK_eq : ∀ z ∈ splitKplus K, (bipGraphOfEdges E').degree z = (bipGraphOfEdges E).degree z := by
        intro z hzK
        by_cases hzx : z = x
        · subst hzx; exact hdx'
        · have hzv : z ≠ v := fun h => Finset.disjoint_left.mp hdisj hzK (h ▸ hvI)
          have hzu0 : z ≠ some u₀ := fun h => Finset.disjoint_left.mp hdisj hzK (h ▸ hu₀opt)
          exact (hother' z hzx hzv hzu0).2
      have hK0' : lfK0 K E' = ∅ := by
        rw [← hK0]
        ext z; simp only [lfK0, Finset.mem_filter]
        exact ⟨fun ⟨hzK, h0⟩ => ⟨hzK, (hdegK_eq z hzK) ▸ h0⟩,
          fun ⟨hzK, h0⟩ => ⟨hzK, (hdegK_eq z hzK).symm ▸ h0⟩⟩
      have hAF' : lfAF K E' = lfAF K E := by
        ext z; simp only [lfAF, Finset.mem_filter]
        exact ⟨fun ⟨hzK, h2⟩ => ⟨hzK, (hdegK_eq z hzK) ▸ h2⟩,
          fun ⟨hzK, h2⟩ => ⟨hzK, (hdegK_eq z hzK).symm ▸ h2⟩⟩
      have hdv1' : (bipGraphOfEdges E').degree v ≤ 1 := by have := hV.2.2 v; omega
      have hres := split_lf_at_most_one_K1_nbhd hV' hmax' hK0' hdv1'
      rwa [hAF'] at hres
  let W₁ : Finset α := I.filter (fun u => some u ∈ N₀.image predOpt)
  have hW₁_card : W₁.card = N₀.card := by
    have hbij : W₁.card = (N₀.image predOpt).card := by
      refine Finset.card_bij (fun u _ => some u)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Option.some.inj h)
        (fun z hz => ?_)
      obtain ⟨x, hxN₀, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u, huI, hu_eq⟩ := Finset.mem_image.mp (hpred_low x hxN₀).1
      exact ⟨u, Finset.mem_filter.mpr ⟨huI, hu_eq ▸ hz⟩, hu_eq⟩
    rw [hbij, Finset.card_image_of_injOn hpred_inj]
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ W₁.card)
  have hWI : W ⊆ I := Finset.Subset.trans hWsub (Finset.filter_subset _ I)
  have hW_low : ∀ v ∈ W,
      (((splitKplus K) \ lfAF K E).filter (fun z => (splitBipGraph G K I).Adj (some v) z)).card ≤ 1 := by
    intro v hv
    obtain ⟨x, hxN₀, hpx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hWsub hv)).2
    rw [← hpx]
    exact (hpred_low x hxN₀).2
  let A_K : Finset α := K.filter (fun x => some x ∈ lfAF K E)
  have hAK_sub : A_K ⊆ K := Finset.filter_subset _ K
  have hAK_nb : ∀ v ∈ W,
      ((K \ A_K).filter (G.Adj v)).card =
      ((((splitKplus K) \ lfAF K E).erase none).filter
        (fun z => (splitBipGraph G K I).Adj (some v) z)).card := by
    intro v hv
    have hvI : v ∈ I := hWI hv
    refine Finset.card_bij (fun x _ => some x)
      (fun x hx => ?_)
      (fun _ _ _ _ h => Option.some.inj h)
      (fun z hz => ?_)
    · have hxK : x ∈ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
      have hxNA : x ∉ A_K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
      have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Option.some_ne_none x,
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hxK),
          fun h => hxNA (Finset.mem_filter.mpr ⟨hxK, h⟩)⟩⟩,
        (splitBipGraph_adj_some_some hxK hvI hvx.symm).symm⟩
    · have h1 := Finset.mem_filter.mp hz
      have hne : z ≠ none := (Finset.mem_erase.mp h1.1).1
      cases z with
      | none => exact (hne rfl).elim
      | some a =>
        have haKplus := (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1.1).2).1
        have haNA := (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1.1).2).2
        have haK : a ∈ K := by
          rcases Finset.mem_insert.mp haKplus with h | h
          · exact (Option.some_ne_none a h).elim
          · obtain ⟨b, hbK, hba⟩ := Finset.mem_image.mp h
            exact Option.some.inj hba ▸ hbK
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haK,
          fun h => haNA (Finset.mem_filter.mp h).2⟩, h1.2.1⟩, rfl⟩
  refine ⟨A_K, hAK_sub, W, hWI, hWcard, hK_k_le_2I, ?_⟩
  by_cases hnoneA : none ∈ lfAF K E
  · have hAK_card : A_K.card + 1 = (lfAF K E).card := by
      have hbij : A_K.card = ((lfAF K E).erase none).card := by
        refine Finset.card_bij (fun x _ => some x)
          (fun x hx => Finset.mem_erase.mpr ⟨Option.some_ne_none x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => Option.some.inj h)
          (fun z hz => ?_)
        have hne : z ≠ none := (Finset.mem_erase.mp hz).1
        have hzA := (Finset.mem_erase.mp hz).2
        cases z with
        | none => exact (hne rfl).elim
        | some a =>
          have haK : a ∈ K := by
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp hzA).1 with h | h
            · exact (Option.some_ne_none a h).elim
            · obtain ⟨b, hbK, hba⟩ := Finset.mem_image.mp h
              exact Option.some.inj hba ▸ hbK
          exact ⟨a, Finset.mem_filter.mpr ⟨haK, hzA⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hnoneA]
      have : 1 ≤ (lfAF K E).card := Finset.card_pos.mpr ⟨none, hnoneA⟩
      omega
    have hN₀_le : N₀.card ≤ (lfAF K E).card := Finset.card_filter_le _ _
    refine Or.inr ⟨by omega, by omega, fun v hv => ?_⟩
    rw [hAK_nb v hv]
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
      (hW_low v hv)
  · have hAK_card : A_K.card = (lfAF K E).card := by
      refine Finset.card_bij (fun x _ => some x)
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Option.some.inj h)
        (fun z hz => ?_)
      cases z with
      | none => exact (hnoneA hz).elim
      | some a =>
        have haK : a ∈ K := by
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with h | h
          · exact (Option.some_ne_none a h).elim
          · obtain ⟨b, hbK, hba⟩ := Finset.mem_image.mp h
            exact Option.some.inj hba ▸ hbK
        exact ⟨a, Finset.mem_filter.mpr ⟨haK, hz⟩, rfl⟩
    have hN₀_le : N₀.card ≤ (lfAF K E).card := Finset.card_filter_le _ _
    refine Or.inl ⟨by omega, by omega, fun v hv => ?_⟩
    rw [hAK_nb v hv]
    have hnone_in : none ∈ ((splitKplus K) \ lfAF K E).filter
        (fun z => (splitBipGraph G K I).Adj (some v) z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self none _, hnoneA⟩,
        (splitBipGraph_adj_none_some (hWI hv)).symm⟩
    have hEq : ((((splitKplus K) \ lfAF K E).erase none).filter
        (fun z => (splitBipGraph G K I).Adj (some v) z)) =
        (((splitKplus K) \ lfAF K E).filter
          (fun z => (splitBipGraph G K I).Adj (some v) z)).erase none := by
      ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hEq, Finset.card_erase_of_mem hnone_in]
    have := hW_low v hv
    omega

end SplitBipLinearForest

end WOW199
