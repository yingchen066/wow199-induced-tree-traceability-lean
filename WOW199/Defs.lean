/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions and Shared Combinatorial Infrastructure for WOWII Conjecture 199

Defines `vertexConnectivity`, `largestInducedTreeSize`, `IsClawFree`, `IsP5Free`,
`HasHamiltonianPath`, together with reusable lemmas on:
- vertex connectivity,
- induced trees (insertion, stars, double-stars, `P₅`, `K_{1,4}`, `fork`, heredity under `induce`),
- list-based Hamiltonian path construction (`hasHamiltonianPath_of_chain`, `walk_of_chain`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Core Definitions (verbatim from `google-deepmind/formal-conjectures`) -/

/-- The vertex connectivity of a finite graph. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- The maximum number of vertices in an induced subtree of `G`. -/
noncomputable def largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree}

/-- `G` is claw-free (`K_{1,3}`-free). -/
def IsClawFree {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ c x y z : α, x ≠ y → x ≠ z → y ≠ z →
    G.Adj c x → G.Adj c y → G.Adj c z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

/-- `G` is `P₅`-free. -/
def IsP5Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ v₀ v₁ v₂ v₃ v₄ : α,
    G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₄ →
    ¬G.Adj v₀ v₂ → ¬G.Adj v₀ v₃ → ¬G.Adj v₀ v₄ →
    ¬G.Adj v₁ v₃ → ¬G.Adj v₁ v₄ → ¬G.Adj v₂ v₄ →
    v₀ = v₂ ∨ v₀ = v₃ ∨ v₀ = v₄ ∨ v₁ = v₃ ∨ v₁ = v₄ ∨ v₂ = v₄

/-- `G` has a Hamiltonian path. -/
def HasHamiltonianPath {α : Type*} [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian

/-! ### Vertex Connectivity Lemmas -/

lemma vertexConnectivity_eq_zero_of_not_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ¬G.Connected) : vertexConnectivity G = 0 := by
  classical
  unfold vertexConnectivity
  split_ifs
  · rfl
  · apply Nat.eq_zero_of_le_zero
    refine Nat.sInf_le ⟨(∅ : Finset V), rfl, Or.inl ?_⟩
    rw [Finset.coe_empty, Set.compl_empty]
    exact mt G.induceUnivIso.connected_iff.mp hG

lemma connected_of_one_le_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : 1 ≤ vertexConnectivity G) : G.Connected := by
  by_contra hnc
  have := vertexConnectivity_eq_zero_of_not_connected G hnc
  omega

lemma connected_induce_compl_of_card_lt_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.card < vertexConnectivity G) :
    (G.induce ((S : Set V)ᶜ)).Connected := by
  classical
  have h1 : ¬ Fintype.card V ≤ 1 := by
    intro hle
    have h0 : vertexConnectivity G = 0 := by simp [vertexConnectivity, hle]
    omega
  by_contra hnc
  have hle : vertexConnectivity G ≤ S.card := by
    unfold vertexConnectivity
    simp only [h1, ↓reduceIte]
    exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩
  omega

lemma vertexConnectivity_le_card_sub_one {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : vertexConnectivity G ≤ Fintype.card V - 1 := by
  classical
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.mpr Fintype.one_lt_card
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let S : Finset V := Finset.univ.erase v
  have hScard : S.card = Fintype.card V - 1 := by simp [S]
  unfold vertexConnectivity
  simp only [h1, ↓reduceIte]
  exact Nat.sInf_le ⟨S, hScard, Or.inr hScard⟩

lemma one_le_vertexConnectivity_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) : 1 ≤ vertexConnectivity G := by
  classical
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.mpr Fintype.one_lt_card
  unfold vertexConnectivity
  simp only [h1, ↓reduceIte]
  have hne : {k | ∃ S : Finset V, S.card = k ∧
      (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨Fintype.card V - 1, Finset.univ.erase v, by simp, Or.inr (by simp)⟩
  obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
  by_contra hlt
  have h0 : S.card = 0 := by omega
  have hSe : S = ∅ := Finset.card_eq_zero.mp h0
  rcases hS with hnc | hcard
  · rw [hSe, Finset.coe_empty, Set.compl_empty] at hnc
    exact hnc (G.induceUnivIso.connected_iff.mpr hG)
  · have := Fintype.one_lt_card (α := V)
    omega

lemma vertexConnectivity_le_of_not_connected_compl {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {S : Finset V}
    (hnc : ¬(G.induce ((S : Set V)ᶜ)).Connected) :
    vertexConnectivity G ≤ S.card := by
  classical
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.mpr Fintype.one_lt_card
  unfold vertexConnectivity
  simp only [h1, ↓reduceIte]
  exact Nat.sInf_le ⟨S, rfl, Or.inl hnc⟩

lemma vertexConnectivity_mono {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hGH : G ≤ H) :
    vertexConnectivity G ≤ vertexConnectivity H := by
  classical
  unfold vertexConnectivity
  split_ifs with h1
  · exact le_rfl
  · have hne : {k | ∃ S : Finset V, S.card = k ∧
        (¬(H.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}.Nonempty := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (not_le.mp h1)
      obtain ⟨v⟩ := (inferInstance : Nonempty V)
      exact ⟨Fintype.card V - 1, Finset.univ.erase v, by simp, Or.inr (by simp)⟩
    obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
    rw [← hScard]
    refine Nat.sInf_le ⟨S, rfl, ?_⟩
    rcases hS with hnc | hcard
    · left
      intro hcG
      exact hnc (hcG.mono (fun _ _ hadj => hGH hadj))
    · exact Or.inr hcard

lemma card_le_vertexConnectivity_of_forall_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ Fintype.card V - 1)
    (hconn : ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected) :
    k ≤ vertexConnectivity G := by
  classical
  have h1 : ¬ Fintype.card V ≤ 1 := not_le.mpr Fintype.one_lt_card
  unfold vertexConnectivity
  simp only [h1, ↓reduceIte]
  have hne : {m | ∃ S : Finset V, S.card = m ∧
      (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨Fintype.card V - 1, Finset.univ.erase v, by simp, Or.inr (by simp)⟩
  obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
  rw [← hScard]
  by_contra hlt
  push Not at hlt
  rcases hS with hnc | hcard
  · exact hnc (hconn S hlt)
  · omega

lemma card_ge_three_of_two_le_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h2 : 2 ≤ vertexConnectivity G) : 3 ≤ Fintype.card V := by
  have h1 : ¬ Fintype.card V ≤ 1 := by
    intro hle
    have : vertexConnectivity G = 0 := by simp [vertexConnectivity, hle]
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (not_le.mp h1)
  have := vertexConnectivity_le_card_sub_one G
  omega

/-! ### Induced Tree Lemmas -/

lemma card_le_largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {s : Finset α}
    (hs : (G.induce (s : Set α)).IsTree) :
    s.card ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨t, rfl, _⟩
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

lemma isTree_induce_singleton {α : Type*} (G : SimpleGraph α) (x : α) :
    (G.induce (({x} : Finset α) : Set α)).IsTree := by
  have : Nonempty ↥(({x} : Finset α) : Set α) := ⟨⟨x, by simp⟩⟩
  have : Subsingleton ↥(({x} : Finset α) : Set α) := ⟨fun a b => by
    apply Subtype.ext
    have ha : (a : α) = x := by simpa using a.property
    have hb : (b : α) = x := by simpa using b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

lemma isTree_induce_insert_of_unique_adj {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {s : Finset α} {z a : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (_hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree := by
  classical
  constructor
  · have : Nonempty ↥((insert z s : Finset α) : Set α) := ⟨⟨z, Finset.mem_insert_self z s⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    have hreach_z : ∀ w (hw : w ∈ ((insert z s : Finset α) : Set α)),
        (G.induce ((insert z s : Finset α) : Set α)).Reachable
          ⟨z, Finset.mem_insert_self z s⟩ ⟨w, hw⟩ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact SimpleGraph.Reachable.refl _
      · have hza' : (G.induce ((insert z s : Finset α) : Set α)).Adj
            ⟨z, Finset.mem_insert_self z s⟩ ⟨a, Finset.mem_insert_of_mem ha⟩ := hza
        obtain ⟨p⟩ := hT.connected ⟨a, ha⟩ ⟨w, hws⟩
        let incl : G.induce (s : Set α) →g G.induce ((insert z s : Finset α) : Set α) :=
          ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun hadj => hadj⟩
        exact hza'.reachable.trans ⟨p.map incl⟩
    exact (hreach_z u hu).symm.trans (hreach_z v hv)
  · intro v c hc
    let e : G.induce ((insert z s : Finset α) : Set α) ↪g G :=
      SimpleGraph.Embedding.induce _
    let q : G.Walk (e v) (e v) := c.map e.toHom
    have hq : q.IsCycle := (Walk.isCycle_map_iff_of_injective e.injective).2 hc
    have hq_mem (w : α) (hw : w ∈ q.support) : w ∈ insert z s := by
      dsimp [q] at hw
      rw [Walk.support_map] at hw
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hw
      exact w'.property
    by_cases hzq : z ∈ q.support
    · let r : G.Walk z z := q.rotate z hzq
      have hr : r.IsCycle := hq.rotate hzq
      have hrsnd : r.snd ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support 1
      have hrpen : r.penultimate ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support (r.length - 1)
      have hadj_snd : G.Adj z r.snd := r.adj_snd hr.not_nil
      have hadj_pen : G.Adj z r.penultimate := (r.adj_penultimate hr.not_nil).symm
      have hsnd : r.snd ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrsnd) with heq | hmem
        · exact (hadj_snd.ne heq.symm).elim
        · exact hmem
      have hpen : r.penultimate ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrpen) with heq | hmem
        · exact (hadj_pen.ne heq.symm).elim
        · exact hmem
      exact hr.snd_ne_penultimate <|
        (huniq hsnd hadj_snd).trans (huniq hpen hadj_pen).symm
    · have hqs : ∀ w ∈ q.support, w ∈ (s : Set α) := by
        intro w hw
        rcases Finset.mem_insert.mp (hq_mem w hw) with heq | hmem
        · subst w; exact (hzq hw).elim
        · simpa using hmem
      let qi := q.induce (s : Set α) hqs
      have hqi : qi.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) (s : Set α)).injective).mp
        rw [show qi.map (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom = q from
          Walk.map_induce q hqs]
        exact hq
      exact hT.isAcyclic qi hqi

/-- An induced star: center `c` plus an independent set `I` of neighbors of `c` induces a tree. -/
lemma isTree_induce_star {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} (c : α) (I : Finset α)
    (hadj : ∀ x ∈ I, G.Adj c x)
    (hind : G.IsIndepSet (I : Set α)) :
    (G.induce ((insert c I : Finset α) : Set α)).IsTree := by
  induction I using Finset.induction_on with
  | empty => simpa using isTree_induce_singleton G c
  | @insert a s has ih =>
    have hc_not_in_s : c ∉ s := fun hcs => (hadj c (Finset.mem_insert_of_mem hcs)).ne rfl
    have ha_ne_c : a ≠ c := (hadj a (Finset.mem_insert_self a s)).ne.symm
    have ha_not_in : a ∉ insert c s := by
      simp [ha_ne_c, has]
    have hT_s : (G.induce ((insert c s : Finset α) : Set α)).IsTree :=
      ih (fun x hx => hadj x (Finset.mem_insert_of_mem hx))
         (hind.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
    have hT_ins := isTree_induce_insert_of_unique_adj hT_s ha_not_in
      (Finset.mem_insert_self c s) (hadj a (Finset.mem_insert_self a s)).symm (by
        intro b hb hab
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · rfl
        · exfalso
          exact hind (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs)
            (fun h => has (h ▸ hbs)) hab)
    rwa [Finset.insert_comm] at hT_ins

/-- Star bound: `I.card + 1 ≤ largestInducedTreeSize G` for any independent set `I ⊆ N(c)`. -/
lemma card_add_one_le_largestInducedTreeSize_of_star {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (c : α) (I : Finset α)
    (hadj : ∀ x ∈ I, G.Adj c x)
    (hind : G.IsIndepSet (I : Set α)) :
    I.card + 1 ≤ largestInducedTreeSize G := by
  have hc : c ∉ I := fun h => (hadj c h).ne rfl
  have hT := isTree_induce_star c I hadj hind
  have hle := card_le_largestInducedTreeSize hT
  rwa [Finset.card_insert_of_notMem hc] at hle

/-- An induced double-star on an edge `x ~ y` with private independent leaves `A` at `x` and
`B` at `y` (no edges inside `A ∪ B`, and `x, y ∉ A ∪ B`) induces a tree. -/
lemma isTree_induce_doubleStar {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {x y : α} (hxy : G.Adj x y)
    (A B : Finset α)
    (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hAx : ∀ a ∈ A, G.Adj x a) (hAy : ∀ a ∈ A, ¬G.Adj y a)
    (hBy : ∀ b ∈ B, G.Adj y b) (hBx : ∀ b ∈ B, ¬G.Adj x b)
    (hind : G.IsIndepSet ((A ∪ B : Finset α) : Set α)) :
    (G.induce ((insert x (insert y (A ∪ B)) : Finset α) : Set α)).IsTree := by
  have hT_xA : (G.induce ((insert x A : Finset α) : Set α)).IsTree :=
    isTree_induce_star x A hAx (hind.mono (by intro u hu; exact Finset.mem_union_left B hu))
  have hy_not_xA : y ∉ insert x A := by simp [hxy.ne.symm, hyA]
  have hT_xyA : (G.induce ((insert y (insert x A) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT_xA hy_not_xA (Finset.mem_insert_self x A) hxy.symm (by
      intro b hb hyb
      rcases Finset.mem_insert.mp hb with rfl | hbA
      · rfl
      · exact (hAy b hbA hyb).elim)
  -- Now attach each b ∈ B one by one to y!
  have haux : ∀ S : Finset α, S ⊆ B →
      (G.induce ((insert x (insert y (A ∪ S)) : Finset α) : Set α)).IsTree := by
    intro S hSB
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty, Finset.insert_comm]
      exact hT_xyA
    | @insert b S' hbS' ih =>
      have hS'B : S' ⊆ B := Finset.Subset.trans (Finset.subset_insert b S') hSB
      have hbB : b ∈ B := hSB (Finset.mem_insert_self b S')
      have hT_prev := ih hS'B
      have hb_not_A : b ∉ A := fun hbA => hBx b hbB (hAx b hbA)
      have hb_not_x : b ≠ x := fun h => hxB (h ▸ hbB)
      have hb_not_y : b ≠ y := fun h => hyB (h ▸ hbB)
      have hb_not : b ∉ insert x (insert y (A ∪ S')) := by
        simp [hb_not_x, hb_not_y, hb_not_A, hbS']
      have hT_ins := isTree_induce_insert_of_unique_adj hT_prev hb_not
        (Finset.mem_insert_of_mem (Finset.mem_insert_self y (A ∪ S'))) (hBy b hbB).symm (by
          intro u hu hbu
          simp only [Finset.mem_insert, Finset.mem_union] at hu
          rcases hu with rfl | rfl | huA | huS'
          · exact (hBx b hbB hbu.symm).elim
          · rfl
          · exfalso
            exact hind (Finset.mem_union_right A hbB) (Finset.mem_union_left B huA)
              (fun h => hb_not_A (h ▸ huA)) hbu
          · exfalso
            exact hind (Finset.mem_union_right A hbB) (Finset.mem_union_right A (hS'B huS'))
              (fun h => hbS' (h ▸ huS')) hbu)
      have heq : insert b (insert x (insert y (A ∪ S'))) =
          insert x (insert y (A ∪ insert b S')) := by
        ext u; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rwa [heq] at hT_ins
  exact haux B Finset.Subset.rfl

/-- Heredity of `largestInducedTreeSize` under taking an induced subgraph. -/
lemma largestInducedTreeSize_induce_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Set α) [Fintype S] :
    largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G := by
  classical
  unfold largestInducedTreeSize
  by_cases hne : {n | ∃ t : Finset S, t.card = n ∧ ((G.induce S).induce (t : Set S)).IsTree}.Nonempty
  · apply csSup_le hne
    rintro n ⟨t, rfl, ht⟩
    let s : Finset α := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : s.card = t.card := Finset.card_map _
    have hT : (G.induce (s : Set α)).IsTree := by
      let iso : ((G.induce S).induce (t : Set S)) ≃g (G.induce (s : Set α)) :=
        { toFun := fun v => ⟨v.1.1, by
            change v.1.1 ∈ (s : Finset α)
            exact Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
          invFun := fun v =>
            let hv : ∃ w ∈ t, w.1 = v.1 := by simpa [s] using v.2
            ⟨hv.choose, hv.choose_spec.1⟩
          left_inv := fun v => by
            apply Subtype.ext
            apply Subtype.ext
            exact (by simp :
              ∃ w ∈ t, w.1 = v.1.1).choose_spec.2
          right_inv := fun v => by
            apply Subtype.ext
            exact (by simpa [s] using v.2 : ∃ w ∈ t, w.1 = v.1).choose_spec.2
          map_rel_iff' := fun {a b} => Iff.rfl }
      exact ⟨iso.connected_iff.mp ht.connected, fun v c hc => by
        have h' : (c.map iso.symm.toHom).IsCycle :=
          (Walk.isCycle_map_iff_of_injective iso.symm.injective).mpr hc
        exact ht.isAcyclic _ h'⟩
    rw [← hcard]
    exact card_le_largestInducedTreeSize hT
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### Explicit 5-Vertex Tree Obstructions (`K_{1,4}`, `P₅`, `fork`) -/

/-- No induced `K_{1,4}` when `largestInducedTreeSize G ≤ 4`. -/
lemma no_k14_of_tree_le_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 4)
    {c a b d e : α}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hcd : G.Adj c d) (hce : G.Adj c e)
    (hnab : ¬G.Adj a b) (hnad : ¬G.Adj a d) (hnae : ¬G.Adj a e)
    (hnbd : ¬G.Adj b d) (hnbe : ¬G.Adj b e) (hnde : ¬G.Adj d e) : False := by
  let I : Finset α := {a, b, d, e}
  have hIcard : I.card = 4 := by
    simp [I, hab, had, hae, hbd, hbe, hde]
  have hle : I.card + 1 ≤ largestInducedTreeSize G :=
    card_add_one_le_largestInducedTreeSize_of_star c I (by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by
      intro x hx y hy hne hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hnab hadj | exact hnab hadj.symm
        | exact hnad hadj | exact hnad hadj.symm
        | exact hnae hadj | exact hnae hadj.symm
        | exact hnbd hadj | exact hnbd hadj.symm
        | exact hnbe hadj | exact hnbe hadj.symm
        | exact hnde hadj | exact hnde hadj.symm)
  omega

/-- An induced `P₅` yields an induced tree of size 5, contradicting `largestInducedTreeSize G ≤ 4`. -/
lemma isP5Free_of_tree_le_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 4) : IsP5Free G := by
  intro v₀ v₁ v₂ v₃ v₄ h01 h12 h23 h34 hn02 hn03 hn04 hn13 hn14 hn24
  by_contra h
  push Not at h
  obtain ⟨hne02, hne03, hne04, hne13, hne14, hne24⟩ := h
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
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
  have hT4 : (G.induce ((insert v₄ (insert v₃ (insert v₂ (insert v₁ {v₀}))) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT3
      (by simp [hne34.symm, hne24.symm, hne14.symm, hne04.symm])
      (by simp) h34.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · rfl
      · exact (hn24 hvb.symm).elim
      · exact (hn14 hvb.symm).elim
      · exact (hn04 hvb.symm).elim)
  have hcard : ({v₄, v₃, v₂, v₁, v₀} : Finset α).card = 5 := by
    simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm, hne12.symm, hne13.symm,
      hne14.symm, hne23.symm, hne24.symm, hne34.symm]
  have hle := card_le_largestInducedTreeSize hT4
  omega

/-- No induced `fork` (center `c` with leaves `x, y, z`, plus leaf `w` attached solely to `x`)
when `largestInducedTreeSize G ≤ 4`. -/
lemma no_fork_of_tree_le_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 4)
    {c x y z w : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcw : c ≠ w) (hyw : y ≠ w) (hzw : z ≠ w)
    (hcx : G.Adj c x) (hcy : G.Adj c y) (hcz : G.Adj c z) (hxw : G.Adj x w)
    (hnxy : ¬G.Adj x y) (hnxz : ¬G.Adj x z) (hnyz : ¬G.Adj y z)
    (hncw : ¬G.Adj c w) (hnyw : ¬G.Adj y w) (hnzw : ¬G.Adj z w) : False := by
  have hclaw : (G.induce ((insert c ({x, y, z} : Finset α) : Finset α) : Set α)).IsTree :=
    isTree_induce_star c {x, y, z} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption) (by
      intro u hu v hv hne hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hnxy hadj | exact hnxy hadj.symm
        | exact hnxz hadj | exact hnxz hadj.symm
        | exact hnyz hadj | exact hnyz hadj.symm)
  have hxw_ne : w ≠ x := hxw.ne.symm
  have hw_not : w ∉ insert c ({x, y, z} : Finset α) := by
    simp [hcw.symm, hxw_ne, hyw.symm, hzw.symm]
  have hT5 := isTree_induce_insert_of_unique_adj hclaw hw_not (by simp) hxw.symm (by
    intro b hb hwb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact (hncw hwb.symm).elim
    · rfl
    · exact (hnyw hwb.symm).elim
    · exact (hnzw hwb.symm).elim)
  have hcx_ne : c ≠ x := hcx.ne
  have hcy_ne : c ≠ y := hcy.ne
  have hcz_ne : c ≠ z := hcz.ne
  have hcard : (insert w (insert c ({x, y, z} : Finset α))).card = 5 := by
    rw [Finset.card_insert_of_notMem hw_not]
    simp [hcx_ne, hcy_ne, hcz_ne, hxy, hxz, hyz]
  have hle := card_le_largestInducedTreeSize hT5
  omega

/-! ### List-to-Walk Path Construction -/

/-- Build a `G.Walk` from a nonempty list whose consecutive elements are adjacent in `G`. -/
def walkOfChain {α : Type*} {G : SimpleGraph α} :
    ∀ (L : List α) (hL : L ≠ []) (_hc : L.IsChain G.Adj),
      G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => Walk.nil
  | a :: b :: t, _, hc =>
    have hab : G.Adj a b := List.isChain_cons_cons.mp hc |>.1
    have htail : (b :: t).IsChain G.Adj := List.isChain_cons_cons.mp hc |>.2
    Walk.cons hab (walkOfChain (b :: t) (List.cons_ne_nil b t) htail)

@[simp]
lemma support_walkOfChain {α : Type*} {G : SimpleGraph α} :
    ∀ (L : List α) (hL : L ≠ []) (hc : L.IsChain G.Adj),
      (walkOfChain L hL hc).support = L
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => rfl
  | a :: b :: t, _, hc => by
    change a :: (walkOfChain (b :: t) (List.cons_ne_nil b t)
      (List.isChain_cons_cons.mp hc).2).support = a :: b :: t
    congr 1
    exact support_walkOfChain (b :: t) (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hc).2

/-- A `Nodup`, `IsChain G.Adj` list covering all vertices of `α` yields `HasHamiltonianPath G`. -/
lemma hasHamiltonianPath_of_chain {α : Type*} [DecidableEq α] [Nonempty α] {G : SimpleGraph α}
    (L : List α) (hnd : L.Nodup) (hc : L.IsChain G.Adj) (hcov : ∀ v : α, v ∈ L) :
    HasHamiltonianPath G := by
  have hL : L ≠ [] := by
    obtain ⟨v⟩ := (inferInstance : Nonempty α)
    intro heq
    have := hcov v
    simp [heq] at this
  refine ⟨L.head hL, L.getLast hL, walkOfChain L hL hc, ?_⟩
  intro v
  rw [support_walkOfChain, List.Nodup.count hnd]
  simp [hcov v]

end WOW199
