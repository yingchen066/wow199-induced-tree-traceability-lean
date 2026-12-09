/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ChvatalErdos
public import WOW199.ClawStructure

/-!
# Traceability of 2-Connected Graphs with an Induced Claw and `tree(G) ≤ 4`

This file proves the headline theorem `inducedClaw_traceable`:
every finite 2-connected graph `G` with `largestInducedTreeSize G ≤ 4` that contains an induced
claw `K : Claw G` admits a Hamiltonian path (`HasHamiltonianPath G`).

The proof proceeds by strong induction on `Fintype.card α`:
- **Case `R = ∅`, `α(G) ≤ 3`**: immediate from `chvatal_erdos_traceable`.
- **Case `R = ∅`, `α(G) ≥ 4` (Subcase B2)**: `Claw.indep_four_in_NK` yields a claw `K'` with an
  independent triple `{a ∈ Axy, b₁ ≠ b₂ ∈ Bxy}`. Either `R(K') ≠ ∅` (handled by the `R ≠ ∅`
  branch), or `R(K') = ∅`, where `Z = {z} ∪ Cz` is separated by `{c} ∪ S` (`S = T ∪ U`),
  `S.Nonempty`, `α(S) ≤ 2`, and `α(Bxy) ≤ 2`, giving an explicit Hamiltonian path.
- **Case `R ≠ ∅`, multi-bucket attachment (Subcase B3b)**: if some `Bxy`-vertex sees `R` and
  `Bxz` (or `Byz`) is nonempty, then `A = ∅`, `R` is a single clique completely joined to all of
  `B = Bxy ∪ Bxz ∪ Byz`, and `α(T ∪ U) ≤ 2`, giving an explicit Hamiltonian path.
- **Case `R ≠ ∅`, single-bucket attachment (Subcase B3a)**: every `Bxz` and `Byz` is empty, so
  a single component `R₁` of `R` attaches solely to `N₁ ⊆ Bxy` (`|N₁| ≥ 2`). `N₁` is an exact
  module with respect to `V \ (N₁ ∪ R₁)`. Contracting `D₁ = N₁ ∪ R₁` to a single vertex `d ∈ N₁`
  preserves 2-connectivity, `tree ≤ 4`, and the claw `K`; expanding `d` in the inductive
  Hamiltonian path via `bridge_alpha2_with_clique N₁ R₁` yields a Hamiltonian path of `G`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### 1. Reusable Chain-Stitching Infrastructure -/

private lemma chain_append {α : Type*} {G : SimpleGraph α}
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

private lemma adj_of_isChain_append {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    R (L₁.getLast h₁) (L₂.head h₂) := by
  induction L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact (h₂ rfl).elim
      | cons b s =>
        exact (List.isChain_cons_cons.mp h).1
    | cons b t' =>
      rw [List.cons_append] at h
      have hrest := (List.isChain_cons_cons.mp h).2
      simpa using ih hrest (List.cons_ne_nil _ _)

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

/-- A nonempty, duplicate-free adjacency chain spanning a finite vertex subset `S`. -/
private structure NEChain {α : Type*} (G : SimpleGraph α) (S : Finset α) where
  list : List α
  ne_nil : list ≠ []
  nodup : list.Nodup
  chain : list.IsChain G.Adj
  mem : ∀ v, v ∈ list ↔ v ∈ S

private def NEChain.head {α : Type*} {G : SimpleGraph α} {S : Finset α}
    (c : NEChain G S) : α :=
  c.list.head c.ne_nil

private def NEChain.last {α : Type*} {G : SimpleGraph α} {S : Finset α}
    (c : NEChain G S) : α :=
  c.list.getLast c.ne_nil

private lemma NEChain.head_mem {α : Type*} {G : SimpleGraph α} {S : Finset α}
    (c : NEChain G S) : c.head ∈ S :=
  (c.mem _).mp (List.head_mem c.ne_nil)

private lemma NEChain.last_mem {α : Type*} {G : SimpleGraph α} {S : Finset α}
    (c : NEChain G S) : c.last ∈ S :=
  (c.mem _).mp (List.getLast_mem c.ne_nil)

private def NEChain.cast {α : Type*} {G : SimpleGraph α} {S₁ S₂ : Finset α}
    (c : NEChain G S₁) (h : S₁ = S₂) : NEChain G S₂ :=
  h ▸ c

private lemma NEChain.head_cast {α : Type*} {G : SimpleGraph α} {S₁ S₂ : Finset α}
    (c : NEChain G S₁) (h : S₁ = S₂) : (c.cast h).head = c.head := by
  subst h; rfl

private lemma NEChain.last_cast {α : Type*} {G : SimpleGraph α} {S₁ S₂ : Finset α}
    (c : NEChain G S₁) (h : S₁ = S₂) : (c.cast h).last = c.last := by
  subst h; rfl

private def NEChain.singleton {α : Type*} {G : SimpleGraph α} (v : α) : NEChain G {v} where
  list := [v]
  ne_nil := List.cons_ne_nil _ _
  nodup := List.nodup_singleton v
  chain := List.isChain_singleton v
  mem x := by simp

private lemma NEChain.head_singleton {α : Type*} {G : SimpleGraph α} (v : α) :
    (NEChain.singleton (G := G) v).head = v := rfl

private lemma NEChain.last_singleton {α : Type*} {G : SimpleGraph α} (v : α) :
    (NEChain.singleton (G := G) v).last = v := rfl

private def NEChain.append {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S₁ S₂ : Finset α} (c₁ : NEChain G S₁) (c₂ : NEChain G S₂)
    (hdisj : Disjoint S₁ S₂) (hlink : G.Adj c₁.last c₂.head) :
    NEChain G (S₁ ∪ S₂) where
  list := c₁.list ++ c₂.list
  ne_nil := by simp [c₁.ne_nil]
  nodup := List.nodup_append.mpr ⟨c₁.nodup, c₂.nodup, fun x hx y hy hxy =>
    Finset.disjoint_left.mp hdisj ((c₁.mem x).mp hx) (hxy ▸ (c₂.mem y).mp hy)⟩
  chain := chain_append c₁.chain c₂.chain (fun _ _ => hlink)
  mem v := by simp [c₁.mem, c₂.mem]

private lemma NEChain.head_append {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S₁ S₂ : Finset α} (c₁ : NEChain G S₁) (c₂ : NEChain G S₂)
    (hdisj : Disjoint S₁ S₂) (hlink : G.Adj c₁.last c₂.head) :
    (c₁.append c₂ hdisj hlink).head = c₁.head :=
  List.head_append_of_ne_nil c₁.ne_nil

private lemma NEChain.last_append {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S₁ S₂ : Finset α} (c₁ : NEChain G S₁) (c₂ : NEChain G S₂)
    (hdisj : Disjoint S₁ S₂) (hlink : G.Adj c₁.last c₂.head) :
    (c₁.append c₂ hdisj hlink).last = c₂.last :=
  List.getLast_append_of_ne_nil _ c₂.ne_nil

private def NEChain.prependOpt {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S₀ S : Finset α} (L₀ : List α) (h0nd : L₀.Nodup) (h0ch : L₀.IsChain G.Adj)
    (h0mem : ∀ v, v ∈ L₀ ↔ v ∈ S₀)
    (c : NEChain G S) (hdisj : Disjoint S₀ S) (hjoin : ∀ x ∈ S₀, G.Adj x c.head) :
    NEChain G (S₀ ∪ S) where
  list := L₀ ++ c.list
  ne_nil := by simp [c.ne_nil]
  nodup := List.nodup_append.mpr ⟨h0nd, c.nodup, fun x hx y hy hxy =>
    Finset.disjoint_left.mp hdisj ((h0mem x).mp hx) (hxy ▸ (c.mem y).mp hy)⟩
  chain := chain_append h0ch c.chain (fun hne₀ _ =>
    hjoin _ ((h0mem _).mp (List.getLast_mem hne₀)))
  mem v := by simp [h0mem, c.mem]

private lemma NEChain.last_prependOpt {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S₀ S : Finset α} (L₀ : List α) (h0nd : L₀.Nodup) (h0ch : L₀.IsChain G.Adj)
    (h0mem : ∀ v, v ∈ L₀ ↔ v ∈ S₀)
    (c : NEChain G S) (hdisj : Disjoint S₀ S) (hjoin : ∀ x ∈ S₀, G.Adj x c.head) :
    (c.prependOpt L₀ h0nd h0ch h0mem hdisj hjoin).last = c.last :=
  List.getLast_append_of_ne_nil _ c.ne_nil

private def NEChain.appendOpt {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S S₀ : Finset α} (c : NEChain G S)
    (L₀ : List α) (h0nd : L₀.Nodup) (h0ch : L₀.IsChain G.Adj)
    (h0mem : ∀ v, v ∈ L₀ ↔ v ∈ S₀)
    (hdisj : Disjoint S S₀) (hjoin : ∀ x ∈ S₀, G.Adj c.last x) :
    NEChain G (S ∪ S₀) where
  list := c.list ++ L₀
  ne_nil := by simp [c.ne_nil]
  nodup := List.nodup_append.mpr ⟨c.nodup, h0nd, fun x hx y hy hxy =>
    Finset.disjoint_left.mp hdisj ((c.mem x).mp hx) (hxy ▸ (h0mem y).mp hy)⟩
  chain := chain_append c.chain h0ch (fun _ hne₀ =>
    hjoin _ ((h0mem _).mp (List.head_mem hne₀)))
  mem v := by simp [h0mem, c.mem]

private lemma NEChain.head_appendOpt {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S S₀ : Finset α} (c : NEChain G S)
    (L₀ : List α) (h0nd : L₀.Nodup) (h0ch : L₀.IsChain G.Adj)
    (h0mem : ∀ v, v ∈ L₀ ↔ v ∈ S₀)
    (hdisj : Disjoint S S₀) (hjoin : ∀ x ∈ S₀, G.Adj c.last x) :
    (c.appendOpt L₀ h0nd h0ch h0mem hdisj hjoin).head = c.head :=
  List.head_append_of_ne_nil c.ne_nil

private lemma NEChain.last_appendOpt_mem {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S S₀ : Finset α} (c : NEChain G S)
    (L₀ : List α) (h0nd : L₀.Nodup) (h0ch : L₀.IsChain G.Adj)
    (h0mem : ∀ v, v ∈ L₀ ↔ v ∈ S₀)
    (hdisj : Disjoint S S₀) (hjoin : ∀ x ∈ S₀, G.Adj c.last x) :
    (c.appendOpt L₀ h0nd h0ch h0mem hdisj hjoin).last = c.last ∨
    (c.appendOpt L₀ h0nd h0ch h0mem hdisj hjoin).last ∈ S₀ := by
  by_cases h0 : L₀ = []
  · left
    simp [NEChain.last, NEChain.appendOpt, h0]
  · right
    have hne : c.list ++ L₀ ≠ [] := by simp [c.ne_nil]
    have hlast : (c.appendOpt L₀ h0nd h0ch h0mem hdisj hjoin).last = L₀.getLast h0 := by
      change (c.list ++ L₀).getLast hne = L₀.getLast h0
      exact List.getLast_append_of_ne_nil hne h0
    rw [hlast]
    exact (h0mem _).mp (List.getLast_mem h0)

private lemma NEChain.ofClique {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (S : Finset α) (hSne : S.Nonempty) (hS : G.IsClique (S : Set α)) :
    Nonempty (NEChain G S) := by
  obtain ⟨L, hnd, hch, hmem⟩ := chain_of_clique S hS
  have hne : L ≠ [] := by
    obtain ⟨v, hv⟩ := hSne
    intro h0
    have := (hmem v).mpr hv
    simp [h0] at this
  exact ⟨⟨L, hne, hnd, hch, hmem⟩⟩

private lemma NEChain.toHamiltonianPath {α : Type*} [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {S : Finset α} (c : NEChain G S) (hcov : ∀ v : α, v ∈ S) :
    HasHamiltonianPath G :=
  hasHamiltonianPath_of_chain c.list c.nodup c.chain (fun v => (c.mem v).mpr (hcov v))

/-- Given disjoint `A` (`|A| ≥ 2`, `α(A) ≤ 2`) and nonempty clique `C` completely joined to `A`,
there is a spanning chain of `A ∪ C` whose both endpoints lie in `A`. -/
private lemma bridge_alpha2_with_clique {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (A C : Finset α) (hdisj : Disjoint A C)
    (hA2 : 2 ≤ A.card)
    (hα : ∀ I : Finset α, I ⊆ A → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hCne : C.Nonempty) (hCclq : G.IsClique (C : Set α))
    (hjoin : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c) :
    ∃ c : NEChain G (A ∪ C), c.head ∈ A ∧ c.last ∈ A := by
  obtain ⟨cC⟩ := NEChain.ofClique C hCne hCclq
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases alpha_le_two_partition A hAne hα with
    ⟨L_A, hAnd, hAch, hAmem⟩ | ⟨A₁, A₂, hA₁ne, hA₂ne, hAdisj, hAun, hA₁clq, hA₂clq⟩
  · have hlen : L_A.length = A.card := by
      have hto : L_A.toFinset = A := by ext v; simp [hAmem]
      rw [← hto, List.toFinset_card_of_nodup hAnd]
    cases L_A with
    | nil => simp at hlen; omega
    | cons a₁ rest =>
      cases rest with
      | nil => simp at hlen; omega
      | cons a₂ t =>
        have ha₁A : a₁ ∈ A := (hAmem a₁).mp List.mem_cons_self
        have ha₂A : a₂ ∈ A := (hAmem a₂).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnd₁ := List.nodup_cons.mp hAnd
        have hch₁ := List.isChain_cons_cons.mp hAch
        have htail_mem : ∀ x ∈ a₂ :: t, x ∈ A :=
          fun x hx => (hAmem x).mp (List.mem_cons_of_mem _ hx)
        have hCt_ch : (cC.list ++ (a₂ :: t)).IsChain G.Adj :=
          chain_append cC.chain hch₁.2 (fun _ _ => (hjoin a₂ ha₂A cC.last cC.last_mem).symm)
        have hL_ch : (a₁ :: (cC.list ++ (a₂ :: t))).IsChain G.Adj := by
          have hne_Ct : cC.list ++ (a₂ :: t) ≠ [] := by simp [cC.ne_nil]
          have hhead_Ct : (cC.list ++ (a₂ :: t)).head hne_Ct = cC.head :=
            List.head_append_of_ne_nil cC.ne_nil
          refine chain_append (L₁ := [a₁]) (List.isChain_singleton a₁) hCt_ch (fun _ _ => ?_)
          simpa [hhead_Ct] using hjoin a₁ ha₁A cC.head cC.head_mem
        have hCt_nd : (cC.list ++ (a₂ :: t)).Nodup :=
          List.nodup_append.mpr ⟨cC.nodup, hnd₁.2, fun x hx y hy hxy =>
            Finset.disjoint_right.mp hdisj ((cC.mem x).mp hx) (hxy ▸ htail_mem y hy)⟩
        have hL_nd : (a₁ :: (cC.list ++ (a₂ :: t))).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, hCt_nd⟩
          intro hmem
          rcases List.mem_append.mp hmem with hC | ht
          · exact Finset.disjoint_left.mp hdisj ha₁A ((cC.mem a₁).mp hC)
          · exact hnd₁.1 ht
        have hL_mem : ∀ v, v ∈ a₁ :: (cC.list ++ (a₂ :: t)) ↔ v ∈ A ∪ C := by
          intro v
          rw [List.mem_cons, List.mem_append, cC.mem, Finset.mem_union]
          constructor
          · rintro (rfl | hC | ht)
            · exact Or.inl ha₁A
            · exact Or.inr hC
            · exact Or.inl (htail_mem v ht)
          · rintro (hvA | hvC)
            · rcases List.mem_cons.mp ((hAmem v).mpr hvA) with rfl | ht
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ht)
            · exact Or.inr (Or.inl hvC)
        let c : NEChain G (A ∪ C) :=
          ⟨a₁ :: (cC.list ++ (a₂ :: t)), List.cons_ne_nil _ _, hL_nd, hL_ch, hL_mem⟩
        refine ⟨c, ha₁A, ?_⟩
        have hlast_eq : c.last = (a₂ :: t).getLast (List.cons_ne_nil a₂ t) := by
          change (a₁ :: (cC.list ++ (a₂ :: t))).getLast _ = _
          have h1 : (a₁ :: (cC.list ++ (a₂ :: t))).getLast (List.cons_ne_nil _ _) =
              (cC.list ++ (a₂ :: t)).getLast (by simp) :=
            List.getLast_cons (by simp)
          rw [h1]
          exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil a₂ t)
        rw [hlast_eq]
        exact htail_mem _ (List.getLast_mem (List.cons_ne_nil a₂ t))
  · obtain ⟨c₁⟩ := NEChain.ofClique A₁ hA₁ne hA₁clq
    obtain ⟨c₂⟩ := NEChain.ofClique A₂ hA₂ne hA₂clq
    have hA₁sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
    have hA₂sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
    have hd1C : Disjoint A₁ C := Finset.disjoint_of_subset_left hA₁sub hdisj
    have hd1C2 : Disjoint (A₁ ∪ C) A₂ := by
      refine Finset.disjoint_union_left.mpr ⟨hAdisj, ?_⟩
      exact (Finset.disjoint_of_subset_left hA₂sub hdisj).symm
    let c1C := c₁.append cC hd1C (hjoin _ (hA₁sub c₁.last_mem) _ cC.head_mem)
    let c1C2 := c1C.append c₂ hd1C2 (by
      rw [NEChain.last_append]
      exact (hjoin _ (hA₂sub c₂.head_mem) _ cC.last_mem).symm)
    have hun : (A₁ ∪ C) ∪ A₂ = A ∪ C := by
      rw [← hAun]; ext v; simp [or_comm, or_left_comm]
    refine ⟨c1C2.cast hun, ?_, ?_⟩
    · simp only [c1C2, c1C, NEChain.head_cast, NEChain.head_append]
      exact hA₁sub c₁.head_mem
    · simp only [c1C2, NEChain.last_cast, NEChain.last_append]
      exact hA₂sub c₂.last_mem

/-! ### 2. Claw Symmetry Wrappers -/

section ClawSymmetry

variable {α : Type*} {G : SimpleGraph α} (K : Claw G)

private lemma inK_swapXY {v : α} : K.swapXY.inK v ↔ K.inK v := by
  simp only [Claw.inK, Claw.swapXY]; tauto

private lemma inK_swapXZ {v : α} : K.swapXZ.inK v ↔ K.inK v := by
  simp only [Claw.inK, Claw.swapXZ]; tauto

private lemma inK_swapYZ {v : α} : K.swapYZ.inK v ↔ K.inK v := by
  simp only [Claw.inK, Claw.swapYZ]; tauto

private lemma inK_rot {v : α} : K.rot.inK v ↔ K.inK v := by
  simp only [Claw.inK, Claw.rot]; tauto

private lemma isR_swapXY {v : α} : K.swapXY.isR v ↔ K.isR v := by
  simp only [Claw.isR]
  rw [inK_swapXY]
  dsimp only [Claw.swapXY]
  tauto

private lemma isR_swapXZ {v : α} : K.swapXZ.isR v ↔ K.isR v := by
  simp only [Claw.isR]
  rw [inK_swapXZ]
  dsimp only [Claw.swapXZ]
  tauto

private lemma isR_swapYZ {v : α} : K.swapYZ.isR v ↔ K.isR v := by
  simp only [Claw.isR]
  rw [inK_swapYZ]
  dsimp only [Claw.swapYZ]
  tauto

private lemma isR_rot {v : α} : K.rot.isR v ↔ K.isR v := by
  simp only [Claw.isR]
  rw [inK_rot]
  dsimp only [Claw.rot]
  tauto

variable [Fintype α] [DecidableEq α] (ht : largestInducedTreeSize G ≤ 4)
include ht

private lemma adj_Axy_Cy {u v : α} (hu : K.isAxy u) (hv : K.isCy v) : G.Adj u v :=
  K.swapXY.adj_Axy_Cx ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩

private lemma adj_Cy_Cy {u v : α} (hu : K.isCy u) (hv : K.isCy v) (hne : u ≠ v) : G.Adj u v :=
  K.swapXY.adj_Cx_Cx ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩ hne

private lemma adj_Cz_Cz {u v : α} (hu : K.isCz u) (hv : K.isCz v) (hne : u ≠ v) : G.Adj u v :=
  K.swapXZ.adj_Cx_Cx ht ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩ ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩ hne

private lemma not_adj_Bxy_Cz {u v : α} (hu : K.isBxy u) (hv : K.isCz v) : ¬G.Adj u v := fun h =>
  K.swapXZ.not_adj_Cx_Byz ht ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩
    ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩ h.symm

private lemma adj_Cy_T {u v : α} (hu : K.isCy u) (hv : K.isT v) : G.Adj u v :=
  K.swapXY.adj_Cx_T ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩
    ⟨hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.1, hv.2.2.2.2⟩

private lemma adj_Cy_U {u v : α} (hu : K.isCy u) (hv : K.isU v) : G.Adj u v :=
  K.swapXY.adj_Cx_U ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩

private lemma adj_Cz_T {u v : α} (hu : K.isCz u) (hv : K.isT v) : G.Adj u v :=
  K.swapXZ.adj_Cx_T ht ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩
    ⟨hv.1, hv.2.1, hv.2.2.2.2, hv.2.2.2.1, hv.2.2.1⟩

private lemma adj_Cz_U {u v : α} (hu : K.isCz u) (hv : K.isU v) : G.Adj u v :=
  K.swapXZ.adj_Cx_U ht ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩ ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩

private lemma adj_Bxy_Byz {u v : α} (hu : K.isBxy u) (hv : K.isByz v) : G.Adj u v :=
  K.swapXY.adj_Bxy_Bxz ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ⟨hv.1, hv.2.2.1, hv.2.1, hv.2.2.2⟩

private lemma adj_Bxz_Byz {u v : α} (hu : K.isBxz u) (hv : K.isByz v) : G.Adj u v :=
  (K.swapXZ.adj_Bxy_Bxz ht ⟨hv.1, hv.2.2.2, hv.2.2.1, hv.2.1⟩
    ⟨hu.1, hu.2.2.2, hu.2.2.1, hu.2.1⟩).symm

private lemma alpha_le_two_Bxz {I : Finset α} (hI : ∀ v ∈ I, K.isBxz v)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ 2 :=
  K.swapYZ.alpha_le_two_Bxy ht (fun v hv => let h := hI v hv; ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩) hind

private lemma alpha_le_two_Byz {I : Finset α} (hI : ∀ v ∈ I, K.isByz v)
    (hind : G.IsIndepSet (I : Set α)) : I.card ≤ 2 :=
  K.rot.alpha_le_two_Bxy ht (fun v hv => let h := hI v hv; ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩) hind

private lemma Bxy_R_adj_Cy {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isCy w)
    (hur : G.Adj u r) : G.Adj u w :=
  K.swapXY.Bxy_R_adj_Cx ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ((isR_swapXY K).mpr hr)
    ⟨hw.1, hw.2.2.1, hw.2.1, hw.2.2.2⟩ hur

private lemma Bxz_R_adj_Cz {u r w : α} (hu : K.isBxz u) (hr : K.isR r) (hw : K.isCz w)
    (hur : G.Adj u r) : G.Adj u w :=
  K.swapYZ.swapXY.Bxy_R_adj_Cx ht ⟨hu.1, hu.2.2.2, hu.2.1, hu.2.2.1⟩
    ((isR_swapXY K.swapYZ).mpr ((isR_swapYZ K).mpr hr))
    ⟨hw.1, hw.2.2.2, hw.2.1, hw.2.2.1⟩ hur

private lemma Bxy_R_no_Ayz {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isAyz w)
    (hur : G.Adj u r) : False :=
  K.swapXY.Bxy_R_no_Axz ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ((isR_swapXY K).mpr hr)
    ⟨hw.1, hw.2.2.1, hw.2.1, hw.2.2.2⟩ hur

private lemma Bxz_R_no_Axy {u r w : α} (hu : K.isBxz u) (hr : K.isR r) (hw : K.isAxy w)
    (hur : G.Adj u r) : False :=
  K.swapYZ.Bxy_R_no_Axz ht ⟨hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩ ((isR_swapYZ K).mpr hr)
    ⟨hw.1, hw.2.1, hw.2.2.2, hw.2.2.1⟩ hur

private lemma Bxy_R_forces_Byz_adj_R {u r w : α} (hu : K.isBxy u) (hr : K.isR r) (hw : K.isByz w)
    (hur : G.Adj u r) : G.Adj w r :=
  K.swapXY.Bxy_R_forces_Bxz_adj_R ht ⟨hu.1, hu.2.2.1, hu.2.1, hu.2.2.2⟩ ((isR_swapXY K).mpr hr)
    ⟨hw.1, hw.2.2.1, hw.2.1, hw.2.2.2⟩ hur

private lemma Bxz_R_forces_Bxy_adj_R {u r w : α} (hu : K.isBxz u) (hr : K.isR r) (hw : K.isBxy w)
    (hur : G.Adj u r) : G.Adj w r :=
  K.swapYZ.Bxy_R_forces_Bxz_adj_R ht ⟨hu.1, hu.2.1, hu.2.2.2, hu.2.2.1⟩ ((isR_swapYZ K).mpr hr)
    ⟨hw.1, hw.2.1, hw.2.2.2, hw.2.2.1⟩ hur

end ClawSymmetry

/-! ### 3. Step 1: Subcase B2 (`R = ∅` and Independent `{a ∈ Axy, b₁ ≠ b₂ ∈ Bxy}`) -/

private lemma inducedClaw_traceable_B2
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G)
    (hRempty : ∀ v : α, ¬K.isR v)
    {a b₁ b₂ : α}
    (ha : K.isAxy a) (hb₁ : K.isBxy b₁) (hb₂ : K.isBxy b₂)
    (hbne : b₁ ≠ b₂) (hnab₁ : ¬G.Adj a b₁) (hnab₂ : ¬G.Adj a b₂) (hnb₁₂ : ¬G.Adj b₁ b₂) :
    HasHamiltonianPath G := by
  classical
  have hnoAxz : ∀ w, ¬K.isAxz w := fun _ hw =>
    K.B2_no_Axz ht ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂ hw
  have hnoAyz : ∀ w, ¬K.isAyz w := fun _ hw =>
    K.swapXY.B2_no_Axz ht ⟨ha.1, ha.2.2.1, ha.2.1, ha.2.2.2⟩
      ⟨hb₁.1, hb₁.2.2.1, hb₁.2.1, hb₁.2.2.2⟩ ⟨hb₂.1, hb₂.2.2.1, hb₂.2.1, hb₂.2.2.2⟩
      hbne hnab₁ hnab₂ hnb₁₂ ⟨hw.1, hw.2.2.1, hw.2.1, hw.2.2.2⟩
  have hnoBxz : ∀ w, ¬K.isBxz w := fun _ hw =>
    K.B2_no_Bxz ht ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂ hw
  have hnoByz : ∀ w, ¬K.isByz w := fun _ hw =>
    K.swapXY.B2_no_Bxz ht ⟨ha.1, ha.2.2.1, ha.2.1, ha.2.2.2⟩
      ⟨hb₁.1, hb₁.2.2.1, hb₁.2.1, hb₁.2.2.2⟩ ⟨hb₂.1, hb₂.2.2.1, hb₂.2.1, hb₂.2.2.2⟩
      hbne hnab₁ hnab₂ hnb₁₂ ⟨hw.1, hw.2.2.1, hw.2.1, hw.2.2.2⟩
  have hCy_not_Cz : ∀ cy cz, K.isCy cy → K.isCz cz → ¬G.Adj cy cz := fun cy cz hcy hcz =>
    K.swapXY.B2_Cx_not_adj_Cz ht ⟨ha.1, ha.2.2.1, ha.2.1, ha.2.2.2⟩
      ⟨hcy.1, hcy.2.2.1, hcy.2.1, hcy.2.2.2⟩ ⟨hcz.1, hcz.2.2.1, hcz.2.1, hcz.2.2.2⟩
  let Axy : Finset α := Finset.univ.filter K.isAxy
  let Cx : Finset α := Finset.univ.filter K.isCx
  let Cy : Finset α := Finset.univ.filter K.isCy
  let Cz : Finset α := Finset.univ.filter K.isCz
  let Bxy : Finset α := Finset.univ.filter K.isBxy
  let Z : Finset α := insert K.z Cz
  let S : Finset α := Finset.univ.filter (fun v => K.isT v ∨ K.isU v)
  -- Helper characterization of vertices in `α`.
  have hpart : ∀ v : α,
      v = K.c ∨ v = K.x ∨ v = K.y ∨ v ∈ Z ∨ v ∈ Cx ∨ v ∈ Cy ∨ v ∈ Axy ∨ v ∈ Bxy ∨ v ∈ S := by
    intro v
    rcases K.classify ht v with
      hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
    · rcases hK with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_self K.z Cz))))
    · exact (hRempty v hR).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Axy, hAxy])))))))
    · exact (hnoAxz v hAxz).elim
    · exact (hnoAyz v hAyz).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Cx, hCx])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Cy, hCy]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem (by simp [Cz, hCz])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Bxy, hBxy]))))))))
    · exact (hnoBxz v hBxz).elim
    · exact (hnoByz v hByz).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [S, hT]))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [S, hU]))))))))
  -- Prove `S.Nonempty`: otherwise `{K.c}` separates `Z` from `K.x`.
  have hSne : S.Nonempty := by
    by_contra hSempty
    rw [Finset.not_nonempty_iff_eq_empty] at hSempty
    have hconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := G)
      (S := ({K.c} : Finset α)) (by simp; omega)
    have hzn : K.z ∉ ({K.c} : Finset α) := by simp [K.hcz_ne.symm]
    have hxn : K.x ∉ ({K.c} : Finset α) := by simp [K.hcx_ne.symm]
    obtain ⟨p⟩ := hconn ⟨K.z, hzn⟩ ⟨K.x, hxn⟩
    have hstay : ∀ {u w : ↥((({K.c} : Finset α) : Set α)ᶜ)}
        (q : (G.induce ((({K.c} : Finset α) : Set α)ᶜ)).Walk u w), u.1 ∈ Z → w.1 ∈ Z := by
      intro u w q
      induction q with
      | nil => exact id
      | @cons u y w huy q' ih =>
        intro huZ
        apply ih
        have hyc : y.1 ≠ K.c := by simpa using y.2
        have huyG : G.Adj u.1 y.1 := huy
        have hny_Z : ∀ (hz : u.1 ∈ Z), y.1 ∈ Z := by
          intro huZ'
          rcases hpart y.1 with hyc' | hyx | hyy | hyZ | hyCx | hyCy | hyAxy | hyBxy | hyS
          · exact (hyc hyc').elim
          · exfalso
            have huy' : G.Adj u.1 K.x := hyx ▸ huyG
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact K.hnxz (huK ▸ huy').symm
            · exact (Finset.mem_filter.mp huCz).2.2.1 huy'
          · exfalso
            have huy' : G.Adj u.1 K.y := hyy ▸ huyG
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact K.hnyz (huK ▸ huy').symm
            · exact (Finset.mem_filter.mp huCz).2.2.2.1 huy'
          · exact hyZ
          · exfalso
            have hyCx' := (Finset.mem_filter.mp hyCx).2
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact hyCx'.2.2.2 (huK ▸ huyG).symm
            · exact K.B2_Cx_not_adj_Cz ht ha hyCx' (Finset.mem_filter.mp huCz).2 huyG.symm
          · exfalso
            have hyCy' := (Finset.mem_filter.mp hyCy).2
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact hyCy'.2.2.2 (huK ▸ huyG).symm
            · exact hCy_not_Cz y.1 u.1 hyCy' (Finset.mem_filter.mp huCz).2 huyG.symm
          · exfalso
            have hyAxy' := (Finset.mem_filter.mp hyAxy).2
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact hyAxy'.2.2.2 (huK ▸ huyG).symm
            · exact K.not_adj_Axy_Cz ht hyAxy' (Finset.mem_filter.mp huCz).2 huyG.symm
          · exfalso
            have hyBxy' := (Finset.mem_filter.mp hyBxy).2
            rcases Finset.mem_insert.mp huZ' with huK | huCz
            · exact hyBxy'.2.2.2 (huK ▸ huyG).symm
            · exact not_adj_Bxy_Cz K ht hyBxy' (Finset.mem_filter.mp huCz).2 huyG.symm
          · rw [hSempty] at hyS; simp at hyS
        exact hny_Z huZ
    have hxZ : K.x ∈ Z := hstay p (Finset.mem_insert_self K.z Cz)
    rcases Finset.mem_insert.mp hxZ with hxz | hxCz
    · exact K.hxz_ne hxz
    · exact K.not_inK_of_isCz (Finset.mem_filter.mp hxCz).2 (Or.inr (Or.inl rfl))
  -- Cliques and chains for `Axy`, `Cx`, `Cy`, `Z`.
  have hAxy_clq : G.IsClique (Axy : Set α) := fun u hu v hv hne =>
    K.adj_Axy_Axy ht (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hne
  have hCx_clq : G.IsClique (Cx : Set α) := fun u hu v hv hne =>
    K.adj_Cx_Cx ht (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hne
  have hCy_clq : G.IsClique (Cy : Set α) := fun u hu v hv hne =>
    adj_Cy_Cy K ht (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hne
  have hZ_clq : G.IsClique (Z : Set α) := by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | huCz <;>
    rcases Finset.mem_insert.mp hv with rfl | hvCz
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp hvCz).2.2.2.2.symm
    · exact (Finset.mem_filter.mp huCz).2.2.2.2
    · exact adj_Cz_Cz K ht (Finset.mem_filter.mp huCz).2 (Finset.mem_filter.mp hvCz).2 hne
  obtain ⟨cAxy⟩ := NEChain.ofClique Axy ⟨a, by simp [Axy, ha]⟩ hAxy_clq
  obtain ⟨cZ⟩ := NEChain.ofClique Z ⟨K.z, Finset.mem_insert_self K.z Cz⟩ hZ_clq
  obtain ⟨L_Cx, hCx_nd, hCx_ch, hCx_mem⟩ := chain_of_clique Cx hCx_clq
  obtain ⟨L_Cy, hCy_nd, hCy_ch, hCy_mem⟩ := chain_of_clique Cy hCy_clq
  -- Combine `Cx ++ Axy ++ Cy` into a single nonempty chain `cMid : NEChain G ((Cx ∪ Axy) ∪ Cy)`.
  have hdisj_Cx_Axy : Disjoint Cx Axy := Finset.disjoint_left.mpr fun v hv1 hv2 =>
    (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2.1
  let cCxAxy := cAxy.prependOpt L_Cx hCx_nd hCx_ch hCx_mem hdisj_Cx_Axy (fun x hx =>
    (K.adj_Axy_Cx ht (Finset.mem_filter.mp cAxy.head_mem).2 (Finset.mem_filter.mp hx).2).symm)
  have hdisj_CxAxy_Cy : Disjoint (Cx ∪ Axy) Cy := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        (Finset.mem_filter.mp hv1).2.2.2.1 (Finset.mem_filter.mp hv2).2.2.2.1
    · exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        (Finset.mem_filter.mp hv1).2.1 (Finset.mem_filter.mp hv2).2.1
  let cMid := cCxAxy.appendOpt L_Cy hCy_nd hCy_ch hCy_mem hdisj_CxAxy_Cy (fun y hy => by
    rw [NEChain.last_prependOpt]
    exact adj_Axy_Cy K ht (Finset.mem_filter.mp cAxy.last_mem).2 (Finset.mem_filter.mp hy).2)
  have hMid_head_adj_x : G.Adj K.x cMid.head := by
    have hm : cMid.head ∈ Cx ∪ Axy := by
      have : cMid.head = cCxAxy.head := NEChain.head_appendOpt ..
      rw [this]
      exact cCxAxy.head_mem
    rcases Finset.mem_union.mp hm with hcx | haxy
    · exact (Finset.mem_filter.mp hcx).2.2.1.symm
    · exact (Finset.mem_filter.mp haxy).2.2.1.symm
  have hMid_last_adj_y : G.Adj cMid.last K.y := by
    rcases NEChain.last_appendOpt_mem cCxAxy L_Cy hCy_nd hCy_ch hCy_mem hdisj_CxAxy_Cy _ with
      heq | hcy
    · rw [heq]
      dsimp only [cCxAxy]
      rw [NEChain.last_prependOpt]
      exact (Finset.mem_filter.mp cAxy.last_mem).2.2.2.1
    · exact (Finset.mem_filter.mp hcy).2.2.2.1
  -- Properties of `Bxy` and `S` and `Z`.
  have hBxy2 : 2 ≤ Bxy.card := by
    have hsub : ({b₁, b₂} : Finset α) ⊆ Bxy := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [Bxy, hb₁, hb₂]
    have h2' : ({b₁, b₂} : Finset α).card = 2 := Finset.card_pair hbne
    exact h2' ▸ Finset.card_le_card hsub
  have hαBxy : ∀ I : Finset α, I ⊆ Bxy → G.IsIndepSet (I : Set α) → I.card ≤ 2 :=
    fun I hI hind => K.alpha_le_two_Bxy ht (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind
  have hαS : ∀ I : Finset α, I ⊆ S → G.IsIndepSet (I : Set α) → I.card ≤ 2 :=
    fun I hI hind => K.B2_alpha_le_two_TU ht ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂
      (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind
  have hS_adj_y : ∀ s ∈ S, G.Adj K.y s := fun s hs =>
    ((Finset.mem_filter.mp hs).2.elim (fun h => h.2.2.2.1) (fun h => h.2.2.1)).symm
  have hS_adj_Z : ∀ s ∈ S, ∀ z ∈ Z, G.Adj s z := by
    intro s hs z hz
    have hs' := (Finset.mem_filter.mp hs).2
    rcases Finset.mem_insert.mp hz with rfl | hzCz
    · exact hs'.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
    · have hz' := (Finset.mem_filter.mp hzCz).2
      exact hs'.elim (fun h => (adj_Cz_T K ht hz' h).symm) (fun h => (adj_Cz_U K ht hz' h).symm)
  have hZ_adj_c : ∀ z ∈ Z, G.Adj z K.c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzCz
    · exact K.hcz.symm
    · exact (Finset.mem_filter.mp hzCz).2.1
  -- Case split on `S.card = 1` vs `2 ≤ S.card`.
  by_cases hS1 : S.card = 1
  · -- Case 1a: `S = {s₁}`. Assemble `cMid ++ [K.y] ++ [s₁] ++ cZ ++ [K.c] ++ P_Bx`.
    obtain ⟨s₁, hSeq⟩ := Finset.card_eq_one.mp hS1
    have hs₁S : s₁ ∈ S := hSeq ▸ Finset.mem_singleton_self s₁
    have hdisj_Bxy_x : Disjoint Bxy {K.x} := Finset.disjoint_singleton_right.mpr fun hx =>
      K.not_inK_of_isBxy (Finset.mem_filter.mp hx).2 (Or.inr (Or.inl rfl))
    obtain ⟨cBx, hBx_head, _⟩ := bridge_alpha2_with_clique Bxy {K.x} hdisj_Bxy_x hBxy2 hαBxy
      (Finset.singleton_nonempty K.x) (by simp [SimpleGraph.isClique_iff])
      (fun b hb v hv => by
        rw [Finset.mem_singleton.mp hv]
        exact (Finset.mem_filter.mp hb).2.2.1)
    let c1 := cMid.append (NEChain.singleton K.y) (by
      refine Finset.disjoint_singleton_right.mpr fun hy => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Cx, Axy, Cy] at hy
      rcases hy with (h | h) | h
      · exact K.not_inK_of_isCx h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isAxy h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isCy h (Or.inr (Or.inr (Or.inl rfl)))) (by
      rw [NEChain.head_singleton]; exact hMid_last_adj_y)
    let c2 := c1.append (NEChain.singleton s₁) (by
      refine Finset.disjoint_singleton_right.mpr fun hs => ?_
      have hs' := (Finset.mem_filter.mp hs₁S).2
      have hsz : G.Adj s₁ K.z := hs'.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Cx, Axy, Cy] at hs
      rcases hs with ((h | h) | h) | h
      · exact h.2.2.2 hsz
      · exact h.2.2.2 hsz
      · exact h.2.2.2 hsz
      · exact K.hnyz (h ▸ hsz)) (by
      simp only [c1, NEChain.last_append, NEChain.last_singleton, NEChain.head_singleton]
      exact hS_adj_y s₁ hs₁S)
    let c3 := c2.append cZ (by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvz : v = K.z ∨ K.isCz v := by
        rcases Finset.mem_insert.mp hv2 with rfl | hcz
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_filter.mp hcz).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Cx, Axy, Cy] at hv1
      rcases hv1 with (((h | h) | h) | rfl) | rfl
      · rcases hvz with rfl | hcz
        · exact K.not_inK_of_isCx h (Or.inr (Or.inr (Or.inr rfl)))
        · exact hcz.2.1 h.2.1
      · rcases hvz with rfl | hcz
        · exact K.not_inK_of_isAxy h (Or.inr (Or.inr (Or.inr rfl)))
        · exact hcz.2.1 h.2.1
      · rcases hvz with rfl | hcz
        · exact K.not_inK_of_isCy h (Or.inr (Or.inr (Or.inr rfl)))
        · exact hcz.2.2.1 h.2.2.1
      · rcases hvz with h | hcz
        · exact K.hyz_ne h
        · exact K.not_inK_of_isCz hcz (Or.inr (Or.inr (Or.inl rfl)))
      · have hs' := (Finset.mem_filter.mp hs₁S).2
        rcases hvz with h | hcz
        · exact hs'.elim (fun h' => K.not_inK_of_isT h' (Or.inr (Or.inr (Or.inr h))))
            (fun h' => K.not_inK_of_isU h' (Or.inr (Or.inr (Or.inr h))))
        · exact hcz.2.1 (hs'.elim (fun h' => h'.2.2.1) (fun h' => h'.2.1))) (by
      simp only [c2, NEChain.last_append, NEChain.last_singleton]
      exact hS_adj_Z s₁ hs₁S cZ.head cZ.head_mem)
    let c4 := c3.append (NEChain.singleton K.c) (by
      refine Finset.disjoint_singleton_right.mpr fun hc => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Cx, Axy, Cy, Cz, Z] at hc
      rcases hc with ((((h | h) | h) | h) | h) | (h | h)
      · exact K.not_inK_of_isCx h (Or.inl rfl)
      · exact K.not_inK_of_isAxy h (Or.inl rfl)
      · exact K.not_inK_of_isCy h (Or.inl rfl)
      · exact K.hcy_ne h
      · have hs' := (Finset.mem_filter.mp hs₁S).2
        exact hs'.elim (fun h' => K.not_inK_of_isT h' (Or.inl h.symm))
          (fun h' => K.not_inK_of_isU h' (Or.inl h.symm))
      · exact K.hcz_ne h
      · exact K.not_inK_of_isCz h (Or.inl rfl)) (by
      simp only [c3, NEChain.last_append, NEChain.head_singleton]
      exact hZ_adj_c cZ.last cZ.last_mem)
    let c5 := c4.append cBx (by
      refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
      have hvBx : K.isBxy v ∨ v = K.x := by
        rcases Finset.mem_union.mp hv2 with hb | hx
        · exact Or.inl (Finset.mem_filter.mp hb).2
        · exact Or.inr (Finset.mem_singleton.mp hx)
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Cx, Axy, Cy, Cz, Z] at hv1
      rcases hvBx with hb | rfl
      · rcases hv1 with (((((h | h) | h) | rfl) | rfl) | (rfl | h)) | rfl
        · exact h.2.2.1 hb.2.2.1
        · exact h.1 hb.1
        · exact h.2.1 hb.2.1
        · exact K.not_inK_of_isBxy hb (Or.inr (Or.inr (Or.inl rfl)))
        · have hs' := (Finset.mem_filter.mp hs₁S).2
          exact hb.2.2.2 (hs'.elim (fun h' => h'.2.2.2.2) (fun h' => h'.2.2.2))
        · exact K.not_inK_of_isBxy hb (Or.inr (Or.inr (Or.inr rfl)))
        · exact h.2.1 hb.2.1
        · exact K.not_inK_of_isBxy hb (Or.inl rfl)
      · rcases hv1 with (((((h | h) | h) | h) | h) | (h | h)) | h
        · exact K.not_inK_of_isCx h (Or.inr (Or.inl rfl))
        · exact K.not_inK_of_isAxy h (Or.inr (Or.inl rfl))
        · exact K.not_inK_of_isCy h (Or.inr (Or.inl rfl))
        · exact K.hxy_ne h
        · have hs' := (Finset.mem_filter.mp hs₁S).2
          exact hs'.elim (fun h' => K.not_inK_of_isT h' (Or.inr (Or.inl h.symm)))
            (fun h' => K.not_inK_of_isU h' (Or.inr (Or.inl h.symm)))
        · exact K.hxz_ne h
        · exact K.not_inK_of_isCz h (Or.inr (Or.inl rfl))
        · exact K.hcx_ne h.symm) (by
      simp only [c4, NEChain.last_append, NEChain.last_singleton]
      exact (Finset.mem_filter.mp hBx_head).2.1.symm)
    refine c5.toHamiltonianPath (fun v => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hpart v with rfl | rfl | rfl | hvZ | hvCx | hvCy | hvAxy | hvBxy | hvS
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact Or.inl (Or.inl (Or.inr hvZ))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hvCx))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hvCy)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hvAxy))))))
    · exact Or.inr (Or.inl hvBxy)
    · rw [hSeq] at hvS
      exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_singleton.mp hvS))))
  · -- Case 1b: `2 ≤ S.card`. Assemble `P_Bc ++ [K.x] ++ cMid ++ [K.y] ++ P_1`.
    have hS2 : 2 ≤ S.card := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
      omega
    have hdisj_Bxy_c : Disjoint Bxy {K.c} := Finset.disjoint_singleton_right.mpr fun hc =>
      K.not_inK_of_isBxy (Finset.mem_filter.mp hc).2 (Or.inl rfl)
    obtain ⟨cBc, _, hBc_last⟩ := bridge_alpha2_with_clique Bxy {K.c} hdisj_Bxy_c hBxy2 hαBxy
      (Finset.singleton_nonempty K.c) (by simp [SimpleGraph.isClique_iff])
      (fun b hb v hv => by
        rw [Finset.mem_singleton.mp hv]
        exact (Finset.mem_filter.mp hb).2.1)
    have hdisj_S_Z : Disjoint S Z := by
      refine Finset.disjoint_left.mpr fun v hvS hvZ => ?_
      have hs' := (Finset.mem_filter.mp hvS).2
      rcases Finset.mem_insert.mp hvZ with rfl | hvCz
      · exact hs'.elim (fun h => K.not_inK_of_isT h (Or.inr (Or.inr (Or.inr rfl))))
          (fun h => K.not_inK_of_isU h (Or.inr (Or.inr (Or.inr rfl))))
      · exact (Finset.mem_filter.mp hvCz).2.2.1
          (hs'.elim (fun h => h.2.2.1) (fun h => h.2.1))
    obtain ⟨cSZ, hSZ_head, _⟩ := bridge_alpha2_with_clique S Z hdisj_S_Z hS2 hαS
      ⟨K.z, Finset.mem_insert_self K.z Cz⟩ hZ_clq hS_adj_Z
    let c1 := cBc.append (NEChain.singleton K.x) (by
      refine Finset.disjoint_singleton_right.mpr fun hx => ?_
      rcases Finset.mem_union.mp hx with hb | hc
      · exact K.not_inK_of_isBxy (Finset.mem_filter.mp hb).2 (Or.inr (Or.inl rfl))
      · exact K.hcx_ne (Finset.mem_singleton.mp hc).symm) (by
      rw [NEChain.head_singleton]
      exact (Finset.mem_filter.mp hBc_last).2.2.1)
    let c2 := c1.append cMid (by
      refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Cx, Axy, Cy, Bxy] at hv1 hv2
      rcases hv1 with (hb | rfl) | rfl
      · rcases hv2 with (h | h) | h
        · exact h.2.2.1 hb.2.2.1
        · exact h.1 hb.1
        · exact h.2.1 hb.2.1
      · rcases hv2 with (h | h) | h
        · exact K.not_inK_of_isCx h (Or.inl rfl)
        · exact K.not_inK_of_isAxy h (Or.inl rfl)
        · exact K.not_inK_of_isCy h (Or.inl rfl)
      · rcases hv2 with (h | h) | h
        · exact K.not_inK_of_isCx h (Or.inr (Or.inl rfl))
        · exact K.not_inK_of_isAxy h (Or.inr (Or.inl rfl))
        · exact K.not_inK_of_isCy h (Or.inr (Or.inl rfl))) (by
      simp only [c1, NEChain.last_append, NEChain.last_singleton]
      exact hMid_head_adj_x)
    let c3 := c2.append (NEChain.singleton K.y) (by
      refine Finset.disjoint_singleton_right.mpr fun hy => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Cx, Axy, Cy, Bxy] at hy
      rcases hy with ((hb | h) | h) | ((h | h) | h)
      · exact K.not_inK_of_isBxy hb (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.hcy_ne h.symm
      · exact K.hxy_ne h.symm
      · exact K.not_inK_of_isCx h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isAxy h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isCy h (Or.inr (Or.inr (Or.inl rfl)))) (by
      simp only [c2, NEChain.last_append, NEChain.head_singleton]
      exact hMid_last_adj_y)
    let c4 := c3.append cSZ (by
      refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Cx, Axy, Cy, Cz, Bxy, Z, S] at hv1 hv2
      rcases hv2 with (htv | huv) | (rfl | hcz)
      · rcases hv1 with (((hb | rfl) | rfl) | ((h | h) | h)) | rfl
        · exact hb.2.2.2 htv.2.2.2.2
        · exact K.not_inK_of_isT htv (Or.inl rfl)
        · exact K.not_inK_of_isT htv (Or.inr (Or.inl rfl))
        · exact h.2.2.2 htv.2.2.2.2
        · exact h.2.2.2 htv.2.2.2.2
        · exact h.2.2.2 htv.2.2.2.2
        · exact K.not_inK_of_isT htv (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hv1 with (((hb | rfl) | rfl) | ((h | h) | h)) | rfl
        · exact hb.2.2.2 huv.2.2.2
        · exact K.not_inK_of_isU huv (Or.inl rfl)
        · exact K.not_inK_of_isU huv (Or.inr (Or.inl rfl))
        · exact h.2.2.2 huv.2.2.2
        · exact h.2.2.2 huv.2.2.2
        · exact h.2.2.2 huv.2.2.2
        · exact K.not_inK_of_isU huv (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hv1 with (((hb | h) | h) | ((h | h) | h)) | h
        · exact K.not_inK_of_isBxy hb (Or.inr (Or.inr (Or.inr rfl)))
        · exact K.hcz_ne h.symm
        · exact K.hxz_ne h.symm
        · exact K.not_inK_of_isCx h (Or.inr (Or.inr (Or.inr rfl)))
        · exact K.not_inK_of_isAxy h (Or.inr (Or.inr (Or.inr rfl)))
        · exact K.not_inK_of_isCy h (Or.inr (Or.inr (Or.inr rfl)))
        · exact K.hyz_ne h.symm
      · rcases hv1 with (((hb | rfl) | rfl) | ((h | h) | h)) | rfl
        · exact hcz.2.1 hb.2.1
        · exact K.not_inK_of_isCz hcz (Or.inl rfl)
        · exact K.not_inK_of_isCz hcz (Or.inr (Or.inl rfl))
        · exact hcz.2.1 h.2.1
        · exact hcz.2.1 h.2.1
        · exact hcz.2.2.1 h.2.2.1
        · exact K.not_inK_of_isCz hcz (Or.inr (Or.inr (Or.inl rfl)))) (by
      simp only [c3, NEChain.last_append, NEChain.last_singleton]
      exact hS_adj_y _ hSZ_head)
    refine c4.toHamiltonianPath (fun v => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hpart v with rfl | rfl | rfl | hvZ | hvCx | hvCy | hvAxy | hvBxy | hvS
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr hvZ)
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hvCx))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hvCy)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hvAxy))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hvBxy))))
    · exact Or.inr (Or.inl hvS)

/-! ### 4. Distance-2 Component Structure of `R` -/

/-- Every vertex `r₀ ∈ R` belongs to a connected component `R₁` of `G[R]` which is a clique,
completely joined to its external neighborhood `N₁ ⊆ B` of size `≥ 2`, with no edges from `R₁`
outside `R₁ ∪ N₁` and no edges from `N₁` to `R \ R₁`. -/
private lemma exists_R_component
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity G) (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G) {r₀ : α} (hr₀ : K.isR r₀) :
    ∃ (R₁ N₁ : Finset α),
      r₀ ∈ R₁ ∧
      (∀ r ∈ R₁, K.isR r) ∧
      (∀ u ∈ N₁, K.isB u) ∧
      2 ≤ N₁.card ∧
      G.IsClique (R₁ : Set α) ∧
      (∀ u ∈ N₁, ∀ r ∈ R₁, G.Adj u r) ∧
      (∀ r ∈ R₁, ∀ w : α, G.Adj r w → w ∈ R₁ ∨ w ∈ N₁) ∧
      (∀ u ∈ N₁, ∀ r : α, K.isR r → G.Adj u r → r ∈ R₁) := by
  classical
  let Rset : Set α := {v | K.isR v}
  let R₁ : Finset α :=
    Finset.univ.filter (fun r => ∃ hr : K.isR r, (G.induce Rset).Reachable ⟨r₀, hr₀⟩ ⟨r, hr⟩)
  let N₁ : Finset α := Finset.univ.filter (fun u => ¬K.isR u ∧ ∃ r ∈ R₁, G.Adj u r)
  have hr₀_mem : r₀ ∈ R₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, SimpleGraph.Reachable.refl _⟩
  have hR₁_isR : ∀ r ∈ R₁, K.isR r := fun r hr => (Finset.mem_filter.mp hr).2.1
  have hR₁_closed : ∀ r ∈ R₁, ∀ r' : α, K.isR r' → G.Adj r r' → r' ∈ R₁ := by
    intro r hr r' hr' hrr'
    obtain ⟨_, hr_isR, hreach⟩ := Finset.mem_filter.mp hr
    have hadj : (G.induce Rset).Adj ⟨r, hr_isR⟩ ⟨r', hr'⟩ := hrr'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr', hreach.trans hadj.reachable⟩
  have hR₁_bdry : ∀ r ∈ R₁, ∀ w : α, G.Adj r w → w ∈ R₁ ∨ w ∈ N₁ := by
    intro r hr w hrw
    by_cases hwR : K.isR w
    · exact Or.inl (hR₁_closed r hr w hwR hrw)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwR, r, hr, hrw.symm⟩)
  have hN₁_isB : ∀ u ∈ N₁, K.isB u := by
    intro u hu
    obtain ⟨_, huR, r, hr, hur⟩ := Finset.mem_filter.mp hu
    exact K.neighbor_of_R_in_B ht (hR₁_isR r hr) huR hur
  have hwalk_module : ∀ {u : α}, K.isB u →
      ∀ {x y : Rset}, (G.induce Rset).Walk x y → G.Adj u x.1 → G.Adj u y.1 := by
    intro u hu x y p
    induction p with
    | nil => exact id
    | @cons x y z hxy q ih =>
      intro hux
      exact ih (K.r_module_B ht hu x.2 y.2 hux hxy)
  have hjoin : ∀ u ∈ N₁, ∀ r ∈ R₁, G.Adj u r := by
    intro u hu r hr
    have huB := hN₁_isB u hu
    obtain ⟨_, _, r', hr', hur'⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hr'R, hreach'⟩ := Finset.mem_filter.mp hr'
    obtain ⟨_, hrR, hreach⟩ := Finset.mem_filter.mp hr
    obtain ⟨p⟩ := hreach'.symm.trans hreach
    exact hwalk_module huB p hur'
  have hN₁_card : 2 ≤ N₁.card := by
    by_contra hlt
    have hconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := N₁)
      (by omega)
    have hr₀_not_N₁ : r₀ ∉ N₁ := fun h => (Finset.mem_filter.mp h).2.1 hr₀
    have hc_not_N₁ : K.c ∉ N₁ := fun h => by
      rcases hN₁_isB K.c h with hxy | hxz | hyz
      · exact K.not_inK_of_isBxy hxy (Or.inl rfl)
      · exact K.not_inK_of_isBxz hxz (Or.inl rfl)
      · exact K.not_inK_of_isByz hyz (Or.inl rfl)
    obtain ⟨p⟩ := hconn ⟨r₀, hr₀_not_N₁⟩ ⟨K.c, hc_not_N₁⟩
    have hstay : ∀ {a b : ↥((N₁ : Set α)ᶜ)} (q : (G.induce ((N₁ : Set α)ᶜ)).Walk a b),
        a.1 ∈ R₁ → b.1 ∈ R₁ := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a y b hay q' ih =>
        intro haR
        apply ih
        rcases hR₁_bdry a.1 haR y.1 hay with hyR | hyN
        · exact hyR
        · exact (y.2 hyN).elim
    exact (hR₁_isR K.c (hstay p hr₀_mem)).1 (Or.inl rfl)
  have hR₁_clq : G.IsClique (R₁ : Set α) := by
    obtain ⟨u, huN⟩ := Finset.card_pos.mp (by omega : 0 < N₁.card)
    intro r₁ hr₁ r₂ hr₂ hne
    exact K.r_common_neighbor_B ht (hN₁_isB u huN) (hR₁_isR r₁ hr₁) (hR₁_isR r₂ hr₂)
      hne (hjoin u huN r₁ hr₁) (hjoin u huN r₂ hr₂)
  have hN₁_only_R₁ : ∀ u ∈ N₁, ∀ r : α, K.isR r → G.Adj u r → r ∈ R₁ := by
    intro u hu r hr hur
    by_cases heq : r = r₀
    · exact heq ▸ hr₀_mem
    · have hur₀ : G.Adj u r₀ := hjoin u hu r₀ hr₀_mem
      have hr₀r : G.Adj r₀ r :=
        K.r_common_neighbor_B ht (hN₁_isB u hu) hr₀ hr (Ne.symm heq) hur₀ hur
      exact hR₁_closed r₀ hr₀_mem r hr hr₀r
  exact ⟨R₁, N₁, hr₀_mem, hR₁_isR, hN₁_isB, hN₁_card, hR₁_clq, hjoin, hR₁_bdry, hN₁_only_R₁⟩

/-! ### 5. Step 2a: Subcase B3b (`u₁ ∈ Bxy` sees `r₀ ∈ R`, and `u₂ ∈ Bxz`) -/

/-- Four-bucket complete-join chain builder: given pairwise disjoint `A, B, C, D` with complete
joins between every pair of distinct buckets, `A, B, D` nonempty, `α(A) ≤ 2`, `α(B) ≤ 2`,
`α(C) ≤ 2`, and `D` a clique, there is a spanning chain of `A ∪ B ∪ C ∪ D` starting in `A`
and ending in `B`. -/
private lemma join4_chain {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (A B C D : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hαA : ∀ I : Finset α, I ⊆ A → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hαB : ∀ I : Finset α, I ⊆ B → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hαC : ∀ I : Finset α, I ⊆ C → G.IsIndepSet (I : Set α) → I.card ≤ 2)
    (hDclq : G.IsClique (D : Set α))
    (jAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (jAC : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y)
    (jAD : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y)
    (jBC : ∀ x ∈ B, ∀ y ∈ C, G.Adj x y)
    (jBD : ∀ x ∈ B, ∀ y ∈ D, G.Adj x y)
    (jCD : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y) :
    ∃ c : NEChain G (((A ∪ B) ∪ C) ∪ D), c.head ∈ A ∧ c.last ∈ B := by
  obtain ⟨cD⟩ := NEChain.ofClique D hDne hDclq
  -- Helper: split a nonempty `α ≤ 2` set into 1 or 2 nonempty chains.
  have hsplit : ∀ (X : Finset α), X.Nonempty →
      (∀ I : Finset α, I ⊆ X → G.IsIndepSet (I : Set α) → I.card ≤ 2) →
      Nonempty (NEChain G X) ∨
      ∃ (X₁ X₂ : Finset α), Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = X ∧
        Nonempty (NEChain G X₁) ∧ Nonempty (NEChain G X₂) := by
    intro X hXne hαX
    rcases alpha_le_two_partition X hXne hαX with
      ⟨L, hnd, hch, hmem⟩ | ⟨X₁, X₂, h1ne, h2ne, hd, hun, h1c, h2c⟩
    · have hne : L ≠ [] := by
        obtain ⟨v, hv⟩ := hXne
        intro h0; have := (hmem v).mpr hv; simp [h0] at this
      exact Or.inl ⟨⟨L, hne, hnd, hch, hmem⟩⟩
    · exact Or.inr ⟨X₁, X₂, hd, hun, NEChain.ofClique X₁ h1ne h1c, NEChain.ofClique X₂ h2ne h2c⟩
  -- Helper: either `C ∪ D` is spanned by a single nonempty chain `M` (when `C = ∅` or `C` has 1
  -- chain), OR `C` splits into two nonempty chains `C₁, C₂`.
  have hCsplit : Nonempty (NEChain G (D ∪ C)) ∨
      ∃ (C₁ C₂ : Finset α), Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C ∧
        Nonempty (NEChain G C₁) ∧ Nonempty (NEChain G C₂) := by
    by_cases hCne : C.Nonempty
    · rcases hsplit C hCne hαC with hcC | h2C
      · obtain ⟨cC⟩ := hcC
        exact Or.inl ⟨cD.append cC hCD.symm (jCD cC.head cC.head_mem cD.last cD.last_mem).symm⟩
      · exact Or.inr h2C
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      left
      refine ⟨cD.cast (by simp [hCne])⟩
  rcases hCsplit with hcM | ⟨C₁, C₂, hC12, hCun, ⟨cC₁⟩, ⟨cC₂⟩⟩
  · -- `M` covers `D ∪ C`, completely joined to both `A` and `B`.
    obtain ⟨cM⟩ := hcM
    have jAM : ∀ x ∈ A, ∀ y ∈ D ∪ C, G.Adj x y := fun x hx y hy =>
      (Finset.mem_union.mp hy).elim (jAD x hx y) (jAC x hx y)
    have jBM : ∀ x ∈ B, ∀ y ∈ D ∪ C, G.Adj x y := fun x hx y hy =>
      (Finset.mem_union.mp hy).elim (jBD x hx y) (jBC x hx y)
    have hdAM : Disjoint A (D ∪ C) := Finset.disjoint_union_right.mpr ⟨hAD, hAC⟩
    have hdBM : Disjoint B (D ∪ C) := Finset.disjoint_union_right.mpr ⟨hBD, hBC⟩
    rcases hsplit A hAne hαA with hcA | ⟨A₁, A₂, hA12, hAun, ⟨cA₁⟩, ⟨cA₂⟩⟩ <;>
    rcases hsplit B hBne hαB with hcB | ⟨B₁, B₂, hB12, hBun, ⟨cB₁⟩, ⟨cB₂⟩⟩
    · -- (1,1): `A ++ M ++ B`
      obtain ⟨cA⟩ := hcA; obtain ⟨cB⟩ := hcB
      let p1 := cA.append cM hdAM (jAM _ cA.last_mem _ cM.head_mem)
      let p2 := p1.append cB (Finset.disjoint_union_left.mpr ⟨hAB, hdBM.symm⟩) (by
        simp only [p1, NEChain.last_append]; exact (jBM _ cB.head_mem _ cM.last_mem).symm)
      refine ⟨p2.cast (by ext v; simp; tauto), ?_, ?_⟩
      · simp only [p2, p1, NEChain.head_cast, NEChain.head_append]; exact cA.head_mem
      · simp only [p2, NEChain.last_cast, NEChain.last_append]; exact cB.last_mem
    · -- (1,2): `A ++ B₁ ++ M ++ B₂`
      obtain ⟨cA⟩ := hcA
      have hB₁sub : B₁ ⊆ B := hBun ▸ Finset.subset_union_left
      have hB₂sub : B₂ ⊆ B := hBun ▸ Finset.subset_union_right
      let p1 := cA.append cB₁ (Finset.disjoint_of_subset_right hB₁sub hAB)
        (jAB _ cA.last_mem _ (hB₁sub cB₁.head_mem))
      let p2 := p1.append cM (Finset.disjoint_union_left.mpr
        ⟨hdAM, Finset.disjoint_of_subset_left hB₁sub hdBM⟩) (by
        simp only [p1, NEChain.last_append]; exact jBM _ (hB₁sub cB₁.last_mem) _ cM.head_mem)
      let p3 := p2.append cB₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hB₂sub hAB, hB12⟩,
         (Finset.disjoint_of_subset_left hB₂sub hdBM).symm⟩) (by
        simp only [p2, NEChain.last_append]; exact (jBM _ (hB₂sub cB₂.head_mem) _ cM.last_mem).symm)
      refine ⟨p3.cast (by rw [← hBun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact cA.head_mem
      · simp only [p3, NEChain.last_cast, NEChain.last_append]; exact hB₂sub cB₂.last_mem
    · -- (2,1): `A₁ ++ M ++ A₂ ++ B`
      obtain ⟨cB⟩ := hcB
      have hA₁sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
      have hA₂sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
      let p1 := cA₁.append cM (Finset.disjoint_of_subset_left hA₁sub hdAM)
        (jAM _ (hA₁sub cA₁.last_mem) _ cM.head_mem)
      let p2 := p1.append cA₂ (Finset.disjoint_union_left.mpr
        ⟨hA12, (Finset.disjoint_of_subset_left hA₂sub hdAM).symm⟩) (by
        simp only [p1, NEChain.last_append]; exact (jAM _ (hA₂sub cA₂.head_mem) _ cM.last_mem).symm)
      let p3 := p2.append cB (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hA₁sub hAB, hdBM.symm⟩,
         Finset.disjoint_of_subset_left hA₂sub hAB⟩) (by
        simp only [p2, NEChain.last_append]; exact jAB _ (hA₂sub cA₂.last_mem) _ cB.head_mem)
      refine ⟨p3.cast (by rw [← hAun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact hA₁sub cA₁.head_mem
      · simp only [p3, NEChain.last_cast, NEChain.last_append]; exact cB.last_mem
    · -- (2,2): `A₁ ++ B₁ ++ A₂ ++ M ++ B₂`
      have hA₁sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
      have hA₂sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
      have hB₁sub : B₁ ⊆ B := hBun ▸ Finset.subset_union_left
      have hB₂sub : B₂ ⊆ B := hBun ▸ Finset.subset_union_right
      let p1 := cA₁.append cB₁
        (hAB.mono hA₁sub hB₁sub)
        (jAB _ (hA₁sub cA₁.last_mem) _ (hB₁sub cB₁.head_mem))
      let p2 := p1.append cA₂ (Finset.disjoint_union_left.mpr
        ⟨hA12, (hAB.mono hA₂sub hB₁sub).symm⟩) (by
        simp only [p1, NEChain.last_append]; exact (jAB _ (hA₂sub cA₂.head_mem) _ (hB₁sub cB₁.last_mem)).symm)
      let p3 := p2.append cM (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left hA₁sub hdAM, Finset.disjoint_of_subset_left hB₁sub hdBM⟩,
         Finset.disjoint_of_subset_left hA₂sub hdAM⟩) (by
        simp only [p2, NEChain.last_append]; exact jAM _ (hA₂sub cA₂.last_mem) _ cM.head_mem)
      let p4 := p3.append cB₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hAB.mono hA₁sub hB₂sub, hB12⟩,
           hAB.mono hA₂sub hB₂sub⟩,
         (Finset.disjoint_of_subset_left hB₂sub hdBM).symm⟩) (by
        simp only [p3, NEChain.last_append]; exact (jBM _ (hB₂sub cB₂.head_mem) _ cM.last_mem).symm)
      refine ⟨p4.cast (by rw [← hAun, ← hBun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p4, p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact hA₁sub cA₁.head_mem
      · simp only [p4, NEChain.last_cast, NEChain.last_append]; exact hB₂sub cB₂.last_mem
  · -- `C` splits into two nonempty chains `C₁, C₂`.
    have hC₁sub : C₁ ⊆ C := hCun ▸ Finset.subset_union_left
    have hC₂sub : C₂ ⊆ C := hCun ▸ Finset.subset_union_right
    have hdAC₁ : Disjoint A C₁ := Finset.disjoint_of_subset_right hC₁sub hAC
    have hdAC₂ : Disjoint A C₂ := Finset.disjoint_of_subset_right hC₂sub hAC
    have hdBC₁ : Disjoint B C₁ := Finset.disjoint_of_subset_right hC₁sub hBC
    have hdBC₂ : Disjoint B C₂ := Finset.disjoint_of_subset_right hC₂sub hBC
    have hdC₁D : Disjoint C₁ D := Finset.disjoint_of_subset_left hC₁sub hCD
    have hdC₂D : Disjoint C₂ D := Finset.disjoint_of_subset_left hC₂sub hCD
    rcases hsplit A hAne hαA with hcA | ⟨A₁, A₂, hA12, hAun, ⟨cA₁⟩, ⟨cA₂⟩⟩ <;>
    rcases hsplit B hBne hαB with hcB | ⟨B₁, B₂, hB12, hBun, ⟨cB₁⟩, ⟨cB₂⟩⟩
    · -- (1,1): `A ++ C₁ ++ D ++ C₂ ++ B`
      obtain ⟨cA⟩ := hcA; obtain ⟨cB⟩ := hcB
      let p1 := cA.append cC₁ hdAC₁ (jAC _ cA.last_mem _ (hC₁sub cC₁.head_mem))
      let p2 := p1.append cD (Finset.disjoint_union_left.mpr ⟨hAD, hdC₁D⟩) (by
        simp only [p1, NEChain.last_append]; exact jCD _ (hC₁sub cC₁.last_mem) _ cD.head_mem)
      let p3 := p2.append cC₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdAC₂, hC12⟩, hdC₂D.symm⟩) (by
        simp only [p2, NEChain.last_append]; exact (jCD _ (hC₂sub cC₂.head_mem) _ cD.last_mem).symm)
      let p4 := p3.append cB (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hAB, hdBC₁.symm⟩, hBD.symm⟩, hdBC₂.symm⟩) (by
        simp only [p3, NEChain.last_append]; exact (jBC _ cB.head_mem _ (hC₂sub cC₂.last_mem)).symm)
      refine ⟨p4.cast (by rw [← hCun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p4, p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact cA.head_mem
      · simp only [p4, NEChain.last_cast, NEChain.last_append]; exact cB.last_mem
    · -- (1,2): `A ++ C₁ ++ D ++ B₁ ++ C₂ ++ B₂`
      obtain ⟨cA⟩ := hcA
      have hB₁sub : B₁ ⊆ B := hBun ▸ Finset.subset_union_left
      have hB₂sub : B₂ ⊆ B := hBun ▸ Finset.subset_union_right
      let p1 := cA.append cC₁ hdAC₁ (jAC _ cA.last_mem _ (hC₁sub cC₁.head_mem))
      let p2 := p1.append cD (Finset.disjoint_union_left.mpr ⟨hAD, hdC₁D⟩) (by
        simp only [p1, NEChain.last_append]; exact jCD _ (hC₁sub cC₁.last_mem) _ cD.head_mem)
      let p3 := p2.append cB₁ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right hB₁sub hAB,
           (Finset.disjoint_of_subset_left hB₁sub hdBC₁).symm⟩,
         (Finset.disjoint_of_subset_left hB₁sub hBD).symm⟩) (by
        simp only [p2, NEChain.last_append]; exact (jBD _ (hB₁sub cB₁.head_mem) _ cD.last_mem).symm)
      let p4 := p3.append cC₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdAC₂, hC12⟩, hdC₂D.symm⟩,
         Finset.disjoint_of_subset_left hB₁sub hdBC₂⟩) (by
        simp only [p3, NEChain.last_append]; exact jBC _ (hB₁sub cB₁.last_mem) _ (hC₂sub cC₂.head_mem))
      let p5 := p4.append cB₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_of_subset_right hB₂sub hAB,
               (Finset.disjoint_of_subset_left hB₂sub hdBC₁).symm⟩,
             (Finset.disjoint_of_subset_left hB₂sub hBD).symm⟩,
           hB12⟩,
         (Finset.disjoint_of_subset_left hB₂sub hdBC₂).symm⟩) (by
        simp only [p4, NEChain.last_append]; exact (jBC _ (hB₂sub cB₂.head_mem) _ (hC₂sub cC₂.last_mem)).symm)
      refine ⟨p5.cast (by rw [← hCun, ← hBun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p5, p4, p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact cA.head_mem
      · simp only [p5, NEChain.last_cast, NEChain.last_append]; exact hB₂sub cB₂.last_mem
    · -- (2,1): `A₁ ++ C₁ ++ A₂ ++ D ++ C₂ ++ B`
      obtain ⟨cB⟩ := hcB
      have hA₁sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
      have hA₂sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
      let p1 := cA₁.append cC₁ (Finset.disjoint_of_subset_left hA₁sub hdAC₁)
        (jAC _ (hA₁sub cA₁.last_mem) _ (hC₁sub cC₁.head_mem))
      let p2 := p1.append cA₂ (Finset.disjoint_union_left.mpr
        ⟨hA12, (Finset.disjoint_of_subset_left hA₂sub hdAC₁).symm⟩) (by
        simp only [p1, NEChain.last_append]; exact (jAC _ (hA₂sub cA₂.head_mem) _ (hC₁sub cC₁.last_mem)).symm)
      let p3 := p2.append cD (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left hA₁sub hAD, hdC₁D⟩,
         Finset.disjoint_of_subset_left hA₂sub hAD⟩) (by
        simp only [p2, NEChain.last_append]; exact jAD _ (hA₂sub cA₂.last_mem) _ cD.head_mem)
      let p4 := p3.append cC₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_of_subset_left hA₁sub hdAC₂, hC12⟩,
           Finset.disjoint_of_subset_left hA₂sub hdAC₂⟩,
         hdC₂D.symm⟩) (by
        simp only [p3, NEChain.last_append]; exact (jCD _ (hC₂sub cC₂.head_mem) _ cD.last_mem).symm)
      let p5 := p4.append cB (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_of_subset_left hA₁sub hAB, hdBC₁.symm⟩,
             Finset.disjoint_of_subset_left hA₂sub hAB⟩,
           hBD.symm⟩,
         hdBC₂.symm⟩) (by
        simp only [p4, NEChain.last_append]; exact (jBC _ cB.head_mem _ (hC₂sub cC₂.last_mem)).symm)
      refine ⟨p5.cast (by rw [← hAun, ← hCun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p5, p4, p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact hA₁sub cA₁.head_mem
      · simp only [p5, NEChain.last_cast, NEChain.last_append]; exact cB.last_mem
    · -- (2,2): `A₁ ++ C₁ ++ A₂ ++ B₁ ++ C₂ ++ D ++ B₂`
      have hA₁sub : A₁ ⊆ A := hAun ▸ Finset.subset_union_left
      have hA₂sub : A₂ ⊆ A := hAun ▸ Finset.subset_union_right
      have hB₁sub : B₁ ⊆ B := hBun ▸ Finset.subset_union_left
      have hB₂sub : B₂ ⊆ B := hBun ▸ Finset.subset_union_right
      let p1 := cA₁.append cC₁ (Finset.disjoint_of_subset_left hA₁sub hdAC₁)
        (jAC _ (hA₁sub cA₁.last_mem) _ (hC₁sub cC₁.head_mem))
      let p2 := p1.append cA₂ (Finset.disjoint_union_left.mpr
        ⟨hA12, (Finset.disjoint_of_subset_left hA₂sub hdAC₁).symm⟩) (by
        simp only [p1, NEChain.last_append]; exact (jAC _ (hA₂sub cA₂.head_mem) _ (hC₁sub cC₁.last_mem)).symm)
      let p3 := p2.append cB₁ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hAB.mono hA₁sub hB₁sub,
           (Finset.disjoint_of_subset_left hB₁sub hdBC₁).symm⟩,
         hAB.mono hA₂sub hB₁sub⟩) (by
        simp only [p2, NEChain.last_append]; exact jAB _ (hA₂sub cA₂.last_mem) _ (hB₁sub cB₁.head_mem))
      let p4 := p3.append cC₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_of_subset_left hA₁sub hdAC₂, hC12⟩,
           Finset.disjoint_of_subset_left hA₂sub hdAC₂⟩,
         Finset.disjoint_of_subset_left hB₁sub hdBC₂⟩) (by
        simp only [p3, NEChain.last_append]; exact jBC _ (hB₁sub cB₁.last_mem) _ (hC₂sub cC₂.head_mem))
      let p5 := p4.append cD (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_of_subset_left hA₁sub hAD, hdC₁D⟩,
             Finset.disjoint_of_subset_left hA₂sub hAD⟩,
           Finset.disjoint_of_subset_left hB₁sub hBD⟩,
         hdC₂D⟩) (by
        simp only [p4, NEChain.last_append]; exact jCD _ (hC₂sub cC₂.last_mem) _ cD.head_mem)
      let p6 := p5.append cB₂ (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr
                ⟨hAB.mono hA₁sub hB₂sub,
                 (Finset.disjoint_of_subset_left hB₂sub hdBC₁).symm⟩,
               hAB.mono hA₂sub hB₂sub⟩,
             hB12⟩,
           (Finset.disjoint_of_subset_left hB₂sub hdBC₂).symm⟩,
         (Finset.disjoint_of_subset_left hB₂sub hBD).symm⟩) (by
        simp only [p5, NEChain.last_append]; exact (jBD _ (hB₂sub cB₂.head_mem) _ cD.last_mem).symm)
      refine ⟨p6.cast (by rw [← hAun, ← hBun, ← hCun]; ext v; simp; tauto), ?_, ?_⟩
      · simp only [p6, p5, p4, p3, p2, p1, NEChain.head_cast, NEChain.head_append]
        exact hA₁sub cA₁.head_mem
      · simp only [p6, NEChain.last_cast, NEChain.last_append]; exact hB₂sub cB₂.last_mem

private lemma inducedClaw_traceable_B3b
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G)
    {u₁ r₀ u₂ : α}
    (hu₁ : K.isBxy u₁) (hr₀ : K.isR r₀) (hu₁r₀ : G.Adj u₁ r₀) (hu₂ : K.isBxz u₂) :
    HasHamiltonianPath G := by
  classical
  have hu₂r₀ : G.Adj u₂ r₀ := K.Bxy_R_forces_Bxz_adj_R ht hu₁ hr₀ hu₂ hu₁r₀
  -- Every vertex in `B = Bxy ∪ Bxz ∪ Byz` sees `r₀`.
  have hB_adj_r₀ : ∀ w : α, K.isB w → G.Adj w r₀ := by
    intro w hw
    rcases hw with hxy | hxz | hyz
    · exact Bxz_R_forces_Bxy_adj_R K ht hu₂ hr₀ hxy hu₂r₀
    · exact K.Bxy_R_forces_Bxz_adj_R ht hu₁ hr₀ hxz hu₁r₀
    · exact Bxy_R_forces_Byz_adj_R K ht hu₁ hr₀ hyz hu₁r₀
  -- Every `r ∈ R` is equal or adjacent to `r₀`.
  have hR_eq_or_adj : ∀ r : α, K.isR r → r = r₀ ∨ G.Adj r r₀ := by
    intro r hr
    by_cases heq : r = r₀
    · exact Or.inl heq
    · obtain ⟨_, N_r, hr_in, _, hNrB, hNr2, _, hNrjoin, _, _⟩ := exists_R_component h2 ht K hr
      obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by omega : 0 < N_r.card)
      have hwB := hNrB w hwN
      exact Or.inr (K.r_common_neighbor_B ht hwB hr hr₀ heq (hNrjoin w hwN r hr_in) (hB_adj_r₀ w hwB))
  -- Complete join `B ↔ R`.
  have hB_adj_R : ∀ w r : α, K.isB w → K.isR r → G.Adj w r := by
    intro w r hw hr
    rcases hR_eq_or_adj r hr with rfl | hrr₀
    · exact hB_adj_r₀ w hw
    · exact K.r_module_B ht hw hr₀ hr (hB_adj_r₀ w hw) hrr₀.symm
  -- `Axy = Axz = Ayz = ∅`.
  have hnoAxy : ∀ w, ¬K.isAxy w := fun _ hw => Bxz_R_no_Axy K ht hu₂ hr₀ hw hu₂r₀
  have hnoAxz : ∀ w, ¬K.isAxz w := fun _ hw => K.Bxy_R_no_Axz ht hu₁ hr₀ hw hu₁r₀
  have hnoAyz : ∀ w, ¬K.isAyz w := fun _ hw => Bxy_R_no_Ayz K ht hu₁ hr₀ hw hu₁r₀
  -- Define the 9 pairwise-disjoint finsets partitioning `α`.
  let X : Finset α := insert K.x (Finset.univ.filter K.isCx)
  let Y : Finset α := insert K.y (Finset.univ.filter K.isCy)
  let Z : Finset α := insert K.z (Finset.univ.filter K.isCz)
  let Bxy : Finset α := Finset.univ.filter K.isBxy
  let Bxz : Finset α := Finset.univ.filter K.isBxz
  let Byz : Finset α := Finset.univ.filter K.isByz
  let R : Finset α := Finset.univ.filter K.isR
  let S : Finset α := Finset.univ.filter (fun v => K.isT v ∨ K.isU v)
  have hpart : ∀ v : α,
      v = K.c ∨ v ∈ X ∨ v ∈ Y ∨ v ∈ Z ∨ v ∈ Bxy ∨ v ∈ Bxz ∨ v ∈ Byz ∨ v ∈ R ∨ v ∈ S := by
    intro v
    rcases K.classify ht v with
      hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
    · rcases hK with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [R, hR]))))))))
    · exact (hnoAxy v hAxy).elim
    · exact (hnoAxz v hAxz).elim
    · exact (hnoAyz v hAyz).elim
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (by simp [hCx])))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem (by simp [hCy]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem (by simp [hCz])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Bxy, hBxy])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Bxz, hBxz]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [Byz, hByz])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [S, hT]))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [S, hU]))))))))
  -- Build `P_BR` spanning `Bxy ∪ Bxz ∪ Byz ∪ R` starting in `Bxy` and ending in `Bxz`.
  have hR_clq : G.IsClique (R : Set α) := fun r₁ hr₁ r₂ hr₂ hne =>
    K.r_common_neighbor_B ht (Or.inl hu₁) (Finset.mem_filter.mp hr₁).2
      (Finset.mem_filter.mp hr₂).2 hne
      (hB_adj_R u₁ r₁ (Or.inl hu₁) (Finset.mem_filter.mp hr₁).2)
      (hB_adj_R u₁ r₂ (Or.inl hu₁) (Finset.mem_filter.mp hr₂).2)
  obtain ⟨cBR, hBR_head, hBR_last⟩ := join4_chain Bxy Bxz Byz R
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h1).2.2.2.2 (Finset.mem_filter.mp h2).2.2.2.2)
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h1).2.2.2.2 (Finset.mem_filter.mp h2).2.2.2.2)
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.1)
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h1).2.2.2.1 (Finset.mem_filter.mp h2).2.2.2.1)
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.1)
    (Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.1)
    ⟨u₁, by simp [Bxy, hu₁]⟩ ⟨u₂, by simp [Bxz, hu₂]⟩ ⟨r₀, by simp [R, hr₀]⟩
    (fun I hI hind => K.alpha_le_two_Bxy ht (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind)
    (fun I hI hind => alpha_le_two_Bxz K ht (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind)
    (fun I hI hind => alpha_le_two_Byz K ht (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind)
    hR_clq
    (fun x hx y hy => K.adj_Bxy_Bxz ht (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    (fun x hx y hy => adj_Bxy_Byz K ht (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    (fun x hx y hy => hB_adj_R x y (Or.inl (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2)
    (fun x hx y hy => adj_Bxz_Byz K ht (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    (fun x hx y hy => hB_adj_R x y (Or.inr (Or.inl (Finset.mem_filter.mp hx).2)) (Finset.mem_filter.mp hy).2)
    (fun x hx y hy => hB_adj_R x y (Or.inr (Or.inr (Finset.mem_filter.mp hx).2)) (Finset.mem_filter.mp hy).2)
  -- Build chains for cliques `X`, `Y`, `Z`.
  obtain ⟨cX⟩ := NEChain.ofClique X ⟨K.x, Finset.mem_insert_self _ _⟩ (by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp hv').2.2.1.symm
    · exact (Finset.mem_filter.mp hu').2.2.1
    · exact K.adj_Cx_Cx ht (Finset.mem_filter.mp hu').2 (Finset.mem_filter.mp hv').2 hne)
  obtain ⟨cY⟩ := NEChain.ofClique Y ⟨K.y, Finset.mem_insert_self _ _⟩ (by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp hv').2.2.2.1.symm
    · exact (Finset.mem_filter.mp hu').2.2.2.1
    · exact adj_Cy_Cy K ht (Finset.mem_filter.mp hu').2 (Finset.mem_filter.mp hv').2 hne)
  obtain ⟨cZ⟩ := NEChain.ofClique Z ⟨K.z, Finset.mem_insert_self _ _⟩ (by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp hv').2.2.2.2.symm
    · exact (Finset.mem_filter.mp hu').2.2.2.2
    · exact adj_Cz_Cz K ht (Finset.mem_filter.mp hu').2 (Finset.mem_filter.mp hv').2 hne)
  -- Core chain `cCore := Y ++ P_BR ++ Z ++ [K.c] ++ X`!
  have hY_adj_Bxy : ∀ y ∈ Y, ∀ b ∈ Bxy, G.Adj y b := by
    intro y hy b hb
    have hb' := (Finset.mem_filter.mp hb).2
    rcases Finset.mem_insert.mp hy with rfl | hyCy
    · exact hb'.2.2.1.symm
    · exact (Bxy_R_adj_Cy K ht hb' hr₀ (Finset.mem_filter.mp hyCy).2 (hB_adj_r₀ b (Or.inl hb'))).symm
  have hBxz_adj_Z : ∀ b ∈ Bxz, ∀ z ∈ Z, G.Adj b z := by
    intro b hb z hz
    have hb' := (Finset.mem_filter.mp hb).2
    rcases Finset.mem_insert.mp hz with rfl | hzCz
    · exact hb'.2.2.2
    · exact Bxz_R_adj_Cz K ht hb' hr₀ (Finset.mem_filter.mp hzCz).2 (hB_adj_r₀ b (Or.inr (Or.inl hb')))
  have hZ_adj_c : ∀ z ∈ Z, G.Adj z K.c := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzCz
    · exact K.hcz.symm
    · exact (Finset.mem_filter.mp hzCz).2.1
  have hc_adj_X : ∀ x ∈ X, G.Adj K.c x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxCx
    · exact K.hcx
    · exact (Finset.mem_filter.mp hxCx).2.1.symm
  let c1 := cY.append cBR (by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bxy, Bxz, Byz, R] at hv2
    rcases Finset.mem_insert.mp hv1 with rfl | hcy
    · rcases hv2 with ((h | h) | h) | h
      · exact K.not_inK_of_isBxy h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isBxz h (Or.inr (Or.inr (Or.inl rfl)))
      · exact K.not_inK_of_isByz h (Or.inr (Or.inr (Or.inl rfl)))
      · exact h.1 (Or.inr (Or.inr (Or.inl rfl)))
    · have hcy' := (Finset.mem_filter.mp hcy).2
      rcases hv2 with ((h | h) | h) | h
      · exact hcy'.2.1 h.2.1
      · exact h.2.2.1 hcy'.2.2.1
      · exact hcy'.2.2.2 h.2.2.2
      · exact h.2.1 hcy'.1) (hY_adj_Bxy _ cY.last_mem _ hBR_head)
  let c2 := c1.append cZ (by
    refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Y, Bxy, Bxz, Byz, R] at hv1
    rcases Finset.mem_insert.mp hv2 with rfl | hcz
    · rcases hv1 with (h | h) | (((h | h) | h) | h)
      · exact K.hyz_ne h.symm
      · exact K.not_inK_of_isCy h (Or.inr (Or.inr (Or.inr rfl)))
      · exact K.not_inK_of_isBxy h (Or.inr (Or.inr (Or.inr rfl)))
      · exact K.not_inK_of_isBxz h (Or.inr (Or.inr (Or.inr rfl)))
      · exact K.not_inK_of_isByz h (Or.inr (Or.inr (Or.inr rfl)))
      · exact h.1 (Or.inr (Or.inr (Or.inr rfl)))
    · have hcz' := (Finset.mem_filter.mp hcz).2
      rcases hv1 with (rfl | h) | (((h | h) | h) | h)
      · exact K.not_inK_of_isCz hcz' (Or.inr (Or.inr (Or.inl rfl)))
      · exact hcz'.2.2.1 h.2.2.1
      · exact hcz'.2.1 h.2.1
      · exact hcz'.2.1 h.2.1
      · exact hcz'.2.2.1 h.2.2.1
      · exact h.2.1 hcz'.1) (by
    simp only [c1, NEChain.last_append]
    exact hBxz_adj_Z _ hBR_last _ cZ.head_mem)
  let c3 := c2.append (NEChain.singleton K.c) (by
    refine Finset.disjoint_singleton_right.mpr fun hc => ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Y, Z, Bxy, Bxz, Byz, R] at hc
    rcases hc with ((h | h) | (((h | h) | h) | h)) | (h | h)
    · exact K.hcy_ne h
    · exact K.not_inK_of_isCy h (Or.inl rfl)
    · exact K.not_inK_of_isBxy h (Or.inl rfl)
    · exact K.not_inK_of_isBxz h (Or.inl rfl)
    · exact K.not_inK_of_isByz h (Or.inl rfl)
    · exact h.1 (Or.inl rfl)
    · exact K.hcz_ne h
    · exact K.not_inK_of_isCz h (Or.inl rfl)) (by
    simp only [c2, NEChain.last_append, NEChain.head_singleton]
    exact hZ_adj_c _ cZ.last_mem)
  let cCore := c3.append cX (by
    refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, Y, Z, Bxy, Bxz, Byz, R] at hv1
    rcases Finset.mem_insert.mp hv2 with rfl | hcx
    · rcases hv1 with (((h | h) | (((h | h) | h) | h)) | (h | h)) | h
      · exact K.hxy_ne h
      · exact K.not_inK_of_isCy h (Or.inr (Or.inl rfl))
      · exact K.not_inK_of_isBxy h (Or.inr (Or.inl rfl))
      · exact K.not_inK_of_isBxz h (Or.inr (Or.inl rfl))
      · exact K.not_inK_of_isByz h (Or.inr (Or.inl rfl))
      · exact h.1 (Or.inr (Or.inl rfl))
      · exact K.hxz_ne h
      · exact K.not_inK_of_isCz h (Or.inr (Or.inl rfl))
      · exact K.hcx_ne h.symm
    · have hcx' := (Finset.mem_filter.mp hcx).2
      rcases hv1 with (((rfl | h) | (((h | h) | h) | h)) | (rfl | h)) | rfl
      · exact K.not_inK_of_isCx hcx' (Or.inr (Or.inr (Or.inl rfl)))
      · exact hcx'.2.2.1 h.2.2.1
      · exact hcx'.2.2.1 h.2.2.1
      · exact hcx'.2.2.2 h.2.2.2
      · exact hcx'.2.2.1 h.2.2.1
      · exact h.2.1 hcx'.1
      · exact K.not_inK_of_isCx hcx' (Or.inr (Or.inr (Or.inr rfl)))
      · exact hcx'.2.2.2 h.2.2.2
      · exact K.not_inK_of_isCx hcx' (Or.inl rfl)) (by
    simp only [c3, NEChain.last_append, NEChain.last_singleton]
    exact hc_adj_X _ cX.head_mem)
  -- Attach `S = T ∪ U` (with `α(S) ≤ 2` and `S ↔ X, Y`).
  have hS_adj_X : ∀ s ∈ S, ∀ x ∈ X, G.Adj s x := by
    intro s hs x hx
    have hs' := (Finset.mem_filter.mp hs).2
    rcases Finset.mem_insert.mp hx with rfl | hxCx
    · exact hs'.elim (fun h => h.2.2.1) (fun h => h.2.1)
    · exact hs'.elim (fun h => (K.adj_Cx_T ht (Finset.mem_filter.mp hxCx).2 h).symm)
        (fun h => (K.adj_Cx_U ht (Finset.mem_filter.mp hxCx).2 h).symm)
  have hS_adj_Y : ∀ s ∈ S, ∀ y ∈ Y, G.Adj s y := by
    intro s hs y hy
    have hs' := (Finset.mem_filter.mp hs).2
    rcases Finset.mem_insert.mp hy with rfl | hyCy
    · exact hs'.elim (fun h => h.2.2.2.1) (fun h => h.2.2.1)
    · exact hs'.elim (fun h => (adj_Cy_T K ht (Finset.mem_filter.mp hyCy).2 h).symm)
        (fun h => (adj_Cy_U K ht (Finset.mem_filter.mp hyCy).2 h).symm)
  have hdisj_Core_S : Disjoint ((((Y ∪ (((Bxy ∪ Bxz) ∪ Byz) ∪ R)) ∪ Z) ∪ {K.c}) ∪ X) S := by
    refine Finset.disjoint_right.mpr fun v hvS hvC => ?_
    have hs' := (Finset.mem_filter.mp hvS).2
    have hvx : G.Adj v K.x := hs'.elim (fun h => h.2.2.1) (fun h => h.2.1)
    have hvy : G.Adj v K.y := hs'.elim (fun h => h.2.2.2.1) (fun h => h.2.2.1)
    have hvz : G.Adj v K.z := hs'.elim (fun h => h.2.2.2.2) (fun h => h.2.2.2)
    have hvK : ¬K.inK v := hs'.elim K.not_inK_of_isT K.not_inK_of_isU
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, X, Y, Z, Bxy, Bxz, Byz, R] at hvC
    rcases hvC with ((((rfl | h) | (((h | h) | h) | h)) | (rfl | h)) | rfl) | (rfl | h)
    · exact hvK (Or.inr (Or.inr (Or.inl rfl)))
    · exact h.2.1 hvx
    · exact h.2.2.2 hvz
    · exact h.2.2.1 hvy
    · exact h.2.1 hvx
    · exact h.2.2.1 hvx
    · exact hvK (Or.inr (Or.inr (Or.inr rfl)))
    · exact h.2.1 hvx
    · exact hvK (Or.inl rfl)
    · exact hvK (Or.inr (Or.inl rfl))
    · exact h.2.2.1 hvy
  have hαS : ∀ I : Finset α, I ⊆ S → G.IsIndepSet (I : Set α) → I.card ≤ 2 :=
    fun I hI hind => K.Bxy_R_alpha_le_two_TU ht hu₁ hr₀ hu₁r₀
      (fun v hv => (Finset.mem_filter.mp (hI hv)).2) hind
  have hCore_head : cCore.head = cY.head := by
    simp [cCore, c3, c2, c1, NEChain.head_append]
  have hCore_last : cCore.last = cX.last := by
    simp [cCore, NEChain.last_append]
  by_cases hSne : S.Nonempty
  · rcases alpha_le_two_partition S hSne hαS with
      ⟨L_S, hSnd, hSch, hSmem⟩ | ⟨S₁, S₂, hS₁ne, hS₂ne, hSdisj, hSun, hS₁clq, hS₂clq⟩
    · let cFinal := cCore.appendOpt L_S hSnd hSch hSmem hdisj_Core_S (fun s hs => by
        rw [hCore_last]; exact (hS_adj_X s hs cX.last cX.last_mem).symm)
      refine cFinal.toHamiltonianPath (fun v => ?_)
      simp only [Finset.mem_union, Finset.mem_singleton]
      rcases hpart v with rfl | hX | hY | hZ | hxy | hxz | hyz | hR | hS
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr hX)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hY))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hZ)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hxy)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hxz)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hyz))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hR)))))
      · exact Or.inr hS
    · obtain ⟨cS₁⟩ := NEChain.ofClique S₁ hS₁ne hS₁clq
      obtain ⟨cS₂⟩ := NEChain.ofClique S₂ hS₂ne hS₂clq
      have hS₁sub : S₁ ⊆ S := hSun ▸ Finset.subset_union_left
      have hS₂sub : S₂ ⊆ S := hSun ▸ Finset.subset_union_right
      let cL := cS₁.append cCore (Finset.disjoint_of_subset_right hS₁sub hdisj_Core_S).symm (by
        rw [hCore_head]; exact hS_adj_Y _ (hS₁sub cS₁.last_mem) _ cY.head_mem)
      let cFinal := cL.append cS₂ (Finset.disjoint_union_left.mpr
        ⟨hSdisj, Finset.disjoint_of_subset_right hS₂sub hdisj_Core_S⟩) (by
        simp only [cL, NEChain.last_append, hCore_last]
        exact (hS_adj_X _ (hS₂sub cS₂.head_mem) _ cX.last_mem).symm)
      refine cFinal.toHamiltonianPath (fun v => ?_)
      simp only [Finset.mem_union, Finset.mem_singleton]
      rcases hpart v with rfl | hX | hY | hZ | hxy | hxz | hyz | hR | hS
      · exact Or.inl (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inl (Or.inr (Or.inr hX))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hY)))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hZ))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hxy))))))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hxz))))))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hyz)))))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hR))))))
      · rw [← hSun, Finset.mem_union] at hS
        rcases hS with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine cCore.toHamiltonianPath (fun v => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hpart v with rfl | hX | hY | hZ | hxy | hxz | hyz | hR | hS
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hX
    · exact Or.inl (Or.inl (Or.inl (Or.inl hY)))
    · exact Or.inl (Or.inl (Or.inr hZ))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hxy))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hxz))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hyz)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hR))))
    · rw [hSne] at hS; simp at hS

/-! ### 6. Step 2b: Subcase B3a (Single-Bucket `R`-Component Contraction) -/

private lemma inducedClaw_traceable_B3a.{u}
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G)
    {r₀ : α} (hr₀ : K.isR r₀)
    (hnoBxz : ∀ w : α, ¬K.isBxz w) (hnoByz : ∀ w : α, ¬K.isByz w)
    (ih : ∀ {β : Type u} [Fintype β] [DecidableEq β] [Nontrivial β] (H : SimpleGraph β),
      Fintype.card β < Fintype.card α →
      2 ≤ vertexConnectivity H →
      largestInducedTreeSize H ≤ 4 →
      Claw H →
      HasHamiltonianPath H) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨R₁, N₁, hr₀R₁, hR₁_isR, hN₁_isB, hN₁_card, hR₁_clq, hjoin, hR₁_bdry, hN₁_only_R₁⟩ :=
    exists_R_component h2 ht K hr₀
  have hN₁_Bxy : ∀ u ∈ N₁, K.isBxy u := by
    intro u hu
    rcases hN₁_isB u hu with hxy | hxz | hyz
    · exact hxy
    · exact (hnoBxz u hxz).elim
    · exact (hnoByz u hyz).elim
  have hdisj_NR : Disjoint N₁ R₁ := Finset.disjoint_left.mpr fun v hvN hvR =>
    (hR₁_isR v hvR).2.1 (hN₁_Bxy v hvN).1
  let D₁ : Finset α := N₁ ∪ R₁
  obtain ⟨cD, hd_mem, hq_mem⟩ := bridge_alpha2_with_clique N₁ R₁ hdisj_NR hN₁_card
    (fun I hI hind => K.alpha_le_two_Bxy ht (fun v hv => hN₁_Bxy v (hI hv)) hind)
    ⟨r₀, hr₀R₁⟩ hR₁_clq hjoin
  set d : α := cD.head
  have hd_Bxy : K.isBxy d := hN₁_Bxy d hd_mem
  have hd_r₀ : G.Adj d r₀ := hjoin d hd_mem r₀ hr₀R₁
  -- Exact Module Property of `N₁` relative to `α \ D₁`:
  have hmod : ∀ u ∈ N₁, ∀ w : α, w ∉ D₁ → (G.Adj u w ↔ G.Adj d w) := by
    intro u hu w hwD
    have huBxy : K.isBxy u := hN₁_Bxy u hu
    have hur₀ : G.Adj u r₀ := hjoin u hu r₀ hr₀R₁
    have hwN : w ∉ N₁ := fun h => hwD (Finset.mem_union_left R₁ h)
    have hwR : w ∉ R₁ := fun h => hwD (Finset.mem_union_right N₁ h)
    rcases K.classify ht w with
      hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
    · rcases hK with rfl | rfl | rfl | rfl
      · exact iff_of_true huBxy.1 hd_Bxy.1
      · exact iff_of_true huBxy.2.1 hd_Bxy.2.1
      · exact iff_of_true huBxy.2.2.1 hd_Bxy.2.2.1
      · exact iff_of_false huBxy.2.2.2 hd_Bxy.2.2.2
    · exact iff_of_false (fun h => hwR (hN₁_only_R₁ u hu w hR h))
        (fun h => hwR (hN₁_only_R₁ d hd_mem w hR h))
    · exact iff_of_false (K.Bxy_R_not_adj_Axy ht huBxy hr₀ hAxy hur₀)
        (K.Bxy_R_not_adj_Axy ht hd_Bxy hr₀ hAxy hd_r₀)
    · exact (K.Bxy_R_no_Axz ht hd_Bxy hr₀ hAxz hd_r₀).elim
    · exact (Bxy_R_no_Ayz K ht hd_Bxy hr₀ hAyz hd_r₀).elim
    · exact iff_of_true (K.Bxy_R_adj_Cx ht huBxy hr₀ hCx hur₀)
        (K.Bxy_R_adj_Cx ht hd_Bxy hr₀ hCx hd_r₀)
    · exact iff_of_true (Bxy_R_adj_Cy K ht huBxy hr₀ hCy hur₀)
        (Bxy_R_adj_Cy K ht hd_Bxy hr₀ hCy hd_r₀)
    · exact iff_of_false (K.Bxy_R_not_adj_Cz ht huBxy hr₀ hCz hur₀)
        (K.Bxy_R_not_adj_Cz ht hd_Bxy hr₀ hCz hd_r₀)
    · have hnwr₀ : ¬G.Adj w r₀ := by
        intro hwr₀
        rcases hR₁_bdry r₀ hr₀R₁ w hwr₀.symm with hwR' | hwN'
        · exact hwR hwR'
        · exact hwN hwN'
      exact iff_of_true (K.Bxy_R_adj_Bxy_not_R ht huBxy hr₀ hBxy hur₀ hnwr₀)
        (K.Bxy_R_adj_Bxy_not_R ht hd_Bxy hr₀ hBxy hd_r₀ hnwr₀)
    · exact (hnoBxz w hBxz).elim
    · exact (hnoByz w hByz).elim
    · exact iff_of_true (K.Bxy_R_adj_T ht huBxy hr₀ hT hur₀)
        (K.Bxy_R_adj_T ht hd_Bxy hr₀ hT hd_r₀)
    · exact iff_of_true (K.Bxy_R_adj_U ht huBxy hr₀ hU hur₀)
        (K.Bxy_R_adj_U ht hd_Bxy hr₀ hU hd_r₀)
  -- Contract `D₁` to the single vertex `d`.
  let V' : Finset α := insert d (Finset.univ \ D₁)
  have hmem_V' : ∀ v : α, v ∈ V' ↔ v = d ∨ v ∉ D₁ := by
    intro v; simp [V']
  have hd_in_D₁ : d ∈ D₁ := Finset.mem_union_left R₁ hd_mem
  have hd_in_V' : d ∈ V' := (hmem_V' d).mpr (Or.inl rfl)
  have hK_not_D₁ : ∀ v : α, K.inK v → v ∉ D₁ := by
    intro v hvK hvD
    rcases Finset.mem_union.mp hvD with hvN | hvR
    · exact K.not_inK_of_isBxy (hN₁_Bxy v hvN) hvK
    · exact (hR₁_isR v hvR).1 hvK
  have hc_V' : K.c ∈ V' := (hmem_V' K.c).mpr (Or.inr (hK_not_D₁ K.c (Or.inl rfl)))
  have hx_V' : K.x ∈ V' := (hmem_V' K.x).mpr (Or.inr (hK_not_D₁ K.x (Or.inr (Or.inl rfl))))
  have hy_V' : K.y ∈ V' := (hmem_V' K.y).mpr (Or.inr (hK_not_D₁ K.y (Or.inr (Or.inr (Or.inl rfl)))))
  have hz_V' : K.z ∈ V' := (hmem_V' K.z).mpr (Or.inr (hK_not_D₁ K.z (Or.inr (Or.inr (Or.inr rfl)))))
  let G' : SimpleGraph ↥(V' : Set α) := G.induce (V' : Set α)
  let K' : Claw G' :=
    { c := ⟨K.c, hc_V'⟩, x := ⟨K.x, hx_V'⟩, y := ⟨K.y, hy_V'⟩, z := ⟨K.z, hz_V'⟩
      hxy_ne := fun h => K.hxy_ne (congrArg Subtype.val h)
      hxz_ne := fun h => K.hxz_ne (congrArg Subtype.val h)
      hyz_ne := fun h => K.hyz_ne (congrArg Subtype.val h)
      hcx := K.hcx, hcy := K.hcy, hcz := K.hcz
      hnxy := K.hnxy, hnxz := K.hnxz, hnyz := K.hnyz }
  have hcard_V' : Fintype.card ↥(V' : Set α) = V'.card := by
    simp [Fintype.card_subtype]
  have hV'_ge4 : 4 ≤ Fintype.card ↥(V' : Set α) := by
    rw [hcard_V']
    have hsub : ({K.c, K.x, K.y, K.z} : Finset α) ⊆ V' := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({K.c, K.x, K.y, K.z} : Finset α).card = 4 := by
      simp [K.hcx_ne, K.hcy_ne, K.hcz_ne, K.hxy_ne, K.hxz_ne, K.hyz_ne]
    exact hcard4 ▸ Finset.card_le_card hsub
  have hNontriv' : Nontrivial ↥(V' : Set α) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hV'_lt : Fintype.card ↥(V' : Set α) < Fintype.card α := by
    rw [hcard_V']
    have hr₀_not_V' : r₀ ∉ V' := by
      rw [hmem_V']
      rintro (heq | hnotD)
      · exact (hR₁_isR r₀ hr₀R₁).2.1 (heq ▸ hd_Bxy.1)
      · exact hnotD (Finset.mem_union_right N₁ hr₀R₁)
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => hr₀_not_V' (h ▸ Finset.mem_univ r₀)))
  have ht' : largestInducedTreeSize G' ≤ 4 :=
    (largestInducedTreeSize_induce_le G (V' : Set α)).trans ht
  -- Prove `2 ≤ vertexConnectivity G'`.
  have h2' : 2 ≤ vertexConnectivity G' := by
    refine card_le_vertexConnectivity_of_forall_connected (by omega) (fun S' hS'card => ?_)
    by_cases hdS' : (⟨d, hd_in_V'⟩ : ↥(V' : Set α)) ∈ S'
    · -- `S' = {⟨d, hd_in_V'⟩}`: every vertex in `V' \ {d} = α \ D₁` reaches `K.c`.
      have hS'_eq : S' = {⟨d, hd_in_V'⟩} := by
        have h1 : S'.card = 1 := by
          have := Finset.one_le_card.mpr (⟨⟨d, hd_in_V'⟩, hdS'⟩ : S'.Nonempty)
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hxd : (⟨d, hd_in_V'⟩ : ↥(V' : Set α)) = x := by
          simpa [hx] using hdS'
        rw [hx, ← hxd]
      have hmem_compl : ∀ (v : ↥(V' : Set α)), v ∉ S' ↔ v.1 ∉ D₁ := by
        intro v
        rw [hS'_eq, Finset.mem_singleton]
        constructor
        · intro hne
          rcases (hmem_V' v.1).mp v.2 with heq | hnotD
          · exact (hne (Subtype.ext heq)).elim
          · exact hnotD
        · intro hnotD heq
          exact hnotD (congrArg Subtype.val heq ▸ hd_in_D₁)
      have hc_not_S' : (⟨K.c, hc_V'⟩ : ↥(V' : Set α)) ∉ S' :=
        (hmem_compl ⟨K.c, hc_V'⟩).mpr (hK_not_D₁ K.c (Or.inl rfl))
      have hx_not_S' : (⟨K.x, hx_V'⟩ : ↥(V' : Set α)) ∉ S' :=
        (hmem_compl ⟨K.x, hx_V'⟩).mpr (hK_not_D₁ K.x (Or.inr (Or.inl rfl)))
      have hy_not_S' : (⟨K.y, hy_V'⟩ : ↥(V' : Set α)) ∉ S' :=
        (hmem_compl ⟨K.y, hy_V'⟩).mpr (hK_not_D₁ K.y (Or.inr (Or.inr (Or.inl rfl))))
      have hz_not_S' : (⟨K.z, hz_V'⟩ : ↥(V' : Set α)) ∉ S' :=
        (hmem_compl ⟨K.z, hz_V'⟩).mpr (hK_not_D₁ K.z (Or.inr (Or.inr (Or.inr rfl))))
      let H := G'.induce ((S' : Set ↥(V' : Set α))ᶜ)
      let vc : ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨⟨K.c, hc_V'⟩, hc_not_S'⟩
      let vx : ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨⟨K.x, hx_V'⟩, hx_not_S'⟩
      let vy : ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨⟨K.y, hy_V'⟩, hy_not_S'⟩
      let vz : ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨⟨K.z, hz_V'⟩, hz_not_S'⟩
      have hreach_c : ∀ v : ↥((S' : Set ↥(V' : Set α))ᶜ), H.Reachable v vc := by
        intro v
        have hv_notD : v.1.1 ∉ D₁ := (hmem_compl v.1).mp v.2
        have hstep_x : G.Adj v.1.1 K.x → H.Reachable v vc := fun h =>
          (show H.Adj v vx from h).reachable.trans (show H.Adj vx vc from K.hcx.symm).reachable
        have hstep_y : G.Adj v.1.1 K.y → H.Reachable v vc := fun h =>
          (show H.Adj v vy from h).reachable.trans (show H.Adj vy vc from K.hcy.symm).reachable
        have hstep_c : G.Adj v.1.1 K.c → H.Reachable v vc := fun h =>
          (show H.Adj v vc from h).reachable
        rcases K.classify ht v.1.1 with
          hK | hR | hAxy | hAxz | hAyz | hCx | hCy | hCz | hBxy | hBxz | hByz | hT | hU
        · rcases hK with h | h | h | h
          · have : v = vc := Subtype.ext (Subtype.ext h)
            rw [this]
          · have : v = vx := Subtype.ext (Subtype.ext h)
            rw [this]; exact (show H.Adj vx vc from K.hcx.symm).reachable
          · have : v = vy := Subtype.ext (Subtype.ext h)
            rw [this]; exact (show H.Adj vy vc from K.hcy.symm).reachable
          · have : v = vz := Subtype.ext (Subtype.ext h)
            rw [this]; exact (show H.Adj vz vc from K.hcz.symm).reachable
        · -- `v.1.1 ∈ R \ R₁`: find a neighbor `u ∈ B \ N₁ ⊆ α \ D₁`!
          obtain ⟨_, N_v, hv_in, _, hNvB, hNv2, _, hNvjoin, _, _⟩ := exists_R_component h2 ht K hR
          obtain ⟨u, huN⟩ := Finset.card_pos.mp (by omega : 0 < N_v.card)
          have huB := hNvB u huN
          have huv : G.Adj u v.1.1 := hNvjoin u huN v.1.1 hv_in
          have hu_notD : u ∉ D₁ := by
            intro huD
            rcases Finset.mem_union.mp huD with huN₁ | huR₁
            · exact hv_notD (Finset.mem_union_right N₁ (hN₁_only_R₁ u huN₁ v.1.1 hR huv))
            · exact (hR₁_isR u huR₁).2.1 (huB.elim (fun h => h.1) (fun h => h.elim (fun h' => h'.1) (fun h' => h'.1)))
          have hu_V' : u ∈ V' := (hmem_V' u).mpr (Or.inr hu_notD)
          let vu : ↥((S' : Set ↥(V' : Set α))ᶜ) :=
            ⟨⟨u, hu_V'⟩, (hmem_compl ⟨u, hu_V'⟩).mpr hu_notD⟩
          have huc : G.Adj u K.c :=
            huB.elim (fun h => h.1) (fun h => h.elim (fun h' => h'.1) (fun h' => h'.1))
          exact (show H.Adj v vu from huv.symm).reachable.trans
            (show H.Adj vu vc from huc).reachable
        · exact hstep_x hAxy.2.1
        · exact hstep_x hAxz.2.1
        · exact hstep_y hAyz.2.2.1
        · exact hstep_c hCx.1
        · exact hstep_c hCy.1
        · exact hstep_c hCz.1
        · exact hstep_c hBxy.1
        · exact hstep_c hBxz.1
        · exact hstep_c hByz.1
        · exact hstep_x hT.2.2.1
        · exact hstep_c hU.1
      have : Nonempty ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨vc⟩
      exact ⟨fun a b => (hreach_c a).trans (hreach_c b).symm⟩
    · -- `⟨d, hd_in_V'⟩ ∉ S'`: project walks from `G - S` (where `S = S'.image Subtype.val`).
      let S : Finset α := S'.image Subtype.val
      have hScard : S.card < vertexConnectivity G := by
        have hle : S.card ≤ S'.card := Finset.card_image_le
        omega
      have hconnS := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) hScard
      let H := G'.induce ((S' : Set ↥(V' : Set α))ᶜ)
      let π : ↥((S : Set α)ᶜ) → ↥((S' : Set ↥(V' : Set α))ᶜ) := fun x =>
        if hxD : x.1 ∈ D₁ then ⟨⟨d, hd_in_V'⟩, hdS'⟩
        else ⟨⟨x.1, (hmem_V' x.1).mpr (Or.inr hxD)⟩, fun hxS' =>
          x.2 (Finset.mem_image.mpr ⟨_, hxS', rfl⟩)⟩
      have hπ_adj : ∀ {x y : ↥((S : Set α)ᶜ)},
          (G.induce ((S : Set α)ᶜ)).Adj x y → H.Reachable (π x) (π y) := by
        intro x y hxy
        by_cases hxD : x.1 ∈ D₁ <;> by_cases hyD : y.1 ∈ D₁
        · simp [π, hxD, hyD]
        · have hxN : x.1 ∈ N₁ := by
            rcases Finset.mem_union.mp hxD with hxN | hxR
            · exact hxN
            · rcases hR₁_bdry x.1 hxR y.1 hxy with hyR | hyN
              · exact (hyD (Finset.mem_union_right N₁ hyR)).elim
              · exact (hyD (Finset.mem_union_left R₁ hyN)).elim
          have hdy : G.Adj d y.1 := (hmod x.1 hxN y.1 hyD).mp hxy
          have hadj : H.Adj (π x) (π y) := by simpa [π, hxD, hyD, H, G'] using hdy
          exact hadj.reachable
        · have hyN : y.1 ∈ N₁ := by
            rcases Finset.mem_union.mp hyD with hyN | hyR
            · exact hyN
            · rcases hR₁_bdry y.1 hyR x.1 hxy.symm with hxR | hxN
              · exact (hxD (Finset.mem_union_right N₁ hxR)).elim
              · exact (hxD (Finset.mem_union_left R₁ hxN)).elim
          have hxd : G.Adj x.1 d := ((hmod y.1 hyN x.1 hxD).mp hxy.symm).symm
          have hadj : H.Adj (π x) (π y) := by simpa [π, hxD, hyD, H, G'] using hxd
          exact hadj.reachable
        · have hadj : H.Adj (π x) (π y) := by simpa [π, hxD, hyD, H, G'] using hxy
          exact hadj.reachable
      have hπ_walk : ∀ {x y : ↥((S : Set α)ᶜ)},
          (G.induce ((S : Set α)ᶜ)).Walk x y → H.Reachable (π x) (π y) := by
        intro x y p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q ih => exact (hπ_adj hxy).trans ih
      have hπ_id : ∀ (a : ↥((S' : Set ↥(V' : Set α))ᶜ)),
          ∃ (haS : a.1.1 ∉ S), π ⟨a.1.1, haS⟩ = a := by
        intro a
        have haS : a.1.1 ∉ S := by
          intro hmem
          obtain ⟨x, hxS', hxval⟩ := Finset.mem_image.mp hmem
          exact a.2 (Subtype.ext hxval ▸ hxS')
        refine ⟨haS, ?_⟩
        by_cases haD : a.1.1 ∈ D₁
        · have had : a.1.1 = d := by
            rcases (hmem_V' a.1.1).mp a.1.2 with heq | hnotD
            · exact heq
            · exact (hnotD haD).elim
          apply Subtype.ext; apply Subtype.ext
          simp [π, hd_in_D₁, had]
        · apply Subtype.ext; apply Subtype.ext
          simp [π, haD]
      have : Nonempty ↥((S' : Set ↥(V' : Set α))ᶜ) := ⟨⟨⟨d, hd_in_V'⟩, hdS'⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨haS, haeq⟩ := hπ_id a
      obtain ⟨hbS, hbeq⟩ := hπ_id b
      obtain ⟨p⟩ := hconnS ⟨a.1.1, haS⟩ ⟨b.1.1, hbS⟩
      rw [← haeq, ← hbeq]
      exact hπ_walk p
  -- Apply the strong induction hypothesis to `G'`.
  obtain ⟨a', b', walk', hham'⟩ := ih G' hV'_lt h2' ht' K'
  let L' : List ↥(V' : Set α) := walk'.support
  have hL'_count : ∀ v : ↥(V' : Set α), L'.count v = 1 := fun v => by
    convert hham' v
  have hL'_nd : L'.Nodup :=
    List.nodup_iff_count_le_one.mpr (fun v => by rw [hL'_count v])
  have hL'_ch : L'.IsChain G'.Adj := isChain_walk_support walk'
  have hL'_cov : ∀ v : ↥(V' : Set α), v ∈ L' := fun v =>
    List.count_pos_iff.mp (by rw [hL'_count v]; omega)
  let M : List α := L'.map Subtype.val
  have hM_nd : M.Nodup := hL'_nd.map Subtype.val_injective
  have hM_ch : M.IsChain G.Adj := by
    have : ∀ (xs : List ↥(V' : Set α)), xs.IsChain G'.Adj → (xs.map Subtype.val).IsChain G.Adj := by
      intro xs
      induction xs with
      | nil => intro _; exact List.isChain_nil
      | cons x t ih =>
        cases t with
        | nil => intro _; exact List.isChain_singleton _
        | cons y s =>
          intro h
          have ⟨hxy, hys⟩ := List.isChain_cons_cons.mp h
          exact List.isChain_cons_cons.mpr ⟨hxy, ih hys⟩
    exact this L' hL'_ch
  have hM_mem : ∀ v : α, v ∈ M ↔ v ∈ V' := by
    intro v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact x.2
    · intro hv
      exact List.mem_map.mpr ⟨⟨v, hv⟩, hL'_cov ⟨v, hv⟩, rfl⟩
  -- Split `M = M₁ ++ d :: M₂` and replace `d` with `cD.list`!
  obtain ⟨M₁, M₂, hMsplit⟩ := List.append_of_mem ((hM_mem d).mpr hd_in_V')
  have hMsplit_nd := List.nodup_append.mp (hMsplit ▸ hM_nd)
  have hd_M₂_nd := List.nodup_cons.mp hMsplit_nd.2.1
  have hM₁_not_D₁ : ∀ x ∈ M₁, x ∉ D₁ := by
    intro x hx
    have hxM : x ∈ M := hMsplit ▸ List.mem_append_left _ hx
    have hxd : x ≠ d := fun h => hMsplit_nd.2.2 x hx d List.mem_cons_self h
    rcases (hmem_V' x).mp ((hM_mem x).mp hxM) with rfl | hnotD
    · exact (hxd rfl).elim
    · exact hnotD
  have hM₂_not_D₁ : ∀ x ∈ M₂, x ∉ D₁ := by
    intro x hx
    have hxM : x ∈ M := hMsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hxd : x ≠ d := fun h => hd_M₂_nd.1 (h ▸ hx)
    rcases (hmem_V' x).mp ((hM_mem x).mp hxM) with rfl | hnotD
    · exact (hxd rfl).elim
    · exact hnotD
  have hM₁_ch : M₁.IsChain G.Adj := isChain_of_append_left (hMsplit ▸ hM_ch)
  have hdM₂_ch : (d :: M₂).IsChain G.Adj := isChain_of_append_right (hMsplit ▸ hM_ch)
  have hM₂_ch : M₂.IsChain G.Adj := isChain_of_append_right (L₁ := [d]) hdM₂_ch
  have hM₁D_ch : (M₁ ++ cD.list).IsChain G.Adj := by
    refine chain_append hM₁_ch cD.chain (fun hM₁ne _ => ?_)
    have hadj_d : G.Adj (M₁.getLast hM₁ne) d :=
      adj_of_isChain_append (hMsplit ▸ hM_ch) hM₁ne (List.cons_ne_nil _ _)
    exact hadj_d
  have hFinal_ch : ((M₁ ++ cD.list) ++ M₂).IsChain G.Adj := by
    refine chain_append hM₁D_ch hM₂_ch (fun hne₁ hM₂ne => ?_)
    rw [List.getLast_append_of_ne_nil hne₁ cD.ne_nil]
    have hadj_d : G.Adj d (M₂.head hM₂ne) :=
      adj_of_isChain_append (L₁ := [d]) hdM₂_ch (List.cons_ne_nil _ _) hM₂ne
    exact (hmod cD.last hq_mem (M₂.head hM₂ne) (hM₂_not_D₁ _ (List.head_mem hM₂ne))).mpr hadj_d
  have hM₁D_nd : (M₁ ++ cD.list).Nodup :=
    List.nodup_append.mpr ⟨hMsplit_nd.1, cD.nodup, fun x hx y hy hxy =>
      hM₁_not_D₁ x hx (hxy ▸ (cD.mem y).mp hy)⟩
  have hFinal_nd : ((M₁ ++ cD.list) ++ M₂).Nodup := by
    refine List.nodup_append.mpr ⟨hM₁D_nd, hd_M₂_nd.2, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.mp hx with hx₁ | hxD
    · exact hMsplit_nd.2.2 x hx₁ x (List.mem_cons_of_mem _ hy) rfl
    · exact hM₂_not_D₁ x hy ((cD.mem x).mp hxD)
  have hFinal_cov : ∀ v : α, v ∈ (M₁ ++ cD.list) ++ M₂ := by
    intro v
    by_cases hvD : v ∈ D₁
    · exact List.mem_append_left M₂ (List.mem_append_right M₁ ((cD.mem v).mpr hvD))
    · have hvM : v ∈ M := (hM_mem v).mpr ((hmem_V' v).mpr (Or.inr hvD))
      rw [hMsplit] at hvM
      rcases List.mem_append.mp hvM with hv₁ | hvd₂
      · exact List.mem_append_left M₂ (List.mem_append_left cD.list hv₁)
      · rcases List.mem_cons.mp hvd₂ with rfl | hv₂
        · exact (hvD hd_in_D₁).elim
        · exact List.mem_append_right _ hv₂
  exact hasHamiltonianPath_of_chain ((M₁ ++ cD.list) ++ M₂) hFinal_nd hFinal_ch hFinal_cov

/-! ### 7. Unified `R ≠ ∅` Dispatch and Headline Theorem -/

private lemma inducedClaw_traceable_R_nonempty.{u}
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G)
    (hRne : ∃ r : α, K.isR r)
    (ih : ∀ {β : Type u} [Fintype β] [DecidableEq β] [Nontrivial β] (H : SimpleGraph β),
      Fintype.card β < Fintype.card α →
      2 ≤ vertexConnectivity H →
      largestInducedTreeSize H ≤ 4 →
      Claw H →
      HasHamiltonianPath H) :
    HasHamiltonianPath G := by
  obtain ⟨r₀, hr₀⟩ := hRne
  obtain ⟨_, N₁, hr₀R₁, _, hN₁_isB, hN₁_card, _, hjoin, _, _⟩ := exists_R_component h2 ht K hr₀
  obtain ⟨u₁, hu₁N⟩ := Finset.card_pos.mp (by omega : 0 < N₁.card)
  have hu₁r₀ : G.Adj u₁ r₀ := hjoin u₁ hu₁N r₀ hr₀R₁
  -- Permute `(x, y, z)` so that `u₁ ∈ Bxy` (all permutations preserve `isR r₀`).
  have hnorm : ∃ K' : Claw G, K'.isBxy u₁ ∧ K'.isR r₀ := by
    rcases hN₁_isB u₁ hu₁N with hxy | hxz | hyz
    · exact ⟨K, hxy, hr₀⟩
    · exact ⟨K.swapYZ, ⟨hxz.1, hxz.2.1, hxz.2.2.2, hxz.2.2.1⟩, (isR_swapYZ K).mpr hr₀⟩
    · exact ⟨K.rot, ⟨hyz.1, hyz.2.2.1, hyz.2.2.2, hyz.2.1⟩, (isR_rot K).mpr hr₀⟩
  obtain ⟨K', hu₁', hr₀'⟩ := hnorm
  by_cases hBxz : ∃ u₂ : α, K'.isBxz u₂
  · obtain ⟨u₂, hu₂⟩ := hBxz
    exact inducedClaw_traceable_B3b G h2 ht K' hu₁' hr₀' hu₁r₀ hu₂
  · by_cases hByz : ∃ u₂ : α, K'.isByz u₂
    · obtain ⟨u₂, hu₂⟩ := hByz
      exact inducedClaw_traceable_B3b G h2 ht K'.swapXY
        ⟨hu₁'.1, hu₁'.2.2.1, hu₁'.2.1, hu₁'.2.2.2⟩ ((isR_swapXY K').mpr hr₀') hu₁r₀
        ⟨hu₂.1, hu₂.2.2.1, hu₂.2.1, hu₂.2.2.2⟩
    · push Not at hBxz hByz
      exact inducedClaw_traceable_B3a G h2 ht K' hr₀' hBxz hByz ih

private lemma inducedClaw_traceable_aux.{u} :
    ∀ (n : ℕ) {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α),
      Fintype.card α = n →
      2 ≤ vertexConnectivity G →
      largestInducedTreeSize G ≤ 4 →
      Claw G →
      HasHamiltonianPath G := by
  intro n
  refine Nat.strongRecOn
    (motive := fun n => ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α), Fintype.card α = n → 2 ≤ vertexConnectivity G →
      largestInducedTreeSize G ≤ 4 → Claw G → HasHamiltonianPath G)
    n (fun n ih => ?_)
  intro α _ _ _ G hcard h2 ht K
  have ih' : ∀ {β : Type u} [Fintype β] [DecidableEq β] [Nontrivial β] (H : SimpleGraph β),
      Fintype.card β < Fintype.card α →
      2 ≤ vertexConnectivity H →
      largestInducedTreeSize H ≤ 4 →
      Claw H →
      HasHamiltonianPath H :=
    fun H hlt h2H htH KH => ih (Fintype.card _) (hcard ▸ hlt) H rfl h2H htH KH
  by_cases hRne : ∃ r : α, K.isR r
  · exact inducedClaw_traceable_R_nonempty G h2 ht K hRne ih'
  · push Not at hRne
    by_cases hα3 : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ 3
    · refine chvatal_erdos_traceable G (connected_of_one_le_vertexConnectivity (by omega)) ?_
      intro I hI
      have := hα3 I hI
      omega
    · push Not at hα3
      obtain ⟨I, hIind, hI4⟩ := hα3
      obtain ⟨K', a, b₁, b₂, ha, hb₁, hb₂, hbne, hnab₁, hnab₂, hnb₁₂⟩ :=
        K.indep_four_in_NK ht hRne hIind (by omega)
      by_cases hR' : ∃ r : α, K'.isR r
      · exact inducedClaw_traceable_R_nonempty G h2 ht K' hR' ih'
      · push Not at hR'
        exact inducedClaw_traceable_B2 G h2 ht K' hR' ha hb₁ hb₂ hbne hnab₁ hnab₂ hnb₁₂

/-- **Induced-Claw Traceability Theorem**: every finite 2-connected graph `G` with
`largestInducedTreeSize G ≤ 4` containing an induced claw admits a Hamiltonian path. -/
theorem inducedClaw_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4)
    (K : Claw G) :
    HasHamiltonianPath G :=
  inducedClaw_traceable_aux (Fintype.card α) G rfl h2 ht K

end WOW199
