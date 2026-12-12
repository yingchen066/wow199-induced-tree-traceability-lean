/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.UniversalToughness

/-!
# Rooted induced trees in components

The branch weight counts vertices other than the root.
Distinct components have no edges between them, so all the incident
branches can be attached to a common root simultaneously.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-- Maximum size of a subset `T` inside component `c` of `G - S` such that `G[{x} ∪ T]` is an
induced tree. -/
noncomputable def compBranchWeight {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (x : α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : ℕ :=
  sSup {n : ℕ | ∃ T : Finset α, T.card = n ∧
    (∀ v ∈ T, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c) ∧
    (G.induce ((insert x T : Finset α) : Set α)).IsTree}

/-- A family of induced trees sharing a root is an induced tree when
there are no edges between distinct branches away from the root. -/
lemma inducedTree_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (x : α) (M : Finset β) (T : β → Finset α)
    (htree : ∀ c ∈ M, (G.induce ((insert x (T c) : Finset α) : Set α)).IsTree)
    (hxT : ∀ c ∈ M, x ∉ T c)
    (hno_cross : ∀ {c₁ c₂}, c₁ ∈ M → c₂ ∈ M → c₁ ≠ c₂ →
      ∀ v₁ ∈ T c₁, ∀ v₂ ∈ T c₂, ¬ G.Adj v₁ v₂) :
    (G.induce ((insert x (M.biUnion T) : Finset α) : Set α)).IsTree := by
  classical
  let U : Finset α := insert x (M.biUnion T)
  let GU := G.induce (U : Set α)
  have hxU : x ∈ U := Finset.mem_insert_self x _
  have hGU_conn : GU.Connected := by
    refine ⟨fun a b => ?_⟩
    have hto_x : ∀ y : ↥(U : Set α), GU.Reachable y ⟨x, hxU⟩ := by
      intro y
      rcases Finset.mem_insert.mp y.2 with hyx | hybi
      · exact (Subtype.ext hyx : y = ⟨x, hxU⟩) ▸ Reachable.refl _
      · rcases Finset.mem_biUnion.mp hybi with ⟨c, hcM, hyc⟩
        have hTc_tree := (htree c hcM)
        obtain ⟨p⟩ := hTc_tree.connected ⟨y.1, Finset.mem_insert_of_mem hyc⟩
          ⟨x, Finset.mem_insert_self x (T c)⟩
        let incl : G.induce ((insert x (T c) : Finset α) : Set α) →g GU :=
          { toFun := fun z => ⟨z.1, by
              rcases Finset.mem_insert.mp z.2 with hzx | hzc
              · rw [hzx]; exact hxU
              · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hcM, hzc⟩)⟩
            map_rel' := fun h => h }
        exact ⟨p.map incl⟩
    exact (hto_x a).trans (hto_x b).symm
  have hGU_acyc : GU.IsAcyclic := by
    intro a p hp
    -- Helper: any neighbor in `GU` of a vertex in `T c` lies in `insert x (T c)`.
    have hnb_block : ∀ (c : β) (hcM : c ∈ M) (u v : ↥(U : Set α)),
        u.1 ∈ T c → GU.Adj u v → v.1 ∈ insert x (T c) := by
      intro c hcM u v hu huv
      rcases Finset.mem_insert.mp v.2 with hvx | hvbi
      · rw [hvx]; exact Finset.mem_insert_self x _
      · rcases Finset.mem_biUnion.mp hvbi with ⟨c', hc'M, hvc'⟩
        by_cases hcc' : c = c'
        · exact Finset.mem_insert_of_mem (hcc' ▸ hvc')
        · exact (hno_cross hcM hc'M hcc' u.1 hu v.1 hvc' huv).elim
    -- Helper: pull a cycle lying in `insert x (T c)` into the tree `G.induce (insert x (T c))`.
    have hcontra_block : ∀ (c : β) (hcM : c ∈ M) {u₀ : ↥(U : Set α)}
        (q : GU.Walk u₀ u₀), q.IsCycle → (∀ w ∈ q.support, w.1 ∈ insert x (T c)) → False := by
      intro c hcM u₀ q hq hq_in
      let e : GU ↪g G := SimpleGraph.Embedding.induce (U : Set α)
      let q_G : G.Walk (e u₀) (e u₀) := q.map e.toHom
      have hq_G_cyc : q_G.IsCycle := (Walk.isCycle_map_iff_of_injective e.injective).mpr hq
      have hq_G_mem : ∀ w ∈ q_G.support, w ∈ ((insert x (T c) : Finset α) : Set α) := by
        intro w hw
        dsimp only [q_G] at hw
        rw [Walk.support_map] at hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        exact hq_in z hz
      let q_Tc := q_G.induce ((insert x (T c) : Finset α) : Set α) hq_G_mem
      have hq_Tc_cyc : q_Tc.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) ((insert x (T c) : Finset α) : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) ((insert x (T c) : Finset α) : Set α)).injective).mp
        rw [show q_Tc.map _ = q_G from Walk.map_induce q_G hq_G_mem]
        exact hq_G_cyc
      exact (htree c hcM).isAcyclic _ hq_Tc_cyc
    let x₀ : ↥(U : Set α) := ⟨x, hxU⟩
    by_cases hxp : x₀ ∈ p.support
    · let q := p.rotate x₀ hxp
      have hq : q.IsCycle := hp.rotate hxp
      cases hqeq : q with
      | nil => have := hq.three_le_length; simp [hqeq] at this
      | @cons _ w₁ _ hxw₁ r =>
        have hw₁_ne : w₁.1 ≠ x := (G.ne_of_adj hxw₁).symm
        have hw₁_bi : w₁.1 ∈ M.biUnion T := (Finset.mem_insert.mp w₁.2).resolve_left hw₁_ne
        obtain ⟨c₁, hc₁M, hw₁c₁⟩ := Finset.mem_biUnion.mp hw₁_bi
        have hr_nd : r.support.Nodup := by
          have htail := hq.support_nodup
          rw [hqeq, Walk.support_cons, List.tail_cons] at htail
          exact htail
        -- Prove every vertex of `r` lies in `insert x (T c₁)` by induction on `r`.
        have hstay_r : ∀ {u y : ↥(U : Set α)} (s : GU.Walk u y),
            y = x₀ → s.support.Nodup → u.1 ∈ T c₁ → ∀ w ∈ s.support, w.1 ∈ insert x (T c₁) := by
          intro u y s
          induction s with
          | nil =>
            intro hy _ hu
            subst hy
            exact (hxT c₁ hc₁M hu).elim
          | @cons u v y huv s' ih =>
            intro hy hnd hu w hw
            have hv_in : v.1 ∈ insert x (T c₁) := hnb_block c₁ hc₁M u v hu huv
            rw [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hws'
            · exact Finset.mem_insert_of_mem hu
            · rcases Finset.mem_insert.mp hv_in with hvx | hvc₁
              · -- `v = x₀ = y`, so `s'` starts and ends at `x₀` with `Nodup` support, hence `s' = nil`!
                have hv_eq : v = y := (Subtype.ext hvx).trans hy.symm
                cases s' with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hws'
                  rw [hws', hvx]; exact Finset.mem_insert_self x _
                | @cons _ v₂ _ _ s'' =>
                  exfalso
                  rw [Walk.support_cons, List.nodup_cons] at hnd
                  have hs'_nd := hnd.2
                  rw [Walk.support_cons, List.nodup_cons] at hs'_nd
                  exact hs'_nd.1 (hv_eq ▸ Walk.end_mem_support s'')
              · rw [Walk.support_cons, List.nodup_cons] at hnd
                exact ih hy hnd.2 hvc₁ w hws'
        refine hcontra_block c₁ hc₁M q hq (fun w hw => ?_)
        rw [hqeq, Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwr
        · exact Finset.mem_insert_self x _
        · exact hstay_r r rfl hr_nd hw₁c₁ w hwr
    · -- `x₀ ∉ p.support`, so `a ∈ T c₁` and the whole cycle `p` stays inside `T c₁`.
      have ha_ne : a.1 ≠ x := fun h => hxp ((Subtype.ext h : a = x₀) ▸ Walk.start_mem_support p)
      have ha_bi : a.1 ∈ M.biUnion T := (Finset.mem_insert.mp a.2).resolve_left ha_ne
      obtain ⟨c₁, hc₁M, hac₁⟩ := Finset.mem_biUnion.mp ha_bi
      have hstay_avoid : ∀ {u v : ↥(U : Set α)} (s : GU.Walk u v),
          x₀ ∉ s.support → u.1 ∈ T c₁ → ∀ w ∈ s.support, w.1 ∈ T c₁ := by
        intro u v s
        induction s with
        | nil => intro _ hu w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
        | @cons u z _ huz s' ih =>
          intro hnx hu w hw
          have hz_in : z.1 ∈ insert x (T c₁) := hnb_block c₁ hc₁M u z hu huz
          have hz_ne : z.1 ≠ x := fun h =>
            hnx (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u ((Subtype.ext h : z = x₀) ▸ Walk.start_mem_support s'))
          have hzc₁ : z.1 ∈ T c₁ := (Finset.mem_insert.mp hz_in).resolve_left hz_ne
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hws'
          · exact hu
          · exact ih (fun h => hnx (Walk.support_cons _ _ ▸ List.mem_cons_of_mem u h)) hzc₁ w hws'
      exact hcontra_block c₁ hc₁M p hp (fun w hw => Finset.mem_insert_of_mem (hstay_avoid p hxp hac₁ w hw))
  exact ⟨hGU_conn,hGU_acyc⟩

/-- A component touching the row attains its rooted branch weight. -/
lemma exists_compBranchWeight {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {S : Finset α} {x : α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} (hc : c ∈ compNbhd G S x) :
    ∃ T : Finset α, T.card = compBranchWeight G S x c ∧
      (∀ v ∈ T, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v,hv⟩ = c) ∧
      (G.induce ((insert x T : Finset α) : Set α)).IsTree := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  obtain ⟨u, huc, hxu⟩ := mem_compNbhd.mp hc
  let Wset : Set ℕ := {n : ℕ | ∃ T : Finset α, T.card = n ∧
    (∀ v ∈ T, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
    (G.induce ((insert x T : Finset α) : Set α)).IsTree}
  have hWne : Wset.Nonempty := by
    refine ⟨1, {u.1}, Finset.card_singleton u.1, ?_, ?_⟩
    · intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨u.2, huc⟩
    · exact isTree_induce_star x {u.1} (fun v hv => Finset.mem_singleton.mp hv ▸ hxu)
        (by intro a ha b hb hne; rw [Finset.mem_coe, Finset.mem_singleton] at ha hb; exact (hne (ha.trans hb.symm)).elim)
  have hWbdd : BddAbove Wset := ⟨Fintype.card α, fun n ⟨T, hTc, _⟩ => hTc ▸ Finset.card_le_univ T⟩
  exact Nat.sSup_mem hWne hWbdd

/-- **Theorem B1a (`universal_branch_weight_bound`)**:
For **every** finite graph `G` satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
(requiring neither chordality nor connectedness), every `S : Finset α`, and every `x ∈ S`:
`∑ c ∈ compNbhd G S x, compBranchWeight G S x c ≤ vertexConnectivity G + 1`. -/
theorem universal_branch_weight_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (x : α) (hxS : x ∈ S) :
    ∑ c ∈ compNbhd G S x, compBranchWeight G S x c ≤ vertexConnectivity G + 1 := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let M : Finset H.ConnectedComponent := compNbhd G S x
  have hex_T : ∀ c : H.ConnectedComponent, c ∈ M →
      ∃ T : Finset α, T.card = compBranchWeight G S x c ∧
        (∀ v ∈ T, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
        (G.induce ((insert x T : Finset α) : Set α)).IsTree := fun _ h => exists_compBranchWeight h
  let T : H.ConnectedComponent → Finset α := fun c => if hc : c ∈ M then (hex_T c hc).choose else ∅
  have hT_spec : ∀ c (hc : c ∈ M),
      (T c).card = compBranchWeight G S x c ∧
      (∀ v ∈ T c, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
      (G.induce ((insert x (T c) : Finset α) : Set α)).IsTree := by
    intro c hc
    have hTeq : T c = (hex_T c hc).choose := by simp [T, hc]
    rw [hTeq]
    exact (hex_T c hc).choose_spec
  let U : Finset α := insert x (M.biUnion T)
  have hx_not_biU : x ∉ M.biUnion T := by
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨c, hcM, hxc⟩
    exact (hT_spec c hcM).2.1 x hxc |>.1 hxS
  have hT_disj : Set.PairwiseDisjoint (M : Set H.ConnectedComponent) T := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
    obtain ⟨_, h1c⟩ := (hT_spec c₁ hc₁).2.1 v hv1
    obtain ⟨_, h2c⟩ := (hT_spec c₂ hc₂).2.1 v hv2
    exact hne (h1c.symm.trans h2c)
  have hno_cross : ∀ {c₁ c₂} (hc₁ : c₁ ∈ M) (hc₂ : c₂ ∈ M), c₁ ≠ c₂ →
      ∀ v₁ ∈ T c₁, ∀ v₂ ∈ T c₂, ¬ G.Adj v₁ v₂ := by
    intro c₁ c₂ hc₁ hc₂ hne v₁ hv₁ v₂ hv₂ hadj
    obtain ⟨h1S, h1c⟩ := (hT_spec c₁ hc₁).2.1 v₁ hv₁
    obtain ⟨h2S, h2c⟩ := (hT_spec c₂ hc₂).2.1 v₂ hv₂
    exact hne (h1c.symm.trans ((SimpleGraph.ConnectedComponent.sound
      (Adj.reachable (G := H) (u := ⟨v₁, h1S⟩) (v := ⟨v₂, h2S⟩) hadj)).trans h2c))
  have hUcard : U.card = 1 + ∑ c ∈ M, compBranchWeight G S x c := by
    rw [Finset.card_insert_of_notMem hx_not_biU, Finset.card_biUnion hT_disj,
      Finset.sum_congr rfl (fun c hc => (hT_spec c hc).1), add_comm]
  -- Prove `GU := G.induce (U : Set α)` is a tree.
  have htree_le : U.card ≤ largestInducedTreeSize G :=
    card_le_largestInducedTreeSize (inducedTree_biUnion G x M T
      (fun c hc => (hT_spec c hc).2.2)
      (fun c hc h => (hT_spec c hc).2.1 x h |>.1 hxS) hno_cross)
  have hUcard' : U.card = 1 + ∑ c ∈ compNbhd G S x, compBranchWeight G S x c := hUcard
  omega

end WOW199
