/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ClawFreeP5Free

/-!
# Hamiltonicity of 2-Connected `{K_{1,3}, P₆}`-Free Graphs (Broersma–Veldman 1990)

This file formalizes **Broersma–Veldman (1990)**: every 2-connected `{K_{1,3}, P₆}`-free finite
simple graph on at least 3 vertices is Hamiltonian (`clawFree_p6Free_isHamiltonian`), which in
particular completely resolves **Branch C1** (the claw-free case) of WOWII Conjecture 199 at
`κ(G) = 3` (`largestInducedTreeSize G ≤ 5`), via `wow199_k3_clawFree_isHamiltonian` and
`wow199_k3_clawFree_hasHamiltonianPath`.

The proof reuses the Ryjáček local-completion closure and root-graph infrastructure from
`WOW199.ClawFreeP5Free` and adds:
1. `IsP6Free` and `isP6Free_of_tree_le_five`.
2. `isP6Free_localComplete`: local completion preserves `P₆`-freeness.
3. `rootGraph_no_P7`: `rootGraph H` has no 7-vertex simple path when `H` is closed and
   `{K_{1,3}, P₆}`-free.
4. `isHamiltonian_of_rootGraph_domCycle`: unified dominating-cycle builder turning any simple cycle
   of length `L ≥ 3` in `rootGraph H` that dominates all `H`-vertices into a Hamiltonian cycle of `H`.
5. `exists_domCycle_of_not_acyclic`: if `rootGraph H` is not acyclic, it contains a dominating
   `C₆`, `C₅`, or `C₄` (via the `C₄`-swap `C' = (w₀, x, w₂, w₁)`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: `P₆`-Freeness and Preservation Under Local Completion -/

/-- `G` is `P₆`-free (contains no induced path on 6 vertices). -/
def IsP6Free {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ v₀ v₁ v₂ v₃ v₄ v₅ : α,
    G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₄ → G.Adj v₄ v₅ →
    ¬G.Adj v₀ v₂ → ¬G.Adj v₀ v₃ → ¬G.Adj v₀ v₄ → ¬G.Adj v₀ v₅ →
    ¬G.Adj v₁ v₃ → ¬G.Adj v₁ v₄ → ¬G.Adj v₁ v₅ →
    ¬G.Adj v₂ v₄ → ¬G.Adj v₂ v₅ → ¬G.Adj v₃ v₅ →
    v₀ = v₂ ∨ v₀ = v₃ ∨ v₀ = v₄ ∨ v₀ = v₅ ∨
    v₁ = v₃ ∨ v₁ = v₄ ∨ v₁ = v₅ ∨
    v₂ = v₄ ∨ v₂ = v₅ ∨ v₃ = v₅

/-- An induced `P₆` yields an induced tree of size 6, contradicting `largestInducedTreeSize G ≤ 5`. -/
lemma isP6Free_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5) : IsP6Free G := by
  intro v₀ v₁ v₂ v₃ v₄ v₅ h01 h12 h23 h34 h45
    hn02 hn03 hn04 hn05 hn13 hn14 hn15 hn24 hn25 hn35
  by_contra h
  push Not at h
  obtain ⟨hne02, hne03, hne04, hne05, hne13, hne14, hne15, hne24, hne25, hne35⟩ := h
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hne45 : v₄ ≠ v₅ := h45.ne
  have hT0 : (G.induce (({v₀} : Finset α) : Set α)).IsTree := isTree_induce_singleton G v₀
  have hT1 : (G.induce ((insert v₁ {v₀} : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT0 (by simp [hne01.symm]) (by simp) h01.symm
      (fun b hb _ => by simpa using hb)
  have hT2 : (G.induce ((insert v₂ (insert v₁ {v₀}) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT1 (by simp [hne12.symm, hne02.symm]) (by simp) h12.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · rfl
      · exact (hn02 hvb.symm).elim)
  have hT3 : (G.induce ((insert v₃ (insert v₂ (insert v₁ {v₀})) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT2 (by simp [hne23.symm, hne13.symm, hne03.symm]) (by simp) h23.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rfl
      · exact (hn13 hvb.symm).elim
      · exact (hn03 hvb.symm).elim)
  have hT4 : (G.induce ((insert v₄ (insert v₃ (insert v₂ (insert v₁ {v₀}))) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT3
      (by simp [hne34.symm, hne24.symm, hne14.symm, hne04.symm]) (by simp) h34.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · rfl
      · exact (hn24 hvb.symm).elim
      · exact (hn14 hvb.symm).elim
      · exact (hn04 hvb.symm).elim)
  have hT5 : (G.induce ((insert v₅ (insert v₄ (insert v₃ (insert v₂ (insert v₁ {v₀})))) : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj hT4
      (by simp [hne45.symm, hne35.symm, hne25.symm, hne15.symm, hne05.symm]) (by simp) h45.symm (by
      intro b hb hvb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact (hn35 hvb.symm).elim
      · exact (hn25 hvb.symm).elim
      · exact (hn15 hvb.symm).elim
      · exact (hn05 hvb.symm).elim)
  have hcard : ({v₅, v₄, v₃, v₂, v₁, v₀} : Finset α).card = 6 := by
    simp [hne01.symm, hne02.symm, hne03.symm, hne04.symm, hne05.symm,
      hne12.symm, hne13.symm, hne14.symm, hne15.symm,
      hne23.symm, hne24.symm, hne25.symm, hne34.symm, hne35.symm, hne45.symm]
  have hle := card_le_largestInducedTreeSize hT5
  omega

/-- Ryjáček local completion preserves `P₆`-freeness. -/
lemma isP6Free_localComplete {α : Type*} {G : SimpleGraph α} (v : α)
    (hp6 : IsP6Free G) : IsP6Free (localComplete G v) := by
  intro v₀ v₁ v₂ v₃ v₄ v₅ h01 h12 h23 h34 h45
    hn02 hn03 hn04 hn05 hn13 hn14 hn15 hn24 hn25 hn35
  by_contra h
  push Not at h
  obtain ⟨hne02, hne03, hne04, hne05, hne13, hne14, hne15, hne24, hne25, hne35⟩ := h
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hne45 : v₄ ≠ v₅ := h45.ne
  have hn02G : ¬G.Adj v₀ v₂ := fun h => hn02 (le_localComplete G v h)
  have hn03G : ¬G.Adj v₀ v₃ := fun h => hn03 (le_localComplete G v h)
  have hn04G : ¬G.Adj v₀ v₄ := fun h => hn04 (le_localComplete G v h)
  have hn05G : ¬G.Adj v₀ v₅ := fun h => hn05 (le_localComplete G v h)
  have hn13G : ¬G.Adj v₁ v₃ := fun h => hn13 (le_localComplete G v h)
  have hn14G : ¬G.Adj v₁ v₄ := fun h => hn14 (le_localComplete G v h)
  have hn15G : ¬G.Adj v₁ v₅ := fun h => hn15 (le_localComplete G v h)
  have hn24G : ¬G.Adj v₂ v₄ := fun h => hn24 (le_localComplete G v h)
  have hn25G : ¬G.Adj v₂ v₅ := fun h => hn25 (le_localComplete G v h)
  have hn35G : ¬G.Adj v₃ v₅ := fun h => hn35 (le_localComplete G v h)
  have hno_closed : ∀ x y : α, x ≠ y → ¬(localComplete G v).Adj x y →
      G.Adj v x → y ≠ v ∧ ¬G.Adj v y := by
    intro x y hxy hnxy hvx
    refine ⟨fun hy => hnxy (localComplete_adj_of_closedN hxy (Or.inr hvx) (Or.inl hy)),
      fun hvy => hnxy (localComplete_adj_of_closedN hxy (Or.inr hvx) (Or.inr hvy))⟩
  have hreal_right : ∀ x y : α, (localComplete G v).Adj x y → ¬G.Adj v y → G.Adj x y := by
    intro x y hxy hnvy
    rcases hxy.2 with h | ⟨_, hvy⟩
    · exact h
    · exact (hnvy hvy).elim
  by_cases h01G : G.Adj v₀ v₁
  · by_cases h12G : G.Adj v₁ v₂
    · by_cases h23G : G.Adj v₂ v₃
      · by_cases h34G : G.Adj v₃ v₄
        · by_cases h45G : G.Adj v₄ v₅
          · rcases hp6 v₀ v₁ v₂ v₃ v₄ v₅ h01G h12G h23G h34G h45G
                hn02G hn03G hn04G hn05G hn13G hn14G hn15G hn24G hn25G hn35G with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
          · have ⟨hv4, hv5⟩ : G.Adj v v₄ ∧ G.Adj v v₅ := h45.2.resolve_left h45G
            have ⟨h1v, hnv1⟩ := hno_closed v₅ v₁ hne15.symm (fun h => hn15 h.symm) hv5
            have ⟨h2v, hnv2⟩ := hno_closed v₅ v₂ hne25.symm (fun h => hn25 h.symm) hv5
            have ⟨h3v, hnv3⟩ := hno_closed v₅ v₃ hne35.symm (fun h => hn35 h.symm) hv5
            rcases hp6 v₁ v₂ v₃ v₄ v v₅ h12G h23G h34G hv4.symm hv5
                hn13G hn14G (fun h => hnv1 h.symm) hn15G
                hn24G (fun h => hnv2 h.symm) hn25G
                (fun h => hnv3 h.symm) hn35G h45G with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hne13 rfl
            · exact hne14 rfl
            · exact h1v rfl
            · exact hne15 rfl
            · exact hne24 rfl
            · exact h2v rfl
            · exact hne25 rfl
            · exact h3v rfl
            · exact hne35 rfl
            · exact hne45 rfl
        · have ⟨hv3, hv4⟩ : G.Adj v v₃ ∧ G.Adj v v₄ := h34.2.resolve_left h34G
          have ⟨h0v, hnv0⟩ := hno_closed v₄ v₀ hne04.symm (fun h => hn04 h.symm) hv4
          have ⟨h1v, hnv1⟩ := hno_closed v₄ v₁ hne14.symm (fun h => hn14 h.symm) hv4
          have ⟨h2v, hnv2⟩ := hno_closed v₄ v₂ hne24.symm (fun h => hn24 h.symm) hv4
          rcases hp6 v₀ v₁ v₂ v₃ v v₄ h01G h12G h23G hv3.symm hv4
              hn02G hn03G (fun h => hnv0 h.symm) hn04G
              hn13G (fun h => hnv1 h.symm) hn14G
              (fun h => hnv2 h.symm) hn24G h34G with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hne02 rfl
          · exact hne03 rfl
          · exact h0v rfl
          · exact hne04 rfl
          · exact hne13 rfl
          · exact h1v rfl
          · exact hne14 rfl
          · exact h2v rfl
          · exact hne24 rfl
          · exact hne34 rfl
      · have ⟨hv2, hv3⟩ : G.Adj v v₂ ∧ G.Adj v v₃ := h23.2.resolve_left h23G
        have ⟨h0v, hnv0⟩ := hno_closed v₃ v₀ hne03.symm (fun h => hn03 h.symm) hv3
        have ⟨h1v, hnv1⟩ := hno_closed v₃ v₁ hne13.symm (fun h => hn13 h.symm) hv3
        have ⟨h4v, hnv4⟩ := hno_closed v₂ v₄ hne24 hn24 hv2
        have h34G : G.Adj v₃ v₄ := hreal_right v₃ v₄ h34 hnv4
        rcases hp6 v₀ v₁ v₂ v v₃ v₄ h01G h12G hv2.symm hv3 h34G
            hn02G (fun h => hnv0 h.symm) hn03G hn04G
            (fun h => hnv1 h.symm) hn13G hn14G
            h23G hn24G hnv4 with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hne02 rfl
        · exact h0v rfl
        · exact hne03 rfl
        · exact hne04 rfl
        · exact h1v rfl
        · exact hne13 rfl
        · exact hne14 rfl
        · exact hne23 rfl
        · exact hne24 rfl
        · exact h4v.symm rfl
    · have ⟨hv1, hv2⟩ : G.Adj v v₁ ∧ G.Adj v v₂ := h12.2.resolve_left h12G
      have ⟨h0v, hnv0⟩ := hno_closed v₂ v₀ hne02.symm (fun h => hn02 h.symm) hv2
      have ⟨h3v, hnv3⟩ := hno_closed v₁ v₃ hne13 hn13 hv1
      have ⟨h4v, hnv4⟩ := hno_closed v₁ v₄ hne14 hn14 hv1
      have h23G : G.Adj v₂ v₃ := hreal_right v₂ v₃ h23 hnv3
      have h34G : G.Adj v₃ v₄ := hreal_right v₃ v₄ h34 hnv4
      rcases hp6 v₀ v₁ v v₂ v₃ v₄ h01G hv1.symm hv2 h23G h34G
          (fun h => hnv0 h.symm) hn02G hn03G hn04G
          h12G hn13G hn14G
          hnv3 hnv4 hn24G with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0v rfl
      · exact hne02 rfl
      · exact hne03 rfl
      · exact hne04 rfl
      · exact hne12 rfl
      · exact hne13 rfl
      · exact hne14 rfl
      · exact h3v.symm rfl
      · exact h4v.symm rfl
      · exact hne24 rfl
  · have ⟨hv0, hv1⟩ : G.Adj v v₀ ∧ G.Adj v v₁ := h01.2.resolve_left h01G
    have ⟨h2v, hnv2⟩ := hno_closed v₀ v₂ hne02 hn02 hv0
    have ⟨h3v, hnv3⟩ := hno_closed v₀ v₃ hne03 hn03 hv0
    have ⟨h4v, hnv4⟩ := hno_closed v₀ v₄ hne04 hn04 hv0
    have h12G : G.Adj v₁ v₂ := hreal_right v₁ v₂ h12 hnv2
    have h23G : G.Adj v₂ v₃ := hreal_right v₂ v₃ h23 hnv3
    have h34G : G.Adj v₃ v₄ := hreal_right v₃ v₄ h34 hnv4
    rcases hp6 v₀ v v₁ v₂ v₃ v₄ hv0.symm hv1 h12G h23G h34G
        h01G hn02G hn03G hn04G
        hnv2 hnv3 hnv4
        hn13G hn14G hn24G with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne01 rfl
    · exact hne02 rfl
    · exact hne03 rfl
    · exact hne04 rfl
    · exact h2v.symm rfl
    · exact h3v.symm rfl
    · exact h4v.symm rfl
    · exact hne13 rfl
    · exact hne14 rfl
    · exact hne24 rfl

/-! ### Section 2: `rootGraph H` Has No 7-Vertex Simple Path (`P₇`) -/

private lemma rootGraph_no_P7 {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hp6 : IsP6Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {w₀ w₁ w₂ w₃ w₄ w₅ w₆ : Finset α ⊕ α}
    (hnd : [w₀, w₁, w₂, w₃, w₄, w₅, w₆].Nodup)
    (h01 : (rootGraph H).Adj w₀ w₁) (h12 : (rootGraph H).Adj w₁ w₂)
    (h23 : (rootGraph H).Adj w₂ w₃) (h34 : (rootGraph H).Adj w₃ w₄)
    (h45 : (rootGraph H).Adj w₄ w₅) (h56 : (rootGraph H).Adj w₅ w₆) : False := by
  obtain ⟨hne01, v₀, hv0_0, hv0_1⟩ := h01
  obtain ⟨hne12, v₁, hv1_1, hv1_2⟩ := h12
  obtain ⟨hne23, v₂, hv2_2, hv2_3⟩ := h23
  obtain ⟨hne34, v₃, hv3_3, hv3_4⟩ := h34
  obtain ⟨hne45, v₄, hv4_4, hv4_5⟩ := h45
  obtain ⟨hne56, v₅, hv5_5, hv5_6⟩ := h56
  have hne : ∀ (i j : ℕ) (hi : i < 7) (hj : j < 7), i ≠ j →
      ([w₀, w₁, w₂, w₃, w₄, w₅, w₆][i]'hi) ≠ ([w₀, w₁, w₂, w₃, w₄, w₅, w₆][j]'hj) := by
    intro i j hi hj hij heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact hij (congrArg Fin.val this)
  have hdisj_edge : ∀ {u₁ u₂ : α} {a b c d : Finset α ⊕ α},
      a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      rootInc H u₁ a → rootInc H u₁ b → rootInc H u₂ c → rootInc H u₂ d →
      u₁ ≠ u₂ ∧ ¬H.Adj u₁ u₂ := by
    intro u₁ u₂ a b c d hab hcd hac had hbc hbd h1a h1b h2c h2d
    have hune : u₁ ≠ u₂ := by
      intro h; subst h
      rcases rootInc_third_eq hclaw hclosed hab h1a h1b h2c with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
    refine ⟨hune, fun hadj => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := (adj_iff_exists_rootInc hune).mp hadj
    rcases rootInc_third_eq hclaw hclosed hab h1a h1b hw1 with rfl | rfl <;>
      rcases rootInc_third_eq hclaw hclosed hcd h2c h2d hw2 with h | h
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
  have h05 := hdisj_edge (hne 0 1 (by omega) (by omega) (by omega))
    (hne 5 6 (by omega) (by omega) (by omega))
    (hne 0 5 (by omega) (by omega) (by omega)) (hne 0 6 (by omega) (by omega) (by omega))
    (hne 1 5 (by omega) (by omega) (by omega)) (hne 1 6 (by omega) (by omega) (by omega))
    hv0_0 hv0_1 hv5_5 hv5_6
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
  have h15 := hdisj_edge (hne 1 2 (by omega) (by omega) (by omega))
    (hne 5 6 (by omega) (by omega) (by omega))
    (hne 1 5 (by omega) (by omega) (by omega)) (hne 1 6 (by omega) (by omega) (by omega))
    (hne 2 5 (by omega) (by omega) (by omega)) (hne 2 6 (by omega) (by omega) (by omega))
    hv1_1 hv1_2 hv5_5 hv5_6
  have h24 := hdisj_edge (hne 2 3 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega))
    (hne 2 4 (by omega) (by omega) (by omega)) (hne 2 5 (by omega) (by omega) (by omega))
    (hne 3 4 (by omega) (by omega) (by omega)) (hne 3 5 (by omega) (by omega) (by omega))
    hv2_2 hv2_3 hv4_4 hv4_5
  have h25 := hdisj_edge (hne 2 3 (by omega) (by omega) (by omega))
    (hne 5 6 (by omega) (by omega) (by omega))
    (hne 2 5 (by omega) (by omega) (by omega)) (hne 2 6 (by omega) (by omega) (by omega))
    (hne 3 5 (by omega) (by omega) (by omega)) (hne 3 6 (by omega) (by omega) (by omega))
    hv2_2 hv2_3 hv5_5 hv5_6
  have h35 := hdisj_edge (hne 3 4 (by omega) (by omega) (by omega))
    (hne 5 6 (by omega) (by omega) (by omega))
    (hne 3 5 (by omega) (by omega) (by omega)) (hne 3 6 (by omega) (by omega) (by omega))
    (hne 4 5 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv3_3 hv3_4 hv5_5 hv5_6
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
  have ha45 : H.Adj v₄ v₅ := hconsec (hne 4 5 (by omega) (by omega) (by omega))
    (hne 5 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv4_4 hv4_5 hv5_5 hv5_6
  rcases hp6 v₀ v₁ v₂ v₃ v₄ v₅ ha01 ha12 ha23 ha34 ha45
      h02.2 h03.2 h04.2 h05.2 h13.2 h14.2 h15.2 h24.2 h25.2 h35.2 with
    h | h | h | h | h | h | h | h | h | h
  · exact h02.1 h
  · exact h03.1 h
  · exact h04.1 h
  · exact h05.1 h
  · exact h13.1 h
  · exact h14.1 h
  · exact h15.1 h
  · exact h24.1 h
  · exact h25.1 h
  · exact h35.1 h

private lemma rootGraph_no_path_ge_seven {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hp6 : IsP6Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {P : List (Finset α ⊕ α)} (hnd : P.Nodup)
    (hch : P.IsChain (rootGraph H).Adj) (hlen : 7 ≤ P.length) : False := by
  have hne : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i]'hi ≠ P[j]'hj := by
    intro i j hi hj hij heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact hij (congrArg Fin.val this)
  have hnd7 : [P[0]'(by omega), P[1]'(by omega), P[2]'(by omega), P[3]'(by omega),
      P[4]'(by omega), P[5]'(by omega), P[6]'(by omega)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hne 0 1 (by omega) (by omega) (by omega), hne 0 2 (by omega) (by omega) (by omega),
        hne 0 3 (by omega) (by omega) (by omega), hne 0 4 (by omega) (by omega) (by omega),
        hne 0 5 (by omega) (by omega) (by omega), hne 0 6 (by omega) (by omega) (by omega)⟩,
      ⟨hne 1 2 (by omega) (by omega) (by omega), hne 1 3 (by omega) (by omega) (by omega),
        hne 1 4 (by omega) (by omega) (by omega), hne 1 5 (by omega) (by omega) (by omega),
        hne 1 6 (by omega) (by omega) (by omega)⟩,
      ⟨hne 2 3 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
        hne 2 5 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega)⟩,
      ⟨hne 3 4 (by omega) (by omega) (by omega), hne 3 5 (by omega) (by omega) (by omega),
        hne 3 6 (by omega) (by omega) (by omega)⟩,
      ⟨hne 4 5 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega)⟩,
      hne 5 6 (by omega) (by omega) (by omega)⟩
  have hadj := List.isChain_iff_getElem.mp hch
  exact rootGraph_no_P7 hclaw hp6 hclosed hnd7
    (hadj 0 (by omega)) (hadj 1 (by omega)) (hadj 2 (by omega))
    (hadj 3 (by omega)) (hadj 4 (by omega)) (hadj 5 (by omega))

/-! ### Section 3: Unified Dominating-Cycle Builder (`L ≥ 3`) -/

/-- A simple cycle of length `≥ 3` in `rootGraph H`. -/
private def IsRootCycle {α : Type*} (H : SimpleGraph α) (C : List (Finset α ⊕ α)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain (rootGraph H).Adj ∧
    ∃ hC : C ≠ [], (rootGraph H).Adj (C.getLast hC) (C.head hC)

/-- **Unified Dominating-Cycle Builder**: Any simple cycle `C` of length `L ≥ 3` in `rootGraph H`
such that every `H`-vertex `u` is incident to some vertex of `C` yields a Hamiltonian cycle in `H`. -/
private lemma isHamiltonian_of_rootGraph_domCycle {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hcard : 3 ≤ Fintype.card α)
    (hclaw : IsClawFree H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (C : List (Finset α ⊕ α)) (hC : IsRootCycle H C)
    (hdom : ∀ u : α, ∃ w ∈ C, rootInc H u w) :
    H.IsHamiltonian := by
  classical
  obtain ⟨hL3, hCnd, hCch, hCne, hCclose⟩ := hC
  set L := C.length
  have hLpos : 0 < L := by omega
  let nextIdx (i : Fin L) : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
  -- For each `i : Fin L`, `C[i]` and `C[nextIdx i]` are adjacent in `rootGraph H`.
  have hstep : ∀ i : Fin L, (rootGraph H).Adj C[i.1] C[(nextIdx i).1] := by
    intro i
    by_cases hlt : i.1 + 1 < L
    · have hnxt : (nextIdx i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa [hnxt] using List.isChain_iff_getElem.mp hCch i.1 hlt
    · have hiL : i.1 = L - 1 := by omega
      have hnxt : (nextIdx i).1 = 0 := by
        dsimp [nextIdx]; rw [show i.1 + 1 = L by omega, Nat.mod_self]
      have hlast : C[i.1] = C.getLast hCne := by
        rw [List.getLast_eq_getElem hCne]; congr 1
      have hhead : C[(nextIdx i).1] = C.head hCne := by
        rw [List.head_eq_getElem_zero hCne]; congr 1
      rw [hlast, hhead]; exact hCclose
  -- Choose the unique cycle edge `a i : α` between `C[i]` and `C[nextIdx i]`.
  let a (i : Fin L) : α := (hstep i).2.choose
  have ha_inc1 : ∀ i : Fin L, rootInc H (a i) C[i.1] := fun i => (hstep i).2.choose_spec.1
  have ha_inc2 : ∀ i : Fin L, rootInc H (a i) C[(nextIdx i).1] := fun i => (hstep i).2.choose_spec.2
  have hC_inj : ∀ {i j : Fin L}, C[i.1] = C[j.1] → i = j := fun h =>
    List.nodup_iff_injective_getElem.mp hCnd h
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne_ij
    have hCi_ne : C[i.1] ≠ C[(nextIdx i).1] := (hstep i).1
    have h1 := rootInc_third_eq hclaw hclosed hCi_ne (ha_inc1 i) (ha_inc2 i) (hij ▸ ha_inc1 j)
    have h2 := rootInc_third_eq hclaw hclosed hCi_ne (ha_inc1 i) (ha_inc2 i) (hij ▸ ha_inc2 j)
    have h1' : j = i ∨ j = nextIdx i := h1.imp hC_inj hC_inj
    have h2' : nextIdx j = i ∨ nextIdx j = nextIdx i := h2.imp hC_inj hC_inj
    have hj_eq : j = nextIdx i := h1'.resolve_left (fun h => hne_ij h.symm)
    rcases h2' with h2a | h2b
    · have hval1 : j.1 = (i.1 + 1) % L := congrArg Fin.val hj_eq
      have hval2 : (j.1 + 1) % L = i.1 := congrArg Fin.val h2a
      have h2mod : (i.1 + 2) % L = i.1 := by
        calc (i.1 + 2) % L = ((i.1 + 1) + 1) % L := by congr 1
          _ = ((i.1 + 1) % L + 1) % L := (Nat.mod_add_mod _ _ _).symm
          _ = (j.1 + 1) % L := by rw [← hval1]
          _ = i.1 := hval2
      by_cases hlt2 : i.1 + 2 < L
      · rw [Nat.mod_eq_of_lt hlt2] at h2mod; omega
      · rw [show i.1 + 2 = (i.1 + 2 - L) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h2mod
        omega
    · have hval1 : (j.1 + 1) % L = (i.1 + 1) % L := congrArg Fin.val h2b
      by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval1
        exact hne_ij (Fin.ext (by omega))
      · rw [Nat.mod_eq_of_lt hi, show j.1 + 1 = L by omega, Nat.mod_self] at hval1; omega
      · rw [Nat.mod_eq_of_lt hj, show i.1 + 1 = L by omega, Nat.mod_self] at hval1; omega
      · exact hne_ij (Fin.ext (by omega))
  -- Partition `V(H) \ A` into buckets `B i` assigned to a chosen incident `C[i]`.
  let A : Finset α := Finset.univ.image a
  have hdom_idx : ∀ u : α, ∃ i : Fin L, rootInc H u C[i.1] := by
    intro u
    obtain ⟨w, hwC, hwu⟩ := hdom u
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwC
    exact ⟨⟨k, hk⟩, hwu⟩
  let owner (u : α) : Fin L := (hdom_idx u).choose
  have howner_inc : ∀ u : α, rootInc H u C[(owner u).1] := fun u => (hdom_idx u).choose_spec
  let B (i : Fin L) : List α := (Finset.univ.filter (fun u : α => u ∉ A ∧ owner u = i)).toList
  have hmem_B : ∀ (i : Fin L) (u : α), u ∈ B i ↔ u ∉ A ∧ owner u = i := by
    intro i u; simp [B]
  let seg (i : Fin L) : List α := B i ++ [a i]
  let Hcyc : List α := (List.finRange L).flatMap seg
  -- All elements of `seg i` are incident to `C[i]`.
  have hseg_inc : ∀ (i : Fin L) (u : α), u ∈ seg i → rootInc H u C[i.1] := by
    intro i u hu
    rcases List.mem_append.mp hu with huB | huA
    · have ⟨_, hown⟩ := (hmem_B i u).mp huB
      exact hown ▸ howner_inc u
    · rw [List.mem_singleton.mp huA]; exact ha_inc1 i
  -- `Hcyc` is `Nodup`.
  have hHnd : Hcyc.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, List.nodup_singleton (a i), fun u hu v hv => ?_⟩
      rw [List.mem_singleton.mp hv]
      intro heq; subst heq
      exact ((hmem_B i (a i)).mp hu).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · refine (List.nodup_finRange L).imp_of_mem (fun {i j} _ _ hij => ?_)
      change List.Disjoint (seg i) (seg j)
      rw [List.disjoint_left]
      intro u hui huj
      rcases List.mem_append.mp hui with h1 | h1 <;> rcases List.mem_append.mp huj with h2 | h2
      · exact hij (((hmem_B i u).mp h1).2.symm.trans ((hmem_B j u).mp h2).2)
      · rw [List.mem_singleton.mp h2] at h1
        exact ((hmem_B i (a j)).mp h1).1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      · rw [List.mem_singleton.mp h1] at h2
        exact ((hmem_B j (a i)).mp h2).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · exact hij (ha_inj ((List.mem_singleton.mp h1).symm.trans (List.mem_singleton.mp h2)))
  -- `Hcyc` covers all of `α`.
  have hHcov : ∀ u : α, u ∈ Hcyc := by
    intro u
    rw [List.mem_flatMap]
    by_cases huA : u ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
      exact ⟨i, List.mem_finRange i, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact ⟨owner u, List.mem_finRange _, List.mem_append_left _ ((hmem_B (owner u) u).mpr ⟨huA, rfl⟩)⟩
  -- Every `seg i` is nonempty, `Nodup`, `IsChain H.Adj`, and ends in `a i`.
  have hseg_ne : ∀ i : Fin L, seg i ≠ [] := fun i =>
    List.append_ne_nil_of_right_ne_nil (B i) (List.cons_ne_nil (a i) [])
  have hseg_ch : ∀ i : Fin L, (seg i).IsChain H.Adj := by
    intro i
    have hnd_i : (seg i).Nodup := (List.nodup_flatMap.mp hHnd).1 i (List.mem_finRange i)
    have hclique_chain : ∀ (M : List α), M.Nodup → (∀ u ∈ M, rootInc H u C[i.1]) → M.IsChain H.Adj := by
      intro M
      induction M with
      | nil => intro _ _; simp
      | cons x t ih =>
        intro hndM hincM
        cases t with
        | nil => simp
        | cons y rest =>
          rw [List.isChain_cons_cons]
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hndM).1 (h ▸ List.mem_cons_self ..)
          exact ⟨(adj_iff_exists_rootInc hxy).mpr ⟨C[i.1], hincM x (by simp), hincM y (by simp)⟩,
            ih (List.nodup_cons.mp hndM).2 (fun u hu => hincM u (List.mem_cons_of_mem x hu))⟩
    exact hclique_chain (seg i) hnd_i (hseg_inc i)
  -- Assemble `Hcyc.IsChain H.Adj` by induction on `((List.finRange L).drop k).flatMap seg`!
  have hHch_gen : ∀ (d : ℕ) (hd : d ≤ L),
      let k := L - d
      let T := ((List.finRange L).drop k).flatMap seg
      T.IsChain H.Adj ∧ (∀ (hk : k < L) (hT : T ≠ []), rootInc H (T.head hT) C[k]) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hnil : (List.finRange L).drop L = [] := List.drop_eq_nil_iff.mpr (by simp)
      simp [hnil]
    | succ d ih =>
      intro hd
      set k := L - (d + 1)
      have hkL : k < L := by omega
      have hk1 : k + 1 = L - d := by omega
      obtain ⟨hch_next, hhead_next⟩ := ih (by omega)
      rw [← hk1] at hch_next hhead_next
      have hdrop : (List.finRange L).drop k = ⟨k, hkL⟩ :: (List.finRange L).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkL])]; simp
      have hT_eq : ((List.finRange L).drop k).flatMap seg =
          seg ⟨k, hkL⟩ ++ ((List.finRange L).drop (k + 1)).flatMap seg := by
        rw [hdrop, List.flatMap_cons]
      have hhd : ∀ (hT : ((List.finRange L).drop k).flatMap seg ≠ []),
          rootInc H ((((List.finRange L).drop k).flatMap seg).head hT) C[k] := by
        intro hT
        have h1 : (((List.finRange L).drop k).flatMap seg).head hT =
            (seg ⟨k, hkL⟩).head (hseg_ne ⟨k, hkL⟩) := by
          simp only [hT_eq]
          exact List.head_append_of_ne_nil (hseg_ne ⟨k, hkL⟩)
        rw [h1]
        exact hseg_inc ⟨k, hkL⟩ _ (List.head_mem (hseg_ne ⟨k, hkL⟩))
      refine ⟨?_, fun _ hT => hhd hT⟩
      rw [hT_eq, List.isChain_append]
      refine ⟨hseg_ch ⟨k, hkL⟩, hch_next, fun x hx y hy => ?_⟩
      have hlast_seg : (seg ⟨k, hkL⟩).getLast (hseg_ne ⟨k, hkL⟩) = a ⟨k, hkL⟩ := by simp [seg]
      rw [Option.mem_def, List.getLast?_eq_some_getLast (hseg_ne ⟨k, hkL⟩), hlast_seg] at hx
      have hxEq : x = a ⟨k, hkL⟩ := (Option.some.inj hx).symm
      by_cases hk1L : k + 1 < L
      · have hTnext_ne : ((List.finRange L).drop (k + 1)).flatMap seg ≠ [] := by
          intro h
          have hmem : ⟨k + 1, hk1L⟩ ∈ (List.finRange L).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hk1L])]; simp
          have : a ⟨k + 1, hk1L⟩ ∈ ((List.finRange L).drop (k + 1)).flatMap seg :=
            List.mem_flatMap.mpr ⟨⟨k + 1, hk1L⟩, hmem, List.mem_append_right _ (List.mem_singleton_self _)⟩
          simp [h] at this
        rw [Option.mem_def, List.head?_eq_some_head hTnext_ne] at hy
        have hyEq : y = (((List.finRange L).drop (k + 1)).flatMap seg).head hTnext_ne :=
          (Option.some.inj hy).symm
        have hinc_y : rootInc H y C[k + 1] := hyEq ▸ hhead_next hk1L hTnext_ne
        have hnxt : (nextIdx ⟨k, hkL⟩).1 = k + 1 := Nat.mod_eq_of_lt hk1L
        have hinc_x : rootInc H x C[k + 1] := by
          rw [hxEq]; simpa [hnxt] using ha_inc2 ⟨k, hkL⟩
        have hxy_ne : x ≠ y := by
          have hsub : seg ⟨k, hkL⟩ ++ ((List.finRange L).drop (k + 1)).flatMap seg =
              ((List.finRange L).drop k).flatMap seg := hT_eq.symm
          have hnd_sub : (seg ⟨k, hkL⟩ ++ ((List.finRange L).drop (k + 1)).flatMap seg).Nodup := by
            rw [hsub]
            have hsplit : Hcyc = ((List.finRange L).take k).flatMap seg ++
                ((List.finRange L).drop k).flatMap seg := by
              dsimp [Hcyc]
              rw [← List.flatMap_append, List.take_append_drop]
            exact (List.nodup_append.mp (hsplit ▸ hHnd)).2.1
          exact (List.nodup_append.mp hnd_sub).2.2 x (hxEq ▸ List.mem_append_right _ (List.mem_singleton_self _))
            y (hyEq ▸ List.head_mem hTnext_ne)
        exact (adj_iff_exists_rootInc hxy_ne).mpr ⟨C[k + 1], hinc_x, hinc_y⟩
      · have hnil : (List.finRange L).drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
        simp [hnil] at hy
  have hHch : Hcyc.IsChain H.Adj := by
    simpa [Hcyc, Nat.sub_self] using (hHch_gen L le_rfl).1
  have hHne : Hcyc ≠ [] := by
    intro h
    have : a ⟨0, hLpos⟩ ∈ Hcyc := hHcov (a ⟨0, hLpos⟩)
    simp [h] at this
  -- Wrap-around closing edge: `Hcyc.getLast = a ⟨L - 1, _⟩` is incident to `C[0]`, and `Hcyc.head` is incident to `C[0]`!
  have hHclose : H.Adj (Hcyc.getLast hHne) (Hcyc.head hHne) := by
    have hhead_inc : rootInc H (Hcyc.head hHne) C[0] := by
      have := (hHch_gen L le_rfl).2 (by omega) (by simpa [Hcyc] using hHne)
      simpa [Hcyc, Nat.sub_self] using this
    have hlast_eq : Hcyc.getLast hHne = a ⟨L - 1, by omega⟩ := by
      have hfr : List.finRange L = (List.finRange L).take (L - 1) ++ [⟨L - 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          by_cases hlt : i < L - 1
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hiEq : i = L - 1 := by simp at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp [hiEq]
      have hH_snoc : Hcyc = ((List.finRange L).take (L - 1)).flatMap seg ++ seg ⟨L - 1, by omega⟩ := by
        change (List.finRange L).flatMap seg = _
        conv_lhs => rw [hfr]
        rw [List.flatMap_append, List.flatMap_singleton]
      have hlast1 : Hcyc.getLast hHne = (seg ⟨L - 1, by omega⟩).getLast (hseg_ne ⟨L - 1, by omega⟩) := by
        have hne_s := hseg_ne ⟨L - 1, by omega⟩
        simp only [hH_snoc]
        exact List.getLast_append_of_ne_nil _ hne_s
      rw [hlast1]; simp [seg]
    have hlast_inc : rootInc H (Hcyc.getLast hHne) C[0] := by
      rw [hlast_eq]
      have hnxt : (nextIdx ⟨L - 1, by omega⟩).1 = 0 := by
        dsimp [nextIdx]; rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      simpa [hnxt] using ha_inc2 ⟨L - 1, by omega⟩
    have hne_end : Hcyc.getLast hHne ≠ Hcyc.head hHne := by
      have hlen2 : 2 ≤ Hcyc.length := by
        have h1 : a ⟨0, hLpos⟩ ∈ Hcyc := hHcov _
        have h2 : a ⟨1, by omega⟩ ∈ Hcyc := hHcov _
        have hne01 : a ⟨0, hLpos⟩ ≠ a ⟨1, by omega⟩ :=
          fun h => by have := congrArg Fin.val (ha_inj h); simp at this
        cases hH : Hcyc with
        | nil => exact (hHne hH).elim
        | cons x t =>
          cases t with
          | nil =>
            rw [hH] at h1 h2; simp at h1 h2; exact (hne01 (h1.trans h2.symm)).elim
          | cons _ _ => simp
      rw [List.getLast_eq_getElem hHne, List.head_eq_getElem_zero hHne]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hHnd)
        (a₁ := ⟨Hcyc.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
      have hval := congrArg Fin.val this; dsimp at hval; omega
    exact (adj_iff_exists_rootInc hne_end).mpr ⟨C[0], hlast_inc, hhead_inc⟩
  exact isHamiltonian_of_cycleList hcard Hcyc hHne hHnd hHch hHcov hHclose

/-! ### Section 4: Shortest-Path Helper & Existence of a Dominating Cycle (`C₆`, `C₅`, or `C₄`) -/

/-- Extract a minimum-length simple chain in a graph `F` from `Start` to `Goal`. -/
private lemma exists_min_chain {β : Type*}
    (R : β → β → Prop) (Start Goal : β → Prop)
    (hEx : ∃ (P : List β) (hP : P ≠ []), P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)) :
    ∃ (P : List β) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP) ∧
      (∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬Start P[i]) ∧
      (∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬Goal P[i]) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (P : List β) (hP : P ≠ []), P.length = n ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)
  have hExN : ∃ n, Good n := by
    obtain ⟨P, hP, hch, hs, hg⟩ := hEx
    exact ⟨P.length, P, hP, rfl, hch, hs, hg⟩
  let n0 := Nat.find hExN
  obtain ⟨P, hP, hPlen, hch, hs, hg⟩ := Nat.find_spec hExN
  have hmin : ∀ m < n0, ¬Good m := fun m hm => Nat.find_min hExN hm
  have hnd : P.Nodup := by
    by_contra hnot
    -- Find `i < j` with `P[i] = P[j]`, splice `P.take i ++ P.drop j`!
    have hex_dup : ∃ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i < j ∧ P[i] = P[j] := by
      have h1 : ∀ (L : List β), ¬L.Nodup →
          ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j] := by
        intro L
        induction L with
        | nil => intro h; exact (h List.nodup_nil).elim
        | cons a t ih =>
          intro hnot'
          rw [List.nodup_cons] at hnot'
          by_cases hat : a ∈ t
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hat
            exact ⟨0, k + 1, by simp, by simp [hk], Nat.succ_pos k, rfl⟩
          · have htnot : ¬t.Nodup := fun hnd' => hnot' ⟨hat, hnd'⟩
            obtain ⟨i, j, hi, hj, hij, heq⟩ := ih htnot
            exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, heq⟩
      exact h1 P hnot
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup
    let P1 := P.take i
    let P2 := P.drop j
    have hP1len : P1.length = i := by simp [P1]; omega
    have hP2len : P2.length = P.length - j := List.length_drop
    have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
    have hP12ne : P1 ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil P1 hP2ne
    have hch1 : P1.IsChain R := hch.prefix (List.take_prefix i P)
    have hch2 : P2.IsChain R := hch.suffix (List.drop_suffix j P)
    have hch12 : (P1 ++ P2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch1, hch2, fun x hx y hy => ?_⟩
      have hi0 : 0 < i := by
        by_contra h0; have hiEq : i = 0 := by omega
        simp [P1, hiEq] at hx
      have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len; omega
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hP2ne] at hy
      have hxEq : x = P[i - 1]'(by omega) := by
        rw [← Option.some.inj hx, List.getLast_eq_getElem hP1ne]
        simp only [hP1len, P1, List.getElem_take]
      have hyEq : y = P[j]'hj := by
        rw [← Option.some.inj hy, List.head_eq_getElem_zero hP2ne]
        simp only [P2, List.getElem_drop, Nat.add_zero]
      rw [hxEq, hyEq, ← heq]
      have := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      simpa [show i - 1 + 1 = i by omega] using this
    have hhead12 : (P1 ++ P2).head hP12ne = P.head hP := by
      cases i with
      | zero =>
        simp only [P1, List.take_zero, List.nil_append]
        rw [List.head_eq_getElem_zero hP2ne, List.head_eq_getElem_zero hP]
        simp only [P2, List.getElem_drop, Nat.add_zero]; exact heq.symm
      | succ i' =>
        have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
        rw [List.head_append_of_ne_nil hP1ne, List.head_eq_getElem_zero hP1ne,
          List.head_eq_getElem_zero hP]
        simp [P1]
    have hlast12 : (P1 ++ P2).getLast hP12ne = P.getLast hP := by
      rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_eq_getElem hP2ne,
        List.getLast_eq_getElem hP]
      simp only [hP2len, P2, List.getElem_drop]
      congr 1; omega
    have hlt : (P1 ++ P2).length < n0 := by simp [hP1len, hP2len]; omega
    exact hmin _ hlt ⟨P1 ++ P2, hP12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ hg⟩
  have hnoS : ∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬Start P[i] := by
    intro i hi hi0 hsi
    let P' := P.drop i
    have hP'len : P'.length = P.length - i := List.length_drop
    have hP'ne : P' ≠ [] := by intro h; simp [h] at hP'len; omega
    have hhd : P'.head hP'ne = P[i] := by rw [List.head_eq_getElem_zero hP'ne]; simp [P']
    have hls : P'.getLast hP'ne = P.getLast hP := by
      rw [List.getLast_eq_getElem hP'ne, List.getLast_eq_getElem hP]
      simp only [hP'len, P', List.getElem_drop]; congr 1; omega
    exact hmin P'.length (by omega) ⟨P', hP'ne, rfl, hch.suffix (List.drop_suffix i P), hhd ▸ hsi, hls ▸ hg⟩
  have hnoG : ∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬Goal P[i] := by
    intro i hi hilt hgi
    let P' := P.take (i + 1)
    have hP'len : P'.length = i + 1 := by simp [P']; omega
    have hP'ne : P' ≠ [] := by intro h; simp [h] at hP'len
    have hhd : P'.head hP'ne = P.head hP := by
      rw [List.head_eq_getElem_zero hP'ne, List.head_eq_getElem_zero hP]; simp [P']
    have hls : P'.getLast hP'ne = P[i] := by
      rw [List.getLast_eq_getElem hP'ne]
      simp only [hP'len, P', List.getElem_take, Nat.add_sub_cancel]
    exact hmin P'.length (by omega) ⟨P', hP'ne, rfl, hch.prefix (List.take_prefix (i + 1) P), hhd ▸ hs, hls ▸ hgi⟩
  exact ⟨P, hP, hnd, hch, hs, hg, hnoS, hnoG⟩

/-- Helper: rotating a `IsRootCycle` list `C` to start at index `i < C.length`. -/
private lemma rotate_rootCycle {α : Type*} {H : SimpleGraph α}
    {C : List (Finset α ⊕ α)} (hC : IsRootCycle H C) {i : ℕ} (hi : i < C.length) :
    let C' := C.drop i ++ C.take i
    C'.length = C.length ∧ C'.Nodup ∧ C'.IsChain (rootGraph H).Adj ∧
      (∀ w, w ∈ C' ↔ w ∈ C) ∧
      ∃ hC' : C' ≠ [], C'.head hC' = C[i] ∧ (rootGraph H).Adj (C'.getLast hC') (C'.head hC') := by
  obtain ⟨hL3, hnd, hch, hCne, hclose⟩ := hC
  let C' := C.drop i ++ C.take i
  have hlen : C'.length = C.length := by simp [C']; omega
  have hperm : C'.Perm C := by
    have h1 : (C.drop i ++ C.take i).Perm (C.take i ++ C.drop i) := List.perm_append_comm
    simpa [C', List.take_append_drop] using h1
  have hnd' : C'.Nodup := hperm.nodup_iff.mpr hnd
  have hmem : ∀ w, w ∈ C' ↔ w ∈ C := fun w => hperm.mem_iff
  have hd_ne : C.drop i ≠ [] := by intro h; have := List.length_drop (l := C) (i := i); simp [h] at this; omega
  have hC'ne : C' ≠ [] := List.append_ne_nil_of_left_ne_nil hd_ne _
  have hhd : C'.head hC'ne = C[i] := by
    rw [List.head_append_of_ne_nil hd_ne, List.head_eq_getElem_zero hd_ne]; simp
  have hch' : C'.IsChain (rootGraph H).Adj := by
    rw [List.isChain_append]
    refine ⟨hch.suffix (List.drop_suffix i C), hch.prefix (List.take_prefix i C), fun x hx y hy => ?_⟩
    have hi0 : 0 < i := by
      by_contra h0
      have hiEq : i = 0 := by omega
      simp [hiEq] at hy
    have ht_ne : C.take i ≠ [] := by
      intro h
      have hlen_t : (C.take i).length = i := by simp; omega
      simp [h] at hlen_t
      omega
    rw [Option.mem_def, List.getLast?_eq_some_getLast hd_ne] at hx
    rw [Option.mem_def, List.head?_eq_some_head ht_ne] at hy
    have hxEq : x = C.getLast hCne := by
      rw [← Option.some.inj hx, List.getLast_eq_getElem hd_ne, List.getLast_eq_getElem hCne]
      simp only [List.length_drop, List.getElem_drop]; congr 1; omega
    have hyEq : y = C.head hCne := by
      rw [← Option.some.inj hy, List.head_eq_getElem_zero ht_ne, List.head_eq_getElem_zero hCne]; simp
    rw [hxEq, hyEq]; exact hclose
  have hclose' : (rootGraph H).Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
    cases i with
    | zero =>
      have hEq : C' = C := by simp [C']
      simpa [hEq] using hclose
    | succ i' =>
      have ht_ne : C.take (i' + 1) ≠ [] := by
        intro h
        have hlen_t : (C.take (i' + 1)).length = i' + 1 := by simp; omega
        simp [h] at hlen_t
      have hlast : C'.getLast hC'ne = C[i']'(by omega) := by
        rw [List.getLast_append_of_ne_nil _ ht_ne, List.getLast_eq_getElem ht_ne]
        have htl : (C.take (i' + 1)).length = i' + 1 := by simp; omega
        simp only [htl, List.getElem_take, Nat.add_sub_cancel]
      rw [hlast, hhd]
      exact List.isChain_iff_getElem.mp hch i' hi
  exact ⟨hlen, hnd', hch', hmem, hC'ne, hhd, hclose'⟩

/-- Helper: reachability in `rootGraph H` between endpoints of any two `H`-vertices. -/
private lemma rootGraph_reachable_of_connected {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hconn : H.Connected)
    {u v : α} {wu wv : Finset α ⊕ α} (hu : rootInc H u wu) (hv : rootInc H v wv) :
    (rootGraph H).Reachable wu wv := by
  obtain ⟨p⟩ := hconn u v
  have aux : ∀ {a b : α}, H.Walk a b →
      ∀ {wa wb : Finset α ⊕ α}, rootInc H a wa → rootInc H b wb → (rootGraph H).Reachable wa wb := by
    intro a b q
    induction q with
    | @nil u0 =>
      intro wa wb hwa hwb
      by_cases heq : wa = wb
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, u0, hwa, hwb⟩
    | @cons a c d hac q' ih =>
      intro wa wd hwa hwd
      obtain ⟨w', hwa', hwc'⟩ := (adj_iff_exists_rootInc hac.ne).mp hac
      have hstep : (rootGraph H).Reachable wa w' := by
        by_cases heq : wa = w'
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, a, hwa, hwa'⟩
      exact hstep.trans (ih hwc' hwd)
  exact aux p hu hv

/-- Helper: every cycle in `rootGraph H` has length `4, 5,` or `6` when `H` is closed and
`{K_{1,3}, P₆}`-free. -/
private lemma rootCycle_length_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hclaw : IsClawFree H) (hp6 : IsP6Free H)
    (hclosed : ∀ v : α, ¬IsEligible H v)
    {C : List (Finset α ⊕ α)} (hC : IsRootCycle H C) :
    4 ≤ C.length ∧ C.length ≤ 6 := by
  obtain ⟨hL3, hnd, hch, hne, hclose⟩ := hC
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have h3 : C.length = 3 := by omega
    rcases hCeq : C with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [hCeq] at h3
    subst hCeq
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h20 : (rootGraph H).Adj w₂ w₀ := by simpa using hclose
    exact rootGraph_triangle_free hclaw hclosed hch.1 hch.2 h20.symm
  · by_contra hgt
    exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hnd hch (by omega)

/-- Helper for `rootGraph_C4_opposite_attach`: given a 4-cycle `[a₀, a₁, a₂, a₃]` and an
undominated `H`-vertex `u` with endpoints `z ≠ z'` outside the cycle, if `z` is adjacent to `a₀`
in `rootGraph H`, then `z` must also be adjacent to the opposite vertex `a₂`. -/
private lemma rootGraph_C4_attach_opposite_of_adj {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity H)
    (hclaw : IsClawFree H) (hp6 : IsP6Free H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hno56 : ∀ C, IsRootCycle H C → C.length = 4)
    {a₀ a₁ a₂ a₃ z z' : Finset α ⊕ α} {u : α}
    (hA : IsRootCycle H [a₀, a₁, a₂, a₃])
    (hzz' : z ≠ z') (huz : rootInc H u z) (huz' : rootInc H u z')
    (hzA : z ∉ [a₀, a₁, a₂, a₃]) (hz'A : z' ∉ [a₀, a₁, a₂, a₃])
    (hza0 : (rootGraph H).Adj z a₀) :
    (rootGraph H).Adj z a₂ := by
  obtain ⟨_, hAnd, hAch, _, hAclose⟩ := hA
  have hA01 : (rootGraph H).Adj a₀ a₁ := (List.isChain_cons_cons.mp hAch).1
  have hA12 : (rootGraph H).Adj a₁ a₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hAch).2).1
  have hA23 : (rootGraph H).Adj a₂ a₃ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hAch).2).2).1
  have hA30 : (rootGraph H).Adj a₃ a₀ := by simpa using hAclose
  obtain ⟨hne_za0, e0, he0_z, he0_a0⟩ := id hza0
  have hu_ne_e0 : u ≠ e0 := by
    intro h; subst h
    rcases rootInc_third_eq hclaw hclosed hzz' huz huz' he0_a0 with heq | heq
    · exact hzA (heq ▸ by simp)
    · exact hz'A (heq ▸ by simp)
  obtain ⟨hne_a12, c1, hc1_1, hc1_2⟩ := id hA12
  have hc1_ne_e0 : c1 ≠ e0 := by
    intro h; subst h
    rcases rootInc_third_eq hclaw hclosed hne_a12 hc1_1 hc1_2 he0_z with heq | heq
    · exact hzA (heq ▸ by simp)
    · exact hzA (heq ▸ by simp)
  -- Shortest path `R` in `rootGraphWithout H e0` from `{z, z'}` to `[a₀, a₁, a₂, a₃]`.
  have hExR : ∃ (R : List (Finset α ⊕ α)) (hR : R ≠ []),
      R.IsChain (rootGraphWithout H e0).Adj ∧ (R.head hR = z ∨ R.head hR = z') ∧
      R.getLast hR ∈ [a₀, a₁, a₂, a₃] := by
    obtain ⟨p⟩ := rootGraphWithout_reachable h2 e0 hu_ne_e0 hc1_ne_e0 huz hc1_1
    exact ⟨p.support, p.support_ne_nil, p.isChain_adj_support,
      Or.inl (by simp [Walk.head_support]), by simp [Walk.getLast_support]⟩
  obtain ⟨R, hRne, hRnd, hRch', hRhead, hRlast, hRnoS, hRnoG⟩ :=
    exists_min_chain (rootGraphWithout H e0).Adj (fun w => w = z ∨ w = z')
      (fun w => w ∈ [a₀, a₁, a₂, a₃]) hExR
  have hRch : R.IsChain (rootGraph H).Adj :=
    hRch'.imp (fun _ _ ⟨hne, v, _, h1, h2⟩ => ⟨hne, v, h1, h2⟩)
  have hR2 : 2 ≤ R.length := by
    by_contra hlt
    have hlen1 : R.length = 1 := by have := List.length_pos_of_ne_nil hRne; omega
    have hEq : R.head hRne = R.getLast hRne := by
      rw [List.head_eq_getElem_zero hRne, List.getLast_eq_getElem hRne]; congr 1; omega
    rcases hRhead with hh | hh
    · exact hzA (hh ▸ hEq ▸ hRlast)
    · exact hz'A (hh ▸ hEq ▸ hRlast)
  have hR_init_not_A : ∀ (i : ℕ) (hi : i < R.length), i + 1 < R.length → R[i] ∉ [a₀, a₁, a₂, a₃] :=
    fun i hi hilt => hRnoG i hi hilt
  have hR_tail_not_zz' : ∀ (i : ℕ) (hi : i < R.length), 0 < i → R[i] ≠ z ∧ R[i] ≠ z' := by
    intro i hi hi0; have := hRnoS i hi hi0; push Not at this; exact this
  let Rinit := R.take (R.length - 1)
  have hRinit_len : Rinit.length = R.length - 1 := by simp [Rinit]
  have hRinit_ne : Rinit ≠ [] := by intro h; simp [h] at hRinit_len; omega
  have hR_eq_snoc : R = Rinit ++ [R.getLast hRne] := by
    apply List.ext_getElem
    · simp [hRinit_len]; omega
    · intro i hi1 hi2
      by_cases hlt : i < Rinit.length
      · rw [List.getElem_append_left hlt]; simp [Rinit]
      · have hiEq : i = Rinit.length := by simp at hi2; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hiEq, Nat.sub_self, List.getElem_singleton, List.getLast_eq_getElem hRne]
        congr 1
  have hRinit_not_A : ∀ w ∈ Rinit, w ∉ [a₀, a₁, a₂, a₃] := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simp only [Rinit, List.getElem_take]
    exact hR_init_not_A i (by omega) (by omega)
  have hRinit_nd : Rinit.Nodup := (List.nodup_append.mp (hR_eq_snoc ▸ hRnd)).1
  have hRinit_ch : Rinit.IsChain (rootGraph H).Adj := hRch.prefix (List.take_prefix _ R)
  have hRinit_head : Rinit.head hRinit_ne = R.head hRne := by
    rw [List.head_eq_getElem_zero hRinit_ne, List.head_eq_getElem_zero hRne]; simp [Rinit]
  have hRinit_last_adj : (rootGraph H).Adj (Rinit.getLast hRinit_ne) (R.getLast hRne) := by
    have h1 := (List.isChain_append.mp (hR_eq_snoc ▸ hRch)).2.2
      (Rinit.getLast hRinit_ne) (by rw [Option.mem_def, List.getLast?_eq_some_getLast hRinit_ne])
      (R.getLast hRne) (by simp)
    exact h1
  have hno_cyc_ge5 : ∀ (K : List (Finset α ⊕ α)),
      5 ≤ K.length → K.Nodup → K.IsChain (rootGraph H).Adj →
      (∃ hK : K ≠ [], (rootGraph H).Adj (K.getLast hK) (K.head hK)) → False := by
    intro K hK5 hKnd hKch ⟨hKne, hKcl⟩
    have h4 := hno56 K ⟨by omega, hKnd, hKch, hKne, hKcl⟩
    omega
  have hno_cyc_3 : ∀ (K : List (Finset α ⊕ α)),
      K.length = 3 → K.Nodup → K.IsChain (rootGraph H).Adj →
      (∃ hK : K ≠ [], (rootGraph H).Adj (K.getLast hK) (K.head hK)) → False := by
    intro K hK3 hKnd hKch ⟨hKne, hKcl⟩
    have h4 := hno56 K ⟨by omega, hKnd, hKch, hKne, hKcl⟩
    omega
  rcases hRhead with hRx | hRy
  · -- **Subcase 2 (`R.head = z`)**: `R[1] ≠ a₀` (since edge `z — a₀` is `e0`, removed from `rootGraphWithout H e0`!).
    have hR1_ne_a0 : R[1]'(by omega) ≠ a₀ := by
      intro h1a0
      have hadj' := List.isChain_iff_getElem.mp hRch' 0 (by omega)
      have hR0 : R[0]'(by omega) = z := by rw [← List.head_eq_getElem_zero hRne, hRx]
      rw [hR0, h1a0] at hadj'
      obtain ⟨_, v, hve0, hvz, hva0⟩ := hadj'
      exact hve0 (unique_of_rootAdj hclaw hclosed hne_za0 hvz hva0 he0_z he0_a0)
    have ha0_not_Rinit : a₀ ∉ Rinit := fun h => hRinit_not_A a₀ h (by simp)
    have ha0Rinit_ch : (a₀ :: Rinit).IsChain (rootGraph H).Adj := by
      cases hRi : Rinit with
      | nil => exact (hRinit_ne hRi).elim
      | cons r0 rt =>
        rw [List.isChain_cons_cons]
        have hr0 : r0 = z := by
          have : r0 = Rinit.head hRinit_ne := by simp [hRi]
          rw [this, hRinit_head, hRx]
        exact ⟨hr0 ▸ hza0.symm, hRi ▸ hRinit_ch⟩
    have ha0Rinit_nd : (a₀ :: Rinit).Nodup := List.nodup_cons.mpr ⟨ha0_not_Rinit, hRinit_nd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRlast
    rcases hRlast with hgl | hgl | hgl | hgl
    · -- `R.getLast = a₀`
      have hR3 : 3 ≤ R.length := by
        by_contra hlt
        have h2 : R.length = 2 := by omega
        have : R[1]'(by omega) = a₀ := by
          rw [← hgl, List.getLast_eq_getElem hRne]; congr 1; omega
        exact hR1_ne_a0 this
      have hcl : (rootGraph H).Adj ((a₀ :: Rinit).getLast (List.cons_ne_nil a₀ Rinit)) a₀ := by
        rw [List.getLast_cons hRinit_ne, ← hgl]; exact hRinit_last_adj
      by_cases hR4 : R.length = 4
      · let P7 := [a₃, a₂, a₁, a₀] ++ Rinit
        have hP7len : 7 ≤ P7.length := by simp [P7, hRinit_len]; omega
        have hP7nd : P7.Nodup := by
          rw [List.nodup_append]
          refine ⟨?_, hRinit_nd, fun v hv1 w hw2 heq => hRinit_not_A w hw2 (by
            rw [← heq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 ⊢
            rcases hv1 with rfl | rfl | rfl | rfl <;> simp)⟩
          have hp : [a₃, a₂, a₁, a₀].Perm [a₀, a₁, a₂, a₃] := by
            simpa using List.reverse_perm [a₀, a₁, a₂, a₃]
          exact hp.nodup_iff.mpr hAnd
        have hP7ch : P7.IsChain (rootGraph H).Adj := by
          have h1 : [a₃, a₂, a₁, a₀].IsChain (rootGraph H).Adj := by
            simp [hA23.symm, hA12.symm, hA01.symm]
          rw [List.isChain_append]
          refine ⟨h1, hRinit_ch, fun x hx y hy => ?_⟩
          simp only [Option.mem_def, List.getLast?_cons, Option.some.injEq] at hx
          rw [Option.mem_def, List.head?_eq_some_head hRinit_ne, hRinit_head, hRx] at hy
          rw [← hx, ← Option.some.inj hy]; exact hza0.symm
        exact (rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch hP7len).elim
      · by_cases hR3eq : R.length = 3
        · exact (hno_cyc_3 (a₀ :: Rinit) (by simp [hRinit_len]; omega) ha0Rinit_nd ha0Rinit_ch
            ⟨List.cons_ne_nil a₀ Rinit, by simpa using hcl⟩).elim
        · exact (hno_cyc_ge5 (a₀ :: Rinit) (by simp [hRinit_len]; omega) ha0Rinit_nd ha0Rinit_ch
            ⟨List.cons_ne_nil a₀ Rinit, by simpa using hcl⟩).elim
    · -- `R.getLast = a₁`
      by_cases hR2eq : R.length = 2
      · have hza1 : (rootGraph H).Adj z a₁ := by
          have h1 : Rinit = [z] := by
            cases hRi : Rinit with
            | nil => exact (hRinit_ne hRi).elim
            | cons r0 rt =>
              cases rt with
              | nil =>
                have : r0 = z := by
                  have : r0 = Rinit.head hRinit_ne := by simp [hRi]
                  rw [this, hRinit_head, hRx]
                rw [this]
              | cons _ _ => simp [hRi] at hRinit_len; omega
          have h2 : Rinit.getLast hRinit_ne = z := by simp [h1]
          rw [← h2, ← hgl]; exact hRinit_last_adj
        exact (rootGraph_triangle_free hclaw hclosed hza0 hA01 hza1).elim
      · let Cbig := (a₀ :: Rinit) ++ [a₁, a₂, a₃]
        have hCbig_nd : Cbig.Nodup := by
          rw [List.nodup_append]
          refine ⟨ha0Rinit_nd, (List.nodup_cons.mp hAnd).2, fun v hv w hw heq => ?_⟩
          subst heq
          rcases List.mem_cons.mp hv with rfl | hvR
          · exact (List.nodup_cons.mp hAnd).1 hw
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ hw)
        have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
          rw [List.isChain_append]
          refine ⟨ha0Rinit_ch, by simp [hA12, hA23], fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ Rinit),
            List.getLast_cons hRinit_ne] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
        have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)))
            (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _))) := by
          have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)) = a₃ := by
            simp [Cbig]
          have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)) = a₀ := by
            simp [Cbig]
          rw [h1, h2]; exact hA30
        exact (hno_cyc_ge5 Cbig (by simp [Cbig, hRinit_len]; omega) hCbig_nd hCbig_ch
          ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _), hCbig_cl⟩).elim
    · -- `R.getLast = a₂`
      by_cases hR2eq : R.length = 2
      · have h1 : Rinit = [z] := by
          cases hRi : Rinit with
          | nil => exact (hRinit_ne hRi).elim
          | cons r0 rt =>
            cases rt with
            | nil =>
              have : r0 = z := by
                have : r0 = Rinit.head hRinit_ne := by simp [hRi]
                rw [this, hRinit_head, hRx]
              rw [this]
            | cons _ _ => simp [hRi] at hRinit_len; omega
        have h2 : Rinit.getLast hRinit_ne = z := by simp [h1]
        rw [← h2, ← hgl]; exact hRinit_last_adj
      · let Cbig := (a₀ :: Rinit) ++ [a₂, a₃]
        have hCbig_nd : Cbig.Nodup := by
          rw [List.nodup_append]
          refine ⟨ha0Rinit_nd, (List.nodup_cons.mp (List.nodup_cons.mp hAnd).2).2, fun v hv w hw heq => ?_⟩
          subst heq
          rcases List.mem_cons.mp hv with rfl | hvR
          · exact (List.nodup_cons.mp hAnd).1 (List.mem_cons_of_mem a₁ hw)
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem a₁ hw))
        have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
          rw [List.isChain_append]
          refine ⟨ha0Rinit_ch, by simp [hA23], fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ Rinit),
            List.getLast_cons hRinit_ne] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
        have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)))
            (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _))) := by
          have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)) = a₃ := by
            simp [Cbig]
          have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)) = a₀ := by
            simp [Cbig]
          rw [h1, h2]; exact hA30
        exact (hno_cyc_ge5 Cbig (by simp [Cbig, hRinit_len]; omega) hCbig_nd hCbig_ch
          ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _), hCbig_cl⟩).elim
    · -- `R.getLast = a₃`
      by_cases hR2eq : R.length = 2
      · have hza3 : (rootGraph H).Adj z a₃ := by
          have h1 : Rinit = [z] := by
            cases hRi : Rinit with
            | nil => exact (hRinit_ne hRi).elim
            | cons r0 rt =>
              cases rt with
              | nil =>
                have : r0 = z := by
                  have : r0 = Rinit.head hRinit_ne := by simp [hRi]
                  rw [this, hRinit_head, hRx]
                rw [this]
              | cons _ _ => simp [hRi] at hRinit_len; omega
          have h2 : Rinit.getLast hRinit_ne = z := by simp [h1]
          rw [← h2, ← hgl]; exact hRinit_last_adj
        exact (rootGraph_triangle_free hclaw hclosed hza0 hA30.symm hza3).elim
      · let Cbig := (a₀ :: Rinit) ++ [a₃, a₂, a₁]
        have hCbig_nd : Cbig.Nodup := by
          rw [List.nodup_append]
          have hnd321 : [a₃, a₂, a₁].Nodup := by
            have hp : [a₃, a₂, a₁].Perm [a₁, a₂, a₃] := by simpa using List.reverse_perm [a₁, a₂, a₃]
            exact hp.nodup_iff.mpr (List.nodup_cons.mp hAnd).2
          refine ⟨ha0Rinit_nd, hnd321, fun v hv w hw heq => ?_⟩
          subst heq
          have hwA : v ∈ [a₁, a₂, a₃] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
            rcases hw with rfl | rfl | rfl <;> simp
          rcases List.mem_cons.mp hv with rfl | hvR
          · exact (List.nodup_cons.mp hAnd).1 hwA
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ hwA)
        have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
          rw [List.isChain_append]
          refine ⟨ha0Rinit_ch, by simp [hA23.symm, hA12.symm], fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ Rinit),
            List.getLast_cons hRinit_ne] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
        have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)))
            (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _))) := by
          have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)) = a₁ := by
            simp [Cbig]
          have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)) = a₀ := by
            simp [Cbig]
          rw [h1, h2]; exact hA01.symm
        exact (hno_cyc_ge5 Cbig (by simp [Cbig, hRinit_len]; omega) hCbig_nd hCbig_ch
          ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _), hCbig_cl⟩).elim
  · -- **Subcase 1 (`R.head = z'`)**: `z ∉ Rinit`, so `a₀ :: z :: Rinit` has length `R.length + 1 ≥ 3`!
    exfalso
    have hz_not_Rinit : z ∉ Rinit := by
      intro hzR
      obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hzR
      simp only [Rinit, List.getElem_take] at hri
      cases i with
      | zero =>
        have h0 : R[0]'(by omega) = z' := by rw [← List.head_eq_getElem_zero hRne, hRy]
        exact hzz' (hri.symm.trans h0)
      | succ i' =>
        exact (hR_tail_not_zz' (i' + 1) (by omega) (Nat.succ_pos i')).1 hri
    have ha0_not_Rinit : a₀ ∉ Rinit := fun h => hRinit_not_A a₀ h (by simp)
    have ha0_ne_z : a₀ ≠ z := fun h => hzA (h ▸ by simp)
    have ha0zR_nd : (a₀ :: z :: Rinit).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨by simp [ha0_ne_z, ha0_not_Rinit], hz_not_Rinit, hRinit_nd⟩
    have ha0zR_ch : (a₀ :: z :: Rinit).IsChain (rootGraph H).Adj := by
      rw [List.isChain_cons_cons]
      refine ⟨hza0.symm, ?_⟩
      cases hRi : Rinit with
      | nil => exact (hRinit_ne hRi).elim
      | cons r0 rt =>
        rw [List.isChain_cons_cons]
        have hr0 : r0 = z' := by
          have : r0 = Rinit.head hRinit_ne := by simp [hRi]
          rw [this, hRinit_head, hRy]
        exact ⟨hr0 ▸ ⟨hzz', u, huz, huz'⟩, hRi ▸ hRinit_ch⟩
    have hlast_a0zR : (a₀ :: z :: Rinit).getLast (List.cons_ne_nil a₀ (z :: Rinit)) =
        Rinit.getLast hRinit_ne := by
      rw [List.getLast_cons (List.cons_ne_nil z Rinit), List.getLast_cons hRinit_ne]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hRlast
    rcases hRlast with hgl | hgl | hgl | hgl
    · -- `R.getLast = a₀`
      have hcl : (rootGraph H).Adj ((a₀ :: z :: Rinit).getLast (List.cons_ne_nil a₀ _)) a₀ := by
        rw [hlast_a0zR, ← hgl]; exact hRinit_last_adj
      by_cases hR2eq : R.length = 2
      · exact hno_cyc_3 (a₀ :: z :: Rinit) (by simp [hRinit_len]; omega) ha0zR_nd ha0zR_ch
          ⟨List.cons_ne_nil a₀ _, by simpa using hcl⟩
      · by_cases hR3eq : R.length = 3
        · let P7 := [a₃, a₂, a₁, a₀, z] ++ Rinit
          have hP7nd : P7.Nodup := by
            rw [List.nodup_append]
            have h5nd : [a₃, a₂, a₁, a₀, z].Nodup := by
              have hp : [a₃, a₂, a₁, a₀].Perm [a₀, a₁, a₂, a₃] := by
                simpa using List.reverse_perm [a₀, a₁, a₂, a₃]
              have h4nd : [a₃, a₂, a₁, a₀].Nodup := hp.nodup_iff.mpr hAnd
              have hp2 : [a₃, a₂, a₁, a₀, z].Perm (z :: [a₃, a₂, a₁, a₀]) := by
                simpa using (List.perm_append_comm (l₁ := [a₃, a₂, a₁, a₀]) (l₂ := [z]))
              refine hp2.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, h4nd⟩)
              intro h; exact hzA (hp.mem_iff.mp h)
            refine ⟨h5nd, hRinit_nd, fun v hv w hw heq => ?_⟩
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact hRinit_not_A _ hw (by simp)
            · exact hRinit_not_A _ hw (by simp)
            · exact hRinit_not_A _ hw (by simp)
            · exact hRinit_not_A _ hw (by simp)
            · exact hz_not_Rinit hw
          have hP7ch : P7.IsChain (rootGraph H).Adj := by
            rw [List.isChain_append]
            refine ⟨by simp [hA23.symm, hA12.symm, hA01.symm, hza0.symm], hRinit_ch, fun x hx y hy => ?_⟩
            simp only [Option.mem_def, List.getLast?_cons, Option.some.injEq] at hx
            rw [Option.mem_def, List.head?_eq_some_head hRinit_ne, hRinit_head, hRy] at hy
            rw [← hx, ← Option.some.inj hy]; exact ⟨hzz', u, huz, huz'⟩
          exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch (by simp [P7, hRinit_len]; omega)
        · exact hno_cyc_ge5 (a₀ :: z :: Rinit) (by simp [hRinit_len]; omega) ha0zR_nd ha0zR_ch
            ⟨List.cons_ne_nil a₀ _, by simpa using hcl⟩
    · -- `R.getLast = a₁`
      let Cbig := (a₀ :: z :: Rinit) ++ [a₁, a₂, a₃]
      have hCbig_nd : Cbig.Nodup := by
        rw [List.nodup_append]
        refine ⟨ha0zR_nd, (List.nodup_cons.mp hAnd).2, fun v hv w hw heq => ?_⟩
        subst heq
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (List.nodup_cons.mp hAnd).1 hw
        · rcases List.mem_cons.mp hv' with rfl | hvR
          · exact hzA (List.mem_cons_of_mem a₀ hw)
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ hw)
      have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
        rw [List.isChain_append]
        refine ⟨ha0zR_ch, by simp [hA12, hA23], fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ _), hlast_a0zR] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
      have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)))
          (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _))) := by
        have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)) = a₃ := by
          simp [Cbig]
        have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _)) = a₀ := by
          simp [Cbig]
        rw [h1, h2]; exact hA30
      exact hno_cyc_ge5 Cbig (by simp [Cbig]) hCbig_nd hCbig_ch
        ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₁ _), hCbig_cl⟩
    · -- `R.getLast = a₂`
      let Cbig := (a₀ :: z :: Rinit) ++ [a₂, a₃]
      have hCbig_nd : Cbig.Nodup := by
        rw [List.nodup_append]
        refine ⟨ha0zR_nd, (List.nodup_cons.mp (List.nodup_cons.mp hAnd).2).2, fun v hv w hw heq => ?_⟩
        subst heq
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (List.nodup_cons.mp hAnd).1 (List.mem_cons_of_mem a₁ hw)
        · rcases List.mem_cons.mp hv' with rfl | hvR
          · exact hzA (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem a₁ hw))
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem a₁ hw))
      have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
        rw [List.isChain_append]
        refine ⟨ha0zR_ch, by simp [hA23], fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ _), hlast_a0zR] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
      have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)))
          (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _))) := by
        have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)) = a₃ := by
          simp [Cbig]
        have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _)) = a₀ := by
          simp [Cbig]
        rw [h1, h2]; exact hA30
      exact hno_cyc_ge5 Cbig (by simp [Cbig, hRinit_len]; omega) hCbig_nd hCbig_ch
        ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₂ _), hCbig_cl⟩
    · -- `R.getLast = a₃`
      let Cbig := (a₀ :: z :: Rinit) ++ [a₃, a₂, a₁]
      have hCbig_nd : Cbig.Nodup := by
        rw [List.nodup_append]
        have hnd321 : [a₃, a₂, a₁].Nodup := by
          have hp : [a₃, a₂, a₁].Perm [a₁, a₂, a₃] := by simpa using List.reverse_perm [a₁, a₂, a₃]
          exact hp.nodup_iff.mpr (List.nodup_cons.mp hAnd).2
        refine ⟨ha0zR_nd, hnd321, fun v hv w hw heq => ?_⟩
        subst heq
        have hwA : v ∈ [a₁, a₂, a₃] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
          rcases hw with rfl | rfl | rfl <;> simp
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (List.nodup_cons.mp hAnd).1 hwA
        · rcases List.mem_cons.mp hv' with rfl | hvR
          · exact hzA (List.mem_cons_of_mem a₀ hwA)
          · exact hRinit_not_A v hvR (List.mem_cons_of_mem a₀ hwA)
      have hCbig_ch : Cbig.IsChain (rootGraph H).Adj := by
        rw [List.isChain_append]
        refine ⟨ha0zR_ch, by simp [hA23.symm, hA12.symm], fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a₀ _), hlast_a0zR] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← Option.some.inj hx, ← hy, ← hgl]; exact hRinit_last_adj
      have hCbig_cl : (rootGraph H).Adj (Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)))
          (Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _))) := by
        have h1 : Cbig.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)) = a₁ := by
          simp [Cbig]
        have h2 : Cbig.head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _)) = a₀ := by
          simp [Cbig]
        rw [h1, h2]; exact hA01.symm
      exact hno_cyc_ge5 Cbig (by simp [Cbig]) hCbig_nd hCbig_ch
        ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a₃ _), hCbig_cl⟩

/-- **Opposite-Attachment Claim** for the `C₄`-only regime:
If `rootGraph H` has no `C₅` and no `C₆`, then for ANY `C₄` (`w₀ - w₁ - w₂ - w₃ - w₀`) and ANY
undominated `H`-vertex `u` (both endpoints `x, y` outside `C₄`), one of `x, y` is adjacent in
`rootGraph H` to two opposite vertices of `C₄`. -/
private lemma rootGraph_C4_opposite_attach {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity H)
    (hclaw : IsClawFree H) (hp6 : IsP6Free H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hno56 : ∀ C, IsRootCycle H C → C.length = 4)
    {w₀ w₁ w₂ w₃ : Finset α ⊕ α}
    (hC4 : IsRootCycle H [w₀, w₁, w₂, w₃])
    {u : α} {x y : Finset α ⊕ α} (hxy : x ≠ y)
    (hux : rootInc H u x) (huy : rootInc H u y)
    (hxC : x ∉ [w₀, w₁, w₂, w₃]) (hyC : y ∉ [w₀, w₁, w₂, w₃]) :
    (((rootGraph H).Adj x w₀ ∧ (rootGraph H).Adj x w₂) ∨
     ((rootGraph H).Adj x w₁ ∧ (rootGraph H).Adj x w₃)) ∨
    (((rootGraph H).Adj y w₀ ∧ (rootGraph H).Adj y w₂) ∨
     ((rootGraph H).Adj y w₁ ∧ (rootGraph H).Adj y w₃)) := by
  have hconnH : H.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let C : List (Finset α ⊕ α) := [w₀, w₁, w₂, w₃]
  have hattach_from := @rootGraph_C4_attach_opposite_of_adj _ _ _ H h2 hclaw hp6 hclosed hno56
  -- Take a shortest `rootGraph H`-chain `Q` from `{x, y}` to `C = [w₀, w₁, w₂, w₃]`.
  obtain ⟨_, e01, he01_0, _⟩ := (List.isChain_cons_cons.mp hC4.2.2.1).1
  have hExQ : ∃ (Q : List (Finset α ⊕ α)) (hQ : Q ≠ []),
      Q.IsChain (rootGraph H).Adj ∧ (Q.head hQ = x ∨ Q.head hQ = y) ∧ Q.getLast hQ ∈ C := by
    obtain ⟨p⟩ := rootGraph_reachable_of_connected hconnH hux he01_0
    exact ⟨p.support, p.support_ne_nil, p.isChain_adj_support,
      Or.inl (by simp [Walk.head_support]), by simp [C, Walk.getLast_support]⟩
  obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQnoS, hQnoG⟩ :=
    exists_min_chain (rootGraph H).Adj (fun w => w = x ∨ w = y) (fun w => w ∈ C) hExQ
  -- Show `Q.length = 2` (if `≥ 3`, `[other] ++ Q ++ C_rot.tail` is a `P₇`!).
  have hQlen2 : Q.length = 2 := by
    have hQge2 : 2 ≤ Q.length := by
      by_contra hlt
      have h1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
      rcases hQhead with hh | hh
      · exact hxC (hh ▸ hEq ▸ hQlast)
      · exact hyC (hh ▸ hEq ▸ hQlast)
    by_contra hne2
    have hQge3 : 3 ≤ Q.length := by omega
    obtain ⟨idx, hidx, hCidx⟩ := List.getElem_of_mem hQlast
    obtain ⟨hCr_len, hCr_nd, hCr_ch, hCr_mem, hCr_ne, hCr_head, _⟩ := rotate_rootCycle hC4 hidx
    set Cr := C.drop idx ++ C.take idx
    have hCr_tail_ch : Cr.tail.IsChain (rootGraph H).Adj := by
      cases hCreq : Cr with
      | nil => exact (hCr_ne hCreq).elim
      | cons c0 ct => simpa [hCreq] using (List.isChain_cons.mp (hCreq ▸ hCr_ch)).2
    have hCr_eq_cons : Cr = Q.getLast hQne :: Cr.tail := by
      cases hCreq : Cr with
      | nil => exact (hCr_ne hCreq).elim
      | cons c0 ct =>
        have hc0 : c0 = Q.getLast hQne := by
          have : c0 = Cr.head hCr_ne := by simp [hCreq]
          rw [this, hCr_head, hCidx]
        simp [hc0]
    have hQ_disj_Crtail : ∀ w ∈ Q, w ∉ Cr.tail := by
      intro w hwQ hwCt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ
      by_cases hjL : j + 1 < Q.length
      · exact hQnoG j hj hjL ((hCr_mem _).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ hwCt))
      · have hjEq : j = Q.length - 1 := by omega
        have hgl : Q[j] = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1
        rw [hgl] at hwCt
        exact (List.nodup_cons.mp (hCr_eq_cons ▸ hCr_nd)).1 hwCt
    have hQ_Crtail_ch : (Q ++ Cr.tail).IsChain (rootGraph H).Adj := by
      rw [List.isChain_append]
      refine ⟨hQch, hCr_tail_ch, fun a ha b hb => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hQne] at ha
      rw [← Option.some.inj ha]
      have h1 := List.isChain_cons.mp (hCr_eq_cons ▸ hCr_ch)
      cases hCt : Cr.tail with
      | nil => simp [hCt] at hb
      | cons c1 ct' =>
        simp only [hCt, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← hb]; exact h1.1 c1 (by simp [hCt])
    have hQ_Crtail_nd : (Q ++ Cr.tail).Nodup := by
      rw [List.nodup_append]
      exact ⟨hQnd, (List.nodup_cons.mp (hCr_eq_cons ▸ hCr_nd)).2, fun a ha b hb heq =>
        hQ_disj_Crtail a ha (heq ▸ hb)⟩
    have hCrtail_len : Cr.tail.length = 3 := by
      have : Cr.length = 4 := by simpa [C] using hCr_len
      simp [this]
    rcases hQhead with hhx | hhy
    · have hy_not_Q : y ∉ Q := by
        intro hyQ
        obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hyQ
        cases j with
        | zero => exact hxy (hhx.symm.trans ((List.head_eq_getElem_zero hQne).trans hQj))
        | succ j' => exact hQnoS (j' + 1) hj (Nat.succ_pos j') (Or.inr hQj)
      have hy_not_Ct : y ∉ Cr.tail := fun h =>
        hyC ((hCr_mem y).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ h))
      have hP7nd : (y :: (Q ++ Cr.tail)).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hy_not_Q, hy_not_Ct], hQ_Crtail_nd⟩
      have hP7ch : (y :: (Q ++ Cr.tail)).IsChain (rootGraph H).Adj := by
        cases hQeq : Q with
        | nil => exact (hQne hQeq).elim
        | cons q0 qt =>
          have hq0 : q0 = x := by simpa [hQeq] using hhx
          have hch' : (q0 :: (qt ++ Cr.tail)).IsChain (rootGraph H).Adj := by
            simpa only [hQeq, List.cons_append] using hQ_Crtail_ch
          rw [List.cons_append, List.isChain_cons_cons]
          exact ⟨hq0 ▸ ⟨hxy.symm, u, huy, hux⟩, hch'⟩
      exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch (by simp [hCrtail_len]; omega)
    · have hx_not_Q : x ∉ Q := by
        intro hxQ
        obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hxQ
        cases j with
        | zero => exact hxy.symm (hhy.symm.trans ((List.head_eq_getElem_zero hQne).trans hQj))
        | succ j' => exact hQnoS (j' + 1) hj (Nat.succ_pos j') (Or.inl hQj)
      have hx_not_Ct : x ∉ Cr.tail := fun h =>
        hxC ((hCr_mem x).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ h))
      have hP7nd : (x :: (Q ++ Cr.tail)).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hx_not_Q, hx_not_Ct], hQ_Crtail_nd⟩
      have hP7ch : (x :: (Q ++ Cr.tail)).IsChain (rootGraph H).Adj := by
        cases hQeq : Q with
        | nil => exact (hQne hQeq).elim
        | cons q0 qt =>
          have hq0 : q0 = y := by simpa [hQeq] using hhy
          have hch' : (q0 :: (qt ++ Cr.tail)).IsChain (rootGraph H).Adj := by
            simpa only [hQeq, List.cons_append] using hQ_Crtail_ch
          rw [List.cons_append, List.isChain_cons_cons]
          exact ⟨hq0 ▸ ⟨hxy, u, hux, huy⟩, hch'⟩
      exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch (by simp [hCrtail_len]; omega)
  -- So `Q = [q0, q1]` with `q0 ∈ {x, y}` and `q1 ∈ [w₀, w₁, w₂, w₃]`, and `(rootGraph H).Adj q0 q1`!
  have hQ_adj : (rootGraph H).Adj (Q.head hQne) (Q.getLast hQne) := by
    rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]
    simpa [hQlen2] using List.isChain_iff_getElem.mp hQch 0 (by omega)
  -- Rotate `C = [w₀, w₁, w₂, w₃]` for each of the 4 choices of `Q.getLast`.
  have hC4_rot1 : IsRootCycle H [w₁, w₂, w₃, w₀] := by
    have := rotate_rootCycle hC4 (i := 1) (by simp)
    refine ⟨by simp, ?_, ?_, List.cons_ne_nil w₁ _, ?_⟩
    · simpa using this.2.1
    · simpa using this.2.2.1
    · obtain ⟨_, _, hcl⟩ := this.2.2.2.2; simpa using hcl
  have hC4_rot2 : IsRootCycle H [w₂, w₃, w₀, w₁] := by
    have := rotate_rootCycle hC4 (i := 2) (by simp)
    refine ⟨by simp, ?_, ?_, List.cons_ne_nil w₂ _, ?_⟩
    · simpa using this.2.1
    · simpa using this.2.2.1
    · obtain ⟨_, _, hcl⟩ := this.2.2.2.2; simpa using hcl
  have hC4_rot3 : IsRootCycle H [w₃, w₀, w₁, w₂] := by
    have := rotate_rootCycle hC4 (i := 3) (by simp)
    refine ⟨by simp, ?_, ?_, List.cons_ne_nil w₃ _, ?_⟩
    · simpa using this.2.1
    · simpa using this.2.2.1
    · obtain ⟨_, _, hcl⟩ := this.2.2.2.2; simpa using hcl
  have hnot_rot : ∀ (z : Finset α ⊕ α), z ∉ [w₀, w₁, w₂, w₃] →
      z ∉ [w₁, w₂, w₃, w₀] ∧ z ∉ [w₂, w₃, w₀, w₁] ∧ z ∉ [w₃, w₀, w₁, w₂] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hQlast
  rcases hQhead with hhx | hhy
  · rw [hhx] at hQ_adj
    rcases hQlast with hgl | hgl | hgl | hgl
    · rw [hgl] at hQ_adj; exact Or.inl (Or.inl ⟨hQ_adj, hattach_from hC4 hxy hux huy hxC hyC hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inl (Or.inr ⟨hQ_adj, hattach_from hC4_rot1 hxy hux huy (hnot_rot x hxC).1 (hnot_rot y hyC).1 hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inl (Or.inl ⟨hattach_from hC4_rot2 hxy hux huy (hnot_rot x hxC).2.1 (hnot_rot y hyC).2.1 hQ_adj, hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inl (Or.inr ⟨hattach_from hC4_rot3 hxy hux huy (hnot_rot x hxC).2.2 (hnot_rot y hyC).2.2 hQ_adj, hQ_adj⟩)
  · rw [hhy] at hQ_adj
    rcases hQlast with hgl | hgl | hgl | hgl
    · rw [hgl] at hQ_adj; exact Or.inr (Or.inl ⟨hQ_adj, hattach_from hC4 hxy.symm huy hux hyC hxC hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inr (Or.inr ⟨hQ_adj, hattach_from hC4_rot1 hxy.symm huy hux (hnot_rot y hyC).1 (hnot_rot x hxC).1 hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inr (Or.inl ⟨hattach_from hC4_rot2 hxy.symm huy hux (hnot_rot y hyC).2.1 (hnot_rot x hxC).2.1 hQ_adj, hQ_adj⟩)
    · rw [hgl] at hQ_adj
      exact Or.inr (Or.inr ⟨hattach_from hC4_rot3 hxy.symm huy hux (hnot_rot y hyC).2.2 (hnot_rot x hxC).2.2 hQ_adj, hQ_adj⟩)

/-- **Swapped-`C₄` Dominating Lemma**: in the `C₄`-only regime, given a 4-cycle `[a₀, a₁, a₂, a₃]`
and an undominated edge `z — z'` with `z ~ a₀, a₂`, the swapped 4-cycle `C' = [a₀, z, a₂, a₁]`
dominates every `H`-vertex. -/
private lemma rootGraph_C4_swap_dominating {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity H)
    (hclaw : IsClawFree H) (hp6 : IsP6Free H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hno56 : ∀ C, IsRootCycle H C → C.length = 4)
    {a₀ a₁ a₂ a₃ z z' : Finset α ⊕ α}
    (hA : IsRootCycle H [a₀, a₁, a₂, a₃])
    (hzz' : z ≠ z') (hzz'_adj : (rootGraph H).Adj z z')
    (hzA : z ∉ [a₀, a₁, a₂, a₃]) (hz'A : z' ∉ [a₀, a₁, a₂, a₃])
    (hza0 : (rootGraph H).Adj z a₀) (hza2 : (rootGraph H).Adj z a₂) :
    ∃ C', IsRootCycle H C' ∧ ∀ u' : α, ∃ w ∈ C', rootInc H u' w := by
  obtain ⟨_, hAnd, hAch, _, hAclose⟩ := hA
  have hA01 : (rootGraph H).Adj a₀ a₁ := (List.isChain_cons_cons.mp hAch).1
  have hA12 : (rootGraph H).Adj a₁ a₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hAch).2).1
  have hA23 : (rootGraph H).Adj a₂ a₃ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hAch).2).2).1
  have hA30 : (rootGraph H).Adj a₃ a₀ := by simpa using hAclose
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hAnd hzA hz'A
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hAnd
  obtain ⟨hz0, hz1, hz2, hz3⟩ := hzA
  obtain ⟨hz'0, hz'1, hz'2, hz'3⟩ := hz'A
  let C' : List (Finset α ⊕ α) := [a₀, z, a₂, a₁]
  have hC'nd : C'.Nodup := by
    simp only [C', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Ne.symm hz0, h02, h01⟩, ⟨hz2, hz1⟩, Ne.symm h12⟩
  have hC' : IsRootCycle H C' :=
    ⟨by simp [C'], hC'nd, by simp [C', hza0.symm, hza2, hA12.symm], List.cons_ne_nil a₀ _, by simpa [C'] using hA01.symm⟩
  refine ⟨C', hC', fun u' => ?_⟩
  by_contra hnu'; push Not at hnu'
  obtain ⟨a, b, hab, hua_iff⟩ := rootInc_two_endpoints hclaw hclosed u'
  have hua : rootInc H u' a := (hua_iff a).mpr (Or.inl rfl)
  have hub : rootInc H u' b := (hua_iff b).mpr (Or.inr rfl)
  have haC' : a ∉ C' := fun h => hnu' a h hua
  have hbC' : b ∉ C' := fun h => hnu' b h hub
  have hkill : ∀ {p q : Finset α ⊕ α}, p ≠ q → (rootGraph H).Adj p q →
      p ∉ C' → q ∉ C' →
      (((rootGraph H).Adj p a₀ ∧ (rootGraph H).Adj p a₂) ∨
       ((rootGraph H).Adj p z ∧ (rootGraph H).Adj p a₁)) → False := by
    intro p q hpq hpq_adj hpC' hqC' hcase
    simp only [C', List.mem_cons, List.not_mem_nil, or_false, not_or] at hpC' hqC'
    obtain ⟨hp0, hpz_ne, hp2, hp1⟩ := hpC'
    obtain ⟨hq0, hqz_ne, hq2, hq1⟩ := hqC'
    rcases hcase with ⟨hpa0, hpa2⟩ | ⟨hpz, hpa1⟩
    · -- `p ~ a₀, a₂`: show `[q, p, a₀, a₁, a₂, z, z']` is a `P₇`!
      have hp_ne_z' : p ≠ z' := fun h => rootGraph_triangle_free hclaw hclosed hza0 (h ▸ hpa0.symm) hzz'_adj
      have hq_ne_z' : q ≠ z' := by
        intro h; subst h
        have hC6_nd : [q, p, a₀, a₁, a₂, z].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨hpq.symm, hq0, hq1, hq2, hqz_ne⟩, ⟨hp0, hp1, hp2, hpz_ne⟩,
            ⟨h01, h02, Ne.symm hz0⟩, ⟨h12, Ne.symm hz1⟩, Ne.symm hz2⟩
        have hC6_ch : [q, p, a₀, a₁, a₂, z].IsChain (rootGraph H).Adj := by
          simp [hpq_adj.symm, hpa0, hA01, hA12, hza2.symm]
        have h4 := hno56 [q, p, a₀, a₁, a₂, z]
          ⟨by simp, hC6_nd, hC6_ch, List.cons_ne_nil q _, by simpa using hzz'_adj⟩
        simp at h4
      have hP7nd : [q, p, a₀, a₁, a₂, z, z'].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hpq.symm, hq0, hq1, hq2, hqz_ne, hq_ne_z'⟩,
          ⟨hp0, hp1, hp2, hpz_ne, hp_ne_z'⟩,
          ⟨h01, h02, Ne.symm hz0, Ne.symm hz'0⟩,
          ⟨h12, Ne.symm hz1, Ne.symm hz'1⟩,
          ⟨Ne.symm hz2, Ne.symm hz'2⟩,
          hzz'⟩
      have hP7ch : [q, p, a₀, a₁, a₂, z, z'].IsChain (rootGraph H).Adj := by
        simp [hpq_adj.symm, hpa0, hA01, hA12, hza2.symm, hzz'_adj]
      exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch (by simp)
    · -- `p ~ z, a₁`: `p ≠ a₃` (else triangle `[a₀, a₃, z]`), so `[a₃, a₂, a₁, p, z, a₀]` is a `C₆`!
      have hp_ne_a3 : p ≠ a₃ := fun h => rootGraph_triangle_free hclaw hclosed hA30.symm (h ▸ hpz) hza0.symm
      have hC6_nd : [a₃, a₂, a₁, p, z, a₀].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨Ne.symm h23, Ne.symm h13, hp_ne_a3.symm, Ne.symm hz3, Ne.symm h03⟩,
          ⟨Ne.symm h12, Ne.symm hp2, Ne.symm hz2, Ne.symm h02⟩,
          ⟨Ne.symm hp1, Ne.symm hz1, Ne.symm h01⟩,
          ⟨hpz_ne, hp0⟩,
          hz0⟩
      have hC6_ch : [a₃, a₂, a₁, p, z, a₀].IsChain (rootGraph H).Adj := by
        simp [hA23.symm, hA12.symm, hpa1.symm, hpz, hza0]
      have h4 := hno56 [a₃, a₂, a₁, p, z, a₀]
        ⟨by simp, hC6_nd, hC6_ch, List.cons_ne_nil a₃ _, by simpa using hA30.symm⟩
      simp at h4
  rcases rootGraph_C4_opposite_attach h2 hclaw hp6 hclosed hno56 hC' hab hua hub haC' hbC' with
    ha_case | hb_case
  · exact hkill hab ⟨hab, u', hua, hub⟩ haC' hbC' ha_case
  · exact hkill hab.symm ⟨hab.symm, u', hub, hua⟩ hbC' haC' hb_case

/-- **Dominating-Cycle Existence**: If `rootGraph H` is not acyclic, then it contains a dominating
simple cycle of length `6`, `5`, or `4`. -/
private lemma exists_domCycle_of_not_acyclic {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (h2 : 2 ≤ vertexConnectivity H)
    (hclaw : IsClawFree H) (hp6 : IsP6Free H) (hclosed : ∀ v : α, ¬IsEligible H v)
    (hnot_acyc : ¬(rootGraph H).IsAcyclic) :
    ∃ C : List (Finset α ⊕ α), IsRootCycle H C ∧ ∀ u : α, ∃ w ∈ C, rootInc H u w := by
  have hconnH : H.Connected := connected_of_one_le_vertexConnectivity (by omega)
  -- First extract ANY cycle `C0` from `hnot_acyc`.
  have hExCyc : ∃ C : List (Finset α ⊕ α), IsRootCycle H C := by
    unfold SimpleGraph.IsAcyclic at hnot_acyc
    push Not at hnot_acyc
    obtain ⟨w, c, hc⟩ := hnot_acyc
    set L := c.support.tail
    have hL_eq : L = c.tail.support := (Walk.support_tail_of_not_nil c hc.not_nil).symm
    have hL_nd : L.Nodup := hL_eq ▸ hc.isPath_tail.support_nodup
    have hL_ch : L.IsChain (rootGraph H).Adj := hL_eq ▸ c.tail.isChain_adj_support
    have hL_len : L.length = c.length := by simp [L, Walk.length_support c]
    have hlen3 : 3 ≤ L.length := by rw [hL_len]; exact hc.three_le_length
    have hLne : L ≠ [] := by intro h; simp [h] at hlen3
    have hclose : (rootGraph H).Adj (L.getLast hLne) (L.head hLne) := by
      have h1 : L.head hLne = c.snd := by simp [hL_eq]
      have h2 : L.getLast hLne = w := by simp [hL_eq]
      rw [h1, h2]; exact c.adj_snd hc.not_nil
    exact ⟨L, hlen3, hL_nd, hL_ch, hLne, hclose⟩
  -- Case 1: `rootGraph H` contains a `C₆`!
  by_cases hC6 : ∃ C, IsRootCycle H C ∧ C.length = 6
  · obtain ⟨C, hC, hlen6⟩ := hC6
    refine ⟨C, hC, fun u => ?_⟩
    by_contra hnu; push Not at hnu
    obtain ⟨x, y, _, hux_iff⟩ := rootInc_two_endpoints hclaw hclosed u
    have hux : rootInc H u x := (hux_iff x).mpr (Or.inl rfl)
    have hxC : x ∉ C := fun h => hnu x h hux
    obtain ⟨_, e0, he0_0, _⟩ := (List.isChain_iff_getElem.mp hC.2.2.1 0 (by omega))
    have hExQ : ∃ (Q : List (Finset α ⊕ α)) (hQ : Q ≠ []),
        Q.IsChain (rootGraph H).Adj ∧ Q.head hQ = x ∧ Q.getLast hQ ∈ C := by
      obtain ⟨p⟩ := rootGraph_reachable_of_connected hconnH hux he0_0
      exact ⟨p.support, p.support_ne_nil, p.isChain_adj_support,
        by simp [Walk.head_support], by simp [Walk.getLast_support, List.getElem_mem (by omega : 0 < C.length)]⟩
    obtain ⟨Q, hQne, _, hQch, hQhead, hQlast, _, hQnoG⟩ :=
      exists_min_chain (rootGraph H).Adj (· = x) (· ∈ C) hExQ
    have hQge2 : 2 ≤ Q.length := by
      by_contra hlt
      have h1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
      exact hxC (hQhead ▸ hEq ▸ hQlast)
    let z := Q[Q.length - 2]'(by omega)
    have hzC : z ∉ C := hQnoG (Q.length - 2) (by omega) (by omega)
    have hzad : (rootGraph H).Adj z (Q.getLast hQne) := by
      rw [List.getLast_eq_getElem hQne]
      have := List.isChain_iff_getElem.mp hQch (Q.length - 2) (by omega)
      simpa [show Q.length - 2 + 1 = Q.length - 1 by omega] using this
    obtain ⟨idx, hidx, hCidx⟩ := List.getElem_of_mem hQlast
    obtain ⟨hCr_len, hCr_nd, hCr_ch, hCr_mem, hCr_ne, hCr_head, _⟩ := rotate_rootCycle hC hidx
    set Cr := C.drop idx ++ C.take idx
    have hP7nd : (z :: Cr).Nodup := List.nodup_cons.mpr ⟨fun h => hzC ((hCr_mem z).mp h), hCr_nd⟩
    have hP7ch : (z :: Cr).IsChain (rootGraph H).Adj := by
      cases hCreq : Cr with
      | nil => exact (hCr_ne hCreq).elim
      | cons c0 ct =>
        have hc0 : c0 = Q.getLast hQne := by
          have : c0 = Cr.head hCr_ne := by simp [hCreq]
          rw [this, hCr_head, hCidx]
        rw [List.isChain_cons_cons]
        exact ⟨hc0 ▸ hzad, hCreq ▸ hCr_ch⟩
    exact rootGraph_no_path_ge_seven hclaw hp6 hclosed hP7nd hP7ch (by simp [hCr_len, hlen6])
  -- Case 2: No `C₆`, contains a `C₅`!
  by_cases hC5 : ∃ C, IsRootCycle H C ∧ C.length = 5
  · obtain ⟨C, hC, hlen5⟩ := hC5
    refine ⟨C, hC, fun u => ?_⟩
    by_contra hnu; push Not at hnu
    obtain ⟨x, y, hxy, hux_iff⟩ := rootInc_two_endpoints hclaw hclosed u
    have hux : rootInc H u x := (hux_iff x).mpr (Or.inl rfl)
    have huy : rootInc H u y := (hux_iff y).mpr (Or.inr rfl)
    have hxC : x ∉ C := fun h => hnu x h hux
    have hyC : y ∉ C := fun h => hnu y h huy
    obtain ⟨_, e0, he0_0, _⟩ := (List.isChain_iff_getElem.mp hC.2.2.1 0 (by omega))
    have hExQ : ∃ (Q : List (Finset α ⊕ α)) (hQ : Q ≠ []),
        Q.IsChain (rootGraph H).Adj ∧ (Q.head hQ = x ∨ Q.head hQ = y) ∧ Q.getLast hQ ∈ C := by
      obtain ⟨p⟩ := rootGraph_reachable_of_connected hconnH hux he0_0
      exact ⟨p.support, p.support_ne_nil, p.isChain_adj_support,
        Or.inl (by simp [Walk.head_support]), by simp [Walk.getLast_support, List.getElem_mem (by omega : 0 < C.length)]⟩
    obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQlast, hQnoS, hQnoG⟩ :=
      exists_min_chain (rootGraph H).Adj (fun w => w = x ∨ w = y) (· ∈ C) hExQ
    have hQge2 : 2 ≤ Q.length := by
      by_contra hlt
      have h1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
      have hEq : Q.head hQne = Q.getLast hQne := by
        rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
      rcases hQhead with hh | hh
      · exact hxC (hh ▸ hEq ▸ hQlast)
      · exact hyC (hh ▸ hEq ▸ hQlast)
    obtain ⟨idx, hidx, hCidx⟩ := List.getElem_of_mem hQlast
    obtain ⟨hCr_len, hCr_nd, hCr_ch, hCr_mem, hCr_ne, hCr_head, _⟩ := rotate_rootCycle hC hidx
    set Cr := C.drop idx ++ C.take idx
    have hCr_eq_cons : Cr = Q.getLast hQne :: Cr.tail := by
      cases hCreq : Cr with
      | nil => exact (hCr_ne hCreq).elim
      | cons c0 ct =>
        have hc0 : c0 = Q.getLast hQne := by
          have : c0 = Cr.head hCr_ne := by simp [hCreq]
          rw [this, hCr_head, hCidx]
        simp [hc0]
    have hCr_tail_ch : Cr.tail.IsChain (rootGraph H).Adj := by
      cases hCreq : Cr with
      | nil => exact (hCr_ne hCreq).elim
      | cons c0 ct => simpa [hCreq] using (List.isChain_cons.mp (hCreq ▸ hCr_ch)).2
    have hQ_disj_Ct : ∀ w ∈ Q, w ∉ Cr.tail := by
      intro w hwQ hwCt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ
      by_cases hjL : j + 1 < Q.length
      · exact hQnoG j hj hjL ((hCr_mem _).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ hwCt))
      · have hjEq : j = Q.length - 1 := by omega
        have hgl : Q[j] = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1
        rw [hgl] at hwCt; exact (List.nodup_cons.mp (hCr_eq_cons ▸ hCr_nd)).1 hwCt
    have hQCt_nd : (Q ++ Cr.tail).Nodup := by
      rw [List.nodup_append]
      exact ⟨hQnd, (List.nodup_cons.mp (hCr_eq_cons ▸ hCr_nd)).2, fun a ha b hb heq => hQ_disj_Ct a ha (heq ▸ hb)⟩
    have hQCt_ch : (Q ++ Cr.tail).IsChain (rootGraph H).Adj := by
      rw [List.isChain_append]
      refine ⟨hQch, hCr_tail_ch, fun a ha b hb => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hQne] at ha
      rw [← Option.some.inj ha]
      have h1 := List.isChain_cons.mp (hCr_eq_cons ▸ hCr_ch)
      cases hCt : Cr.tail with
      | nil => simp [hCt] at hb
      | cons c1 ct' =>
        simp only [hCt, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← hb]; exact h1.1 c1 (by simp [hCt])
    have hCt_len : Cr.tail.length = 4 := by
      have : Cr.length = 5 := by rw [hCr_len, hlen5]
      simp [this]
    rcases hQhead with hhx | hhy
    · have hy_not_Q : y ∉ Q := by
        intro hyQ; obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hyQ
        cases j with
        | zero => exact hxy (hhx.symm.trans ((List.head_eq_getElem_zero hQne).trans hQj))
        | succ j' => exact hQnoS (j' + 1) hj (Nat.succ_pos j') (Or.inr hQj)
      have hy_not_Ct : y ∉ Cr.tail := fun h => hyC ((hCr_mem y).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ h))
      have hP7ch : (y :: (Q ++ Cr.tail)).IsChain (rootGraph H).Adj := by
        cases hQeq : Q with
        | nil => exact (hQne hQeq).elim
        | cons q0 qt =>
          have hq0 : q0 = x := by simpa [hQeq] using hhx
          have hch' : (q0 :: (qt ++ Cr.tail)).IsChain (rootGraph H).Adj := by
            simpa only [hQeq, List.cons_append] using hQCt_ch
          rw [List.cons_append, List.isChain_cons_cons]
          exact ⟨hq0 ▸ ⟨hxy.symm, u, huy, hux⟩, hch'⟩
      exact rootGraph_no_path_ge_seven hclaw hp6 hclosed
        (List.nodup_cons.mpr ⟨by simp [hy_not_Q, hy_not_Ct], hQCt_nd⟩) hP7ch (by simp [hCt_len]; omega)
    · have hx_not_Q : x ∉ Q := by
        intro hxQ; obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hxQ
        cases j with
        | zero => exact hxy.symm (hhy.symm.trans ((List.head_eq_getElem_zero hQne).trans hQj))
        | succ j' => exact hQnoS (j' + 1) hj (Nat.succ_pos j') (Or.inl hQj)
      have hx_not_Ct : x ∉ Cr.tail := fun h => hxC ((hCr_mem x).mp (hCr_eq_cons ▸ List.mem_cons_of_mem _ h))
      have hP7ch : (x :: (Q ++ Cr.tail)).IsChain (rootGraph H).Adj := by
        cases hQeq : Q with
        | nil => exact (hQne hQeq).elim
        | cons q0 qt =>
          have hq0 : q0 = y := by simpa [hQeq] using hhy
          have hch' : (q0 :: (qt ++ Cr.tail)).IsChain (rootGraph H).Adj := by
            simpa only [hQeq, List.cons_append] using hQCt_ch
          rw [List.cons_append, List.isChain_cons_cons]
          exact ⟨hq0 ▸ ⟨hxy, u, hux, huy⟩, hch'⟩
      exact rootGraph_no_path_ge_seven hclaw hp6 hclosed
        (List.nodup_cons.mpr ⟨by simp [hx_not_Q, hx_not_Ct], hQCt_nd⟩) hP7ch (by simp [hCt_len]; omega)
  -- Case 3: Every cycle in `rootGraph H` has length `4`!
  have hno56 : ∀ C, IsRootCycle H C → C.length = 4 := by
    intro C hC
    obtain ⟨h4, h6⟩ := rootCycle_length_bounds hclaw hp6 hclosed hC
    have hne6 : C.length ≠ 6 := fun h => hC6 ⟨C, hC, h⟩
    have hne5 : C.length ≠ 5 := fun h => hC5 ⟨C, hC, h⟩
    omega
  obtain ⟨C0, hC0⟩ := hExCyc
  have hC0len : C0.length = 4 := hno56 C0 hC0
  rcases hC0eq : C0 with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp [hC0eq] at hC0len
  subst hC0eq
  by_cases hdom0 : ∀ u : α, ∃ w ∈ [w₀, w₁, w₂, w₃], rootInc H u w
  · exact ⟨[w₀, w₁, w₂, w₃], hC0, hdom0⟩
  push Not at hdom0
  obtain ⟨u, hu_out⟩ := hdom0
  obtain ⟨x, y, hxy, hux_iff⟩ := rootInc_two_endpoints hclaw hclosed u
  have hux : rootInc H u x := (hux_iff x).mpr (Or.inl rfl)
  have huy : rootInc H u y := (hux_iff y).mpr (Or.inr rfl)
  have hxC : x ∉ [w₀, w₁, w₂, w₃] := fun h => hu_out x h hux
  have hyC : y ∉ [w₀, w₁, w₂, w₃] := fun h => hu_out y h huy
  -- Apply Opposite-Attachment to `[w₀, w₁, w₂, w₃]` and `u`, then `rootGraph_C4_swap_dominating`!
  have hC0_rot1 : IsRootCycle H [w₁, w₂, w₃, w₀] := by
    have := rotate_rootCycle hC0 (i := 1) (by simp)
    refine ⟨by simp, by simpa using this.2.1, by simpa using this.2.2.1, List.cons_ne_nil w₁ _, ?_⟩
    obtain ⟨_, _, hcl⟩ := this.2.2.2.2; simpa using hcl
  have hx_rot1 : x ∉ [w₁, w₂, w₃, w₀] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hxC ⊢; tauto
  have hy_rot1 : y ∉ [w₁, w₂, w₃, w₀] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hyC ⊢; tauto
  rcases rootGraph_C4_opposite_attach h2 hclaw hp6 hclosed hno56 hC0 hxy hux huy hxC hyC with
    (⟨hx0, hx2⟩ | ⟨hx1, hx3⟩) | (⟨hy0, hy2⟩ | ⟨hy1, hy3⟩)
  · exact rootGraph_C4_swap_dominating h2 hclaw hp6 hclosed hno56 hC0 hxy ⟨hxy, u, hux, huy⟩ hxC hyC hx0 hx2
  · exact rootGraph_C4_swap_dominating h2 hclaw hp6 hclosed hno56 hC0_rot1 hxy ⟨hxy, u, hux, huy⟩ hx_rot1 hy_rot1 hx1 hx3
  · exact rootGraph_C4_swap_dominating h2 hclaw hp6 hclosed hno56 hC0 hxy.symm ⟨hxy.symm, u, huy, hux⟩ hyC hxC hy0 hy2
  · exact rootGraph_C4_swap_dominating h2 hclaw hp6 hclosed hno56 hC0_rot1 hxy.symm ⟨hxy.symm, u, huy, hux⟩ hy_rot1 hx_rot1 hy1 hy3

/-! ### Section 5: Headline Theorems (Broersma–Veldman 1990 & WOWII #199 Branch C1) -/

/-- **Broersma–Veldman (1990)**: Every 2-connected `{K_{1,3}, P₆}`-free finite simple graph on at
least 3 vertices is Hamiltonian. -/
theorem clawFree_p6Free_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcard : 3 ≤ Fintype.card α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp6 : IsP6Free G) :
    G.IsHamiltonian := by
  have hmain : ∀ m : ℕ, ∀ G : SimpleGraph α, missingPairs G = m →
      2 ≤ vertexConnectivity G → IsClawFree G → IsP6Free G → G.IsHamiltonian := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G hm h2G hclawG hp6G
      by_cases hex : ∃ v : α, IsEligible G v
      · obtain ⟨v, hconn, hnc⟩ := hex
        have hlt : missingPairs (localComplete G v) < m :=
          hm ▸ missingPairs_localComplete_lt hnc
        have hham' : (localComplete G v).IsHamiltonian :=
          ih _ hlt (localComplete G v) rfl
            (le_trans h2G (vertexConnectivity_localComplete G v))
            (isClawFree_localComplete v hclawG)
            (isP6Free_localComplete v hp6G)
        exact isHamiltonian_of_localComplete hcard hclawG hconn hham'
      · push Not at hex
        by_cases hacyc : (rootGraph G).IsAcyclic
        · exact isHamiltonian_of_rootGraph_acyclic hcard h2G hclawG hex hacyc
        · obtain ⟨C, hC, hdom⟩ := exists_domCycle_of_not_acyclic h2G hclawG hp6G hex hacyc
          exact isHamiltonian_of_rootGraph_domCycle hcard hclawG hex C hC hdom
  exact hmain (missingPairs G) G rfl h2 hclaw hp6

/-- **Corollary**: Every 2-connected `{K_{1,3}, P₆}`-free finite simple graph has a Hamiltonian path. -/
theorem clawFree_p6Free_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) (hp6 : IsP6Free G) :
    HasHamiltonianPath G := by
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  obtain ⟨a, p, hp⟩ := (clawFree_p6Free_isHamiltonian G hcard h2 hclaw hp6) (by omega)
  exact ⟨p.snd, a, p.tail, hp.isHamiltonian_tail⟩

/-- **WOWII Conjecture 199 — Branch C1 (`κ(G) = 3`, Claw-Free)**:
Every claw-free finite simple graph with `vertexConnectivity G = 3` and
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` is Hamiltonian (and in particular traceable). -/
theorem wow199_k3_clawFree_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hk3 : vertexConnectivity G = 3)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) :
    G.IsHamiltonian := by
  have h2 : 2 ≤ vertexConnectivity G := by omega
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  have hp6 : IsP6Free G := isP6Free_of_tree_le_five (by omega)
  exact clawFree_p6Free_isHamiltonian G hcard h2 hclaw hp6

/-- Every claw-free graph with `κ(G) = 3` and `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
has a Hamiltonian path. -/
theorem wow199_k3_clawFree_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hk3 : vertexConnectivity G = 3)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hclaw : IsClawFree G) :
    HasHamiltonianPath G := by
  have h2 : 2 ≤ vertexConnectivity G := by omega
  have hp6 : IsP6Free G := isP6Free_of_tree_le_five (by omega)
  exact clawFree_p6Free_hasHamiltonianPath G h2 hclaw hp6

end WOW199
