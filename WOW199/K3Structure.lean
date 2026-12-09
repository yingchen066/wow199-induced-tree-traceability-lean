/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.UniversalToughness
public import WOW199.ClawFreeP5Free

/-!
# Structural Theorems for WOWII Conjecture 199 (General `κ` Join Bridge & `κ = 3` Architecture)

This file formalizes seven complete, zero-`sorry` structural theorems supporting the general-`κ`
and `κ = 3` (`largestInducedTreeSize G ≤ 5`) analysis of WOWII Conjecture 199:

1. **Join-with-`K₁` Bridge (`joinK1`) for ALL `κ ≥ 1`**:
   - `joinK1_one_tough`: `G⁺ := G ∨ K₁` is `1`-tough whenever `tree(G) - 2 ≤ κ(G)`.
   - `joinK1_vertexConnectivity`: `κ(G⁺) = κ(G) + 1`.
   - `joinK1_isHamiltonian_iff_hasHamiltonianPath`: `G⁺` is Hamiltonian iff `G` is traceable.
   - `joinK1_indepSet_proj`: independent sets of size `≥ 2` in `G⁺` avoid the apex and project
     isomorphically into `G` (giving `α(G⁺) = α(G)` for `α(G) ≥ 2`).
   Together these provide the exact formal bridge from `WOW199.universal_toughness` to
   Bigalke–Jung (1979) (`α(G) ≤ κ(G) + 2 → HasHamiltonianPath G` for all `κ ≥ 2`).

2. **Sharp `κ = 3` Toughness (`sharp_toughness_k3`)**:
   At `κ(G) = 3` and `tree(G) ≤ 5`, every nonempty `S` with `s₊ < 3 ∨ 5 ≤ s₊` satisfies
   `c(G - S) ≤ |S|` (sharp since `K₃,₄` has `s₊ = 3, c = 4` and `B₄,₅ = K₄,₅ - M₄` has
   `s₊ = 4, c = 5`).

3. **Layer-3 `m = 1` Regime (`k3_m1_isHamiltonian`)**:
   Every 2-connected graph with `tree(G) ≤ 5` having a maximum independent set `I` (`|I| ≥ 3`)
   such that every `x ∉ I` has exactly one neighbor in `I` is Hamiltonian (via the theorem
   `m1_extHub_isClique` that all external attachment vertices form a single clique).

4. **Layer-3 `m = 4` Five-Core Elimination (`k3_fiveCore_elimination`)**:
   In any connected graph with `tree(G) ≤ 5` and independent set `I` (`|I| ≥ 6`), for any 5-subset
   `A ⊆ I`, at most 3 distinct 4-subsets of `A` occur as `N(z) ∩ I` for vertices `z ∉ I`.

5. **Exact 2-Cluster Cross-Block Theorem (`k3_twoCluster_crossBlock`)**:
   In any graph with `tree(G) ≤ 5`, given `r ≥ 3` nonempty disjoint blocks `B(b)` (`b ∈ L`)
   sharing a common core vertex `a₀ ∈ I` and having private leaves `b ∈ L ⊆ I \ {a₀}`, the union
   `⋃_{b ∈ L} B(b)` admits a 2-coloring `c : α → Bool` such that for every `x ∈ B(b₁), y ∈ B(b₂)`
   (`b₁ ≠ b₂`), `G.Adj x y ↔ c x = c y`.

6. **Layer-3 `m = 3` Four-Core Collapse (`k3_fourCore_collapse`)**:
   In any graph with `tree(G) ≤ 5`, if at least 3 distinct 3-subsets of a 4-core `A ⊆ I` occur
   as `N(z) ∩ I`, then any two bridging `S₂`-vertices attaching outside leaves to `A` must share
   the exact same unique anchor vertex in `A`.

7. **Induced `K_{1,4}` Distance-2 Exact Module Theorem (`k3_k14_distance2_module`)**:
   For any induced `K_{1,4}` in a graph with `tree(G) ≤ 5`, every vertex at distance 2 from the
   center has a tightly constrained neighborhood on the 4-leaf set and forms an exact module with
   respect to the center's exterior.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Shared Forbidden 6-Tree & 7-Tree Helpers (`tree(G) ≤ 5`) -/

/-- No induced `P₆` when `largestInducedTreeSize G ≤ 5`. -/
lemma no_P6_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {v₀ v₁ v₂ v₃ v₄ v₅ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (hn02 : ¬G.Adj v₀ v₂) (hn03 : ¬G.Adj v₀ v₃) (hn04 : ¬G.Adj v₀ v₄) (hn05 : ¬G.Adj v₀ v₅)
    (hn13 : ¬G.Adj v₁ v₃) (hn14 : ¬G.Adj v₁ v₄) (hn15 : ¬G.Adj v₁ v₅)
    (hn24 : ¬G.Adj v₂ v₄) (hn25 : ¬G.Adj v₂ v₅)
    (hn35 : ¬G.Adj v₃ v₅)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne04 : v₀ ≠ v₄) (hne05 : v₀ ≠ v₅)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne15 : v₁ ≠ v₅)
    (hne24 : v₂ ≠ v₄) (hne25 : v₂ ≠ v₅) (hne35 : v₃ ≠ v₅) : False := by
  have hne01 : v₀ ≠ v₁ := h01.ne
  have hne12 : v₁ ≠ v₂ := h12.ne
  have hne23 : v₂ ≠ v₃ := h23.ne
  have hne34 : v₃ ≠ v₄ := h34.ne
  have hne45 : v₄ ≠ v₅ := h45.ne
  have hT0 := isTree_induce_singleton G v₀
  have hT1 := isTree_induce_insert_of_unique_adj hT0 (by simp [hne01.symm]) (by simp) h01.symm (by
    intro b hb _; simpa using hb)
  have hT2 := isTree_induce_insert_of_unique_adj hT1 (by simp [hne12.symm, hne02.symm])
    (by simp) h12.symm (by
    intro b hb hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · rfl
    · exact (hn02 hvb.symm).elim)
  have hT3 := isTree_induce_insert_of_unique_adj hT2 (by simp [hne23.symm, hne13.symm, hne03.symm])
    (by simp) h23.symm (by
    intro b hb hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · rfl
    · exact (hn13 hvb.symm).elim
    · exact (hn03 hvb.symm).elim)
  have hT4 := isTree_induce_insert_of_unique_adj hT3
    (by simp [hne34.symm, hne24.symm, hne14.symm, hne04.symm]) (by simp) h34.symm (by
    intro b hb hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rfl
    · exact (hn24 hvb.symm).elim
    · exact (hn14 hvb.symm).elim
    · exact (hn04 hvb.symm).elim)
  have hT5 := isTree_induce_insert_of_unique_adj hT4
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

/-- No induced 6-vertex subdivided claw: center `u` adjacent to leaf `b` and to two non-adjacent
arms `x ~ a` and `y ~ c` (all 6 vertices distinct, no other edges) when `tree(G) ≤ 5`. -/
lemma no_subdividedClaw6_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {u b x a y c : α}
    (hub : G.Adj u b) (hux : G.Adj u x) (huy : G.Adj u y) (hxa : G.Adj x a) (hyc : G.Adj y c)
    (hnxy : ¬G.Adj x y) (hnbx : ¬G.Adj b x) (hnby : ¬G.Adj b y)
    (hnua : ¬G.Adj u a) (hnba : ¬G.Adj b a) (hnya : ¬G.Adj y a)
    (hnuc : ¬G.Adj u c) (hnbc : ¬G.Adj b c) (hnxc : ¬G.Adj x c) (hnac : ¬G.Adj a c)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (hua : u ≠ a) (hba : b ≠ a) (hya : y ≠ a)
    (huc : u ≠ c) (hbc : b ≠ c) (hxc : x ≠ c) (hac : a ≠ c) : False := by
  have hT4 : (G.induce ((insert u ({b, x, y} : Finset α) : Finset α) : Set α)).IsTree :=
    isTree_induce_star u {b, x, y} (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) (by
      intro w hw z hz hne hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw hz
      rcases hw with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hnbx hadj | exact hnbx hadj.symm
        | exact hnby hadj | exact hnby hadj.symm
        | exact hnxy hadj | exact hnxy hadj.symm)
  have ha_not : a ∉ insert u ({b, x, y} : Finset α) := by
    simp [hua.symm, hba.symm, hxa.ne.symm, hya.symm]
  have hT5 := isTree_induce_insert_of_unique_adj hT4 ha_not (by simp) hxa.symm (by
    intro w hw haw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (hnua haw.symm).elim
    · exact (hnba haw.symm).elim
    · rfl
    · exact (hnya haw.symm).elim)
  have hc_not : c ∉ insert a (insert u ({b, x, y} : Finset α)) := by
    simp [hac.symm, huc.symm, hbc.symm, hxc.symm, hyc.ne.symm]
  have hT6 := isTree_induce_insert_of_unique_adj hT5 hc_not (by simp) hyc.symm (by
    intro w hw hcw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact (hnac hcw.symm).elim
    · exact (hnuc hcw.symm).elim
    · exact (hnbc hcw.symm).elim
    · exact (hnxc hcw.symm).elim
    · rfl)
  have hcard : (insert c (insert a (insert u ({b, x, y} : Finset α)))).card = 6 := by
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem ha_not]
    simp [hub.ne, hux.ne, huy.ne, hbx, hby, hxy]
  have hle := card_le_largestInducedTreeSize hT6
  omega

/-- No induced 6-vertex broom (path `b - x - p - z` plus two non-adjacent leaves `u₁, u₂` at `z`)
when `largestInducedTreeSize G ≤ 5`. -/
lemma no_broom6_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {b x p z u₁ u₂ : α}
    (hbx : G.Adj b x) (hxp : G.Adj x p) (hpz : G.Adj p z) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hnbp : ¬G.Adj b p) (hnbz : ¬G.Adj b z) (hnbu1 : ¬G.Adj b u₁) (hnbu2 : ¬G.Adj b u₂)
    (hnxz : ¬G.Adj x z) (hnxu1 : ¬G.Adj x u₁) (hnxu2 : ¬G.Adj x u₂)
    (hnpu1 : ¬G.Adj p u₁) (hnpu2 : ¬G.Adj p u₂) (hnu12 : ¬G.Adj u₁ u₂)
    (hbp : b ≠ p) (hbz : b ≠ z) (hbu1 : b ≠ u₁) (hbu2 : b ≠ u₂)
    (hxz : x ≠ z) (hxu1 : x ≠ u₁) (hxu2 : x ≠ u₂)
    (hpu1 : p ≠ u₁) (hpu2 : p ≠ u₂) (hu12 : u₁ ≠ u₂) : False := by
  have hT0 := isTree_induce_singleton G b
  have hT1 := isTree_induce_insert_of_unique_adj hT0 (by simp [hbx.ne.symm]) (by simp) hbx.symm (by
    intro w hw _; simpa using hw)
  have hT2 := isTree_induce_insert_of_unique_adj hT1 (by simp [hxp.ne.symm, hbp.symm]) (by simp)
    hxp.symm (by
    intro w hw hpw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rfl
    · exact (hnbp hpw.symm).elim)
  have hT3 := isTree_induce_insert_of_unique_adj hT2
    (by simp [hpz.ne.symm, hxz.symm, hbz.symm]) (by simp) hpz.symm (by
    intro w hw hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact (hnxz hzw.symm).elim
    · exact (hnbz hzw.symm).elim)
  have hu1_not : u₁ ∉ ({z, p, x, b} : Finset α) := by
    simp [hzu1.ne.symm, hpu1.symm, hxu1.symm, hbu1.symm]
  have hT4 := isTree_induce_insert_of_unique_adj hT3 hu1_not (by simp) hzu1.symm (by
    intro w hw huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · exact (hnpu1 huw.symm).elim
    · exact (hnxu1 huw.symm).elim
    · exact (hnbu1 huw.symm).elim)
  have hu2_not : u₂ ∉ insert u₁ ({z, p, x, b} : Finset α) := by
    simp [hu12.symm, hzu2.ne.symm, hpu2.symm, hxu2.symm, hbu2.symm]
  have hT5 := isTree_induce_insert_of_unique_adj hT4 hu2_not (by simp) hzu2.symm (by
    intro w hw huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact (hnu12 huw.symm).elim
    · rfl
    · exact (hnpu2 huw.symm).elim
    · exact (hnxu2 huw.symm).elim
    · exact (hnbu2 huw.symm).elim)
  have hcard : (insert u₂ (insert u₁ ({z, p, x, b} : Finset α))).card = 6 := by
    rw [Finset.card_insert_of_notMem hu2_not, Finset.card_insert_of_notMem hu1_not]
    simp [hpz.ne.symm, hxz.symm, hbz.symm, hxp.ne.symm, hbp.symm, hbx.ne.symm]
  have hle := card_le_largestInducedTreeSize hT5
  omega

/-- Minimum-length chordless chain in a graph relation `R` from `Start` to `Goal`. -/
lemma exists_min_chain_rel {β : Type*}
    (R : β → β → Prop) (Start Goal : β → Prop)
    (hEx : ∃ (P : List β) (hP : P ≠ []), P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)) :
    ∃ (P : List β) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP) ∧
      (∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬Start P[i]) ∧
      (∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬Goal P[i]) ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬R P[i] P[j]) ∧
      (∀ (Q : List β) (hQ : Q ≠ []), Q.IsChain R → Start (Q.head hQ) → Goal (Q.getLast hQ) → P.length ≤ Q.length) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ (P : List β) (hP : P ≠ []), P.length = n ∧ P.IsChain R ∧ Start (P.head hP) ∧ Goal (P.getLast hP)
  have hExN : ∃ n, Good n := by
    obtain ⟨P, hP, hch, hs, hg⟩ := hEx; exact ⟨P.length, P, hP, rfl, hch, hs, hg⟩
  let n0 := Nat.find hExN
  obtain ⟨P, hP, hPlen, hch, hs, hg⟩ := Nat.find_spec hExN
  have hmin : ∀ m < n0, ¬Good m := fun m hm => Nat.find_min hExN hm
  have hnd : P.Nodup := by
    by_contra hnot
    have hex_dup : ∀ (L : List β), ¬L.Nodup →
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
        · obtain ⟨i, j, hi, hj, hij, heq⟩ := ih (fun h => hnot' ⟨hat, h⟩)
          exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, heq⟩
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hex_dup P hnot
    let P1 := P.take i
    let P2 := P.drop j
    have hP1len : P1.length = i := by simp [P1]; omega
    have hP2len : P2.length = P.length - j := List.length_drop
    have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
    have hP12ne : P1 ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil P1 hP2ne
    have hch12 : (P1 ++ P2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch.prefix (List.take_prefix i P), hch.suffix (List.drop_suffix j P), fun x hx y hy => ?_⟩
      have hi0 : 0 < i := by
        by_contra h0
        have hiEq : i = 0 := by omega
        simp [P1, hiEq] at hx
      have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len; omega
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hP2ne] at hy
      have hxEq : x = P[i - 1]'(by omega) := by
        rw [← Option.some.inj hx, List.getLast_eq_getElem hP1ne]; simp only [hP1len, P1, List.getElem_take]
      have hyEq : y = P[j]'hj := by
        rw [← Option.some.inj hy, List.head_eq_getElem_zero hP2ne]; simp only [P2, List.getElem_drop, Nat.add_zero]
      rw [hxEq, hyEq, ← heq]
      simpa [show i - 1 + 1 = i by omega] using List.isChain_iff_getElem.mp hch (i - 1) (by omega)
    have hhead12 : (P1 ++ P2).head hP12ne = P.head hP := by
      cases i with
      | zero =>
        simp only [P1, List.take_zero, List.nil_append]
        rw [List.head_eq_getElem_zero hP2ne, List.head_eq_getElem_zero hP]
        simp only [P2, List.getElem_drop, Nat.add_zero]; exact heq.symm
      | succ i' =>
        have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
        rw [List.head_append_of_ne_nil hP1ne, List.head_eq_getElem_zero hP1ne,
          List.head_eq_getElem_zero hP]; simp [P1]
    have hlast12 : (P1 ++ P2).getLast hP12ne = P.getLast hP := by
      rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_eq_getElem hP2ne,
        List.getLast_eq_getElem hP]
      simp only [hP2len, P2, List.getElem_drop]; congr 1; omega
    exact hmin (P1 ++ P2).length (by simp [hP1len, hP2len]; omega)
      ⟨P1 ++ P2, hP12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ hg⟩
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
      rw [List.getLast_eq_getElem hP'ne]; simp only [hP'len, P', List.getElem_take, Nat.add_sub_cancel]
    exact hmin P'.length (by omega) ⟨P', hP'ne, rfl, hch.prefix (List.take_prefix (i + 1) P), hhd ▸ hs, hls ▸ hgi⟩
  have hnoChord : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬R P[i] P[j] := by
    intro i j hi hj hij hRij
    let P1 := P.take (i + 1)
    let P2 := P.drop j
    have hP1len : P1.length = i + 1 := by simp [P1]; omega
    have hP2len : P2.length = P.length - j := List.length_drop
    have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
    have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
    have hP12ne : P1 ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil P1 hP2ne
    have hch12 : (P1 ++ P2).IsChain R := by
      rw [List.isChain_append]
      refine ⟨hch.prefix (List.take_prefix (i + 1) P), hch.suffix (List.drop_suffix j P), fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hP1ne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hP2ne] at hy
      have hxEq : x = P[i]'hi := by
        rw [← Option.some.inj hx, List.getLast_eq_getElem hP1ne]
        simp only [hP1len, P1, List.getElem_take, Nat.add_sub_cancel]
      have hyEq : y = P[j]'hj := by
        rw [← Option.some.inj hy, List.head_eq_getElem_zero hP2ne]
        simp only [P2, List.getElem_drop, Nat.add_zero]
      rw [hxEq, hyEq]; exact hRij
    have hhead12 : (P1 ++ P2).head hP12ne = P.head hP := by
      rw [List.head_append_of_ne_nil hP1ne, List.head_eq_getElem_zero hP1ne,
        List.head_eq_getElem_zero hP]; simp [P1]
    have hlast12 : (P1 ++ P2).getLast hP12ne = P.getLast hP := by
      rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_eq_getElem hP2ne,
        List.getLast_eq_getElem hP]
      simp only [hP2len, P2, List.getElem_drop]; congr 1; omega
    exact hmin (P1 ++ P2).length (by simp [hP1len, hP2len]; omega)
      ⟨P1 ++ P2, hP12ne, rfl, hch12, hhead12 ▸ hs, hlast12 ▸ hg⟩
  have hmin_len : ∀ (Q : List β) (hQ : Q ≠ []), Q.IsChain R → Start (Q.head hQ) → Goal (Q.getLast hQ) → P.length ≤ Q.length := by
    intro Q hQ hQch hQs hQg
    by_contra hlt
    exact hmin Q.length (by omega) ⟨Q, hQ, rfl, hQch, hQs, hQg⟩
  exact ⟨P, hP, hnd, hch, hs, hg, hnoS, hnoG, hnoChord, hmin_len⟩

/-! ### Section 1: Join-with-`K₁` Bridge (`G⁺ := G ∨ K₁`) for ALL `κ ≥ 1` -/

/-- The neighborhood of vertex `x` inside a finset `I` (using classical decidability of `G.Adj`). -/
noncomputable def indepNbhd {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (x : α) : Finset α :=
  open scoped Classical in I.filter (fun a => G.Adj x a)

@[simp]
lemma mem_indepNbhd {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {x a : α} :
    a ∈ indepNbhd G I x ↔ a ∈ I ∧ G.Adj x a := by
  classical
  simp [indepNbhd]

/-- The join `G⁺ := G ∨ K₁` obtained by adjoining one universal apex vertex `none` to `G`. -/
def joinK1 {α : Type*} (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h => by cases x; exact h; exact G.loopless.irrefl _ h⟩

@[simp] lemma joinK1_adj_none_some {α : Type*} (G : SimpleGraph α) (v : α) :
    (joinK1 G).Adj none (some v) := trivial

@[simp] lemma joinK1_adj_some_none {α : Type*} (G : SimpleGraph α) (v : α) :
    (joinK1 G).Adj (some v) none := trivial

@[simp] lemma joinK1_adj_some_some {α : Type*} (G : SimpleGraph α) (u v : α) :
    (joinK1 G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- Deleting a subset `T` containing the apex `none` from `joinK1 G` is isomorphic to deleting
`S = {v | some v ∈ T}` from `G`. -/
private def joinK1DeleteIso {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (T : Finset (Option α)) (hnone : none ∈ T)
    (S : Finset α) (hS : ∀ v : α, v ∈ S ↔ some v ∈ T) :
    ((joinK1 G).induce ((T : Set (Option α))ᶜ)) ≃g (G.induce ((S : Set α)ᶜ)) where
  toFun x := match hx : x.1 with
    | none => (x.2 (hx ▸ hnone)).elim
    | some v => ⟨v, fun hv => x.2 (hx ▸ (hS v).mp hv)⟩
  invFun y := ⟨some y.1, fun hy => y.2 ((hS y.1).mpr hy)⟩
  left_inv x := by
    rcases x with ⟨v | v, hv⟩
    · exact (hv hnone).elim
    · rfl
  right_inv y := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x | x, hx⟩
    · exact (hx hnone).elim
    · rcases y with ⟨y | y, hy⟩
      · exact (hy hnone).elim
      · exact Iff.rfl

/-- If `none ∉ T`, then `(joinK1 G) - T` is connected (every vertex is adjacent to `none`). -/
private lemma joinK1_induce_compl_connected_of_not_mem {α : Type*}
    (G : SimpleGraph α) (T : Finset (Option α)) (hnone : none ∉ T) :
    ((joinK1 G).induce ((T : Set (Option α))ᶜ)).Connected := by
  have : Nonempty ↥((T : Set (Option α))ᶜ) := ⟨⟨none, hnone⟩⟩
  refine ⟨fun x y => ?_⟩
  have hreach : ∀ z : ↥((T : Set (Option α))ᶜ),
      ((joinK1 G).induce ((T : Set (Option α))ᶜ)).Reachable ⟨none, hnone⟩ z := by
    rintro ⟨z | z, hz⟩
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (joinK1_adj_none_some G z)
  exact (hreach x).symm.trans (hreach y)

/-- **Universal 1-Toughness of `G⁺ = G ∨ K₁` (All `κ ≥ 1`)**:
Whenever `G` is connected (`|V| ≥ 2`) and satisfies WOWII #199 (`tree(G) - 2 ≤ κ(G)`), the join
`G⁺ = joinK1 G` is `1`-tough: `c(G⁺ - T) ≤ |T|` for EVERY nonempty `T : Finset (Option α)`. -/
theorem joinK1_one_tough
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (T : Finset (Option α)) (hTne : T.Nonempty) :
    Nat.card ((joinK1 G).induce ((T : Set (Option α))ᶜ)).ConnectedComponent ≤ T.card := by
  classical
  by_cases hnone : none ∈ T
  · let S : Finset α := Finset.univ.filter (fun v => some v ∈ T)
    have hS : ∀ v : α, v ∈ S ↔ some v ∈ T := fun v => by simp [S]
    have hT_eq : T = insert none (S.image some) := by
      ext x
      cases x with
      | none => simp [hnone]
      | some v => simp [S]
    have hT_card : T.card = S.card + 1 := by
      rw [hT_eq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective S (Option.some_injective α)]
    let iso := joinK1DeleteIso G T hnone S hS
    have hcard_eq :
        Nat.card ((joinK1 G).induce ((T : Set (Option α))ᶜ)).ConnectedComponent =
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
      Nat.card_congr iso.connectedComponentEquiv
    rw [hcard_eq, hT_card]
    exact (universal_toughness G h hκ S).1
  · have hconn := joinK1_induce_compl_connected_of_not_mem G T hnone
    have hsub : Subsingleton ((joinK1 G).induce ((T : Set (Option α))ᶜ)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x y)
    have h1 : Nat.card ((joinK1 G).induce ((T : Set (Option α))ᶜ)).ConnectedComponent ≤ 1 := by
      have hle := Nat.card_le_card_of_injective (fun (_ : ((joinK1 G).induce ((T : Set (Option α))ᶜ)).ConnectedComponent) => ())
        (fun a b _ => Subsingleton.elim a b)
      simpa using hle
    have hT1 : 1 ≤ T.card := Finset.Nonempty.card_pos hTne
    omega

/-- **Connectivity of `G⁺ = G ∨ K₁`**: `vertexConnectivity (joinK1 G) = vertexConnectivity G + 1`
for every nontrivial finite graph `G`. -/
theorem joinK1_vertexConnectivity
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) :
    vertexConnectivity (joinK1 G) = vertexConnectivity G + 1 := by
  classical
  have hle : vertexConnectivity (joinK1 G) ≤ vertexConnectivity G + 1 := by
    have hcardG : ¬Fintype.card α ≤ 1 := not_le.mpr Fintype.one_lt_card
    have hne : {k | ∃ S : Finset α, S.card = k ∧
        (¬(G.induce ((S : Set α)ᶜ)).Connected ∨ S.card = Fintype.card α - 1)}.Nonempty := by
      obtain ⟨v⟩ := (inferInstance : Nonempty α)
      exact ⟨Fintype.card α - 1, Finset.univ.erase v, by simp, Or.inr (by simp)⟩
    obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
    have hkG : vertexConnectivity G = S.card := by
      unfold vertexConnectivity; simp only [hcardG, ↓reduceIte]; exact hScard.symm
    let T : Finset (Option α) := insert none (S.image some)
    have hTcard : T.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective S (Option.some_injective α)]
    have hSiff : ∀ v : α, v ∈ S ↔ some v ∈ T := fun v => by simp [T]
    have hcardOpt : ¬Fintype.card (Option α) ≤ 1 := by
      have := Fintype.one_lt_card (α := α); simp [Fintype.card_option]
    rw [hkG]
    unfold vertexConnectivity
    simp only [hcardOpt, ↓reduceIte]
    refine Nat.sInf_le ⟨T, hTcard, ?_⟩
    rcases hS with hnc | hfull
    · left
      intro hc
      let iso := joinK1DeleteIso G T (Finset.mem_insert_self none _) S hSiff
      exact hnc (iso.connected_iff.mp hc)
    · right
      have h1 := Fintype.one_lt_card (α := α)
      simp only [Fintype.card_option]
      omega
  have hge : vertexConnectivity G + 1 ≤ vertexConnectivity (joinK1 G) := by
    have hle_max : vertexConnectivity G + 1 ≤ Fintype.card (Option α) - 1 := by
      have := vertexConnectivity_le_card_sub_one G
      have := Fintype.one_lt_card (α := α)
      simp only [Fintype.card_option]; omega
    refine card_le_vertexConnectivity_of_forall_connected hle_max (fun T hTlt => ?_)
    by_cases hnone : none ∈ T
    · let S : Finset α := Finset.univ.filter (fun v => some v ∈ T)
      have hSiff : ∀ v : α, v ∈ S ↔ some v ∈ T := fun v => by simp [S]
      have hT_eq : T = insert none (S.image some) := by
        ext x; cases x <;> simp [S, hnone]
      have hTcard : T.card = S.card + 1 := by
        rw [hT_eq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective S (Option.some_injective α)]
      have hSlt : S.card < vertexConnectivity G := by omega
      have hconnS := connected_induce_compl_of_card_lt_vertexConnectivity hSlt
      let iso := joinK1DeleteIso G T hnone S hSiff
      exact iso.connected_iff.mpr hconnS
    · exact joinK1_induce_compl_connected_of_not_mem G T hnone
  omega

/-- **Hamiltonicity–Traceability Equivalence**: for every finite graph `G` on `|V| ≥ 2` vertices,
`joinK1 G` is Hamiltonian if and only if `G` has a Hamiltonian path. -/
theorem joinK1_isHamiltonian_iff_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) :
    (joinK1 G).IsHamiltonian ↔ HasHamiltonianPath G := by
  have hcardOpt : 3 ≤ Fintype.card (Option α) := by
    have := Fintype.one_lt_card (α := α); simp [Fintype.card_option]; omega
  constructor
  · intro hham
    obtain ⟨a, p, hp⟩ := hham (by omega)
    have hnone_mem : none ∈ p.support := by
      have hmem_tail : none ∈ p.tail.support := by
        have hcnt := hp.isHamiltonian_tail none
        by_contra hn
        have h0 : @List.count (Option α) instBEqOfDecidableEq none p.tail.support = 0 :=
          @List.count_eq_zero (Option α) instBEqOfDecidableEq _ _ _ |>.mpr hn
        omega
      rw [Walk.support_tail_of_not_nil p hp.not_nil] at hmem_tail
      exact List.mem_of_mem_tail hmem_tail
    let q : (joinK1 G).Walk none none := p.rotate none hnone_mem
    have hq : q.IsHamiltonianCycle := hp.rotate hnone_mem
    let Lopt := q.tail.support.dropLast
    have hq_tail_nd : q.tail.support.Nodup := hq.isPath_tail.support_nodup
    have hq_tail_ch : q.tail.support.IsChain (joinK1 G).Adj := q.tail.isChain_adj_support
    have hq_tail_last : q.tail.support.getLast q.tail.support_ne_nil = none := by
      simp [Walk.getLast_support]
    have hq_tail_cov : ∀ x : Option α, x ∈ q.tail.support := by
      intro x
      have hcnt := hq.isHamiltonian_tail x
      by_contra hn
      have h0 : @List.count (Option α) instBEqOfDecidableEq x q.tail.support = 0 :=
        @List.count_eq_zero (Option α) instBEqOfDecidableEq _ _ _ |>.mpr hn
      omega
    have hq_eq_snoc : q.tail.support = Lopt ++ [none] := by
      have h1 := (List.dropLast_append_getLast q.tail.support_ne_nil).symm
      rwa [hq_tail_last] at h1
    have hnone_not_Lopt : none ∉ Lopt := by
      have hnd_app := List.nodup_append.mp (hq_eq_snoc ▸ hq_tail_nd)
      intro hmem
      exact hnd_app.2.2 none hmem none (List.mem_singleton_self none) rfl
    let L : List α := Lopt.filterMap id
    have hLopt_eq : Lopt = L.map some := by
      have haux : ∀ (M : List (Option α)), none ∉ M → M = (M.filterMap id).map some := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons x t ih =>
          intro hnot
          cases x with
          | none => exact (hnot (List.mem_cons_self ..)).elim
          | some v =>
            simp only [List.filterMap_cons, id_eq, List.map_cons]
            congr 1
            exact ih (fun h => hnot (List.mem_cons_of_mem _ h))
      exact haux Lopt hnone_not_Lopt
    have hLopt_nd : Lopt.Nodup := (List.nodup_append.mp (hq_eq_snoc ▸ hq_tail_nd)).1
    have hLnd : L.Nodup := List.Nodup.of_map some (hLopt_eq ▸ hLopt_nd)
    have hLopt_ch : Lopt.IsChain (joinK1 G).Adj :=
      (List.isChain_append.mp (hq_eq_snoc ▸ hq_tail_ch)).1
    have hLch : L.IsChain G.Adj := by
      rw [hLopt_eq, List.isChain_map] at hLopt_ch
      exact hLopt_ch
    have hLcov : ∀ v : α, v ∈ L := by
      intro v
      have hv : some v ∈ Lopt := by
        have hmem := hq_tail_cov (some v)
        rw [hq_eq_snoc, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact h1
        · exact (Option.some_ne_none v h2).elim
      rw [hLopt_eq, List.mem_map] at hv
      obtain ⟨w, hw, heq⟩ := hv
      exact Option.some.inj heq ▸ hw
    exact hasHamiltonianPath_of_chain L hLnd hLch hLcov
  · rintro ⟨a, b, p, hp⟩
    let L : List (Option α) := none :: p.support.map some
    have hPnd : p.support.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro v; rw [hp v]
    have hLnd : L.Nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp, hPnd.map (Option.some_injective α)⟩
    have hLch : L.IsChain (joinK1 G).Adj := by
      cases hps : p.support with
      | nil => exact (p.support_ne_nil hps).elim
      | cons v0 vt =>
        dsimp [L]
        rw [hps, List.map_cons, List.isChain_cons_cons]
        refine ⟨joinK1_adj_none_some G v0, ?_⟩
        rw [← List.map_cons, ← hps, List.isChain_map]
        exact p.isChain_adj_support
    have hLcov : ∀ x : Option α, x ∈ L := by
      intro x
      cases x with
      | none => exact List.mem_cons_self ..
      | some v =>
        refine List.mem_cons_of_mem none (List.mem_map.mpr ⟨v, ?_, rfl⟩)
        exact List.count_pos_iff.mp (by rw [hp v]; omega)
    have hLclose : (joinK1 G).Adj (L.getLast (List.cons_ne_nil none _))
        (L.head (List.cons_ne_nil none _)) := by
      have hmap_ne : p.support.map some ≠ [] := by
        intro h; exact p.support_ne_nil (List.map_eq_nil_iff.mp h)
      have hlast : L.getLast (List.cons_ne_nil none _) = some (p.support.getLast p.support_ne_nil) := by
        dsimp [L]
        rw [List.getLast_cons hmap_ne, List.getLast_map hmap_ne]
      rw [hlast]; exact joinK1_adj_some_none G _
    exact isHamiltonian_of_cycleList hcardOpt L (List.cons_ne_nil none _) hLnd hLch hLcov hLclose

/-- Independent sets of size `≥ 2` in `joinK1 G` never contain the apex `none`, and project
isomorphically to independent sets of the same cardinality in `G`. -/
theorem joinK1_indepSet_proj {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {J : Finset (Option α)}
    (hJind : (joinK1 G).IsIndepSet (J : Set (Option α))) (hJ2 : 2 ≤ J.card) :
    none ∉ J ∧ ∃ I : Finset α, I.card = J.card ∧ G.IsIndepSet (I : Set α) := by
  have hnone : none ∉ J := by
    intro hn
    obtain ⟨x, hxJ, hxne⟩ := Finset.exists_mem_ne (by omega : 1 < J.card) none
    cases x with
    | none => exact hxne rfl
    | some v => exact hJind hn hxJ hxne.symm (joinK1_adj_none_some G v)
  classical
  let I : Finset α := J.biUnion (fun x => match x with | none => ∅ | some v => {v})
  have hI_mem : ∀ v : α, v ∈ I ↔ some v ∈ J := by
    intro v
    simp only [I, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hxJ, hv⟩
      cases x with
      | none => simp at hv
      | some w => rw [Finset.mem_singleton.mp hv]; exact hxJ
    · intro hvJ; exact ⟨some v, hvJ, Finset.mem_singleton_self v⟩
  have hJ_eq : J = I.image some := by
    ext x
    cases x with
    | none => simp [hnone]
    | some v => simp [hI_mem]
  refine ⟨hnone, I, ?_, ?_⟩
  · rw [hJ_eq, Finset.card_image_of_injective I (Option.some_injective α)]
  · intro u hu v hv huv hadj
    exact hJind ((hI_mem u).mp hu) ((hI_mem v).mp hv) (fun h => huv (Option.some.inj h)) hadj

/-! ### Section 2: Sharp `κ = 3` Toughness (`s₊ < 3 ∨ 5 ≤ s₊ → c(G - S) ≤ |S|`) -/

/-- **Sharp Toughness at `κ(G) = 3`**:
If `G` is connected with `vertexConnectivity G = 3` and `largestInducedTreeSize G ≤ 5`, then for
every nonempty `S : Finset α`, `c(G - S) ≤ |S| + 1`, and if `s₊ < 3 ∨ 5 ≤ s₊`, then
`c(G - S) ≤ |S|`. (Sharp: `K₃,₄` achieves `s₊ = 3, c = 4` and `B₄,₅` achieves `s₊ = 4, c = 5`.) -/
theorem sharp_toughness_k3
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hk3 : vertexConnectivity G = 3)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (S : Finset α) :
    let sPlus := (S.filter (fun x => (compNbhd G S x).card = 4)).card
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      (S.Nonempty → (sPlus < 3 ∨ 5 ≤ sPlus) →
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card) := by
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G := by omega
  have hUT := universal_toughness G hconn hκ S
  refine ⟨hUT.1, fun hSne hcond => ?_⟩
  rcases hcond with hlt | hge
  · exact hUT.2 hSne (Or.inl (by simpa [hk3] using hlt))
  · exact universal_toughness_odd_kappa G hconn hκ (by omega) S hSne (by
      have hspEq : (S.filter (fun x => (compNbhd G S x).card = vertexConnectivity G + 1)).card =
          (S.filter (fun x => (compNbhd G S x).card = 4)).card := by
        congr 1; ext x; simp [hk3]
      rw [hspEq, hk3]; omega)

/-! ### Section 3: Layer-3 `m = 1` Regime — External Hub Clique & Full Hamiltonicity -/

/-- **External-Hub Clique Theorem (`m = 1`, `tree(G) ≤ 5`, `|I| ≥ 3`)**:
In any 2-connected graph with `tree(G) ≤ 5` and a maximum independent set `I` (`|I| ≥ 3`) such that
every `x ∉ I` has a unique neighbor `f(x) ∈ I`, the set `H_ext` of all vertices `x ∉ I` having at
least one neighbor in a different fiber `V_b` (`b ≠ f(x)`) is a **clique**. -/
theorem m1_extHub_isClique
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α)) (hI3 : 3 ≤ I.card)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hm1 : ∀ x : α, x ∉ I → (indepNbhd G I x).card = 1) :
    let fiber (x : α) (hx : x ∉ I) : α :=
      ((Finset.card_eq_one.mp (hm1 x hx)).choose)
    let isExt (x : α) : Prop :=
      ∃ (hx : x ∉ I) (y : α) (hy : y ∉ I), G.Adj x y ∧ fiber x hx ≠ fiber y hy
    ∀ x y : α, isExt x → isExt y → x ≠ y → G.Adj x y := by
  classical
  let f (x : α) (hx : x ∉ I) : α := (Finset.card_eq_one.mp (hm1 x hx)).choose
  have hf_eq : ∀ (x : α) (hx : x ∉ I), indepNbhd G I x = {f x hx} :=
    fun x hx => (Finset.card_eq_one.mp (hm1 x hx)).choose_spec
  have hf_mem : ∀ (x : α) (hx : x ∉ I), f x hx ∈ I := fun x hx =>
    (mem_indepNbhd.mp ((hf_eq x hx).symm ▸ Finset.mem_singleton_self (f x hx))).1
  have hf_adj : ∀ (x : α) (hx : x ∉ I), G.Adj x (f x hx) := fun x hx =>
    (mem_indepNbhd.mp ((hf_eq x hx).symm ▸ Finset.mem_singleton_self (f x hx))).2
  have hf_uniq : ∀ (x : α) (hx : x ∉ I) (a : α), a ∈ I → G.Adj x a → a = f x hx := by
    intro x hx a haI hxa
    have hmem : a ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨haI, hxa⟩
    rw [hf_eq x hx, Finset.mem_singleton] at hmem
    exact hmem
  have hf_not_adj : ∀ (x : α) (hx : x ∉ I) (a : α), a ∈ I → a ≠ f x hx → ¬G.Adj x a :=
    fun x hx a haI hne hxa => hne (hf_uniq x hx a haI hxa)
  -- Step 1: Every fiber `V_a` is a clique (by maximality of `I`).
  have hfiber_clique : ∀ {x y : α} (hx : x ∉ I) (hy : y ∉ I),
      f x hx = f y hy → x ≠ y → G.Adj x y := by
    intro x y hx hy hfeq hxy
    by_contra hnxy
    let a := f x hx
    have haI : a ∈ I := hf_mem x hx
    let J : Finset α := insert x (insert y (I.erase a))
    have hJind : G.IsIndepSet (J : Set α) := by
      intro u hu v hv huv hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hu hv
      rcases hu with hux | huy | ⟨hua, huI⟩ <;> rcases hv with hvx | hvy | ⟨hva, hvI⟩
      · exact huv (hux.trans hvx.symm)
      · rw [hux, hvy] at hadj; exact hnxy hadj
      · rw [hux] at hadj; exact hf_not_adj x hx v hvI hva hadj
      · rw [huy, hvx] at hadj; exact hnxy hadj.symm
      · exact huv (huy.trans hvy.symm)
      · rw [huy] at hadj; exact hf_not_adj y hy v hvI (hfeq ▸ hva) hadj
      · rw [hvx] at hadj; exact hf_not_adj x hx u huI hua hadj.symm
      · rw [hvy] at hadj; exact hf_not_adj y hy u huI (hfeq ▸ hua) hadj.symm
      · exact hIind huI hvI huv hadj
    have hy_not : y ∉ I.erase a := fun h => hy (Finset.mem_of_mem_erase h)
    have hx_not : x ∉ insert y (I.erase a) := by
      simp [hxy, hx]
    have hJcard : J.card = I.card + 1 := by
      dsimp [J]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_erase_of_mem haI]
      omega
    have := hImax J hJind
    omega
  -- Step 2: Lemma A (`no_cross_P3`): `x ∈ V_a, u ∈ V_b, v ∈ V_c` (distinct `a, b, c`) with `x ~ u ~ v → x ~ v`.
  have hLemA : ∀ {x u v : α} (hx : x ∉ I) (hu : u ∉ I) (hv : v ∉ I),
      f x hx ≠ f u hu → f x hx ≠ f v hv → f u hu ≠ f v hv →
      G.Adj x u → G.Adj u v → G.Adj x v := by
    intro x u v hx hu hv hfab hfac hfbc hxu huv
    by_contra hnxv
    have hne_ax : f x hx ≠ x := fun h => hx (h ▸ hf_mem x hx)
    have hne_au : f x hx ≠ u := fun h => hu (h ▸ hf_mem x hx)
    have hne_av : f x hx ≠ v := fun h => hv (h ▸ hf_mem x hx)
    have hne_bx : f u hu ≠ x := fun h => hx (h ▸ hf_mem u hu)
    have hne_bu : f u hu ≠ u := fun h => hu (h ▸ hf_mem u hu)
    have hne_bv : f u hu ≠ v := fun h => hv (h ▸ hf_mem u hu)
    have hne_cx : f v hv ≠ x := fun h => hx (h ▸ hf_mem v hv)
    have hne_cu : f v hv ≠ u := fun h => hu (h ▸ hf_mem v hv)
    have hne_cv : f v hv ≠ v := fun h => hv (h ▸ hf_mem v hv)
    have hxv_ne : x ≠ v := fun h => hfac (by subst h; rfl)
    exact no_subdividedClaw6_of_tree_le_five ht5
      (hf_adj u hu) hxu.symm huv (hf_adj x hx) (hf_adj v hv)
      hnxv
      (fun h => hf_not_adj x hx (f u hu) (hf_mem u hu) hfab.symm h.symm)
      (fun h => hf_not_adj v hv (f u hu) (hf_mem u hu) hfbc h.symm)
      (hf_not_adj u hu (f x hx) (hf_mem x hx) hfab)
      (fun h => hIind (hf_mem u hu) (hf_mem x hx) hfab.symm h)
      (hf_not_adj v hv (f x hx) (hf_mem x hx) hfac)
      (hf_not_adj u hu (f v hv) (hf_mem v hv) hfbc.symm)
      (fun h => hIind (hf_mem u hu) (hf_mem v hv) hfbc h)
      (hf_not_adj x hx (f v hv) (hf_mem v hv) hfac.symm)
      (fun h => hIind (hf_mem x hx) (hf_mem v hv) hfac h)
      hne_bx hne_bv hxv_ne hne_au.symm hfab.symm hne_av.symm hne_cu.symm hfbc hne_cx.symm hfac
  -- Step 3: Lemma B (`no_bridge_P4`): `y ∈ V_b, x ≠ x' ∈ V_a, z ∈ V_c` (`a, b, c` distinct) with `y ~ x, x' ~ z → y ~ z ∧ x ~ z ∧ y ~ x'`.
  have hLemB : ∀ {y x x' z : α} (hy : y ∉ I) (hx : x ∉ I) (hx' : x' ∉ I) (hz : z ∉ I),
      f x hx = f x' hx' → x ≠ x' →
      f y hy ≠ f x hx → f y hy ≠ f z hz → f x hx ≠ f z hz →
      G.Adj y x → G.Adj x' z → G.Adj y z ∧ G.Adj x z ∧ G.Adj y x' := by
    intro y x x' z hy hx hx' hz hfx hxx' hba hbc hac hyx hx'z
    have hxx'_adj : G.Adj x x' := hfiber_clique hx hx' hfx hxx'
    have hba' : f y hy ≠ f x' hx' := hfx ▸ hba
    have hac' : f x' hx' ≠ f z hz := hfx ▸ hac
    have hdisj : G.Adj y x' ∨ G.Adj x z ∨ G.Adj y z := by
      by_contra hnone
      push Not at hnone
      obtain ⟨hnyx', hnxz, hnyz⟩ := hnone
      have hne_yx' : y ≠ x' := fun h => hba' (by subst h; rfl)
      have hne_yz : y ≠ z := fun h => hbc (by subst h; rfl)
      have hne_xz : x ≠ z := fun h => hac (by subst h; rfl)
      exact no_P6_of_tree_le_five ht5
        (hf_adj y hy).symm hyx hxx'_adj hx'z (hf_adj z hz)
        (fun h => hf_not_adj x hx (f y hy) (hf_mem y hy) hba h.symm)
        (fun h => hf_not_adj x' hx' (f y hy) (hf_mem y hy) hba' h.symm)
        (fun h => hf_not_adj z hz (f y hy) (hf_mem y hy) hbc h.symm)
        (fun h => hIind (hf_mem y hy) (hf_mem z hz) hbc h)
        hnyx' hnyz (hf_not_adj y hy (f z hz) (hf_mem z hz) hbc.symm)
        hnxz (hf_not_adj x hx (f z hz) (hf_mem z hz) hac.symm)
        (hf_not_adj x' hx' (f z hz) (hf_mem z hz) hac'.symm)
        (fun h => hx (h ▸ hf_mem y hy)) (fun h => hx' (h ▸ hf_mem y hy))
        (fun h => hz (h ▸ hf_mem y hy)) hbc
        hne_yx' hne_yz (fun h => hy (h.symm ▸ hf_mem z hz))
        hne_xz (fun h => hx (h.symm ▸ hf_mem z hz)) (fun h => hx' (h.symm ▸ hf_mem z hz))
    rcases hdisj with hyx' | hxz | hyz
    · have hyz := hLemA hy hx' hz hba' hbc hac' hyx' hx'z
      have hxz := hLemA hx hy hz hba.symm hac hbc hyx.symm hyz
      exact ⟨hyz, hxz, hyx'⟩
    · have hyz := hLemA hy hx hz hba hbc hac hyx hxz
      have hyx' := hLemA hy hz hx' hbc hba' hac'.symm hyz hx'z.symm
      exact ⟨hyz, hxz, hyx'⟩
    · have hxz := hLemA hx hy hz hba.symm hac hbc hyx.symm hyz
      have hyx' := hLemA hy hz hx' hbc hba' hac'.symm hyz hx'z.symm
      exact ⟨hyz, hxz, hyx'⟩
  -- Step 4: `G - I` is connected.
  have hconnG : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have hconnS : ∀ u v : α, u ∉ I → v ∉ I →
      ∃ (P : List α) (hP : P ≠ []), P.IsChain (fun a b => a ∉ I ∧ b ∉ I ∧ G.Adj a b) ∧
        P.head hP = u ∧ P.getLast hP = v := by
    intro u v hu hv
    obtain ⟨p⟩ := hconnG u v
    have haux : ∀ (n : ℕ) {a b : α} (q : G.Walk a b), q.length ≤ n → (ha : a ∉ I) → (hb : b ∉ I) →
        (G.induce ((I : Set α)ᶜ)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro n
      induction n with
      | zero =>
        intro a b q hlen ha hb
        cases q with
        | nil => exact SimpleGraph.Reachable.refl (⟨a, ha⟩ : ↥((I : Set α)ᶜ))
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a b q hlen ha hb
        cases q with
        | nil => exact SimpleGraph.Reachable.refl (⟨a, ha⟩ : ↥((I : Set α)ᶜ))
        | @cons _ c _ hac q' =>
          by_cases hcI : c ∈ I
          · cases q' with
            | nil => exact (hb hcI).elim
            | @cons _ e _ hce q'' =>
              have heI : e ∉ I := fun he => hIind hcI he hce.ne hce
              have hstep : (G.induce ((I : Set α)ᶜ)).Reachable ⟨a, ha⟩ ⟨e, heI⟩ := by
                by_cases hae : a = e
                · subst hae; exact SimpleGraph.Reachable.refl _
                · have hfeq : f a ha = f e heI :=
                    (hf_uniq a ha c hcI hac).symm.trans (hf_uniq e heI c hcI hce.symm)
                  exact SimpleGraph.Adj.reachable (hfiber_clique ha heI hfeq hae)
              have hlen'' : q''.length ≤ n := by simp at hlen; omega
              exact hstep.trans (ih q'' hlen'' heI hb)
          · have hlen' : q'.length ≤ n := by simp at hlen; omega
            exact (SimpleGraph.Adj.reachable (show (G.induce ((I : Set α)ᶜ)).Adj ⟨a, ha⟩ ⟨c, hcI⟩ from hac)).trans
              (ih q' hlen' hcI hb)
    obtain ⟨q⟩ := haux p.length p le_rfl hu hv
    let P := q.support.map Subtype.val
    have hPne : P ≠ [] := fun h => q.support_ne_nil (List.map_eq_nil_iff.mp h)
    have hPch : P.IsChain (fun a b => a ∉ I ∧ b ∉ I ∧ G.Adj a b) := by
      have h1 := q.isChain_adj_support
      dsimp [P]
      rw [List.isChain_map]
      exact h1.imp (fun a b hab => ⟨a.2, b.2, hab⟩)
    have hPhd : P.head hPne = u := by
      rw [List.head_eq_getElem_zero hPne]; simp [P, ← List.head_eq_getElem_zero q.support_ne_nil]
    have hPls : P.getLast hPne = v := by
      rw [List.getLast_eq_getElem hPne]
      simp [P]
    exact ⟨P, hPne, hPch, hPhd, hPls⟩
  -- Step 5: Every `a ∈ I` has a nonempty fiber `V_a` (since `G` is connected and `|I| ≥ 3`).
  have hfiber_nonempty : ∀ a ∈ I, ∃ z : α, ∃ hz : z ∉ I, f z hz = a := by
    intro a haI
    obtain ⟨b, hbI, hba⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) a
    obtain ⟨p⟩ := hconnG a b
    cases p with
    | nil => exact (hba rfl).elim
    | @cons _ z _ haz _ =>
      have hzI : z ∉ I := fun hz => hIind haI hz haz.ne haz
      exact ⟨z, hzI, (hf_uniq z hzI a haI haz.symm).symm⟩
  -- Step 6: Prove any two distinct `x, y ∈ H_ext` are adjacent!
  intro _ _ x y hxExt hyExt hxy_ne
  obtain ⟨hx, x1, hx1, hxx1, hfx_ne_x1⟩ := hxExt
  obtain ⟨hy, y1, hy1, hyy1, hfy_ne_y1⟩ := hyExt
  by_cases hfeq : f x hx = f y hy
  · exact hfiber_clique hx hy hfeq hxy_ne
  by_contra hnxy
  let R (a b : α) : Prop := a ∉ I ∧ b ∉ I ∧ G.Adj a b
  obtain ⟨P, hPne, hPnd, hPch, hPhead, hPlast, _, _, hPchord, hPmin⟩ :=
    exists_min_chain_rel R (· = x) (· = y) (hconnS x y hx hy)
  have hP_not_I : ∀ (i : ℕ) (hi : i < P.length), P[i] ∉ I := by
    intro i hi
    by_cases hlen1 : P.length = 1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [← List.head_eq_getElem_zero hPne, hPhead]; exact hx
    · by_cases hi0 : i + 1 < P.length
      · exact (List.isChain_iff_getElem.mp hPch i hi0).1
      · have hiEq : i = P.length - 1 := by omega
        have hstep := List.isChain_iff_getElem.mp hPch (P.length - 2) (by omega)
        simpa [show P.length - 2 + 1 = i by omega] using hstep.2.1
  have hP_adj : ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1] :=
    fun i hi => (List.isChain_iff_getElem.mp hPch i hi).2.2
  have hP_nonadj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬G.Adj P[i] P[j] :=
    fun i j hi hj hij hadj => hPchord i j hi hj hij ⟨hP_not_I i hi, hP_not_I j hj, hadj⟩
  have hP_fne : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j →
      f P[i] (hP_not_I i hi) ≠ f P[j] (hP_not_I j hj) := by
    intro i j hi hj hij hfe
    have hne : P[i] ≠ P[j] := by
      intro h
      have := (List.nodup_iff_injective_getElem.mp hPnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
      have hval := congrArg Fin.val this; dsimp at hval; omega
    exact hP_nonadj i j hi hj hij (hfiber_clique (hP_not_I i hi) (hP_not_I j hj) hfe hne)
  have hP0 : P[0]'(List.length_pos_of_ne_nil hPne) = x := by
    rw [← List.head_eq_getElem_zero hPne, hPhead]
  have hPlast_eq : P[P.length - 1]'(by have := List.length_pos_of_ne_nil hPne; omega) = y := by
    rw [← List.getLast_eq_getElem hPne, hPlast]
  have hP3 : 3 ≤ P.length := by
    by_contra hlt
    have hlen_pos := List.length_pos_of_ne_nil hPne
    by_cases h1 : P.length = 1
    · have : x = y := by rw [← hP0, ← hPlast_eq]; congr 1; omega
      exact hxy_ne this
    · have h2 : P.length = 2 := by omega
      have := hP_adj 0 (by omega)
      have h1' : P[1]'(by omega) = y := by rw [← hPlast_eq]; congr 1; omega
      rw [hP0, h1'] at this
      exact hnxy this
  by_cases hlen3 : P.length = 3
  · -- Shortest path `P = [x, p₁, y]` of length 2 (`P.length = 3`).
    let p₁ := P[1]'(by omega)
    have hp1 : p₁ ∉ I := hP_not_I 1 (by omega)
    have hxp1 : G.Adj x p₁ := hP0 ▸ hP_adj 0 (by omega)
    have hp1y : G.Adj p₁ y := by
      have h2eq : P[2]'(by omega) = y := by rw [← hPlast_eq]; congr 1; omega
      exact h2eq ▸ hP_adj 1 (by omega)
    -- Symmetric helper for `f p₁ = f a` (where `a ∈ {x, y}`, `b` is the other, `a ~ a1` external).
    have hsym_len3 : ∀ {u v p u1 : α} (hu : u ∉ I) (hv : v ∉ I) (hp : p ∉ I) (hu1 : u1 ∉ I),
        f u hu ≠ f v hv → ¬G.Adj u v → G.Adj u p → G.Adj p v →
        f p hp = f u hu → G.Adj u u1 → f u hu ≠ f u1 hu1 → False := by
      intro u v p u1 hu hv hp hu1 hfuv hnuv hup hpv hfpu huu1 hfuu1
      have hup_ne : u ≠ p := hup.ne
      by_cases hfu1v : f u1 hu1 = f v hv
      · -- `u1 ∈ V_v`, `p ∈ V_u`, so pick `c ∈ I \ {f u, f v}` and find a shortest bridge in `G - I` from `S \ (V_u ∪ V_v)` to `V_u ∪ V_v`!
        have hu1_ne_v : u1 ≠ v := fun h => hnuv (h ▸ huu1)
        obtain ⟨c, hcI, hcu, hcv⟩ : ∃ c ∈ I, c ≠ f u hu ∧ c ≠ f v hv := by
          have hcard2 : ((I.erase (f u hu)).erase (f v hv)).card ≥ 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfuv.symm, hf_mem v hv⟩),
              Finset.card_erase_of_mem (hf_mem u hu)]
            omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase (f u hu)).erase (f v hv)).card)
          exact ⟨c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc⟩
        obtain ⟨z0, hz0, hfz0⟩ := hfiber_nonempty c hcI
        have hExQ : ∃ (Q : List α) (hQ : Q ≠ []), Q.IsChain R ∧
            (∃ hz : Q.head hQ ∉ I, f (Q.head hQ) hz ≠ f u hu ∧ f (Q.head hQ) hz ≠ f v hv) ∧
            (∃ hw : Q.getLast hQ ∉ I, f (Q.getLast hQ) hw = f u hu ∨ f (Q.getLast hQ) hw = f v hv) := by
          obtain ⟨Q, hQ, hQch, hQhd, hQls⟩ := hconnS z0 u hz0 hu
          exact ⟨Q, hQ, hQch, ⟨hQhd ▸ hz0, by simp [hQhd, hfz0, hcu, hcv]⟩,
            ⟨hQls ▸ hu, Or.inl (by simp [hQls])⟩⟩
        obtain ⟨Q, hQne, _, hQch, hQhd, hQls, hQnoS, hQnoG, _, _⟩ :=
          exists_min_chain_rel R
            (fun w => ∃ hw : w ∉ I, f w hw ≠ f u hu ∧ f w hw ≠ f v hv)
            (fun w => ∃ hw : w ∉ I, f w hw = f u hu ∨ f w hw = f v hv) hExQ
        have hQlen2 : Q.length = 2 := by
          have hge2 : 2 ≤ Q.length := by
            by_contra hlt
            have h1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
            have hEq : Q.head hQne = Q.getLast hQne := by
              rw [List.head_eq_getElem_zero hQne, List.getLast_eq_getElem hQne]; congr 1; omega
            obtain ⟨hz, hzu, hzv⟩ := hQhd
            obtain ⟨hw, hwf⟩ := hQls
            have hfeq_hl : f (Q.getLast hQne) hw = f (Q.head hQne) hz := by
              have hval : ∀ {a b : α} (ha : a ∉ I) (hb : b ∉ I), a = b → f a ha = f b hb := by
                intro a b ha hb h; subst h; rfl
              exact hval hw hz hEq.symm
            rw [hfeq_hl] at hwf
            rcases hwf with h' | h'
            · exact hzu h'
            · exact hzv h'
          by_contra hne2
          have h1lt : 1 < Q.length := by omega
          have h1notG := hQnoG 1 h1lt (by omega)
          have h1notI : Q[1]'h1lt ∉ I := (List.isChain_iff_getElem.mp hQch 0 (by omega)).2.1
          have h1ne : f (Q[1]'h1lt) h1notI ≠ f u hu ∧ f (Q[1]'h1lt) h1notI ≠ f v hv := by
            constructor <;> intro h <;> exact h1notG ⟨h1notI, by tauto⟩
          exact hQnoS 1 h1lt (by omega) ⟨h1notI, h1ne⟩
        let z := Q.head hQne
        let w := Q.getLast hQne
        obtain ⟨hz, hzu, hzv⟩ := hQhd
        obtain ⟨hw, hwf⟩ := hQls
        have hzw : G.Adj z w := by
          have := (List.isChain_iff_getElem.mp hQch 0 (by omega)).2.2
          have h1eq : Q[1]'(by omega) = w := by
            dsimp [w]; rw [List.getLast_eq_getElem hQne]; congr 1; omega
          rwa [← List.head_eq_getElem_zero hQne, h1eq] at this
        have hfpv : f p hp ≠ f v hv := by rw [hfpu]; exact hfuv
        have hfpz : f p hp ≠ f z hz := by rw [hfpu]; exact hzu.symm
        have hfu1u : f u1 hu1 ≠ f u hu := by rw [hfu1v]; exact hfuv.symm
        have hfu1z : f u1 hu1 ≠ f z hz := by rw [hfu1v]; exact hzv.symm
        rcases hwf with hw_u | hw_v
        · -- `w ∈ V_u`:
          have hfwz : f w hw ≠ f z hz := by rw [hw_u]; exact hzu.symm
          have hfwv : f w hw ≠ f v hv := by rw [hw_u]; exact hfuv
          by_cases hwu : w = u
          · have hwv : G.Adj w v := (hLemB hv hp hw hz (hfpu.trans hw_u.symm) (by change p ≠ w; rw [hwu]; exact hup_ne.symm) hfpv.symm hzv.symm hfpz hpv.symm hzw.symm).2.2.symm
            exact hnuv (hwu ▸ hwv)
          · by_cases hwp : w = p
            · have hvz : G.Adj v z := hLemA hv hw hz hfwv.symm hzv.symm hfwz (by change G.Adj v w; rw [hwp]; exact hpv.symm) hzw.symm
              have huz : G.Adj u z := (hLemB hu1 hu hw hz hw_u.symm (Ne.symm hwu) hfu1u hfu1z hzu.symm huu1.symm hzw.symm).2.1
              exact hnuv (hLemA hu hz hv hzu.symm hfuv hzv huz hvz.symm)
            · have huz : G.Adj u z := (hLemB hu1 hu hw hz hw_u.symm (Ne.symm hwu) hfu1u hfu1z hzu.symm huu1.symm hzw.symm).2.1
              have hvz : G.Adj v z := (hLemB hv hp hw hz (hfpu.trans hw_u.symm) (Ne.symm hwp) hfpv.symm hzv.symm hfpz hpv.symm hzw.symm).1
              exact hnuv (hLemA hu hz hv hzu.symm hfuv hzv huz hvz.symm)
        · -- `w ∈ V_v`: symmetric (`u ↔ v`, `p ↔ u1`)!
          have hfwz : f w hw ≠ f z hz := by rw [hw_v]; exact hzv.symm
          have hfwu : f w hw ≠ f u hu := by rw [hw_v]; exact hfuv.symm
          by_cases hwv : w = v
          · have huw : G.Adj u w := (hLemB hu hu1 hw hz (hfu1v.trans hw_v.symm) (by change u1 ≠ w; rw [hwv]; exact hu1_ne_v) hfu1u.symm hzu.symm hfu1z huu1 hzw.symm).2.2
            exact hnuv (hwv ▸ huw)
          · by_cases hwu1 : w = u1
            · have huz : G.Adj u z := hLemA hu hw hz hfwu.symm hzu.symm hfwz (by change G.Adj u w; rw [hwu1]; exact huu1) hzw.symm
              have hvz : G.Adj v z := (hLemB hp hv hw hz hw_v.symm (Ne.symm hwv) hfpv hfpz hzv.symm hpv hzw.symm).2.1
              exact hnuv (hLemA hu hz hv hzu.symm hfuv hzv huz hvz.symm)
            · have huz : G.Adj u z := (hLemB hu hu1 hw hz (hfu1v.trans hw_v.symm) (Ne.symm hwu1) hfu1u.symm hzu.symm hfu1z huu1 hzw.symm).1
              have hvz : G.Adj v z := (hLemB hp hv hw hz hw_v.symm (Ne.symm hwv) hfpv hfpz hzv.symm hpv hzw.symm).2.1
              exact hnuv (hLemA hu hz hv hzu.symm hfuv hzv huz hvz.symm)
      · exact hnuv (hLemB hu1 hu hp hv hfpu.symm hup_ne hfuu1.symm hfu1v hfuv huu1.symm hpv).2.1
    by_cases hf1x : f p₁ hp1 = f x hx
    · exact hsym_len3 hx hy hp1 hx1 hfeq hnxy hxp1 hp1y hf1x hxx1 hfx_ne_x1
    · by_cases hf1y : f p₁ hp1 = f y hy
      · exact hsym_len3 hy hx hp1 hy1 (Ne.symm hfeq) (fun h => hnxy h.symm) hp1y.symm hxp1.symm hf1y hyy1 hfy_ne_y1
      · exact hnxy (hLemA hx hp1 hy (Ne.symm hf1x) hfeq hf1y hxp1 hp1y)
  · -- `P.length ≥ 4`: inspect `P[0], P[1], P[2], P[3]`!
    have hP4 : 4 ≤ P.length := by omega
    have hf02 := hP_fne 0 2 (by omega) (by omega) (by omega)
    have hf13 := hP_fne 1 3 (by omega) (by omega) (by omega)
    have hf03 := hP_fne 0 3 (by omega) (by omega) (by omega)
    by_cases hf01 : f (P[0]'(by omega)) (hP_not_I 0 (by omega)) = f (P[1]'(by omega)) (hP_not_I 1 (by omega))
    · by_cases hf23 : f (P[2]'(by omega)) (hP_not_I 2 (by omega)) = f (P[3]'(by omega)) (hP_not_I 3 (by omega))
      · by_cases hlen4 : P.length = 4
        · -- `P = [x, p₁, p₂, y]` with `f(p₁) = f(x)`, `f(p₂) = f(y)`. Use `x ~ x1`!
          have hP3y : P[3]'(by omega) = y := by rw [← hPlast_eq]; congr 1; omega
          have hf1x : f (P[1]'(by omega)) (hP_not_I 1 (by omega)) = f x hx := by
            have hval : ∀ {a b : α} (ha : a ∉ I) (hb : b ∉ I), a = b → f a ha = f b hb := by
              intro a b ha hb h; subst h; rfl
            exact hf01.symm.trans (hval (hP_not_I 0 (by omega)) hx hP0)
          have hf2y : f (P[2]'(by omega)) (hP_not_I 2 (by omega)) = f y hy := by
            have hval : ∀ {a b : α} (ha : a ∉ I) (hb : b ∉ I), a = b → f a ha = f b hb := by
              intro a b ha hb h; subst h; rfl
            exact hf23.trans (hval (hP_not_I 3 (by omega)) hy hP3y)
          have hne01 : x ≠ P[1]'(by omega) := (hP0 ▸ hP_adj 0 (by omega)).ne
          by_cases hfx1y : f x1 hx1 = f y hy
          · have hx1_ne_y : x1 ≠ y := fun h => hnxy (h ▸ hxx1)
            have hx1y : G.Adj x1 y := hfiber_clique hx1 hy hfx1y hx1_ne_y
            have h3ch : [x, x1, y].IsChain R := by simp [R, hx, hx1, hy, hxx1, hx1y]
            have hle3 : P.length ≤ [x, x1, y].length :=
              hPmin [x, x1, y] (List.cons_ne_nil x _) h3ch rfl rfl
            simp at hle3
            omega
          · have h02 := (hLemB hx1 hx (hP_not_I 1 (by omega)) (hP_not_I 2 (by omega))
              hf1x.symm hne01 hfx_ne_x1.symm (hf2y.symm ▸ hfx1y) (hf2y.symm ▸ hfeq)
              hxx1.symm (hP_adj 1 (by omega))).2.1
            exact hP_nonadj 0 2 (by omega) (by omega) (by omega) (hP0.symm ▸ h02)
        · -- `P.length ≥ 5`: `f(P[1]), f(P[2])=f(P[3]), f(P[4])` are pairwise distinct!
          have hP5 : 5 ≤ P.length := by omega
          have hf24 := hP_fne 2 4 (by omega) (by omega) (by omega)
          have hf14 := hP_fne 1 4 (by omega) (by omega) (by omega)
          have hne23 : P[2]'(by omega) ≠ P[3]'(by omega) := (hP_adj 2 (by omega)).ne
          have h14 := (hLemB (hP_not_I 1 (by omega)) (hP_not_I 2 (by omega)) (hP_not_I 3 (by omega))
            (hP_not_I 4 (by omega)) hf23 hne23 (hf01 ▸ hf02) hf14 hf24
            (hP_adj 1 (by omega)) (hP_adj 3 (by omega))).1
          exact hP_nonadj 1 4 (by omega) (by omega) (by omega) h14
      · -- `f(P[1]) = f(P[0])` and `f(P[2]) ≠ f(P[3])`: `f(P[1]), f(P[2]), f(P[3])` pairwise distinct!
        have h13 := hLemA (hP_not_I 1 (by omega)) (hP_not_I 2 (by omega)) (hP_not_I 3 (by omega))
          (hf01 ▸ hf02) hf13 hf23 (hP_adj 1 (by omega)) (hP_adj 2 (by omega))
        exact hP_nonadj 1 3 (by omega) (by omega) (by omega) h13
    · by_cases hf12 : f (P[1]'(by omega)) (hP_not_I 1 (by omega)) = f (P[2]'(by omega)) (hP_not_I 2 (by omega))
      · -- `f(P[0]), f(P[1]) = f(P[2]), f(P[3])` pairwise distinct!
        have hne12 : P[1]'(by omega) ≠ P[2]'(by omega) := (hP_adj 1 (by omega)).ne
        have h03 := (hLemB (hP_not_I 0 (by omega)) (hP_not_I 1 (by omega)) (hP_not_I 2 (by omega))
          (hP_not_I 3 (by omega)) hf12 hne12 hf01 hf03 hf13
          (hP_adj 0 (by omega)) (hP_adj 2 (by omega))).1
        exact hP_nonadj 0 3 (by omega) (by omega) (by omega) h03
      · -- `f(P[0]), f(P[1]), f(P[2])` pairwise distinct!
        have h02 := hLemA (hP_not_I 0 (by omega)) (hP_not_I 1 (by omega)) (hP_not_I 2 (by omega))
          hf01 hf02 hf12 (hP_adj 0 (by omega)) (hP_adj 1 (by omega))
        exact hP_nonadj 0 2 (by omega) (by omega) (by omega) h02

/-- **Layer-3 `m = 1` Full Hamiltonicity (`κ(G) ≥ 2`, `tree(G) ≤ 5`, `|I| ≥ 3`)**:
If `G` is 2-connected with `tree(G) ≤ 5` and has a maximum independent set `I` of size `≥ 3`
such that every `x ∉ I` has exactly one neighbor in `I`, then `G` is **Hamiltonian**. -/
theorem k3_m1_isHamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α)) (hI3 : 3 ≤ I.card)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hm1 : ∀ x : α, x ∉ I → (indepNbhd G I x).card = 1) :
    G.IsHamiltonian := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  let f (x : α) (hx : x ∉ I) : α := (Finset.card_eq_one.mp (hm1 x hx)).choose
  have hf_eq : ∀ (x : α) (hx : x ∉ I), indepNbhd G I x = {f x hx} :=
    fun x hx => (Finset.card_eq_one.mp (hm1 x hx)).choose_spec
  have hf_mem : ∀ (x : α) (hx : x ∉ I), f x hx ∈ I := fun x hx =>
    (mem_indepNbhd.mp ((hf_eq x hx).symm ▸ Finset.mem_singleton_self (f x hx))).1
  have hf_adj : ∀ (x : α) (hx : x ∉ I), G.Adj x (f x hx) := fun x hx =>
    (mem_indepNbhd.mp ((hf_eq x hx).symm ▸ Finset.mem_singleton_self (f x hx))).2
  have hf_uniq : ∀ (x : α) (hx : x ∉ I) (a : α), a ∈ I → G.Adj x a → a = f x hx := by
    intro x hx a haI hxa
    have hmem : a ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨haI, hxa⟩
    rw [hf_eq x hx, Finset.mem_singleton] at hmem; exact hmem
  have hf_not_adj : ∀ (x : α) (hx : x ∉ I) (a : α), a ∈ I → a ≠ f x hx → ¬G.Adj x a :=
    fun x hx a haI hne hxa => hne (hf_uniq x hx a haI hxa)
  have hfiber_clique : ∀ {x y : α} (hx : x ∉ I) (hy : y ∉ I),
      f x hx = f y hy → x ≠ y → G.Adj x y := by
    intro x y hx hy hfeq hxy
    by_contra hnxy
    let a := f x hx
    have haI : a ∈ I := hf_mem x hx
    let J : Finset α := insert x (insert y (I.erase a))
    have hJind : G.IsIndepSet (J : Set α) := by
      intro u hu v hv huv hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hu hv
      rcases hu with hux | huy | ⟨hua, huI⟩ <;> rcases hv with hvx | hvy | ⟨hva, hvI⟩
      · exact huv (hux.trans hvx.symm)
      · rw [hux, hvy] at hadj; exact hnxy hadj
      · rw [hux] at hadj; exact hf_not_adj x hx v hvI hva hadj
      · rw [huy, hvx] at hadj; exact hnxy hadj.symm
      · exact huv (huy.trans hvy.symm)
      · rw [huy] at hadj; exact hf_not_adj y hy v hvI (hfeq ▸ hva) hadj
      · rw [hvx] at hadj; exact hf_not_adj x hx u huI hua hadj.symm
      · rw [hvy] at hadj; exact hf_not_adj y hy u huI (hfeq ▸ hua) hadj.symm
      · exact hIind huI hvI huv hadj
    have hy_not : y ∉ I.erase a := fun h => hy (Finset.mem_of_mem_erase h)
    have hx_not : x ∉ insert y (I.erase a) := by
      simp [hxy, hx]
    have hJcard : J.card = I.card + 1 := by
      dsimp [J]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_erase_of_mem haI]; omega
    have := hImax J hJind; omega
  let isExt (x : α) : Prop :=
    ∃ (hx : x ∉ I) (y : α) (hy : y ∉ I), G.Adj x y ∧ f x hx ≠ f y hy
  have hext_clique : ∀ x y : α, isExt x → isExt y → x ≠ y → G.Adj x y :=
    m1_extHub_isClique G h2 ht5 I hIind hI3 hImax hm1
  -- For each `a ∈ I`, `H_ext(a) = {x ∉ I | G.Adj x a ∧ isExt x}` has size `≥ 2` (by 2-connectivity).
  let fib (a : α) : Finset α := Finset.univ.filter (fun x => x ∉ I ∧ G.Adj x a)
  let extFib (a : α) : Finset α := (fib a).filter isExt
  have hext_ge2 : ∀ a ∈ I, 2 ≤ (extFib a).card := by
    intro a haI
    by_contra hlt
    have hconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := extFib a) (by omega)
    obtain ⟨b, hbI, hba⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) a
    have ha_out : a ∈ ((extFib a : Set α)ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, extFib, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact h.1.1 haI
    have hb_out : b ∈ ((extFib a : Set α)ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, extFib, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact h.1.1 hbI
    obtain ⟨p⟩ := hconn ⟨a, ha_out⟩ ⟨b, hb_out⟩
    -- Walk in `G - extFib a` from `a` to `b` must cross out of `{a} ∪ fib a`!
    have hstay : ∀ {u v : ↥((extFib a : Set α)ᶜ)}, (G.induce ((extFib a : Set α)ᶜ)).Walk u v →
        (u.1 = a ∨ u.1 ∈ fib a) → (v.1 = a ∨ v.1 ∈ fib a) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u w v huw q' ih =>
        intro hu_in
        apply ih
        have huwG : G.Adj u.1 w.1 := huw
        rcases hu_in with hua | huf
        · right
          rw [hua] at huwG
          have hwI : w.1 ∉ I := fun h => hIind haI h huwG.ne huwG
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, huwG.symm⟩
        · have huI : u.1 ∉ I := (Finset.mem_filter.mp huf).2.1
          have hua_adj : G.Adj u.1 a := (Finset.mem_filter.mp huf).2.2
          have hfu : f u.1 huI = a := (hf_uniq u.1 huI a haI hua_adj).symm
          by_cases hwI : w.1 ∈ I
          · left; exact (hf_uniq u.1 huI w.1 hwI huwG).trans hfu
          · right
            by_cases hfw : f w.1 hwI = a
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, by have hwa := hf_adj w.1 hwI; rwa [hfw] at hwa⟩
            · exfalso
              have hu_ext : u.1 ∈ extFib a :=
                Finset.mem_filter.mpr ⟨huf, huI, w.1, hwI, huwG, by rw [hfu]; exact Ne.symm hfw⟩
              exact u.2 hu_ext
    rcases hstay p (Or.inl rfl) with hba' | hbf
    · exact hba hba'
    · exact (Finset.mem_filter.mp hbf).2.1 hbI
  -- Pick two distinct external hubs `h₁ a ≠ h₂ a` in `extFib a` for every `a ∈ I`.
  have hpick : ∀ a ∈ I, ∃ x y : α, x ∈ extFib a ∧ y ∈ extFib a ∧ x ≠ y := by
    intro a haI
    have hge := hext_ge2 a haI
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (extFib a).card)
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < (extFib a).card) x
    exact ⟨x, y, hx, hy, hyx.symm⟩
  let h1 (a : α) : α := if ha : a ∈ I then (hpick a ha).choose else a
  let h2 (a : α) : α := if ha : a ∈ I then (hpick a ha).choose_spec.choose else a
  have h1_mem : ∀ a ∈ I, h1 a ∈ extFib a := fun a ha => by
    simp only [h1, ha, ↓reduceDIte]; exact (hpick a ha).choose_spec.choose_spec.1
  have h2_mem : ∀ a ∈ I, h2 a ∈ extFib a := fun a ha => by
    simp only [h2, ha, ↓reduceDIte]; exact (hpick a ha).choose_spec.choose_spec.2.1
  have h12_ne : ∀ a ∈ I, h1 a ≠ h2 a := fun a ha => by
    simp only [h1, h2, ha, ↓reduceDIte]; exact (hpick a ha).choose_spec.choose_spec.2.2
  -- Build block `seg a = [h1 a, a] ++ ((fib a).erase (h1 a) |>.erase (h2 a)).toList ++ [h2 a]`!
  let rest (a : α) : List α := (((fib a).erase (h1 a)).erase (h2 a)).toList
  let seg (a : α) : List α := [h1 a, a] ++ rest a ++ [h2 a]
  have hseg_mem_iff : ∀ a ∈ I, ∀ u : α, u ∈ seg a ↔ u = a ∨ u ∈ fib a := by
    intro a ha u
    have h1f : h1 a ∈ fib a := (Finset.mem_filter.mp (h1_mem a ha)).1
    have h2f : h2 a ∈ fib a := (Finset.mem_filter.mp (h2_mem a ha)).1
    simp only [seg, rest, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (((rfl | rfl) | ⟨_, _, hf⟩) | rfl)
      · exact Or.inr h1f
      · exact Or.inl rfl
      · exact Or.inr hf
      · exact Or.inr h2f
    · rintro (rfl | hf)
      · exact Or.inl (Or.inl (Or.inr rfl))
      · by_cases hu1 : u = h1 a
        · exact Or.inl (Or.inl (Or.inl hu1))
        · by_cases hu2 : u = h2 a
          · exact Or.inr hu2
          · exact Or.inl (Or.inr ⟨hu2, hu1, hf⟩)
  have hseg_nd : ∀ a ∈ I, (seg a).Nodup := by
    intro a ha
    have h1f : h1 a ∈ fib a := (Finset.mem_filter.mp (h1_mem a ha)).1
    have h2f : h2 a ∈ fib a := (Finset.mem_filter.mp (h2_mem a ha)).1
    have h1_ne_a : h1 a ≠ a := fun h => (Finset.mem_filter.mp h1f).2.1 (by rw [h]; exact ha)
    have h2_ne_a : h2 a ≠ a := fun h => (Finset.mem_filter.mp h2f).2.1 (by rw [h]; exact ha)
    change (([h1 a, a] ++ rest a) ++ [h2 a]).Nodup
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨by simp [h1_ne_a], Finset.nodup_toList _, fun u hu v hv heq => ?_⟩,
      List.nodup_singleton _, fun u hu v hv heq => ?_⟩
    · subst heq
      simp only [rest, Finset.mem_toList, Finset.mem_erase] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hv.2.1 rfl
      · exact (Finset.mem_filter.mp hv.2.2).2.1 ha
    · rw [List.mem_singleton.mp hv] at heq; subst heq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        rest, Finset.mem_toList, Finset.mem_erase] at hu
      rcases hu with (h | h) | ⟨h, _, _⟩
      · exact h12_ne a ha h.symm
      · exact h2_ne_a h
      · exact h rfl
  have hseg_ch : ∀ a ∈ I, (seg a).IsChain G.Adj := by
    intro a ha
    have h1f : h1 a ∈ fib a := (Finset.mem_filter.mp (h1_mem a ha)).1
    have h2f : h2 a ∈ fib a := (Finset.mem_filter.mp (h2_mem a ha)).1
    have h1a : G.Adj (h1 a) a := (Finset.mem_filter.mp h1f).2.2
    have h2a : G.Adj (h2 a) a := (Finset.mem_filter.mp h2f).2.2
    have hrest_ch : (rest a).IsChain G.Adj := by
      have haux : ∀ (M : List α), M.Nodup → (∀ x ∈ M, x ∈ fib a) → M.IsChain G.Adj := by
        intro M
        induction M with
        | nil => intro _ _; simp
        | cons x t ih =>
          intro hndM hM
          cases t with
          | nil => simp
          | cons y rest' =>
            rw [List.isChain_cons_cons]
            have hxy : x ≠ y := fun h => (List.nodup_cons.mp hndM).1 (h ▸ List.mem_cons_self ..)
            have hx := Finset.mem_filter.mp (hM x (by simp))
            have hy := Finset.mem_filter.mp (hM y (by simp))
            have hfe : f x hx.2.1 = f y hy.2.1 :=
              (hf_uniq x hx.2.1 a ha hx.2.2).symm.trans (hf_uniq y hy.2.1 a ha hy.2.2)
            exact ⟨hfiber_clique hx.2.1 hy.2.1 hfe hxy,
              ih (List.nodup_cons.mp hndM).2 (fun u hu => hM u (List.mem_cons_of_mem x hu))⟩
      exact haux (rest a) (Finset.nodup_toList _) (fun x hx => by
        simp only [rest, Finset.mem_toList, Finset.mem_erase] at hx; exact hx.2.2)
    have hmid : ([h1 a, a] ++ rest a).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨by simp [h1a], hrest_ch, fun x hx y hy => ?_⟩
      simp only [Option.mem_def, List.getLast?_cons, Option.some.injEq] at hx
      rw [← hx]
      have hy_mem : y ∈ rest a := List.mem_of_head? hy
      simp only [rest, Finset.mem_toList, Finset.mem_erase] at hy_mem
      exact (Finset.mem_filter.mp hy_mem.2.2).2.2.symm
    change (([h1 a, a] ++ rest a) ++ [h2 a]).IsChain G.Adj
    rw [List.isChain_append]
    refine ⟨hmid, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    cases hr : rest a with
    | nil =>
      rw [hr, List.append_nil] at hx
      simp only [Option.mem_def, List.getLast?_cons, Option.some.injEq] at hx
      rw [← hx]; exact h2a.symm
    | cons r0 rt =>
      have hne_r : r0 :: rt ≠ [] := List.cons_ne_nil r0 rt
      have hx_mem : x ∈ rest a := by
        rw [hr, List.getLast?_append_of_ne_nil _ hne_r] at hx
        exact hr ▸ List.mem_of_getLast? hx
      simp only [rest, Finset.mem_toList, Finset.mem_erase] at hx_mem
      have hxf := Finset.mem_filter.mp hx_mem.2.2
      have h2f' := Finset.mem_filter.mp h2f
      have hfe : f x hxf.2.1 = f (h2 a) h2f'.2.1 :=
        (hf_uniq x hxf.2.1 a ha hxf.2.2).symm.trans (hf_uniq (h2 a) h2f'.2.1 a ha h2f'.2.2)
      exact hfiber_clique hxf.2.1 h2f'.2.1 hfe hx_mem.1
  have hseg_ne : ∀ a : α, seg a ≠ [] := fun a =>
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil (h2 a) [])
  have hseg_head : ∀ a : α, (seg a).head (hseg_ne a) = h1 a := fun a => by simp [seg]
  have hseg_last : ∀ a : α, (seg a).getLast (hseg_ne a) = h2 a := fun a => by simp [seg]
  -- Concatenate `seg a` over `I.toList`!
  let L_I : List α := I.toList
  have hLI_nd : L_I.Nodup := Finset.nodup_toList I
  have hLI_mem : ∀ a : α, a ∈ L_I ↔ a ∈ I := fun a => Finset.mem_toList
  have hLI_ne : L_I ≠ [] := by intro h; have : L_I.length = I.card := Finset.length_toList I; simp [h] at this; omega
  let Hcyc : List α := L_I.flatMap seg
  have hseg_disj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → List.Disjoint (seg a) (seg b) := by
    intro a ha b hb hab
    rw [List.disjoint_left]
    intro u hua hub
    rcases (hseg_mem_iff a ha u).mp hua with rfl | hfa <;>
      rcases (hseg_mem_iff b hb u).mp hub with heq | hfb
    · exact hab heq
    · exact (Finset.mem_filter.mp hfb).2.1 ha
    · exact (Finset.mem_filter.mp hfa).2.1 (heq ▸ hb)
    · have h1 := Finset.mem_filter.mp hfa
      have h2 := Finset.mem_filter.mp hfb
      exact hab ((hf_uniq u h1.2.1 a ha h1.2.2).trans (hf_uniq u h2.2.1 b hb h2.2.2).symm)
  have hHnd : Hcyc.Nodup := by
    rw [List.nodup_flatMap]
    exact ⟨fun a ha => hseg_nd a ((hLI_mem a).mp ha),
      hLI_nd.imp_of_mem (fun {a b} ha hb hab => hseg_disj a ((hLI_mem a).mp ha) b ((hLI_mem b).mp hb) hab)⟩
  have hHcov : ∀ u : α, u ∈ Hcyc := by
    intro u
    rw [List.mem_flatMap]
    by_cases huI : u ∈ I
    · exact ⟨u, (hLI_mem u).mpr huI, (hseg_mem_iff u huI u).mpr (Or.inl rfl)⟩
    · refine ⟨f u huI, (hLI_mem _).mpr (hf_mem u huI),
        (hseg_mem_iff _ (hf_mem u huI) u).mpr (Or.inr ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI, hf_adj u huI⟩
  have hHch_gen : ∀ (M : List α), M.Nodup → (∀ a ∈ M, a ∈ I) →
      (M.flatMap seg).IsChain G.Adj ∧
      (∀ (hM : M ≠ []) (hFM : M.flatMap seg ≠ []), (M.flatMap seg).head hFM = h1 (M.head hM)) ∧
      (∀ (hM : M ≠ []) (hFM : M.flatMap seg ≠ []), (M.flatMap seg).getLast hFM = h2 (M.getLast hM)) := by
    intro M
    induction M with
    | nil => intro _ _; exact ⟨by simp, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
    | cons a t ih =>
      intro hndM hMI
      have haI : a ∈ I := hMI a (by simp)
      obtain ⟨ht_ch, ht_hd, ht_ls⟩ := ih (List.nodup_cons.mp hndM).2 (fun x hx => hMI x (List.mem_cons_of_mem a hx))
      have hflat_eq : (a :: t).flatMap seg = seg a ++ t.flatMap seg := List.flatMap_cons
      refine ⟨?_, ?_, ?_⟩
      · rw [hflat_eq, List.isChain_append]
        refine ⟨hseg_ch a haI, ht_ch, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast (hseg_ne a), hseg_last a] at hx
        have hxEq : x = h2 a := (Option.some.inj hx).symm
        cases t with
        | nil => simp at hy
        | cons b rest' =>
          have htne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
          have hft_ne : (b :: rest').flatMap seg ≠ [] := by
            rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (hseg_ne b) _
          rw [Option.mem_def, List.head?_eq_some_head hft_ne] at hy
          have hyEq : y = h1 b := by
            rw [← Option.some.inj hy, ht_hd htne hft_ne]; rfl
          have hbI : b ∈ I := hMI b (by simp)
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hndM).1 (by simp [h])
          have hne_xy : h2 a ≠ h1 b := fun h =>
            List.disjoint_left.mp (hseg_disj a haI b hbI hab) (h ▸ (hseg_mem_iff a haI (h2 a)).mpr
              (Or.inr (Finset.mem_filter.mp (h2_mem a haI)).1))
              ((hseg_mem_iff b hbI (h1 b)).mpr (Or.inr (Finset.mem_filter.mp (h1_mem b hbI)).1))
          rw [hxEq, hyEq]
          exact hext_clique (h2 a) (h1 b) (Finset.mem_filter.mp (h2_mem a haI)).2
            (Finset.mem_filter.mp (h1_mem b hbI)).2 hne_xy
      · intro _ hFM
        simp only [hflat_eq, List.head_cons]
        rw [List.head_append_of_ne_nil (hseg_ne a), hseg_head a]
      · cases t with
        | nil =>
          intro _ hFM
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getLast_singleton]
          exact hseg_last a
        | cons b rest' =>
          intro _ hFM
          have htne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
          have hft_ne : (b :: rest').flatMap seg ≠ [] := by
            rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (hseg_ne b) _
          have h1' : ((a :: b :: rest').flatMap seg).getLast hFM =
              ((b :: rest').flatMap seg).getLast hft_ne := by
            simp only [List.flatMap_cons]
            exact List.getLast_append_of_ne_nil _ hft_ne
          rw [h1', ht_ls htne hft_ne, List.getLast_cons htne]
  obtain ⟨hHch, hHhd, hHls⟩ := hHch_gen L_I hLI_nd (fun a ha => (hLI_mem a).mp ha)
  have hHne : Hcyc ≠ [] := by
    intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have := hHcov a; simp [h] at this
  have hHclose : G.Adj (Hcyc.getLast hHne) (Hcyc.head hHne) := by
    rw [hHls hLI_ne hHne, hHhd hLI_ne hHne]
    have ha0I : L_I.head hLI_ne ∈ I := (hLI_mem _).mp (List.head_mem hLI_ne)
    have haLI : L_I.getLast hLI_ne ∈ I := (hLI_mem _).mp (List.getLast_mem hLI_ne)
    have hne_ab : L_I.getLast hLI_ne ≠ L_I.head hLI_ne := by
      have hlen2 : 2 ≤ L_I.length := by rw [Finset.length_toList I]; omega
      rw [List.getLast_eq_getElem hLI_ne, List.head_eq_getElem_zero hLI_ne]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hLI_nd)
        (a₁ := ⟨L_I.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
      have hval := congrArg Fin.val this; dsimp at hval; omega
    have hne_h : h2 (L_I.getLast hLI_ne) ≠ h1 (L_I.head hLI_ne) := fun h =>
      List.disjoint_left.mp (hseg_disj _ haLI _ ha0I hne_ab)
        (h ▸ (hseg_mem_iff _ haLI _).mpr (Or.inr (Finset.mem_filter.mp (h2_mem _ haLI)).1))
        ((hseg_mem_iff _ ha0I _).mpr (Or.inr (Finset.mem_filter.mp (h1_mem _ ha0I)).1))
    exact hext_clique _ _ (Finset.mem_filter.mp (h2_mem _ haLI)).2
      (Finset.mem_filter.mp (h1_mem _ ha0I)).2 hne_h
  exact isHamiltonian_of_cycleList hcard3 Hcyc hHne hHnd hHch hHcov hHclose

/-- Traceability corollary of `k3_m1_isHamiltonian` in the Layer-3 `m = 1` regime. -/
theorem k3_m1_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α)) (hI3 : 3 ≤ I.card)
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hm1 : ∀ x : α, x ∉ I → (indepNbhd G I x).card = 1) :
    HasHamiltonianPath G := by
  have hcard : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity h2
  obtain ⟨a, p, hp⟩ := (k3_m1_isHamiltonian G h2 ht5 I hIind hI3 hImax hm1) (by omega)
  exact ⟨p.snd, a, p.tail, hp.isHamiltonian_tail⟩

/-! ### Section 4: Layer-3 `m = 4` Five-Core Elimination Theorem (`|I| ≥ 6`, `tree(G) ≤ 5`) -/

/-- Direct symmetric-difference bound on an independent set `I` under `tree(G) ≤ 5`:
for distinct `x, z ∉ I`, letting `M(v) = I.filter (G.Adj v)`:
1. if `G.Adj x z`, then `(M x \ M z).card + (M z \ M x).card ≤ 3`;
2. if `¬G.Adj x z` and `(M x ∩ M z).Nonempty`, then `(M x \ M z).card + (M z \ M x).card ≤ 2`. -/
lemma indepNbhd_symmDiff_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I) (hxz_ne : x ≠ z) :
    let M (v : α) : Finset α := indepNbhd G I v
    (G.Adj x z → (M x \ M z).card + (M z \ M x).card ≤ 3) ∧
    (¬G.Adj x z → (M x ∩ M z).Nonempty → (M x \ M z).card + (M z \ M x).card ≤ 2) := by
  intro M
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  have hdisj : Disjoint (M x \ M z) (M z \ M x) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2; exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_sdiff.mp ha2).1
  have hindU : G.IsIndepSet (((M x \ M z) ∪ (M z \ M x) : Finset α) : Set α) :=
    hIind.mono (by
      intro a ha
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with h1 | h2
      · exact hMsub x (Finset.mem_sdiff.mp h1).1
      · exact hMsub z (Finset.mem_sdiff.mp h2).1)
  have hxA : x ∉ M x \ M z := fun h => hx (hMsub x (Finset.mem_sdiff.mp h).1)
  have hzA : z ∉ M x \ M z := fun h => hz (hMsub x (Finset.mem_sdiff.mp h).1)
  have hxB : x ∉ M z \ M x := fun h => hx (hMsub z (Finset.mem_sdiff.mp h).1)
  have hzB : z ∉ M z \ M x := fun h => hz (hMsub z (Finset.mem_sdiff.mp h).1)
  have hAx : ∀ a ∈ M x \ M z, G.Adj x a := fun a ha => (mem_indepNbhd.mp (Finset.mem_sdiff.mp ha).1).2
  have hAz : ∀ a ∈ M x \ M z, ¬G.Adj z a := fun a ha hadj =>
    (Finset.mem_sdiff.mp ha).2 (mem_indepNbhd.mpr ⟨hMsub x (Finset.mem_sdiff.mp ha).1, hadj⟩)
  have hBz : ∀ b ∈ M z \ M x, G.Adj z b := fun b hb => (mem_indepNbhd.mp (Finset.mem_sdiff.mp hb).1).2
  have hBx : ∀ b ∈ M z \ M x, ¬G.Adj x b := fun b hb hadj =>
    (Finset.mem_sdiff.mp hb).2 (mem_indepNbhd.mpr ⟨hMsub z (Finset.mem_sdiff.mp hb).1, hadj⟩)
  constructor
  · intro hxz
    have hT := isTree_induce_doubleStar hxz (M x \ M z) (M z \ M x)
      hxA hzA hxB hzB hAx hAz hBz hBx hindU
    have hle := card_le_largestInducedTreeSize hT
    have hcard : (insert x (insert z ((M x \ M z) ∪ (M z \ M x)))).card =
        (M x \ M z).card + (M z \ M x).card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxz_ne, hxA, hxB]),
        Finset.card_insert_of_notMem (by simp [hzA, hzB]),
        Finset.card_union_of_disjoint hdisj]
    omega
  · intro hnxz ⟨a, ha_inter⟩
    have haMx : a ∈ M x := (Finset.mem_inter.mp ha_inter).1
    have haMz : a ∈ M z := (Finset.mem_inter.mp ha_inter).2
    have haI : a ∈ I := hMsub x haMx
    have hxa : G.Adj x a := (mem_indepNbhd.mp haMx).2
    have hza : G.Adj z a := (mem_indepNbhd.mp haMz).2
    -- Build the induced tree `{a, x, z} ∪ (M x \ M z) ∪ (M z \ M x)`!
    have hT0 : (G.induce (({a} : Finset α) : Set α)).IsTree := isTree_induce_singleton G a
    have hT1 : (G.induce ((insert x {a} : Finset α) : Set α)).IsTree :=
      isTree_induce_insert_of_unique_adj hT0 (by simp [hxa.ne]) (by simp) hxa (fun b hb _ => by simpa using hb)
    have hT2 : (G.induce ((insert z (insert x {a}) : Finset α) : Set α)).IsTree :=
      isTree_induce_insert_of_unique_adj hT1 (by simp [hxz_ne.symm, hza.ne]) (by simp) hza (by
        intro b hb hzb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact (hnxz hzb.symm).elim
        · rfl)
    have haddA : ∀ S : Finset α, S ⊆ M x \ M z →
        (G.induce ((S ∪ insert z (insert x {a}) : Finset α) : Set α)).IsTree := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact hT2
      | @insert u S' huS' ih =>
        intro hsub
        have huA : u ∈ M x \ M z := hsub (Finset.mem_insert_self u S')
        have huI : u ∈ I := hMsub x (Finset.mem_sdiff.mp huA).1
        have hu_ne_a : u ≠ a := fun h => (Finset.mem_sdiff.mp huA).2 (h ▸ haMz)
        have hu_not : u ∉ S' ∪ insert z (insert x {a}) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | rfl | rfl | rfl)
          · exact huS' h
          · exact hz huI
          · exact hx huI
          · exact hu_ne_a rfl
        have hTprev := ih (Finset.Subset.trans (Finset.subset_insert u S') hsub)
        have hTins := isTree_induce_insert_of_unique_adj hTprev hu_not
          (Finset.mem_union_right S' (by simp)) (hAx u huA).symm (by
          intro w hw huw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwS' | rfl | rfl | rfl
          · have hwI := hMsub x (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem hwS'))).1
            exact (hIind huI hwI (fun h => huS' (h ▸ hwS')) huw).elim
          · exact (hAz u huA huw.symm).elim
          · rfl
          · exact (hIind huI haI hu_ne_a huw).elim)
        rw [← Finset.insert_union] at hTins; exact hTins
    have hTA := haddA (M x \ M z) Finset.Subset.rfl
    have haddB : ∀ S : Finset α, S ⊆ M z \ M x →
        (G.induce ((S ∪ ((M x \ M z) ∪ insert z (insert x {a})) : Finset α) : Set α)).IsTree := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact hTA
      | @insert u S' huS' ih =>
        intro hsub
        have huB : u ∈ M z \ M x := hsub (Finset.mem_insert_self u S')
        have huI : u ∈ I := hMsub z (Finset.mem_sdiff.mp huB).1
        have hu_ne_a : u ≠ a := fun h => (Finset.mem_sdiff.mp huB).2 (h ▸ haMx)
        have hu_notA : u ∉ M x \ M z := fun h => Finset.disjoint_left.mp hdisj h huB
        have hu_not : u ∉ S' ∪ ((M x \ M z) ∪ insert z (insert x {a})) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | rfl | rfl | rfl)
          · exact huS' h
          · exact hu_notA h
          · exact hz huI
          · exact hx huI
          · exact hu_ne_a rfl
        have hTprev := ih (Finset.Subset.trans (Finset.subset_insert u S') hsub)
        have hTins := isTree_induce_insert_of_unique_adj hTprev hu_not
          (Finset.mem_union_right S' (Finset.mem_union_right _ (by simp))) (hBz u huB).symm (by
          intro w hw huw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwS' | hwA | rfl | rfl | rfl
          · have hwI := hMsub z (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem hwS'))).1
            exact (hIind huI hwI (fun h => huS' (h ▸ hwS')) huw).elim
          · have hwI := hMsub x (Finset.mem_sdiff.mp hwA).1
            exact (hIind huI hwI (fun h => hu_notA (h ▸ hwA)) huw).elim
          · rfl
          · exact (hBx u huB huw.symm).elim
          · exact (hIind huI haI hu_ne_a huw).elim)
        rw [← Finset.insert_union] at hTins; exact hTins
    have hTB := haddB (M z \ M x) Finset.Subset.rfl
    have hle := card_le_largestInducedTreeSize hTB
    have ha_notA : a ∉ M x \ M z := fun h => (Finset.mem_sdiff.mp h).2 haMz
    have ha_notB : a ∉ M z \ M x := fun h => (Finset.mem_sdiff.mp h).2 haMx
    have hcard : ((M z \ M x) ∪ ((M x \ M z) ∪ insert z (insert x {a}))).card =
        (M x \ M z).card + (M z \ M x).card + 3 := by
      have hd1 : Disjoint (M x \ M z) (insert z (insert x {a})) := by
        rw [Finset.disjoint_right]
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hzA
        · exact hxA
        · exact ha_notA
      have hd2 : Disjoint (M z \ M x) ((M x \ M z) ∪ insert z (insert x {a})) := by
        rw [Finset.disjoint_union_right]
        refine ⟨hdisj.symm, ?_⟩
        rw [Finset.disjoint_right]
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hzB
        · exact hxB
        · exact ha_notB
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_insert_of_notMem (by simp [hxz_ne.symm, hza.ne]),
        Finset.card_insert_of_notMem (by simp [hxa.ne]), Finset.card_singleton]
      omega
    omega

/-- **5-Core Elimination Theorem (`|I| ≥ 6`, `tree(G) ≤ 5`)**:
In any connected graph `G` with `largestInducedTreeSize G ≤ 5` and independent set `I` of size
`≥ 6`, for any 5-element subset `A ⊆ I`, at most **3** distinct 4-subsets of `A` occur as
`N(z) ∩ I` among vertices `z ∉ I`. -/
theorem k3_fiveCore_elimination
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α)) (hI6 : 6 ≤ I.card)
    (A : Finset α) (hAI : A ⊆ I) (hA5 : A.card = 5) :
    let M (v : α) : Finset α := indepNbhd G I v
    let S4A : Finset α := Finset.univ.filter (fun z => z ∉ I ∧ (M z).card = 4 ∧ M z ⊆ A)
    (S4A.image M).card ≤ 3 := by
  classical
  intro M S4A
  by_contra hgt
  have hF4 : 4 ≤ (S4A.image M).card := by omega
  have hM_le4 : ∀ v : α, v ∉ I → (M v).card ≤ 4 := by
    intro v _
    have hstar := card_add_one_le_largestInducedTreeSize_of_star v (M v)
      (fun a ha => (mem_indepNbhd.mp ha).2)
      (hIind.mono (by intro a ha; exact (mem_indepNbhd.mp (Finset.mem_coe.mp ha)).1))
    omega
  -- Helper: given any subset `T ⊆ A` with `|T| ≥ 2`, there exists `z ∈ S4A` missing some element of `T`
  -- (equivalently, at most 1 element of `A` belongs to EVERY set in `S4A.image M`, since `|S4A.image M| ≥ 4`
  -- and each member of `S4A.image M` is `A.erase a` for a unique `a ∈ A`!).
  have hmiss : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      ∃ z ∈ S4A, (a₁ ∉ M z ∧ a₂ ∈ M z) ∨ (a₂ ∉ M z ∧ a₁ ∈ M z) := by
    intro a₁ ha1 a₂ ha2 h12
    -- Every `F ∈ S4A.image M` is `A.erase c` for some `c ∈ A`, so at most `|A \ {a₁, a₂}| = 3`
    -- distinct 4-subsets of `A` can contain BOTH `a₁` and `a₂`!
    have hnot_all : ¬∀ F ∈ S4A.image M, a₁ ∈ F ∧ a₂ ∈ F := by
      intro hall
      have hsub : S4A.image M ⊆ (A.erase a₁ |>.erase a₂).image (fun c => A.erase c) := by
        intro F hF
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hF
        have hz_spec := (Finset.mem_filter.mp hz).2
        have hsdiff_card : (A \ M z).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hz_spec.2.2; omega
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hc_sdiff : c ∈ A \ M z := hc_eq.symm ▸ Finset.mem_singleton_self c
        have hcA : c ∈ A := (Finset.mem_sdiff.mp hc_sdiff).1
        have hcnot : c ∉ M z := (Finset.mem_sdiff.mp hc_sdiff).2
        have hF_eq : A.erase c = M z := by
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            by_contra hwnot
            have hw_sdiff : w ∈ A \ M z := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hw, hwnot⟩
            rw [hc_eq, Finset.mem_singleton] at hw_sdiff
            exact Finset.ne_of_mem_erase hw hw_sdiff
          · rw [Finset.card_erase_of_mem hcA, hA5, hz_spec.2.1]
        have ⟨ha1M, ha2M⟩ := hall (M z) hF
        have hc1 : c ≠ a₁ := fun h => hcnot (h ▸ ha1M)
        have hc2 : c ≠ a₂ := fun h => hcnot (h ▸ ha2M)
        exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc2, Finset.mem_erase.mpr ⟨hc1, hcA⟩⟩, hF_eq⟩
      have hcard_le : (S4A.image M).card ≤ ((A.erase a₁ |>.erase a₂).image (fun c => A.erase c)).card :=
        Finset.card_le_card hsub
      have himg_le := Finset.card_image_le (s := (A.erase a₁).erase a₂) (f := fun c => A.erase c)
      have hcard3 : ((A.erase a₁).erase a₂).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, ha2⟩),
          Finset.card_erase_of_mem ha1, hA5]
      omega
    push Not at hnot_all
    obtain ⟨F, hF, hnot_both⟩ := hnot_all
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hF
    have hz_spec := (Finset.mem_filter.mp hz).2
    have hcard_sdiff : (A \ M z).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hz_spec.2.2; omega
    by_cases ha1M : a₁ ∈ M z
    · exact ⟨z, hz, Or.inr ⟨hnot_both ha1M, ha1M⟩⟩
    · have ha2M : a₂ ∈ M z := by
        by_contra ha2not
        have hsub2 : ({a₁, a₂} : Finset α) ⊆ A \ M z := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨ha1, ha1M⟩
          · exact Finset.mem_sdiff.mpr ⟨ha2, ha2not⟩
        have := Finset.card_le_card hsub2
        simp [h12] at this
        omega
      exact ⟨z, hz, Or.inl ⟨ha1M, ha2M⟩⟩
  -- Step 1: EVERY `x ∉ I` with `M x ⊄ A` MUST satisfy `Disjoint (M x) A`!
  have hdisj_A : ∀ x : α, x ∉ I → ¬M x ⊆ A → Disjoint (M x) A := by
    intro x hx hnsub
    have hnsub' : ¬M x ⊆ A := hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨b, hbMx, hbnotA⟩ := hnsub
    rw [Finset.disjoint_left]
    intro a haMx haA
    have hMA_card : (M x ∩ A).card ≤ 3 := by
      have hb_not_inter : b ∉ M x ∩ A := fun h => hbnotA (Finset.mem_inter.mp h).2
      have hsub : insert b (M x ∩ A) ⊆ M x := Finset.insert_subset hbMx Finset.inter_subset_left
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb_not_inter] at this
      have := hM_le4 x hx; omega
    -- Find `z ∈ S4A` such that `(M x ∩ M z).Nonempty` and `(M x \ M z).card + (M z \ M x).card ≥ 4`!
    have hcontra_z : ∀ z ∈ S4A, (M x ∩ M z).Nonempty →
        4 ≤ (M x \ M z).card + (M z \ M x).card → False := by
      intro z hz hinter h4
      have hz_spec := (Finset.mem_filter.mp hz).2
      have hxz_ne : x ≠ z := fun h => hnsub' (h ▸ hz_spec.2.2)
      have ⟨hadj_b, hnonadj_b⟩ := indepNbhd_symmDiff_bounds ht5 hIind hx hz_spec.1 hxz_ne
      by_cases hxz : G.Adj x z
      · have h3 : (M x \ M z).card + (M z \ M x).card ≤ 3 := hadj_b hxz
        omega
      · have h2 : (M x \ M z).card + (M z \ M x).card ≤ 2 := hnonadj_b hxz hinter
        omega
    by_cases h1 : (M x ∩ A).card = 1
    · -- Pick ANY `z ∈ S4A` containing `a` (since `|S4A.image M| ≥ 4` and at most one 4-subset of `A` misses `a`!).
      obtain ⟨z, hz, haMz⟩ : ∃ z ∈ S4A, a ∈ M z := by
        by_contra hnone; push Not at hnone
        have hsub1 : S4A.image M ⊆ {A.erase a} := by
          intro F hF
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hF
          have hz_spec := (Finset.mem_filter.mp hz).2
          rw [Finset.mem_singleton]
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            exact Finset.mem_erase.mpr ⟨fun h => hnone z hz (h ▸ hw), hz_spec.2.2 hw⟩
          · rw [Finset.card_erase_of_mem haA, hA5, hz_spec.2.1]
        have := Finset.card_le_card hsub1; simp at this; omega
      have hz_spec := (Finset.mem_filter.mp hz).2
      have hinter : (M x ∩ M z).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haMx, haMz⟩⟩
      have hb_sdiff : b ∈ M x \ M z := Finset.mem_sdiff.mpr ⟨hbMx, fun h => hbnotA (hz_spec.2.2 h)⟩
      have h1_sdiff : 1 ≤ (M x \ M z).card := Finset.card_pos.mpr ⟨b, hb_sdiff⟩
      have hsub_inter : M x ∩ M z ⊆ M x ∩ A := Finset.inter_subset_inter_left hz_spec.2.2
      have h_inter_le1 : (M x ∩ M z).card ≤ 1 := by have := Finset.card_le_card hsub_inter; omega
      have h_zdiff : 3 ≤ (M z \ M x).card := by
        have := Finset.card_sdiff_add_card_inter (M z) (M x)
        have hcomm : (M z ∩ M x).card = (M x ∩ M z).card := congrArg Finset.card (Finset.inter_comm _ _)
        omega
      exact hcontra_z z hz hinter (by omega)
    · -- `(M x ∩ A).card ∈ {2, 3}`: pick `a₂ ∈ (M x ∩ A) \ {a}` and apply `hmiss a a₂`!
      have ha_in : a ∈ M x ∩ A := Finset.mem_inter.mpr ⟨haMx, haA⟩
      have hgt1 : 1 < (M x ∩ A).card := by
        have := Finset.card_pos.mpr ⟨a, ha_in⟩; omega
      obtain ⟨a₂, ha2_in, ha2_ne⟩ := Finset.exists_mem_ne hgt1 a
      have ha2Mx : a₂ ∈ M x := (Finset.mem_inter.mp ha2_in).1
      have ha2A : a₂ ∈ A := (Finset.mem_inter.mp ha2_in).2
      obtain ⟨z, hz, hcase⟩ := hmiss a haA a₂ ha2A ha2_ne.symm
      have hz_spec := (Finset.mem_filter.mp hz).2
      have hcard_case : ∀ {u v : α}, u ∈ M x → u ∈ A → v ∈ M x → v ∈ A → u ∉ M z → v ∈ M z → False := by
        intro u v huMx huA hvMx _ hu_not hvMz
        have hinter : (M x ∩ M z).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvMx, hvMz⟩⟩
        have hub_ne : b ≠ u := fun h => hbnotA (h ▸ huA)
        have hsub_x : ({b, u} : Finset α) ⊆ M x \ M z := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hbMx, fun h => hbnotA (hz_spec.2.2 h)⟩
          · exact Finset.mem_sdiff.mpr ⟨huMx, hu_not⟩
        have hxdiff : 2 ≤ (M x \ M z).card := by
          have := Finset.card_le_card hsub_x; simp [hub_ne] at this; exact this
        -- Also `u ∈ (M x ∩ A) \ (M x ∩ M z)`, so `|M x ∩ M z| ≤ |M x ∩ A| - 1 ≤ 2`!
        have hsub_inter : M x ∩ M z ⊆ (M x ∩ A).erase u := by
          intro w hw
          have hwMx := (Finset.mem_inter.mp hw).1
          have hwMz := (Finset.mem_inter.mp hw).2
          exact Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hwMz), Finset.mem_inter.mpr ⟨hwMx, hz_spec.2.2 hwMz⟩⟩
        have hinter_le2 : (M x ∩ M z).card ≤ 2 := by
          have := Finset.card_le_card hsub_inter
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨huMx, huA⟩)] at this
          omega
        have hzdiff : 2 ≤ (M z \ M x).card := by
          have := Finset.card_sdiff_add_card_inter (M z) (M x)
          have hcomm : (M z ∩ M x).card = (M x ∩ M z).card := congrArg Finset.card (Finset.inter_comm _ _)
          omega
        exact hcontra_z z hz hinter (by omega)
      rcases hcase with ⟨ha1_not, ha2_in'⟩ | ⟨ha2_not, ha1_in'⟩
      · exact hcard_case haMx haA ha2Mx ha2A ha1_not ha2_in'
      · exact hcard_case ha2Mx ha2A haMx haA ha2_not ha1_in'
  -- Step 2: Take a shortest path `P` in `G` from `{x ∉ I | ¬M x ⊆ A}` to `S4A`!
  have hS4A_ne : S4A.Nonempty := by
    obtain ⟨_, hF⟩ := Finset.card_pos.mp (by omega : 0 < (S4A.image M).card)
    obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hF
    exact ⟨z, hz⟩
  obtain ⟨z0, hz0⟩ := hS4A_ne
  obtain ⟨b0, hb0I, hb0_notA⟩ : ∃ b0 ∈ I, b0 ∉ A := by
    have hpos : 0 < (I \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hAI; omega
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hpos
    exact ⟨b0, (Finset.mem_sdiff.mp hb0).1, (Finset.mem_sdiff.mp hb0).2⟩
  obtain ⟨x0, hx0_adj⟩ : ∃ x0 : α, G.Adj b0 x0 := by
    obtain ⟨a0, ha0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨p⟩ := hconn b0 a0
    cases p with
    | nil => exact (hb0_notA ha0A).elim
    | @cons _ x0 _ hbx0 _ => exact ⟨x0, hbx0⟩
  have hx0_notI : x0 ∉ I := fun h => hIind hb0I h hx0_adj.ne hx0_adj
  have hx0_nsub : ¬M x0 ⊆ A := fun h =>
    hb0_notA (h (mem_indepNbhd.mpr ⟨hb0I, hx0_adj.symm⟩))
  have hExP : ∃ (P : List α) (hP : P ≠ []), P.IsChain G.Adj ∧
      (P.head hP ∉ I ∧ ¬M (P.head hP) ⊆ A) ∧ P.getLast hP ∈ S4A := by
    obtain ⟨p⟩ := hconn x0 z0
    exact ⟨p.support, p.support_ne_nil, p.isChain_adj_support,
      by simp [Walk.head_support, hx0_notI, hx0_nsub], by simp [Walk.getLast_support, hz0]⟩
  obtain ⟨P, hPne, hPnd, hPch, ⟨hx_notI, hx_nsub⟩, hz_in, hPnoS, hPnoG, hPchord, _⟩ :=
    exists_min_chain_rel G.Adj (fun v => v ∉ I ∧ ¬M v ⊆ A) (· ∈ S4A) hExP
  set x := P.head hPne
  set z := P.getLast hPne
  have hz_spec := (Finset.mem_filter.mp hz_in).2
  have hx_disjA : Disjoint (M x) A := hdisj_A x hx_notI hx_nsub
  obtain ⟨b, hbMx, hbnotA⟩ := Finset.not_subset.mp hx_nsub
  have hbI : b ∈ I := (mem_indepNbhd.mp hbMx).1
  have hbx : G.Adj b x := (mem_indepNbhd.mp hbMx).2.symm
  have hP0 : P[0]'(List.length_pos_of_ne_nil hPne) = x := (List.head_eq_getElem_zero hPne).symm
  have hPlast : P[P.length - 1]'(by have := List.length_pos_of_ne_nil hPne; omega) = z :=
    (List.getLast_eq_getElem hPne).symm
  have hP_adj : ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1] :=
    fun i hi => List.isChain_iff_getElem.mp hPch i hi
  -- Every `P[i]` with `1 ≤ i < P.length` satisfies `¬G.Adj b P[i]` and `P[i] ≠ b`!
  have hb_not_tail : ∀ (i : ℕ) (hi : i < P.length), 0 < i → P[i] ≠ b ∧ ¬G.Adj b P[i] := by
    intro i hi hi0
    by_cases hPiI : P[i] ∈ I
    · refine ⟨?_, fun hadj => hIind hbI hPiI hadj.ne hadj⟩
      intro heq
      have hilt : i + 1 < P.length := by
        by_contra hge
        have hiEq : i = P.length - 1 := by omega
        have : P[i] = z := by rw [← hPlast]; congr 1
        exact hz_spec.1 (this ▸ hPiI)
      have hadj_next : G.Adj b P[i + 1] := heq ▸ hP_adj i hilt
      have hnext_notI : P[i + 1] ∉ I := fun h => hIind hbI h hadj_next.ne hadj_next
      have hnext_nsub : ¬M P[i + 1] ⊆ A := fun h =>
        hbnotA (h (mem_indepNbhd.mpr ⟨hbI, hadj_next.symm⟩))
      exact hPnoS (i + 1) hilt (by omega) ⟨hnext_notI, hnext_nsub⟩
    · refine ⟨fun h => hPiI (h ▸ hbI), fun hadj => ?_⟩
      exact hPnoS i hi hi0 ⟨hPiI, fun h => hbnotA (h (mem_indepNbhd.mpr ⟨hbI, hadj.symm⟩))⟩
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hPne; omega
    have hxz : x = z := by rw [← hP0, ← hPlast]; congr 1; omega
    exact hx_nsub (hxz ▸ hz_spec.2.2)
  have hP1_notI : P[1]'(by omega) ∉ I := by
    intro h1I
    have hx1 : G.Adj x (P[1]'(by omega)) := hP0 ▸ hP_adj 0 (by omega)
    have h1notA : P[1]'(by omega) ∉ A :=
      Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨h1I, hx1⟩)
    have hlt2 : 2 < P.length := by
      by_contra hge
      have h2 : P.length = 2 := by omega
      have : P[1]'(by omega) = z := by rw [← hPlast]; congr 1; omega
      exact hz_spec.1 (this ▸ h1I)
    have h12 : G.Adj (P[1]'(by omega)) (P[2]'(by omega)) := hP_adj 1 (by omega)
    have h2notI : P[2]'(by omega) ∉ I := fun h => hIind h1I h h12.ne h12
    have h2nsub : ¬M (P[2]'(by omega)) ⊆ A := fun h =>
      h1notA (h (mem_indepNbhd.mpr ⟨h1I, h12.symm⟩))
    exact hPnoS 2 (by omega) (by omega) ⟨h2notI, h2nsub⟩
  -- `P.length ≥ 3` (if `P.length = 2`, `x ~ z` with `Disjoint (M x) (M z)` violates `indepNbhd_symmDiff_bounds`).
  have hP3 : 3 ≤ P.length := by
    by_contra hlt
    have h2 : P.length = 2 := by omega
    have hxz : G.Adj x z := by
      have h1eq : P[1]'(by omega) = z := by rw [← hPlast]; congr 1; omega
      have := hP_adj 0 (by omega); rwa [hP0, h1eq] at this
    have hdisj_xz : Disjoint (M x) (M z) := Finset.disjoint_of_subset_right hz_spec.2.2 hx_disjA
    have hbound := (indepNbhd_symmDiff_bounds ht5 hIind hx_notI hz_spec.1 hxz.ne).1 hxz
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_xz, Finset.sdiff_eq_self_of_disjoint hdisj_xz.symm] at hbound
    have hMx1 : 1 ≤ (M x).card := Finset.card_pos.mpr ⟨b, hbMx⟩
    omega
  -- Since `P[1] ∉ I` and `1 > 0`, `M(P[1]) ⊆ A`, and since `x ~ P[1]` with `Disjoint (M x) (M P[1])`, `(M P[1]).card ≤ 2`!
  let p₁ := P[1]'(by omega)
  have hp1_notI : p₁ ∉ I := hP1_notI
  have hMp1_subA : M p₁ ⊆ A := by
    by_contra hns; exact hPnoS 1 (by omega) (by omega) ⟨hP1_notI, hns⟩
  have hxp1 : G.Adj x p₁ := hP0 ▸ hP_adj 0 (by omega)
  have hMp1_le2 : (M p₁).card ≤ 2 := by
    have hdisj_xp1 : Disjoint (M x) (M p₁) := Finset.disjoint_of_subset_right hMp1_subA hx_disjA
    have hbound := (indepNbhd_symmDiff_bounds ht5 hIind hx_notI hP1_notI hxp1.ne).1 hxp1
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_xp1, Finset.sdiff_eq_self_of_disjoint hdisj_xp1.symm] at hbound
    have hMx1 : 1 ≤ (M x).card := Finset.card_pos.mpr ⟨b, hbMx⟩
    omega
  -- Now split on `P.length = 3`, `P.length = 4`, or `P.length ≥ 5`!
  by_cases hlen3 : P.length = 3
  · -- `P = [x, p₁, z]`: `|(M z) \ (M p₁)| ≥ 4 - 2 = 2` gives a 6-vertex broom `{b, x, p₁, z, u₁, u₂}`!
    have hP2z : P[2]'(by omega) = z := by rw [← hPlast]; congr 1; omega
    have hp1z : G.Adj p₁ z := hP2z ▸ hP_adj 1 (by omega)
    have hnxz : ¬G.Adj x z := hP0 ▸ hP2z ▸ hPchord 0 2 (by omega) (by omega) (by omega)
    have hsdiff_ge2 : 2 ≤ (M z \ M p₁).card := by
      have := Finset.card_sdiff_add_card_inter (M z) (M p₁)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := M z) (s₂ := M p₁))
      omega
    obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (M z \ M p₁).card)
    obtain ⟨u₂, hu2, hu12⟩ := Finset.exists_mem_ne (by omega : 1 < (M z \ M p₁).card) u₁
    have hu1Mz := (Finset.mem_sdiff.mp hu1).1
    have hu1not := (Finset.mem_sdiff.mp hu1).2
    have hu2Mz := (Finset.mem_sdiff.mp hu2).1
    have hu2not := (Finset.mem_sdiff.mp hu2).2
    have hu1A : u₁ ∈ A := hz_spec.2.2 hu1Mz
    have hu2A : u₂ ∈ A := hz_spec.2.2 hu2Mz
    have hu1I : u₁ ∈ I := hAI hu1A
    have hu2I : u₂ ∈ I := hAI hu2A
    have hne_xz : x ≠ z := fun h => hx_nsub (h ▸ hz_spec.2.2)
    have hne_b1 := (hb_not_tail 1 (by omega) (by omega)).1
    have hne_b2 : z ≠ b := hP2z ▸ (hb_not_tail 2 (by omega) (by omega)).1
    exact no_broom6_of_tree_le_five ht5
      hbx hxp1 hp1z (mem_indepNbhd.mp hu1Mz).2 (mem_indepNbhd.mp hu2Mz).2
      (hb_not_tail 1 (by omega) (by omega)).2
      (hP2z ▸ (hb_not_tail 2 (by omega) (by omega)).2)
      (fun h => hIind hbI hu1I (fun he => hbnotA (he ▸ hu1A)) h)
      (fun h => hIind hbI hu2I (fun he => hbnotA (he ▸ hu2A)) h)
      hnxz
      (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨hu1I, h⟩) hu1A)
      (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨hu2I, h⟩) hu2A)
      (fun h => hu1not (mem_indepNbhd.mpr ⟨hu1I, h⟩))
      (fun h => hu2not (mem_indepNbhd.mpr ⟨hu2I, h⟩))
      (fun h => hIind hu1I hu2I hu12.symm h)
      hne_b1.symm hne_b2.symm (fun h => hbnotA (h ▸ hu1A)) (fun h => hbnotA (h ▸ hu2A))
      hne_xz (fun h => hx_notI (h ▸ hu1I)) (fun h => hx_notI (h ▸ hu2I))
      (fun h => hp1_notI (h ▸ hu1I)) (fun h => hp1_notI (h ▸ hu2I)) hu12.symm
  · by_cases hlen4 : P.length = 4
    · -- `P = [x, p₁, p₂, z]`!
      let p₂ := P[2]'(by omega)
      have hP3z : P[3]'(by omega) = z := by rw [← hPlast]; congr 1; omega
      have hp12 : G.Adj p₁ p₂ := hP_adj 1 (by omega)
      have hp2z : G.Adj p₂ z := hP3z ▸ hP_adj 2 (by omega)
      have hnx2 : ¬G.Adj x p₂ := hP0 ▸ hPchord 0 2 (by omega) (by omega) (by omega)
      have hnxz : ¬G.Adj x z := hP0 ▸ hP3z ▸ hPchord 0 3 (by omega) (by omega) (by omega)
      have hnp1z : ¬G.Adj p₁ z := hP3z ▸ hPchord 1 3 (by omega) (by omega) (by omega)
      have hne_02 : x ≠ p₂ := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hPnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) (hP0.trans h)
        simp at this
      have hne_03 : x ≠ z := fun h => hx_nsub (h ▸ hz_spec.2.2)
      have hne_13 : p₁ ≠ z := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hPnd) (a₁ := ⟨1, by omega⟩) (a₂ := ⟨3, by omega⟩) (h.trans hP3z.symm)
        simp at this
      have hb1 := hb_not_tail 1 (by omega) (by omega)
      have hb2 := hb_not_tail 2 (by omega) (by omega)
      have hb3 : z ≠ b ∧ ¬G.Adj b z := hP3z ▸ hb_not_tail 3 (by omega) (by omega)
      -- Helper: pick `a' ∈ M z \ M p₁` (always exists since `|M z| = 4 > 2 ≥ |M p₁|`)!
      have hex_a' : ∃ a' ∈ M z, a' ∉ M p₁ := by
        have hpos : 0 < (M z \ M p₁).card := by
          have := Finset.card_sdiff_add_card_inter (M z) (M p₁)
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := M z) (s₂ := M p₁))
          omega
        obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
        exact ⟨a', (Finset.mem_sdiff.mp ha').1, (Finset.mem_sdiff.mp ha').2⟩
      by_cases hp2I : p₂ ∈ I
      · -- Subcase `p₂ ∈ I`: `p₂ ∈ A` (since `p₂ ∈ M p₁ ⊆ A`), and any `a' ∈ M z \ M p₁` gives induced `P₆` `(b, x, p₁, p₂, z, a')`!
        obtain ⟨a', ha'Mz, ha'not1⟩ := hex_a'
        have ha'A : a' ∈ A := hz_spec.2.2 ha'Mz
        have ha'I : a' ∈ I := hAI ha'A
        have hp2_in_Mp1 : p₂ ∈ M p₁ := mem_indepNbhd.mpr ⟨hp2I, hp12⟩
        have hp2_ne_a' : p₂ ≠ a' := fun h => ha'not1 (h ▸ hp2_in_Mp1)
        exact no_P6_of_tree_le_five ht5
          hbx hxp1 hp12 hp2z (mem_indepNbhd.mp ha'Mz).2
          hb1.2 hb2.2 hb3.2 (fun h => hIind hbI ha'I (fun he => hbnotA (he ▸ ha'A)) h)
          hnx2 hnxz (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨ha'I, h⟩) ha'A)
          hnp1z (fun h => ha'not1 (mem_indepNbhd.mpr ⟨ha'I, h⟩))
          (fun h => hIind hp2I ha'I hp2_ne_a' h)
          hb1.1.symm hb2.1.symm hb3.1.symm (fun h => hbnotA (h ▸ ha'A))
          hne_02 hne_03 (fun h => hx_notI (h ▸ ha'I))
          hne_13 (fun h => hp1_notI (h ▸ ha'I)) hp2_ne_a'
      · -- Subcase `p₂ ∉ I`: by minimality `M p₂ ⊆ A` and `p₂ ∉ S4A`, so `|(M p₂)| ≤ 3 < 4 = |(M z)|`!
        have hMp2_subA : M p₂ ⊆ A := by
          by_contra hns; exact hPnoS 2 (by omega) (by omega) ⟨hp2I, hns⟩
        have hp2_notS4A : p₂ ∉ S4A := hPnoG 2 (by omega) (by omega)
        have hMp2_le3 : (M p₂).card ≤ 3 := by
          have hle4 := hM_le4 p₂ hp2I
          by_contra hgt3
          have heq4 : (M p₂).card = 4 := by omega
          exact hp2_notS4A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2I, heq4, hMp2_subA⟩)
        have hex_a : ∃ a ∈ M z, a ∉ M p₂ := by
          have hpos : 0 < (M z \ M p₂).card := by
            have := Finset.card_sdiff_add_card_inter (M z) (M p₂)
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := M z) (s₂ := M p₂))
            omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          exact ⟨a, (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
        obtain ⟨a, haMz, hanot2⟩ := hex_a
        have haA : a ∈ A := hz_spec.2.2 haMz
        have haI : a ∈ I := hAI haA
        by_cases ha1 : a ∈ M p₁
        · -- `a ∈ M p₁`: pick `a' ∈ M z \ M p₁`, then `(b, x, p₁, a, z, a')` is an induced `P₆`!
          obtain ⟨a', ha'Mz, ha'not1⟩ := hex_a'
          have ha'A : a' ∈ A := hz_spec.2.2 ha'Mz
          have ha'I : a' ∈ I := hAI ha'A
          have ha_ne_a' : a ≠ a' := fun h => ha'not1 (h ▸ ha1)
          exact no_P6_of_tree_le_five ht5
            hbx hxp1 (mem_indepNbhd.mp ha1).2 (mem_indepNbhd.mp haMz).2.symm (mem_indepNbhd.mp ha'Mz).2
            hb1.2 (fun h => hIind hbI haI (fun he => hbnotA (he ▸ haA)) h) hb3.2
            (fun h => hIind hbI ha'I (fun he => hbnotA (he ▸ ha'A)) h)
            (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨haI, h⟩) haA)
            hnxz (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨ha'I, h⟩) ha'A)
            hnp1z (fun h => ha'not1 (mem_indepNbhd.mpr ⟨ha'I, h⟩))
            (fun h => hIind haI ha'I ha_ne_a' h)
            hb1.1.symm (fun h => hbnotA (h ▸ haA)) hb3.1.symm (fun h => hbnotA (h ▸ ha'A))
            (fun h => hx_notI (h ▸ haI)) hne_03 (fun h => hx_notI (h ▸ ha'I))
            hne_13 (fun h => hp1_notI (h ▸ ha'I)) ha_ne_a'
        · -- `a ∉ M p₁`: `(b, x, p₁, p₂, z, a)` is an induced `P₆`!
          exact no_P6_of_tree_le_five ht5
            hbx hxp1 hp12 hp2z (mem_indepNbhd.mp haMz).2
            hb1.2 hb2.2 hb3.2 (fun h => hIind hbI haI (fun he => hbnotA (he ▸ haA)) h)
            hnx2 hnxz (fun h => Finset.disjoint_left.mp hx_disjA (mem_indepNbhd.mpr ⟨haI, h⟩) haA)
            hnp1z (fun h => ha1 (mem_indepNbhd.mpr ⟨haI, h⟩))
            (fun h => hanot2 (mem_indepNbhd.mpr ⟨haI, h⟩))
            hb1.1.symm hb2.1.symm hb3.1.symm (fun h => hbnotA (h ▸ haA))
            hne_02 hne_03 (fun h => hx_notI (h ▸ haI))
            hne_13 (fun h => hp1_notI (h ▸ haI)) (fun h => hp2I (h ▸ haI))
    · -- `P.length ≥ 5`: `(b, P[0], P[1], P[2], P[3], P[4])` is an induced `P₆`!
      have hP5 : 5 ≤ P.length := by omega
      have hne_ij : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i < j → P[i] ≠ P[j] := by
        intro i j hi hj hij heq
        have := (List.nodup_iff_injective_getElem.mp hPnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        have hval := congrArg Fin.val this; dsimp at hval; omega
      have hb1 := hb_not_tail 1 (by omega) (by omega)
      have hb2 := hb_not_tail 2 (by omega) (by omega)
      have hb3 := hb_not_tail 3 (by omega) (by omega)
      have hb4 := hb_not_tail 4 (by omega) (by omega)
      exact no_P6_of_tree_le_five ht5
        (hP0.symm ▸ hbx) (hP_adj 0 (by omega)) (hP_adj 1 (by omega)) (hP_adj 2 (by omega)) (hP_adj 3 (by omega))
        hb1.2 hb2.2 hb3.2 hb4.2
        (hPchord 0 2 (by omega) (by omega) (by omega))
        (hPchord 0 3 (by omega) (by omega) (by omega))
        (hPchord 0 4 (by omega) (by omega) (by omega))
        (hPchord 1 3 (by omega) (by omega) (by omega))
        (hPchord 1 4 (by omega) (by omega) (by omega))
        (hPchord 2 4 (by omega) (by omega) (by omega))
        hb1.1.symm hb2.1.symm hb3.1.symm hb4.1.symm
        (hne_ij 0 2 (by omega) (by omega) (by omega))
        (hne_ij 0 3 (by omega) (by omega) (by omega))
        (hne_ij 0 4 (by omega) (by omega) (by omega))
        (hne_ij 1 3 (by omega) (by omega) (by omega))
        (hne_ij 1 4 (by omega) (by omega) (by omega))
        (hne_ij 2 4 (by omega) (by omega) (by omega))

/-! ### Section 5: Exact 2-Cluster Cross-Block Theorem (`tree(G) ≤ 5`, `|L| ≥ 3`) -/

/-- **Exact 2-Cluster Cross-Block Theorem (`tree(G) ≤ 5`)**:
Given an independent set `I`, a common core vertex `a₀ ∈ I`, a leaf index set `L ⊆ I.erase a₀`
with `3 ≤ L.card`, and nonempty blocks `B : α → Finset α` (`b ∈ L`) of vertices outside `I`
such that every `x ∈ B b` is adjacent to `a₀` and `b` and non-adjacent to every `b' ∈ L \ {b}`:
there exists a 2-coloring `c : α → Bool` such that for ALL distinct `b₁, b₂ ∈ L` and ALL
`x ∈ B b₁, y ∈ B b₂`, **`G.Adj x y ↔ c x = c y`**. -/
theorem k3_twoCluster_crossBlock
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (a₀ : α) (ha0I : a₀ ∈ I)
    (L : Finset α) (hLsub : L ⊆ I.erase a₀) (hL3 : 3 ≤ L.card)
    (B : α → Finset α)
    (hBne : ∀ b ∈ L, (B b).Nonempty)
    (hB_notI : ∀ b ∈ L, ∀ x ∈ B b, x ∉ I)
    (hB_a0 : ∀ b ∈ L, ∀ x ∈ B b, G.Adj x a₀)
    (hB_leaf : ∀ b ∈ L, ∀ x ∈ B b, G.Adj x b)
    (hB_priv : ∀ b ∈ L, ∀ x ∈ B b, ∀ b' ∈ L, b' ≠ b → ¬G.Adj x b') :
    ∃ c : α → Bool, ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
      ∀ x ∈ B b₁, ∀ y ∈ B b₂, (G.Adj x y ↔ c x = c y) := by
  classical
  have hLI : ∀ b ∈ L, b ∈ I := fun b hb => Finset.mem_of_mem_erase (hLsub hb)
  have hL_nea0 : ∀ b ∈ L, b ≠ a₀ := fun b hb => Finset.ne_of_mem_erase (hLsub hb)
  have hB_disj : ∀ {b₁ b₂ : α}, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → ∀ {x y : α}, x ∈ B b₁ → y ∈ B b₂ → x ≠ y := by
    intro b₁ b₂ hb1 hb2 h12 x y hx hy heq
    subst heq
    exact hB_priv b₁ hb1 x hx b₂ hb2 h12.symm (hB_leaf b₂ hb2 x hy)
  -- Property 1: No cross-block induced `P₃` (`x ~ z ~ y` with `x ∈ B b₁, z ∈ B b₃, y ∈ B b₂` distinct `→ x ~ y`).
  have hnoP3 : ∀ {b₁ b₂ b₃ : α}, b₁ ∈ L → b₂ ∈ L → b₃ ∈ L →
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      ∀ {x y z : α}, x ∈ B b₁ → y ∈ B b₂ → z ∈ B b₃ →
      G.Adj x z → G.Adj z y → G.Adj x y := by
    intro b₁ b₂ b₃ hb1 hb2 hb3 h12 h13 h23 x y z hx hy hz hxz hzy
    by_contra hnxy
    have hxI := hB_notI b₁ hb1 x hx
    have hyI := hB_notI b₂ hb2 y hy
    have hzI := hB_notI b₃ hb3 z hz
    exact no_subdividedClaw6_of_tree_le_five ht5
      (hB_leaf b₃ hb3 z hz) hxz.symm hzy (hB_leaf b₁ hb1 x hx) (hB_leaf b₂ hb2 y hy)
      hnxy
      (fun h => hB_priv b₁ hb1 x hx b₃ hb3 h13.symm h.symm)
      (fun h => hB_priv b₂ hb2 y hy b₃ hb3 h23.symm h.symm)
      (hB_priv b₃ hb3 z hz b₁ hb1 h13)
      (fun h => hIind (hLI b₃ hb3) (hLI b₁ hb1) h13.symm h)
      (hB_priv b₂ hb2 y hy b₁ hb1 h12)
      (hB_priv b₃ hb3 z hz b₂ hb2 h23)
      (fun h => hIind (hLI b₃ hb3) (hLI b₂ hb2) h23.symm h)
      (hB_priv b₁ hb1 x hx b₂ hb2 h12.symm)
      (fun h => hIind (hLI b₁ hb1) (hLI b₂ hb2) h12 h)
      (fun h => hxI (h ▸ hLI b₃ hb3)) (fun h => hyI (h ▸ hLI b₃ hb3)) (hB_disj hb1 hb2 h12 hx hy)
      (fun h => hzI (h.symm ▸ hLI b₁ hb1)) h13.symm (fun h => hyI (h.symm ▸ hLI b₁ hb1))
      (fun h => hzI (h.symm ▸ hLI b₂ hb2)) h23.symm (fun h => hxI (h.symm ▸ hLI b₂ hb2)) h12
  -- Property 2: No cross-block independent triple (`x ∈ B b₁, y ∈ B b₂, z ∈ B b₃` distinct → at least one edge).
  have hnoInd3 : ∀ {b₁ b₂ b₃ : α}, b₁ ∈ L → b₂ ∈ L → b₃ ∈ L →
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      ∀ {x y z : α}, x ∈ B b₁ → y ∈ B b₂ → z ∈ B b₃ →
      G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
    intro b₁ b₂ b₃ hb1 hb2 hb3 h12 h13 h23 x y z hx hy hz
    by_contra hnone; push Not at hnone
    obtain ⟨hnxy, hnxz, hnyz⟩ := hnone
    -- `{a₀, x, y, z}` is an induced `K_{1,3}`, and attaching `b₁` to `x` and `b₂` to `y` gives a 6-vertex tree!
    -- Specifically, `{a₀, z, x, b₁, y, b₂}` is an induced 6-vertex subdivided claw (center `a₀`, leaf `z`, arms `x-b₁`, `y-b₂`)!
    have hxI := hB_notI b₁ hb1 x hx
    have hyI := hB_notI b₂ hb2 y hy
    have hzI := hB_notI b₃ hb3 z hz
    exact no_subdividedClaw6_of_tree_le_five ht5
      (hB_a0 b₃ hb3 z hz).symm (hB_a0 b₁ hb1 x hx).symm (hB_a0 b₂ hb2 y hy).symm
      (hB_leaf b₁ hb1 x hx) (hB_leaf b₂ hb2 y hy)
      hnxy (fun h => hnxz h.symm) (fun h => hnyz h.symm)
      (fun h => hIind ha0I (hLI b₁ hb1) (hL_nea0 b₁ hb1).symm h)
      (hB_priv b₃ hb3 z hz b₁ hb1 h13)
      (hB_priv b₂ hb2 y hy b₁ hb1 h12)
      (fun h => hIind ha0I (hLI b₂ hb2) (hL_nea0 b₂ hb2).symm h)
      (hB_priv b₃ hb3 z hz b₂ hb2 h23)
      (hB_priv b₁ hb1 x hx b₂ hb2 h12.symm)
      (fun h => hIind (hLI b₁ hb1) (hLI b₂ hb2) h12 h)
      (hB_disj hb3 hb1 h13.symm hz hx) (hB_disj hb3 hb2 h23.symm hz hy) (hB_disj hb1 hb2 h12 hx hy)
      (hL_nea0 b₁ hb1).symm (fun h => hzI (h.symm ▸ hLI b₁ hb1)) (fun h => hyI (h.symm ▸ hLI b₁ hb1))
      (hL_nea0 b₂ hb2).symm (fun h => hzI (h.symm ▸ hLI b₂ hb2)) (fun h => hxI (h.symm ▸ hLI b₂ hb2)) h12
  -- Property 3: No mixed-attachment third block (`x ∈ B b₁, y ∈ B b₂`, `x ≁ y`, `z₁, z₂ ∈ B b₃`:
  -- cannot have `z₁ ~ x ∧ z₁ ≁ y` AND `z₂ ~ y ∧ z₂ ≁ x`).
  have hnoMixed : ∀ {b₁ b₂ b₃ : α}, b₁ ∈ L → b₂ ∈ L → b₃ ∈ L →
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      ∀ {x y z₁ z₂ : α}, x ∈ B b₁ → y ∈ B b₂ → z₁ ∈ B b₃ → z₂ ∈ B b₃ →
      ¬G.Adj x y → G.Adj z₁ x → ¬G.Adj z₁ y → G.Adj z₂ y → ¬G.Adj z₂ x → False := by
    intro b₁ b₂ b₃ hb1 hb2 hb3 h12 h13 h23 x y z₁ z₂ hx hy hz1 hz2 hnxy hz1x hnz1y hz2y hnz2x
    have hxI := hB_notI b₁ hb1 x hx
    have hyI := hB_notI b₂ hb2 y hy
    have hz1I := hB_notI b₃ hb3 z₁ hz1
    have hz2I := hB_notI b₃ hb3 z₂ hz2
    have hz12_ne : z₁ ≠ z₂ := fun h => hnz2x (h ▸ hz1x)
    by_cases hz12 : G.Adj z₁ z₂
    · -- `(b₁, x, z₁, z₂, y, b₂)` is an induced `P₆`!
      exact no_P6_of_tree_le_five ht5
        (hB_leaf b₁ hb1 x hx).symm hz1x.symm hz12 hz2y (hB_leaf b₂ hb2 y hy)
        (fun h => hB_priv b₃ hb3 z₁ hz1 b₁ hb1 h13 h.symm)
        (fun h => hB_priv b₃ hb3 z₂ hz2 b₁ hb1 h13 h.symm)
        (fun h => hB_priv b₂ hb2 y hy b₁ hb1 h12 h.symm)
        (fun h => hIind (hLI b₁ hb1) (hLI b₂ hb2) h12 h)
        (fun h => hnz2x h.symm) hnxy (hB_priv b₁ hb1 x hx b₂ hb2 h12.symm)
        hnz1y (hB_priv b₃ hb3 z₁ hz1 b₂ hb2 h23) (hB_priv b₃ hb3 z₂ hz2 b₂ hb2 h23)
        (fun h => hz1I (h ▸ hLI b₁ hb1)) (fun h => hz2I (h ▸ hLI b₁ hb1))
        (fun h => hyI (h ▸ hLI b₁ hb1)) h12
        (hB_disj hb1 hb3 h13 hx hz2) (hB_disj hb1 hb2 h12 hx hy) (fun h => hxI (h.symm ▸ hLI b₂ hb2))
        (hB_disj hb3 hb2 h23.symm hz1 hy) (fun h => hz1I (h.symm ▸ hLI b₂ hb2)) (fun h => hz2I (h.symm ▸ hLI b₂ hb2))
    · -- `(b₁, x, z₁, b₃, z₂, y)` is an induced `P₆`!
      exact no_P6_of_tree_le_five ht5
        (hB_leaf b₁ hb1 x hx).symm hz1x.symm (hB_leaf b₃ hb3 z₁ hz1)
        (hB_leaf b₃ hb3 z₂ hz2).symm hz2y
        (fun h => hB_priv b₃ hb3 z₁ hz1 b₁ hb1 h13 h.symm)
        (fun h => hIind (hLI b₁ hb1) (hLI b₃ hb3) h13 h)
        (fun h => hB_priv b₃ hb3 z₂ hz2 b₁ hb1 h13 h.symm)
        (fun h => hB_priv b₂ hb2 y hy b₁ hb1 h12 h.symm)
        (hB_priv b₁ hb1 x hx b₃ hb3 h13.symm) (fun h => hnz2x h.symm) hnxy
        hz12 hnz1y (fun h => hB_priv b₂ hb2 y hy b₃ hb3 h23.symm h.symm)
        (fun h => hz1I (h ▸ hLI b₁ hb1)) h13 (fun h => hz2I (h ▸ hLI b₁ hb1))
        (fun h => hyI (h ▸ hLI b₁ hb1))
        (fun h => hxI (h.symm ▸ hLI b₃ hb3)) (hB_disj hb1 hb3 h13 hx hz2) (hB_disj hb1 hb2 h12 hx hy)
        hz12_ne (hB_disj hb3 hb2 h23.symm hz1 hy) (fun h => hyI (h ▸ hLI b₃ hb3))
  -- Case split: either ALL cross-block pairs are adjacent (1 cluster!), or there exists a non-edge `(x₀, y₀)`!
  by_cases hall : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → ∀ x ∈ B b₁, ∀ y ∈ B b₂, G.Adj x y
  · exact ⟨fun _ => true, fun b₁ hb1 b₂ hb2 h12 x hx y hy => by simp [hall b₁ hb1 b₂ hb2 h12 x hx y hy]⟩
  push Not at hall
  obtain ⟨b₁, hb1, b₂, hb2, h12, x₀, hx0, y₀, hy0, hnx0y0⟩ := hall
  -- Pick a third block `b₃ ∈ L \ {b₁, b₂}` and a witness `z₀ ∈ B b₃`!
  obtain ⟨b₃, hb3, h31, h32⟩ : ∃ b₃ ∈ L, b₃ ≠ b₁ ∧ b₃ ≠ b₂ := by
    have hpos : 0 < ((L.erase b₁).erase b₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb2⟩),
        Finset.card_erase_of_mem hb1]; omega
    obtain ⟨b₃, hb3⟩ := Finset.card_pos.mp hpos
    exact ⟨b₃, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb3),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb3), Finset.ne_of_mem_erase hb3⟩
  obtain ⟨z₀, hz0⟩ := hBne b₃ hb3
  -- Helper: given non-adjacent `p ∈ B bp, q ∈ B bq` (`bp ≠ bq`) and `r ∈ B br` (`br ∉ {bp, bq}`) with `r ~ p ∧ r ≁ q`,
  -- define `c v := if v ∈ B bp then true else decide (G.Adj v p)`!
  have hbuild : ∀ {bp bq br : α}, bp ∈ L → bq ∈ L → br ∈ L →
      bp ≠ bq → bp ≠ br → bq ≠ br →
      ∀ {p q r : α}, p ∈ B bp → q ∈ B bq → r ∈ B br →
      ¬G.Adj p q → G.Adj r p → ¬G.Adj r q →
      ∃ c : α → Bool, ∀ ba ∈ L, ∀ bb ∈ L, ba ≠ bb → ∀ u ∈ B ba, ∀ v ∈ B bb, (G.Adj u v ↔ c u = c v) := by
    intro bp bq br hbp hbq hbr hpq hpr hqr p q r hp hq hr hnpq hrp hnrq
    -- Key facts on blocks relative to `(p, q, r)`:
    -- (A) Every `u ∈ B bp` satisfies `u ~ r ∧ u ≁ q`!
    have hBp_spec : ∀ u ∈ B bp, G.Adj u r ∧ ¬G.Adj u q := by
      intro u hu
      have h1 : G.Adj u r ∨ G.Adj u q := by
        rcases hnoInd3 hbp hbq hbr hpq hpr hqr hu hq hr with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact (hnrq h.symm).elim
      have hnot_both : ¬(G.Adj u r ∧ G.Adj u q) := fun ⟨hur, huq⟩ =>
        hnrq (hnoP3 hbr hbq hbp hqr.symm hpr.symm hpq.symm hr hq hu hur.symm huq)
      by_cases huq : G.Adj u q
      · have hnur : ¬G.Adj u r := fun hur => hnot_both ⟨hur, huq⟩
        exact (hnoMixed hbr hbq hbp hqr.symm hpr.symm hpq.symm hr hq hp hu hnrq hrp.symm hnpq huq hnur).elim
      · rcases h1 with hur | huq'
        · exact ⟨hur, huq⟩
        · exact (huq huq').elim
    -- (B) Every `v ∈ B bq` satisfies `v ~ p ↔ v ~ r`!
    have hBq_spec : ∀ v ∈ B bq, G.Adj v p ↔ G.Adj v r := by
      intro v hv
      constructor
      · intro hvp; exact hnoP3 hbq hbr hbp hqr hpq.symm hpr.symm hv hr hp hvp hrp.symm
      · intro hvr; exact hnoP3 hbq hbp hbr hpq.symm hqr hpr hv hp hr hvr hrp
    -- (C) Every `w ∈ B b` (`b ∉ {bp, bq}`) satisfies `(w ~ p ∧ w ≁ q) ∨ (w ~ q ∧ w ≁ p)`!
    have hBo_spec : ∀ b ∈ L, b ≠ bp → b ≠ bq → ∀ w ∈ B b,
        (G.Adj w p ∧ ¬G.Adj w q) ∨ (G.Adj w q ∧ ¬G.Adj w p) := by
      intro b hb hbp' hbq' w hw
      have hor : G.Adj w p ∨ G.Adj w q := by
        rcases hnoInd3 hb hbp hbq hbp' hbq' hpq hw hp hq with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hnpq h).elim
      have hnot_both : ¬(G.Adj w p ∧ G.Adj w q) := fun ⟨hwp, hwq⟩ =>
        hnpq (hnoP3 hbp hbq hb hpq hbp'.symm hbq'.symm hp hq hw hwp.symm hwq)
      by_cases hwp : G.Adj w p
      · exact Or.inl ⟨hwp, fun hwq => hnot_both ⟨hwp, hwq⟩⟩
      · rcases hor with hwp' | hwq
        · exact (hwp hwp').elim
        · exact Or.inr ⟨hwq, hwp⟩
    -- Define `c v := if v ∈ B bp then true else decide (G.Adj v p)`!
    let c (v : α) : Bool := if v ∈ B bp then true else decide (G.Adj v p)
    refine ⟨c, ?_⟩
    -- Helper proving `G.Adj u v ↔ c u = c v` cleanly via symmetry on `(ba, bb)`!
    have hcheck : ∀ ba ∈ L, ∀ bb ∈ L, ba ≠ bb → ∀ u ∈ B ba, ∀ v ∈ B bb, G.Adj u v ↔ c u = c v := by
      intro ba hba bb hbb hab u hu v hv
      have hu_not_bp : ba ≠ bp → u ∉ B bp := fun h hu' => hB_disj hba hbp h hu hu' rfl
      have hv_not_bp : bb ≠ bp → v ∉ B bp := fun h hv' => hB_disj hbb hbp h hv hv' rfl
      by_cases habp : ba = bp
      · subst habp
        have hcu : c u = true := by simp [c, hu]
        have hcv : c v = decide (G.Adj v p) := by simp [c, hv_not_bp hab.symm]
        rw [hcu, hcv, eq_comm, decide_eq_true_eq]
        obtain ⟨hur, hnuq⟩ := hBp_spec u hu
        by_cases hbbq : bb = bq
        · subst hbbq
          constructor
          · intro huv
            have hvr : G.Adj v r := hnoP3 hbq hbr hbp hqr hpq.symm hpr.symm hv hr hu huv.symm hur
            exact (hBq_spec v hv).mpr hvr
          · intro hvp
            have hvr : G.Adj v r := (hBq_spec v hv).mp hvp
            exact hnoP3 hbp hbq hbr hpq hpr hqr hu hv hr hur hvr.symm
        · rcases hBo_spec bb hbb hab.symm hbbq v hv with ⟨hvp, hnvq⟩ | ⟨hvq, hnvp⟩
          · refine ⟨fun _ => hvp, fun _ => ?_⟩
            rcases hnoInd3 hbp hbq hbb hpq hab (Ne.symm hbbq) hu hq hv with h | h | h
            · exact (hnuq h).elim
            · exact h
            · exact (hnvq h.symm).elim
          · refine ⟨fun huv => ?_, fun hvp => (hnvp hvp).elim⟩
            exact (hnuq (hnoP3 hbp hbq hbb hpq hab (Ne.symm hbbq) hu hq hv huv hvq)).elim
      · by_cases hbbp : bb = bp
        · subst hbbp
          have hcv : c v = true := by simp [c, hv]
          have hcu : c u = decide (G.Adj u p) := by simp [c, hu_not_bp habp]
          rw [hcu, hcv, decide_eq_true_eq]
          obtain ⟨hvr, hnvq⟩ := hBp_spec v hv
          by_cases habq : ba = bq
          · subst habq
            constructor
            · intro huv
              have hur : G.Adj u r := hnoP3 hbq hbr hbp hqr hpq.symm hpr.symm hu hr hv huv hvr
              exact (hBq_spec u hu).mpr hur
            · intro hup
              have hur : G.Adj u r := (hBq_spec u hu).mp hup
              exact (hnoP3 hbp hbq hbr hpq hpr hqr hv hu hr hvr hur.symm).symm
          · rcases hBo_spec ba hba habp habq u hu with ⟨hup, hnuq⟩ | ⟨huq, hnup⟩
            · refine ⟨fun _ => hup, fun _ => ?_⟩
              rcases hnoInd3 hbp hbq hba hpq hab.symm (Ne.symm habq) hv hq hu with h | h | h
              · exact (hnvq h).elim
              · exact h.symm
              · exact (hnuq h.symm).elim
            · refine ⟨fun huv => ?_, fun hup => (hnup hup).elim⟩
              exact (hnvq (hnoP3 hbp hbq hba hpq hab.symm (Ne.symm habq) hv hq hu huv.symm huq)).elim
        · -- Neither `ba` nor `bb` is `bp`! So `c u = decide (u ~ p)` and `c v = decide (v ~ p)`!
          have hcu : c u = decide (G.Adj u p) := by simp [c, hu_not_bp habp]
          have hcv : c v = decide (G.Adj v p) := by simp [c, hv_not_bp hbbp]
          rw [hcu, hcv]
          by_cases hup : G.Adj u p <;> by_cases hvp : G.Adj v p
          · simp only [hup, hvp, decide_true, iff_true]
            exact hnoP3 hba hbb hbp hab habp hbbp hu hv hp hup hvp.symm
          · simp only [hup, hvp, decide_true, decide_false, Bool.true_eq_false, iff_false]
            intro huv
            exact hvp (hnoP3 hbb hbp hba hbbp hab.symm (Ne.symm habp) hv hp hu huv.symm hup)
          · simp only [hup, hvp, decide_false, decide_true, Bool.false_eq_true, iff_false]
            intro huv
            exact hup (hnoP3 hba hbp hbb habp hab (Ne.symm hbbp) hu hp hv huv hvp)
          · simp only [hup, hvp, decide_false, iff_true]
            rcases hnoInd3 hbp hba hbb (Ne.symm habp) (Ne.symm hbbp) hab hp hu hv with h | h | h
            · exact (hup h.symm).elim
            · exact (hvp h.symm).elim
            · exact h
    exact hcheck
  -- Determine whether `z₀` sees `x₀` or `y₀` and invoke `hbuild`!
  have hz0_or : G.Adj z₀ x₀ ∨ G.Adj z₀ y₀ := by
    rcases hnoInd3 hb3 hb1 hb2 h31 h32 h12 hz0 hx0 hy0 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hnx0y0 h).elim
  have hz0_not_both : ¬(G.Adj z₀ x₀ ∧ G.Adj z₀ y₀) := fun ⟨h1, h2⟩ =>
    hnx0y0 (hnoP3 hb1 hb2 hb3 h12 h31.symm h32.symm hx0 hy0 hz0 h1.symm h2)
  by_cases hz0x : G.Adj z₀ x₀
  · exact hbuild hb1 hb2 hb3 h12 h31.symm h32.symm hx0 hy0 hz0 hnx0y0 hz0x (fun h => hz0_not_both ⟨hz0x, h⟩)
  · rcases hz0_or with h | hz0y
    · exact (hz0x h).elim
    · exact hbuild hb2 hb1 hb3 h12.symm h32.symm h31.symm hy0 hx0 hz0 (fun h => hnx0y0 h.symm) hz0y hz0x

/-! ### Section 6: Branch C2 4-Core Collapse Theorem (`tree(G) ≤ 5`, `|A| = 4`, `|F₃(A)| ≥ 3`) -/

/-- **Branch C2 4-Core Collapse Theorem (`tree(G) ≤ 5`)**:
Suppose `G` has `largestInducedTreeSize G ≤ 5`, `I` is an independent set, `A ⊆ I` has `|A| = 4`,
and at least **3** distinct 3-subsets of `A` occur as `N(z) ∩ I` for vertices `z ∉ I`.
Then ANY two `S₂`-vertices `x, y ∉ I` bridging `A` to `I \ A` (i.e. `M(x) = {aₓ, bₓ}` and
`M(y) = {aᵧ, bᵧ}` with `aₓ, aᵧ ∈ A` and `bₓ, bᵧ ∈ I \ A`) MUST attach to the **same unique
vertex `aₓ = aᵧ ∈ A`**. -/
theorem k3_fourCore_collapse
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (A : Finset α) (hAI : A ⊆ I) (hA4 : A.card = 4)
    (hF3 : 3 ≤ ((Finset.univ.filter (fun z => z ∉ I ∧ (indepNbhd G I z).card = 3 ∧ indepNbhd G I z ⊆ A)).image
      (indepNbhd G I)).card)
    {x y aₓ aᵧ bₓ bᵧ : α}
    (hx : x ∉ I) (hy : y ∉ I)
    (haxA : aₓ ∈ A) (hayA : aᵧ ∈ A)
    (hbxI : bₓ ∈ I) (hbxA : bₓ ∉ A)
    (hbyI : bᵧ ∈ I) (hbyA : bᵧ ∉ A)
    (hMx : indepNbhd G I x = {aₓ, bₓ})
    (hMy : indepNbhd G I y = {aᵧ, bᵧ}) :
    aₓ = aᵧ := by
  classical
  let M (v : α) : Finset α := indepNbhd G I v
  let S3A : Finset α := Finset.univ.filter (fun z => z ∉ I ∧ (M z).card = 3 ∧ M z ⊆ A)
  change 3 ≤ (S3A.image M).card at hF3
  change M x = {aₓ, bₓ} at hMx
  change M y = {aᵧ, bᵧ} at hMy
  by_contra hne_a
  have habx : aₓ ≠ bₓ := fun h => hbxA (h ▸ haxA)
  have haby : aᵧ ≠ bᵧ := fun h => hbyA (h ▸ hayA)
  have hMx2 : (M x).card = 2 := by rw [hMx]; simp [habx]
  have hMy2 : (M y).card = 2 := by rw [hMy]; simp [haby]
  -- Every `F ∈ S3A.image M` is `A.erase c` for a unique `c ∈ A`.
  have hS3_erase : ∀ z ∈ S3A, ∃ c ∈ A, M z = A.erase c := by
    intro z hz
    have hzs := (Finset.mem_filter.mp hz).2
    have hs1 : (A \ M z).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hzs.2.2; omega
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hs1
    have hcs : c ∈ A \ M z := hc_eq.symm ▸ Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_sdiff.mp hcs).1, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hcs).2 (h ▸ hw), hzs.2.2 hw⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hcs).1, hA4, hzs.2.1]
  -- Since `|S3A.image M| ≥ 3`, there exists `z₁ ∈ S3A` missing one of `aₓ, aᵧ` (and hence containing the other!).
  have hmiss : ∃ z ∈ S3A, (aₓ ∉ M z ∧ aᵧ ∈ M z) ∨ (aᵧ ∉ M z ∧ aₓ ∈ M z) := by
    by_contra hnot; push Not at hnot
    have hsub : S3A.image M ⊆ ((A.erase aₓ).erase aᵧ).image (fun c => A.erase c) := by
      intro F hF
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨c, hcA, hMz⟩ := hS3_erase z hz
      have hc1 : c ≠ aₓ := by
        intro h
        have hax_out : aₓ ∉ M z := by rw [hMz, h]; simp
        have hay_in : aᵧ ∈ M z := by rw [hMz, h]; exact Finset.mem_erase.mpr ⟨Ne.symm hne_a, hayA⟩
        exact (hnot z hz).1 hax_out hay_in
      have hc2 : c ≠ aᵧ := by
        intro h
        have hay_out : aᵧ ∉ M z := by rw [hMz, h]; simp
        have hax_in : aₓ ∈ M z := by rw [hMz, h]; exact Finset.mem_erase.mpr ⟨hne_a, haxA⟩
        exact (hnot z hz).2 hay_out hax_in
      exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc2, Finset.mem_erase.mpr ⟨hc1, hcA⟩⟩, hMz.symm⟩
    have hle := Finset.card_le_card hsub
    have himg := Finset.card_image_le (s := (A.erase aₓ).erase aᵧ) (f := fun c => A.erase c)
    have hc2 : ((A.erase aₓ).erase aᵧ).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne_a, hayA⟩),
        Finset.card_erase_of_mem haxA, hA4]
    omega
  -- Also there exists `z₃ ∈ S3A` containing BOTH `aₓ` and `aᵧ` (since at most 2 sets in `S3A.image M` miss `aₓ` or `aᵧ`!).
  have hboth : ∃ z ∈ S3A, aₓ ∈ M z ∧ aᵧ ∈ M z := by
    by_contra hnot; push Not at hnot
    have hsub : S3A.image M ⊆ {A.erase aₓ, A.erase aᵧ} := by
      intro F hF
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨c, hcA, hMz⟩ := hS3_erase z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hc1 : c = aₓ
      · exact Or.inl (hc1 ▸ hMz)
      · by_cases hc2 : c = aᵧ
        · exact Or.inr (hc2 ▸ hMz)
        · exfalso
          exact hnot z hz (by rw [hMz]; exact Finset.mem_erase.mpr ⟨Ne.symm hc1, haxA⟩)
            (by rw [hMz]; exact Finset.mem_erase.mpr ⟨Ne.symm hc2, hayA⟩)
    have hle := Finset.card_le_card hsub
    have h2 : ({A.erase aₓ, A.erase aᵧ} : Finset (Finset α)).card ≤ 2 := Finset.card_le_two
    omega
  -- Helper: any `v ∉ I` with `M v = {a, b}` (`a ∈ A, b ∈ I \ A`) and `z ∈ S3A`:
  -- if `a ∉ M z` then `¬G.Adj v z`; if `a ∈ M z` then `G.Adj v z`.
  have hbridge_adj : ∀ {v a b z : α}, v ∉ I → a ∈ A → b ∈ I → b ∉ A → M v = {a, b} → z ∈ S3A →
      (a ∉ M z → ¬G.Adj v z) ∧ (a ∈ M z → G.Adj v z) := by
    intro v a b z hv haA hbI hbnotA hMv hz
    have hzs := (Finset.mem_filter.mp hz).2
    have hne_vz : v ≠ z := fun h => hbnotA (hzs.2.2 (h ▸ hMv.symm ▸ by simp))
    have hab : a ≠ b := fun h => hbnotA (h ▸ haA)
    have hMv2 : (M v).card = 2 := by rw [hMv]; simp [hab]
    have ⟨hadj_b, hnonadj_b⟩ := indepNbhd_symmDiff_bounds ht5 hIind hv hzs.1 hne_vz
    constructor
    · intro hanot hvz
      have hdisj : Disjoint (M v) (M z) := by
        rw [Finset.disjoint_left, hMv]
        intro w hw hwz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hanot hwz
        · exact hbnotA (hzs.2.2 hwz)
      have h3 : (M v \ M z).card + (M z \ M v).card ≤ 3 := hadj_b hvz
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm] at h3
      omega
    · intro hain
      by_contra hnvz
      have hinter : (M v ∩ M z).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨hMv.symm ▸ by simp, hain⟩⟩
      have h2 : (M v \ M z).card + (M z \ M v).card ≤ 2 := hnonadj_b hnvz hinter
      have hinter_eq : M v ∩ M z = {a} := by
        ext w; simp only [Finset.mem_inter, hMv, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hwz⟩
          · rfl
          · exact (hbnotA (hzs.2.2 hwz)).elim
        · rintro rfl; exact ⟨Or.inl rfl, hain⟩
      have h1 := Finset.card_sdiff_add_card_inter (M v) (M z)
      have h2' := Finset.card_sdiff_add_card_inter (M z) (M v)
      have hcomm : (M z ∩ M v).card = (M v ∩ M z).card := congrArg Finset.card (Finset.inter_comm _ _)
      rw [hinter_eq, Finset.card_singleton] at h1 hcomm
      omega
  -- Symmetric killing lemma when `z₁ ∈ S3A` misses `a₁` and contains `a₂` (`a₁ ≠ a₂`), and `z₃ ∈ S3A` contains both:
  have hkill : ∀ {u v a₁ a₂ b₁ b₂ z₁ z₃ : α},
      u ∉ I → v ∉ I → a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
      b₁ ∈ I → b₁ ∉ A → b₂ ∈ I → b₂ ∉ A →
      M u = {a₁, b₁} → M v = {a₂, b₂} →
      z₁ ∈ S3A → a₁ ∉ M z₁ → a₂ ∈ M z₁ →
      z₃ ∈ S3A → a₁ ∈ M z₃ → a₂ ∈ M z₃ → False := by
    intro u v a₁ a₂ b₁ b₂ z₁ z₃ hu hv ha1A ha2A h12 hb1I hb1A hb2I hb2A hMu hMv hz1 ha1not ha2in hz3 ha1_3 ha2_3
    have hz1s := (Finset.mem_filter.mp hz1).2
    have hnu_z1 : ¬G.Adj u z₁ := (hbridge_adj hu ha1A hb1I hb1A hMu hz1).1 ha1not
    have hv_z1 : G.Adj v z₁ := (hbridge_adj hv ha2A hb2I hb2A hMv hz1).2 ha2in
    have hu_a1 : G.Adj u a₁ := (mem_indepNbhd.mp (hMu.symm ▸ by simp : a₁ ∈ M u)).2
    have hu_b1 : G.Adj u b₁ := (mem_indepNbhd.mp (hMu.symm ▸ by simp : b₁ ∈ M u)).2
    have hv_a2 : G.Adj v a₂ := (mem_indepNbhd.mp (hMv.symm ▸ by simp : a₂ ∈ M v)).2
    have hv_b2 : G.Adj v b₂ := (mem_indepNbhd.mp (hMv.symm ▸ by simp : b₂ ∈ M v)).2
    have hu_not : ∀ w ∈ I, w ≠ a₁ → w ≠ b₁ → ¬G.Adj u w := fun w hwI hw1 hw2 hadj => by
      have : w ∈ M u := mem_indepNbhd.mpr ⟨hwI, hadj⟩
      rw [hMu] at this; simp [hw1, hw2] at this
    have hv_not : ∀ w ∈ I, w ≠ a₂ → w ≠ b₂ → ¬G.Adj v w := fun w hwI hw1 hw2 hadj => by
      have : w ∈ M v := mem_indepNbhd.mpr ⟨hwI, hadj⟩
      rw [hMv] at this; simp [hw1, hw2] at this
    have hne_uv : u ≠ v := fun h => h12 (by
      have : a₁ ∈ M v := h ▸ hMu.symm ▸ by simp
      rw [hMv] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact h'
      · exact (hb2A (h' ▸ ha1A)).elim)
    by_cases hbeq : b₁ = b₂
    · subst hbeq
      -- Pick two distinct elements `u₁, u₂ ∈ (M z₁).erase a₂` (`|M z₁| = 3`, so `|(M z₁).erase a₂| = 2`)!
      have hcard_er : ((M z₁).erase a₂).card = 2 := by rw [Finset.card_erase_of_mem ha2in, hz1s.2.1]
      obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < ((M z₁).erase a₂).card)
      obtain ⟨u₂, hu2, hu12⟩ := Finset.exists_mem_ne (by omega : 1 < ((M z₁).erase a₂).card) u₁
      have hu1Mz := Finset.mem_of_mem_erase hu1
      have hu1_ne2 := Finset.ne_of_mem_erase hu1
      have hu2Mz := Finset.mem_of_mem_erase hu2
      have hu2_ne2 := Finset.ne_of_mem_erase hu2
      have hu1A : u₁ ∈ A := hz1s.2.2 hu1Mz
      have hu2A : u₂ ∈ A := hz1s.2.2 hu2Mz
      have hu1I : u₁ ∈ I := hAI hu1A
      have hu2I : u₂ ∈ I := hAI hu2A
      have hu1_ne1 : u₁ ≠ a₁ := fun h => ha1not (h ▸ hu1Mz)
      have hu2_ne1 : u₂ ≠ a₁ := fun h => ha1not (h ▸ hu2Mz)
      have hu1_neb : u₁ ≠ b₁ := fun h => hb1A (h ▸ hu1A)
      have hu2_neb : u₂ ≠ b₁ := fun h => hb1A (h ▸ hu2A)
      by_cases huv : G.Adj u v
      · -- 6-vertex broom `{a₁, u, v, z₁, u₁, u₂}`!
        exact no_broom6_of_tree_le_five ht5
          hu_a1.symm huv hv_z1 (mem_indepNbhd.mp hu1Mz).2 (mem_indepNbhd.mp hu2Mz).2
          (fun h => hv_not a₁ (hAI ha1A) h12 (fun he => hb1A (he ▸ ha1A)) h.symm)
          (fun h => ha1not (mem_indepNbhd.mpr ⟨hAI ha1A, h.symm⟩))
          (fun h => hIind (hAI ha1A) hu1I hu1_ne1.symm h)
          (fun h => hIind (hAI ha1A) hu2I hu2_ne1.symm h)
          hnu_z1
          (hu_not u₁ hu1I hu1_ne1 hu1_neb)
          (hu_not u₂ hu2I hu2_ne1 hu2_neb)
          (hv_not u₁ hu1I hu1_ne2 hu1_neb)
          (hv_not u₂ hu2I hu2_ne2 hu2_neb)
          (fun h => hIind hu1I hu2I hu12.symm h)
          (fun h => hv (h ▸ hAI ha1A)) (fun h => hz1s.1 (h ▸ hAI ha1A))
          hu1_ne1.symm hu2_ne1.symm
          (fun h => ha1not (h ▸ hMu.symm ▸ by simp))
          (fun h => hu (h ▸ hu1I)) (fun h => hu (h ▸ hu2I))
          (fun h => hv (h ▸ hu1I)) (fun h => hv (h ▸ hu2I)) hu12.symm
      · -- Induced `P₆` `(a₁, u, b₁, v, z₁, u₁)`!
        exact no_P6_of_tree_le_five ht5
          hu_a1.symm hu_b1 hv_b2.symm hv_z1 (mem_indepNbhd.mp hu1Mz).2
          (fun h => hIind (hAI ha1A) hb1I (fun he => hb1A (he ▸ ha1A)) h)
          (fun h => hv_not a₁ (hAI ha1A) h12 (fun he => hb1A (he ▸ ha1A)) h.symm)
          (fun h => ha1not (mem_indepNbhd.mpr ⟨hAI ha1A, h.symm⟩))
          (fun h => hIind (hAI ha1A) hu1I hu1_ne1.symm h)
          huv hnu_z1 (hu_not u₁ hu1I hu1_ne1 hu1_neb)
          (fun h => hb1A (hz1s.2.2 (mem_indepNbhd.mpr ⟨hb1I, h.symm⟩)))
          (fun h => hIind hb1I hu1I hu1_neb.symm h)
          (hv_not u₁ hu1I hu1_ne2 hu1_neb)
          (fun h => hb1A (h ▸ ha1A)) (fun h => hv (h ▸ hAI ha1A))
          (fun h => hz1s.1 (h ▸ hAI ha1A)) hu1_ne1.symm
          hne_uv (fun h => ha1not (h ▸ hMu.symm ▸ by simp)) (fun h => hu (h ▸ hu1I))
          (fun h => hz1s.1 (h ▸ hb1I)) hu1_neb.symm (fun h => hv (h ▸ hu1I))
    · -- `b₁ ≠ b₂`: `Disjoint (M u) (M v)` forces `¬G.Adj u v`; pick `z₃ ∈ S3A` seeing BOTH `a₁, a₂`!
      have hdisj_uv : Disjoint (M u) (M v) := by
        rw [Finset.disjoint_left, hMu, hMv]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h' | h'
        · exact h12 h'
        · exact hb2A (h' ▸ ha1A)
        · exact hb1A (h' ▸ ha2A)
        · exact hbeq h'
      have hnuv : ¬G.Adj u v := by
        intro huv
        have h3 := (indepNbhd_symmDiff_bounds ht5 hIind hu hv hne_uv).1 huv
        change (M u \ M v).card + (M v \ M u).card ≤ 3 at h3
        rw [Finset.sdiff_eq_self_of_disjoint hdisj_uv, Finset.sdiff_eq_self_of_disjoint hdisj_uv.symm] at h3
        have hne1b1 : a₁ ≠ b₁ := fun h => hb1A (h ▸ ha1A)
        have hne2b2 : a₂ ≠ b₂ := fun h => hb2A (h ▸ ha2A)
        have hMu2 : (M u).card = 2 := by rw [hMu]; simp [hne1b1]
        have hMv2 : (M v).card = 2 := by rw [hMv]; simp [hne2b2]
        omega
      -- Use `z₃ ∈ S3A` seeing both `a₁, a₂` and pick `c ∈ M z₃ \ {a₁, a₂}` for a 6-vertex subdivided claw `{z₃, c, u, b₁, v, b₂}`!
      have hz3s := (Finset.mem_filter.mp hz3).2
      have huz3 : G.Adj u z₃ := (hbridge_adj hu ha1A hb1I hb1A hMu hz3).2 ha1_3
      have hvz3 : G.Adj v z₃ := (hbridge_adj hv ha2A hb2I hb2A hMv hz3).2 ha2_3
      have hcard_er3 : (((M z₃).erase a₁).erase a₂).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, ha2_3⟩),
          Finset.card_erase_of_mem ha1_3, hz3s.2.1]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (((M z₃).erase a₁).erase a₂).card)
      have hc_ne2 := Finset.ne_of_mem_erase hc
      have hc_ne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcMz3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcA : c ∈ A := hz3s.2.2 hcMz3
      have hcI : c ∈ I := hAI hcA
      have hc_neb1 : c ≠ b₁ := fun h => hb1A (h ▸ hcA)
      have hc_neb2 : c ≠ b₂ := fun h => hb2A (h ▸ hcA)
      exact no_subdividedClaw6_of_tree_le_five ht5
        (mem_indepNbhd.mp hcMz3).2 huz3.symm hvz3.symm hu_b1 hv_b2
        hnuv
        (fun h => hu_not c hcI hc_ne1 hc_neb1 h.symm)
        (fun h => hv_not c hcI hc_ne2 hc_neb2 h.symm)
        (fun h => hb1A (hz3s.2.2 (mem_indepNbhd.mpr ⟨hb1I, h⟩)))
        (fun h => hIind hcI hb1I hc_neb1 h)
        (hv_not b₁ hb1I (fun h => hb1A (h ▸ ha2A)) hbeq)
        (fun h => hb2A (hz3s.2.2 (mem_indepNbhd.mpr ⟨hb2I, h⟩)))
        (fun h => hIind hcI hb2I hc_neb2 h)
        (hu_not b₂ hb2I (fun h => hb2A (h ▸ ha1A)) (Ne.symm hbeq))
        (fun h => hIind hb1I hb2I hbeq h)
        (fun h => hu (h ▸ hcI)) (fun h => hv (h ▸ hcI)) hne_uv
        (fun h => hz3s.1 (h ▸ hb1I)) hc_neb1 (fun h => hv (h ▸ hb1I))
        (fun h => hz3s.1 (h ▸ hb2I)) hc_neb2 (fun h => hu (h ▸ hb2I)) hbeq
  obtain ⟨z₃, hz3, hax3, hay3⟩ := hboth
  rcases hmiss with ⟨z₁, hz1, ⟨hax_out, hay_in⟩ | ⟨hay_out, hax_in⟩⟩
  · exact hkill hx hy haxA hayA hne_a hbxI hbxA hbyI hbyA hMx hMy hz1 hax_out hay_in hz3 hax3 hay3
  · exact hkill hy hx hayA haxA (Ne.symm hne_a) hbyI hbyA hbxI hbxA hMy hMx hz1 hay_out hax_in hz3 hay3 hax3

/-! ### Section 7: Universal `K_{1,4}` Distance-2 Module Theorem (`tree(G) ≤ 5`) -/

/-- **Universal `K_{1,4}` Distance-2 Module Theorem (`tree(G) ≤ 5`)**:
Let `K = {c, x₀, x₁, x₂, x₃}` be an induced `K_{1,4}` (center `c`, independent leaves `L = {x₀, x₁, x₂, x₃}`)
in a graph `G` with `largestInducedTreeSize G ≤ 5`. Let `R_K` be the set of vertices at distance
`≥ 2` from `K` (non-adjacent to and outside `K`). Then:
1. **Gateway Signature Classification**: Every `w ∉ R_K ∪ K` adjacent to some `r ∈ R_K` satisfies
   `|(N(w) ∩ L)| ∈ {2, 3}`, and if `|(N(w) ∩ L)| = 2` then `G.Adj w c`.
2. **No `w - r₁ - r₂` Induced `P₃`**: For every `w ∉ R_K ∪ K` and `r₁, r₂ ∈ R_K`, if `G.Adj w r₁`
   and `G.Adj r₁ r₂`, then `G.Adj w r₂` (hence every gateway `w` is completely joined to every
   component `R₁` of `G[R_K]` it touches).
3. **No Non-Adjacent Pair in `N(w) ∩ R_K`**: For every `w ∉ R_K ∪ K` and `r₁, r₂ ∈ R_K` with
   `r₁ ≠ r₂`, if `G.Adj w r₁` and `G.Adj w r₂`, then `G.Adj r₁ r₂` (immediately implying BOTH
   that every component `R₁` of `G[R_K]` touching `N(K)` is a **clique**, AND that distinct
   components of `G[R_K]` have **disjoint** gateway sets in `N(K) \ K`!). -/
theorem k3_k14_distance2_module
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (ht5 : largestInducedTreeSize G ≤ 5)
    (c : α) (L : Finset α) (hL4 : L.card = 4)
    (hcL : ∀ x ∈ L, G.Adj c x) (hLind : G.IsIndepSet (L : Set α)) :
    let K : Finset α := insert c L
    let inRK (r : α) : Prop := r ∉ K ∧ ∀ v ∈ K, ¬G.Adj r v
    let inNK (w : α) : Prop := w ∉ K ∧ ∃ v ∈ K, G.Adj w v
    (∀ w r : α, inNK w → inRK r → G.Adj w r →
      ((indepNbhd G L w).card = 2 ∧ G.Adj w c) ∨ (indepNbhd G L w).card = 3) ∧
    (∀ w r₁ r₂ : α, inNK w → inRK r₁ → inRK r₂ →
      G.Adj w r₁ → G.Adj r₁ r₂ → G.Adj w r₂) ∧
    (∀ w r₁ r₂ : α, inNK w → inRK r₁ → inRK r₂ →
      r₁ ≠ r₂ → G.Adj w r₁ → G.Adj w r₂ → G.Adj r₁ r₂) := by
  classical
  intro K inRK inNK
  have hc_notL : c ∉ L := fun h => (hcL c h).ne rfl
  have hMsub : ∀ w, indepNbhd G L w ⊆ L := fun w a ha => (mem_indepNbhd.mp ha).1
  -- Part 1: Gateway signature classification.
  have hpart1 : ∀ w r : α, inNK w → inRK r → G.Adj w r →
      ((indepNbhd G L w).card = 2 ∧ G.Adj w c) ∨ (indepNbhd G L w).card = 3 := by
    intro w r ⟨hwK, v, hvK, hwv⟩ ⟨hrK, hr_nadj⟩ hwr
    have hw_notL : w ∉ L := fun h => hwK (Finset.mem_insert_of_mem h)
    have hr_notL : r ∉ L := fun h => hrK (Finset.mem_insert_of_mem h)
    have hrc_ne : r ≠ c := fun h => hrK (h ▸ Finset.mem_insert_self c L)
    have hwc_ne : w ≠ c := fun h => hwK (h ▸ Finset.mem_insert_self c L)
    have hrc_nadj : ¬G.Adj r c := hr_nadj c (Finset.mem_insert_self c L)
    have hrL_nadj : ∀ x ∈ L, ¬G.Adj r x := fun x hx => hr_nadj x (Finset.mem_insert_of_mem hx)
    let ML := indepNbhd G L w
    have hMLsub : ML ⊆ L := hMsub w
    have hML_le4 : ML.card ≤ 4 := by have := Finset.card_le_card hMLsub; omega
    -- Cannot have `ML.card = 4`: `insert r L` is a 5-element independent set in `N(w)` (`K_{1,5}`)!
    have hML_lt4 : ML.card ≤ 3 := by
      by_contra h4
      have hML_eq : ML = L := Finset.eq_of_subset_of_card_le (hMsub w) (by omega)
      have hstar := card_add_one_le_largestInducedTreeSize_of_star w (insert r L)
        (fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | huL
          · exact hwr
          · exact (mem_indepNbhd.mp (hML_eq.symm ▸ huL)).2)
        (fun u hu z hz hne hadj => by
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hz
          rcases hu with rfl | huL <;> rcases hz with rfl | hzL
          · exact hne rfl
          · exact hrL_nadj z hzL hadj
          · exact hrL_nadj u huL hadj.symm
          · exact hLind huL hzL hne hadj)
      rw [Finset.card_insert_of_notMem hr_notL, hL4] at hstar
      omega
    by_cases h3 : ML.card = 3
    · exact Or.inr h3
    · have hML_le2 : ML.card ≤ 2 := by omega
      by_cases hwc : G.Adj w c
      · -- `w ~ c`: if `ML.card ≤ 1`, then `|L \ ML| ≥ 3`, giving a 6-vertex tree `{r, w, c} ∪ (L \ ML)`!
        by_cases h2 : ML.card = 2
        · exact Or.inl ⟨h2, hwc⟩
        · exfalso
          have hsdiff_ge3 : 3 ≤ (L \ ML).card := by
            have := Finset.card_sdiff_add_card_eq_card hMLsub; omega
          have hT0 := isTree_induce_star c (L \ ML)
            (fun u hu => hcL u (Finset.mem_sdiff.mp hu).1)
            (hLind.mono (by intro u hu; exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).1))
          have hw_not : w ∉ insert c (L \ ML) := by simp [hwc_ne, hw_notL]
          have hT1 := isTree_induce_insert_of_unique_adj hT0 hw_not (Finset.mem_insert_self c _) hwc (by
            intro u hu hwu
            rcases Finset.mem_insert.mp hu with rfl | huS
            · rfl
            · exact ((Finset.mem_sdiff.mp huS).2 (mem_indepNbhd.mpr ⟨(Finset.mem_sdiff.mp huS).1, hwu⟩)).elim)
          have hr_not : r ∉ insert w (insert c (L \ ML)) := by
            simp [hwr.ne.symm, hrc_ne, hr_notL]
          have hT2 := isTree_induce_insert_of_unique_adj hT1 hr_not (Finset.mem_insert_self w _) hwr.symm (by
            intro u hu hru
            simp only [Finset.mem_insert] at hu
            rcases hu with rfl | rfl | huS
            · rfl
            · exact (hrc_nadj hru).elim
            · exact (hrL_nadj u (Finset.mem_sdiff.mp huS).1 hru).elim)
          have hle := card_le_largestInducedTreeSize hT2
          rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hw_not,
            Finset.card_insert_of_notMem (fun h => hc_notL (Finset.mem_sdiff.mp h).1)] at hle
          omega
      · -- `¬G.Adj w c`: since `w ∈ N(K) \ K`, `ML` is nonempty (`v ∈ L`), and `|L \ ML| ≥ 2` gives a 6-broom `{r, w, x₁, c, u₁, u₂}`!
        exfalso
        have hvL : v ∈ L := by
          rcases Finset.mem_insert.mp hvK with rfl | hvL'
          · exact (hwc hwv).elim
          · exact hvL'
        have hsdiff_ge2 : 2 ≤ (L \ ML).card := by
          have := Finset.card_sdiff_add_card_eq_card hMLsub; omega
        obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (L \ ML).card)
        obtain ⟨u₂, hu2, hu12⟩ := Finset.exists_mem_ne (by omega : 1 < (L \ ML).card) u₁
        have hu1L := (Finset.mem_sdiff.mp hu1).1
        have hu1not := (Finset.mem_sdiff.mp hu1).2
        have hu2L := (Finset.mem_sdiff.mp hu2).1
        have hu2not := (Finset.mem_sdiff.mp hu2).2
        have hv_ne1 : v ≠ u₁ := fun h => hu1not (h ▸ mem_indepNbhd.mpr ⟨hvL, hwv⟩)
        have hv_ne2 : v ≠ u₂ := fun h => hu2not (h ▸ mem_indepNbhd.mpr ⟨hvL, hwv⟩)
        exact no_broom6_of_tree_le_five ht5
          hwr.symm hwv (hcL v hvL).symm (hcL u₁ hu1L) (hcL u₂ hu2L)
          (hrL_nadj v hvL) hrc_nadj (hrL_nadj u₁ hu1L) (hrL_nadj u₂ hu2L)
          hwc (fun h => hu1not (mem_indepNbhd.mpr ⟨hu1L, h⟩)) (fun h => hu2not (mem_indepNbhd.mpr ⟨hu2L, h⟩))
          (fun h => hLind hvL hu1L hv_ne1 h) (fun h => hLind hvL hu2L hv_ne2 h)
          (fun h => hLind hu1L hu2L hu12.symm h)
          (fun h => hr_notL (h ▸ hvL)) hrc_ne (fun h => hr_notL (h ▸ hu1L)) (fun h => hr_notL (h ▸ hu2L))
          hwc_ne (fun h => hw_notL (h ▸ hu1L)) (fun h => hw_notL (h ▸ hu2L))
          hv_ne1 hv_ne2 hu12.symm
  -- Part 2: No induced `P₃` `w - r₁ - r₂` (`w ∈ N(K) \ K`, `r₁, r₂ ∈ R_K`).
  have hpart2 : ∀ w r₁ r₂ : α, inNK w → inRK r₁ → inRK r₂ →
      G.Adj w r₁ → G.Adj r₁ r₂ → G.Adj w r₂ := by
    intro w r₁ r₂ hwNK hr1 hr2 hwr1 hr12
    by_contra hnwr2
    have hr1_nadj := hr1.2
    have hr2_nadj := hr2.2
    have hw_notL : w ∉ L := fun h => hwNK.1 (Finset.mem_insert_of_mem h)
    have hwc_ne : w ≠ c := fun h => hwNK.1 (h ▸ Finset.mem_insert_self c L)
    have hr2_ne_w : r₂ ≠ w := by
      intro h; obtain ⟨v, hvK, hwv⟩ := hwNK.2; exact hr2_nadj v hvK (h ▸ hwv)
    rcases hpart1 w r₁ hwNK hr1 hwr1 with ⟨hML2, hwc⟩ | hML3
    · -- `|ML| = 2, w ~ c`: `|L \ ML| = 2` gives 6-broom `{r₂, r₁, w, c, u₁, u₂}`!
      have hsdiff2 : (L \ indepNbhd G L w).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (hMsub w); omega
      obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (L \ indepNbhd G L w).card)
      obtain ⟨u₂, hu2, hu12⟩ := Finset.exists_mem_ne (by omega : 1 < (L \ indepNbhd G L w).card) u₁
      have hu1L := (Finset.mem_sdiff.mp hu1).1
      have hu1not := (Finset.mem_sdiff.mp hu1).2
      have hu2L := (Finset.mem_sdiff.mp hu2).1
      have hu2not := (Finset.mem_sdiff.mp hu2).2
      exact no_broom6_of_tree_le_five ht5
        hr12.symm hwr1.symm hwc (hcL u₁ hu1L) (hcL u₂ hu2L)
        (fun h => hnwr2 h.symm)
        (hr2_nadj c (Finset.mem_insert_self c L))
        (hr2_nadj u₁ (Finset.mem_insert_of_mem hu1L))
        (hr2_nadj u₂ (Finset.mem_insert_of_mem hu2L))
        (hr1_nadj c (Finset.mem_insert_self c L))
        (hr1_nadj u₁ (Finset.mem_insert_of_mem hu1L))
        (hr1_nadj u₂ (Finset.mem_insert_of_mem hu2L))
        (fun h => hu1not (mem_indepNbhd.mpr ⟨hu1L, h⟩))
        (fun h => hu2not (mem_indepNbhd.mpr ⟨hu2L, h⟩))
        (fun h => hLind hu1L hu2L hu12.symm h)
        hr2_ne_w
        (fun h => hr2.1 (h ▸ Finset.mem_insert_self c L))
        (fun h => hr2.1 (h ▸ Finset.mem_insert_of_mem hu1L))
        (fun h => hr2.1 (h ▸ Finset.mem_insert_of_mem hu2L))
        (fun h => hr1.1 (h ▸ Finset.mem_insert_self c L))
        (fun h => hr1.1 (h ▸ Finset.mem_insert_of_mem hu1L))
        (fun h => hr1.1 (h ▸ Finset.mem_insert_of_mem hu2L))
        (fun h => hw_notL (h ▸ hu1L)) (fun h => hw_notL (h ▸ hu2L)) hu12.symm
    · -- `|ML| = 3`: star `{w} ∪ ML ∪ {r₁}` plus `r₂` attached uniquely to `r₁` has size `6`!
      have hT5 := isTree_induce_star w (insert r₁ (indepNbhd G L w))
        (fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | huM
          · exact hwr1
          · exact (mem_indepNbhd.mp huM).2)
        (fun u hu z hz hne hadj => by
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hz
          rcases hu with rfl | huM <;> rcases hz with rfl | hzM
          · exact hne rfl
          · exact hr1_nadj z (Finset.mem_insert_of_mem (hMsub w hzM)) hadj
          · exact hr1_nadj u (Finset.mem_insert_of_mem (hMsub w huM)) hadj.symm
          · exact hLind (hMsub w huM) (hMsub w hzM) hne hadj)
      have hr1_notM : r₁ ∉ indepNbhd G L w := fun h => hr1.1 (Finset.mem_insert_of_mem (hMsub w h))
      have hr2_notM : r₂ ∉ indepNbhd G L w := fun h => hr2.1 (Finset.mem_insert_of_mem (hMsub w h))
      have hw_notM : w ∉ indepNbhd G L w := fun h => hw_notL (hMsub w h)
      have hr2_not : r₂ ∉ insert w (insert r₁ (indepNbhd G L w)) := by
        simp [hr2_ne_w, hr12.ne.symm, hr2_notM]
      have hT6 := isTree_induce_insert_of_unique_adj hT5 hr2_not
        (Finset.mem_insert_of_mem (Finset.mem_insert_self r₁ _)) hr12.symm (by
        intro u hu hr2u
        simp only [Finset.mem_insert] at hu
        rcases hu with rfl | rfl | huM
        · exact (hnwr2 hr2u.symm).elim
        · rfl
        · exact (hr2_nadj u (Finset.mem_insert_of_mem (hMsub w huM)) hr2u).elim)
      have hle := card_le_largestInducedTreeSize hT6
      rw [Finset.card_insert_of_notMem hr2_not,
        Finset.card_insert_of_notMem (by simp [hwr1.ne, hw_notM]),
        Finset.card_insert_of_notMem hr1_notM, hML3] at hle
      omega
  -- Part 3: No non-adjacent pair `r₁, r₂ ∈ N(w) ∩ R_K`.
  have hpart3 : ∀ w r₁ r₂ : α, inNK w → inRK r₁ → inRK r₂ →
      r₁ ≠ r₂ → G.Adj w r₁ → G.Adj w r₂ → G.Adj r₁ r₂ := by
    intro w r₁ r₂ hwNK hr1 hr2 hr12_ne hwr1 hwr2
    by_contra hnr12
    have hw_notL : w ∉ L := fun h => hwNK.1 (Finset.mem_insert_of_mem h)
    have hwc_ne : w ≠ c := fun h => hwNK.1 (h ▸ Finset.mem_insert_self c L)
    have hc_ne_r1 : c ≠ r₁ := fun h => hr1.1 (h ▸ Finset.mem_insert_self c L)
    have hc_ne_r2 : c ≠ r₂ := fun h => hr2.1 (h ▸ Finset.mem_insert_self c L)
    rcases hpart1 w r₁ hwNK hr1 hwr1 with ⟨hML2, hwc⟩ | hML3
    · -- `|ML| = 2, w ~ c`: double-star on edge `w ~ c` with leaves `{r₁, r₂}` at `w` and `L \ ML` at `c` (size `2 + 2 + 2 = 6`)!
      have hsdiff2 : (L \ indepNbhd G L w).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (hMsub w); omega
      have hT6 := isTree_induce_doubleStar hwc ({r₁, r₂} : Finset α) (L \ indepNbhd G L w)
        (by simp [hwr1.ne, hwr2.ne])
        (by simp [hc_ne_r1, hc_ne_r2])
        (fun h => hw_notL (Finset.mem_sdiff.mp h).1)
        (fun h => hc_notL (Finset.mem_sdiff.mp h).1)
        (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        (fun u hu hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hr1.2 c (Finset.mem_insert_self c L) hadj.symm
          · exact hr2.2 c (Finset.mem_insert_self c L) hadj.symm)
        (fun u hu => hcL u (Finset.mem_sdiff.mp hu).1)
        (fun u hu hadj => (Finset.mem_sdiff.mp hu).2 (mem_indepNbhd.mpr ⟨(Finset.mem_sdiff.mp hu).1, hadj⟩))
        (fun u hu z hz hne hadj => by
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hz
          rcases hu with (rfl | rfl) | huS <;> rcases hz with (rfl | rfl) | hzS
          · exact hne rfl
          · exact hnr12 hadj
          · exact hr1.2 z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hzS).1) hadj
          · exact hnr12 hadj.symm
          · exact hne rfl
          · exact hr2.2 z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hzS).1) hadj
          · exact hr1.2 u (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp huS).1) hadj.symm
          · exact hr2.2 u (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp huS).1) hadj.symm
          · exact hLind (Finset.mem_sdiff.mp huS).1 (Finset.mem_sdiff.mp hzS).1 hne hadj)
      have hdisj : Disjoint ({r₁, r₂} : Finset α) (L \ indepNbhd G L w) := by
        rw [Finset.disjoint_left]
        intro u hu huS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hr1.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp huS).1)
        · exact hr2.1 (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp huS).1)
      have hle := card_le_largestInducedTreeSize hT6
      rw [Finset.card_insert_of_notMem (by simp [hwc_ne, hwr1.ne, hwr2.ne, hw_notL]),
        Finset.card_insert_of_notMem (by simp [hc_ne_r1, hc_ne_r2, hc_notL]),
        Finset.card_union_of_disjoint hdisj, Finset.card_pair hr12_ne, hsdiff2] at hle
      omega
    · -- `|ML| = 3`: `insert r₁ (insert r₂ ML)` is a 5-element independent set in `N(w)` (`K_{1,5}`)!
      have hr1_notM : r₁ ∉ indepNbhd G L w := fun h => hr1.1 (Finset.mem_insert_of_mem (hMsub w h))
      have hr2_notM : r₂ ∉ indepNbhd G L w := fun h => hr2.1 (Finset.mem_insert_of_mem (hMsub w h))
      have hstar := card_add_one_le_largestInducedTreeSize_of_star w
        (insert r₁ (insert r₂ (indepNbhd G L w)))
        (fun u hu => by
          simp only [Finset.mem_insert] at hu
          rcases hu with rfl | rfl | huM
          · exact hwr1
          · exact hwr2
          · exact (mem_indepNbhd.mp huM).2)
        (fun u hu z hz hne hadj => by
          simp only [Finset.mem_coe, Finset.mem_insert] at hu hz
          rcases hu with rfl | rfl | huM <;> rcases hz with rfl | rfl | hzM
          · exact hne rfl
          · exact hnr12 hadj
          · exact hr1.2 z (Finset.mem_insert_of_mem (hMsub w hzM)) hadj
          · exact hnr12 hadj.symm
          · exact hne rfl
          · exact hr2.2 z (Finset.mem_insert_of_mem (hMsub w hzM)) hadj
          · exact hr1.2 u (Finset.mem_insert_of_mem (hMsub w huM)) hadj.symm
          · exact hr2.2 u (Finset.mem_insert_of_mem (hMsub w huM)) hadj.symm
          · exact hLind (hMsub w huM) (hMsub w hzM) hne hadj)
      rw [Finset.card_insert_of_notMem (by simp [hr12_ne, hr1_notM]),
        Finset.card_insert_of_notMem hr2_notM, hML3] at hstar
      omega
  exact ⟨hpart1, hpart2, hpart3⟩

end WOW199
