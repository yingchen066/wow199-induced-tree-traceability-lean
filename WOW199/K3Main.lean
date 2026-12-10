/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.BigalkeJung
public import WOW199.K3Structure
public import WOW199.K3Assembly
public import WOW199.K3Classification
public import WOW199.K3M2
public import WOW199.K3ModuleCases
public import WOW199.K3Case4
public import WOW199.K3Case7

/-!
# Full Resolution of `κ(G) = 3` (`largestInducedTreeSize G ≤ 5`) Traceability

Assembles the complete general-graph proof of `largestInducedTreeSize_le_five_traceable`:
every `3`-connected finite simple graph `G` with `largestInducedTreeSize G ≤ 5` has a Hamiltonian
path.

By strong induction on `|V(G)|`, take a maximum independent set `I` of `G`:
- If `|I| ≤ 5`, then `α(G) ≤ 5 ≤ κ(G) + 2` and `tree(G) - 2 ≤ 3 ≤ κ(G)`, so the Universal-Vertex
  Bigalke–Jung corollary `wow199_traceable_of_alpha_le_kappa_add_two` closes `G` directly.
- If `|I| ≥ 6`, then `k3_maxNbhd_classification` partitions `G` into 8 exhaustive regimes based on
  `m = max_{x ∉ I} |N(x) ∩ I|` and the maximal neighborhood family `ℱ_m`:
  1. `m = 1` → `k3_m1_hasHamiltonianPath` (`WOW199.K3Structure`)
  2. `m = 2` → `k3_m2_hasHamiltonianPath` (`WOW199.K3M2`)
  3. `m = 4`, `|ℱ₄| = 1` → `k3_case6_hasHamiltonianPath` (`WOW199.K3ModuleCases`)
  4. `m = 4`, 3-Core (`|ℱ₄| ≥ 2`) → split by multi-leaf exception into
     `k3_case4_noException_hasHamiltonianPath` (`WOW199.K3Case4`) vs.
     `k3_threeCore_propagation` + `k3_case4_exception_hasHamiltonianPath` (`WOW199.K3ModuleCases`)
  5. `m = 4`, 3-of-5 Core (`|ℱ₄| = 3`) → `k3_case5_hasHamiltonianPath` (`WOW199.K3ModuleCases`)
  6. `m = 3`, `|ℱ₃| = 1` → `k3_case9_hasHamiltonianPath` (`WOW199.K3ModuleCases`)
  7. `m = 3`, 2-Core (`|ℱ₃| ≥ 2`) → `k3_case7_hasHamiltonianPath` (`WOW199.K3Case7`)
  8. `m = 3`, 4-Core (`|ℱ₃| ∈ {3, 4}`) → `k3_case8_hasHamiltonianPath` (`WOW199.K3ModuleCases`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

private lemma largestInducedTreeSize_le_five_traceable_aux.{u} :
    ∀ (n : ℕ), ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      Fintype.card α = n →
      3 ≤ vertexConnectivity G →
      largestInducedTreeSize G ≤ 5 →
      HasHamiltonianPath G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ G hcard h3 ht5
    classical
    have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
    have hmin : ∀ W : Finset α, W.card < Fintype.card α →
        3 ≤ vertexConnectivity (G.induce (W : Set α)) →
        HasHamiltonianPath (G.induce (W : Set α)) := by
      intro W hWlt hW3
      exact ih W.card (by omega) (G.induce (W : Set α)) (by convert Fintype.card_coe W) hW3
        ((largestInducedTreeSize_induce_le G (W : Set α)).trans ht5)
    obtain ⟨I, hIind, hImax⟩ := exists_max_indepSet G
    by_cases hI5 : I.card ≤ 5
    · -- Regime `α(G) ≤ 5 ≤ κ(G) + 2`: Universal-Vertex Bigalke–Jung (`WOW199.BigalkeJung`)
      exact wow199_traceable_of_alpha_le_kappa_add_two G (by omega) (by omega)
        (fun J hJ => (hImax J hJ).trans (by omega))
    · -- Regime `|I| ≥ 6`: Exhaustive 8-case taxonomy (`k3_maxNbhd_classification`)
      have hI6 : 6 ≤ I.card := by omega
      rcases k3_maxNbhd_classification G hconn ht5 I hIind hImax hI6 with
          hm1
        | ⟨hle2, hex2⟩
        | hF4_eq1
        | ⟨hF4_ge2, K, hKI, hK3, hKall⟩
        | ⟨hF4_eq3, U, hUI, hU5, hUall⟩
        | ⟨hle3, hF3_eq1⟩
        | ⟨hle3, hF3_ge2, K, hKI, hK2, hKall⟩
        | ⟨hle3, hF3_ge3, _hF3_le4, U, hUI, hU4, hUall⟩
      · -- Case 1: `m = 1`
        exact k3_m1_hasHamiltonianPath G (by omega) ht5 I hIind (by omega) hImax hm1
      · -- Case 2: `m = 2`
        exact k3_m2_hasHamiltonianPath G h3 ht5 hmin I hIind hImax (by omega) hle2 hex2
      · -- Case 6: `m = 4`, Single 4-set (`|ℱ₄| = 1`)
        exact k3_case6_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6 hF4_eq1
      · -- Case 4: `m = 4`, 3-Core (`|ℱ₄| ≥ 2`)
        by_cases hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1
        · exact k3_case4_noException_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6
            K hKI hK3 hF4_ge2 hKall hno_multiL
        · push Not at hno_multiL
          obtain ⟨x, hxI, hxL2⟩ := hno_multiL
          obtain ⟨A₁, hA₁, A₂, hA₂, hA12⟩ :=
            Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hF4_ge2)
          obtain ⟨z₁, hz₁S, hMz₁A⟩ := Finset.mem_image.mp hA₁
          obtain ⟨z₂, hz₂S, hMz₂A⟩ := Finset.mem_image.mp hA₂
          have hz₁I : z₁ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₁S).1).2
          have hz₁4 : (indepNbhd G I z₁).card = 4 := (Finset.mem_filter.mp hz₁S).2
          have hz₂I : z₂ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₂S).1).2
          have hz₂4 : (indepNbhd G I z₂).card = 4 := (Finset.mem_filter.mp hz₂S).2
          have hKz₁ : K ⊆ indepNbhd G I z₁ := hMz₁A ▸ hKall A₁ hA₁
          have hKz₂ : K ⊆ indepNbhd G I z₂ := hMz₂A ▸ hKall A₂ hA₂
          have hdiff₁ : (indepNbhd G I z₁ \ K).card = 1 := by
            rw [Finset.card_sdiff_of_subset hKz₁, hz₁4, hK3]
          have hdiff₂ : (indepNbhd G I z₂ \ K).card = 1 := by
            rw [Finset.card_sdiff_of_subset hKz₂, hz₂4, hK3]
          obtain ⟨b₁, hb₁eq⟩ := Finset.card_eq_one.mp hdiff₁
          obtain ⟨b₂, hb₂eq⟩ := Finset.card_eq_one.mp hdiff₂
          have hb₁mem : b₁ ∈ indepNbhd G I z₁ \ K := hb₁eq.symm ▸ Finset.mem_singleton_self b₁
          have hb₂mem : b₂ ∈ indepNbhd G I z₂ \ K := hb₂eq.symm ▸ Finset.mem_singleton_self b₂
          have hb₁L : b₁ ∈ I \ K :=
            Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp (Finset.mem_sdiff.mp hb₁mem).1).1,
              (Finset.mem_sdiff.mp hb₁mem).2⟩
          have hb₂L : b₂ ∈ I \ K :=
            Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp (Finset.mem_sdiff.mp hb₂mem).1).1,
              (Finset.mem_sdiff.mp hb₂mem).2⟩
          have hMz₁ : indepNbhd G I z₁ = insert b₁ K := by
            ext u
            simp only [Finset.mem_insert]
            constructor
            · intro hu
              by_cases huK : u ∈ K
              · exact Or.inr huK
              · left
                have : u ∈ indepNbhd G I z₁ \ K := Finset.mem_sdiff.mpr ⟨hu, huK⟩
                rw [hb₁eq] at this
                exact Finset.mem_singleton.mp this
            · rintro (rfl | huK)
              · exact (Finset.mem_sdiff.mp hb₁mem).1
              · exact hKz₁ huK
          have hMz₂ : indepNbhd G I z₂ = insert b₂ K := by
            ext u
            simp only [Finset.mem_insert]
            constructor
            · intro hu
              by_cases huK : u ∈ K
              · exact Or.inr huK
              · left
                have : u ∈ indepNbhd G I z₂ \ K := Finset.mem_sdiff.mpr ⟨hu, huK⟩
                rw [hb₂eq] at this
                exact Finset.mem_singleton.mp this
            · rintro (rfl | huK)
              · exact (Finset.mem_sdiff.mp hb₂mem).1
              · exact hKz₂ huK
          have hb12 : b₁ ≠ b₂ := by
            intro h
            apply hA12
            rw [← hMz₁A, ← hMz₂A, hMz₁, hMz₂, h]
          have hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z :=
            fun z hzI hz4 => hKall (indepNbhd G I z)
              (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz4⟩, rfl⟩)
          obtain ⟨hMxL, hMxK1, hS4_dich⟩ :=
            k3_threeCore_propagation G hconn ht5 hIind hK3 hz₁I hz₂I hb₁L hb₂L hb12
              hMz₁ hMz₂ hS4_core hxI (by omega)
          obtain ⟨a₀, hMxK_eq⟩ := Finset.card_eq_one.mp hMxK1
          have ha₀mem : a₀ ∈ indepNbhd G I x ∩ K := hMxK_eq.symm ▸ Finset.mem_singleton_self a₀
          have ha₀K : a₀ ∈ K := (Finset.mem_inter.mp ha₀mem).2
          have hMx : indepNbhd G I x = {a₀, b₁, b₂} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              by_cases huK : u ∈ K
              · left
                have : u ∈ indepNbhd G I x ∩ K := Finset.mem_inter.mpr ⟨hu, huK⟩
                rw [hMxK_eq] at this
                exact Finset.mem_singleton.mp this
              · right
                have : u ∈ indepNbhd G I x ∩ (I \ K) :=
                  Finset.mem_inter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp hu).1, huK⟩⟩
                rw [hMxL] at this
                simpa only [Finset.mem_insert, Finset.mem_singleton] using this
            · rintro (hu | hu | hu)
              · rw [hu]; exact (Finset.mem_inter.mp ha₀mem).1
              · rw [hu]
                have : b₁ ∈ indepNbhd G I x ∩ (I \ K) := by rw [hMxL]; simp
                exact (Finset.mem_inter.mp this).1
              · rw [hu]
                have : b₂ ∈ indepNbhd G I x ∩ (I \ K) := by rw [hMxL]; simp
                exact (Finset.mem_inter.mp this).1
          exact k3_case4_exception_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6
            K hKI hK3 hb₁L hb₂L hb12 ha₀K hz₁I hz₂I hMz₁ hMz₂ hS4_dich hxI hMx
      · -- Case 5: `m = 4`, 3-of-5 Core (`|ℱ₄| = 3`)
        exact k3_case5_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6 U hUI hU5 hF4_eq3 hUall
      · -- Case 9: `m = 3`, Single 3-set (`|ℱ₃| = 1`)
        exact k3_case9_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6 hle3 hF3_eq1
      · -- Case 7: `m = 3`, 2-Core (`|ℱ₃| ≥ 2`)
        exact k3_case7_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6 hle3 K hKI hK2 hF3_ge2 hKall
      · -- Case 8: `m = 3`, 4-Core (`|ℱ₃| ∈ {3, 4}`)
        exact k3_case8_hasHamiltonianPath G h3 ht5 hmin I hIind hImax hI6 hle3 U hUI hU4 hF3_ge3 hUall

/-- **Every `3`-connected graph with `largestInducedTreeSize G ≤ 5` has a Hamiltonian path.**
Equivalently, every `3`-connected graph with no induced tree on `6` vertices is traceable. -/
theorem largestInducedTreeSize_le_five_traceable
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5) :
    HasHamiltonianPath G :=
  largestInducedTreeSize_le_five_traceable_aux (Fintype.card α) G rfl h3 ht5

end WOW199
