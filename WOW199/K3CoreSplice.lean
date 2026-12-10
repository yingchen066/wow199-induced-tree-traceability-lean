/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3FanCover

/-!
# Shared 1-Cluster Core Splicing Engine (`WOW199/K3CoreSplice.lean`)

Pure graph-combinatorial path-cover and closed-form Hamiltonian-path engine for a complete
`r`-partite (`r ≥ 3`) core-block decomposition `B_all = ⨆_{b ∈ L} (B b ⊔ C b)`:

1. **Lemma 3.1 (Block Pinning)**:
   - `cover_block_exact2_pin1`: partition `U b = B b ∪ C b` into **exact 2** paths `(P₁, P₂)`
     with all 4 endpoints in `B b` and `P₁.head = x₁`.
   - `cover_block_pin2`: partition `U b` into `p ∈ {2, 3}` paths with all endpoints in `B b`,
     first head `= x₁`, and last tail `= x₂` (`x₁ ≠ x₂ ∈ B b`).
   - `cover_block_minus1`: for `y ∈ B b` and `x₁ ∈ B b \ {y}`, partition `U b \ {y}` into
     `p ∈ {1, 2}` paths with all endpoints in `B b \ {y}` and first head `= x₁`.
2. **Lemma 3.2 (Closed-Form Hamiltonian Paths of `B_all` & `B_all \ {y}`)**:
   - `ham_path_B_all_pin1`: Hamiltonian path of `B_all` starting at any `x₁ ∈ B_hi`.
   - `ham_path_B_all_pin2`: Hamiltonian path of `B_all` from any `x₁` to any `x₂` (`x₁ ≠ x₂ ∈ B_hi`).
   - `ham_path_B_minus1`: Hamiltonian path of `B_all \ {y}` (`y ∈ B b₀`) from `w₂` to `x₄`
     (`w₂ ≠ x₄ ∈ B_hi \ {y}`, not both in `B b₀`).
   - `ham_path_B_all_caseI_t3`: Case I of `t = 3` in Case 4 (splicing `R₁, R₂, R₃` across
     `b₀` pinned at `(x₁, w₁)`, `b₂` ending at `y_a`, `b₃` starting at `y_b`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-- Abstract complete `r`-partite (`r ≥ 3`) block decomposition `B_all = ⨆_{b ∈ L} (B b ⊔ C b)`. -/
structure CoreBlocks {α β : Type*} [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) where
  L : Finset β
  hL3 : 3 ≤ L.card
  B : β → Finset α
  C : β → Finset α
  hBC_disj : ∀ b ∈ L, Disjoint (B b) (C b)
  hU_disj : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → Disjoint (B b₁ ∪ C b₁) (B b₂ ∪ C b₂)
  hC_ne : ∀ b ∈ L, (C b).Nonempty
  hC_clq : ∀ b ∈ L, ∀ u ∈ C b, ∀ v ∈ C b, u ≠ v → G.Adj u v
  hC_join : ∀ b ∈ L, ∀ u ∈ C b, ∀ y ∈ B b, G.Adj u y
  hB_card3 : ∀ b ∈ L, 3 ≤ (B b).card
  hB_alpha3 : ∀ b ∈ L, ∀ J : Finset α, J ⊆ B b → G.IsIndepSet (J : Set α) → J.card ≤ 3
  hB_cross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → ∀ y₁ ∈ B b₁, ∀ y₂ ∈ B b₂, G.Adj y₁ y₂

namespace CoreBlocks

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : SimpleGraph α}

/-- Full vertex set of block `b`. -/
def U (CB : CoreBlocks (β := β) G) (b : β) : Finset α := CB.B b ∪ CB.C b

/-- Union of all active vertices across blocks `L`. -/
def B_hi (CB : CoreBlocks (β := β) G) : Finset α := CB.L.biUnion CB.B

/-- Union of all vertices across all blocks `L`. -/
def B_all (CB : CoreBlocks (β := β) G) : Finset α := CB.L.biUnion CB.U

/-! ### Helper: Clique Chain and 3-Path Reduction -/

omit [DecidableEq α] [DecidableEq β] in
/-- Enumerate any nonempty clique `C` as a valid chain `L_C`. -/
private lemma clique_chain (G : SimpleGraph α) {K : Finset α}
    (hne : K.Nonempty) (hclq : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ K) := by
  refine ⟨K.toList, ?_, Finset.nodup_toList K,
    isChain_of_clique_list hclq (Finset.nodup_toList K) (fun z hz => Finset.mem_toList.mp hz),
    fun z => Finset.mem_toList⟩
  obtain ⟨u, hu⟩ := hne
  intro h0; have := Finset.mem_toList.mpr hu; rw [h0] at this; exact List.not_mem_nil this

/-- Given a nonempty subset `S ⊆ B b` and a vertex `x₁ ∈ B b \ S` with `α(G[B b]) ≤ 3`:
either `S` has a `1`-path cover, OR `S` has a `2`-path cover, OR `S` has a `3`-path cover
`(Q₁, Q₂, Q₃)` where `G.Adj x₁ Q₁.head`! -/
private lemma pathCover_with_pin_adj (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {S : Finset α} (hSne : S.Nonempty) (hSsub : S ⊆ CB.B b)
    {x₁ : α} (hx₁B : x₁ ∈ CB.B b) (hx₁notS : x₁ ∉ S) :
    (∃ Q : List α, Q ≠ [] ∧ Q.Nodup ∧ Q.IsChain G.Adj ∧ (∀ z, z ∈ Q ↔ z ∈ S)) ∨
    (∃ Q₁ Q₂ : List α, Q₁ ≠ [] ∧ Q₂ ≠ [] ∧
      (Q₁ ++ Q₂).Nodup ∧ Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ (∀ z, z ∈ Q₁ ++ Q₂ ↔ z ∈ S)) ∨
    (∃ (Q₁ Q₂ Q₃ : List α) (h1 : Q₁ ≠ []), Q₂ ≠ [] ∧ Q₃ ≠ [] ∧
      (Q₁ ++ Q₂ ++ Q₃).Nodup ∧ Q₁.IsChain G.Adj ∧ Q₂.IsChain G.Adj ∧ Q₃.IsChain G.Adj ∧
      (∀ z, z ∈ Q₁ ++ Q₂ ++ Q₃ ↔ z ∈ S) ∧ G.Adj x₁ (Q₁.head h1)) := by
  classical
  have hαS : ∀ J : Finset α, J ⊆ S → G.IsIndepSet (J : Set α) → J.card ≤ 3 := fun J hJS hJ =>
    CB.hB_alpha3 b hb J (hJS.trans hSsub) hJ
  obtain ⟨Ps, hPsLen, hPsNd, hPsMem, hPsPr⟩ := indep_pathCover_subset G S (k := 3) (by omega) hαS
  match Ps with
  | [] =>
    exfalso; obtain ⟨u, hu⟩ := hSne; exact List.not_mem_nil ((hPsMem u).mpr hu)
  | [Q] =>
    obtain ⟨hQne, hQch⟩ := hPsPr Q List.mem_cons_self
    exact Or.inl ⟨Q, hQne, by simpa using hPsNd, hQch, fun z => by simpa using hPsMem z⟩
  | [Q₁, Q₂] =>
    obtain ⟨h1, hch1⟩ := hPsPr Q₁ List.mem_cons_self
    obtain ⟨h2, hch2⟩ := hPsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact Or.inr (Or.inl ⟨Q₁, Q₂, h1, h2, by simpa using hPsNd, hch1, hch2, fun z => by simpa using hPsMem z⟩)
  | [Q₁, Q₂, Q₃] =>
    obtain ⟨h1, hch1⟩ := hPsPr Q₁ List.mem_cons_self
    obtain ⟨h2, hch2⟩ := hPsPr Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨h3, hch3⟩ := hPsPr Q₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnd123 : (Q₁ ++ Q₂ ++ Q₃).Nodup := by simpa [List.append_assoc] using hPsNd
    have hmem123 : ∀ z, z ∈ Q₁ ++ Q₂ ++ Q₃ ↔ z ∈ S := fun z => by simpa [List.append_assoc] using hPsMem z
    let u₁ := Q₁.head h1
    let u₂ := Q₂.head h2
    let u₃ := Q₃.head h3
    have hu₁S : u₁ ∈ S := (hmem123 u₁).mp (List.mem_append_left _ (List.mem_append_left _ (List.head_mem h1)))
    have hu₂S : u₂ ∈ S := (hmem123 u₂).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2)))
    have hu₃S : u₃ ∈ S := (hmem123 u₃).mp (List.mem_append_right _ (List.head_mem h3))
    -- First check if `x₁` sees any of `u₁, u₂, u₃`:
    by_cases hx1 : G.Adj x₁ u₁
    · exact Or.inr (Or.inr ⟨Q₁, Q₂, Q₃, h1, h2, h3, hnd123, hch1, hch2, hch3, hmem123, hx1⟩)
    · by_cases hx2 : G.Adj x₁ u₂
      · -- Permute `(Q₂, Q₁, Q₃)`:
        have hperm : List.Perm (Q₁ ++ Q₂ ++ Q₃) (Q₂ ++ Q₁ ++ Q₃) :=
          List.perm_append_comm.append_right Q₃
        exact Or.inr (Or.inr ⟨Q₂, Q₁, Q₃, h2, h1, h3, hperm.nodup hnd123, hch2, hch1, hch3,
          fun z => by rw [← hperm.mem_iff]; exact hmem123 z, hx2⟩)
      · by_cases hx3 : G.Adj x₁ u₃
        · have hperm : List.Perm (Q₁ ++ Q₂ ++ Q₃) (Q₃ ++ Q₁ ++ Q₂) := by
            simpa [List.append_assoc] using List.perm_append_comm (l₁ := Q₁ ++ Q₂) (l₂ := Q₃)
          exact Or.inr (Or.inr ⟨Q₃, Q₁, Q₂, h3, h1, h2, hperm.nodup hnd123, hch3, hch1, hch2,
            fun z => by rw [← hperm.mem_iff]; exact hmem123 z, hx3⟩)
        · -- Otherwise `{u₁, u₂, u₃}` cannot be independent (else `{x₁, u₁, u₂, u₃}` has size 4 in `B b`),
          -- so some pair among `{u₁, u₂, u₃}` is adjacent, merging into a 2-path cover!
          have ⟨h12nd, h3nd, hd12_3⟩ := List.nodup_append.mp hnd123
          have ⟨h1nd, h2nd, hd1_2⟩ := List.nodup_append.mp h12nd
          have h12_ne : u₁ ≠ u₂ := fun h => hd1_2 u₁ (List.head_mem h1) u₂ (List.head_mem h2) h
          have h13_ne : u₁ ≠ u₃ := fun h => hd12_3 u₁ (List.mem_append_left _ (List.head_mem h1)) u₃ (List.head_mem h3) h
          have h23_ne : u₂ ≠ u₃ := fun h => hd12_3 u₂ (List.mem_append_right _ (List.head_mem h2)) u₃ (List.head_mem h3) h
          by_cases h12 : G.Adj u₁ u₂
          · refine Or.inr (Or.inl ⟨Q₁.reverse ++ Q₂, Q₃,
              List.append_ne_nil_of_right_ne_nil _ h2, h3, ?_, ?_, hch3, fun z => ?_⟩)
            · have hperm : List.Perm (Q₁ ++ Q₂ ++ Q₃) (Q₁.reverse ++ Q₂ ++ Q₃) :=
                (List.reverse_perm Q₁).symm.append_right Q₂ |>.append_right Q₃
              exact hperm.nodup hnd123
            · exact isChain_append_adj_of (isChain_reverse_of hch1) hch2 (fun _ _ => by rw [List.getLast_reverse]; exact h12)
            · simp only [List.mem_append, List.mem_reverse, ← hmem123 z]
          · by_cases h13 : G.Adj u₁ u₃
            · refine Or.inr (Or.inl ⟨Q₁.reverse ++ Q₃, Q₂,
                List.append_ne_nil_of_right_ne_nil _ h3, h2, ?_, ?_, hch2, fun z => ?_⟩)
              · have hperm : List.Perm (Q₁ ++ Q₂ ++ Q₃) (Q₁.reverse ++ Q₃ ++ Q₂) := by
                  have p1 : List.Perm (Q₁ ++ (Q₂ ++ Q₃)) (Q₁ ++ (Q₃ ++ Q₂)) := List.Perm.append_left Q₁ List.perm_append_comm
                  have p2 : List.Perm (Q₁ ++ (Q₃ ++ Q₂)) (Q₁.reverse ++ (Q₃ ++ Q₂)) := (List.reverse_perm Q₁).symm.append_right _
                  simpa [List.append_assoc] using p1.trans p2
                exact hperm.nodup hnd123
              · exact isChain_append_adj_of (isChain_reverse_of hch1) hch3 (fun _ _ => by rw [List.getLast_reverse]; exact h13)
              · rw [← hmem123 z]; simp only [List.mem_append, List.mem_reverse]; tauto
            · by_cases h23 : G.Adj u₂ u₃
              · refine Or.inr (Or.inl ⟨Q₂.reverse ++ Q₃, Q₁,
                  List.append_ne_nil_of_right_ne_nil _ h3, h1, ?_, ?_, hch1, fun z => ?_⟩)
                · have hperm : List.Perm (Q₁ ++ Q₂ ++ Q₃) (Q₂.reverse ++ Q₃ ++ Q₁) := by
                    have p1 : List.Perm (Q₁ ++ (Q₂ ++ Q₃)) ((Q₂ ++ Q₃) ++ Q₁) := List.perm_append_comm
                    have p2 : List.Perm ((Q₂ ++ Q₃) ++ Q₁) ((Q₂.reverse ++ Q₃) ++ Q₁) :=
                      ((List.reverse_perm Q₂).symm.append_right Q₃).append_right Q₁
                    simpa [List.append_assoc] using p1.trans p2
                  exact hperm.nodup hnd123
                · exact isChain_append_adj_of (isChain_reverse_of hch2) hch3 (fun _ _ => by rw [List.getLast_reverse]; exact h23)
                · rw [← hmem123 z]; simp only [List.mem_append, List.mem_reverse]; tauto
              · exfalso
                let J : Finset α := {x₁, u₁, u₂, u₃}
                have hJsub : J ⊆ CB.B b := fun z hz => by
                  simp only [J, Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl
                  · exact hx₁B
                  · exact hSsub hu₁S
                  · exact hSsub hu₂S
                  · exact hSsub hu₃S
                have hxne1 : x₁ ≠ u₁ := fun h => hx₁notS (h ▸ hu₁S)
                have hxne2 : x₁ ≠ u₂ := fun h => hx₁notS (h ▸ hu₂S)
                have hxne3 : x₁ ≠ u₃ := fun h => hx₁notS (h ▸ hu₃S)
                have hJcard : J.card = 4 := by
                  simp [J, hxne1, hxne2, hxne3, h12_ne, h13_ne, h23_ne]
                have hJind : G.IsIndepSet (J : Set α) := by
                  intro a ha c hc hac hadj
                  simp only [J, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hc
                  rcases ha with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
                  all_goals first
                    | exact hac rfl
                    | exact hx1 hadj | exact hx1 hadj.symm
                    | exact hx2 hadj | exact hx2 hadj.symm
                    | exact hx3 hadj | exact hx3 hadj.symm
                    | exact h12 hadj | exact h12 hadj.symm
                    | exact h13 hadj | exact h13 hadj.symm
                    | exact h23 hadj | exact h23 hadj.symm
                have := CB.hB_alpha3 b hb J hJsub hJind; omega
  | _ :: _ :: _ :: _ :: _ => simp at hPsLen; omega

/-! ### Lemma 3.1: Universal Block Pinning Lemmas -/

/-- **Lemma 3.1(1) (`cover_block_exact2_pin1`)**: For any `b ∈ L` and `x₁ ∈ B b`, `U b = B b ∪ C b`
partitions into **EXACTLY 2** disjoint nonempty paths `(P₁, P₂)` with all 4 endpoints in `B b`
and `P₁.head = x₁`. -/
theorem cover_block_exact2_pin1 (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {x₁ : α} (hx₁ : x₁ ∈ CB.B b) :
    ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 = x₁ ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b := by
  let S := (CB.B b).erase x₁
  have hScard : 2 ≤ S.card := by
    have := CB.hB_card3 b hb; rw [Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨LC, hLCne, hLCnd, hLCch, hLCmem⟩ := clique_chain G (CB.hC_ne b hb) (CB.hC_clq b hb)
  have hLC_disj_B : ∀ u ∈ LC, u ∉ CB.B b := fun u hu huB =>
    Finset.disjoint_left.mp (CB.hBC_disj b hb) huB ((hLCmem u).mp hu)
  have hSsub : S ⊆ CB.B b := Finset.erase_subset x₁ (CB.B b)
  rcases CB.pathCover_with_pin_adj hb (Finset.card_pos.mp (by omega)) hSsub hx₁ (Finset.notMem_erase x₁ _) with
      ⟨Q, hQne, hQnd, hQch, hQmem⟩
    | ⟨Q₁, Q₂, h1, h2, h12nd, h1ch, h2ch, h12mem⟩
    | ⟨Q₁, Q₂, Q₃, h1, h2, h3, h123nd, h1ch, h2ch, h3ch, h123mem, hx1_Q1h⟩
  · -- `s = 1`: `|Q| ≥ 2`, split `Q = w :: Q'` (`Q' ≠ []`), return `([x₁] ++ LC ++ [w], Q')`.
    rcases List.exists_cons_of_ne_nil hQne with ⟨w, Q', hQeq⟩
    have hQ'ne : Q' ≠ [] := by
      intro h0; subst h0
      have hlen : Q.length = S.card := by
        rw [← List.toFinset_card_of_nodup hQnd]; congr 1; ext z; simp [hQmem]
      rw [hQeq] at hlen; simp at hlen; omega
    have hwS : w ∈ S := (hQmem w).mp (hQeq ▸ List.mem_cons_self)
    have ⟨hw_notQ', hQ'nd⟩ := List.nodup_cons.mp (hQeq ▸ hQnd)
    have hQ'ch : Q'.IsChain G.Adj := (List.isChain_cons.mp (hQeq ▸ hQch)).2
    let P₁ := x₁ :: (LC ++ [w])
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP12nd : (P₁ ++ Q').Nodup := by
      have hperm : List.Perm (x₁ :: (LC ++ Q)) (P₁ ++ Q') := by
        have : LC ++ (w :: Q') = (LC ++ [w]) ++ Q' := by simp
        simp only [P₁, hQeq, List.cons_append, List.append_assoc]; exact List.Perm.refl _
      refine hperm.nodup (List.nodup_cons.mpr ⟨fun h => ?_,
        List.nodup_append.mpr ⟨hLCnd, hQnd, fun a ha c hc h => by
          subst h; exact hLC_disj_B a ha (hSsub ((hQmem a).mp hc))⟩⟩)
      rcases List.mem_append.mp h with h1 | h2
      · exact hLC_disj_B x₁ h1 hx₁
      · exact (Finset.notMem_erase x₁ _) ((hQmem x₁).mp h2)
    have hP1ch : P₁.IsChain G.Adj := by
      have h2 : (LC ++ [w]).IsChain G.Adj :=
        isChain_append_adj_of hLCch (List.isChain_singleton w) (fun _ _ => by
          simp only [List.head_singleton]
          exact CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) w (hSsub hwS))
      have hne2 : LC ++ [w] ≠ [] := List.append_ne_nil_of_left_ne_nil hLCne _
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head hne2, Option.mem_some_iff] at hy
        rw [← hy, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2⟩
    refine ⟨P₁, Q', hP1ne, hQ'ne, hP12nd, hP1ch, hQ'ch, fun z => ?_, by simp [P₁], ?_, ?_, ?_⟩
    · simp only [P₁, CoreBlocks.U, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
        hLCmem]
      constructor
      · rintro ((rfl | hzC | rfl) | hzQ')
        · exact Or.inl hx₁
        · exact Or.inr hzC
        · exact Or.inl (hSsub hwS)
        · exact Or.inl (hSsub ((hQmem z).mp (hQeq ▸ List.mem_cons_of_mem w hzQ')))
      · rintro (hzB | hzC)
        · by_cases hzx : z = x₁
          · exact Or.inl (Or.inl hzx)
          · have hzQ : z ∈ w :: Q' := hQeq ▸ (hQmem z).mpr (Finset.mem_erase.mpr ⟨hzx, hzB⟩)
            rcases List.mem_cons.mp hzQ with rfl | hzQ'
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inr hzQ'
        · exact Or.inl (Or.inr (Or.inl hzC))
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
      exact hSsub hwS
    · exact hSsub ((hQmem _).mp (hQeq ▸ List.mem_cons_of_mem w (List.head_mem hQ'ne)))
    · exact hSsub ((hQmem _).mp (hQeq ▸ List.mem_cons_of_mem w (List.getLast_mem hQ'ne)))
  · -- `s = 2`: return `(x₁ :: (LC ++ Q₁), Q₂)`.
    let P₁ := x₁ :: (LC ++ Q₁)
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP12nd : (P₁ ++ Q₂).Nodup := by
      have hbase : (x₁ :: (LC ++ (Q₁ ++ Q₂))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hLC_disj_B x₁ h1' hx₁
          · exact (Finset.notMem_erase x₁ _) ((h12mem x₁).mp h2'),
          List.nodup_append.mpr ⟨hLCnd, h12nd, fun a ha c hc h => by
            subst h; exact hLC_disj_B a ha (hSsub ((h12mem a).mp hc))⟩⟩
      simpa only [P₁, List.cons_append, List.append_assoc] using hbase
    have hP1ch : P₁.IsChain G.Adj := by
      have h2 : (LC ++ Q₁).IsChain G.Adj :=
        isChain_append_adj_of hLCch h1ch (fun _ _ =>
          CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
            (hSsub ((h12mem _).mp (List.mem_append_left _ (List.head_mem h1)))))
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hLCne _), Option.mem_some_iff] at hy
        rw [← hy, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2⟩
    refine ⟨P₁, Q₂, hP1ne, h2, hP12nd, hP1ch, h2ch, fun z => ?_, by simp [P₁], ?_, ?_, ?_⟩
    · simp only [P₁, CoreBlocks.U, List.mem_append, List.mem_cons, Finset.mem_union, hLCmem]
      constructor
      · rintro ((rfl | hzC | hz1) | hz2)
        · exact Or.inl hx₁
        · exact Or.inr hzC
        · exact Or.inl (hSsub ((h12mem z).mp (List.mem_append_left _ hz1)))
        · exact Or.inl (hSsub ((h12mem z).mp (List.mem_append_right _ hz2)))
      · rintro (hzB | hzC)
        · by_cases hzx : z = x₁
          · exact Or.inl (Or.inl hzx)
          · rcases List.mem_append.mp ((h12mem z).mpr (Finset.mem_erase.mpr ⟨hzx, hzB⟩)) with hz1 | hz2
            · exact Or.inl (Or.inr (Or.inr hz1))
            · exact Or.inr hz2
        · exact Or.inl (Or.inr (Or.inl hzC))
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ h1), List.getLast_append_of_ne_nil _ h1]
      exact hSsub ((h12mem _).mp (List.mem_append_left _ (List.getLast_mem h1)))
    · exact hSsub ((h12mem _).mp (List.mem_append_right _ (List.head_mem h2)))
    · exact hSsub ((h12mem _).mp (List.mem_append_right _ (List.getLast_mem h2)))
  · -- `s = 3` with `G.Adj x₁ Q₁.head`: return `(x₁ :: Q₁, Q₂ ++ LC ++ Q₃)`.
    let P₁ := x₁ :: Q₁
    let P₂ := Q₂ ++ LC ++ Q₃
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP2ne : P₂ ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _) _
    have hP12nd : (P₁ ++ P₂).Nodup := by
      have hbase : (x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hLC_disj_B x₁ h1' hx₁
          · exact (Finset.notMem_erase x₁ _) ((h123mem x₁).mp h2'),
          List.nodup_append.mpr ⟨hLCnd, h123nd, fun a ha c hc h => by
            subst h; exact hLC_disj_B a ha (hSsub ((h123mem a).mp hc))⟩⟩
      have hperm : List.Perm (x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))) (P₁ ++ P₂) := by
        have p1 : List.Perm (LC ++ ((Q₁ ++ Q₂) ++ Q₃)) ((Q₁ ++ Q₂) ++ (LC ++ Q₃)) := by
          have := (List.perm_append_comm (l₁ := LC) (l₂ := Q₁ ++ Q₂)).append_right Q₃
          simpa [List.append_assoc] using this
        have p2 := p1.cons x₁
        simpa [P₁, P₂, List.append_assoc] using p2
      exact hperm.nodup hbase
    have hP1ch : P₁.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
      rw [List.head?_eq_some_head h1, Option.mem_some_iff] at hy; exact hy ▸ hx1_Q1h, h1ch⟩
    have hP2ch : P₂.IsChain G.Adj := by
      have h2C : (Q₂ ++ LC).IsChain G.Adj :=
        isChain_append_adj_of h2ch hLCch (fun _ _ =>
          (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) _
            (hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem h2)))))).symm)
      exact isChain_append_adj_of h2C h3ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hLCne]
        exact CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
          (hSsub ((h123mem _).mp (List.mem_append_right _ (List.head_mem h3)))))
    refine ⟨P₁, P₂, hP1ne, hP2ne, hP12nd, hP1ch, hP2ch, fun z => ?_, by simp [P₁], ?_, ?_, ?_⟩
    · simp only [P₁, P₂, CoreBlocks.U, List.mem_append, List.mem_cons, Finset.mem_union, hLCmem]
      constructor
      · rintro ((rfl | hz1) | ((hz2 | hzC) | hz3))
        · exact Or.inl hx₁
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz1))))
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz2))))
        · exact Or.inr hzC
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_right _ hz3)))
      · rintro (hzB | hzC)
        · by_cases hzx : z = x₁
          · exact Or.inl (Or.inl hzx)
          · have hz123 := (h123mem z).mpr (Finset.mem_erase.mpr ⟨hzx, hzB⟩)
            rcases List.mem_append.mp hz123 with hz12 | hz3
            · rcases List.mem_append.mp hz12 with hz1 | hz2
              · exact Or.inl (Or.inr hz1)
              · exact Or.inr (Or.inl (Or.inl hz2))
            · exact Or.inr (Or.inr hz3)
        · exact Or.inr (Or.inl (Or.inr hzC))
    · simp only [P₁, List.getLast_cons h1]
      exact hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem h1))))
    · simp only [P₂, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _),
        List.head_append_of_ne_nil h2]
      exact hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2))))
    · simp only [P₂, List.getLast_append_of_ne_nil _ h3]
      exact hSsub ((h123mem _).mp (List.mem_append_right _ (List.getLast_mem h3)))

/-- **Lemma 3.1(2) (`cover_block_pin2`)**: For any `b ∈ L` and distinct `x₁ ≠ x₂ ∈ B b`, `U b`
partitions into `2` or `3` paths with all endpoints in `B b`, first path starting at `x₁`,
and last path ending at `x₂`! -/
theorem cover_block_pin2 (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ CB.B b) (hx₂ : x₂ ∈ CB.B b) (hx12 : x₁ ≠ x₂) :
    (∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 = x₁ ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 = x₂) ∨
    (∃ (P₁ P₂ P₃ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []) (h3 : P₃ ≠ []),
      (P₁ ++ P₂ ++ P₃).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧ P₃.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ++ P₃ ↔ z ∈ CB.U b) ∧
      P₁.head h1 = x₁ ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b ∧
      P₃.head h3 ∈ CB.B b ∧ P₃.getLast h3 = x₂) := by
  let S := ((CB.B b).erase x₁).erase x₂
  have hScard : 1 ≤ S.card := by
    have := CB.hB_card3 b hb
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx12.symm, hx₂⟩),
      Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨LC, hLCne, hLCnd, hLCch, hLCmem⟩ := clique_chain G (CB.hC_ne b hb) (CB.hC_clq b hb)
  have hLC_disj_B : ∀ u ∈ LC, u ∉ CB.B b := fun u hu huB =>
    Finset.disjoint_left.mp (CB.hBC_disj b hb) huB ((hLCmem u).mp hu)
  have hSsub : S ⊆ CB.B b := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hx₁notS : x₁ ∉ S := fun h => (Finset.notMem_erase x₁ _) (Finset.mem_of_mem_erase h)
  have hx₂notS : x₂ ∉ S := Finset.notMem_erase x₂ _
  rcases CB.pathCover_with_pin_adj hb (Finset.card_pos.mp (by omega)) hSsub hx₁ hx₁notS with
      ⟨Q, hQne, hQnd, hQch, hQmem⟩
    | ⟨Q₁, Q₂, h1, h2, h12nd, h1ch, h2ch, h12mem⟩
    | ⟨Q₁, Q₂, Q₃, h1, h2, h3, h123nd, h1ch, h2ch, h3ch, h123mem, hx1_Q1h⟩
  · -- `s = 1`: 2-path cover `(x₁ :: (LC ++ Q), [x₂])`!
    let P₁ := x₁ :: (LC ++ Q)
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP12nd : (P₁ ++ [x₂]).Nodup := by
      have hbase : (x₂ :: x₁ :: (LC ++ Q)).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1' | h2'
          · exact hx12 h1'.symm
          · rcases List.mem_append.mp h2' with h3' | h4'
            · exact hLC_disj_B x₂ h3' hx₂
            · exact hx₂notS ((hQmem x₂).mp h4'),
          List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_append.mp h with h3' | h4'
            · exact hLC_disj_B x₁ h3' hx₁
            · exact hx₁notS ((hQmem x₁).mp h4'),
            List.nodup_append.mpr ⟨hLCnd, hQnd, fun a ha c hc h => by
              subst h; exact hLC_disj_B a ha (hSsub ((hQmem a).mp hc))⟩⟩⟩
      exact (List.perm_append_comm (l₁ := [x₂]) (l₂ := P₁)).nodup (by simpa [P₁] using hbase)
    have hP1ch : P₁.IsChain G.Adj := by
      have h2 : (LC ++ Q).IsChain G.Adj :=
        isChain_append_adj_of hLCch hQch (fun _ _ =>
          CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _ (hSsub ((hQmem _).mp (List.head_mem hQne))))
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hLCne _), Option.mem_some_iff] at hy
        rw [← hy, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2⟩
    refine Or.inl ⟨P₁, [x₂], hP1ne, List.cons_ne_nil _ _, hP12nd, hP1ch, List.isChain_singleton _, fun z => ?_,
      by simp [P₁], ?_, by simp [hx₂], by simp⟩
    · simp only [P₁, CoreBlocks.U, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, hLCmem]
      constructor
      · rintro ((rfl | hzC | hzQ) | rfl)
        · exact Or.inl hx₁
        · exact Or.inr hzC
        · exact Or.inl (hSsub ((hQmem z).mp hzQ))
        · exact Or.inl hx₂
      · rintro (hzB | hzC)
        · by_cases h1' : z = x₁
          · exact Or.inl (Or.inl h1')
          · by_cases h2' : z = x₂
            · exact Or.inr h2'
            · exact Or.inl (Or.inr (Or.inr ((hQmem z).mpr (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', hzB⟩⟩))))
        · exact Or.inl (Or.inr (Or.inl hzC))
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ hQne), List.getLast_append_of_ne_nil _ hQne]
      exact hSsub ((hQmem _).mp (List.getLast_mem hQne))
  · -- `s = 2`: 3-path cover `(x₁ :: (LC ++ Q₁), Q₂, [x₂])`!
    let P₁ := x₁ :: (LC ++ Q₁)
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP123nd : (P₁ ++ Q₂ ++ [x₂]).Nodup := by
      have hbase : (x₂ :: x₁ :: (LC ++ (Q₁ ++ Q₂))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1' | h2'
          · exact hx12 h1'.symm
          · rcases List.mem_append.mp h2' with h3' | h4'
            · exact hLC_disj_B x₂ h3' hx₂
            · exact hx₂notS ((h12mem x₂).mp h4'),
          List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_append.mp h with h3' | h4'
            · exact hLC_disj_B x₁ h3' hx₁
            · exact hx₁notS ((h12mem x₁).mp h4'),
            List.nodup_append.mpr ⟨hLCnd, h12nd, fun a ha c hc h => by
              subst h; exact hLC_disj_B a ha (hSsub ((h12mem a).mp hc))⟩⟩⟩
      exact (List.perm_append_comm (l₁ := [x₂]) (l₂ := P₁ ++ Q₂)).nodup (by simpa [P₁, List.append_assoc] using hbase)
    have hP1ch : P₁.IsChain G.Adj := by
      have h2' : (LC ++ Q₁).IsChain G.Adj :=
        isChain_append_adj_of hLCch h1ch (fun _ _ =>
          CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
            (hSsub ((h12mem _).mp (List.mem_append_left _ (List.head_mem h1)))))
      exact List.isChain_cons.mpr ⟨fun y hy => by
        rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hLCne _), Option.mem_some_iff] at hy
        rw [← hy, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2'⟩
    refine Or.inr ⟨P₁, Q₂, [x₂], hP1ne, h2, List.cons_ne_nil _ _, hP123nd, hP1ch, h2ch, List.isChain_singleton _,
      fun z => ?_, by simp [P₁], ?_, ?_, ?_, by simp [hx₂], by simp⟩
    · simp only [P₁, CoreBlocks.U, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, hLCmem]
      constructor
      · rintro (((rfl | hzC | hz1) | hz2) | rfl)
        · exact Or.inl hx₁
        · exact Or.inr hzC
        · exact Or.inl (hSsub ((h12mem z).mp (List.mem_append_left _ hz1)))
        · exact Or.inl (hSsub ((h12mem z).mp (List.mem_append_right _ hz2)))
        · exact Or.inl hx₂
      · rintro (hzB | hzC)
        · by_cases h1' : z = x₁
          · exact Or.inl (Or.inl (Or.inl h1'))
          · by_cases h2' : z = x₂
            · exact Or.inr h2'
            · rcases List.mem_append.mp ((h12mem z).mpr (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', hzB⟩⟩)) with hz1 | hz2
              · exact Or.inl (Or.inl (Or.inr (Or.inr hz1)))
              · exact Or.inl (Or.inr hz2)
        · exact Or.inl (Or.inl (Or.inr (Or.inl hzC)))
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ h1), List.getLast_append_of_ne_nil _ h1]
      exact hSsub ((h12mem _).mp (List.mem_append_left _ (List.getLast_mem h1)))
    · exact hSsub ((h12mem _).mp (List.mem_append_right _ (List.head_mem h2)))
    · exact hSsub ((h12mem _).mp (List.mem_append_right _ (List.getLast_mem h2)))
  · -- `s = 3` with `G.Adj x₁ Q₁.head`: 3-path cover `(x₁ :: Q₁, Q₂ ++ LC ++ Q₃, [x₂])`!
    let P₁ := x₁ :: Q₁
    let P₂ := Q₂ ++ LC ++ Q₃
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP2ne : P₂ ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _) _
    have hP123nd : (P₁ ++ P₂ ++ [x₂]).Nodup := by
      have hbase : (x₂ :: x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with h1' | h2'
          · exact hx12 h1'.symm
          · rcases List.mem_append.mp h2' with h3' | h4'
            · exact hLC_disj_B x₂ h3' hx₂
            · exact hx₂notS ((h123mem x₂).mp h4'),
          List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_append.mp h with h3' | h4'
            · exact hLC_disj_B x₁ h3' hx₁
            · exact hx₁notS ((h123mem x₁).mp h4'),
            List.nodup_append.mpr ⟨hLCnd, h123nd, fun a ha c hc h => by
              subst h; exact hLC_disj_B a ha (hSsub ((h123mem a).mp hc))⟩⟩⟩
      have hperm : List.Perm (x₂ :: x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))) (P₁ ++ P₂ ++ [x₂]) := by
        have p1 : List.Perm (LC ++ ((Q₁ ++ Q₂) ++ Q₃)) ((Q₁ ++ Q₂) ++ (LC ++ Q₃)) := by
          have := (List.perm_append_comm (l₁ := LC) (l₂ := Q₁ ++ Q₂)).append_right Q₃
          simpa [List.append_assoc] using this
        have p2 : List.Perm (x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))) (P₁ ++ P₂) := by
          simpa [P₁, P₂, List.append_assoc] using p1.cons x₁
        exact (p2.cons x₂).trans (List.perm_append_comm (l₁ := [x₂]) (l₂ := P₁ ++ P₂))
      exact hperm.nodup hbase
    have hP1ch : P₁.IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
      rw [List.head?_eq_some_head h1, Option.mem_some_iff] at hy; exact hy ▸ hx1_Q1h, h1ch⟩
    have hP2ch : P₂.IsChain G.Adj := by
      have h2C : (Q₂ ++ LC).IsChain G.Adj :=
        isChain_append_adj_of h2ch hLCch (fun _ _ =>
          (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) _
            (hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem h2)))))).symm)
      exact isChain_append_adj_of h2C h3ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hLCne]
        exact CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
          (hSsub ((h123mem _).mp (List.mem_append_right _ (List.head_mem h3)))))
    refine Or.inr ⟨P₁, P₂, [x₂], hP1ne, hP2ne, List.cons_ne_nil _ _, hP123nd, hP1ch, hP2ch, List.isChain_singleton _,
      fun z => ?_, by simp [P₁], ?_, ?_, ?_, by simp [hx₂], by simp⟩
    · simp only [P₁, P₂, CoreBlocks.U, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, hLCmem]
      constructor
      · rintro (((rfl | hz1) | ((hz2 | hzC) | hz3)) | rfl)
        · exact Or.inl hx₁
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz1))))
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz2))))
        · exact Or.inr hzC
        · exact Or.inl (hSsub ((h123mem z).mp (List.mem_append_right _ hz3)))
        · exact Or.inl hx₂
      · rintro (hzB | hzC)
        · by_cases h1' : z = x₁
          · exact Or.inl (Or.inl (Or.inl h1'))
          · by_cases h2' : z = x₂
            · exact Or.inr h2'
            · rcases List.mem_append.mp ((h123mem z).mpr (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', hzB⟩⟩)) with hz12 | hz3
              · rcases List.mem_append.mp hz12 with hz1 | hz2
                · exact Or.inl (Or.inl (Or.inr hz1))
                · exact Or.inl (Or.inr (Or.inl (Or.inl hz2)))
              · exact Or.inl (Or.inr (Or.inr hz3))
        · exact Or.inl (Or.inr (Or.inl (Or.inr hzC)))
    · simp only [P₁, List.getLast_cons h1]
      exact hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem h1))))
    · simp only [P₂, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _),
        List.head_append_of_ne_nil h2]
      exact hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2))))
    · simp only [P₂, List.getLast_append_of_ne_nil _ h3]
      exact hSsub ((h123mem _).mp (List.mem_append_right _ (List.getLast_mem h3)))

/-- **Lemma 3.1(3) (`cover_block_minus1`)**: For any `b ∈ L`, `y ∈ B b`, and `x₁ ∈ B b \ {y}`,
`(U b).erase y` partitions into `1` or `2` paths with all endpoints in `(B b).erase y` and
first path starting at `x₁`! -/
theorem cover_block_minus1 (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {y x₁ : α} (hy : y ∈ CB.B b) (hx₁ : x₁ ∈ CB.B b) (hxy : x₁ ≠ y) :
    (∃ (P₁ : List α) (h1 : P₁ ≠ []),
      P₁.Nodup ∧ P₁.IsChain G.Adj ∧ (∀ z, z ∈ P₁ ↔ z ∈ (CB.U b).erase y) ∧
      P₁.head h1 = x₁ ∧ P₁.getLast h1 ∈ (CB.B b).erase y) ∨
    (∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ (CB.U b).erase y) ∧
      P₁.head h1 = x₁ ∧ P₁.getLast h1 ∈ (CB.B b).erase y ∧
      P₂.head h2 ∈ (CB.B b).erase y ∧ P₂.getLast h2 ∈ (CB.B b).erase y) := by
  -- Identical construction to `cover_block_pin2`, simply dropping `[x₂]` (= `[y]`)!
  let S := ((CB.B b).erase x₁).erase y
  have hScard : 1 ≤ S.card := by
    have := CB.hB_card3 b hb
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx₁]; omega
  obtain ⟨LC, hLCne, hLCnd, hLCch, hLCmem⟩ := clique_chain G (CB.hC_ne b hb) (CB.hC_clq b hb)
  have hLC_disj_B : ∀ u ∈ LC, u ∉ CB.B b := fun u hu huB =>
    Finset.disjoint_left.mp (CB.hBC_disj b hb) huB ((hLCmem u).mp hu)
  have hSsub_er : S ⊆ (CB.B b).erase y := fun z hz =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2⟩
  have hSsub : S ⊆ CB.B b := hSsub_er.trans (Finset.erase_subset _ _)
  have hx₁notS : x₁ ∉ S := fun h => (Finset.notMem_erase x₁ _) (Finset.mem_of_mem_erase h)
  rcases CB.pathCover_with_pin_adj hb (Finset.card_pos.mp (by omega)) hSsub hx₁ hx₁notS with
      ⟨Q, hQne, hQnd, hQch, hQmem⟩
    | ⟨Q₁, Q₂, h1, h2, h12nd, h1ch, h2ch, h12mem⟩
    | ⟨Q₁, Q₂, Q₃, h1, h2, h3, h123nd, h1ch, h2ch, h3ch, h123mem, hx1_Q1h⟩
  · -- `s = 1`: 1-path cover `x₁ :: (LC ++ Q)`!
    let P₁ := x₁ :: (LC ++ Q)
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP1nd : P₁.Nodup := List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_append.mp h with h1' | h2'
      · exact hLC_disj_B x₁ h1' hx₁
      · exact hx₁notS ((hQmem x₁).mp h2'),
      List.nodup_append.mpr ⟨hLCnd, hQnd, fun a ha c hc h => by
        subst h; exact hLC_disj_B a ha (hSsub ((hQmem a).mp hc))⟩⟩
    have hP1ch : P₁.IsChain G.Adj := by
      have h2' : (LC ++ Q).IsChain G.Adj :=
        isChain_append_adj_of hLCch hQch (fun _ _ =>
          CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _ (hSsub ((hQmem _).mp (List.head_mem hQne))))
      exact List.isChain_cons.mpr ⟨fun z hz => by
        rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hLCne _), Option.mem_some_iff] at hz
        rw [← hz, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2'⟩
    refine Or.inl ⟨P₁, hP1ne, hP1nd, hP1ch, fun z => ?_, by simp [P₁], ?_⟩
    · simp only [P₁, CoreBlocks.U, List.mem_cons, List.mem_append, Finset.mem_erase, Finset.mem_union, hLCmem]
      constructor
      · rintro (rfl | hzC | hzQ)
        · exact ⟨hxy, Or.inl hx₁⟩
        · exact ⟨fun h => Finset.disjoint_left.mp (CB.hBC_disj b hb) (h ▸ hy) hzC, Or.inr hzC⟩
        · have hzS := (hQmem z).mp hzQ
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
      · rintro ⟨hzy, hzB | hzC⟩
        · by_cases h1' : z = x₁
          · exact Or.inl h1'
          · exact Or.inr (Or.inr ((hQmem z).mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨h1', hzB⟩⟩)))
        · exact Or.inr (Or.inl hzC)
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ hQne), List.getLast_append_of_ne_nil _ hQne]
      exact hSsub_er ((hQmem _).mp (List.getLast_mem hQne))
  · -- `s = 2`: 2-path cover `(x₁ :: (LC ++ Q₁), Q₂)`!
    let P₁ := x₁ :: (LC ++ Q₁)
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP12nd : (P₁ ++ Q₂).Nodup := by
      have hbase : (x₁ :: (LC ++ (Q₁ ++ Q₂))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hLC_disj_B x₁ h1' hx₁
          · exact hx₁notS ((h12mem x₁).mp h2'),
          List.nodup_append.mpr ⟨hLCnd, h12nd, fun a ha c hc h => by
            subst h; exact hLC_disj_B a ha (hSsub ((h12mem a).mp hc))⟩⟩
      simpa only [P₁, List.cons_append, List.append_assoc] using hbase
    have hP1ch : P₁.IsChain G.Adj := by
      have h2' : (LC ++ Q₁).IsChain G.Adj :=
        isChain_append_adj_of hLCch h1ch (fun _ _ =>
          CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
            (hSsub ((h12mem _).mp (List.mem_append_left _ (List.head_mem h1)))))
      exact List.isChain_cons.mpr ⟨fun z hz => by
        rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hLCne _), Option.mem_some_iff] at hz
        rw [← hz, List.head_append_of_ne_nil hLCne]
        exact (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) x₁ hx₁).symm, h2'⟩
    refine Or.inr ⟨P₁, Q₂, hP1ne, h2, hP12nd, hP1ch, h2ch, fun z => ?_, by simp [P₁], ?_, ?_, ?_⟩
    · simp only [P₁, CoreBlocks.U, List.mem_append, List.mem_cons, Finset.mem_erase, Finset.mem_union, hLCmem]
      constructor
      · rintro ((rfl | hzC | hz1) | hz2)
        · exact ⟨hxy, Or.inl hx₁⟩
        · exact ⟨fun h => Finset.disjoint_left.mp (CB.hBC_disj b hb) (h ▸ hy) hzC, Or.inr hzC⟩
        · have hzS := (h12mem z).mp (List.mem_append_left _ hz1)
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
        · have hzS := (h12mem z).mp (List.mem_append_right _ hz2)
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
      · rintro ⟨hzy, hzB | hzC⟩
        · by_cases h1' : z = x₁
          · exact Or.inl (Or.inl h1')
          · rcases List.mem_append.mp ((h12mem z).mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨h1', hzB⟩⟩)) with hz1 | hz2
            · exact Or.inl (Or.inr (Or.inr hz1))
            · exact Or.inr hz2
        · exact Or.inl (Or.inr (Or.inl hzC))
    · simp only [P₁, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ h1), List.getLast_append_of_ne_nil _ h1]
      exact hSsub_er ((h12mem _).mp (List.mem_append_left _ (List.getLast_mem h1)))
    · exact hSsub_er ((h12mem _).mp (List.mem_append_right _ (List.head_mem h2)))
    · exact hSsub_er ((h12mem _).mp (List.mem_append_right _ (List.getLast_mem h2)))
  · -- `s = 3` with `G.Adj x₁ Q₁.head`: 2-path cover `(x₁ :: Q₁, Q₂ ++ LC ++ Q₃)`!
    let P₁ := x₁ :: Q₁
    let P₂ := Q₂ ++ LC ++ Q₃
    have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
    have hP2ne : P₂ ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _) _
    have hP12nd : (P₁ ++ P₂).Nodup := by
      have hbase : (x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by
          rcases List.mem_append.mp h with h1' | h2'
          · exact hLC_disj_B x₁ h1' hx₁
          · exact hx₁notS ((h123mem x₁).mp h2'),
          List.nodup_append.mpr ⟨hLCnd, h123nd, fun a ha c hc h => by
            subst h; exact hLC_disj_B a ha (hSsub ((h123mem a).mp hc))⟩⟩
      have hperm : List.Perm (x₁ :: (LC ++ (Q₁ ++ Q₂ ++ Q₃))) (P₁ ++ P₂) := by
        have p1 : List.Perm (LC ++ ((Q₁ ++ Q₂) ++ Q₃)) ((Q₁ ++ Q₂) ++ (LC ++ Q₃)) := by
          have := (List.perm_append_comm (l₁ := LC) (l₂ := Q₁ ++ Q₂)).append_right Q₃
          simpa [List.append_assoc] using this
        simpa [P₁, P₂, List.append_assoc] using p1.cons x₁
      exact hperm.nodup hbase
    have hP1ch : P₁.IsChain G.Adj := List.isChain_cons.mpr ⟨fun z hz => by
      rw [List.head?_eq_some_head h1, Option.mem_some_iff] at hz; exact hz ▸ hx1_Q1h, h1ch⟩
    have hP2ch : P₂.IsChain G.Adj := by
      have h2C : (Q₂ ++ LC).IsChain G.Adj :=
        isChain_append_adj_of h2ch hLCch (fun _ _ =>
          (CB.hC_join b hb _ ((hLCmem _).mp (List.head_mem hLCne)) _
            (hSsub ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem h2)))))).symm)
      exact isChain_append_adj_of h2C h3ch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hLCne]
        exact CB.hC_join b hb _ ((hLCmem _).mp (List.getLast_mem hLCne)) _
          (hSsub ((h123mem _).mp (List.mem_append_right _ (List.head_mem h3)))))
    refine Or.inr ⟨P₁, P₂, hP1ne, hP2ne, hP12nd, hP1ch, hP2ch, fun z => ?_, by simp [P₁], ?_, ?_, ?_⟩
    · simp only [P₁, P₂, CoreBlocks.U, List.mem_append, List.mem_cons, Finset.mem_erase, Finset.mem_union, hLCmem]
      constructor
      · rintro ((rfl | hz1) | ((hz2 | hzC) | hz3))
        · exact ⟨hxy, Or.inl hx₁⟩
        · have hzS := (h123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz1))
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
        · have hzS := (h123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz2))
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
        · exact ⟨fun h => Finset.disjoint_left.mp (CB.hBC_disj b hb) (h ▸ hy) hzC, Or.inr hzC⟩
        · have hzS := (h123mem z).mp (List.mem_append_right _ hz3)
          exact ⟨(Finset.mem_erase.mp hzS).1, Or.inl (hSsub hzS)⟩
      · rintro ⟨hzy, hzB | hzC⟩
        · by_cases h1' : z = x₁
          · exact Or.inl (Or.inl h1')
          · rcases List.mem_append.mp ((h123mem z).mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨h1', hzB⟩⟩)) with hz12 | hz3
            · rcases List.mem_append.mp hz12 with hz1 | hz2
              · exact Or.inl (Or.inr hz1)
              · exact Or.inr (Or.inl (Or.inl hz2))
            · exact Or.inr (Or.inr hz3)
        · exact Or.inr (Or.inl (Or.inr hzC))
    · simp only [P₁, List.getLast_cons h1]
      exact hSsub_er ((h123mem _).mp (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem h1))))
    · simp only [P₂, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil h2 _),
        List.head_append_of_ne_nil h2]
      exact hSsub_er ((h123mem _).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2))))
    · simp only [P₂, List.getLast_append_of_ne_nil _ h3]
      exact hSsub_er ((h123mem _).mp (List.mem_append_right _ (List.getLast_mem h3)))

/-! ### Helper: Chaining a Tagged Sequence of Block Subpaths -/

/-- General tagged-block chaining helper: given a nonempty list `S : List (β × List α)` where
each entry `(b, P)` has `b ∈ L`, `P` nonempty chain inside `U b` with endpoints in `B b`,
consecutive tags distinct (`S.IsChain (fun p q => p.1 ≠ q.1)`), and paths within each same block
mutually disjoint (i.e. for every `b ∈ L`, `((S.filter (·.1 = b)).map Prod.snd).flatten.Nodup`),
their concatenation `(S.map Prod.snd).flatten` is a `Nodup` chain in `G`! -/
lemma flatten_coreBlocks_tagged (CB : CoreBlocks (β := β) G)
    (S : List (β × List α)) (hSne : S ≠ [])
    (hSinL : ∀ p ∈ S, p.1 ∈ CB.L)
    (hSch : S.IsChain (fun p q => p.1 ≠ q.1))
    (hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
      (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1)
    (hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup) :
    ∃ hflat : (S.map Prod.snd).flatten ≠ [],
      (S.map Prod.snd).flatten.Nodup ∧
      (S.map Prod.snd).flatten.IsChain G.Adj ∧
      (∀ z, z ∈ (S.map Prod.snd).flatten ↔ ∃ p ∈ S, z ∈ p.2) ∧
      (S.map Prod.snd).flatten.head hflat = (S.head hSne).2.head (hP _ (List.head_mem hSne)).choose ∧
      (S.map Prod.snd).flatten.getLast hflat = (S.getLast hSne).2.getLast (hP _ (List.getLast_mem hSne)).choose := by
  -- Prove `IsChain`, `head`, `getLast` by induction on `S`, and `Nodup` from `hBlockNd` + `hU_disj`!
  have hchain : ∃ hflat : (S.map Prod.snd).flatten ≠ [],
      (S.map Prod.snd).flatten.IsChain G.Adj ∧
      (S.map Prod.snd).flatten.head hflat = (S.head hSne).2.head (hP _ (List.head_mem hSne)).choose ∧
      (S.map Prod.snd).flatten.getLast hflat = (S.getLast hSne).2.getLast (hP _ (List.getLast_mem hSne)).choose := by
    induction S with
    | nil => exact (hSne rfl).elim
    | cons p t ih =>
      obtain ⟨hp_ne, hp_ch, _, hp_h, hp_l⟩ := hP p List.mem_cons_self
      cases t with
      | nil => exact ⟨by simpa using hp_ne, by simpa using hp_ch, by simp, by simp⟩
      | cons q ts =>
        have ⟨hpq, ht_ch⟩ := List.isChain_cons_cons.mp hSch
        obtain ⟨hflat_t, hch_t, hh_t, hl_t⟩ := ih (List.cons_ne_nil q ts)
          (fun x hx => hSinL x (List.mem_cons_of_mem p hx)) ht_ch
          (fun x hx => hP x (List.mem_cons_of_mem p hx))
          (fun b hb => by
            have h1 := hBlockNd b hb
            by_cases hpb : p.1 = b
            · rw [List.filter_cons, decide_eq_true hpb] at h1
              simp only [↓reduceIte, List.map_cons, List.flatten_cons] at h1
              exact (List.nodup_append.mp h1).2.1
            · rw [List.filter_cons, decide_eq_false hpb] at h1
              exact h1)
        have hq_spec := hP q (List.mem_cons_of_mem p List.mem_cons_self)
        have hjoin : G.Adj (p.2.getLast hp_ne) (((q :: ts).map Prod.snd).flatten.head hflat_t) := by
          rw [hh_t]
          exact CB.hB_cross p.1 (hSinL p List.mem_cons_self) q.1
            (hSinL q (List.mem_cons_of_mem p List.mem_cons_self)) hpq _ hp_l _ hq_spec.choose_spec.2.2.1
        have hch_all : (p.2 ++ ((q :: ts).map Prod.snd).flatten).IsChain G.Adj :=
          isChain_append_adj_of hp_ch hch_t (fun _ _ => hjoin)
        refine ⟨List.append_ne_nil_of_left_ne_nil hp_ne _, hch_all, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.head_append_of_ne_nil hp_ne, List.head_cons]
        · have hne_all : p.2 ++ ((q :: ts).map Prod.snd).flatten ≠ [] :=
            List.append_ne_nil_of_left_ne_nil hp_ne _
          have hgl : (p.2 ++ ((q :: ts).map Prod.snd).flatten).getLast hne_all =
              ((q :: ts).map Prod.snd).flatten.getLast hflat_t :=
            List.getLast_append_of_ne_nil hne_all hflat_t
          exact hgl.trans (by simpa only [List.getLast_cons (List.cons_ne_nil q ts)] using hl_t)
  -- Prove `Nodup` by induction on `S` (no `hSch` needed!).
  have hnodup : ∀ (T : List (β × List α)),
      (∀ p ∈ T, p.1 ∈ CB.L) →
      (∀ p ∈ T, ∀ z ∈ p.2, z ∈ CB.U p.1) →
      (∀ b ∈ CB.L, ((T.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup) →
      (T.map Prod.snd).flatten.Nodup := by
    intro T; induction T with
    | nil => intro _ _ _; exact List.nodup_nil
    | cons p t ih =>
      intro htL htU htNd
      have hpL := htL p List.mem_cons_self
      have hp_filt := htNd p.1 hpL
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons] at hp_filt
      have ⟨hpNd, _, hdisj_same⟩ := List.nodup_append.mp hp_filt
      have ht_nd : (t.map Prod.snd).flatten.Nodup := ih
        (fun x hx => htL x (List.mem_cons_of_mem p hx))
        (fun x hx => htU x (List.mem_cons_of_mem p hx))
        (fun b hb => by
          have hb_nd := htNd b hb
          by_cases hpb : p.1 = b
          · simp only [List.filter_cons, hpb, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons] at hb_nd
            exact (List.nodup_append.mp hb_nd).2.1
          · simp only [List.filter_cons, decide_eq_false hpb, Bool.false_eq_true, ↓reduceIte] at hb_nd
            exact hb_nd)
      simp only [List.map_cons, List.flatten_cons]
      refine List.nodup_append.mpr ⟨hpNd, ht_nd, fun a ha c hc hac => ?_⟩
      subst hac
      rw [List.mem_flatten] at hc
      obtain ⟨L', hL'map, haL'⟩ := hc
      obtain ⟨q, hqt, rfl⟩ := List.mem_map.mp hL'map
      by_cases hpq : q.1 = p.1
      · apply hdisj_same a ha a _ rfl
        rw [List.mem_flatten]
        exact ⟨q.2, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqt, decide_eq_true hpq⟩, rfl⟩, haL'⟩
      · exact Finset.disjoint_left.mp (CB.hU_disj p.1 hpL q.1 (htL q (List.mem_cons_of_mem p hqt)) (Ne.symm hpq))
          (htU p List.mem_cons_self a ha) (htU q (List.mem_cons_of_mem p hqt) a haL')
  obtain ⟨hflat, hch, hh, hl⟩ := hchain
  refine ⟨hflat, hnodup S hSinL (fun p hp => (hP p hp).choose_spec.2.1) hBlockNd, hch, fun z => ?_, hh, hl⟩
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨L', ⟨p, hp, rfl⟩, hz⟩; exact ⟨p, hp, hz⟩
  · rintro ⟨p, hp, hz⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, hz⟩

/-- Helper: Any `b ∈ L` admits a default exact 2-path cover `(P₁, P₂)` of `U b` with endpoints in `B b`. -/
private lemma cover_block_exact2_any (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L) :
    ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 ∈ CB.B b ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := CB.hB_card3 b hb; omega : 0 < (CB.B b).card)
  obtain ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb hx
  exact ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1 ▸ hx, hl1, hh2, hl2⟩

omit [DecidableEq α] [DecidableEq β] in
/-- Helper: Tag a nodup list of blocks `bs` (each in `L`) with a function `f : β → List α`
producing a tagged list `bs.map (fun b => (b, f b))` that is a `≠`-chain! -/
private lemma isChain_ne_map_tag {bs : List β} (hnd : bs.Nodup) (f : β → List α) :
    (bs.map (fun b => (b, f b))).IsChain (fun p q => p.1 ≠ q.1) := by
  induction bs with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    have ⟨han, htnd⟩ := List.nodup_cons.mp hnd
    cases t with
    | nil => exact List.isChain_singleton _
    | cons c s =>
      have hac : a ≠ c := fun h => han (h ▸ List.mem_cons_self)
      exact List.isChain_cons_cons.mpr ⟨hac, ih htnd⟩

omit [DecidableEq α] in
/-- Helper: Filter of `bs.map (fun b => (b, f b))` for a specific `b` when `bs.Nodup`. -/
private lemma filter_map_tag_nodup {bs : List β} (hnd : bs.Nodup) (f : β → List α) (b : β) :
    ((bs.map (fun x => (x, f x))).filter (fun p => decide (p.1 = b))).map Prod.snd =
      if b ∈ bs then [f b] else [] := by
  induction bs with
  | nil => simp
  | cons a t ih =>
    have ⟨han, htnd⟩ := List.nodup_cons.mp hnd
    by_cases hab : a = b
    · subst hab
      have hnot : a ∉ t := han
      simp only [List.map_cons, List.filter_cons, decide_true, ↓reduceIte, List.mem_cons, true_or]
      rw [ih htnd]; simp [hnot]
    · simp only [List.map_cons, List.filter_cons, decide_eq_false hab, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, Ne.symm hab, false_or]
      exact ih htnd

/-! ### Lemma 3.2: Closed-Form Hamiltonian Paths of `B_all` and `B_all \ {y}` -/

/-- **Lemma 3.2(1) (`ham_path_B_all_pin1`)**: For any `b₁ ∈ L` and `x₁ ∈ B b₁`, `B_all` has a
Hamiltonian path starting at `x₁` (and ending in `B_hi`). -/
theorem ham_path_B_all_pin1 (CB : CoreBlocks (β := β) G) {b₁ : β} (hb₁ : b₁ ∈ CB.L)
    {x₁ : α} (hx₁ : x₁ ∈ CB.B b₁) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all) ∧ P.head hP = x₁ := by
  classical
  let rest : List β := (CB.L.erase b₁).toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hrest_ne : rest ≠ [] := by
    have hcard : 2 ≤ (CB.L.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; have := CB.hL3; omega
    obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp (by omega : 0 < (CB.L.erase b₁).card)
    intro h0; have hm : b₂ ∈ rest := Finset.mem_toList.mpr hb₂; rw [h0] at hm; exact List.not_mem_nil hm
  let bs : List β := b₁ :: rest
  have hbs_nd : bs.Nodup := List.nodup_cons.mpr ⟨fun h => (Finset.notMem_erase b₁ _) (Finset.mem_toList.mp h), hrest_nd⟩
  have hbs_mem : ∀ b, b ∈ bs ↔ b ∈ CB.L := fun b => by
    simp only [bs, rest, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, h⟩); exact hb₁; exact h
    · intro hbL; by_cases h : b = b₁; exact Or.inl h; exact Or.inr ⟨h, hbL⟩
  -- Choose 2-path cover `(f1 b, f2 b)` for every `b ∈ L`, pinning `(f1 b₁).head = x₁`!
  have hcov : ∀ b ∈ CB.L, ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 ∈ CB.B b ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b ∧
      (b = b₁ → P₁.head h1 = x₁) := fun b hb => by
    by_cases h : b = b₁
    · subst h
      obtain ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb₁ hx₁
      exact ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1 ▸ hx₁, hl1, hh2, hl2, fun _ => hh1⟩
    · obtain ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_any hb
      exact ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2, fun h' => (h h').elim⟩
  let f1 : β → List α := fun b => if hb : b ∈ CB.L then (hcov b hb).choose else []
  let f2 : β → List α := fun b => if hb : b ∈ CB.L then (hcov b hb).choose_spec.choose else []
  have hspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
      (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
      (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
      (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
      (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b ∧
      (b = b₁ → (f1 b).head h1 = x₁) := fun b hb => by
    have := (hcov b hb).choose_spec.choose_spec
    simpa only [f1, f2, hb, ↓reduceDIte] using this
  let S : List (β × List α) := bs.map (fun b => (b, f1 b)) ++ bs.map (fun b => (b, f2 b))
  have hSne : S ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hSch : S.IsChain (fun p q => p.1 ≠ q.1) := by
    have hch1 := isChain_ne_map_tag hbs_nd f1
    have hch2 := isChain_ne_map_tag hbs_nd f2
    refine List.isChain_append.mpr ⟨hch1, hch2, fun a ha c hc => ?_⟩
    have hne1 : bs.map (fun b => (b, f1 b)) ≠ [] := List.cons_ne_nil _ _
    have hne2 : bs.map (fun b => (b, f2 b)) ≠ [] := List.cons_ne_nil _ _
    rw [Option.mem_def, List.getLast?_eq_some_getLast hne1, Option.some.injEq] at ha
    rw [Option.mem_def, List.head?_eq_some_head hne2, Option.some.injEq] at hc
    subst ha hc
    have hlast_mem : (bs.getLast (List.cons_ne_nil _ _)) ∈ rest := by
      simp only [bs, List.getLast_cons hrest_ne]; exact List.getLast_mem hrest_ne
    have hne_b1 : bs.getLast (List.cons_ne_nil _ _) ≠ b₁ := fun h =>
      (Finset.notMem_erase b₁ _) (Finset.mem_toList.mp (h ▸ hlast_mem))
    have hhd_bs : bs.head (List.cons_ne_nil _ _) = b₁ := rfl
    simpa [List.getLast_map, List.head_map, hhd_bs] using hne_b1
  have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
    rcases List.mem_append.mp hp with h | h <;>
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h; exact (hbs_mem b).mp hb
  have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
      (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, _, _, hch1, _, hmem, hh1, hl1, _, _, _⟩ := hspec b ((hbs_mem b).mp hb)
      exact ⟨h1, hch1, fun z hz => (hmem z).mp (List.mem_append_left _ hz), hh1, hl1⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, h2, _, _, hch2, hmem, _, _, hh2, hl2, _⟩ := hspec b ((hbs_mem b).mp hb)
      exact ⟨h2, hch2, fun z hz => (hmem z).mp (List.mem_append_right _ hz), hh2, hl2⟩
  have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
    have hb_bs : b ∈ bs := (hbs_mem b).mpr hb
    simp only [S, List.filter_append, List.map_append, List.flatten_append,
      filter_map_tag_nodup hbs_nd f1 b, filter_map_tag_nodup hbs_nd f2 b, hb_bs, ↓reduceIte,
      List.flatten_singleton]
    exact (hspec b hb).choose_spec.choose_spec.1
  obtain ⟨hflat, hnd, hch, hmem, hh, _⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
  refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_⟩
  · rw [hmem z]
    simp only [CoreBlocks.B_all, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hzp⟩
      exact ⟨p.1, hSinL p hp, (hP p hp).choose_spec.2.1 z hzp⟩
    · rintro ⟨b, hb, hzU⟩
      have hb_bs := (hbs_mem b).mpr hb
      rcases List.mem_append.mp ((hspec b hb).choose_spec.choose_spec.2.2.2.1 z |>.mpr hzU) with hz1 | hz2
      · exact ⟨(b, f1 b), List.mem_append_left _ (List.mem_map.mpr ⟨b, hb_bs, rfl⟩), hz1⟩
      · exact ⟨(b, f2 b), List.mem_append_right _ (List.mem_map.mpr ⟨b, hb_bs, rfl⟩), hz2⟩
  · rw [hh]
    have hhead_S : S.head hSne = (b₁, f1 b₁) := by simp [S, bs]
    have h1 := (hspec b₁ hb₁).choose_spec.choose_spec.2.2.2.2.2.2.2.2 rfl
    simpa only [hhead_S] using h1

/-- **Lemma 3.2(2) (`ham_path_B_all_pin2`)**: For any `b₁, b₂ ∈ L` and distinct `x₁ ∈ B b₁`,
`x₂ ∈ B b₂` (`x₁ ≠ x₂`), `B_all` has a Hamiltonian path from `x₁` to `x₂`! -/
theorem ham_path_B_all_pin2 (CB : CoreBlocks (β := β) G)
    {b₁ b₂ : β} (hb₁ : b₁ ∈ CB.L) (hb₂ : b₂ ∈ CB.L)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ CB.B b₁) (hx₂ : x₂ ∈ CB.B b₂) (hx12 : x₁ ≠ x₂) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all) ∧
      P.head hP = x₁ ∧ P.getLast hP = x₂ := by
  classical
  by_cases hb12 : b₁ = b₂
  · -- Same block `b₁ = b₂`: use `cover_block_pin2` on `b₁` (2 or 3 paths) and interleave with `L.erase b₁` (`≥ 2` blocks)!
    subst hb12
    let rest : List β := (CB.L.erase b₁).toList
    have hrest_nd : rest.Nodup := Finset.nodup_toList _
    have hrest_card : 2 ≤ rest.length := by
      have hlen : rest.length = (CB.L.erase b₁).card := Finset.length_toList _
      rw [Finset.card_erase_of_mem hb₁] at hlen; have := CB.hL3; omega
    have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hrest_hl : rest.head hrest_ne ≠ rest.getLast hrest_ne := by
      rcases List.exists_cons_of_ne_nil hrest_ne with ⟨r0, rt, hreq⟩
      have ⟨hr0n, _⟩ := List.nodup_cons.mp (hreq ▸ hrest_nd)
      have hrt_ne : rt ≠ [] := by intro h0; rw [hreq, h0] at hrest_card; simp at hrest_card
      intro heq; apply hr0n
      have : r0 = rt.getLast hrt_ne := by simpa [hreq, List.getLast_cons hrt_ne] using heq
      rw [this]; exact List.getLast_mem hrt_ne
    have hrest_inL : ∀ b ∈ rest, b ∈ CB.L := fun b hb => Finset.mem_of_mem_erase (Finset.mem_toList.mp hb)
    have hrest_neb1 : ∀ b ∈ rest, b ≠ b₁ := fun b hb => (Finset.mem_erase.mp (Finset.mem_toList.mp hb)).1
    let f1 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose else []
    let f2 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose_spec.choose else []
    have hfspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
        (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
        (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
        (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
        (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b := fun b hb => by
      simpa only [f1, f2, hb, ↓reduceDIte] using (CB.cover_block_exact2_any hb).choose_spec.choose_spec
    let M1 := rest.map (fun b => (b, f1 b))
    let M2 := rest.map (fun b => (b, f2 b))
    have hM1ne : M1 ≠ [] := by simp [M1, hrest_ne]
    have hM2ne : M2 ≠ [] := by simp [M2, hrest_ne]
    have hM12ch : (M1 ++ M2).IsChain (fun p q => p.1 ≠ q.1) := by
      refine List.isChain_append.mpr ⟨isChain_ne_map_tag hrest_nd f1, isChain_ne_map_tag hrest_nd f2, fun a ha c hc => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hM1ne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hM2ne, Option.some.injEq] at hc
      subst ha hc
      simpa [M1, M2, List.getLast_map, List.head_map] using hrest_hl.symm
    rcases CB.cover_block_pin2 hb₁ hx₁ hx₂ hx12 with
        ⟨P₁, P₂, h1, h2, h12nd, h1ch, h2ch, h12mem, hh1, hl1, hh2, hl2⟩
      | ⟨P₁, P₂, P₃, h1, h2, h3, h123nd, h1ch, h2ch, h3ch, h123mem, hh1, hl1, hh2, hl2, hh3, hl3⟩
    · -- `p₁ = 2`: `(b₁, P₁) :: (M1 ++ M2 ++ [(b₁, P₂)])`!
      let S : List (β × List α) := (b₁, P₁) :: ((M1 ++ M2) ++ [(b₁, P₂)])
      have hSne : S ≠ [] := List.cons_ne_nil _ _
      have hSch : S.IsChain (fun p q => p.1 ≠ q.1) := by
        have htail : ((M1 ++ M2) ++ [(b₁, P₂)]).IsChain (fun p q => p.1 ≠ q.1) :=
          List.isChain_append.mpr ⟨hM12ch, List.isChain_singleton _, fun a ha c hc => by
            rw [Option.mem_def, List.getLast?_eq_some_getLast (List.append_ne_nil_of_right_ne_nil _ hM2ne), Option.some.injEq] at ha
            rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hc
            subst ha hc
            have : (M1 ++ M2).getLast (List.append_ne_nil_of_right_ne_nil _ hM2ne) = (rest.getLast hrest_ne, f2 (rest.getLast hrest_ne)) := by
              rw [List.getLast_append_of_ne_nil _ hM2ne]; simp [M2, List.getLast_map]
            rw [this]; exact hrest_neb1 _ (List.getLast_mem hrest_ne)⟩
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, htail⟩
        have hne : (M1 ++ M2) ++ [(b₁, P₂)] ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hM1ne _) _
        rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hq
        rw [← hq, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hM1ne _), List.head_append_of_ne_nil hM1ne]
        simpa [M1, List.head_map] using (hrest_neb1 _ (List.head_mem hrest_ne)).symm
      have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb₁
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · rcases List.mem_append.mp hp2 with hm1 | hm2 <;>
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ‹_›; exact hrest_inL b hb
          · rw [List.mem_singleton.mp hp3]; exact hb₁
      have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
          (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨h1, h1ch, fun z hz => (h12mem z).mp (List.mem_append_left _ hz), hh1 ▸ hx₁, hl1⟩
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · rcases List.mem_append.mp hp2 with hm1 | hm2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              obtain ⟨hf1, _, _, hcf1, _, hmf, hhf1, hlf1, _, _⟩ := hfspec b (hrest_inL b hb)
              exact ⟨hf1, hcf1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hhf1, hlf1⟩
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
              obtain ⟨_, hf2, _, _, hcf2, hmf, _, _, hhf2, hlf2⟩ := hfspec b (hrest_inL b hb)
              exact ⟨hf2, hcf2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hhf2, hlf2⟩
          · rw [List.mem_singleton.mp hp3]
            exact ⟨h2, h2ch, fun z hz => (h12mem z).mp (List.mem_append_right _ hz), hh2, hl2 ▸ hx₂⟩
      have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
        by_cases hbb1 : b = b₁
        · subst b
          have hnot : b₁ ∉ rest := fun h => hrest_neb1 b₁ h rfl
          simp only [S, M1, M2, List.filter_cons, decide_true, ↓reduceIte, List.filter_append,
            List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₁, filter_map_tag_nodup hrest_nd f2 b₁, hnot,
            List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact h12nd
        · have hmemr : b ∈ rest := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbb1, hb⟩)
          have hne : decide (b₁ = b) = false := decide_eq_false (Ne.symm hbb1)
          simp only [S, M1, M2, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_append,
            List.map_append, List.flatten_append, filter_map_tag_nodup hrest_nd f1 b,
            filter_map_tag_nodup hrest_nd f2 b, hmemr, List.filter_nil,
            List.flatten_singleton, List.append_nil]
          exact (hfspec b hb).choose_spec.choose_spec.1
      obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
      refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
      · rw [hmem z]; simp only [CoreBlocks.B_all, Finset.mem_biUnion]
        constructor
        · rintro ⟨p, hp, hzp⟩; exact ⟨p.1, hSinL p hp, (hP p hp).choose_spec.2.1 z hzp⟩
        · rintro ⟨b, hb, hzU⟩
          by_cases hbb1 : b = b₁
          · subst b
            rcases List.mem_append.mp ((h12mem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b₁, P₁), List.mem_cons_self, hz1⟩
            · exact ⟨(b₁, P₂), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), hz2⟩
          · have hbr : b ∈ rest := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbb1, hb⟩)
            rcases List.mem_append.mp ((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z |>.mpr hzU) with hz1 | hz2
            · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
            · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz2⟩
      · rw [hh]; simp [S, hh1]
      · rw [hl]; have hlast : S.getLast hSne = (b₁, P₂) := by simp [S]
        simpa only [hlast] using hl2
    · -- `p₁ = 3`: `(b₁, P₁) :: (M1 ++ (b₁, P₂) :: (M2 ++ [(b₁, P₃)]))`!
      let S : List (β × List α) := (b₁, P₁) :: (M1 ++ (b₁, P₂) :: (M2 ++ [(b₁, P₃)]))
      have hSne : S ≠ [] := List.cons_ne_nil _ _
      have hSch : S.IsChain (fun p q => p.1 ≠ q.1) := by
        have hM2_P3 : (M2 ++ [(b₁, P₃)]).IsChain (fun p q => p.1 ≠ q.1) :=
          List.isChain_append.mpr ⟨isChain_ne_map_tag hrest_nd f2, List.isChain_singleton _, fun a ha c hc => by
            rw [Option.mem_def, List.getLast?_eq_some_getLast hM2ne, Option.some.injEq] at ha
            rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hc
            subst ha hc; simpa [M2, List.getLast_map] using hrest_neb1 _ (List.getLast_mem hrest_ne)⟩
        have hP2_rest : ((b₁, P₂) :: (M2 ++ [(b₁, P₃)])).IsChain (fun p q => p.1 ≠ q.1) :=
          List.isChain_cons.mpr ⟨fun q hq => by
            rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hM2ne _), Option.mem_some_iff] at hq
            rw [← hq, List.head_append_of_ne_nil hM2ne]
            simpa [M2, List.head_map] using (hrest_neb1 _ (List.head_mem hrest_ne)).symm, hM2_P3⟩
        have hM1_rest : (M1 ++ (b₁, P₂) :: (M2 ++ [(b₁, P₃)])).IsChain (fun p q => p.1 ≠ q.1) :=
          List.isChain_append.mpr ⟨isChain_ne_map_tag hrest_nd f1, hP2_rest, fun a ha c hc => by
            rw [Option.mem_def, List.getLast?_eq_some_getLast hM1ne, Option.some.injEq] at ha
            rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hc
            subst ha hc; simpa [M1, List.getLast_map] using hrest_neb1 _ (List.getLast_mem hrest_ne)⟩
        exact List.isChain_cons.mpr ⟨fun q hq => by
          rw [List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hM1ne _), Option.mem_some_iff] at hq
          rw [← hq, List.head_append_of_ne_nil hM1ne]
          simpa [M1, List.head_map] using (hrest_neb1 _ (List.head_mem hrest_ne)).symm, hM1_rest⟩
      have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb₁
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact hrest_inL b hb
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hb₁
            · rcases List.mem_append.mp hp3 with hm2 | hp4
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact hrest_inL b hb
              · rw [List.mem_singleton.mp hp4]; exact hb₁
      have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
          (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨h1, h1ch, fun z hz => (h123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz)), hh1 ▸ hx₁, hl1⟩
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨hf1, _, _, hcf1, _, hmf, hhf1, hlf1, _, _⟩ := hfspec b (hrest_inL b hb)
            exact ⟨hf1, hcf1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hhf1, hlf1⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact ⟨h2, h2ch, fun z hz => (h123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz)), hh2, hl2⟩
            · rcases List.mem_append.mp hp3 with hm2 | hp4
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                obtain ⟨_, hf2, _, _, hcf2, hmf, _, _, hhf2, hlf2⟩ := hfspec b (hrest_inL b hb)
                exact ⟨hf2, hcf2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hhf2, hlf2⟩
              · rw [List.mem_singleton.mp hp4]
                exact ⟨h3, h3ch, fun z hz => (h123mem z).mp (List.mem_append_right _ hz), hh3, hl3 ▸ hx₂⟩
      have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
        by_cases hbb1 : b = b₁
        · subst b
          have hnot : b₁ ∉ rest := fun h => hrest_neb1 b₁ h rfl
          simp only [S, M1, M2, List.filter_cons, decide_true, ↓reduceIte, List.filter_append,
            List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₁, filter_map_tag_nodup hrest_nd f2 b₁, hnot,
            List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          simpa [List.append_assoc] using h123nd
        · have hmemr : b ∈ rest := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbb1, hb⟩)
          have hne : decide (b₁ = b) = false := decide_eq_false (Ne.symm hbb1)
          simp only [S, M1, M2, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_append,
            List.map_append, List.flatten_append, filter_map_tag_nodup hrest_nd f1 b,
            filter_map_tag_nodup hrest_nd f2 b, hmemr, List.filter_nil,
            List.flatten_singleton, List.append_nil]
          exact (hfspec b hb).choose_spec.choose_spec.1
      obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
      refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
      · rw [hmem z]; simp only [CoreBlocks.B_all, Finset.mem_biUnion]
        constructor
        · rintro ⟨p, hp, hzp⟩; exact ⟨p.1, hSinL p hp, (hP p hp).choose_spec.2.1 z hzp⟩
        · rintro ⟨b, hb, hzU⟩
          by_cases hbb1 : b = b₁
          · subst b
            rcases List.mem_append.mp ((h123mem z).mpr hzU) with hz12 | hz3
            · rcases List.mem_append.mp hz12 with hz1 | hz2
              · exact ⟨(b₁, P₁), List.mem_cons_self, hz1⟩
              · exact ⟨(b₁, P₂), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hz2⟩
            · exact ⟨(b₁, P₃), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))), hz3⟩
          · have hbr : b ∈ rest := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbb1, hb⟩)
            rcases List.mem_append.mp ((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z |>.mpr hzU) with hz1 | hz2
            · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)), hz1⟩
            · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))), hz2⟩
      · rw [hh]; simp [S, hh1]
      · rw [hl]; have hlast : S.getLast hSne = (b₁, P₃) := by simp [S]
        simpa only [hlast] using hl3
  · -- Distinct blocks `b₁ ≠ b₂`: order `bs = b₁ :: mid ++ [b₂]` (`|mid| ≥ 1`) and use exact 2-path covers!
    let mid : List β := ((CB.L.erase b₁).erase b₂).toList
    have hmid_nd : mid.Nodup := Finset.nodup_toList _
    have hmid_ne : mid ≠ [] := by
      have hcard : 1 ≤ ((CB.L.erase b₁).erase b₂).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hb12, hb₂⟩), Finset.card_erase_of_mem hb₁]
        have := CB.hL3; omega
      obtain ⟨b₃, hb₃⟩ := Finset.card_pos.mp (by omega : 0 < ((CB.L.erase b₁).erase b₂).card)
      intro h0; have hm : b₃ ∈ mid := Finset.mem_toList.mpr hb₃; rw [h0] at hm; exact List.not_mem_nil hm
    let bs : List β := b₁ :: (mid ++ [b₂])
    have hbs_nd : bs.Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,
        List.nodup_append.mpr ⟨hmid_nd, List.nodup_singleton b₂, fun a ha c hc h => by
          subst h; exact (Finset.notMem_erase b₂ _) (Finset.mem_toList.mp (List.mem_singleton.mp hc ▸ ha))⟩⟩
      rcases List.mem_append.mp h with h1 | h2
      · exact (Finset.notMem_erase b₁ _) (Finset.mem_of_mem_erase (Finset.mem_toList.mp h1))
      · exact hb12 (List.mem_singleton.mp h2)
    have hbs_mem : ∀ b, b ∈ bs ↔ b ∈ CB.L := fun b => by
      simp only [bs, mid, List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_erase, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | ⟨_, _, h⟩ | rfl); exact hb₁; exact h; exact hb₂
      · intro hbL
        by_cases h1 : b = b₁; exact Or.inl h1
        by_cases h2 : b = b₂; exact Or.inr (Or.inr h2)
        exact Or.inr (Or.inl ⟨h2, h1, hbL⟩)
    -- Choose `(f1 b, f2 b)` pinning `(f1 b₁).head = x₁` and `(f2 b₂).getLast = x₂` (by reversing `cover_block_exact2_pin1` at `x₂`!).
    have hcov : ∀ b ∈ CB.L, ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
        (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
        (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
        P₁.head h1 ∈ CB.B b ∧ P₁.getLast h1 ∈ CB.B b ∧
        P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b ∧
        (b = b₁ → P₁.head h1 = x₁) ∧ (b = b₂ → P₂.getLast h2 = x₂) := fun b hb => by
      by_cases h1' : b = b₁
      · subst h1'
        obtain ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb₁ hx₁
        exact ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1 ▸ hx₁, hl1, hh2, hl2, fun _ => hh1, fun h => (hb12 h).elim⟩
      · by_cases h2' : b = b₂
        · subst h2'
          obtain ⟨Q₁, Q₂, hq1, hq2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb₂ hx₂
          have hrev_nd : (Q₂ ++ Q₁.reverse).Nodup :=
            ((List.perm_append_comm (l₁ := Q₁) (l₂ := Q₂)).trans (List.Perm.append_left Q₂ (List.reverse_perm Q₁).symm)).nodup hnd
          refine ⟨Q₂, Q₁.reverse, hq2, List.reverse_ne_nil_iff.mpr hq1, hrev_nd, hch2, isChain_reverse_of hch1,
            fun z => by rw [← hmem z]; simp [List.mem_append, List.mem_reverse, or_comm],
            hh2, hl2, by rw [List.head_reverse]; exact hl1, by rw [List.getLast_reverse, hh1]; exact hx₂,
            fun h => (h1' h).elim, fun _ => by rw [List.getLast_reverse]; exact hh1⟩
        · obtain ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_any hb
          exact ⟨P₁, P₂, h1, h2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2, fun h => (h1' h).elim, fun h => (h2' h).elim⟩
    let f1 : β → List α := fun b => if hb : b ∈ CB.L then (hcov b hb).choose else []
    let f2 : β → List α := fun b => if hb : b ∈ CB.L then (hcov b hb).choose_spec.choose else []
    have hspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
        (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
        (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
        (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
        (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b ∧
        (b = b₁ → (f1 b).head h1 = x₁) ∧ (b = b₂ → (f2 b).getLast h2 = x₂) := fun b hb => by
      simpa only [f1, f2, hb, ↓reduceDIte] using (hcov b hb).choose_spec.choose_spec
    let S : List (β × List α) := bs.map (fun b => (b, f1 b)) ++ bs.map (fun b => (b, f2 b))
    have hSne : S ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hSch : S.IsChain (fun p q => p.1 ≠ q.1) := by
      refine List.isChain_append.mpr ⟨isChain_ne_map_tag hbs_nd f1, isChain_ne_map_tag hbs_nd f2, fun a ha c hc => ?_⟩
      have hne1 : bs.map (fun b => (b, f1 b)) ≠ [] := List.cons_ne_nil _ _
      have hne2 : bs.map (fun b => (b, f2 b)) ≠ [] := List.cons_ne_nil _ _
      rw [Option.mem_def, List.getLast?_eq_some_getLast hne1, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hne2, Option.some.injEq] at hc
      subst ha hc
      have hhd_bs : bs.head (List.cons_ne_nil _ _) = b₁ := rfl
      have hlast_bs : bs.getLast (List.cons_ne_nil _ _) = b₂ := by simp [bs]
      simpa [List.getLast_map, List.head_map, hhd_bs, hlast_bs] using Ne.symm hb12
    have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
      rcases List.mem_append.mp hp with h | h <;>
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h; exact (hbs_mem b).mp hb
    have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        obtain ⟨h1, _, _, hch1, _, hmem, hh1, hl1, _, _, _, _⟩ := hspec b ((hbs_mem b).mp hb)
        exact ⟨h1, hch1, fun z hz => (hmem z).mp (List.mem_append_left _ hz), hh1, hl1⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        obtain ⟨_, h2, _, _, hch2, hmem, _, _, hh2, hl2, _, _⟩ := hspec b ((hbs_mem b).mp hb)
        exact ⟨h2, hch2, fun z hz => (hmem z).mp (List.mem_append_right _ hz), hh2, hl2⟩
    have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      have hb_bs := (hbs_mem b).mpr hb
      simp only [S, List.filter_append, List.map_append, List.flatten_append,
        filter_map_tag_nodup hbs_nd f1 b, filter_map_tag_nodup hbs_nd f2 b, hb_bs, ↓reduceIte,
        List.flatten_singleton]
      exact (hspec b hb).choose_spec.choose_spec.1
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
    · rw [hmem z]; simp only [CoreBlocks.B_all, Finset.mem_biUnion]
      constructor
      · rintro ⟨p, hp, hzp⟩; exact ⟨p.1, hSinL p hp, (hP p hp).choose_spec.2.1 z hzp⟩
      · rintro ⟨b, hb, hzU⟩
        have hb_bs := (hbs_mem b).mpr hb
        rcases List.mem_append.mp ((hspec b hb).choose_spec.choose_spec.2.2.2.1 z |>.mpr hzU) with hz1 | hz2
        · exact ⟨(b, f1 b), List.mem_append_left _ (List.mem_map.mpr ⟨b, hb_bs, rfl⟩), hz1⟩
        · exact ⟨(b, f2 b), List.mem_append_right _ (List.mem_map.mpr ⟨b, hb_bs, rfl⟩), hz2⟩
    · rw [hh]; have hhd : S.head hSne = (b₁, f1 b₁) := by simp [S, bs]
      simpa only [hhd] using (hspec b₁ hb₁).choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 rfl
    · rw [hl]; have hlst : S.getLast hSne = (b₂, f2 b₂) := by simp [S, bs]
      simpa only [hlst] using (hspec b₂ hb₂).choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 rfl

/-! ### Reusable Tagged-List & Reversed-Pin Helpers for `ham_path_B_minus1` and `caseI_t3` -/

/-- Pure `Nodup` lemma for flattening any tagged block list `T` (no consecutive-distinct requirement). -/
private lemma nodup_coreBlocks_tagged (CB : CoreBlocks (β := β) G)
    (T : List (β × List α))
    (htL : ∀ p ∈ T, p.1 ∈ CB.L)
    (htU : ∀ p ∈ T, ∀ z ∈ p.2, z ∈ CB.U p.1)
    (htNd : ∀ b ∈ CB.L, ((T.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup) :
    (T.map Prod.snd).flatten.Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons p t ih =>
    have hpL := htL p List.mem_cons_self
    have hp_filt := htNd p.1 hpL
    simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons] at hp_filt
    have ⟨hpNd, _, hdisj_same⟩ := List.nodup_append.mp hp_filt
    have ht_nd : (t.map Prod.snd).flatten.Nodup := ih
      (fun x hx => htL x (List.mem_cons_of_mem p hx))
      (fun x hx => htU x (List.mem_cons_of_mem p hx))
      (fun b hb => by
        have hb_nd := htNd b hb
        by_cases hpb : p.1 = b
        · simp only [List.filter_cons, hpb, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons] at hb_nd
          exact (List.nodup_append.mp hb_nd).2.1
        · simp only [List.filter_cons, decide_eq_false hpb, Bool.false_eq_true, ↓reduceIte] at hb_nd
          exact hb_nd)
    simp only [List.map_cons, List.flatten_cons]
    refine List.nodup_append.mpr ⟨hpNd, ht_nd, fun a ha c hc hac => ?_⟩
    subst hac
    rw [List.mem_flatten] at hc
    obtain ⟨L', hL'map, haL'⟩ := hc
    obtain ⟨q, hqt, rfl⟩ := List.mem_map.mp hL'map
    by_cases hpq : q.1 = p.1
    · apply hdisj_same a ha a _ rfl
      rw [List.mem_flatten]
      exact ⟨q.2, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqt, decide_eq_true hpq⟩, rfl⟩, haL'⟩
    · exact Finset.disjoint_left.mp (CB.hU_disj p.1 hpL q.1 (htL q (List.mem_cons_of_mem p hqt)) (Ne.symm hpq))
        (htU p List.mem_cons_self a ha) (htU q (List.mem_cons_of_mem p hqt) a haL')

omit [DecidableEq α] [DecidableEq β] in
private lemma isChain_tag_cons {p : β × List α} {S : List (β × List α)} (hS : S ≠ [])
    (hp : p.1 ≠ (S.head hS).1) (hch : S.IsChain (fun a c => a.1 ≠ c.1)) :
    (p :: S).IsChain (fun a c => a.1 ≠ c.1) :=
  List.isChain_cons.mpr ⟨fun q hq => by
    rw [List.head?_eq_some_head hS, Option.mem_some_iff] at hq
    exact hq ▸ hp, hch⟩

omit [DecidableEq α] [DecidableEq β] in
private lemma isChain_tag_append {S₁ S₂ : List (β × List α)} (h1 : S₁ ≠ []) (h2 : S₂ ≠ [])
    (hc1 : S₁.IsChain (fun a c => a.1 ≠ c.1)) (hc2 : S₂.IsChain (fun a c => a.1 ≠ c.1))
    (hjoin : (S₁.getLast h1).1 ≠ (S₂.head h2).1) :
    (S₁ ++ S₂).IsChain (fun a c => a.1 ≠ c.1) :=
  List.isChain_append.mpr ⟨hc1, hc2, fun a ha c hc => by
    rw [Option.mem_def, List.getLast?_eq_some_getLast h1, Option.some.injEq] at ha
    rw [Option.mem_def, List.head?_eq_some_head h2, Option.some.injEq] at hc
    subst ha hc; exact hjoin⟩

omit [DecidableEq α] [DecidableEq β] in
/-- Uniform `IsChain` helper for `p :: (M ++ q :: R)` where `M` may be empty OR nonempty. -/
private lemma isChain_tag_sandwich {p q : β × List α} {M R : List (β × List α)}
    (hpq : p.1 ≠ q.1) (hMch : M.IsChain (fun a c => a.1 ≠ c.1))
    (hqR : (q :: R).IsChain (fun a c => a.1 ≠ c.1))
    (hMp : ∀ m ∈ M, m.1 ≠ p.1) (hMq : ∀ m ∈ M, m.1 ≠ q.1) :
    (p :: (M ++ q :: R)).IsChain (fun a c => a.1 ≠ c.1) := by
  by_cases hM : M = []
  · subst hM; exact List.isChain_cons_cons.mpr ⟨hpq, hqR⟩
  · have hMR : (M ++ q :: R).IsChain (fun a c => a.1 ≠ c.1) :=
      isChain_tag_append hM (List.cons_ne_nil q R) hMch hqR (hMq _ (List.getLast_mem hM))
    exact isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM _)
      (by rw [List.head_append_of_ne_nil hM]; exact (hMp _ (List.head_mem hM)).symm) hMR

/-- Exact 2-path cover of `U b` with `P₂.getLast = x` (obtained by reversing `cover_block_exact2_pin1`). -/
private lemma cover_block_exact2_pinLast (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {x : α} (hx : x ∈ CB.B b) :
    ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 ∈ CB.B b ∧ P₁.getLast h1 ∈ CB.B b ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 = x := by
  obtain ⟨Q₁, Q₂, hq1, hq2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb hx
  have hrev_nd : (Q₂ ++ Q₁.reverse).Nodup :=
    ((List.perm_append_comm (l₁ := Q₁) (l₂ := Q₂)).trans (List.Perm.append_left Q₂ (List.reverse_perm Q₁).symm)).nodup hnd
  exact ⟨Q₂, Q₁.reverse, hq2, List.reverse_ne_nil_iff.mpr hq1, hrev_nd, hch2, isChain_reverse_of hch1,
    fun z => by rw [← hmem z]; simp [List.mem_append, List.mem_reverse, or_comm],
    hh2, hl2, by rw [List.head_reverse]; exact hl1, by rw [List.getLast_reverse]; exact hh1⟩

/-- Exact 2-path cover of `U b` with `P₁.getLast = x` (reversing `Q₁` in `cover_block_exact2_pin1`). -/
private lemma cover_block_exact2_pin1Last (CB : CoreBlocks (β := β) G) {b : β} (hb : b ∈ CB.L)
    {x : α} (hx : x ∈ CB.B b) :
    ∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ CB.U b) ∧
      P₁.head h1 ∈ CB.B b ∧ P₁.getLast h1 = x ∧
      P₂.head h2 ∈ CB.B b ∧ P₂.getLast h2 ∈ CB.B b := by
  obtain ⟨Q₁, Q₂, hq1, hq2, hnd, hch1, hch2, hmem, hh1, hl1, hh2, hl2⟩ := CB.cover_block_exact2_pin1 hb hx
  have hrev_nd : (Q₁.reverse ++ Q₂).Nodup :=
    ((List.reverse_perm Q₁).symm.append_right Q₂).nodup hnd
  exact ⟨Q₁.reverse, Q₂, List.reverse_ne_nil_iff.mpr hq1, hq2, hrev_nd, isChain_reverse_of hch1, hch2,
    fun z => by rw [← hmem z]; simp [List.mem_append, List.mem_reverse],
    by rw [List.head_reverse]; exact hl1, by rw [List.getLast_reverse]; exact hh1, hh2, hl2⟩

/-- Membership characterization of `CB.B_all.erase y` when `y ∈ CB.B b₀`. -/
private lemma mem_B_all_erase_iff (CB : CoreBlocks (β := β) G) {b₀ : β} (hb₀ : b₀ ∈ CB.L)
    {y : α} (hy : y ∈ CB.B b₀) (z : α) :
    z ∈ CB.B_all.erase y ↔ z ∈ (CB.U b₀).erase y ∨ ∃ b ∈ CB.L, b ≠ b₀ ∧ z ∈ CB.U b := by
  have hyU : y ∈ CB.U b₀ := Finset.mem_union_left _ hy
  simp only [CoreBlocks.B_all, Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨hzy, b, hb, hzU⟩
    by_cases h : b = b₀
    · exact Or.inl ⟨hzy, h ▸ hzU⟩
    · exact Or.inr ⟨b, hb, h, hzU⟩
  · rintro (⟨hzy, hzU⟩ | ⟨b, hb, hne, hzU⟩)
    · exact ⟨hzy, b₀, hb₀, hzU⟩
    · exact ⟨fun h => Finset.disjoint_left.mp (CB.hU_disj b hb b₀ hb₀ hne) (h ▸ hzU) hyU, b, hb, hzU⟩

/-- Helper for `ham_path_B_minus1`: Pos 2 (`b_w = b₀ ≠ b_x`). -/
private lemma ham_path_B_minus1_pos2 (CB : CoreBlocks (β := β) G)
    {b₀ b_x : β} (hb₀ : b₀ ∈ CB.L) (hb_x : b_x ∈ CB.L) (hb0x : b₀ ≠ b_x)
    {y w₂ x₄ : α} (hy : y ∈ CB.B b₀) (hw₂ : w₂ ∈ CB.B b₀) (hx₄ : x₄ ∈ CB.B b_x)
    (hwy : w₂ ≠ y) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all.erase y) ∧
      P.head hP = w₂ ∧ P.getLast hP = x₄ := by
  classical
  let rest : List β := ((CB.L.erase b₀).erase b_x).toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hrest_mem : ∀ b, b ∈ rest ↔ b ∈ CB.L ∧ b ≠ b₀ ∧ b ≠ b_x := fun b => by
    simp only [rest, Finset.mem_toList, Finset.mem_erase]; tauto
  have hrest_ne : rest ≠ [] := by
    have hcard : 1 ≤ ((CB.L.erase b₀).erase b_x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0x.symm, hb_x⟩), Finset.card_erase_of_mem hb₀]
      have := CB.hL3; omega
    obtain ⟨b₃, hb₃⟩ := Finset.card_pos.mp (by omega : 0 < ((CB.L.erase b₀).erase b_x).card)
    intro h0; have hm : b₃ ∈ rest := Finset.mem_toList.mpr hb₃; rw [h0] at hm; exact List.not_mem_nil hm
  obtain ⟨Qx₁, Qx₂, hqx1, hqx2, hqxnd, hqx1ch, hqx2ch, hqxmem, hqx1h, hqx1l, hqx2h, hqx2l⟩ :=
    CB.cover_block_exact2_pinLast hb_x hx₄
  let f1 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose else []
  let f2 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose_spec.choose else []
  have hfspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
      (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
      (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
      (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
      (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b := fun b hb => by
    simpa only [f1, f2, hb, ↓reduceDIte] using (CB.cover_block_exact2_any hb).choose_spec.choose_spec
  let M1 := rest.map (fun b => (b, f1 b))
  let M2 := rest.map (fun b => (b, f2 b))
  have hM1ne : M1 ≠ [] := by simp [M1, hrest_ne]
  have hM2ne : M2 ≠ [] := by simp [M2, hrest_ne]
  have hM1b0 : ∀ m ∈ M1, m.1 ≠ b₀ := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM1bx : ∀ m ∈ M1, m.1 ≠ b_x := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2
  have hM2b0 : ∀ m ∈ M2, m.1 ≠ b₀ := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM2bx : ∀ m ∈ M2, m.1 ≠ b_x := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2
  have hb0_notr : b₀ ∉ rest := fun h => ((hrest_mem b₀).mp h).2.1 rfl
  have hbx_notr : b_x ∉ rest := fun h => ((hrest_mem b_x).mp h).2.2 rfl
  rcases CB.cover_block_minus1 hb₀ hy hw₂ hwy with
      ⟨P₀₁, hp01, hp01nd, hp01ch, hp01mem, hp01h, hp01l⟩
    | ⟨P₀₁, P₀₂, hp01, hp02, hp012nd, hp01ch, hp02ch, hp012mem, hp01h, hp01l, hp02h, hp02l⟩
  · -- `p₀ = 1`: `(b₀, P₀₁) :: (M1 ++ (b_x, Qx₁) :: (M2 ++ [(b_x, Qx₂)]))`
    let S : List (β × List α) := (b₀, P₀₁) :: (M1 ++ (b_x, Qx₁) :: (M2 ++ [(b_x, Qx₂)]))
    have hSne : S ≠ [] := List.cons_ne_nil _ _
    have hSch : S.IsChain (fun a c => a.1 ≠ c.1) := by
      have htail : (M2 ++ [(b_x, Qx₂)]).IsChain (fun a c => a.1 ≠ c.1) :=
        isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
          (List.isChain_singleton _) (hM2bx _ (List.getLast_mem hM2ne))
      have hmid : ((b_x, Qx₁) :: (M2 ++ [(b_x, Qx₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
          (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2bx _ (List.head_mem hM2ne)).symm) htail
      exact isChain_tag_sandwich hb0x (isChain_ne_map_tag hrest_nd f1) hmid hM1b0 hM1bx
    have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact hb₀
      · rcases List.mem_append.mp hp1 with hm1 | hp2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact hb_x
          · rcases List.mem_append.mp hp3 with hm2 | hp4
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
            · rw [List.mem_singleton.mp hp4]; exact hb_x
    have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp01mem z).mp hz), hp01h ▸ hw₂, Finset.mem_of_mem_erase hp01l⟩
      · rcases List.mem_append.mp hp1 with hm1 | hp2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
          obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
          exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact ⟨hqx1, hqx1ch, fun z hz => (hqxmem z).mp (List.mem_append_left _ hz), hqx1h, hqx1l⟩
          · rcases List.mem_append.mp hp3 with hm2 | hp4
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
              obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
              exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
            · rw [List.mem_singleton.mp hp4]
              exact ⟨hqx2, hqx2ch, fun z hz => (hqxmem z).mp (List.mem_append_right _ hz), hqx2h, hqx2l ▸ hx₄⟩
    have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      by_cases hb0 : b = b₀
      · subst b
        have hne : decide (b_x = b₀) = false := decide_eq_false hb0x.symm
        simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
          filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
          List.filter_nil, List.flatten_nil, List.append_nil]
        exact hp01nd
      · by_cases hbx : b = b_x
        · subst b
          have hne : decide (b₀ = b_x) = false := decide_eq_false hb0x
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b_x, filter_map_tag_nodup hrest_nd f2 b_x, hbx_notr,
            List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hqxnd
        · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbx⟩
          have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
          have hnex : decide (b_x = b) = false := decide_eq_false (Ne.symm hbx)
          simp only [S, M1, M2, List.filter_cons, hne0, hnex, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_append, List.flatten_append,
            filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
            List.filter_nil, List.flatten_singleton, List.append_nil]
          exact (hfspec b hb).choose_spec.choose_spec.1
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
    · rw [hmem z, CB.mem_B_all_erase_iff hb₀ hy z]
      constructor
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact Or.inl ((hp01mem z).mp hzp)
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
            exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hqxmem z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_append.mp hp3 with hm2 | hp4
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
              · rw [List.mem_singleton.mp hp4] at hzp
                exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hqxmem z).mp (List.mem_append_right _ hzp)⟩
      · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
        · exact ⟨(b₀, P₀₁), List.mem_cons_self, (hp01mem z).mpr hz0⟩
        · by_cases hbx : b = b_x
          · subst b
            rcases List.mem_append.mp ((hqxmem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b_x, Qx₁), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hz1⟩
            · exact ⟨(b_x, Qx₂), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))), hz2⟩
          · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbx⟩
            rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
            · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)), hz1⟩
            · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))), hz2⟩
    · rw [hh]; simp [S, hp01h]
    · rw [hl]; have hlast : S.getLast hSne = (b_x, Qx₂) := by simp [S]
      simpa only [hlast] using hqx2l
  · -- `p₀ = 2`: `(b₀, P₀₁) :: (M1 ++ (b_x, Qx₁) :: (b₀, P₀₂) :: (M2 ++ [(b_x, Qx₂)]))`
    let S : List (β × List α) := (b₀, P₀₁) :: (M1 ++ (b_x, Qx₁) :: (b₀, P₀₂) :: (M2 ++ [(b_x, Qx₂)]))
    have hSne : S ≠ [] := List.cons_ne_nil _ _
    have hSch : S.IsChain (fun a c => a.1 ≠ c.1) := by
      have htail : (M2 ++ [(b_x, Qx₂)]).IsChain (fun a c => a.1 ≠ c.1) :=
        isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
          (List.isChain_singleton _) (hM2bx _ (List.getLast_mem hM2ne))
      have hp02_t : ((b₀, P₀₂) :: (M2 ++ [(b_x, Qx₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
          (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2b0 _ (List.head_mem hM2ne)).symm) htail
      have hmid : ((b_x, Qx₁) :: (b₀, P₀₂) :: (M2 ++ [(b_x, Qx₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hb0x.symm, hp02_t⟩
      exact isChain_tag_sandwich hb0x (isChain_ne_map_tag hrest_nd f1) hmid hM1b0 hM1bx
    have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact hb₀
      · rcases List.mem_append.mp hp1 with hm1 | hp2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact hb_x
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact hb₀
            · rcases List.mem_append.mp hp4 with hm2 | hp5
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
              · rw [List.mem_singleton.mp hp5]; exact hb_x
    have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_left _ hz)),
          hp01h ▸ hw₂, Finset.mem_of_mem_erase hp01l⟩
      · rcases List.mem_append.mp hp1 with hm1 | hp2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
          obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
          exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact ⟨hqx1, hqx1ch, fun z hz => (hqxmem z).mp (List.mem_append_left _ hz), hqx1h, hqx1l⟩
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact ⟨hp02, hp02ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_right _ hz)),
                Finset.mem_of_mem_erase hp02h, Finset.mem_of_mem_erase hp02l⟩
            · rcases List.mem_append.mp hp4 with hm2 | hp5
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
              · rw [List.mem_singleton.mp hp5]
                exact ⟨hqx2, hqx2ch, fun z hz => (hqxmem z).mp (List.mem_append_right _ hz), hqx2h, hqx2l ▸ hx₄⟩
    have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      by_cases hb0 : b = b₀
      · subst b
        have hne : decide (b_x = b₀) = false := decide_eq_false hb0x.symm
        simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
          filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
          List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
        exact hp012nd
      · by_cases hbx : b = b_x
        · subst b
          have hne : decide (b₀ = b_x) = false := decide_eq_false hb0x
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b_x, filter_map_tag_nodup hrest_nd f2 b_x, hbx_notr,
            List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hqxnd
        · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbx⟩
          have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
          have hnex : decide (b_x = b) = false := decide_eq_false (Ne.symm hbx)
          simp only [S, M1, M2, List.filter_cons, hne0, hnex, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_append, List.flatten_append,
            filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
            List.filter_nil, List.flatten_singleton, List.append_nil]
          exact (hfspec b hb).choose_spec.choose_spec.1
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
    · rw [hmem z, CB.mem_B_all_erase_iff hb₀ hy z]
      constructor
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact Or.inl ((hp012mem z).mp (List.mem_append_left _ hzp))
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
            exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hqxmem z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact Or.inl ((hp012mem z).mp (List.mem_append_right _ hzp))
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                  exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                · rw [List.mem_singleton.mp hp5] at hzp
                  exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hqxmem z).mp (List.mem_append_right _ hzp)⟩
      · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
        · rcases List.mem_append.mp ((hp012mem z).mpr hz0) with hz1 | hz2
          · exact ⟨(b₀, P₀₁), List.mem_cons_self, hz1⟩
          · exact ⟨(b₀, P₀₂), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), hz2⟩
        · by_cases hbx : b = b_x
          · subst b
            rcases List.mem_append.mp ((hqxmem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b_x, Qx₁), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hz1⟩
            · exact ⟨(b_x, Qx₂), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))), hz2⟩
          · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbx⟩
            rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
            · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)), hz1⟩
            · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))))), hz2⟩
    · rw [hh]; simp [S, hp01h]
    · rw [hl]; have hlast : S.getLast hSne = (b_x, Qx₂) := by simp [S]
      simpa only [hlast] using hqx2l

/-- Helper for `ham_path_B_minus1`: Pos 1 (`b_w = b_x ≠ b₀`). -/
private lemma ham_path_B_minus1_pos1 (CB : CoreBlocks (β := β) G)
    {b₀ b_w : β} (hb₀ : b₀ ∈ CB.L) (hb_w : b_w ∈ CB.L) (hb0w : b₀ ≠ b_w)
    {y w₂ x₄ : α} (hy : y ∈ CB.B b₀) (hw₂ : w₂ ∈ CB.B b_w) (hx₄ : x₄ ∈ CB.B b_w)
    (hwx : w₂ ≠ x₄) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all.erase y) ∧
      P.head hP = w₂ ∧ P.getLast hP = x₄ := by
  classical
  let rest : List β := ((CB.L.erase b₀).erase b_w).toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hrest_mem : ∀ b, b ∈ rest ↔ b ∈ CB.L ∧ b ≠ b₀ ∧ b ≠ b_w := fun b => by
    simp only [rest, Finset.mem_toList, Finset.mem_erase]; tauto
  have hrest_ne : rest ≠ [] := by
    have hcard : 1 ≤ ((CB.L.erase b₀).erase b_w).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0w.symm, hb_w⟩), Finset.card_erase_of_mem hb₀]
      have := CB.hL3; omega
    obtain ⟨b₃, hb₃⟩ := Finset.card_pos.mp (by omega : 0 < ((CB.L.erase b₀).erase b_w).card)
    intro h0; have hm : b₃ ∈ rest := Finset.mem_toList.mpr hb₃; rw [h0] at hm; exact List.not_mem_nil hm
  let f1 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose else []
  let f2 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose_spec.choose else []
  have hfspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
      (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
      (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
      (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
      (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b := fun b hb => by
    simpa only [f1, f2, hb, ↓reduceDIte] using (CB.cover_block_exact2_any hb).choose_spec.choose_spec
  let M1 := rest.map (fun b => (b, f1 b))
  let M2 := rest.map (fun b => (b, f2 b))
  have hM1ne : M1 ≠ [] := by simp [M1, hrest_ne]
  have hM2ne : M2 ≠ [] := by simp [M2, hrest_ne]
  have hM1b0 : ∀ m ∈ M1, m.1 ≠ b₀ := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM1bw : ∀ m ∈ M1, m.1 ≠ b_w := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2
  have hM2b0 : ∀ m ∈ M2, m.1 ≠ b₀ := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM2bw : ∀ m ∈ M2, m.1 ≠ b_w := fun m hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2
  have hb0_notr : b₀ ∉ rest := fun h => ((hrest_mem b₀).mp h).2.1 rfl
  have hbw_notr : b_w ∉ rest := fun h => ((hrest_mem b_w).mp h).2.2 rfl
  -- Pick any `u₀ ∈ (CB.B b₀).erase y` to invoke `cover_block_minus1` on `b₀`.
  obtain ⟨u₀, hu₀_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy]; have := CB.hB_card3 b₀ hb₀; omega : 0 < ((CB.B b₀).erase y).card)
  have ⟨hu₀y, hu₀B⟩ := Finset.mem_erase.mp hu₀_er
  -- Unify `p₀ ∈ {1, 2}` and `p_w ∈ {2, 3}` via a single clean closure helper on `S`.
  have finish : ∀ (S : List (β × List α)) (hSne : S ≠ []),
      (∀ p ∈ S, p.1 ∈ CB.L) →
      S.IsChain (fun a c => a.1 ≠ c.1) →
      (∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1) →
      (∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup) →
      (∀ z, (∃ p ∈ S, z ∈ p.2) ↔ z ∈ CB.B_all.erase y) →
      (∀ h1 : (S.head hSne).2 ≠ [], (S.head hSne).2.head h1 = w₂) →
      (∀ h2 : (S.getLast hSne).2 ≠ [], (S.getLast hSne).2.getLast h2 = x₄) →
      ∃ (P : List α) (hP : P ≠ []),
        P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all.erase y) ∧
        P.head hP = w₂ ∧ P.getLast hP = x₄ := by
    intro S hSne hSinL hSch hP hBlockNd hcov hhS hlS
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    exact ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => (hmem z).trans (hcov z),
      hh.trans (hhS _), hl.trans (hlS _)⟩
  rcases CB.cover_block_pin2 hb_w hw₂ hx₄ hwx with
      ⟨W₁, W₂, hw1, hw2, hw12nd, hw1ch, hw2ch, hw12mem, hw1h, hw1l, hw2h, hw2l⟩
    | ⟨W₁, W₂, W₃, hw1, hw2, hw3, hw123nd, hw1ch, hw2ch, hw3ch, hw123mem, hw1h, hw1l, hw2h, hw2l, hw3h, hw3l⟩
  · rcases CB.cover_block_minus1 hb₀ hy hu₀B hu₀y with
        ⟨P₀₁, hp01, hp01nd, hp01ch, hp01mem, hp01h, hp01l⟩
      | ⟨P₀₁, P₀₂, hp01, hp02, hp012nd, hp01ch, hp02ch, hp012mem, hp01h, hp01l, hp02h, hp02l⟩
    · -- `p_w = 2, p₀ = 1`: `(b_w, W₁) :: (M1 ++ (b₀, P₀₁) :: (M2 ++ [(b_w, W₂)]))`
      let S : List (β × List α) := (b_w, W₁) :: (M1 ++ (b₀, P₀₁) :: (M2 ++ [(b_w, W₂)]))
      refine finish S (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ (fun _ => by simp [S, hw1h]) (fun _ => by
        have hl : S.getLast (List.cons_ne_nil _ _) = (b_w, W₂) := by simp [S]
        simpa only [hl] using hw2l)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb_w
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hb₀
            · rcases List.mem_append.mp hp3 with hm2 | hp4
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
              · rw [List.mem_singleton.mp hp4]; exact hb_w
      · have htail : (M2 ++ [(b_w, W₂)]).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
            (List.isChain_singleton _) (hM2bw _ (List.getLast_mem hM2ne))
        have hmid : ((b₀, P₀₁) :: (M2 ++ [(b_w, W₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
            (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2b0 _ (List.head_mem hM2ne)).symm) htail
        exact isChain_tag_sandwich hb0w.symm (isChain_ne_map_tag hrest_nd f1) hmid hM1bw hM1b0
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨hw1, hw1ch, fun z hz => (hw12mem z).mp (List.mem_append_left _ hz), hw1h ▸ hw₂, hw1l⟩
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp01mem z).mp hz), hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
            · rcases List.mem_append.mp hp3 with hm2 | hp4
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
              · rw [List.mem_singleton.mp hp4]
                exact ⟨hw2, hw2ch, fun z hz => (hw12mem z).mp (List.mem_append_right _ hz), hw2h, hw2l ▸ hx₄⟩
      · intro b hb; by_cases hb0 : b = b₀
        · subst b; have hne : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp01nd
        · by_cases hbw : b = b_w
          · subst b; have hne : decide (b₀ = b_w) = false := decide_eq_false hb0w
            simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hw12nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
            have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have hnew : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            simp only [S, M1, M2, List.filter_cons, hne0, hnew, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
      · intro z; rw [CB.mem_B_all_erase_iff hb₀ hy z]; constructor
        · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
          · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_append.mp hp1 with hm1 | hp2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
              exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp2 with rfl | hp3
              · exact Or.inl ((hp01mem z).mp hzp)
              · rcases List.mem_append.mp hp3 with hm2 | hp4
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                  exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                · rw [List.mem_singleton.mp hp4] at hzp
                  exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_right _ hzp)⟩
        · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
          · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), (hp01mem z).mpr hz0⟩
          · by_cases hbw : b = b_w
            · subst b; rcases List.mem_append.mp ((hw12mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
              · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))), hz2⟩
    · -- `p_w = 2, p₀ = 2`: `(b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b₀, P₀₂) :: (M2 ++ [(b_w, W₂)]))`
      let S : List (β × List α) := (b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b₀, P₀₂) :: (M2 ++ [(b_w, W₂)]))
      refine finish S (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ (fun _ => by simp [S, hw1h]) (fun _ => by
        have hl : S.getLast (List.cons_ne_nil _ _) = (b_w, W₂) := by simp [S]
        simpa only [hl] using hw2l)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb_w
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact hb₀
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact hb₀
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                · rw [List.mem_singleton.mp hp5]; exact hb_w
      · have htail : (M2 ++ [(b_w, W₂)]).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
            (List.isChain_singleton _) (hM2bw _ (List.getLast_mem hM2ne))
        have hp02_t : ((b₀, P₀₂) :: (M2 ++ [(b_w, W₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
            (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2b0 _ (List.head_mem hM2ne)).symm) htail
        have hM1_t := isChain_tag_append hM1ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f1)
          hp02_t (hM1b0 _ (List.getLast_mem hM1ne))
        have hp01_t : ((b₀, P₀₁) :: (M1 ++ (b₀, P₀₂) :: (M2 ++ [(b_w, W₂)]))).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM1ne _)
            (by rw [List.head_append_of_ne_nil hM1ne]; exact (hM1b0 _ (List.head_mem hM1ne)).symm) hM1_t
        exact List.isChain_cons_cons.mpr ⟨hb0w.symm, hp01_t⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨hw1, hw1ch, fun z hz => (hw12mem z).mp (List.mem_append_left _ hz), hw1h ▸ hw₂, hw1l⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_left _ hz)),
              hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
              exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact ⟨hp02, hp02ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_right _ hz)),
                  Finset.mem_of_mem_erase hp02h, Finset.mem_of_mem_erase hp02l⟩
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                  exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                · rw [List.mem_singleton.mp hp5]
                  exact ⟨hw2, hw2ch, fun z hz => (hw12mem z).mp (List.mem_append_right _ hz), hw2h, hw2l ▸ hx₄⟩
      · intro b hb; by_cases hb0 : b = b₀
        · subst b; have hne : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp012nd
        · by_cases hbw : b = b_w
          · subst b; have hne : decide (b₀ = b_w) = false := decide_eq_false hb0w
            simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hw12nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
            have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have hnew : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            simp only [S, M1, M2, List.filter_cons, hne0, hnew, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
      · intro z; rw [CB.mem_B_all_erase_iff hb₀ hy z]; constructor
        · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
          · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · exact Or.inl ((hp012mem z).mp (List.mem_append_left _ hzp))
            · rcases List.mem_append.mp hp2 with hm1 | hp3
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
                have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
              · rcases List.mem_cons.mp hp3 with rfl | hp4
                · exact Or.inl ((hp012mem z).mp (List.mem_append_right _ hzp))
                · rcases List.mem_append.mp hp4 with hm2 | hp5
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                    exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                  · rw [List.mem_singleton.mp hp5] at hzp
                    exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_right _ hzp)⟩
        · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
          · rcases List.mem_append.mp ((hp012mem z).mpr hz0) with hz1 | hz2
            · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ List.mem_cons_self, hz1⟩
            · exact ⟨(b₀, P₀₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz2⟩
          · by_cases hbw : b = b_w
            · subst b; rcases List.mem_append.mp ((hw12mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
              · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))))), hz2⟩
  · rcases CB.cover_block_minus1 hb₀ hy hu₀B hu₀y with
        ⟨P₀₁, hp01, hp01nd, hp01ch, hp01mem, hp01h, hp01l⟩
      | ⟨P₀₁, P₀₂, hp01, hp02, hp012nd, hp01ch, hp02ch, hp012mem, hp01h, hp01l, hp02h, hp02l⟩
    · -- `p_w = 3, p₀ = 1`: `(b_w, W₁) :: (M1 ++ (b_w, W₂) :: (b₀, P₀₁) :: (M2 ++ [(b_w, W₃)]))`
      let S : List (β × List α) := (b_w, W₁) :: (M1 ++ (b_w, W₂) :: (b₀, P₀₁) :: (M2 ++ [(b_w, W₃)]))
      refine finish S (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ (fun _ => by simp [S, hw1h]) (fun _ => by
        have hl : S.getLast (List.cons_ne_nil _ _) = (b_w, W₃) := by simp [S]
        simpa only [hl] using hw3l)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb_w
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hb_w
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact hb₀
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                · rw [List.mem_singleton.mp hp5]; exact hb_w
      · have htail : (M2 ++ [(b_w, W₃)]).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
            (List.isChain_singleton _) (hM2bw _ (List.getLast_mem hM2ne))
        have hp01_t : ((b₀, P₀₁) :: (M2 ++ [(b_w, W₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
            (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2b0 _ (List.head_mem hM2ne)).symm) htail
        have hW2_t : ((b_w, W₂) :: (b₀, P₀₁) :: (M2 ++ [(b_w, W₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
          List.isChain_cons_cons.mpr ⟨hb0w.symm, hp01_t⟩
        have hM1_t := isChain_tag_append hM1ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f1)
          hW2_t (hM1bw _ (List.getLast_mem hM1ne))
        exact isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM1ne _)
          (by rw [List.head_append_of_ne_nil hM1ne]; exact (hM1bw _ (List.head_mem hM1ne)).symm) hM1_t
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨hw1, hw1ch, fun z hz => (hw123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz)), hw1h ▸ hw₂, hw1l⟩
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact ⟨hw2, hw2ch, fun z hz => (hw123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz)), hw2h, hw2l⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp01mem z).mp hz), hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                  exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                · rw [List.mem_singleton.mp hp5]
                  exact ⟨hw3, hw3ch, fun z hz => (hw123mem z).mp (List.mem_append_right _ hz), hw3h, hw3l ▸ hx₄⟩
      · intro b hb; by_cases hb0 : b = b₀
        · subst b; have hne : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp01nd
        · by_cases hbw : b = b_w
          · subst b; have hne : decide (b₀ = b_w) = false := decide_eq_false hb0w
            simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            simpa only [List.append_assoc] using hw123nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
            have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have hnew : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            simp only [S, M1, M2, List.filter_cons, hne0, hnew, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
      · intro z; rw [CB.mem_B_all_erase_iff hb₀ hy z]; constructor
        · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
          · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hzp))⟩
          · rcases List.mem_append.mp hp1 with hm1 | hp2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
              exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp2 with rfl | hp3
              · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hzp))⟩
              · rcases List.mem_cons.mp hp3 with rfl | hp4
                · exact Or.inl ((hp01mem z).mp hzp)
                · rcases List.mem_append.mp hp4 with hm2 | hp5
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                    exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                  · rw [List.mem_singleton.mp hp5] at hzp
                    exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_right _ hzp)⟩
        · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
          · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), (hp01mem z).mpr hz0⟩
          · by_cases hbw : b = b_w
            · subst b; rcases List.mem_append.mp ((hw123mem z).mpr hzU) with hz12 | hz3
              · rcases List.mem_append.mp hz12 with hz1 | hz2
                · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
                · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hz2⟩
              · exact ⟨(b_w, W₃), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))), hz3⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))))), hz2⟩
    · -- `p_w = 3, p₀ = 2`: `(b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_w, W₃)]))`
      let S : List (β × List α) := (b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_w, W₃)]))
      refine finish S (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ (fun _ => by simp [S, hw1h]) (fun _ => by
        have hl : S.getLast (List.cons_ne_nil _ _) = (b_w, W₃) := by simp [S]
        simpa only [hl] using hw3l)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact hb_w
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact hb₀
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact hb_w
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact hb₀
                · rcases List.mem_append.mp hp5 with hm2 | hp6
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                  · rw [List.mem_singleton.mp hp6]; exact hb_w
      · have htail : (M2 ++ [(b_w, W₃)]).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_append hM2ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f2)
            (List.isChain_singleton _) (hM2bw _ (List.getLast_mem hM2ne))
        have hp02_t : ((b₀, P₀₂) :: (M2 ++ [(b_w, W₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM2ne _)
            (by rw [List.head_append_of_ne_nil hM2ne]; exact (hM2b0 _ (List.head_mem hM2ne)).symm) htail
        have hW2_t : ((b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_w, W₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
          List.isChain_cons_cons.mpr ⟨hb0w.symm, hp02_t⟩
        have hM1_t := isChain_tag_append hM1ne (List.cons_ne_nil _ _) (isChain_ne_map_tag hrest_nd f1)
          hW2_t (hM1bw _ (List.getLast_mem hM1ne))
        have hp01_t : ((b₀, P₀₁) :: (M1 ++ (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_w, W₃)]))).IsChain (fun a c => a.1 ≠ c.1) :=
          isChain_tag_cons (List.append_ne_nil_of_left_ne_nil hM1ne _)
            (by rw [List.head_append_of_ne_nil hM1ne]; exact (hM1b0 _ (List.head_mem hM1ne)).symm) hM1_t
        exact List.isChain_cons_cons.mpr ⟨hb0w.symm, hp01_t⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨hw1, hw1ch, fun z hz => (hw123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz)), hw1h ▸ hw₂, hw1l⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_left _ hz)),
              hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
              exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact ⟨hw2, hw2ch, fun z hz => (hw123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz)), hw2h, hw2l⟩
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact ⟨hp02, hp02ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_right _ hz)),
                    Finset.mem_of_mem_erase hp02h, Finset.mem_of_mem_erase hp02l⟩
                · rcases List.mem_append.mp hp5 with hm2 | hp6
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                    exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                  · rw [List.mem_singleton.mp hp6]
                    exact ⟨hw3, hw3ch, fun z hz => (hw123mem z).mp (List.mem_append_right _ hz), hw3h, hw3l ▸ hx₄⟩
      · intro b hb; by_cases hb0 : b = b₀
        · subst b; have hne : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp012nd
        · by_cases hbw : b = b_w
          · subst b; have hne : decide (b₀ = b_w) = false := decide_eq_false hb0w
            simp only [S, M1, M2, List.filter_cons, decide_true, hne, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            simpa only [List.append_assoc] using hw123nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
            have hne0 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have hnew : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            simp only [S, M1, M2, List.filter_cons, hne0, hnew, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
      · intro z; rw [CB.mem_B_all_erase_iff hb₀ hy z]; constructor
        · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
          · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_left _ (List.mem_append_left _ hzp))⟩
          · rcases List.mem_cons.mp hp1 with rfl | hp2
            · exact Or.inl ((hp012mem z).mp (List.mem_append_left _ hzp))
            · rcases List.mem_append.mp hp2 with hm1 | hp3
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
                have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
              · rcases List.mem_cons.mp hp3 with rfl | hp4
                · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_left _ (List.mem_append_right _ hzp))⟩
                · rcases List.mem_cons.mp hp4 with rfl | hp5
                  · exact Or.inl ((hp012mem z).mp (List.mem_append_right _ hzp))
                  · rcases List.mem_append.mp hp5 with hm2 | hp6
                    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                      have ⟨hbL, hb0, _⟩ := (hrest_mem b).mp hb
                      exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                    · rw [List.mem_singleton.mp hp6] at hzp
                      exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw123mem z).mp (List.mem_append_right _ hzp)⟩
        · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
          · rcases List.mem_append.mp ((hp012mem z).mpr hz0) with hz1 | hz2
            · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ List.mem_cons_self, hz1⟩
            · exact ⟨(b₀, P₀₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), hz2⟩
          · by_cases hbw : b = b_w
            · subst b; rcases List.mem_append.mp ((hw123mem z).mpr hzU) with hz12 | hz3
              · rcases List.mem_append.mp hz12 with hz1 | hz2
                · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
                · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz2⟩
              · exact ⟨(b_w, W₃), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))))), hz3⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))))), hz2⟩

/-- Helper for `ham_path_B_minus1`: Pos 4 (`b₀, b_w, b_x` all pairwise distinct; `rest` may be empty). -/
private lemma ham_path_B_minus1_pos4 (CB : CoreBlocks (β := β) G)
    {b₀ b_w b_x : β} (hb₀ : b₀ ∈ CB.L) (hb_w : b_w ∈ CB.L) (hb_x : b_x ∈ CB.L)
    (hb0w : b₀ ≠ b_w) (hb0x : b₀ ≠ b_x) (hbwx : b_w ≠ b_x)
    {y w₂ x₄ : α} (hy : y ∈ CB.B b₀) (hw₂ : w₂ ∈ CB.B b_w) (hx₄ : x₄ ∈ CB.B b_x) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ CB.B_all.erase y) ∧
      P.head hP = w₂ ∧ P.getLast hP = x₄ := by
  classical
  let rest : List β := (((CB.L.erase b₀).erase b_w).erase b_x).toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hrest_mem : ∀ b, b ∈ rest ↔ b ∈ CB.L ∧ b ≠ b₀ ∧ b ≠ b_w ∧ b ≠ b_x := fun b => by
    simp only [rest, Finset.mem_toList, Finset.mem_erase]; tauto
  obtain ⟨W₁, W₂, hw1, hw2, hw12nd, hw1ch, hw2ch, hw12mem, hw1h, hw1l, hw2h, hw2l⟩ :=
    CB.cover_block_exact2_pin1 hb_w hw₂
  obtain ⟨X₁, X₂, hx1, hx2, hx12nd, hx1ch, hx2ch, hx12mem, hx1h, hx1l, hx2h, hx2l⟩ :=
    CB.cover_block_exact2_pinLast hb_x hx₄
  let f1 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose else []
  let f2 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose_spec.choose else []
  have hfspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
      (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
      (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
      (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
      (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b := fun b hb => by
    simpa only [f1, f2, hb, ↓reduceDIte] using (CB.cover_block_exact2_any hb).choose_spec.choose_spec
  let M1 := rest.map (fun b => (b, f1 b))
  let M2 := rest.map (fun b => (b, f2 b))
  have hM1b0 : ∀ m ∈ M1, m.1 ≠ b₀ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM1bx : ∀ m ∈ M1, m.1 ≠ b_x := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.2
  have hM2b0 : ∀ m ∈ M2, m.1 ≠ b₀ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM2bw : ∀ m ∈ M2, m.1 ≠ b_w := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.1
  have hM2bx : ∀ m ∈ M2, m.1 ≠ b_x := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.2
  have hb0_notr : b₀ ∉ rest := fun h => ((hrest_mem b₀).mp h).2.1 rfl
  have hbw_notr : b_w ∉ rest := fun h => ((hrest_mem b_w).mp h).2.2.1 rfl
  have hbx_notr : b_x ∉ rest := fun h => ((hrest_mem b_x).mp h).2.2.2 rfl
  obtain ⟨u₀, hu₀_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy]; have := CB.hB_card3 b₀ hb₀; omega : 0 < ((CB.B b₀).erase y).card)
  have ⟨hu₀y, hu₀B⟩ := Finset.mem_erase.mp hu₀_er
  rcases CB.cover_block_minus1 hb₀ hy hu₀B hu₀y with
      ⟨P₀₁, hp01, hp01nd, hp01ch, hp01mem, hp01h, hp01l⟩
    | ⟨P₀₁, P₀₂, hp01, hp02, hp012nd, hp01ch, hp02ch, hp012mem, hp01h, hp01l, hp02h, hp02l⟩
  · -- `p₀ = 1`: `(b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_x, X₁) :: (b_w, W₂) :: (M2 ++ [(b_x, X₂)]))`
    let S : List (β × List α) := (b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_x, X₁) :: (b_w, W₂) :: (M2 ++ [(b_x, X₂)]))
    have hSne : S ≠ [] := List.cons_ne_nil _ _
    have hSch : S.IsChain (fun a c => a.1 ≠ c.1) := by
      have h2 := isChain_tag_sandwich (p := (b_w, W₂)) hbwx (isChain_ne_map_tag hrest_nd f2) (List.isChain_singleton (b_x, X₂)) hM2bw hM2bx
      have h3 : ((b_x, X₁) :: (b_w, W₂) :: (M2 ++ [(b_x, X₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hbwx.symm, h2⟩
      have h4 := isChain_tag_sandwich (p := (b₀, P₀₁)) hb0x (isChain_ne_map_tag hrest_nd f1) h3 hM1b0 hM1bx
      exact List.isChain_cons_cons.mpr ⟨hb0w.symm, h4⟩
    have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact hb_w
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · exact hb₀
        · rcases List.mem_append.mp hp2 with hm1 | hp3
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact hb_x
            · rcases List.mem_cons.mp hp4 with rfl | hp5
              · exact hb_w
              · rcases List.mem_append.mp hp5 with hm2 | hp6
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                · rw [List.mem_singleton.mp hp6]; exact hb_x
    have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨hw1, hw1ch, fun z hz => (hw12mem z).mp (List.mem_append_left _ hz), hw1h ▸ hw₂, hw1l⟩
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp01mem z).mp hz), hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
        · rcases List.mem_append.mp hp2 with hm1 | hp3
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact ⟨hx1, hx1ch, fun z hz => (hx12mem z).mp (List.mem_append_left _ hz), hx1h, hx1l⟩
            · rcases List.mem_cons.mp hp4 with rfl | hp5
              · exact ⟨hw2, hw2ch, fun z hz => (hw12mem z).mp (List.mem_append_right _ hz), hw2h, hw2l⟩
              · rcases List.mem_append.mp hp5 with hm2 | hp6
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                  exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                · rw [List.mem_singleton.mp hp6]
                  exact ⟨hx2, hx2ch, fun z hz => (hx12mem z).mp (List.mem_append_right _ hz), hx2h, hx2l ▸ hx₄⟩
    have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      by_cases hb0 : b = b₀
      · subst b
        have h1 : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
        have h2 : decide (b_x = b₀) = false := decide_eq_false hb0x.symm
        simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
          filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
          List.filter_nil, List.flatten_nil, List.append_nil]
        exact hp01nd
      · by_cases hbw : b = b_w
        · subst b
          have h1 : decide (b₀ = b_w) = false := decide_eq_false hb0w
          have h2 : decide (b_x = b_w) = false := decide_eq_false hbwx.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hw12nd
        · by_cases hbx : b = b_x
          · subst b
            have h1 : decide (b₀ = b_x) = false := decide_eq_false hb0x
            have h2 : decide (b_w = b_x) = false := decide_eq_false hbwx
            simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_x, filter_map_tag_nodup hrest_nd f2 b_x, hbx_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hx12nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw, hbx⟩
            have h1 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have h2 : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            have h3 : decide (b_x = b) = false := decide_eq_false (Ne.symm hbx)
            simp only [S, M1, M2, List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
    · rw [hmem z, CB.mem_B_all_erase_iff hb₀ hy z]; constructor
      · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
        · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_left _ hzp)⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact Or.inl ((hp01mem z).mp hzp)
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have ⟨hbL, hb0, _, _⟩ := (hrest_mem b).mp hb
              exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hx12mem z).mp (List.mem_append_left _ hzp)⟩
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_right _ hzp)⟩
                · rcases List.mem_append.mp hp5 with hm2 | hp6
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    have ⟨hbL, hb0, _, _⟩ := (hrest_mem b).mp hb
                    exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                  · rw [List.mem_singleton.mp hp6] at hzp
                    exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hx12mem z).mp (List.mem_append_right _ hzp)⟩
      · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
        · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ List.mem_cons_self, (hp01mem z).mpr hz0⟩
        · by_cases hbw : b = b_w
          · subst b; rcases List.mem_append.mp ((hw12mem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
            · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), hz2⟩
          · by_cases hbx : b = b_x
            · subst b; rcases List.mem_append.mp ((hx12mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b_x, X₁), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz1⟩
              · exact ⟨(b_x, X₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw, hbx⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))))), hz2⟩
    · rw [hh]; simp [S, hw1h]
    · rw [hl]; have hlast : S.getLast hSne = (b_x, X₂) := by simp [S]
      simpa only [hlast] using hx2l
  · -- `p₀ = 2`: `(b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_x, X₁) :: (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_x, X₂)]))`
    let S : List (β × List α) := (b_w, W₁) :: (b₀, P₀₁) :: (M1 ++ (b_x, X₁) :: (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_x, X₂)]))
    have hSne : S ≠ [] := List.cons_ne_nil _ _
    have hSch : S.IsChain (fun a c => a.1 ≠ c.1) := by
      have h2 := isChain_tag_sandwich (p := (b₀, P₀₂)) hb0x (isChain_ne_map_tag hrest_nd f2) (List.isChain_singleton (b_x, X₂)) hM2b0 hM2bx
      have h3 : ((b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_x, X₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hb0w.symm, h2⟩
      have h4 : ((b_x, X₁) :: (b_w, W₂) :: (b₀, P₀₂) :: (M2 ++ [(b_x, X₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hbwx.symm, h3⟩
      have h5 := isChain_tag_sandwich (p := (b₀, P₀₁)) hb0x (isChain_ne_map_tag hrest_nd f1) h4 hM1b0 hM1bx
      exact List.isChain_cons_cons.mpr ⟨hb0w.symm, h5⟩
    have hSinL : ∀ p ∈ S, p.1 ∈ CB.L := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact hb_w
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · exact hb₀
        · rcases List.mem_append.mp hp2 with hm1 | hp3
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact hb_x
            · rcases List.mem_cons.mp hp4 with rfl | hp5
              · exact hb_w
              · rcases List.mem_cons.mp hp5 with rfl | hp6
                · exact hb₀
                · rcases List.mem_append.mp hp6 with hm2 | hp7
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                  · rw [List.mem_singleton.mp hp7]; exact hb_x
    have hP : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1 := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨hw1, hw1ch, fun z hz => (hw12mem z).mp (List.mem_append_left _ hz), hw1h ▸ hw₂, hw1l⟩
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · exact ⟨hp01, hp01ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_left _ hz)),
            hp01h ▸ hu₀B, Finset.mem_of_mem_erase hp01l⟩
        · rcases List.mem_append.mp hp2 with hm1 | hp3
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp3 with rfl | hp4
            · exact ⟨hx1, hx1ch, fun z hz => (hx12mem z).mp (List.mem_append_left _ hz), hx1h, hx1l⟩
            · rcases List.mem_cons.mp hp4 with rfl | hp5
              · exact ⟨hw2, hw2ch, fun z hz => (hw12mem z).mp (List.mem_append_right _ hz), hw2h, hw2l⟩
              · rcases List.mem_cons.mp hp5 with rfl | hp6
                · exact ⟨hp02, hp02ch, fun z hz => Finset.mem_of_mem_erase ((hp012mem z).mp (List.mem_append_right _ hz)),
                    Finset.mem_of_mem_erase hp02h, Finset.mem_of_mem_erase hp02l⟩
                · rcases List.mem_append.mp hp6 with hm2 | hp7
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                    exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                  · rw [List.mem_singleton.mp hp7]
                    exact ⟨hx2, hx2ch, fun z hz => (hx12mem z).mp (List.mem_append_right _ hz), hx2h, hx2l ▸ hx₄⟩
    have hBlockNd : ∀ b ∈ CB.L, ((S.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      by_cases hb0 : b = b₀
      · subst b
        have h1 : decide (b_w = b₀) = false := decide_eq_false hb0w.symm
        have h2 : decide (b_x = b₀) = false := decide_eq_false hb0x.symm
        simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
          filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀, hb0_notr,
          List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
        exact hp012nd
      · by_cases hbw : b = b_w
        · subst b
          have h1 : decide (b₀ = b_w) = false := decide_eq_false hb0w
          have h2 : decide (b_x = b_w) = false := decide_eq_false hbwx.symm
          simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
            List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
            filter_map_tag_nodup hrest_nd f1 b_w, filter_map_tag_nodup hrest_nd f2 b_w, hbw_notr,
            List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hw12nd
        · by_cases hbx : b = b_x
          · subst b
            have h1 : decide (b₀ = b_x) = false := decide_eq_false hb0x
            have h2 : decide (b_w = b_x) = false := decide_eq_false hbwx
            simp only [S, M1, M2, List.filter_cons, decide_true, h1, h2, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b_x, filter_map_tag_nodup hrest_nd f2 b_x, hbx_notr,
              List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hx12nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw, hbx⟩
            have h1 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have h2 : decide (b_w = b) = false := decide_eq_false (Ne.symm hbw)
            have h3 : decide (b_x = b) = false := decide_eq_false (Ne.symm hbx)
            simp only [S, M1, M2, List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
              List.filter_append, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
    obtain ⟨hflat, hnd, hch, hmem, hh, hl⟩ := CB.flatten_coreBlocks_tagged S hSne hSinL hSch hP hBlockNd
    refine ⟨(S.map Prod.snd).flatten, hflat, hnd, hch, fun z => ?_, ?_, ?_⟩
    · rw [hmem z, CB.mem_B_all_erase_iff hb₀ hy z]; constructor
      · rintro ⟨p, hp, hzp⟩; rcases List.mem_cons.mp hp with rfl | hp1
        · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_left _ hzp)⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact Or.inl ((hp012mem z).mp (List.mem_append_left _ hzp))
          · rcases List.mem_append.mp hp2 with hm1 | hp3
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have ⟨hbL, hb0, _, _⟩ := (hrest_mem b).mp hb
              exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hx12mem z).mp (List.mem_append_left _ hzp)⟩
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact Or.inr ⟨b_w, hb_w, hb0w.symm, (hw12mem z).mp (List.mem_append_right _ hzp)⟩
                · rcases List.mem_cons.mp hp5 with rfl | hp6
                  · exact Or.inl ((hp012mem z).mp (List.mem_append_right _ hzp))
                  · rcases List.mem_append.mp hp6 with hm2 | hp7
                    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                      have ⟨hbL, hb0, _, _⟩ := (hrest_mem b).mp hb
                      exact Or.inr ⟨b, hbL, hb0, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                    · rw [List.mem_singleton.mp hp7] at hzp
                      exact Or.inr ⟨b_x, hb_x, hb0x.symm, (hx12mem z).mp (List.mem_append_right _ hzp)⟩
      · rintro (hz0 | ⟨b, hb, hb0, hzU⟩)
        · rcases List.mem_append.mp ((hp012mem z).mpr hz0) with hz1 | hz2
          · exact ⟨(b₀, P₀₁), List.mem_cons_of_mem _ List.mem_cons_self, hz1⟩
          · exact ⟨(b₀, P₀₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), hz2⟩
        · by_cases hbw : b = b_w
          · subst b; rcases List.mem_append.mp ((hw12mem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b_w, W₁), List.mem_cons_self, hz1⟩
            · exact ⟨(b_w, W₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), hz2⟩
          · by_cases hbx : b = b_x
            · subst b; rcases List.mem_append.mp ((hx12mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b_x, X₁), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz1⟩
              · exact ⟨(b_x, X₂), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hbw, hbx⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))))))), hz2⟩
    · rw [hh]; simp [S, hw1h]
    · rw [hl]; have hlast : S.getLast hSne = (b_x, X₂) := by simp [S]
      simpa only [hlast] using hx2l

/-- **Lemma 3.2(3) (`ham_path_B_minus1`)**: For any `y ∈ B b₀` and distinct `w₂ ∈ B b_w`,
`x₄ ∈ B b_x` in `B_hi \ {y}` NOT both inside `B b₀`, `B_all \ {y}` has a Hamiltonian path from
`w₂` to `x₄`! -/
theorem ham_path_B_minus1 (CB : CoreBlocks (β := β) G)
    {b₀ b_w b_x : β} (hb₀ : b₀ ∈ CB.L) (hb_w : b_w ∈ CB.L) (hb_x : b_x ∈ CB.L)
    {y w₂ x₄ : α} (hy : y ∈ CB.B b₀) (hw₂ : w₂ ∈ CB.B b_w) (hx₄ : x₄ ∈ CB.B b_x)
    (hwy : w₂ ≠ y) (hxy : x₄ ≠ y) (hwx : w₂ ≠ x₄)
    (hnot_both : ¬(b_w = b₀ ∧ b_x = b₀)) :
    ∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧
      (∀ z, z ∈ P ↔ z ∈ CB.B_all.erase y) ∧
      P.head hP = w₂ ∧ P.getLast hP = x₄ := by
  by_cases hbw0 : b_w = b₀
  · subst b_w
    have hbx0 : b₀ ≠ b_x := fun h => hnot_both ⟨rfl, h.symm⟩
    exact CB.ham_path_B_minus1_pos2 hb₀ hb_x hbx0 hy hw₂ hx₄ hwy
  · by_cases hbx0 : b_x = b₀
    · subst b_x
      obtain ⟨P, hP, hnd, hch, hmem, hh, hl⟩ :=
        CB.ham_path_B_minus1_pos2 hb₀ hb_w (Ne.symm hbw0) hy hx₄ hw₂ hxy
      exact ⟨P.reverse, List.reverse_ne_nil_iff.mpr hP, List.nodup_reverse.mpr hnd,
        isChain_reverse_of hch, fun z => by rw [List.mem_reverse, hmem z],
        by rw [List.head_reverse]; exact hl, by rw [List.getLast_reverse]; exact hh⟩
    · by_cases hbwx : b_w = b_x
      · subst b_x
        exact CB.ham_path_B_minus1_pos1 hb₀ hb_w (Ne.symm hbw0) hy hw₂ hx₄ hwx
      · exact CB.ham_path_B_minus1_pos4 hb₀ hb_w hb_x (Ne.symm hbw0) (Ne.symm hbx0) hbwx hy hw₂ hx₄

/-- **Case I (`t = 3`) Two-Path Partition of `B_all` (`ham_path_B_all_caseI_t3`)**:
Given pairwise distinct blocks `b₀, b₂, b₃ ∈ L`, distinct `x₁ ≠ w₁ ∈ B b₀`, `y_a ∈ B b₂`, and
`y_b ∈ B b₃`, `B_all` partitions into two disjoint chains `(A, B)` with
`A.head = x₁`, `A.getLast = y_a`, `B.head = y_b`, and `B.getLast = w₁`!
(Allows splicing `R₁ ++ A ++ R₃ ++ B ++ R₂` in one line!) -/
theorem ham_path_B_all_caseI_t3 (CB : CoreBlocks (β := β) G)
    {b₀ b₂ b₃ : β} (hb₀ : b₀ ∈ CB.L) (hb₂ : b₂ ∈ CB.L) (hb₃ : b₃ ∈ CB.L)
    (hb02 : b₀ ≠ b₂) (hb03 : b₀ ≠ b₃) (hb23 : b₂ ≠ b₃)
    {x₁ w₁ y_a y_b : α} (hx₁ : x₁ ∈ CB.B b₀) (hw₁ : w₁ ∈ CB.B b₀) (hxw : x₁ ≠ w₁)
    (hya : y_a ∈ CB.B b₂) (hyb : y_b ∈ CB.B b₃) :
    ∃ (A B : List α) (hA : A ≠ []) (hB : B ≠ []),
      (A ++ B).Nodup ∧ A.IsChain G.Adj ∧ B.IsChain G.Adj ∧
      (∀ z, z ∈ A ++ B ↔ z ∈ CB.B_all) ∧
      A.head hA = x₁ ∧ A.getLast hA = y_a ∧
      B.head hB = y_b ∧ B.getLast hB = w₁ := by
  classical
  let rest : List β := (((CB.L.erase b₀).erase b₂).erase b₃).toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList _
  have hrest_mem : ∀ b, b ∈ rest ↔ b ∈ CB.L ∧ b ≠ b₀ ∧ b ≠ b₂ ∧ b ≠ b₃ := fun b => by
    simp only [rest, Finset.mem_toList, Finset.mem_erase]; tauto
  obtain ⟨P₂₁, P₂₂, hp21, hp22, hp2nd, hp21ch, hp22ch, hp2mem, hp21h, hp21l, hp22h, hp22l⟩ :=
    CB.cover_block_exact2_pin1Last hb₂ hya
  obtain ⟨P₃₁, P₃₂, hp31, hp32, hp3nd, hp31ch, hp32ch, hp3mem, hp31h, hp31l, hp32h, hp32l⟩ :=
    CB.cover_block_exact2_pin1 hb₃ hyb
  let f1 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose else []
  let f2 : β → List α := fun b => if hb : b ∈ CB.L then (CB.cover_block_exact2_any hb).choose_spec.choose else []
  have hfspec : ∀ b (hb : b ∈ CB.L), ∃ (h1 : f1 b ≠ []) (h2 : f2 b ≠ []),
      (f1 b ++ f2 b).Nodup ∧ (f1 b).IsChain G.Adj ∧ (f2 b).IsChain G.Adj ∧
      (∀ z, z ∈ f1 b ++ f2 b ↔ z ∈ CB.U b) ∧
      (f1 b).head h1 ∈ CB.B b ∧ (f1 b).getLast h1 ∈ CB.B b ∧
      (f2 b).head h2 ∈ CB.B b ∧ (f2 b).getLast h2 ∈ CB.B b := fun b hb => by
    simpa only [f1, f2, hb, ↓reduceDIte] using (CB.cover_block_exact2_any hb).choose_spec.choose_spec
  let M1 := rest.map (fun b => (b, f1 b))
  let M2 := rest.map (fun b => (b, f2 b))
  have hM1b0 : ∀ m ∈ M1, m.1 ≠ b₀ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM1b2 : ∀ m ∈ M1, m.1 ≠ b₂ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.1
  have hM1b3 : ∀ m ∈ M1, m.1 ≠ b₃ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.2
  have hM2b0 : ∀ m ∈ M2, m.1 ≠ b₀ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.1
  have hM2b3 : ∀ m ∈ M2, m.1 ≠ b₃ := fun m hm => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact ((hrest_mem b).mp hb).2.2.2
  have hb0_notr : b₀ ∉ rest := fun h => ((hrest_mem b₀).mp h).2.1 rfl
  have hb2_notr : b₂ ∉ rest := fun h => ((hrest_mem b₂).mp h).2.2.1 rfl
  have hb3_notr : b₃ ∉ rest := fun h => ((hrest_mem b₃).mp h).2.2.2 rfl
  -- Shared closure helper given tagged lists `(S_A, S_B)`.
  have finish2 : ∀ (SA SB : List (β × List α)) (hSAne : SA ≠ []) (hSBne : SB ≠ []),
      (∀ p ∈ SA ++ SB, p.1 ∈ CB.L) →
      SA.IsChain (fun a c => a.1 ≠ c.1) →
      SB.IsChain (fun a c => a.1 ≠ c.1) →
      (∀ p ∈ SA ++ SB, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧
        (∀ z ∈ p.2, z ∈ CB.U p.1) ∧ p.2.head hne ∈ CB.B p.1 ∧ p.2.getLast hne ∈ CB.B p.1) →
      (∀ b ∈ CB.L, (((SA ++ SB).filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup) →
      (∀ z, (∃ p ∈ SA ++ SB, z ∈ p.2) ↔ z ∈ CB.B_all) →
      (∀ h1 : (SA.head hSAne).2 ≠ [], (SA.head hSAne).2.head h1 = x₁) →
      (∀ h2 : (SA.getLast hSAne).2 ≠ [], (SA.getLast hSAne).2.getLast h2 = y_a) →
      (∀ h3 : (SB.head hSBne).2 ≠ [], (SB.head hSBne).2.head h3 = y_b) →
      (∀ h4 : (SB.getLast hSBne).2 ≠ [], (SB.getLast hSBne).2.getLast h4 = w₁) →
      ∃ (A B : List α) (hA : A ≠ []) (hB : B ≠ []),
        (A ++ B).Nodup ∧ A.IsChain G.Adj ∧ B.IsChain G.Adj ∧
        (∀ z, z ∈ A ++ B ↔ z ∈ CB.B_all) ∧
        A.head hA = x₁ ∧ A.getLast hA = y_a ∧ B.head hB = y_b ∧ B.getLast hB = w₁ := by
    intro SA SB hSAne hSBne hABinL hSAch hSBch hP hBlockNd hcov hhA hlA hhB hlB
    have hnd_AB : ((SA.map Prod.snd).flatten ++ (SB.map Prod.snd).flatten).Nodup := by
      have heq : (SA.map Prod.snd).flatten ++ (SB.map Prod.snd).flatten = ((SA ++ SB).map Prod.snd).flatten := by
        simp [List.map_append, List.flatten_append]
      rw [heq]
      exact CB.nodup_coreBlocks_tagged (SA ++ SB) hABinL (fun p hp => (hP p hp).choose_spec.2.1) hBlockNd
    have hndA : ∀ b ∈ CB.L, ((SA.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      have h := hBlockNd b hb
      simp only [List.filter_append, List.map_append, List.flatten_append] at h
      exact (List.nodup_append.mp h).1
    have hndB : ∀ b ∈ CB.L, ((SB.filter (fun p => decide (p.1 = b))).map Prod.snd).flatten.Nodup := fun b hb => by
      have h := hBlockNd b hb
      simp only [List.filter_append, List.map_append, List.flatten_append] at h
      exact (List.nodup_append.mp h).2.1
    obtain ⟨hflatA, _, hchA, hmemA, hhA', hlA'⟩ := CB.flatten_coreBlocks_tagged SA hSAne
      (fun p hp => hABinL p (List.mem_append_left _ hp)) hSAch (fun p hp => hP p (List.mem_append_left _ hp)) hndA
    obtain ⟨hflatB, _, hchB, hmemB, hhB', hlB'⟩ := CB.flatten_coreBlocks_tagged SB hSBne
      (fun p hp => hABinL p (List.mem_append_right _ hp)) hSBch (fun p hp => hP p (List.mem_append_right _ hp)) hndB
    refine ⟨(SA.map Prod.snd).flatten, (SB.map Prod.snd).flatten, hflatA, hflatB, hnd_AB, hchA, hchB,
      fun z => ?_, hhA'.trans (hhA _), hlA'.trans (hlA _), hhB'.trans (hhB _), hlB'.trans (hlB _)⟩
    rw [List.mem_append, hmemA z, hmemB z, ← hcov z]
    simp only [List.mem_append]; constructor
    · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
      · exact ⟨p, Or.inl hp, hz⟩
      · exact ⟨p, Or.inr hp, hz⟩
    · rintro ⟨p, hp | hp, hz⟩
      · exact Or.inl ⟨p, hp, hz⟩
      · exact Or.inr ⟨p, hp, hz⟩
  rcases CB.cover_block_pin2 hb₀ hx₁ hw₁ hxw with
      ⟨P₀₁, P₀₂, hp01, hp02, hp0nd, hp01ch, hp02ch, hp0mem, hp01h, hp01l, hp02h, hp02l⟩
    | ⟨P₀₁, P₀₂, P₀₃, hp01, hp02, hp03, hp0nd, hp01ch, hp02ch, hp03ch, hp0mem, hp01h, hp01l, hp02h, hp02l, hp03h, hp03l⟩
  · -- `p₀ = 2`: `SA = [(b₀, P₀₁), (b₂, P₂₁)]`, `SB = (b₃, P₃₁) :: (M1 ++ (b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₂)]))`
    let SA : List (β × List α) := [(b₀, P₀₁), (b₂, P₂₁)]
    let SB : List (β × List α) := (b₃, P₃₁) :: (M1 ++ (b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₂)]))
    refine finish2 SA SB (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ => by simp [SA, hp01h])
      (fun _ => by
        have h : SA.getLast (List.cons_ne_nil _ _) = (b₂, P₂₁) := by simp [SA]
        simpa only [h] using hp21l)
      (fun _ => by simp [SB, hp31h])
      (fun _ => by
        have h : SB.getLast (List.cons_ne_nil _ _) = (b₀, P₀₂) := by simp [SB]
        simpa only [h] using hp02l)
    · intro p hp; rcases List.mem_append.mp hp with hpA | hpB
      · rcases List.mem_cons.mp hpA with rfl | hpA1
        · exact hb₀
        · rw [List.mem_singleton.mp hpA1]; exact hb₂
      · rcases List.mem_cons.mp hpB with rfl | hp1
        · exact hb₃
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hb₂
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact hb₃
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                · rw [List.mem_singleton.mp hp5]; exact hb₀
    · exact List.isChain_cons_cons.mpr ⟨hb02, List.isChain_singleton _⟩
    · have h2 := isChain_tag_sandwich (p := (b₃, P₃₂)) hb03.symm (isChain_ne_map_tag hrest_nd f2) (List.isChain_singleton (b₀, P₀₂)) hM2b3 hM2b0
      have h3 : ((b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₂)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hb23, h2⟩
      exact isChain_tag_sandwich hb23.symm (isChain_ne_map_tag hrest_nd f1) h3 hM1b3 hM1b2
    · intro p hp; rcases List.mem_append.mp hp with hpA | hpB
      · rcases List.mem_cons.mp hpA with rfl | hpA1
        · exact ⟨hp01, hp01ch, fun z hz => (hp0mem z).mp (List.mem_append_left _ hz), hp01h ▸ hx₁, hp01l⟩
        · rw [List.mem_singleton.mp hpA1]
          exact ⟨hp21, hp21ch, fun z hz => (hp2mem z).mp (List.mem_append_left _ hz), hp21h, hp21l ▸ hya⟩
      · rcases List.mem_cons.mp hpB with rfl | hp1
        · exact ⟨hp31, hp31ch, fun z hz => (hp3mem z).mp (List.mem_append_left _ hz), hp31h ▸ hyb, hp31l⟩
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact ⟨hp22, hp22ch, fun z hz => (hp2mem z).mp (List.mem_append_right _ hz), hp22h, hp22l⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact ⟨hp32, hp32ch, fun z hz => (hp3mem z).mp (List.mem_append_right _ hz), hp32h, hp32l⟩
              · rcases List.mem_append.mp hp4 with hm2 | hp5
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                  obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                  exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                · rw [List.mem_singleton.mp hp5]
                  exact ⟨hp02, hp02ch, fun z hz => (hp0mem z).mp (List.mem_append_right _ hz), hp02h, hp02l ▸ hw₁⟩
    · intro b hb; by_cases hb0 : b = b₀
      · subst b
        have h1 : decide (b₂ = b₀) = false := decide_eq_false hb02.symm
        have h2 : decide (b₃ = b₀) = false := decide_eq_false hb03.symm
        simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
          List.flatten_append, filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀,
          hb0_notr, List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
        exact hp0nd
      · by_cases hb2' : b = b₂
        · subst b
          have h1 : decide (b₀ = b₂) = false := decide_eq_false hb02
          have h2 : decide (b₃ = b₂) = false := decide_eq_false hb23.symm
          simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
            List.flatten_append, filter_map_tag_nodup hrest_nd f1 b₂, filter_map_tag_nodup hrest_nd f2 b₂,
            hb2_notr, List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp2nd
        · by_cases hb3' : b = b₃
          · subst b
            have h1 : decide (b₀ = b₃) = false := decide_eq_false hb03
            have h2 : decide (b₂ = b₃) = false := decide_eq_false hb23
            simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b₃, filter_map_tag_nodup hrest_nd f2 b₃,
              hb3_notr, List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hp3nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hb2', hb3'⟩
            have h1 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have h2 : decide (b₂ = b) = false := decide_eq_false (Ne.symm hb2')
            have h3 : decide (b₃ = b) = false := decide_eq_false (Ne.symm hb3')
            simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.nil_append, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
    · intro z; simp only [CoreBlocks.B_all, Finset.mem_biUnion]; constructor
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_append.mp hp with hpA | hpB
        · rcases List.mem_cons.mp hpA with rfl | hpA1
          · exact ⟨b₀, hb₀, (hp0mem z).mp (List.mem_append_left _ hzp)⟩
          · rw [List.mem_singleton.mp hpA1] at hzp
            exact ⟨b₂, hb₂, (hp2mem z).mp (List.mem_append_left _ hzp)⟩
        · rcases List.mem_cons.mp hpB with rfl | hp1
          · exact ⟨b₃, hb₃, (hp3mem z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_append.mp hp1 with hm1 | hp2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have hbL := ((hrest_mem b).mp hb).1
              exact ⟨b, hbL, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp2 with rfl | hp3
              · exact ⟨b₂, hb₂, (hp2mem z).mp (List.mem_append_right _ hzp)⟩
              · rcases List.mem_cons.mp hp3 with rfl | hp4
                · exact ⟨b₃, hb₃, (hp3mem z).mp (List.mem_append_right _ hzp)⟩
                · rcases List.mem_append.mp hp4 with hm2 | hp5
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    have hbL := ((hrest_mem b).mp hb).1
                    exact ⟨b, hbL, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                  · rw [List.mem_singleton.mp hp5] at hzp
                    exact ⟨b₀, hb₀, (hp0mem z).mp (List.mem_append_right _ hzp)⟩
      · rintro ⟨b, hb, hzU⟩
        by_cases hb0 : b = b₀
        · subst b; rcases List.mem_append.mp ((hp0mem z).mpr hzU) with hz1 | hz2
          · exact ⟨(b₀, P₀₁), List.mem_append_left _ List.mem_cons_self, hz1⟩
          · exact ⟨(b₀, P₀₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))))), hz2⟩
        · by_cases hb2' : b = b₂
          · subst b; rcases List.mem_append.mp ((hp2mem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b₂, P₂₁), List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hz1⟩
            · exact ⟨(b₂, P₂₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz2⟩
          · by_cases hb3' : b = b₃
            · subst b; rcases List.mem_append.mp ((hp3mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b₃, P₃₁), List.mem_append_right _ List.mem_cons_self, hz1⟩
              · exact ⟨(b₃, P₃₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hb2', hb3'⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩)))))), hz2⟩
  · -- `p₀ = 3`: `SA = [(b₀, P₀₁), (b₂, P₂₁)]`, `SB = (b₃, P₃₁) :: (M1 ++ (b₀, P₀₂) :: (b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₃)]))`
    let SA : List (β × List α) := [(b₀, P₀₁), (b₂, P₂₁)]
    let SB : List (β × List α) := (b₃, P₃₁) :: (M1 ++ (b₀, P₀₂) :: (b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₃)]))
    refine finish2 SA SB (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ => by simp [SA, hp01h])
      (fun _ => by
        have h : SA.getLast (List.cons_ne_nil _ _) = (b₂, P₂₁) := by simp [SA]
        simpa only [h] using hp21l)
      (fun _ => by simp [SB, hp31h])
      (fun _ => by
        have h : SB.getLast (List.cons_ne_nil _ _) = (b₀, P₀₃) := by simp [SB]
        simpa only [h] using hp03l)
    · intro p hp; rcases List.mem_append.mp hp with hpA | hpB
      · rcases List.mem_cons.mp hpA with rfl | hpA1
        · exact hb₀
        · rw [List.mem_singleton.mp hpA1]; exact hb₂
      · rcases List.mem_cons.mp hpB with rfl | hp1
        · exact hb₃
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1; exact ((hrest_mem b).mp hb).1
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hb₀
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact hb₂
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact hb₃
                · rcases List.mem_append.mp hp5 with hm2 | hp6
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2; exact ((hrest_mem b).mp hb).1
                  · rw [List.mem_singleton.mp hp6]; exact hb₀
    · exact List.isChain_cons_cons.mpr ⟨hb02, List.isChain_singleton _⟩
    · have h2 := isChain_tag_sandwich (p := (b₃, P₃₂)) hb03.symm (isChain_ne_map_tag hrest_nd f2) (List.isChain_singleton (b₀, P₀₃)) hM2b3 hM2b0
      have h3 : ((b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hb23, h2⟩
      have h4 : ((b₀, P₀₂) :: (b₂, P₂₂) :: (b₃, P₃₂) :: (M2 ++ [(b₀, P₀₃)])).IsChain (fun a c => a.1 ≠ c.1) :=
        List.isChain_cons_cons.mpr ⟨hb02, h3⟩
      exact isChain_tag_sandwich hb03.symm (isChain_ne_map_tag hrest_nd f1) h4 hM1b3 hM1b0
    · intro p hp; rcases List.mem_append.mp hp with hpA | hpB
      · rcases List.mem_cons.mp hpA with rfl | hpA1
        · exact ⟨hp01, hp01ch, fun z hz => (hp0mem z).mp (List.mem_append_left _ (List.mem_append_left _ hz)), hp01h ▸ hx₁, hp01l⟩
        · rw [List.mem_singleton.mp hpA1]
          exact ⟨hp21, hp21ch, fun z hz => (hp2mem z).mp (List.mem_append_left _ hz), hp21h, hp21l ▸ hya⟩
      · rcases List.mem_cons.mp hpB with rfl | hp1
        · exact ⟨hp31, hp31ch, fun z hz => (hp3mem z).mp (List.mem_append_left _ hz), hp31h ▸ hyb, hp31l⟩
        · rcases List.mem_append.mp hp1 with hm1 | hp2
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
            obtain ⟨h1, _, _, hc1, _, hmf, hh1, hl1, _, _⟩ := hfspec b ((hrest_mem b).mp hb).1
            exact ⟨h1, hc1, fun z hz => (hmf z).mp (List.mem_append_left _ hz), hh1, hl1⟩
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact ⟨hp02, hp02ch, fun z hz => (hp0mem z).mp (List.mem_append_left _ (List.mem_append_right _ hz)), hp02h, hp02l⟩
            · rcases List.mem_cons.mp hp3 with rfl | hp4
              · exact ⟨hp22, hp22ch, fun z hz => (hp2mem z).mp (List.mem_append_right _ hz), hp22h, hp22l⟩
              · rcases List.mem_cons.mp hp4 with rfl | hp5
                · exact ⟨hp32, hp32ch, fun z hz => (hp3mem z).mp (List.mem_append_right _ hz), hp32h, hp32l⟩
                · rcases List.mem_append.mp hp5 with hm2 | hp6
                  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                    obtain ⟨_, h2, _, _, hc2, hmf, _, _, hh2, hl2⟩ := hfspec b ((hrest_mem b).mp hb).1
                    exact ⟨h2, hc2, fun z hz => (hmf z).mp (List.mem_append_right _ hz), hh2, hl2⟩
                  · rw [List.mem_singleton.mp hp6]
                    exact ⟨hp03, hp03ch, fun z hz => (hp0mem z).mp (List.mem_append_right _ hz), hp03h, hp03l ▸ hw₁⟩
    · intro b hb; by_cases hb0 : b = b₀
      · subst b
        have h1 : decide (b₂ = b₀) = false := decide_eq_false hb02.symm
        have h2 : decide (b₃ = b₀) = false := decide_eq_false hb03.symm
        simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
          List.flatten_append, filter_map_tag_nodup hrest_nd f1 b₀, filter_map_tag_nodup hrest_nd f2 b₀,
          hb0_notr, List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
        simpa only [List.append_assoc] using hp0nd
      · by_cases hb2' : b = b₂
        · subst b
          have h1 : decide (b₀ = b₂) = false := decide_eq_false hb02
          have h2 : decide (b₃ = b₂) = false := decide_eq_false hb23.symm
          simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
            List.flatten_append, filter_map_tag_nodup hrest_nd f1 b₂, filter_map_tag_nodup hrest_nd f2 b₂,
            hb2_notr, List.filter_nil, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
          exact hp2nd
        · by_cases hb3' : b = b₃
          · subst b
            have h1 : decide (b₀ = b₃) = false := decide_eq_false hb03
            have h2 : decide (b₂ = b₃) = false := decide_eq_false hb23
            simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, decide_true, h1, h2,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_append, List.flatten_cons,
              filter_map_tag_nodup hrest_nd f1 b₃, filter_map_tag_nodup hrest_nd f2 b₃,
              hb3_notr, List.filter_nil, List.flatten_nil, List.nil_append, List.append_nil]
            exact hp3nd
          · have hmemr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hb2', hb3'⟩
            have h1 : decide (b₀ = b) = false := decide_eq_false (Ne.symm hb0)
            have h2 : decide (b₂ = b) = false := decide_eq_false (Ne.symm hb2')
            have h3 : decide (b₃ = b) = false := decide_eq_false (Ne.symm hb3')
            simp only [SA, SB, M1, M2, List.filter_append, List.filter_cons, h1, h2, h3,
              Bool.false_eq_true, ↓reduceIte, List.map_append, List.flatten_append,
              filter_map_tag_nodup hrest_nd f1 b, filter_map_tag_nodup hrest_nd f2 b, hmemr,
              List.filter_nil, List.flatten_singleton, List.nil_append, List.append_nil]
            exact (hfspec b hb).choose_spec.choose_spec.1
    · intro z; simp only [CoreBlocks.B_all, Finset.mem_biUnion]; constructor
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_append.mp hp with hpA | hpB
        · rcases List.mem_cons.mp hpA with rfl | hpA1
          · exact ⟨b₀, hb₀, (hp0mem z).mp (List.mem_append_left _ (List.mem_append_left _ hzp))⟩
          · rw [List.mem_singleton.mp hpA1] at hzp
            exact ⟨b₂, hb₂, (hp2mem z).mp (List.mem_append_left _ hzp)⟩
        · rcases List.mem_cons.mp hpB with rfl | hp1
          · exact ⟨b₃, hb₃, (hp3mem z).mp (List.mem_append_left _ hzp)⟩
          · rcases List.mem_append.mp hp1 with hm1 | hp2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm1
              have hbL := ((hrest_mem b).mp hb).1
              exact ⟨b, hbL, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_left _ hzp)⟩
            · rcases List.mem_cons.mp hp2 with rfl | hp3
              · exact ⟨b₀, hb₀, (hp0mem z).mp (List.mem_append_left _ (List.mem_append_right _ hzp))⟩
              · rcases List.mem_cons.mp hp3 with rfl | hp4
                · exact ⟨b₂, hb₂, (hp2mem z).mp (List.mem_append_right _ hzp)⟩
                · rcases List.mem_cons.mp hp4 with rfl | hp5
                  · exact ⟨b₃, hb₃, (hp3mem z).mp (List.mem_append_right _ hzp)⟩
                  · rcases List.mem_append.mp hp5 with hm2 | hp6
                    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm2
                      have hbL := ((hrest_mem b).mp hb).1
                      exact ⟨b, hbL, ((hfspec b hbL).choose_spec.choose_spec.2.2.2.1 z).mp (List.mem_append_right _ hzp)⟩
                    · rw [List.mem_singleton.mp hp6] at hzp
                      exact ⟨b₀, hb₀, (hp0mem z).mp (List.mem_append_right _ hzp)⟩
      · rintro ⟨b, hb, hzU⟩
        by_cases hb0 : b = b₀
        · subst b; rcases List.mem_append.mp ((hp0mem z).mpr hzU) with hz12 | hz3
          · rcases List.mem_append.mp hz12 with hz1 | hz2
            · exact ⟨(b₀, P₀₁), List.mem_append_left _ List.mem_cons_self, hz1⟩
            · exact ⟨(b₀, P₀₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), hz2⟩
          · exact ⟨(b₀, P₀₃), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))))))), hz3⟩
        · by_cases hb2' : b = b₂
          · subst b; rcases List.mem_append.mp ((hp2mem z).mpr hzU) with hz1 | hz2
            · exact ⟨(b₂, P₂₁), List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hz1⟩
            · exact ⟨(b₂, P₂₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), hz2⟩
          · by_cases hb3' : b = b₃
            · subst b; rcases List.mem_append.mp ((hp3mem z).mpr hzU) with hz1 | hz2
              · exact ⟨(b₃, P₃₁), List.mem_append_right _ List.mem_cons_self, hz1⟩
              · exact ⟨(b₃, P₃₂), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), hz2⟩
            · have hbr : b ∈ rest := (hrest_mem b).mpr ⟨hb, hb0, hb2', hb3'⟩
              rcases List.mem_append.mp (((hfspec b hb).choose_spec.choose_spec.2.2.2.1 z).mpr hzU) with hz1 | hz2
              · exact ⟨(b, f1 b), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))), hz1⟩
              · exact ⟨(b, f2 b), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbr, rfl⟩))))))), hz2⟩

end CoreBlocks

end WOW199
