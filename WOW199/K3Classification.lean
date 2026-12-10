/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3Structure
public import WOW199.K3FanCover

/-!
# Master `κ = 3` (`tree(G) ≤ 5`) Neighborhood-Family Taxonomy

Establishes the complete, mutually-exclusive 8-case structural classification of every connected
graph `G` with `largestInducedTreeSize G ≤ 5` and a maximum independent set `I` of size `≥ 6`:

1. **`exists_max_indepSet`**: Every finite simple graph has a maximum independent set `I`.
2. **`indepNbhd_card_bounds`**: For every `x ∉ I`, `1 ≤ |M(x)| ≤ 4`.
3. **`k3_no_disjoint_maxNbhd`**: For `m ∈ {3, 4}` (the maximum of `|M(x)|` over `x ∉ I`), no two
   vertices `z₁, z₂ ∈ S_m` have disjoint `I`-neighborhoods `M(z₁) ∩ M(z₂) = ∅`.
4. **`k3_pairwise_inter_maxNbhd`**: Consequently, for `m ∈ {3, 4}`, every pair `z₁, z₂ ∈ S_m`
   satisfies `m - 1 ≤ |M(z₁) ∩ M(z₂)|`.
5. **`pairwise_inter_pred_dichotomy`**: Any `r`-uniform family (`r ≥ 2`) whose distinct members
   pairwise intersect in `r - 1` elements has size `≤ 1`, OR is a sunflower sharing an `(r - 1)`-core
   `K`, OR has size `≥ 3` and lies inside an `(r + 1)`-set `U`.
6. **`k3_maxNbhd_classification`**: Combining with `k3_fiveCore_elimination` (which rules out
   `|ℱ₄| ≥ 4` when `|I| ≥ 6`), every connected graph with `tree(G) ≤ 5` and maximum independent set
   `I` (`|I| ≥ 6`) falls into one of the **8 exhaustive regimes**:
   - Case 1: `m = 1`
   - Case 2: `m = 2`
   - Case 4: `m = 4`, 3-Core (`|ℱ₄| ≥ 2`, `|K| = 3`, `∀ A ∈ ℱ₄, K ⊆ A`)
   - Case 5: `m = 4`, 3-of-5 Core (`|ℱ₄| = 3`, `|U| = 5`, `∀ A ∈ ℱ₄, A ⊆ U`)
   - Case 6: `m = 4`, Single 4-set (`|ℱ₄| = 1`)
   - Case 7: `m = 3`, 2-Core (`|ℱ₃| ≥ 2`, `|K| = 2`, `∀ A ∈ ℱ₃, K ⊆ A`)
   - Case 8: `m = 3`, 4-Core (`|ℱ₃| ∈ {3, 4}`, `|U| = 4`, `∀ A ∈ ℱ₃, A ⊆ U`)
   - Case 9: `m = 3`, Single 3-set (`|ℱ₃| = 1`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Maximum Independent Set & Neighborhood Cardinality Bounds -/

/-- Every finite simple graph has a maximum-cardinality independent set. -/
theorem exists_max_indepSet {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧
      ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card := by
  classical
  let F : Finset (Finset α) := Finset.univ.filter (fun I : Finset α => G.IsIndepSet (I : Set α))
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
  exact ⟨I, (Finset.mem_filter.mp hIF).2, fun J hJ =>
    hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)⟩

/-- In a graph with `largestInducedTreeSize G ≤ 5` and a maximum independent set `I`, every vertex
`x ∉ I` satisfies `1 ≤ (indepNbhd G I x).card ≤ 4`. -/
lemma indepNbhd_card_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {x : α} (hx : x ∉ I) :
    1 ≤ (indepNbhd G I x).card ∧ (indepNbhd G I x).card ≤ 4 := by
  constructor
  · by_contra hlt
    have h0 : (indepNbhd G I x).card = 0 := by omega
    have hemp : indepNbhd G I x = ∅ := Finset.card_eq_zero.mp h0
    have hind : G.IsIndepSet ((insert x I : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huI <;> rcases hv with rfl | hvI
      · exact huv rfl
      · have : v ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hvI, hadj⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      · have : u ∈ indepNbhd G I v := mem_indepNbhd.mpr ⟨huI, hadj.symm⟩
        rw [hemp] at this; exact Finset.notMem_empty u this
      · exact hIind huI hvI huv hadj
    have hle := hImax (insert x I) hind
    rw [Finset.card_insert_of_notMem hx] at hle; omega
  · have hstar := card_add_one_le_largestInducedTreeSize_of_star x (indepNbhd G I x)
      (fun u hu => (mem_indepNbhd.mp hu).2)
      (hIind.mono (fun u hu => (mem_indepNbhd.mp (Finset.mem_coe.mp hu)).1))
    omega

/-! ### Section 2: Disjoint-Neighborhood Impossibility & Pairwise Intersection (`m ≥ 3`) -/

private lemma chain_getElem_adj {α : Type*} {G : SimpleGraph α}
    {P : List α} (hch : P.IsChain G.Adj) {i : ℕ} (hi : i + 1 < P.length) :
    G.Adj P[i] P[i + 1] := by
  induction P generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      cases i with
      | zero => exact hab
      | succ k => exact ih hrest (by simpa using hi)

private lemma isChain_take {α : Type*} {R : α → α → Prop}
    {P : List α} (hch : P.IsChain R) (n : ℕ) : (P.take n).IsChain R := by
  induction P generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => exact List.isChain_nil
    | succ k =>
      cases k with
      | zero => exact List.isChain_singleton a
      | succ m =>
        cases t with
        | nil => exact List.isChain_singleton a
        | cons b s =>
          have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
          exact List.isChain_cons_cons.mpr ⟨hab, ih hrest (m + 1)⟩

private lemma isChain_drop {α : Type*} {R : α → α → Prop}
    {P : List α} (hch : P.IsChain R) (n : ℕ) : (P.drop n).IsChain R := by
  induction P generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => exact hch
    | succ k =>
      cases t with
      | nil => simp
      | cons b s => exact ih (List.isChain_cons_cons.mp hch).2 k

/-- **Disjoint-Neighborhood Impossibility (`m ≥ 3`, `tree(G) ≤ 5`)**:
If `G` is connected, `tree(G) ≤ 5`, `I` is an independent set, and `∀ x ∉ I, |M(x)| ≤ m` with
`3 ≤ m`, then NO two vertices `z₁, z₂ ∉ I` with `|M(z₁)| = m` and `|M(z₂)| = m` can have
`Disjoint (M z₁) (M z₂)`. -/
theorem k3_no_disjoint_maxNbhd
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (hm3 : 3 ≤ m)
    (hmaxM : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ m)
    {z₁ z₂ : α} (hz1 : z₁ ∉ I) (hz2 : z₂ ∉ I)
    (hM1 : (indepNbhd G I z₁).card = m) (hM2 : (indepNbhd G I z₂).card = m) :
    ¬Disjoint (indepNbhd G I z₁) (indepNbhd G I z₂) := by
  classical
  intro hdisj0
  let M (v : α) : Finset α := indepNbhd G I v
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  let IsGoodChain (P : List α) : Prop :=
    ∃ hP : P ≠ [], P.IsChain G.Adj ∧
      P.head hP ∉ I ∧ P.getLast hP ∉ I ∧
      (M (P.head hP)).card = m ∧ (M (P.getLast hP)).card = m ∧
      Disjoint (M (P.head hP)) (M (P.getLast hP))
  have hEx : ∃ n, ∃ P : List α, P.length = n ∧ IsGoodChain P := by
    obtain ⟨w⟩ := hconn z₁ z₂
    let p := w.toPath
    have hne : p.1.support ≠ [] := Walk.support_ne_nil p.1
    have hch : p.1.support.IsChain G.Adj := by
      have haux : ∀ {a b : α} (q : G.Walk a b), q.support.IsChain G.Adj := by
        intro a b q
        induction q with
        | nil => exact List.isChain_singleton _
        | @cons x y z hxy q' ih =>
          have hqne := Walk.support_ne_nil q'
          cases hs : q'.support with
          | nil => exact (hqne hs).elim
          | cons u us =>
            have huy : u = y := by have := Walk.head_support q'; simp [hs] at this; exact this
            subst huy; rw [Walk.support_cons, hs]; rw [hs] at ih
            exact List.isChain_cons_cons.mpr ⟨hxy, ih⟩
      exact haux p.1
    refine ⟨p.1.support.length, p.1.support, rfl, hne, hch, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Walk.head_support, Walk.getLast_support, hz1, hz2, hM1, hM2, M, hdisj0]
  let n0 := Nat.find hEx
  obtain ⟨P₀, hP0len, hP0good⟩ := Nat.find_spec hEx
  have hmin : ∀ Q : List α, IsGoodChain Q → n0 ≤ Q.length := fun Q hQ =>
    Nat.find_min' hEx ⟨Q, rfl, hQ⟩
  -- Helper: any minimum-length good chain `P` (`P.length = n0`) is `Nodup`, chordless, has `P.length ≥ 4`!
  have hprops : ∀ P : List α, P.length = n0 → IsGoodChain P →
      P.Nodup ∧
      (∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬G.Adj P[i] P[j]) ∧
      4 ≤ P.length := by
    intro P hPlen ⟨hPne, hPch, hPhI, hPlI, hMh, hMl, hMdj⟩
    have hPne_hl : P.head hPne ≠ P.getLast hPne := by
      intro heq
      have hneM : (M (P.head hPne)).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hneM
      exact Finset.disjoint_left.mp hMdj ha (heq ▸ ha)
    have hPlen2 : 2 ≤ P.length := by
      cases P with
      | nil => exact (hPne rfl).elim
      | cons a t =>
        cases t with
        | nil => simp at hPne_hl
        | cons b s => simp
    have hchord : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬G.Adj P[i] P[j] := by
      intro i j hi hj hij hadj
      let Q := P.take (i + 1) ++ P.drop j
      have htake_ne : P.take (i + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
      have hdrop_ne : P.drop j ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
      have hQne : Q ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
      have htake_ch : (P.take (i + 1)).IsChain G.Adj := isChain_take hPch (i + 1)
      have hdrop_ch : (P.drop j).IsChain G.Adj := isChain_drop hPch j
      have hQch : Q.IsChain G.Adj := by
        refine isChain_append_adj_of htake_ch hdrop_ch ?_
        intro h1 h2
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
        simp only [List.getElem_take, List.getElem_drop, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P.length),
          Nat.add_sub_cancel, Nat.add_zero]
        exact hadj
      have hQhead : Q.head hQne = P.head hPne := by
        dsimp only [Q]; rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp
      have hQlast : Q.getLast hQne = P.getLast hPne := by
        dsimp only [Q]; rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.getElem_drop, List.length_drop]
        congr 1; omega
      have hQgood : IsGoodChain Q := ⟨hQne, hQch, hQhead ▸ hPhI, hQlast ▸ hPlI, hQhead ▸ hMh, hQlast ▸ hMl, hQhead ▸ hQlast ▸ hMdj⟩
      have hQle := hmin Q hQgood
      have hQlen : Q.length = i + 1 + (P.length - j) := by
        simp only [Q, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
      omega
    have hnd : P.Nodup := by
      have hno_dup : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i < j → P[i] = P[j] → False := by
        intro i j hi hj hij heq
        let Q := P.take (i + 1) ++ P.drop (j + 1)
        have htake_ne : P.take (i + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
        have hQne : Q ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
        have htake_ch : (P.take (i + 1)).IsChain G.Adj := isChain_take hPch (i + 1)
        have hdrop_ch : (P.drop (j + 1)).IsChain G.Adj := isChain_drop hPch (j + 1)
        have hQch : Q.IsChain G.Adj := by
          refine isChain_append_adj_of htake_ch hdrop_ch ?_
          intro h1 h2
          have hj1 : j + 1 < P.length := by
            by_contra hge; apply h2; exact List.drop_eq_nil_of_le (by omega)
          rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          simp only [List.getElem_take, List.getElem_drop, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P.length),
            Nat.add_sub_cancel, Nat.add_zero]
          rw [heq]; exact chain_getElem_adj hPch hj1
        have hQhead : Q.head hQne = P.head hPne := by
          dsimp only [Q]; rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
        have hQlast : Q.getLast hQne = P.getLast hPne := by
          by_cases hjend : j + 1 < P.length
          · have hdrop_ne : P.drop (j + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
            dsimp only [Q]; rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem, List.getLast_eq_getElem]
            simp only [List.getElem_drop, List.length_drop]; congr 1; omega
          · have hdnil : P.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
            dsimp only [Q]; simp only [hdnil, List.append_nil, List.getLast_eq_getElem]
            simp only [List.getElem_take, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P.length), Nat.add_sub_cancel]
            rw [heq]; congr 1; omega
        have hQle := hmin Q ⟨hQne, hQch, hQhead ▸ hPhI, hQlast ▸ hPlI, hQhead ▸ hMh, hQlast ▸ hMl, hQhead ▸ hQlast ▸ hMdj⟩
        have hQlen : Q.length ≤ P.length - 1 := by
          simp only [Q, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
          omega
        omega
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      ext; dsimp only
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hno_dup i j hi hj hij heq
      · exact hno_dup j i hj hi hji heq.symm
    -- Now rule out `P.length = 2` and `P.length = 3`!
    have hlen4 : 4 ≤ P.length := by
      by_contra hlt
      have h23 : P.length = 2 ∨ P.length = 3 := by omega
      rcases h23 with h2 | h3
      · cases P with
        | nil => simp at h2
        | cons a t =>
          cases t with
          | nil => simp at h2
          | cons b s =>
            cases s with
            | cons _ _ => simp at h2
            | nil =>
              have hab : G.Adj a b := (List.isChain_cons_cons.mp hPch).1
              have hbd := (indepNbhd_symmDiff_bounds ht5 hIind hPhI hPlI hab.ne).1 hab
              simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hMh hMl hMdj
              have h1 : M a \ M b = M a := Finset.sdiff_eq_self_of_disjoint hMdj
              have h2' : M b \ M a = M b := Finset.sdiff_eq_self_of_disjoint hMdj.symm
              change (M a \ M b).card + (M b \ M a).card ≤ 3 at hbd
              rw [h1, h2', hMh, hMl] at hbd; omega
      · cases P with
        | nil => simp at h3
        | cons a t =>
          cases t with
          | nil => simp at h3
          | cons p s =>
            cases s with
            | nil => simp at h3
            | cons b r =>
              cases r with
              | cons _ _ => simp at h3
              | nil =>
                simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hPhI hPlI hMh hMl hMdj
                have hap : G.Adj a p := (List.isChain_cons_cons.mp hPch).1
                have hpb : G.Adj p b := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hPch).2).1
                have hnab : ¬G.Adj a b := hchord 0 2 (by simp) (by simp) (by omega)
                have hab_ne : a ≠ b := fun h => by
                  have := (List.nodup_cons.mp hnd).1; exact this (h ▸ List.mem_cons_of_mem p List.mem_cons_self)
                have hp_notI : p ∉ I := fun hpI =>
                  Finset.disjoint_left.mp hMdj (mem_indepNbhd.mpr ⟨hpI, hap⟩) (mem_indepNbhd.mpr ⟨hpI, hpb.symm⟩)
                have hMp_le : (M p).card ≤ m := hmaxM p hp_notI
                let A := M a \ M p
                let B := M b \ M p
                have hAB_disj : Disjoint A B := hMdj.mono Finset.sdiff_subset Finset.sdiff_subset
                have hAB_card : m ≤ (A ∪ B).card := by
                  have heq : A ∪ B = (M a ∪ M b) \ M p := (Finset.union_sdiff_distrib _ _ _).symm
                  rw [heq]
                  have h1 := Finset.le_card_sdiff (M p) (M a ∪ M b)
                  rw [Finset.card_union_of_disjoint hMdj, hMh, hMl] at h1; omega
                -- Build induced tree `{a, p, b} ∪ A ∪ B` of size `3 + |A ∪ B| ≥ 6`!
                have hT0 := isTree_induce_singleton G a
                have hT1 := isTree_induce_insert_of_unique_adj hT0 (by simp [hap.ne.symm]) (by simp) hap.symm
                  (fun u hu _ => by simpa using hu)
                have hT2 := isTree_induce_insert_of_unique_adj hT1 (by simp [hpb.ne.symm, hab_ne.symm]) (by simp) hpb.symm (by
                  intro u hu hbu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · rfl
                  · exact (hnab hbu.symm).elim)
                have haddA : ∀ S : Finset α, S ⊆ A →
                    (G.induce ((S ∪ insert b (insert p {a}) : Finset α) : Set α)).IsTree := by
                  intro S; induction S using Finset.induction_on with
                  | empty => intro _; rw [Finset.empty_union]; exact hT2
                  | @insert u S' huS' ih =>
                    intro hsub
                    have huA : u ∈ A := hsub (Finset.mem_insert_self u S')
                    have huI : u ∈ I := hMsub a (Finset.mem_sdiff.mp huA).1
                    have hu_not : u ∉ S' ∪ insert b (insert p {a}) := by
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      rintro (h | rfl | rfl | rfl)
                      · exact huS' h
                      · exact hPlI huI
                      · exact hp_notI huI
                      · exact hPhI huI
                    have hTins := isTree_induce_insert_of_unique_adj
                      (ih (Finset.Subset.trans (Finset.subset_insert u S') hsub)) hu_not
                      (Finset.mem_union_right S' (by simp)) (mem_indepNbhd.mp (Finset.mem_sdiff.mp huA).1).2.symm (by
                      intro w hw huw
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with hwS' | rfl | rfl | rfl
                      · have hwI := hMsub a (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem hwS'))).1
                        exact (hIind huI hwI (fun h => huS' (h ▸ hwS')) huw).elim
                      · exact (Finset.disjoint_left.mp hMdj (Finset.mem_sdiff.mp huA).1 (mem_indepNbhd.mpr ⟨huI, huw.symm⟩)).elim
                      · exact ((Finset.mem_sdiff.mp huA).2 (mem_indepNbhd.mpr ⟨huI, huw.symm⟩)).elim
                      · rfl)
                    rw [← Finset.insert_union] at hTins; exact hTins
                have hTA := haddA A Finset.Subset.rfl
                have haddB : ∀ S : Finset α, S ⊆ B →
                    (G.induce ((S ∪ (A ∪ insert b (insert p {a})) : Finset α) : Set α)).IsTree := by
                  intro S; induction S using Finset.induction_on with
                  | empty => intro _; rw [Finset.empty_union]; exact hTA
                  | @insert u S' huS' ih =>
                    intro hsub
                    have huB : u ∈ B := hsub (Finset.mem_insert_self u S')
                    have huI : u ∈ I := hMsub b (Finset.mem_sdiff.mp huB).1
                    have hu_notA : u ∉ A := fun h => Finset.disjoint_left.mp hAB_disj h huB
                    have hu_not : u ∉ S' ∪ (A ∪ insert b (insert p {a})) := by
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                      rintro (h | h | rfl | rfl | rfl)
                      · exact huS' h
                      · exact hu_notA h
                      · exact hPlI huI
                      · exact hp_notI huI
                      · exact hPhI huI
                    have hTins := isTree_induce_insert_of_unique_adj
                      (ih (Finset.Subset.trans (Finset.subset_insert u S') hsub)) hu_not
                      (Finset.mem_union_right S' (Finset.mem_union_right A (by simp)))
                      (mem_indepNbhd.mp (Finset.mem_sdiff.mp huB).1).2.symm (by
                      intro w hw huw
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with hwS' | hwA | rfl | rfl | rfl
                      · have hwI := hMsub b (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem hwS'))).1
                        exact (hIind huI hwI (fun h => huS' (h ▸ hwS')) huw).elim
                      · have hwI := hMsub a (Finset.mem_sdiff.mp hwA).1
                        exact (hIind huI hwI (fun h => hu_notA (h ▸ hwA)) huw).elim
                      · rfl
                      · exact ((Finset.mem_sdiff.mp huB).2 (mem_indepNbhd.mpr ⟨huI, huw.symm⟩)).elim
                      · exact (Finset.disjoint_left.mp hMdj (mem_indepNbhd.mpr ⟨huI, huw.symm⟩) (Finset.mem_sdiff.mp huB).1).elim)
                    rw [← Finset.insert_union] at hTins; exact hTins
                have hTB := haddB B Finset.Subset.rfl
                have hle := card_le_largestInducedTreeSize hTB
                have hdisj_apb : Disjoint (A ∪ B) (insert b (insert p {a})) := by
                  rw [Finset.disjoint_right]
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  intro hmem; rcases Finset.mem_union.mp hmem with hA | hB
                  · have hwI := hMsub a (Finset.mem_sdiff.mp hA).1
                    rcases hw with rfl | rfl | rfl <;> first | exact hPlI hwI | exact hp_notI hwI | exact hPhI hwI
                  · have hwI := hMsub b (Finset.mem_sdiff.mp hB).1
                    rcases hw with rfl | rfl | rfl <;> first | exact hPlI hwI | exact hp_notI hwI | exact hPhI hwI
                have hcard : (B ∪ (A ∪ insert b (insert p {a}))).card = (A ∪ B).card + 3 := by
                  have heq : B ∪ (A ∪ insert b (insert p {a})) = (A ∪ B) ∪ insert b (insert p {a}) := by
                    ext w; simp [or_comm, or_left_comm]
                  rw [heq, Finset.card_union_of_disjoint hdisj_apb,
                    Finset.card_insert_of_notMem (by simp [hpb.ne.symm, hab_ne.symm]),
                    Finset.card_insert_of_notMem (by simp [hap.ne.symm]), Finset.card_singleton]
                omega
    exact ⟨hnd, hchord, hlen4⟩
  -- Key helper 1: If `P` is a minimum good chain and `P[1] ∈ I`, contradiction!
  have hkill_I : ∀ P : List α, P.length = n0 → IsGoodChain P →
      ∀ h1 : 1 < P.length, P[1] ∈ I → False := by
    intro P hPlen hPgood h1 hp1I
    obtain ⟨hnd, hchord, hlen4⟩ := hprops P hPlen hPgood
    obtain ⟨hPne, hPch, hPhI, hPlI, hMh, hMl, hMdj⟩ := hPgood
    have h0 : 0 < P.length := by omega
    have h2 : 2 < P.length := by omega
    have h3 : 3 < P.length := by omega
    have hhead : P.head hPne = P[0] := List.head_eq_getElem_zero hPne
    rw [hhead] at hPhI hMh hMdj
    have h01 : G.Adj P[0] P[1] := chain_getElem_adj hPch (by omega)
    have h12 : G.Adj P[1] P[2] := chain_getElem_adj hPch (by omega)
    have h23 : G.Adj P[2] P[3] := chain_getElem_adj hPch (by omega)
    have hp2_notI : P[2] ∉ I := fun h => hIind hp1I h h12.ne h12
    -- `M P[0] ⊈ M P[2]` (else `M P[2] = M P[0]` and `P.drop 2` is a strictly shorter good chain!).
    have hex_a : ∃ a ∈ M P[0], a ∉ M P[2] := by
      by_contra hsub; push Not at hsub
      have hMeq : M P[2] = M P[0] :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hMh]; exact hmaxM P[2] hp2_notI)).symm
      have hdrop_ne : P.drop 2 ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
      have hdrop_ch : (P.drop 2).IsChain G.Adj := isChain_drop hPch 2
      have hdh : (P.drop 2).head hdrop_ne = P[2] := by rw [List.head_eq_getElem_zero]; simp
      have hdl : (P.drop 2).getLast hdrop_ne = P.getLast hPne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      have hle := hmin (P.drop 2) ⟨hdrop_ne, hdrop_ch, hdh ▸ hp2_notI, hdl ▸ hPlI,
        hdh ▸ hMeq ▸ hMh, hdl ▸ hMl, hdh ▸ hdl ▸ hMeq ▸ hMdj⟩
      simp only [List.length_drop] at hle; omega
    obtain ⟨a, ha0, ha_not2⟩ := hex_a
    have haI : a ∈ I := hMsub P[0] ha0
    have ha_adj0 : G.Adj a P[0] := (mem_indepNbhd.mp ha0).2.symm
    have ha_not_adj2 : ¬G.Adj a P[2] := fun h => ha_not2 (mem_indepNbhd.mpr ⟨haI, h.symm⟩)
    -- `a` cannot be adjacent to any `P[k]` for `k ≥ 3` (else `[P[0], a] ++ P.drop k` is strictly shorter!).
    have ha_no_ge3 : ∀ (k : ℕ) (hk : k < P.length), 3 ≤ k → ¬G.Adj a P[k] := by
      intro k hk hk3 hadj
      let Q := P[0] :: a :: P.drop k
      have hdk_ne : P.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
      have hdk_ch : (P.drop k).IsChain G.Adj := isChain_drop hPch k
      have hQch : Q.IsChain G.Adj := by
        refine List.isChain_cons_cons.mpr ⟨ha_adj0.symm, isChain_append_adj_of (List.isChain_singleton a) hdk_ch ?_⟩
        intro _ _; rw [List.getLast_singleton, List.head_eq_getElem_zero]; simpa using hadj
      have hQl : Q.getLast (List.cons_ne_nil _ _) = P.getLast hPne := by
        dsimp only [Q]; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hdk_ne,
          List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      have hle := hmin Q ⟨List.cons_ne_nil _ _, hQch, hPhI, hQl ▸ hPlI, hMh, hQl ▸ hMl, hQl ▸ hMdj⟩
      simp only [Q, List.length_cons, List.length_drop] at hle; omega
    have ha_ne1 : a ≠ P[1] := fun h => ha_not_adj2 (h ▸ h12)
    have ha_not_adj1 : ¬G.Adj a P[1] := fun h => hIind haI hp1I ha_ne1 h
    have hnd_ne : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
      fun i j hi hj hij h => hij (by simpa using List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
    by_cases hlen5 : 5 ≤ P.length
    · -- `a - P[0] - P[1] - P[2] - P[3] - P[4]` is an induced `P₆`!
      have h4 : 4 < P.length := by omega
      have h34 : G.Adj P[3] P[4] := chain_getElem_adj hPch (by omega)
      have ha_ne : ∀ (k : ℕ) (hk : k < P.length), k ≠ 0 → a ≠ P[k] := fun k hk hk0 heq => by
        subst heq
        rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
        · exact ha_ne1 rfl
        · exact hp2_notI haI
        · exact hchord 0 k h0 hk (by omega) ha_adj0.symm
      exact no_P6_of_tree_le_five ht5 ha_adj0 h01 h12 h23 h34
        ha_not_adj1 ha_not_adj2 (ha_no_ge3 3 h3 (by omega)) (ha_no_ge3 4 h4 (by omega))
        (hchord 0 2 h0 h2 (by omega)) (hchord 0 3 h0 h3 (by omega)) (hchord 0 4 h0 h4 (by omega))
        (hchord 1 3 h1 h3 (by omega)) (hchord 1 4 h1 h4 (by omega))
        (hchord 2 4 h2 h4 (by omega))
        ha_ne1 (ha_ne 2 h2 (by omega)) (ha_ne 3 h3 (by omega)) (ha_ne 4 h4 (by omega))
        (hnd_ne 0 2 h0 h2 (by omega)) (hnd_ne 0 3 h0 h3 (by omega)) (hnd_ne 0 4 h0 h4 (by omega))
        (hnd_ne 1 3 h1 h3 (by omega)) (hnd_ne 1 4 h1 h4 (by omega)) (hnd_ne 2 4 h2 h4 (by omega))
    · -- `P.length = 4` (`P = [P[0], P[1], P[2], P[3]]`), so `P.getLast = P[3]`!
      have hPlen4 : P.length = 4 := by omega
      have hlast : P.getLast hPne = P[3] := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast] at hPlI hMl hMdj
      -- Since `P[1] ∈ M P[2] ∩ M P[0]` and `Disjoint (M P[0]) (M P[3])`, `P[1] ∈ M P[2] \ M P[3]`,
      -- so `M P[3] ⊈ M P[2]` (as `|M P[2]| ≤ m = |M P[3]|`)!
      have hex_b : ∃ b ∈ M P[3], b ∉ M P[2] := by
        by_contra hsub; push Not at hsub
        have hMeq : M P[2] = M P[3] :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hMl]; exact hmaxM P[2] hp2_notI)).symm
        have hp1_in2 : P[1] ∈ M P[2] := mem_indepNbhd.mpr ⟨hp1I, h12.symm⟩
        rw [hMeq] at hp1_in2
        exact Finset.disjoint_left.mp hMdj (mem_indepNbhd.mpr ⟨hp1I, h01⟩) hp1_in2
      obtain ⟨b, hb3, hb_not2⟩ := hex_b
      have hbI : b ∈ I := hMsub P[3] hb3
      have hb_adj3 : G.Adj P[3] b := (mem_indepNbhd.mp hb3).2
      have hb_not_adj2 : ¬G.Adj P[2] b := fun h => hb_not2 (mem_indepNbhd.mpr ⟨hbI, h⟩)
      have hb_not0 : b ∉ M P[0] := Finset.disjoint_right.mp hMdj hb3
      have hb_not_adj0 : ¬G.Adj P[0] b := fun h => hb_not0 (mem_indepNbhd.mpr ⟨hbI, h⟩)
      have hba_ne : a ≠ b := fun h => hb_not0 (h ▸ ha0)
      have hb_ne1 : P[1] ≠ b := fun h => hb_not0 (h ▸ mem_indepNbhd.mpr ⟨hp1I, h01⟩)
      have hb_not_adj1 : ¬G.Adj P[1] b := fun h => hIind hp1I hbI hb_ne1 h
      have ha_not_adjb : ¬G.Adj a b := fun h => hIind haI hbI hba_ne h
      have ha_ne2 : a ≠ P[2] := fun h => hp2_notI (h ▸ haI)
      have ha_ne3 : a ≠ P[3] := fun h => hPlI (h ▸ haI)
      have hb_ne0 : P[0] ≠ b := fun h => hPhI (h ▸ hbI)
      have hb_ne2 : P[2] ≠ b := fun h => hp2_notI (h ▸ hbI)
      exact no_P6_of_tree_le_five ht5 ha_adj0 h01 h12 h23 hb_adj3
        ha_not_adj1 ha_not_adj2 (ha_no_ge3 3 h3 (by omega)) ha_not_adjb
        (hchord 0 2 h0 h2 (by omega)) (hchord 0 3 h0 h3 (by omega)) hb_not_adj0
        (hchord 1 3 h1 h3 (by omega)) hb_not_adj1 hb_not_adj2
        ha_ne1 ha_ne2 ha_ne3 hba_ne
        (hnd_ne 0 2 h0 h2 (by omega)) (hnd_ne 0 3 h0 h3 (by omega)) hb_ne0
        (hnd_ne 1 3 h1 h3 (by omega)) hb_ne1 hb_ne2
  -- Helper 2: Reversing a good chain gives a good chain of the same length.
  have hrev_good : ∀ P : List α, IsGoodChain P → IsGoodChain P.reverse := by
    intro P ⟨hPne, hPch, hPhI, hPlI, hMh, hMl, hMdj⟩
    have hrev_ne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPne
    refine ⟨hrev_ne, isChain_reverse_of hPch, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head_reverse]; exact hPlI
    · rw [List.getLast_reverse]; exact hPhI
    · rw [List.head_reverse]; exact hMl
    · rw [List.getLast_reverse]; exact hMh
    · rw [List.head_reverse, List.getLast_reverse]; exact hMdj.symm
  -- Now work on `P₀` (`P₀.length = n0`)!
  obtain ⟨hnd, hchord, hlen4⟩ := hprops P₀ hP0len hP0good
  obtain ⟨hPne, hPch, hPhI, hPlI, hMh, hMl, hMdj⟩ := hP0good
  have h0 : 0 < P₀.length := by omega
  have h1 : 1 < P₀.length := by omega
  have h2 : 2 < P₀.length := by omega
  have h3 : 3 < P₀.length := by omega
  have hhead : P₀.head hPne = P₀[0] := List.head_eq_getElem_zero hPne
  rw [hhead] at hPhI hMh hMdj
  have h01 : G.Adj P₀[0] P₀[1] := chain_getElem_adj hPch (by omega)
  have h12 : G.Adj P₀[1] P₀[2] := chain_getElem_adj hPch (by omega)
  have h23 : G.Adj P₀[2] P₀[3] := chain_getElem_adj hPch (by omega)
  have hp1_notI : P₀[1] ∉ I := fun h => hkill_I P₀ hP0len ⟨hPne, hPch, hhead ▸ hPhI, hPlI, hhead ▸ hMh, hMl, hhead ▸ hMdj⟩ h1 h
  -- Pick `a ∈ M P₀[0] \ M P₀[1]` (exists since `P₀.drop 1` cannot be a good chain!).
  have hex_a : ∃ a ∈ M P₀[0], a ∉ M P₀[1] := by
    by_contra hsub; push Not at hsub
    have hMeq : M P₀[1] = M P₀[0] :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hMh]; exact hmaxM P₀[1] hp1_notI)).symm
    have hd1_ne : P₀.drop 1 ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
    have hd1_ch : (P₀.drop 1).IsChain G.Adj := isChain_drop hPch 1
    have hdh : (P₀.drop 1).head hd1_ne = P₀[1] := by rw [List.head_eq_getElem_zero]; simp
    have hdl : (P₀.drop 1).getLast hd1_ne = P₀.getLast hPne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have hle := hmin (P₀.drop 1) ⟨hd1_ne, hd1_ch, hdh ▸ hp1_notI, hdl ▸ hPlI,
      hdh ▸ hMeq ▸ hMh, hdl ▸ hMl, hdh ▸ hdl ▸ hMeq ▸ hMdj⟩
    simp only [List.length_drop] at hle; omega
  obtain ⟨a, ha0, ha_not1⟩ := hex_a
  have haI : a ∈ I := hMsub P₀[0] ha0
  have ha_adj0 : G.Adj a P₀[0] := (mem_indepNbhd.mp ha0).2.symm
  have ha_not_adj1 : ¬G.Adj a P₀[1] := fun h => ha_not1 (mem_indepNbhd.mpr ⟨haI, h.symm⟩)
  -- `a` cannot be adjacent to `P₀[2]` (else `P₀[0] :: a :: P₀.drop 2` has length `n0` and index-1 in `I` → `hkill_I`!).
  have ha_not_adj2 : ¬G.Adj a P₀[2] := by
    intro hadj
    let Q := P₀[0] :: a :: P₀.drop 2
    have hd2_ne : P₀.drop 2 ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
    have hd2_ch : (P₀.drop 2).IsChain G.Adj := isChain_drop hPch 2
    have hQch : Q.IsChain G.Adj := by
      refine List.isChain_cons_cons.mpr ⟨ha_adj0.symm, isChain_append_adj_of (List.isChain_singleton a) hd2_ch ?_⟩
      intro _ _; rw [List.getLast_singleton, List.head_eq_getElem_zero]; simpa using hadj
    have hQl : Q.getLast (List.cons_ne_nil _ _) = P₀.getLast hPne := by
      dsimp only [Q]; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hd2_ne,
        List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have hQlen : Q.length = n0 := by simp only [Q, List.length_cons, List.length_drop]; omega
    exact hkill_I Q hQlen ⟨List.cons_ne_nil _ _, hQch, hPhI, hQl ▸ hPlI, hMh, hQl ▸ hMl, hQl ▸ hMdj⟩ (by simp [Q]) haI
  -- `a` cannot be adjacent to any `P₀[k]` for `k ≥ 3` (minimality!).
  have ha_no_ge3 : ∀ (k : ℕ) (hk : k < P₀.length), 3 ≤ k → ¬G.Adj a P₀[k] := by
    intro k hk hk3 hadj
    let Q := P₀[0] :: a :: P₀.drop k
    have hdk_ne : P₀.drop k ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
    have hdk_ch : (P₀.drop k).IsChain G.Adj := isChain_drop hPch k
    have hQch : Q.IsChain G.Adj := by
      refine List.isChain_cons_cons.mpr ⟨ha_adj0.symm, isChain_append_adj_of (List.isChain_singleton a) hdk_ch ?_⟩
      intro _ _; rw [List.getLast_singleton, List.head_eq_getElem_zero]; simpa using hadj
    have hQl : Q.getLast (List.cons_ne_nil _ _) = P₀.getLast hPne := by
      dsimp only [Q]; rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hdk_ne,
        List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have hle := hmin Q ⟨List.cons_ne_nil _ _, hQch, hPhI, hQl ▸ hPlI, hMh, hQl ▸ hMl, hQl ▸ hMdj⟩
    simp only [Q, List.length_cons, List.length_drop] at hle; omega
  have hnd_ne : ∀ (i j : ℕ) (hi : i < P₀.length) (hj : j < P₀.length), i ≠ j → P₀[i] ≠ P₀[j] :=
    fun i j hi hj hij h => hij (by simpa using List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  by_cases hlen5 : 5 ≤ P₀.length
  · have h4 : 4 < P₀.length := by omega
    have h34 : G.Adj P₀[3] P₀[4] := chain_getElem_adj hPch (by omega)
    have ha_ne : ∀ (k : ℕ) (hk : k < P₀.length), k ≠ 0 → a ≠ P₀[k] := fun k hk hk0 heq => by
      subst heq
      rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
      · exact hp1_notI haI
      · exact hchord 0 k h0 hk hk2 ha_adj0.symm
    exact no_P6_of_tree_le_five ht5 ha_adj0 h01 h12 h23 h34
      ha_not_adj1 ha_not_adj2 (ha_no_ge3 3 h3 (by omega)) (ha_no_ge3 4 h4 (by omega))
      (hchord 0 2 h0 h2 (by omega)) (hchord 0 3 h0 h3 (by omega)) (hchord 0 4 h0 h4 (by omega))
      (hchord 1 3 h1 h3 (by omega)) (hchord 1 4 h1 h4 (by omega))
      (hchord 2 4 h2 h4 (by omega))
      (ha_ne 1 h1 (by omega)) (ha_ne 2 h2 (by omega)) (ha_ne 3 h3 (by omega)) (ha_ne 4 h4 (by omega))
      (hnd_ne 0 2 h0 h2 (by omega)) (hnd_ne 0 3 h0 h3 (by omega)) (hnd_ne 0 4 h0 h4 (by omega))
      (hnd_ne 1 3 h1 h3 (by omega)) (hnd_ne 1 4 h1 h4 (by omega)) (hnd_ne 2 4 h2 h4 (by omega))
  · -- `P₀.length = 4`: symmetric argument at `P₀[3]` gives `b ∈ M P₀[3] \ M P₀[2]` missing `P₀[0], P₀[1], P₀[2], a`!
    have hPlen4 : P₀.length = 4 := by omega
    have hlast : P₀.getLast hPne = P₀[3] := by rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast] at hPlI hMl hMdj
    have hP0good' : IsGoodChain P₀ := ⟨hPne, hPch, hhead ▸ hPhI, hlast ▸ hPlI, hhead ▸ hMh, hlast ▸ hMl, hhead ▸ hlast ▸ hMdj⟩
    have hp2_notI : P₀[2] ∉ I := by
      intro hp2I
      have hrev_len : P₀.reverse.length = n0 := by rw [List.length_reverse]; exact hP0len
      have h1rev : 1 < P₀.reverse.length := by rw [List.length_reverse]; omega
      have hidx : P₀.reverse[1]'h1rev = P₀[2] := by
        rw [List.getElem_reverse]; congr 1; omega
      exact hkill_I P₀.reverse hrev_len (hrev_good P₀ hP0good') h1rev (hidx ▸ hp2I)
    have hex_b : ∃ b ∈ M P₀[3], b ∉ M P₀[2] := by
      by_contra hsub; push Not at hsub
      have hMeq : M P₀[2] = M P₀[3] :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hMl]; exact hmaxM P₀[2] hp2_notI)).symm
      let Q := [P₀[0], P₀[1], P₀[2]]
      have hQch : Q.IsChain G.Adj := List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩
      have hle := hmin Q ⟨List.cons_ne_nil _ _, hQch, hPhI, hp2_notI, hMh, hMeq ▸ hMl, hMeq ▸ hMdj⟩
      simp only [Q, List.length_cons, List.length_nil] at hle; omega
    obtain ⟨b, hb3, hb_not2⟩ := hex_b
    have hbI : b ∈ I := hMsub P₀[3] hb3
    have hb_adj3 : G.Adj P₀[3] b := (mem_indepNbhd.mp hb3).2
    have hb_not_adj2 : ¬G.Adj P₀[2] b := fun h => hb_not2 (mem_indepNbhd.mpr ⟨hbI, h⟩)
    have hb_not0 : b ∉ M P₀[0] := Finset.disjoint_right.mp hMdj hb3
    have hb_not_adj0 : ¬G.Adj P₀[0] b := fun h => hb_not0 (mem_indepNbhd.mpr ⟨hbI, h⟩)
    have hb_not_adj1 : ¬G.Adj P₀[1] b := by
      intro hadj
      let Q := [P₀[3], b, P₀[1], P₀[0]]
      have hQch : Q.IsChain G.Adj :=
        List.isChain_cons_cons.mpr ⟨hb_adj3, List.isChain_cons_cons.mpr ⟨hadj.symm,
          List.isChain_cons_cons.mpr ⟨h01.symm, List.isChain_singleton _⟩⟩⟩
      have hQlen : Q.length = n0 := by simp [Q]; omega
      exact hkill_I Q hQlen ⟨List.cons_ne_nil _ _, hQch, hPlI, hPhI, hMl, hMh, hMdj.symm⟩ (by simp [Q]) hbI
    have hab_ne : a ≠ b := fun h => hb_not0 (h ▸ ha0)
    have ha_not_adjb : ¬G.Adj a b := fun h => hIind haI hbI hab_ne h
    exact no_P6_of_tree_le_five ht5 ha_adj0 h01 h12 h23 hb_adj3
      ha_not_adj1 ha_not_adj2 (ha_no_ge3 3 h3 (by omega)) ha_not_adjb
      (hchord 0 2 h0 h2 (by omega)) (hchord 0 3 h0 h3 (by omega)) hb_not_adj0
      (hchord 1 3 h1 h3 (by omega)) hb_not_adj1 hb_not_adj2
      (fun h => hp1_notI (h ▸ haI)) (fun h => hp2_notI (h ▸ haI)) (fun h => hPlI (h ▸ haI)) hab_ne
      (hnd_ne 0 2 h0 h2 (by omega)) (hnd_ne 0 3 h0 h3 (by omega)) (fun h => hPhI (h ▸ hbI))
      (hnd_ne 1 3 h1 h3 (by omega)) (fun h => hp1_notI (h ▸ hbI)) (fun h => hp2_notI (h ▸ hbI))

/-- **Pairwise `(m - 1)`-Intersection Theorem (`m ∈ {3, 4}`, `tree(G) ≤ 5`)**:
If `G` is connected, `tree(G) ≤ 5`, `I` is an independent set, and `∀ x ∉ I, |M(x)| ≤ m` with
`3 ≤ m`, then ANY two vertices `z₁, z₂ ∉ I` with `|M(z₁)| = m` and `|M(z₂)| = m` satisfy
`m - 1 ≤ (M z₁ ∩ M z₂).card`. -/
theorem k3_pairwise_inter_maxNbhd
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (hm3 : 3 ≤ m)
    (hmaxM : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ m)
    {z₁ z₂ : α} (hz1 : z₁ ∉ I) (hz2 : z₂ ∉ I)
    (hM1 : (indepNbhd G I z₁).card = m) (hM2 : (indepNbhd G I z₂).card = m) :
    m - 1 ≤ (indepNbhd G I z₁ ∩ indepNbhd G I z₂).card := by
  by_cases heq : z₁ = z₂
  · subst heq; rw [Finset.inter_self, hM1]; omega
  · have hndj := k3_no_disjoint_maxNbhd G hconn ht5 I hIind hm3 hmaxM hz1 hz2 hM1 hM2
    have hinter_ne : (indepNbhd G I z₁ ∩ indepNbhd G I z₂).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt Finset.disjoint_iff_inter_eq_empty.mpr hndj)
    have hbd := indepNbhd_symmDiff_bounds ht5 hIind hz1 hz2 heq
    have hsum3 : (indepNbhd G I z₁ \ indepNbhd G I z₂).card +
        (indepNbhd G I z₂ \ indepNbhd G I z₁).card ≤ 3 := by
      by_cases hadj : G.Adj z₁ z₂
      · exact hbd.1 hadj
      · have hle2 : (indepNbhd G I z₁ \ indepNbhd G I z₂).card +
            (indepNbhd G I z₂ \ indepNbhd G I z₁).card ≤ 2 := hbd.2 hadj hinter_ne
        omega
    have h1 : (indepNbhd G I z₁ \ indepNbhd G I z₂).card + (indepNbhd G I z₁ ∩ indepNbhd G I z₂).card = m := by
      rw [Finset.card_sdiff_add_card_inter, hM1]
    have h2 : (indepNbhd G I z₂ \ indepNbhd G I z₁).card + (indepNbhd G I z₁ ∩ indepNbhd G I z₂).card = m := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hM2]
    omega

/-! ### Section 3: Pure Combinatorial Dichotomy for `(r - 1)`-Intersecting `r`-Families -/

/-- **Erdős–Ko–Rado / Delta-System Dichotomy for Pairwise `(r - 1)`-Intersecting `r`-Families**:
Let `ℱ` be a finite family of `r`-element finsets (`2 ≤ r`) such that every pair of distinct
members `A ≠ B ∈ ℱ` satisfies `(A ∩ B).card = r - 1`. Then ONE of the following holds:
1. `ℱ.card ≤ 1`;
2. **Sunflower (`(r - 1)`-Core)**: `2 ≤ ℱ.card` and `∃ K, K.card = r - 1 ∧ ∀ A ∈ ℱ, K ⊆ A`;
3. **Contained in an `(r + 1)`-set**: `3 ≤ ℱ.card ∧ ℱ.card ≤ r + 1` and
   `∃ U, U.card = r + 1 ∧ ∀ A ∈ ℱ, A ⊆ U` (and `U ⊆ ℱ.biUnion id`). -/
theorem pairwise_inter_pred_dichotomy {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) {r : ℕ} (hr2 : 2 ≤ r)
    (hcard : ∀ A ∈ ℱ, A.card = r)
    (hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = r - 1) :
    ℱ.card ≤ 1 ∨
    (2 ≤ ℱ.card ∧ ∃ K : Finset α, K.card = r - 1 ∧ ∀ A ∈ ℱ, K ⊆ A) ∨
    (3 ≤ ℱ.card ∧ ℱ.card ≤ r + 1 ∧ ∃ U : Finset α, U.card = r + 1 ∧ (∀ A ∈ ℱ, A ⊆ U) ∧ U ⊆ ℱ.biUnion id) := by
  by_cases h1 : ℱ.card ≤ 1
  · exact Or.inl h1
  have hge2 : 2 ≤ ℱ.card := by omega
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < ℱ.card)
  let K : Finset α := A ∩ B
  have hKcard : K.card = r - 1 := hinter A hA B hB hAB
  by_cases hsun : ∀ C ∈ ℱ, K ⊆ C
  · exact Or.inr (Or.inl ⟨hge2, K, hKcard, hsun⟩)
  · -- Some `C ∈ ℱ` does NOT contain `K`! Then `U := A ∪ B` has size `r + 1` and contains ALL of `ℱ`!
    push Not at hsun
    obtain ⟨C, hC, hKnotC⟩ := hsun
    let U : Finset α := A ∪ B
    have hUcard : U.card = r + 1 := by
      dsimp only [U]
      have h1' := Finset.card_union_add_card_inter A B
      rw [hcard A hA, hcard B hB, show (A ∩ B).card = r - 1 from hKcard] at h1'; omega
    have hUsub_bi : U ⊆ ℱ.biUnion id := fun x hx => by
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
    have hCneA : C ≠ A := fun h => hKnotC (h ▸ Finset.inter_subset_left)
    have hCneB : C ≠ B := fun h => hKnotC (h ▸ Finset.inter_subset_right)
    have hFge3 : 3 ≤ ℱ.card := by
      have hsub : ({A, B, C} : Finset (Finset α)) ⊆ ℱ := fun X hX => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hAB, hCneA.symm]),
        Finset.card_insert_of_notMem (by simp [hCneB.symm]), Finset.card_singleton] at hle
      exact hle
    -- First show `C ⊆ U = A ∪ B`!
    have hCsubU : C ⊆ U := by
      -- Pick `x ∈ K \ C`, `a ∈ A \ B`, `b ∈ B \ A`; `|C ∩ A| = r - 1` and `|C ∩ B| = r - 1` force `a, b ∈ C`
      -- and `C = (K.erase x) ∪ {a, b} ⊆ A ∪ B`!
      have hCK_lt : (C ∩ K).card < K.card := by
        have hss : C ∩ K ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun heq => hKnotC (heq ▸ Finset.inter_subset_left)⟩
        exact Finset.card_lt_card hss
      -- Since `C ∩ A = (C ∩ K) ∪ (C ∩ (A \ B))` and `|A \ B| = 1`, we get `|C ∩ K| ≥ r - 2`,
      -- and `|C ∩ (A ∪ B)| = |C ∩ A| + |C ∩ B| - |C ∩ K| ≥ (r - 1) + (r - 1) - (r - 2) = r = |C|`!
      have hCU_eq : C ∩ U = (C ∩ A) ∪ (C ∩ B) := Finset.inter_union_distrib_left C A B
      have hCAB_eq : (C ∩ A) ∩ (C ∩ B) = C ∩ K := by
        ext z; simp [K]; tauto
      have h1' := Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
      rw [← hCU_eq, hCAB_eq, hinter C hC A hA hCneA, hinter C hC B hB hCneB] at h1'
      have hCU_ge : r ≤ (C ∩ U).card := by omega
      have hCU_eq_C : C ∩ U = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard C hC]; omega)
      exact hCU_eq_C ▸ Finset.inter_subset_right
    -- Now show EVERY `D ∈ ℱ` satisfies `D ⊆ U`!
    have hallU : ∀ D ∈ ℱ, D ⊆ U := by
      intro D hD
      by_cases hDA : D = A
      · exact hDA ▸ Finset.subset_union_left
      by_cases hDB : D = B
      · exact hDB ▸ Finset.subset_union_right
      by_cases hDC : D = C
      · exact hDC ▸ hCsubU
      by_cases hKD : K ⊆ D
      · -- `K ⊆ D`, `|D| = r`, so `D = insert d K` for some `d ∉ K`.
        -- Wait: `|D ∩ C| = r - 1` and `|K ∩ C| ≤ r - 2` forces `d ∈ C ⊆ U`!!
        have hKC_le : (K ∩ C).card ≤ r - 2 := by
          have hss : K ∩ C ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
            fun heq => hKnotC (heq ▸ Finset.inter_subset_right)⟩
          have := Finset.card_lt_card hss; omega
        have hDC_sub : D ∩ C ⊆ (K ∩ C) ∪ (D \ K) := fun z hz => by
          by_cases hzK : z ∈ K
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzK, (Finset.mem_inter.mp hz).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, hzK⟩)
        have hDK_card : (D \ K).card = 1 := by
          rw [Finset.card_sdiff_of_subset hKD, hcard D hD, hKcard]; omega
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hDK_card
        have hdC : d ∈ C := by
          by_contra hd_notC
          have hsub' : D ∩ C ⊆ K ∩ C := fun z hz => by
            rcases Finset.mem_union.mp (hDC_sub hz) with h1' | h2'
            · exact h1'
            · rw [hd_eq] at h2'; exact (hd_notC ((Finset.mem_singleton.mp h2') ▸ (Finset.mem_inter.mp hz).2)).elim
          have hle := Finset.card_le_card hsub'
          rw [hinter D hD C hC hDC] at hle; omega
        intro z hzD
        by_cases hzK : z ∈ K
        · exact Finset.subset_union_left (Finset.inter_subset_left hzK)
        · have hz_sdiff : z ∈ D \ K := Finset.mem_sdiff.mpr ⟨hzD, hzK⟩
          rw [hd_eq] at hz_sdiff
          exact hCsubU ((Finset.mem_singleton.mp hz_sdiff) ▸ hdC)
      · -- `¬K ⊆ D`: exact same counting as for `C`!
        have hDK_lt : (D ∩ K).card < K.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => hKD (heq ▸ Finset.inter_subset_left)⟩)
        have hDU_eq : D ∩ U = (D ∩ A) ∪ (D ∩ B) := Finset.inter_union_distrib_left D A B
        have hDAB_eq : (D ∩ A) ∩ (D ∩ B) = D ∩ K := by ext z; simp [K]; tauto
        have h1' := Finset.card_union_add_card_inter (D ∩ A) (D ∩ B)
        rw [← hDU_eq, hDAB_eq, hinter D hD A hA hDA, hinter D hD B hB hDB] at h1'
        have hDU_eq_D : D ∩ U = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard D hD]; omega)
        exact hDU_eq_D ▸ Finset.inter_subset_right
    -- Finally `ℱ.card ≤ r + 1` via injection `D ↦ U \ D` (each is a singleton in `U`)!
    have hFle : ℱ.card ≤ r + 1 := by
      have hinj : Set.InjOn (fun D : Finset α => U \ D) (ℱ : Set (Finset α)) := by
        intro D₁ hD1 D₂ hD2 heq
        dsimp only at heq
        have h1' := Finset.sdiff_sdiff_eq_self (hallU D₁ hD1)
        have h2' := Finset.sdiff_sdiff_eq_self (hallU D₂ hD2)
        rw [← h1', ← h2', heq]
      have hsub : ℱ.image (fun D => U \ D) ⊆ U.image (fun u => ({u} : Finset α)) := by
        intro X hX
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hX
        have h1c : (U \ D).card = 1 := by rw [Finset.card_sdiff_of_subset (hallU D hD), hUcard, hcard D hD]; omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1c
        have huU : u ∈ U := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
        exact Finset.mem_image.mpr ⟨u, huU, hu_eq.symm⟩
      calc ℱ.card = (ℱ.image (fun D => U \ D)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (U.image (fun u => ({u} : Finset α))).card := Finset.card_le_card hsub
        _ ≤ U.card := Finset.card_image_le
        _ = r + 1 := hUcard
    exact Or.inr (Or.inr ⟨hFge3, hFle, U, hUcard, hallU, hUsub_bi⟩)

/-! ### Section 4: Master 8-Case Exhaustive Classification (`|I| ≥ 6`, `tree(G) ≤ 5`) -/

/-- **Master 8-Case Taxonomy (`|I| ≥ 6`, `tree(G) ≤ 5`)**:
Let `G` be a connected finite simple graph with `largestInducedTreeSize G ≤ 5` and a maximum
independent set `I` of size `6 ≤ I.card` (with `S = univ \ I` nonempty). Let `M x = indepNbhd G I x`
and let `m = S.sup (fun x => (M x).card)` be the maximum `I`-degree in `S`, and
`ℱ_m = (S.filter (fun x => (M x).card = m)).image M`. Then EXACTLY ONE of the 8 regimes holds
(with Full 5-Core `|ℱ₄| ≥ 4` already eliminated by `k3_fiveCore_elimination`!):
1. `m = 1` (`∀ x ∉ I, (M x).card = 1`),
2. `m = 2` (`∀ x ∉ I, (M x).card ≤ 2` and `∃ x ∉ I, (M x).card = 2`),
3. `m = 4`, **Single 4-set** (`ℱ₄.card = 1`),
4. `m = 4`, **3-Core** (`2 ≤ ℱ₄.card`, `∃ K ⊆ I, K.card = 3 ∧ ∀ A ∈ ℱ₄, K ⊆ A`),
5. `m = 4`, **3-of-5 Core** (`ℱ₄.card = 3`, `∃ U ⊆ I, U.card = 5 ∧ ∀ A ∈ ℱ₄, A ⊆ U`),
6. `m = 3`, **Single 3-set** (`ℱ₃.card = 1`),
7. `m = 3`, **2-Core** (`2 ≤ ℱ₃.card`, `∃ K ⊆ I, K.card = 2 ∧ ∀ A ∈ ℱ₃, K ⊆ A`),
8. `m = 3`, **4-Core** (`3 ≤ ℱ₃.card ∧ ℱ₃.card ≤ 4`, `∃ U ⊆ I, U.card = 4 ∧ ∀ A ∈ ℱ₃, A ⊆ U`). -/
theorem k3_maxNbhd_classification
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) :
    let M (v : α) : Finset α := indepNbhd G I v
    let S : Finset α := Finset.univ \ I
    let S₄ : Finset α := S.filter (fun x => (M x).card = 4)
    let S₃ : Finset α := S.filter (fun x => (M x).card = 3)
    let ℱ₄ : Finset (Finset α) := S₄.image M
    let ℱ₃ : Finset (Finset α) := S₃.image M
    (∀ x : α, x ∉ I → (M x).card = 1) ∨
    ((∀ x : α, x ∉ I → (M x).card ≤ 2) ∧ ∃ x : α, x ∉ I ∧ (M x).card = 2) ∨
    (ℱ₄.card = 1) ∨
    (2 ≤ ℱ₄.card ∧ ∃ K ⊆ I, K.card = 3 ∧ ∀ A ∈ ℱ₄, K ⊆ A) ∨
    (ℱ₄.card = 3 ∧ ∃ U ⊆ I, U.card = 5 ∧ ∀ A ∈ ℱ₄, A ⊆ U) ∨
    ((∀ x : α, x ∉ I → (M x).card ≤ 3) ∧ ℱ₃.card = 1) ∨
    ((∀ x : α, x ∉ I → (M x).card ≤ 3) ∧ 2 ≤ ℱ₃.card ∧ ∃ K ⊆ I, K.card = 2 ∧ ∀ A ∈ ℱ₃, K ⊆ A) ∨
    ((∀ x : α, x ∉ I → (M x).card ≤ 3) ∧ 3 ≤ ℱ₃.card ∧ ℱ₃.card ≤ 4 ∧ ∃ U ⊆ I, U.card = 4 ∧ ∀ A ∈ ℱ₃, A ⊆ U) := by
  classical
  intro M S S₄ S₃ ℱ₄ ℱ₃
  have hMbounds : ∀ x : α, x ∉ I → 1 ≤ (M x).card ∧ (M x).card ≤ 4 :=
    fun x hx => indepNbhd_card_bounds ht5 hIind hImax hx
  have hMsub : ∀ x, M x ⊆ I := fun x a ha => (mem_indepNbhd.mp ha).1
  by_cases hS4ne : S₄.Nonempty
  · -- `m = 4`!
    have hF4ne : ℱ₄.Nonempty := hS4ne.image M
    have hF4card : ∀ A ∈ ℱ₄, A.card = 4 := fun A hA => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA; exact (Finset.mem_filter.mp hx).2
    have hF4inter : ∀ A ∈ ℱ₄, ∀ B ∈ ℱ₄, A ≠ B → (A ∩ B).card = 3 := by
      intro A hA B hB hAB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
      have hxI : x ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
      have hyI : y ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      have hge3 : 3 ≤ (M x ∩ M y).card := k3_pairwise_inter_maxNbhd G hconn ht5 I hIind (m := 4) (by omega)
        (fun v hv => (hMbounds v hv).2) hxI hyI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      have hlt4 : (M x ∩ M y).card < 4 := by
        have hss : M x ∩ M y ⊂ M x := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => by
          apply hAB
          exact Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
            (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])⟩
        have := Finset.card_lt_card hss; rw [(Finset.mem_filter.mp hx).2] at this; exact this
      omega
    rcases pairwise_inter_pred_dichotomy ℱ₄ (r := 4) (by omega) hF4card hF4inter with
        h1 | ⟨hge2, K, hK3, hKall⟩ | ⟨hge3, _, U, hU5, hUall, hUbi⟩
    · have hpos := Finset.card_pos.mpr hF4ne
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · obtain ⟨A₀, hA₀⟩ := hF4ne
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hA₀
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hge2, K, (hKall _ hA₀).trans (hMsub x₀), hK3, hKall⟩)))
    · have hUI : U ⊆ I := fun a ha => by
        obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.mp (hUbi ha)
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
        exact hMsub x haA
      have h5elim := k3_fiveCore_elimination G hconn ht5 I hIind hI6 U hUI hU5
      have hsub_S4 : ℱ₄ ⊆ (Finset.univ.filter (fun z => z ∉ I ∧ (M z).card = 4 ∧ M z ⊆ U)).image M := by
        intro A hA
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2, hUall _ hA⟩, rfl⟩
      have hF4le3 : ℱ₄.card ≤ 3 := (Finset.card_le_card hsub_S4).trans h5elim
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, U, hUI, hU5, hUall⟩))))
  · -- `m ≤ 3`!
    have hle3 : ∀ x : α, x ∉ I → (M x).card ≤ 3 := by
      intro x hx
      have h4 := (hMbounds x hx).2
      by_contra hgt
      have h4eq : (M x).card = 4 := by omega
      exact hS4ne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, h4eq⟩⟩
    by_cases hS3ne : S₃.Nonempty
    · -- `m = 3`!
      have hF3ne : ℱ₃.Nonempty := hS3ne.image M
      have hF3card : ∀ A ∈ ℱ₃, A.card = 3 := fun A hA => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA; exact (Finset.mem_filter.mp hx).2
      have hF3inter : ∀ A ∈ ℱ₃, ∀ B ∈ ℱ₃, A ≠ B → (A ∩ B).card = 2 := by
        intro A hA B hB hAB
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
        have hxI : x ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
        have hyI : y ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
        have hge2 : 2 ≤ (M x ∩ M y).card := k3_pairwise_inter_maxNbhd G hconn ht5 I hIind (m := 3) (by omega)
          hle3 hxI hyI (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        have hlt3 : (M x ∩ M y).card < 3 := by
          have hss : M x ∩ M y ⊂ M x := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => by
            apply hAB
            exact Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
              (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])⟩
          have := Finset.card_lt_card hss; rw [(Finset.mem_filter.mp hx).2] at this; exact this
        omega
      rcases pairwise_inter_pred_dichotomy ℱ₃ (r := 3) (by omega) hF3card hF3inter with
          h1 | ⟨hge2, K, hK2, hKall⟩ | ⟨hge3, hle4, U, hU4, hUall, hUbi⟩
      · have hpos := Finset.card_pos.mpr hF3ne
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hle3, by omega⟩)))))
      · obtain ⟨A₀, hA₀⟩ := hF3ne
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hA₀
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hle3, hge2, K, (hKall _ hA₀).trans (hMsub x₀), hK2, hKall⟩))))))
      · have hUI : U ⊆ I := fun a ha => by
          obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.mp (hUbi ha)
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
          exact hMsub x haA
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hle3, hge3, hle4, U, hUI, hU4, hUall⟩))))))
    · -- `m ≤ 2`!
      have hle2 : ∀ x : α, x ∉ I → (M x).card ≤ 2 := by
        intro x hx
        have h3 := hle3 x hx
        by_contra hgt
        have h3eq : (M x).card = 3 := by omega
        exact hS3ne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, h3eq⟩⟩
      by_cases hex2 : ∃ x : α, x ∉ I ∧ (M x).card = 2
      · exact Or.inr (Or.inl ⟨hle2, hex2⟩)
      · push Not at hex2
        left
        intro x hx
        have h1 := (hMbounds x hx).1
        have h2 := hle2 x hx
        have hne2 := hex2 x hx
        omega

end WOW199
