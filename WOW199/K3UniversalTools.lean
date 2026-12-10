/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3Structure
public import WOW199.K3Assembly
public import WOW199.K3FanCover
public import WOW199.K3Classification

/-!
# Shared Universal Master Tools for `κ(G) = 3, α(G) ≥ 6`

This file provides the reusable structural tools shared across `K3M2`, `K3ModuleCases`,
`K3CoreSplice`, `K3Case4`, and `K3Case7`:

1. **`s1_adj_of_max_indep`** & **`s1_insert_clique_of_max_indep`**:
   For a maximum independent set `I`, `S₁(a) = {u ∉ I | M(u) = {a}}` and `insert a (S₁(a))`
   are cliques.
2. **`completeMultipartite_pathStitch`** & **`flatten_tagged_multipartite_paths`** (Tool 0.2):
   Greedy balance-preserving interleaving of path buckets from `r` parts with optional forbidden
   starting part, yielding a single Hamiltonian path across completely joined active endpoints.
3. **`k3_twoPureS1_reduction`** (Tool 0.4):
   In a vertex-minimal counterexample (`κ(G) ≥ 3`, `tree(G) ≤ 5`, `|I| ≥ 3`), at most ONE
   vertex `c ∈ I` can be a pure `S₁`-leaf (`∀ x ∉ I, c ∈ M(x) → M(x) = {c}`).
4. **`k3_no_hitA_and_twoL`** & **`k3_no_disjoint_multiLeaf`** (Tool 0.6):
   For `m ∈ {3, 4}` (`A = ⋃_{z ∈ S_m} M(z)`, `L = I \ A`), NO vertex `y ∉ I` (at any graph
   distance from `S_m`) can satisfy `M(y) ⊆ L ∧ 2 ≤ (M y).card` (nor `M(y) ∩ A ≠ ∅ ∧ 2 ≤ (M y ∩ L).card`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Pure-`S₁` Clique Properties -/

/-- For a maximum independent set `I` and `a ∈ I`, any two distinct vertices `u, v ∉ I` with
`indepNbhd G I u = {a}` and `indepNbhd G I v = {a}` are adjacent. -/
lemma s1_adj_of_max_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a u v : α} (haI : a ∈ I) (huI : u ∉ I) (hvI : v ∉ I)
    (huM : indepNbhd G I u = {a}) (hvM : indepNbhd G I v = {a}) (huv : u ≠ v) :
    G.Adj u v := by
  by_contra hnot
  let J : Finset α := insert u (insert v (I.erase a))
  have hv_notE : v ∉ I.erase a := fun h => hvI (Finset.mem_of_mem_erase h)
  have hu_notE : u ∉ insert v (I.erase a) := fun h => by
    rcases Finset.mem_insert.mp h with rfl | h2
    · exact huv rfl
    · exact huI (Finset.mem_of_mem_erase h2)
  have hJcard : J.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem hu_notE, Finset.card_insert_of_notMem hv_notE,
      Finset.card_erase_of_mem haI]
    have := Finset.card_pos.mpr ⟨a, haI⟩; omega
  have hJind : G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy hadj
    have hnot_uE : ∀ w ∈ I.erase a, ¬G.Adj u w := fun w hw huw => by
      have hm : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨Finset.mem_of_mem_erase hw, huw⟩
      rw [huM, Finset.mem_singleton] at hm
      exact (Finset.mem_erase.mp hw).1 hm
    have hnot_vE : ∀ w ∈ I.erase a, ¬G.Adj v w := fun w hw hvw => by
      have hm : w ∈ indepNbhd G I v := mem_indepNbhd.mpr ⟨Finset.mem_of_mem_erase hw, hvw⟩
      rw [hvM, Finset.mem_singleton] at hm
      exact (Finset.mem_erase.mp hw).1 hm
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx1
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
      · exact hxy rfl
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact hnot hadj
        · exact hnot_uE y hy2 hadj
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
        · exact hnot hadj.symm
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact hxy rfl
          · exact hnot_vE y hy2 hadj
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
        · exact hnot_uE x hx2 hadj.symm
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact hnot_vE x hx2 hadj.symm
          · exact hIind (Finset.mem_of_mem_erase hx2) (Finset.mem_of_mem_erase hy2) hxy hadj
  have := hImax J hJind; omega

/-- `insert a (S₁(a))` is a clique in `G` whenever `I` is a maximum independent set and `a ∈ I`. -/
lemma s1_insert_clique_of_max_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {a : α} (haI : a ∈ I) :
    let S1 := Finset.univ.filter (fun u => u ∉ I ∧ indepNbhd G I u = {a})
    ∀ x ∈ insert a S1, ∀ y ∈ insert a S1, x ≠ y → G.Adj x y := by
  intro S1 x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact (hxy rfl).elim
    · have hyM := (Finset.mem_filter.mp hyS).2.2
      exact (mem_indepNbhd.mp (hyM ▸ Finset.mem_singleton_self _)).2.symm
  · rcases Finset.mem_insert.mp hy with rfl | hyS
    · have hxM := (Finset.mem_filter.mp hxS).2.2
      exact (mem_indepNbhd.mp (hxM ▸ Finset.mem_singleton_self _)).2
    · exact s1_adj_of_max_indep hIind hImax haI
        (Finset.mem_filter.mp hxS).2.1 (Finset.mem_filter.mp hyS).2.1
        (Finset.mem_filter.mp hxS).2.2 (Finset.mem_filter.mp hyS).2.2 hxy

/-! ### Section 2: Tool 0.2 — Complete Multipartite Path Stitching -/

/-- **Tool 0.2 (Greedy Multipartite Bucket Interleaving)**:
Given `r` buckets `buckets : Fin r → List (List α)` with total count `N = ∑ i, (buckets i).length`
and an optional forbidden starting part `forb : Option (Fin r)` satisfying:
1. `∀ i, 2 * (buckets i).length ≤ N + 1`,
2. `∀ f, forb = some f → 2 * (buckets f).length ≤ N`,
there exists a tagged sequence `S : List (Fin r × List α)` of length `N` whose consecutive parts
are distinct, whose head avoids `forb`, and whose `i`-filtered subsequence equals `buckets i`. -/
theorem completeMultipartite_pathStitch {α : Type*} {r : ℕ}
    (buckets : Fin r → List (List α)) (forb : Option (Fin r))
    (hbal : ∀ i : Fin r, 2 * (buckets i).length ≤ (∑ j : Fin r, (buckets j).length) + 1)
    (hforb : ∀ f : Fin r, forb = some f → 2 * (buckets f).length ≤ ∑ j : Fin r, (buckets j).length) :
    ∃ S : List (Fin r × List α),
      S.length = ∑ j : Fin r, (buckets j).length ∧
      S.IsChain (fun p q => p.1 ≠ q.1) ∧
      (∀ (hS : S ≠ []) (f : Fin r), forb = some f → (S.head hS).1 ≠ f) ∧
      (∀ i : Fin r, (S.filter (fun p => decide (p.1 = i))).map Prod.snd = buckets i) := by
  classical
  -- Strong induction on `N = ∑ j, (buckets j).length`.
  suffices hmain : ∀ (N : ℕ) (buckets : Fin r → List (List α)) (forb : Option (Fin r)),
      (∑ j : Fin r, (buckets j).length) = N →
      (∀ i : Fin r, 2 * (buckets i).length ≤ N + 1) →
      (∀ f : Fin r, forb = some f → 2 * (buckets f).length ≤ N) →
      ∃ S : List (Fin r × List α),
        S.length = N ∧
        S.IsChain (fun p q => p.1 ≠ q.1) ∧
        (∀ (hS : S ≠ []) (f : Fin r), forb = some f → (S.head hS).1 ≠ f) ∧
        (∀ i : Fin r, (S.filter (fun p => decide (p.1 = i))).map Prod.snd = buckets i) by
    exact hmain (∑ j : Fin r, (buckets j).length) buckets forb rfl hbal hforb
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro buckets forb hsum hbal hforb
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨[], rfl, List.isChain_nil, fun h => (h rfl).elim, fun i => ?_⟩
      have hle : (buckets i).length ≤ ∑ j : Fin r, (buckets j).length :=
        Finset.single_le_sum (f := fun j => (buckets j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h0 : (buckets i).length = 0 := by omega
      simp [List.eq_nil_of_length_eq_zero h0]
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      -- Show there is at least one allowed index `i` (`some i ≠ forb`) with `(buckets i).length > 0`.
      let Allowed : Finset (Fin r) := Finset.univ.filter (fun i => some i ≠ forb)
      have hex_pos : ∃ i ∈ Allowed, 0 < (buckets i).length := by
        by_contra hnone; push Not at hnone
        have hsum_le : ∑ j : Fin r, (buckets j).length ≤ N / 2 := by
          cases forb with
          | none =>
            have hzero : ∀ j : Fin r, (buckets j).length = 0 := fun j => by
              have := hnone j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp⟩); omega
            simp [hzero]
          | some f =>
            have hzero : ∀ j ∈ Finset.univ, j ≠ f → (buckets j).length = 0 := fun j _ hne => by
              have := hnone j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hne]⟩); omega
            rw [Finset.sum_eq_single f hzero (fun h => (h (Finset.mem_univ f)).elim)]
            have := hforb f rfl; omega
        omega
      have hAllowed_ne : Allowed.Nonempty := by
        obtain ⟨i, hi, _⟩ := hex_pos; exact ⟨i, hi⟩
      -- Pick `i* ∈ Allowed` maximizing `(buckets i).length`.
      obtain ⟨iStar, hiStar_mem, hiStar_max⟩ :=
        Finset.exists_max_image Allowed (fun i => (buckets i).length) hAllowed_ne
      have hiStar_forb : some iStar ≠ forb := (Finset.mem_filter.mp hiStar_mem).2
      have hiStar_pos : 0 < (buckets iStar).length := by
        obtain ⟨i0, hi0, hpos0⟩ := hex_pos
        have := hiStar_max i0 hi0; omega
      have hiStar_ne : buckets iStar ≠ [] := List.ne_nil_of_length_pos hiStar_pos
      rcases List.exists_cons_of_ne_nil hiStar_ne with ⟨P, rest, hbiStar⟩
      let buckets' : Fin r → List (List α) := Function.update buckets iStar rest
      have hsum' : (∑ j : Fin r, (buckets' j).length) = N - 1 := by
        have h1 : ∑ j : Fin r, (buckets' j).length + (buckets iStar).length =
            ∑ j : Fin r, (buckets j).length + (buckets' iStar).length := by
          have hA := Finset.add_sum_erase Finset.univ (fun j => (buckets' j).length) (Finset.mem_univ iStar)
          have hB := Finset.add_sum_erase Finset.univ (fun j => (buckets j).length) (Finset.mem_univ iStar)
          have hEq : ∑ j ∈ Finset.univ.erase iStar, (buckets' j).length =
              ∑ j ∈ Finset.univ.erase iStar, (buckets j).length :=
            Finset.sum_congr rfl (fun j hj => by
              simp [buckets', Function.update_of_ne (Finset.mem_erase.mp hj).1])
          omega
        have hlen_bi : (buckets iStar).length = rest.length + 1 := by simp [hbiStar]
        have hlen_bi' : (buckets' iStar).length = rest.length := by simp [buckets']
        omega
      have hbal' : ∀ i : Fin r, 2 * (buckets' i).length ≤ (N - 1) + 1 := by
        intro i
        by_cases hi : i = iStar
        · rw [hi]
          have h1 := hbal iStar
          have h2 : (buckets iStar).length = rest.length + 1 := by rw [hbiStar]; rfl
          simp only [buckets', Function.update_self]; omega
        · simp only [buckets', Function.update_of_ne hi]
          by_cases hif : some i = forb
          · have := hforb i hif.symm; omega
          · have hiA : i ∈ Allowed := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hif⟩
            have hle_star : (buckets i).length ≤ (buckets iStar).length := hiStar_max i hiA
            have htwo : (buckets i).length + (buckets iStar).length ≤ ∑ j : Fin r, (buckets j).length := by
              have hsub : ({i, iStar} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset (f := fun j => (buckets j).length) hsub
              rwa [Finset.sum_pair hi] at this
            omega
      have hforb' : ∀ f : Fin r, some iStar = some f → 2 * (buckets' f).length ≤ N - 1 := by
        intro f hf
        have hfeq : f = iStar := (Option.some.inj hf).symm
        rw [hfeq]
        have h1 := hbal iStar
        have h2 : (buckets iStar).length = rest.length + 1 := by rw [hbiStar]; rfl
        simp only [buckets', Function.update_self]; omega
      obtain ⟨S', hS'len, hS'ch, hS'head, hS'filt⟩ :=
        ih (N - 1) (by omega) buckets' (some iStar) hsum' hbal' hforb'
      refine ⟨(iStar, P) :: S', by simp [hS'len]; omega, ?_, ?_, ?_⟩
      · cases hS'eq : S' with
        | nil => exact List.isChain_singleton _
        | cons q qt =>
          have hq_ne : q.1 ≠ iStar := by
            have := hS'head (by simp [hS'eq]) iStar rfl
            simpa [hS'eq] using this
          exact List.isChain_cons_cons.mpr ⟨hq_ne.symm, hS'eq ▸ hS'ch⟩
      · intro _ f hf heq
        simp only [List.head_cons] at heq
        exact hiStar_forb (by rw [heq, hf])
      · intro i
        by_cases hi : i = iStar
        · rw [hi]
          have hprev := hS'filt iStar
          simp only [buckets', Function.update_self] at hprev
          simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, hprev, hbiStar]
        · have hprev := hS'filt i
          simp only [buckets', Function.update_of_ne hi] at hprev
          have hne : decide (iStar = i) = false := decide_eq_false (Ne.symm hi)
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, hprev]

/-- Flatten a tagged path sequence `S : List (Fin r × List α)` where consecutive paths come from
distinct parts and cross-part endpoints are adjacent into a single valid path `(S.map Prod.snd).flatten`. -/
theorem flatten_tagged_multipartite_paths {α : Type*} {r : ℕ}
    (G : SimpleGraph α) (A : Fin r → Finset α)
    (hcross : ∀ i j : Fin r, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (S : List (Fin r × List α)) (hSne : S ≠ [])
    (hSch : S.IsChain (fun p q => p.1 ≠ q.1))
    (hpath : ∀ p ∈ S, ∃ hne : p.2 ≠ [], p.2.IsChain G.Adj ∧ p.2.head hne ∈ A p.1 ∧ p.2.getLast hne ∈ A p.1) :
    ∃ hflat : (S.map Prod.snd).flatten ≠ [],
      (S.map Prod.snd).flatten.IsChain G.Adj ∧
      (S.map Prod.snd).flatten.head hflat = (S.head hSne).2.head (hpath _ (List.head_mem hSne)).choose ∧
      (S.map Prod.snd).flatten.getLast hflat = (S.getLast hSne).2.getLast (hpath _ (List.getLast_mem hSne)).choose := by
  induction S with
  | nil => exact (hSne rfl).elim
  | cons p t ih =>
    obtain ⟨hp_ne, hp_ch, hp_h, hp_l⟩ := hpath p List.mem_cons_self
    cases t with
    | nil =>
      refine ⟨by simpa using hp_ne, by simpa using hp_ch, by simp, by simp⟩
    | cons q ts =>
      have ⟨hpq, ht_ch⟩ := List.isChain_cons_cons.mp hSch
      obtain ⟨hflat_t, hch_t, hh_t, hl_t⟩ :=
        ih (List.cons_ne_nil q ts) ht_ch (fun x hx => hpath x (List.mem_cons_of_mem p hx))
      have hne_all : p.2 ++ ((q :: ts).map Prod.snd).flatten ≠ [] :=
        List.append_ne_nil_of_left_ne_nil hp_ne _
      have hq_spec := hpath q (List.mem_cons_of_mem p List.mem_cons_self)
      have hjoin : G.Adj (p.2.getLast hp_ne) (((q :: ts).map Prod.snd).flatten.head hflat_t) := by
        rw [hh_t]
        exact hcross p.1 q.1 hpq _ hp_l _ hq_spec.choose_spec.2.1
      have hch_all : (p.2 ++ ((q :: ts).map Prod.snd).flatten).IsChain G.Adj :=
        isChain_append_adj_of hp_ch hch_t (fun _ _ => hjoin)
      refine ⟨by simpa using hne_all, by simpa using hch_all, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.head_append_of_ne_nil hp_ne, List.head_cons]
      · have hgl : (p.2 ++ ((q :: ts).map Prod.snd).flatten).getLast hne_all =
            ((q :: ts).map Prod.snd).flatten.getLast hflat_t :=
          List.getLast_append_of_ne_nil hne_all hflat_t
        exact hgl.trans (by simpa only [List.getLast_cons (List.cons_ne_nil q ts)] using hl_t)

/-! ### Section 3: Tool 0.4 — Universal Pure-`S₁` Killer (`k3_twoPureS1_reduction`) -/

/-- Helper: If `K` is a clique with `3 ≤ F.card` and `F ⊆ K`, then `K` has an edge in `F`,
a `1`-path cover with endpoints in `F`, and a `2`-path cover with all 4 endpoints in `F`. -/
private lemma clique_fan_covers {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) {K F : Finset α}
    (hFK : F ⊆ K) (hF3 : 3 ≤ F.card)
    (hKcl : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    (∃ y₁ ∈ F, ∃ y₂ ∈ F, G.Adj y₁ y₂) ∧
    (∃ (P : List α) (hP : P ≠ []),
      P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ K) ∧
      P.head hP ∈ F ∧ P.getLast hP ∈ F) ∧
    (∃ (P₁ P₂ : List α) (hP1 : P₁ ≠ []) (hP2 : P₂ ≠ []),
      (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
      (∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ K) ∧
      P₁.head hP1 ∈ F ∧ P₁.getLast hP1 ∈ F ∧
      P₂.head hP2 ∈ F ∧ P₂.getLast hP2 ∈ F) := by
  obtain ⟨y₁, hy₁F, y₂, hy₂F, hy12_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have hF_er2 : (F.erase y₁ |>.erase y₂).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12_ne.symm, hy₂F⟩),
      Finset.card_erase_of_mem hy₁F]
    omega
  obtain ⟨y₃, hy₃_er⟩ := hF_er2
  have hy32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃_er).1
  have hy31 : y₃ ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_er).2).1
  have hy₃F : y₃ ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_er).2).2
  have hy12 : G.Adj y₁ y₂ := hKcl y₁ (hFK hy₁F) y₂ (hFK hy₂F) hy12_ne
  -- 1-path cover: `y₁ :: ((K.erase y₁).erase y₂).toList ++ [y₂]`
  let M1 := ((K.erase y₁).erase y₂).toList
  let P := y₁ :: (M1 ++ [y₂])
  have hM1_sub : ∀ z ∈ M1, z ∈ K := fun z hz =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hz))
  have hM1_ne1 : y₁ ∉ M1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).1 rfl
  have hM1_ne2 : y₂ ∉ M1 := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
  have hPnd : P.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton y₂, fun a ha b hb hab => by
        subst hab; exact hM1_ne2 (List.mem_singleton.mp hb ▸ ha)⟩⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact hM1_ne1 h1
    · exact hy12_ne (List.mem_singleton.mp h2)
  have hPmem : ∀ z, z ∈ P ↔ z ∈ K := fun z => by
    simp only [P, M1, List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_erase,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨_, _, hzK⟩ | rfl)
      · exact hFK hy₁F
      · exact hzK
      · exact hFK hy₂F
    · intro hzK
      by_cases h1 : z = y₁
      · exact Or.inl h1
      · by_cases h2 : z = y₂
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl ⟨h2, h1, hzK⟩)
  have hPch : P.IsChain G.Adj := isChain_of_clique_list hKcl hPnd (fun z hz => (hPmem z).mp hz)
  have hPne : P ≠ [] := List.cons_ne_nil _ _
  have hPh : P.head hPne ∈ F := by simp [P, hy₁F]
  have hPl : P.getLast hPne ∈ F := by
    simp only [P, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    exact hy₂F
  -- 2-path cover: `P₁ = [y₁]`, `P₂ = y₂ :: (((K.erase y₁).erase y₂).erase y₃).toList ++ [y₃]`
  let M2 := (((K.erase y₁).erase y₂).erase y₃).toList
  let P₁ : List α := [y₁]
  let P₂ : List α := y₂ :: (M2 ++ [y₃])
  have hM2_ne1 : y₁ ∉ M2 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).2).1 rfl
  have hM2_ne2 : y₂ ∉ M2 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).1 rfl
  have hM2_ne3 : y₃ ∉ M2 := fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
  have hP2nd : P₂.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton y₃, fun a ha b hb hab => by
        subst hab; exact hM2_ne3 (List.mem_singleton.mp hb ▸ ha)⟩⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact hM2_ne2 h1
    · exact hy32.symm (List.mem_singleton.mp h2)
  have h12nd : (P₁ ++ P₂).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_singleton y₁, hP2nd, fun a ha b hb hab => ?_⟩
    subst hab; rw [List.mem_singleton.mp ha] at hb
    rcases List.mem_cons.mp hb with h1 | h2
    · exact hy12_ne h1
    · rcases List.mem_append.mp h2 with h3 | h4
      · exact hM2_ne1 h3
      · exact hy31.symm (List.mem_singleton.mp h4)
  have h12mem : ∀ z, z ∈ P₁ ++ P₂ ↔ z ∈ K := fun z => by
    simp only [P₁, P₂, M2, List.mem_append, List.mem_cons, Finset.mem_toList, Finset.mem_erase,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | ⟨_, _, _, hzK⟩ | rfl)
      · exact hFK hy₁F
      · exact hFK hy₂F
      · exact hzK
      · exact hFK hy₃F
    · intro hzK
      by_cases h1 : z = y₁
      · exact Or.inl h1
      · by_cases h2 : z = y₂
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : z = y₃
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl ⟨h3, h2, h1, hzK⟩))
  have hP2ch : P₂.IsChain G.Adj := isChain_of_clique_list hKcl hP2nd (fun z hz => (h12mem z).mp (List.mem_append_right _ hz))
  have hP1ne : P₁ ≠ [] := List.cons_ne_nil _ _
  have hP2ne : P₂ ≠ [] := List.cons_ne_nil _ _
  refine ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P, hPne, hPnd, hPch, hPmem, hPh, hPl⟩,
    ⟨P₁, P₂, hP1ne, hP2ne, h12nd, List.isChain_singleton _, hP2ch, h12mem,
      by simp [P₁, hy₁F], by simp [P₁, hy₁F], by simp [P₂, hy₂F], ?_⟩⟩
  simp only [P₂, List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  exact hy₃F

/-- **Tool 0.4 (Universal Pure-`S₁` Killer)**:
In a vertex-minimal counterexample (`κ(G) ≥ 3`, `tree(G) ≤ 5`) with a maximum independent set `I`
of size `|I| ≥ 3`, there cannot exist TWO distinct pure `S₁`-leaves `c₁ ≠ c₂ ∈ I`
(where `c` is a pure `S₁`-leaf iff every `x ∉ I` adjacent to `c` has `indepNbhd G I x = {c}`). -/
theorem k3_twoPureS1_reduction
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI3 : 3 ≤ I.card)
    {c₁ c₂ : α} (hc₁I : c₁ ∈ I) (hc₂I : c₂ ∈ I) (hc12 : c₁ ≠ c₂)
    (hpure₁ : ∀ x : α, x ∉ I → G.Adj x c₁ → indepNbhd G I x = {c₁})
    (hpure₂ : ∀ x : α, x ∉ I → G.Adj x c₂ → indepNbhd G I x = {c₂}) :
    HasHamiltonianPath G := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard4 : 4 ≤ Fintype.card α := by have := vertexConnectivity_le_card_sub_one G; omega
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let M (v : α) : Finset α := indepNbhd G I v
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  have hMne : ∀ v, v ∉ I → (M v).Nonempty := fun v hv =>
    Finset.card_pos.mp (by change 0 < (indepNbhd G I v).card; have := (indepNbhd_card_bounds ht5 hIind hImax hv).1; omega)
  let S1 (c : α) : Finset α := Finset.univ.filter (fun u => u ∉ I ∧ M u = {c})
  let K (c : α) : Finset α := insert c (S1 c)
  let H (c : α) : Finset α := (S1 c).filter (fun u => ∃ w, w ∉ K c ∧ G.Adj u w)
  have hKcl : ∀ c ∈ I, ∀ x ∈ K c, ∀ y ∈ K c, x ≠ y → G.Adj x y := fun c hc =>
    s1_insert_clique_of_max_indep hIind hImax hc
  have hS1_adj_iff : ∀ {c : α}, c ∈ I → (∀ x, x ∉ I → G.Adj x c → M x = {c}) →
      ∀ x, G.Adj x c ↔ x ∈ S1 c := by
    intro c hc hpure x
    constructor
    · intro hxc
      have hxI : x ∉ I := fun hx => hIind hx hc hxc.ne hxc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxI, hpure x hxI hxc⟩
    · intro hxS
      have hxM := (Finset.mem_filter.mp hxS).2.2
      exact (mem_indepNbhd.mp (hxM ▸ Finset.mem_singleton_self c)).2
  have hK1_disj_K2 : Disjoint (K c₁) (K c₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1S
    · rcases Finset.mem_insert.mp hx2 with h | hx2S
      · exact hc12 h
      · exact (Finset.mem_filter.mp hx2S).2.1 hc₁I
    · rcases Finset.mem_insert.mp hx2 with rfl | hx2S
      · exact (Finset.mem_filter.mp hx1S).2.1 hc₂I
      · have h1 := (Finset.mem_filter.mp hx1S).2.2
        have h2 := (Finset.mem_filter.mp hx2S).2.2
        exact hc12 (Finset.singleton_injective (h1.symm.trans h2))
  -- Step 1: `3 ≤ (H c₁).card` and `3 ≤ (H c₂).card`.
  have hH_ge3 : ∀ c d : α, c ∈ I → d ∈ I → c ≠ d →
      (∀ x, x ∉ I → G.Adj x c → M x = {c}) → 3 ≤ (H c).card := by
    intro c d hc hd hcd hpure
    have hd_notK : d ∉ K c := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact hcd h1.symm
      · exact (Finset.mem_filter.mp h2).2.1 hd
    by_contra hlt; push Not at hlt
    have hconn_rem : (G.induce (((H c : Finset α) : Set α)ᶜ)).Connected :=
      connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (by omega)
    have hc_notH : c ∉ H c := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 hc
    have hd_notH : d ∉ H c := fun h => hd_notK (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
    obtain ⟨w⟩ := hconn_rem ⟨c, hc_notH⟩ ⟨d, hd_notH⟩
    -- Any walk in `G - H c` starting in `K c` stays in `K c`, contradicting `d ∉ K c`!
    have hstay : ∀ {x y : ↥(((H c : Finset α) : Set α)ᶜ)},
        (G.induce (((H c : Finset α) : Set α)ᶜ)).Walk x y → x.1 ∈ K c → y.1 ∈ K c := by
      intro x y p; induction p with
      | nil => intro h; exact h
      | @cons a b _ hab _ ih =>
        intro haK; apply ih
        rcases Finset.mem_insert.mp haK with ha_eq | haS
        · have hcb : G.Adj b.1 c := by
            have h1 : G.Adj b.1 a.1 := hab.symm
            rw [ha_eq] at h1
            exact h1
          exact Finset.mem_insert_of_mem ((hS1_adj_iff hc hpure b.1).mp hcb)
        · by_contra hbK
          exact a.2 (Finset.mem_filter.mpr ⟨haS, b.1, hbK, hab⟩)
    exact hd_notK (hstay w (Finset.mem_insert_self c _))
  have hH1_3 : 3 ≤ (H c₁).card := hH_ge3 c₁ c₂ hc₁I hc₂I hc12 hpure₁
  have hH2_3 : 3 ≤ (H c₂).card := hH_ge3 c₂ c₁ hc₂I hc₁I hc12.symm hpure₂
  -- Step 2: There exists an edge `u* ~ v*` between `H c₁` and `H c₂`!
  have hex_edge : ∃ u ∈ H c₁, ∃ v ∈ H c₂, G.Adj u v := by
    let T12 : Finset α := {c₁, c₂}
    have hT12_card : T12.card < vertexConnectivity G := by
      have : T12.card ≤ 2 := Finset.card_le_two; omega
    have hconn12 := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) hT12_card
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (H c₁).card)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < (H c₂).card)
    have hu0_notT : u0 ∉ T12 := fun h => by
      have hI := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0).1).2.1
      rcases Finset.mem_insert.mp h with rfl | h2
      · exact hI hc₁I
      · exact hI (Finset.mem_singleton.mp h2 ▸ hc₂I)
    have hv0_notT : v0 ∉ T12 := fun h => by
      have hI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv0).1).2.1
      rcases Finset.mem_insert.mp h with rfl | h2
      · exact hI hc₁I
      · exact hI (Finset.mem_singleton.mp h2 ▸ hc₂I)
    obtain ⟨w⟩ := hconn12 ⟨u0, hu0_notT⟩ ⟨v0, hv0_notT⟩
    let R := fun (x y : ↥((T12 : Set α)ᶜ)) => G.Adj x.1 y.1
    have hEx : ∃ (P : List ↥((T12 : Set α)ᶜ)) (hP : P ≠ []),
        P.IsChain R ∧ (P.head hP).1 ∈ H c₁ ∧ (P.getLast hP).1 ∈ H c₂ := by
      refine ⟨w.support, SimpleGraph.Walk.support_ne_nil w, ?_, ?_, ?_⟩
      · exact w.isChain_adj_support
      · simp [SimpleGraph.Walk.head_support, hu0]
      · simp [SimpleGraph.Walk.getLast_support, hv0]
    obtain ⟨P, hP, hPnd, hPch, hPh, hPl, hnoS, hnoG, hchord, _⟩ :=
      exists_min_chain_rel R (fun x => x.1 ∈ H c₁) (fun x => x.1 ∈ H c₂) hEx
    have hPne_hl : (P.head hP).1 ≠ (P.getLast hP).1 := fun heq =>
      Finset.disjoint_left.mp hK1_disj_K2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hPh).1)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp (heq ▸ hPl)).1)
    have hPlen2 : 2 ≤ P.length := by
      by_contra hlt
      have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP; omega
      rcases List.exists_cons_of_ne_nil hP with ⟨a, t, hPeq⟩
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [hPeq, List.length_cons] at h1; omega)
      subst ht; apply hPne_hl; simp [hPeq]
    have hP_ne_c1 : ∀ (i : ℕ) (hi : i < P.length), P[i].1 ≠ c₁ := fun i hi heq =>
      P[i].2 (by simp [T12, heq])
    have hP_ne_c2 : ∀ (i : ℕ) (hi : i < P.length), P[i].1 ≠ c₂ := fun i hi heq =>
      P[i].2 (by simp [T12, heq])
    -- For `i ≥ 1`, `P[i] ∉ S1 c₁`; for `i + 1 < P.length`, `P[i] ∉ S1 c₂`.
    have hno_S1c1 : ∀ (i : ℕ) (hi : i < P.length), 0 < i → P[i].1 ∉ S1 c₁ := by
      intro i hi hi0 hmem
      have hstay : ∀ k, i ≤ k → (hk : k < P.length) → P[k].1 ∈ S1 c₁ := by
        intro k; induction k with
        | zero => intro hle; omega
        | succ k' ih =>
          intro hle hk
          by_cases heq : i = k' + 1
          · subst heq; exact hmem
          · have hk'S := ih (by omega) (by omega)
            have hk'notH : P[k'].1 ∉ H c₁ := hnoS k' (by omega) (by omega)
            have hadj : G.Adj P[k'].1 P[k' + 1].1 := List.isChain_iff_getElem.mp hPch k' (by omega)
            have hk1K : P[k' + 1].1 ∈ K c₁ := by
              by_contra hnot; exact hk'notH (Finset.mem_filter.mpr ⟨hk'S, P[k' + 1].1, hnot, hadj⟩)
            rcases Finset.mem_insert.mp hk1K with h1 | h2
            · exact (hP_ne_c1 (k' + 1) hk h1).elim
            · exact h2
      have hlastS1 : (P.getLast hP).1 ∈ S1 c₁ := by
        rw [List.getLast_eq_getElem hP]; exact hstay (P.length - 1) (by omega) (by omega)
      exact Finset.disjoint_left.mp hK1_disj_K2
        (Finset.mem_insert_of_mem hlastS1) (Finset.mem_insert_of_mem (Finset.mem_filter.mp hPl).1)
    have hno_S1c2 : ∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → P[i].1 ∉ S1 c₂ := by
      intro i hi hilt hmem
      -- Walk backward from `i` to `0`!
      have hback : ∀ d, d ≤ i → P[i - d].1 ∈ S1 c₂ := by
        intro d; induction d with
        | zero => intro _; simpa using hmem
        | succ d' ih =>
          intro hle
          have hcur := ih (by omega)
          have hcur_notH : P[i - d'].1 ∉ H c₂ := hnoG (i - d') (by omega) (by omega)
          have hadj : G.Adj P[i - (d' + 1)].1 P[i - d'].1 := by
            have := List.isChain_iff_getElem.mp hPch (i - (d' + 1)) (by omega)
            simpa only [show i - (d' + 1) + 1 = i - d' by omega] using this
          have hprevK : P[i - (d' + 1)].1 ∈ K c₂ := by
            by_contra hnot; exact hcur_notH (Finset.mem_filter.mpr ⟨hcur, P[i - (d' + 1)].1, hnot, hadj.symm⟩)
          rcases Finset.mem_insert.mp hprevK with h1 | h2
          · exact (hP_ne_c2 (i - (d' + 1)) (by omega) h1).elim
          · exact h2
      have h0S2 : (P.head hP).1 ∈ S1 c₂ := by
        rw [List.head_eq_getElem_zero hP]; simpa using hback i le_rfl
      exact Finset.disjoint_left.mp hK1_disj_K2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hPh).1) (Finset.mem_insert_of_mem h0S2)
    have hP0_c1 : G.Adj c₁ P[0].1 :=
      ((hS1_adj_iff hc₁I hpure₁ _).mpr (Finset.mem_filter.mp (List.head_eq_getElem_zero hP ▸ hPh)).1).symm
    have hPl_c2 : G.Adj P[P.length - 1].1 c₂ :=
      (hS1_adj_iff hc₂I hpure₂ _).mpr (Finset.mem_filter.mp (List.getLast_eq_getElem hP ▸ hPl)).1
    have hc1_not_pos : ∀ (i : ℕ) (hi : i < P.length), 0 < i → ¬G.Adj c₁ P[i].1 := fun i hi hi0 hadj =>
      hno_S1c1 i hi hi0 ((hS1_adj_iff hc₁I hpure₁ _).mp hadj.symm)
    have hc2_not_lt : ∀ (i : ℕ) (hi : i < P.length), i + 1 < P.length → ¬G.Adj P[i].1 c₂ := fun i hi hilt hadj =>
      hno_S1c2 i hi hilt ((hS1_adj_iff hc₂I hpure₂ _).mp hadj)
    have hP_inj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i].1 ≠ P[j].1 :=
      fun i j hi hj hij heq => hij ((List.Nodup.getElem_inj_iff hPnd).mp (Subtype.ext heq))
    have hStep : ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i].1 P[i + 1].1 :=
      fun i hi => List.isChain_iff_getElem.mp hPch i hi
    have hNoChord : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬G.Adj P[i].1 P[j].1 :=
      fun i j hi hj h2 => hchord i j hi hj h2
    have hPl' : P[P.length - 1].1 ∈ H c₂ := by simpa [List.getLast_eq_getElem hP] using hPl
    by_cases hlen2 : P.length = 2
    · exact ⟨P[0].1, List.head_eq_getElem_zero hP ▸ hPh, P[1].1,
        by simpa [hlen2] using hPl', hStep 0 (by omega)⟩
    · exfalso
      by_cases hlen5 : 5 ≤ P.length
      · exact no_P6_of_tree_le_five ht5 hP0_c1 (hStep 0 (by omega)) (hStep 1 (by omega))
          (hStep 2 (by omega)) (hStep 3 (by omega))
          (hc1_not_pos 1 (by omega) (by omega)) (hc1_not_pos 2 (by omega) (by omega))
          (hc1_not_pos 3 (by omega) (by omega)) (hc1_not_pos 4 (by omega) (by omega))
          (hNoChord 0 2 (by omega) (by omega) (by omega)) (hNoChord 0 3 (by omega) (by omega) (by omega))
          (hNoChord 0 4 (by omega) (by omega) (by omega))
          (hNoChord 1 3 (by omega) (by omega) (by omega)) (hNoChord 1 4 (by omega) (by omega) (by omega))
          (hNoChord 2 4 (by omega) (by omega) (by omega))
          (hP_ne_c1 1 (by omega)).symm (hP_ne_c1 2 (by omega)).symm
          (hP_ne_c1 3 (by omega)).symm (hP_ne_c1 4 (by omega)).symm
          (hP_inj 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 3 (by omega) (by omega) (by omega))
          (hP_inj 0 4 (by omega) (by omega) (by omega))
          (hP_inj 1 3 (by omega) (by omega) (by omega)) (hP_inj 1 4 (by omega) (by omega) (by omega))
          (hP_inj 2 4 (by omega) (by omega) (by omega))
      · by_cases hlen4 : P.length = 4
        · have h3c2 : G.Adj P[3].1 c₂ := by simpa [hlen4] using hPl_c2
          exact no_P6_of_tree_le_five ht5 hP0_c1 (hStep 0 (by omega)) (hStep 1 (by omega))
            (hStep 2 (by omega)) h3c2
            (hc1_not_pos 1 (by omega) (by omega)) (hc1_not_pos 2 (by omega) (by omega))
            (hc1_not_pos 3 (by omega) (by omega)) (hIind hc₁I hc₂I hc12)
            (hNoChord 0 2 (by omega) (by omega) (by omega)) (hNoChord 0 3 (by omega) (by omega) (by omega))
            (hc2_not_lt 0 (by omega) (by omega))
            (hNoChord 1 3 (by omega) (by omega) (by omega)) (hc2_not_lt 1 (by omega) (by omega))
            (hc2_not_lt 2 (by omega) (by omega))
            (hP_ne_c1 1 (by omega)).symm (hP_ne_c1 2 (by omega)).symm
            (hP_ne_c1 3 (by omega)).symm hc12
            (hP_inj 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 3 (by omega) (by omega) (by omega))
            (hP_ne_c2 0 (by omega))
            (hP_inj 1 3 (by omega) (by omega) (by omega)) (hP_ne_c2 1 (by omega))
            (hP_ne_c2 2 (by omega))
        · have hlen3 : P.length = 3 := by omega
          have h2c2 : G.Adj P[2].1 c₂ := by simpa [hlen3] using hPl_c2
          have hP0S1 : P[0].1 ∈ S1 c₁ := (Finset.mem_filter.mp (List.head_eq_getElem_zero hP ▸ hPh)).1
          have hP2H2 : P[2].1 ∈ H c₂ := by simpa [hlen3] using hPl'
          have hP2S2 : P[2].1 ∈ S1 c₂ := (Finset.mem_filter.mp hP2H2).1
          have hP1notI : P[1].1 ∉ I := fun hI => by
            have hm : P[1].1 ∈ M P[0].1 := mem_indepNbhd.mpr ⟨hI, hStep 0 (by omega)⟩
            rw [(Finset.mem_filter.mp hP0S1).2.2, Finset.mem_singleton] at hm
            exact hP_ne_c1 1 (by omega) hm
          obtain ⟨a, haM⟩ := hMne P[1].1 hP1notI
          have haI : a ∈ I := (mem_indepNbhd.mp haM).1
          have hP1a : G.Adj P[1].1 a := (mem_indepNbhd.mp haM).2
          have hac1 : a ≠ c₁ := fun h => hc1_not_pos 1 (by omega) (by omega) (h ▸ hP1a).symm
          have hac2 : a ≠ c₂ := fun h => hc2_not_lt 1 (by omega) (by omega) (h ▸ hP1a)
          have hnP0a : ¬G.Adj P[0].1 a := fun h => by
            have hm : a ∈ M P[0].1 := mem_indepNbhd.mpr ⟨haI, h⟩
            rw [(Finset.mem_filter.mp hP0S1).2.2, Finset.mem_singleton] at hm; exact hac1 hm
          have hnP2a : ¬G.Adj P[2].1 a := fun h => by
            have hm : a ∈ M P[2].1 := mem_indepNbhd.mpr ⟨haI, h⟩
            rw [(Finset.mem_filter.mp hP2S2).2.2, Finset.mem_singleton] at hm; exact hac2 hm
          exact no_subdividedClaw6_of_tree_le_five ht5
            hP1a (hStep 0 (by omega)).symm (hStep 1 (by omega)) hP0_c1.symm h2c2
            (hNoChord 0 2 (by omega) (by omega) (by omega))
            (fun h => hnP0a h.symm) (fun h => hnP2a h.symm)
            (fun h => hc1_not_pos 1 (by omega) (by omega) h.symm)
            (hIind haI hc₁I hac1) (fun h => hc1_not_pos 2 (by omega) (by omega) h.symm)
            (hc2_not_lt 1 (by omega) (by omega)) (hIind haI hc₂I hac2)
            (hc2_not_lt 0 (by omega) (by omega)) (hIind hc₁I hc₂I hc12)
            (fun h => (Finset.mem_filter.mp hP0S1).2.1 (h ▸ haI))
            (fun h => (Finset.mem_filter.mp hP2S2).2.1 (h ▸ haI))
            (hP_inj 0 2 (by omega) (by omega) (by omega))
            (hP_ne_c1 1 (by omega)) hac1 (hP_ne_c1 2 (by omega))
            (hP_ne_c2 1 (by omega)) hac2 (hP_ne_c2 0 (by omega)) hc12
  obtain ⟨uStar, huStar, vStar, hvStar, huvStar⟩ := hex_edge
  -- Step 3: External gateway analysis — Subclaims (i)–(v).
  have hS1_not_I_adj : ∀ {c : α}, c ∈ I → ∀ u ∈ S1 c, ∀ a ∈ I, a ≠ c → ¬G.Adj u a := by
    intro c _ u hu a ha hac hadj
    have hm : a ∈ M u := mem_indepNbhd.mpr ⟨ha, hadj⟩
    rw [(Finset.mem_filter.mp hu).2.2, Finset.mem_singleton] at hm
    exact hac hm
  -- Helper: any `x ∉ K c₁ ∪ K c₂` with a neighbor in `H c₁ ∪ H c₂` has `x ∉ I` and `∃ a ∈ I \ {c₁, c₂}, G.Adj x a`.
  have hext_leaf : ∀ x, x ∉ K c₁ → x ∉ K c₂ → (∃ u ∈ H c₁, G.Adj x u) ∨ (∃ v ∈ H c₂, G.Adj x v) →
      x ∉ I ∧ ∃ a ∈ I, a ≠ c₁ ∧ a ≠ c₂ ∧ G.Adj x a := by
    intro x hx1 hx2 htouch
    have hxI : x ∉ I := fun hx => by
      rcases htouch with ⟨u, hu, hxu⟩ | ⟨v, hv, hxv⟩
      · have hxc1 : x ≠ c₁ := fun h => hx1 (h ▸ Finset.mem_insert_self _ _)
        exact hS1_not_I_adj hc₁I u (Finset.mem_filter.mp hu).1 x hx hxc1 hxu.symm
      · have hxc2 : x ≠ c₂ := fun h => hx2 (h ▸ Finset.mem_insert_self _ _)
        exact hS1_not_I_adj hc₂I v (Finset.mem_filter.mp hv).1 x hx hxc2 hxv.symm
    obtain ⟨a, haM⟩ := hMne x hxI
    have haI : a ∈ I := (mem_indepNbhd.mp haM).1
    have hxa : G.Adj x a := (mem_indepNbhd.mp haM).2
    have hac1 : a ≠ c₁ := fun h => hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x).mp (h ▸ hxa)))
    have hac2 : a ≠ c₂ := fun h => hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x).mp (h ▸ hxa)))
    exact ⟨hxI, a, haI, hac1, hac2, hxa⟩
  -- Subclaim (i): for `x ∉ K c₁ ∪ K c₂` with leaf `a ∈ I \ {c₁, c₂}` and `u ∈ H c₁, v ∈ H c₂`:
  have hsub1_a : ∀ {x a u v}, x ∉ K c₁ → x ∉ K c₂ → a ∈ I → a ≠ c₁ → a ≠ c₂ → G.Adj x a →
      u ∈ H c₁ → v ∈ H c₂ → G.Adj u v → G.Adj x u → G.Adj x v := by
    intro x a u v hx1 hx2 haI hac1 hac2 hxa hu hv huv hxu
    by_contra hnxv
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have huc1 : G.Adj u c₁ := (hS1_adj_iff hc₁I hpure₁ u).mpr huS
    have hvc2 : G.Adj v c₂ := (hS1_adj_iff hc₂I hpure₂ v).mpr hvS
    have hnx_c1 : ¬G.Adj x c₁ := fun h => hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x).mp h))
    have hnx_c2 : ¬G.Adj x c₂ := fun h => hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x).mp h))
    have hnv_c1 : ¬G.Adj v c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp h)) (Finset.mem_insert_of_mem hvS)
    have hnu_c2 : ¬G.Adj u c₂ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem huS) (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u).mp h))
    exact no_subdividedClaw6_of_tree_le_five ht5 huc1 hxu.symm huv hxa hvc2
      hnxv (fun h => hnx_c1 h.symm) (fun h => hnv_c1 h.symm)
      (hS1_not_I_adj hc₁I u huS a haI hac1) (hIind hc₁I haI hac1.symm)
      (hS1_not_I_adj hc₂I v hvS a haI hac2)
      hnu_c2 (hIind hc₁I hc₂I hc12) hnx_c2 (hIind haI hc₂I hac2)
      (fun h => hx1 (h ▸ Finset.mem_insert_self _ _))
      (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_of_mem hvS))
      (fun h => hx2 (h ▸ Finset.mem_insert_of_mem hvS))
      (fun h => (Finset.mem_filter.mp huS).2.1 (h ▸ haI)) hac1.symm
      (fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ haI))
      (fun h => (Finset.mem_filter.mp huS).2.1 (h ▸ hc₂I)) hc12
      (fun h => hx2 (h ▸ Finset.mem_insert_self _ _)) hac2
  have hsub1_b : ∀ {x a u v}, x ∉ K c₁ → x ∉ K c₂ → a ∈ I → a ≠ c₁ → a ≠ c₂ → G.Adj x a →
      u ∈ H c₁ → v ∈ H c₂ → G.Adj u v → G.Adj x v → G.Adj x u := by
    intro x a u v hx1 hx2 haI hac1 hac2 hxa hu hv huv hxv
    by_contra hnxu
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have huc1 : G.Adj u c₁ := (hS1_adj_iff hc₁I hpure₁ u).mpr huS
    have hvc2 : G.Adj v c₂ := (hS1_adj_iff hc₂I hpure₂ v).mpr hvS
    have hnx_c1 : ¬G.Adj x c₁ := fun h => hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x).mp h))
    have hnx_c2 : ¬G.Adj x c₂ := fun h => hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x).mp h))
    have hnv_c1 : ¬G.Adj v c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp h)) (Finset.mem_insert_of_mem hvS)
    have hnu_c2 : ¬G.Adj u c₂ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem huS) (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u).mp h))
    exact no_subdividedClaw6_of_tree_le_five ht5 hvc2 hxv.symm huv.symm hxa huc1
      hnxu (fun h => hnx_c2 h.symm) (fun h => hnu_c2 h.symm)
      (hS1_not_I_adj hc₂I v hvS a haI hac2) (hIind hc₂I haI hac2.symm)
      (hS1_not_I_adj hc₁I u huS a haI hac1)
      hnv_c1 (hIind hc₂I hc₁I hc12.symm) hnx_c1 (hIind haI hc₁I hac1)
      (fun h => hx2 (h ▸ Finset.mem_insert_self _ _))
      (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_of_mem huS) (Finset.mem_insert_self _ _))
      (fun h => hx1 (h ▸ Finset.mem_insert_of_mem huS))
      (fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ haI)) hac2.symm
      (fun h => (Finset.mem_filter.mp huS).2.1 (h ▸ haI))
      (fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ hc₁I)) hc12.symm
      (fun h => hx1 (h ▸ Finset.mem_insert_self _ _)) hac1
  have hsub1_c : ∀ {x a u v}, x ∉ K c₁ → x ∉ K c₂ → a ∈ I → a ≠ c₁ → a ≠ c₂ → G.Adj x a →
      u ∈ H c₁ → v ∈ H c₂ → G.Adj x u → G.Adj x v → G.Adj u v := by
    intro x a u v hx1 hx2 haI hac1 hac2 hxa hu hv hxu hxv
    by_contra hnuv
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have huc1 : G.Adj u c₁ := (hS1_adj_iff hc₁I hpure₁ u).mpr huS
    have hvc2 : G.Adj v c₂ := (hS1_adj_iff hc₂I hpure₂ v).mpr hvS
    have hnx_c1 : ¬G.Adj x c₁ := fun h => hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x).mp h))
    have hnx_c2 : ¬G.Adj x c₂ := fun h => hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x).mp h))
    have hnv_c1 : ¬G.Adj v c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp h)) (Finset.mem_insert_of_mem hvS)
    have hnu_c2 : ¬G.Adj u c₂ := fun h => Finset.disjoint_left.mp hK1_disj_K2
      (Finset.mem_insert_of_mem huS) (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u).mp h))
    exact no_subdividedClaw6_of_tree_le_five ht5 hxa hxu hxv huc1 hvc2
      hnuv (fun h => hS1_not_I_adj hc₁I u huS a haI hac1 h.symm)
      (fun h => hS1_not_I_adj hc₂I v hvS a haI hac2 h.symm)
      hnx_c1 (hIind haI hc₁I hac1) hnv_c1
      hnx_c2 (hIind haI hc₂I hac2) hnu_c2 (hIind hc₁I hc₂I hc12)
      (fun h => (Finset.mem_filter.mp huS).2.1 (h ▸ haI))
      (fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ haI))
      (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem huS) (h ▸ Finset.mem_insert_of_mem hvS))
      (fun h => hx1 (h ▸ Finset.mem_insert_self _ _)) hac1
      (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_of_mem hvS))
      (fun h => hx2 (h ▸ Finset.mem_insert_self _ _)) hac2
      (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem huS) (h ▸ Finset.mem_insert_self _ _))
      hc12
  -- Subclaim (ii): Any `x ∉ K c₁ ∪ K c₂` adjacent to some `u₀ ∈ H c₁` satisfies `G.Adj x vStar`.
  have hsub2 : ∀ x, x ∉ K c₁ → x ∉ K c₂ → ∀ u₀ ∈ H c₁, G.Adj x u₀ → G.Adj x vStar := by
    intro x hx1 hx2 u₀ hu₀ hxu0
    obtain ⟨_, a, haI, hac1, hac2, hxa⟩ := hext_leaf x hx1 hx2 (Or.inl ⟨u₀, hu₀, hxu0⟩)
    by_cases h1 : u₀ = uStar
    · subst h1; exact hsub1_a hx1 hx2 haI hac1 hac2 hxa hu₀ hvStar huvStar hxu0
    · by_cases h2 : G.Adj x uStar
      · exact hsub1_a hx1 hx2 haI hac1 hac2 hxa huStar hvStar huvStar h2
      · by_cases h3 : G.Adj u₀ vStar
        · exact hsub1_a hx1 hx2 haI hac1 hac2 hxa hu₀ hvStar h3 hxu0
        · by_contra hnxv
          have hu0S := (Finset.mem_filter.mp hu₀).1
          have huSS := (Finset.mem_filter.mp huStar).1
          have hvSS := (Finset.mem_filter.mp hvStar).1
          have hu0_uS : G.Adj u₀ uStar := hKcl c₁ hc₁I u₀ (Finset.mem_insert_of_mem hu0S) uStar (Finset.mem_insert_of_mem huSS) h1
          have hvS_c2 : G.Adj vStar c₂ := (hS1_adj_iff hc₂I hpure₂ vStar).mpr hvSS
          have hnx_c2 : ¬G.Adj x c₂ := fun h => hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x).mp h))
          have hnu0_c2 : ¬G.Adj u₀ c₂ := fun h => Finset.disjoint_left.mp hK1_disj_K2
            (Finset.mem_insert_of_mem hu0S) (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u₀).mp h))
          have hnuS_c2 : ¬G.Adj uStar c₂ := fun h => Finset.disjoint_left.mp hK1_disj_K2
            (Finset.mem_insert_of_mem huSS) (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ uStar).mp h))
          exact no_P6_of_tree_le_five ht5 hxa.symm hxu0 hu0_uS huvStar hvS_c2
            (fun h => hS1_not_I_adj hc₁I u₀ hu0S a haI hac1 h.symm)
            (fun h => hS1_not_I_adj hc₁I uStar huSS a haI hac1 h.symm)
            (fun h => hS1_not_I_adj hc₂I vStar hvSS a haI hac2 h.symm)
            (hIind haI hc₂I hac2)
            h2 hnxv hnx_c2 h3 hnu0_c2 hnuS_c2
            (fun h => (Finset.mem_filter.mp hu0S).2.1 (h ▸ haI))
            (fun h => (Finset.mem_filter.mp huSS).2.1 (h ▸ haI))
            (fun h => (Finset.mem_filter.mp hvSS).2.1 (h ▸ haI)) hac2
            (fun h => hx1 (h ▸ Finset.mem_insert_of_mem huSS))
            (fun h => hx2 (h ▸ Finset.mem_insert_of_mem hvSS))
            (fun h => hx2 (h ▸ Finset.mem_insert_self _ _))
            (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem hu0S) (h ▸ Finset.mem_insert_of_mem hvSS))
            (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem hu0S) (h ▸ Finset.mem_insert_self _ _))
            (fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem huSS) (h ▸ Finset.mem_insert_self _ _))
  -- Pick at least one external gateway `x0 ∉ K c₁ ∪ K c₂` adjacent to `H c₁ ∪ H c₂`!
  have hex_gw : ∃ x₀, x₀ ∉ K c₁ ∧ x₀ ∉ K c₂ ∧ (G.Adj x₀ uStar ∧ G.Adj x₀ vStar) := by
    have hI_rem : (I.erase c₁ |>.erase c₂).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc12.symm, hc₂I⟩), Finset.card_erase_of_mem hc₁I]; omega
    obtain ⟨a₀, ha₀_er⟩ := hI_rem
    have ha0_c2 : a₀ ≠ c₂ := (Finset.mem_erase.mp ha₀_er).1
    have ha0_c1 : a₀ ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₀_er).2).1
    have ha0_I : a₀ ∈ I := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₀_er).2).2
    have ha0_notK1 : a₀ ∉ K c₁ := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact ha0_c1 h1
      · exact (Finset.mem_filter.mp h2).2.1 ha0_I
    have ha0_notK2 : a₀ ∉ K c₂ := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact ha0_c2 h1
      · exact (Finset.mem_filter.mp h2).2.1 ha0_I
    obtain ⟨w⟩ := hconn a₀ uStar
    -- Take last vertex along `w` outside `K c₁ ∪ K c₂`!
    have hex_step : ∀ {p q : α}, G.Walk p q → p ∉ K c₁ ∪ K c₂ → q ∈ K c₁ ∪ K c₂ →
        ∃ x y, x ∉ K c₁ ∪ K c₂ ∧ y ∈ K c₁ ∪ K c₂ ∧ G.Adj x y := by
      intro p q wk; induction wk with
      | nil => intro h1 h2; exact (h1 h2).elim
      | @cons a b _ hab _ ih =>
        intro ha hq
        by_cases hb : b ∈ K c₁ ∪ K c₂
        · exact ⟨a, b, ha, hb, hab⟩
        · exact ih hb hq
    obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hex_step w (by simp [ha0_notK1, ha0_notK2])
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mp huStar).1))
    have hx1 : x₀ ∉ K c₁ := fun h => hx₀ (Finset.mem_union_left _ h)
    have hx2 : x₀ ∉ K c₂ := fun h => hx₀ (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hy₀ with hy1 | hy2
    · have hyH1 : y₀ ∈ H c₁ := by
        rcases Finset.mem_insert.mp hy1 with rfl | hyS
        · exact (hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x₀).mp hxy₀))).elim
        · exact Finset.mem_filter.mpr ⟨hyS, x₀, hx1, hxy₀.symm⟩
      have hxv : G.Adj x₀ vStar := hsub2 x₀ hx1 hx2 y₀ hyH1 hxy₀
      obtain ⟨_, a, haI, hac1, hac2, hxa⟩ := hext_leaf x₀ hx1 hx2 (Or.inl ⟨y₀, hyH1, hxy₀⟩)
      exact ⟨x₀, hx1, hx2, hsub1_b hx1 hx2 haI hac1 hac2 hxa huStar hvStar huvStar hxv, hxv⟩
    · have hyH2 : y₀ ∈ H c₂ := by
        rcases Finset.mem_insert.mp hy2 with rfl | hyS
        · exact (hx2 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ x₀).mp hxy₀))).elim
        · exact Finset.mem_filter.mpr ⟨hyS, x₀, hx2, hxy₀.symm⟩
      -- Symmetric `hsub2` from `H c₂` gives `G.Adj x₀ uStar`!
      obtain ⟨_, a, haI, hac1, hac2, hxa⟩ := hext_leaf x₀ hx1 hx2 (Or.inr ⟨y₀, hyH2, hxy₀⟩)
      have hxu : G.Adj x₀ uStar := by
        by_cases h1 : y₀ = vStar
        · subst h1; exact hsub1_b hx1 hx2 haI hac1 hac2 hxa huStar hvStar huvStar hxy₀
        · by_cases h2 : G.Adj x₀ vStar
          · exact hsub1_b hx1 hx2 haI hac1 hac2 hxa huStar hvStar huvStar h2
          · by_cases h3 : G.Adj uStar y₀
            · exact hsub1_b hx1 hx2 haI hac1 hac2 hxa huStar hyH2 h3 hxy₀
            · by_contra hnxu
              have hy0S := (Finset.mem_filter.mp hyH2).1
              have hvSS := (Finset.mem_filter.mp hvStar).1
              have huSS := (Finset.mem_filter.mp huStar).1
              have hy0_vS : G.Adj y₀ vStar := hKcl c₂ hc₂I y₀ (Finset.mem_insert_of_mem hy0S) vStar (Finset.mem_insert_of_mem hvSS) h1
              have huS_c1 : G.Adj uStar c₁ := (hS1_adj_iff hc₁I hpure₁ uStar).mpr huSS
              have hnx_c1 : ¬G.Adj x₀ c₁ := fun h => hx1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x₀).mp h))
              have hny0_c1 : ¬G.Adj y₀ c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
                (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ y₀).mp h)) (Finset.mem_insert_of_mem hy0S)
              have hnvS_c1 : ¬G.Adj vStar c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
                (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ vStar).mp h)) (Finset.mem_insert_of_mem hvSS)
              exact no_P6_of_tree_le_five ht5 hxa.symm hxy₀ hy0_vS huvStar.symm huS_c1
                (fun h => hS1_not_I_adj hc₂I y₀ hy0S a haI hac2 h.symm)
                (fun h => hS1_not_I_adj hc₂I vStar hvSS a haI hac2 h.symm)
                (fun h => hS1_not_I_adj hc₁I uStar huSS a haI hac1 h.symm)
                (hIind haI hc₁I hac1)
                h2 hnxu hnx_c1 (fun h => h3 h.symm) hny0_c1 hnvS_c1
                (fun h => (Finset.mem_filter.mp hy0S).2.1 (h ▸ haI))
                (fun h => (Finset.mem_filter.mp hvSS).2.1 (h ▸ haI))
                (fun h => (Finset.mem_filter.mp huSS).2.1 (h ▸ haI)) hac1
                (fun h => hx2 (h ▸ Finset.mem_insert_of_mem hvSS))
                (fun h => hx1 (h ▸ Finset.mem_insert_of_mem huSS))
                (fun h => hx1 (h ▸ Finset.mem_insert_self _ _))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_of_mem huSS) (Finset.mem_insert_of_mem hy0S))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy0S))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvSS))
      exact ⟨x₀, hx1, hx2, hxu, hsub1_a hx1 hx2 haI hac1 hac2 hxa huStar hvStar huvStar hxu⟩
  obtain ⟨x₀, hx₀1, hx₀2, hx₀u, hx₀v⟩ := hex_gw
  obtain ⟨_, a₀, ha₀I, ha₀c1, ha₀c2, hx₀a⟩ := hext_leaf x₀ hx₀1 hx₀2 (Or.inl ⟨uStar, huStar, hx₀u⟩)
  -- Subclaim (iii): Every `u ∈ H c₁` satisfies `G.Adj u vStar`!
  have hH1_vStar : ∀ u ∈ H c₁, G.Adj u vStar := by
    intro u hu
    by_contra hnuv
    have huS := (Finset.mem_filter.mp hu).1
    have hvSS := (Finset.mem_filter.mp hvStar).1
    have hnx0_u : ¬G.Adj x₀ u := fun h => hnuv (hsub1_c hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hu hvStar h hx₀v)
    obtain ⟨w, hw_notK1, huw⟩ := (Finset.mem_filter.mp hu).2
    by_cases hw_K2 : w ∈ K c₂
    · have hwH2 : w ∈ H c₂ := by
        rcases Finset.mem_insert.mp hw_K2 with rfl | hwS
        · exact (Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem huS)
            (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u).mp huw))).elim
        · exact Finset.mem_filter.mpr ⟨hwS, u, fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem huS) h, huw.symm⟩
      have hw_ne_vS : w ≠ vStar := fun h => hnuv (h ▸ huw)
      have hwS := (Finset.mem_filter.mp hwH2).1
      have hw_vS : G.Adj w vStar := hKcl c₂ hc₂I w (Finset.mem_insert_of_mem hwS) vStar (Finset.mem_insert_of_mem hvSS) hw_ne_vS
      by_cases hx0w : G.Adj x₀ w
      · exact hnx0_u (hsub1_b hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hu hwH2 huw hx0w)
      · have huc1 : G.Adj u c₁ := (hS1_adj_iff hc₁I hpure₁ u).mpr huS
        have hnx0_c1 : ¬G.Adj x₀ c₁ := fun h => hx₀1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ x₀).mp h))
        have hnvS_c1 : ¬G.Adj vStar c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
          (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ vStar).mp h)) (Finset.mem_insert_of_mem hvSS)
        have hnw_c1 : ¬G.Adj w c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
          (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ w).mp h)) (Finset.mem_insert_of_mem hwS)
        exact no_P6_of_tree_le_five ht5 hx₀a.symm hx₀v hw_vS.symm huw.symm huc1
          (fun h => hS1_not_I_adj hc₂I vStar hvSS a₀ ha₀I ha₀c2 h.symm)
          (fun h => hS1_not_I_adj hc₂I w hwS a₀ ha₀I ha₀c2 h.symm)
          (fun h => hS1_not_I_adj hc₁I u huS a₀ ha₀I ha₀c1 h.symm)
          (hIind ha₀I hc₁I ha₀c1)
          hx0w hnx0_u hnx0_c1 (fun h => hnuv h.symm) hnvS_c1 hnw_c1
          (fun h => (Finset.mem_filter.mp hvSS).2.1 (h ▸ ha₀I))
          (fun h => (Finset.mem_filter.mp hwS).2.1 (h ▸ ha₀I))
          (fun h => (Finset.mem_filter.mp huS).2.1 (h ▸ ha₀I)) ha₀c1
          (fun h => hx₀2 (h ▸ Finset.mem_insert_of_mem hwS))
          (fun h => hx₀1 (h ▸ Finset.mem_insert_of_mem huS))
          (fun h => hx₀1 (h ▸ Finset.mem_insert_self _ _))
          (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_of_mem huS) (Finset.mem_insert_of_mem hvSS))
          (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvSS))
          (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hwS))
    · have hwv : G.Adj w vStar := hsub2 w hw_notK1 hw_K2 u hu huw.symm
      obtain ⟨_, aw, hawI, haw1, haw2, hwa⟩ := hext_leaf w hw_notK1 hw_K2 (Or.inl ⟨u, hu, huw.symm⟩)
      exact hnuv (hsub1_c hw_notK1 hw_K2 hawI haw1 haw2 hwa hu hvStar huw.symm hwv)
  -- Subclaim (iv) & (v): `H c₁` is completely joined to `H c₂`, and every `x ∉ K c₁ ∪ K c₂`
  -- touching `H c₁` sees ALL of `H c₁` (and `vStar`).
  have hH1_H2 : ∀ u ∈ H c₁, ∀ v ∈ H c₂, G.Adj u v := by
    intro u hu v hv
    have hx0_u : G.Adj x₀ u := hsub1_b hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hu hvStar (hH1_vStar u hu) hx₀v
    -- Also `v ~ uStar` by exact symmetry of Subclaim (iii) or via `x₀`:
    -- Wait: we show `x₀ ~ v` directly by showing `v ~ uStar`!
    have hv_uStar : G.Adj uStar v := by
      by_contra hnuv
      have hvS := (Finset.mem_filter.mp hv).1
      have huSS := (Finset.mem_filter.mp huStar).1
      have hnx0_v : ¬G.Adj x₀ v := fun h => hnuv (hsub1_c hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a huStar hv hx₀u h)
      obtain ⟨w, hw_notK2, hvw⟩ := (Finset.mem_filter.mp hv).2
      by_cases hw_K1 : w ∈ K c₁
      · have hwH1 : w ∈ H c₁ := by
          rcases Finset.mem_insert.mp hw_K1 with rfl | hwS
          · exact (Finset.disjoint_left.mp hK1_disj_K2
              (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp hvw)) (Finset.mem_insert_of_mem hvS)).elim
          · exact Finset.mem_filter.mpr ⟨hwS, v, fun h => Finset.disjoint_left.mp hK1_disj_K2 h (Finset.mem_insert_of_mem hvS), hvw.symm⟩
        have hx0_w : G.Adj x₀ w := hsub1_b hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hwH1 hvStar (hH1_vStar w hwH1) hx₀v
        exact hnx0_v (hsub1_a hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hwH1 hv hvw.symm hx0_w)
      · obtain ⟨_, aw, hawI, haw1, haw2, hwa⟩ := hext_leaf w hw_K1 hw_notK2 (Or.inr ⟨v, hv, hvw.symm⟩)
        -- `w ~ uStar` by exact mirror of `hsub2`:
        have hwu : G.Adj w uStar := by
          by_cases h1 : v = vStar
          · subst h1; exact hsub1_b hw_K1 hw_notK2 hawI haw1 haw2 hwa huStar hv huvStar hvw.symm
          · by_cases h2 : G.Adj w vStar
            · exact hsub1_b hw_K1 hw_notK2 hawI haw1 haw2 hwa huStar hvStar huvStar h2
            · by_contra hnwu
              have hvSS := (Finset.mem_filter.mp hvStar).1
              have hv_vS : G.Adj v vStar := hKcl c₂ hc₂I v (Finset.mem_insert_of_mem hvS) vStar (Finset.mem_insert_of_mem hvSS) h1
              have huS_c1 : G.Adj uStar c₁ := (hS1_adj_iff hc₁I hpure₁ uStar).mpr huSS
              have hnw_c1 : ¬G.Adj w c₁ := fun h => hw_K1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ w).mp h))
              have hnv_c1 : ¬G.Adj v c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
                (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp h)) (Finset.mem_insert_of_mem hvS)
              have hnvS_c1 : ¬G.Adj vStar c₁ := fun h => Finset.disjoint_left.mp hK1_disj_K2
                (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ vStar).mp h)) (Finset.mem_insert_of_mem hvSS)
              exact no_P6_of_tree_le_five ht5 hwa.symm hvw.symm hv_vS huvStar.symm huS_c1
                (fun h => hS1_not_I_adj hc₂I v hvS aw hawI haw2 h.symm)
                (fun h => hS1_not_I_adj hc₂I vStar hvSS aw hawI haw2 h.symm)
                (fun h => hS1_not_I_adj hc₁I uStar huSS aw hawI haw1 h.symm)
                (hIind hawI hc₁I haw1)
                h2 hnwu hnw_c1 (fun h => hnuv h.symm) hnv_c1 hnvS_c1
                (fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ hawI))
                (fun h => (Finset.mem_filter.mp hvSS).2.1 (h ▸ hawI))
                (fun h => (Finset.mem_filter.mp huSS).2.1 (h ▸ hawI)) haw1
                (fun h => hw_notK2 (h ▸ Finset.mem_insert_of_mem hvSS))
                (fun h => hw_K1 (h ▸ Finset.mem_insert_of_mem huSS))
                (fun h => hw_K1 (h ▸ Finset.mem_insert_self _ _))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_of_mem huSS) (Finset.mem_insert_of_mem hvS))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvS))
                (fun h => Finset.disjoint_left.mp hK1_disj_K2 (h ▸ Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvSS))
        exact hnuv (hsub1_c hw_K1 hw_notK2 hawI haw1 haw2 hwa huStar hv hwu hvw.symm)
    have hx0_v : G.Adj x₀ v := hsub1_a hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a huStar hv hv_uStar hx₀u
    exact hsub1_c hx₀1 hx₀2 ha₀I ha₀c1 ha₀c2 hx₀a hu hv hx0_u hx0_v
  -- Step 4: Apply `k3_module_fan_reduction` to `F_all := K c₁`, `F := H c₁`, `H_A := Finset.univ \ K c₁`!
  let F_all : Finset α := K c₁
  let F : Finset α := H c₁
  let H_A : Finset α := Finset.univ \ F_all
  have hdisj : Disjoint H_A F_all := Finset.sdiff_disjoint
  have hpart : H_A ∪ F_all = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hFsub : F ⊆ F_all := fun u hu => Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1
  have hFall3 : 3 ≤ F_all.card := hH1_3.trans (Finset.card_le_card hFsub)
  have hHA2 : 2 ≤ H_A.card := by
    have hK2_sub : K c₂ ⊆ H_A := fun z hz =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.disjoint_right.mp hK1_disj_K2 hz⟩
    have hK2_card : 3 ≤ (K c₂).card := hH2_3.trans (Finset.card_le_card (fun u hu => Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1))
    exact le_trans (by omega) (Finset.card_le_card hK2_sub)
  have hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hvHA
    have hv_notK1 : v ∉ K c₁ := (Finset.mem_sdiff.mp hvHA).2
    by_cases htouch : ∃ u ∈ F_all, G.Adj v u
    · left
      obtain ⟨u, huFall, hvu⟩ := htouch
      have huH1 : u ∈ H c₁ := by
        rcases Finset.mem_insert.mp huFall with rfl | huS
        · exact (hv_notK1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ v).mp hvu))).elim
        · exact Finset.mem_filter.mpr ⟨huS, v, hv_notK1, hvu.symm⟩
      by_cases hv_K2 : v ∈ K c₂
      · have hvH2 : v ∈ H c₂ := by
          rcases Finset.mem_insert.mp hv_K2 with rfl | hvS
          · exact (Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp huH1).1)
              (Finset.mem_insert_of_mem ((hS1_adj_iff hc₂I hpure₂ u).mp hvu.symm))).elim
          · exact Finset.mem_filter.mpr ⟨hvS, u, fun h => Finset.disjoint_left.mp hK1_disj_K2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp huH1).1) h, hvu⟩
        exact fun y hy => (hH1_H2 y hy v hvH2).symm
      · have hv_vS : G.Adj v vStar := hsub2 v hv_notK1 hv_K2 u huH1 hvu
        obtain ⟨_, av, havI, hav1, hav2, hva⟩ := hext_leaf v hv_notK1 hv_K2 (Or.inl ⟨u, huH1, hvu⟩)
        exact fun y hy => hsub1_b hv_notK1 hv_K2 havI hav1 hav2 hva hy hvStar (hH1_vStar y hy) hv_vS
    · right; push Not at htouch; exact htouch
  -- `H_A` is connected because every `z ∈ H_A` reaches `vStar ∈ H_A` inside `H_A`!
  have hvStar_HA : vStar ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    Finset.disjoint_right.mp hK1_disj_K2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hvStar).1)⟩
  have hHA_conn : (G.induce (H_A : Set α)).Connected := by
    have : Nonempty ↥(H_A : Set α) := ⟨⟨vStar, hvStar_HA⟩⟩
    have hreach_vStar : ∀ z : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable z ⟨vStar, hvStar_HA⟩ := by
      intro z
      obtain ⟨w⟩ := hconn z.1 vStar
      have hwalk : ∀ {p q : α} (wk : G.Walk p q) (hp : p ∈ H_A), q = vStar →
          (G.induce (H_A : Set α)).Reachable ⟨p, hp⟩ ⟨vStar, hvStar_HA⟩ := by
        intro p q wk; induction wk with
        | nil => intro hp hq; subst hq; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          intro hp hq
          by_cases hb : b ∈ H_A
          · exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hp⟩ ⟨b, hb⟩ from hab)).trans (ih hb hq)
          · -- `a ∈ H_A` touches `b ∈ F_all`, so `a` reaches `vStar` in `≤ 1` step inside `H_A`!
            have ha_notK1 : a ∉ K c₁ := (Finset.mem_sdiff.mp hp).2
            have hbK1 : b ∈ K c₁ := by by_contra h; exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            have hbH1 : b ∈ H c₁ := by
              rcases Finset.mem_insert.mp hbK1 with rfl | hbS
              · exact (ha_notK1 (Finset.mem_insert_of_mem ((hS1_adj_iff hc₁I hpure₁ a).mp hab))).elim
              · exact Finset.mem_filter.mpr ⟨hbS, a, ha_notK1, hab.symm⟩
            by_cases ha_eq : a = vStar
            · subst ha_eq; exact SimpleGraph.Reachable.refl _
            · have ha_vS : G.Adj a vStar := by
                by_cases haK2 : a ∈ K c₂
                · exact hKcl c₂ hc₂I a haK2 vStar (Finset.mem_insert_of_mem (Finset.mem_filter.mp hvStar).1) ha_eq
                · exact hsub2 a ha_notK1 haK2 b hbH1 hab
              exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hp⟩ ⟨vStar, hvStar_HA⟩ from ha_vS)
      exact hwalk w z.2 rfl
    exact ⟨fun x y => (hreach_vStar x).trans (hreach_vStar y).symm⟩
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    clique_fan_covers G hFsub hH1_3 (hKcl c₁ hc₁I)
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have hred := k3_module_fan_reduction G h3 H_A F_all F hdisj hpart hFsub hHA2 hFall3 hHA_conn hmod
    hy₁F hy₂F hy12 P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa [List.mem_append] using hPF12cov x) hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)

/-! ### Section 4: Tool 0.6 — Arbitrary-Distance Elimination of Disjoint Multi-Leaf Vertices -/

/-- UT(2) observation: for `m ∈ {3, 4}` (`∀ v ∉ I, (M v).card ≤ m`), `A = ⋃_{z ∈ S_m} M(z)`,
`L = I \ A`, NO vertex `w ∉ I` can satisfy BOTH `(M w ∩ A).Nonempty` AND `2 ≤ (M w ∩ L).card`. -/
lemma k3_no_hitA_and_twoL {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (_hm3 : 3 ≤ m)
    (hle : ∀ v : α, v ∉ I → (indepNbhd G I v).card ≤ m)
    {w z : α} (hwI : w ∉ I) (hzI : z ∉ I) (hzm : (indepNbhd G I z).card = m)
    (hinter : (indepNbhd G I w ∩ indepNbhd G I z).Nonempty)
    (hdiff : 2 ≤ (indepNbhd G I w \ indepNbhd G I z).card) : False := by
  have hwz_ne : w ≠ z := fun h => by subst h; simp at hdiff
  have hsd := (indepNbhd_symmDiff_bounds ht5 hIind hwI hzI hwz_ne).1
  have hsd2 := (indepNbhd_symmDiff_bounds ht5 hIind hwI hzI hwz_ne).2
  dsimp only at hsd hsd2
  have h1 : (indepNbhd G I w \ indepNbhd G I z).card + (indepNbhd G I w ∩ indepNbhd G I z).card =
      (indepNbhd G I w).card := Finset.card_sdiff_add_card_inter _ _
  have h2 : (indepNbhd G I z \ indepNbhd G I w).card + (indepNbhd G I w ∩ indepNbhd G I z).card =
      (indepNbhd G I z).card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  have hwm : (indepNbhd G I w).card ≤ m := hle w hwI
  have hge2 : 2 ≤ (indepNbhd G I z \ indepNbhd G I w).card := by omega
  by_cases hadj : G.Adj w z
  · have := hsd hadj; omega
  · have := hsd2 hadj hinter; omega

/-- Helper: Triangle inequality for Finset symmetric difference cardinalities. -/
private lemma card_symmDiff_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A \ C).card + (C \ A).card ≤ ((A \ B).card + (B \ A).card) + ((B \ C).card + (C \ B).card) := by
  have h1 : A \ C ⊆ (A \ B) ∪ (B \ C) := fun x hx => by
    have ⟨hxA, hxC⟩ := Finset.mem_sdiff.mp hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hxC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
  have h2 : C \ A ⊆ (C \ B) ∪ (B \ A) := fun x hx => by
    have ⟨hxC, hxA⟩ := Finset.mem_sdiff.mp hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxC, hxB⟩)
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  omega

/-- Helper (`ℓ = 3` / `P.length = 4`) for `k3_no_disjoint_multiLeaf`. -/
private lemma k3_no_disjoint_multiLeaf_len4
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (hm3 : 3 ≤ m)
    (hle : ∀ v : α, v ∉ I → (indepNbhd G I v).card ≤ m)
    {p0 p1 p2 p3 : α}
    (hp0I : p0 ∉ I) (hp3I : p3 ∉ I)
    (hp0_ge2 : 2 ≤ (indepNbhd G I p0).card) (hp3_m : (indepNbhd G I p3).card = m)
    (hdisj03 : Disjoint (indepNbhd G I p0) (indepNbhd G I p3))
    (h01 : G.Adj p0 p1) (h12 : G.Adj p1 p2) (h23 : G.Adj p2 p3)
    (hn02 : ¬G.Adj p0 p2) (hn03 : ¬G.Adj p0 p3) (hn13 : ¬G.Adj p1 p3)
    (h01ne : p0 ≠ p1) (h02ne : p0 ≠ p2) (h03ne : p0 ≠ p3)
    (h12ne : p1 ≠ p2) (h13ne : p1 ≠ p3) (h23ne : p2 ≠ p3)
    (hnot_sub : p1 ∉ I → ¬(indepNbhd G I p0 ⊆ indepNbhd G I p1))
    (hp1_ltm : p1 ∉ I → (indepNbhd G I p1).card < m)
    (hp2_ltm : p2 ∉ I → (indepNbhd G I p2).card < m) : False := by
  let M (v : α) : Finset α := indepNbhd G I v
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  have hkill_p2 : ∀ {w : α}, w ∉ I → w ≠ p0 → w ≠ p3 → ¬G.Adj w p0 → G.Adj w p3 →
      (M w ∩ M p0).Nonempty → False := by
    intro w hwI hw0 hw3 hn0 hw3a hne
    obtain ⟨b₁, hb₁⟩ := hne
    have hsd1 := (indepNbhd_symmDiff_bounds ht5 hIind hp0I hwI hw0.symm).2 (fun h => hn0 h.symm)
      ⟨b₁, by rw [Finset.inter_comm]; exact hb₁⟩
    have hsd2 := (indepNbhd_symmDiff_bounds ht5 hIind hwI hp3I hw3).1 hw3a
    dsimp only at hsd1 hsd2
    have hsd1' : (M p0 \ M w).card + (M w \ M p0).card ≤ 2 := hsd1
    have hsd2' : (M w \ M p3).card + (M p3 \ M w).card ≤ 3 := hsd2
    have htri := card_symmDiff_triangle (M p0) (M w) (M p3)
    rw [Finset.sdiff_eq_self_of_disjoint hdisj03, Finset.sdiff_eq_self_of_disjoint hdisj03.symm] at htri
    have hm_eq3 : m = 3 := by dsimp only [M] at *; omega
    have hP0_eq2 : (M p0).card = 2 := by dsimp only [M] at *; omega
    have hsd1_eq2 : (M p0 \ M w).card + (M w \ M p0).card = 2 := by dsimp only [M] at *; omega
    have hsd2_eq3 : (M w \ M p3).card + (M p3 \ M w).card = 3 := by dsimp only [M] at *; omega
    have hb₁0 : b₁ ∈ M p0 := (Finset.mem_inter.mp hb₁).2
    have hb₁w : b₁ ∈ M w := (Finset.mem_inter.mp hb₁).1
    have hM0_diff_ne : (M p0 \ M w).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : M p0 ⊆ M w := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hsub2 : M p0 ⊆ M w \ M p3 := fun x hx => Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_left.mp hdisj03 hx⟩
      have hc1 : 2 ≤ (M w \ M p3).card := by have := Finset.card_le_card hsub2; omega
      have h2 := Finset.card_sdiff_add_card_inter (M p3) (M w)
      have h3 := Finset.card_sdiff_add_card_inter (M w) (M p3)
      rw [Finset.inter_comm] at h2
      have hwm : (M w).card ≤ m := hle w hwI
      have hp3_m' : (M p3).card = m := hp3_m
      omega
    obtain ⟨b₂, hb₂⟩ := hM0_diff_ne
    have hb₂0 : b₂ ∈ M p0 := (Finset.mem_sdiff.mp hb₂).1
    have hb₂nw : b₂ ∉ M w := (Finset.mem_sdiff.mp hb₂).2
    have hb12 : b₁ ≠ b₂ := fun h => hb₂nw (h ▸ hb₁w)
    have hM3_diff_ne : (M p3 \ M w).Nonempty := by
      have h1 := Finset.card_sdiff_add_card_inter (M w) (M p3)
      have h2 := Finset.card_sdiff_add_card_inter (M p3) (M w)
      rw [Finset.inter_comm] at h2
      have hwm : (M w).card ≤ m := hle w hwI
      have hp3_m' : (M p3).card = m := hp3_m
      have : 1 ≤ (M w \ M p3).card := Finset.card_pos.mpr ⟨b₁, Finset.mem_sdiff.mpr ⟨hb₁w, Finset.disjoint_left.mp hdisj03 hb₁0⟩⟩
      exact Finset.card_pos.mp (by omega)
    obtain ⟨a₁, ha₁⟩ := hM3_diff_ne
    have ha₁3 : a₁ ∈ M p3 := (Finset.mem_sdiff.mp ha₁).1
    have ha₁nw : a₁ ∉ M w := (Finset.mem_sdiff.mp ha₁).2
    have hb₁I := hMsub p0 hb₁0; have hb₂I := hMsub p0 hb₂0; have ha₁I := hMsub p3 ha₁3
    have hb₁a₁ : b₁ ≠ a₁ := fun h => Finset.disjoint_left.mp hdisj03 hb₁0 (h ▸ ha₁3)
    have hb₂a₁ : b₂ ≠ a₁ := fun h => Finset.disjoint_left.mp hdisj03 hb₂0 (h ▸ ha₁3)
    exact no_P6_of_tree_le_five ht5 (mem_indepNbhd.mp hb₂0).2.symm (mem_indepNbhd.mp hb₁0).2
      (mem_indepNbhd.mp hb₁w).2.symm hw3a (mem_indepNbhd.mp ha₁3).2
      (hIind hb₂I hb₁I hb12.symm) (fun h => hb₂nw (mem_indepNbhd.mpr ⟨hb₂I, h.symm⟩))
      (fun h => Finset.disjoint_left.mp hdisj03 hb₂0 (mem_indepNbhd.mpr ⟨hb₂I, h.symm⟩))
      (hIind hb₂I ha₁I hb₂a₁)
      (fun h => hn0 h.symm) hn03
      (fun h => Finset.disjoint_left.mp hdisj03 (mem_indepNbhd.mpr ⟨ha₁I, h⟩) ha₁3)
      (fun h => Finset.disjoint_left.mp hdisj03 hb₁0 (mem_indepNbhd.mpr ⟨hb₁I, h.symm⟩))
      (hIind hb₁I ha₁I hb₁a₁)
      (fun h => ha₁nw (mem_indepNbhd.mpr ⟨ha₁I, h⟩))
      hb12.symm (fun h => hwI (h ▸ hb₂I)) (fun h => hp3I (h ▸ hb₂I)) hb₂a₁
      hw0.symm h03ne (fun h => hp0I (h ▸ ha₁I))
      (fun h => hp3I (h ▸ hb₁I)) hb₁a₁ (fun h => hwI (h ▸ ha₁I))
  have hp1_unique_a : ∀ {w : α}, w ∉ I → (M w).card < m → w ≠ p0 → w ≠ p3 → G.Adj p0 w → ¬G.Adj w p3 →
      (M w ∩ M p3).Nonempty → ∃ a₀ ∈ M p3, M w = {a₀} ∧ Disjoint (M w) (M p0) := by
    intro w hwI hw_ltm hw0 hw3 h0w hnw3 hne
    obtain ⟨a₀, ha₀⟩ := hne
    have hsd1 := (indepNbhd_symmDiff_bounds ht5 hIind hp0I hwI hw0.symm).1 h0w
    have hsd2 := (indepNbhd_symmDiff_bounds ht5 hIind hwI hp3I hw3).2 hnw3 ⟨a₀, ha₀⟩
    dsimp only at hsd1 hsd2
    have hsd1' : (M p0 \ M w).card + (M w \ M p0).card ≤ 3 := hsd1
    have hsd2' : (M w \ M p3).card + (M p3 \ M w).card ≤ 2 := hsd2
    have htri := card_symmDiff_triangle (M p0) (M w) (M p3)
    rw [Finset.sdiff_eq_self_of_disjoint hdisj03, Finset.sdiff_eq_self_of_disjoint hdisj03.symm] at htri
    dsimp only [M] at hsd1' hsd2' htri hw_ltm
    have hm_eq3 : m = 3 := by omega
    have hP0_eq2 : (M p0).card = 2 := by dsimp only [M]; omega
    have hsd1_eq3 : (M p0 \ M w).card + (M w \ M p0).card = 3 := by dsimp only [M]; omega
    have hsd2_eq2 : (M w \ M p3).card + (M p3 \ M w).card = 2 := by dsimp only [M]; omega
    have h1 := Finset.card_sdiff_add_card_inter (M p3) (M w)
    have h2 := Finset.card_sdiff_add_card_inter (M w) (M p3)
    rw [Finset.inter_comm] at h1
    have h3 := Finset.card_sdiff_add_card_inter (M p0) (M w)
    have h4 := Finset.card_sdiff_add_card_inter (M w) (M p0)
    rw [Finset.inter_comm] at h3
    dsimp only [M] at h1 h2 h3 h4 hP0_eq2 hsd1_eq3 hsd2_eq2
    have hwm_eq1 : (M w).card = 1 := by dsimp only [M]; omega
    have ha₀w : a₀ ∈ M w := (Finset.mem_inter.mp ha₀).1
    have ha₀3 : a₀ ∈ M p3 := (Finset.mem_inter.mp ha₀).2
    have hMw_eq : M w = {a₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha₀w, fun x hx => Finset.card_le_one.mp (by omega : (M w).card ≤ 1) x hx a₀ ha₀w⟩
    exact ⟨a₀, ha₀3, hMw_eq, by rw [hMw_eq, Finset.disjoint_singleton_left]; exact Finset.disjoint_right.mp hdisj03 ha₀3⟩
  by_cases hp1I : p1 ∈ I
  · have hp2I : p2 ∉ I := fun h => hIind hp1I h h12ne h12
    exact hkill_p2 hp2I h02ne.symm h23ne (fun h => hn02 h.symm) h23
      ⟨p1, Finset.mem_inter.mpr ⟨mem_indepNbhd.mpr ⟨hp1I, h12.symm⟩, mem_indepNbhd.mpr ⟨hp1I, h01⟩⟩⟩
  · by_cases hp2I : p2 ∈ I
    · obtain ⟨_, _, _, hdisj_p1_0⟩ := hp1_unique_a hp1I (hp1_ltm hp1I) h01ne.symm h13ne h01 hn13
        ⟨p2, Finset.mem_inter.mpr ⟨mem_indepNbhd.mpr ⟨hp2I, h12⟩, mem_indepNbhd.mpr ⟨hp2I, h23.symm⟩⟩⟩
      obtain ⟨b₁, hb₁0, b₂, hb₂0, hb12⟩ := Finset.one_lt_card.mp (by dsimp only [M]; omega : 1 < (M p0).card)
      have hb₁I := hMsub p0 hb₁0; have hb₂I := hMsub p0 hb₂0
      have hb₁_np1 : ¬G.Adj p1 b₁ := fun h => Finset.disjoint_left.mp hdisj_p1_0 (mem_indepNbhd.mpr ⟨hb₁I, h⟩) hb₁0
      have hb₂_np1 : ¬G.Adj p1 b₂ := fun h => Finset.disjoint_left.mp hdisj_p1_0 (mem_indepNbhd.mpr ⟨hb₂I, h⟩) hb₂0
      have hb₁_n3 : ¬G.Adj p3 b₁ := fun h => Finset.disjoint_left.mp hdisj03 hb₁0 (mem_indepNbhd.mpr ⟨hb₁I, h⟩)
      have hb₂_n3 : ¬G.Adj p3 b₂ := fun h => Finset.disjoint_left.mp hdisj03 hb₂0 (mem_indepNbhd.mpr ⟨hb₂I, h⟩)
      have hb₁_p2 : b₁ ≠ p2 := fun h => Finset.disjoint_left.mp hdisj03 hb₁0 (mem_indepNbhd.mpr ⟨hb₁I, h ▸ h23.symm⟩)
      have hb₂_p2 : b₂ ≠ p2 := fun h => Finset.disjoint_left.mp hdisj03 hb₂0 (mem_indepNbhd.mpr ⟨hb₂I, h ▸ h23.symm⟩)
      exact no_broom6_of_tree_le_five ht5 h23.symm h12.symm h01.symm
        (mem_indepNbhd.mp hb₁0).2 (mem_indepNbhd.mp hb₂0).2
        (fun h => hn13 h.symm) (fun h => hn03 h.symm) hb₁_n3 hb₂_n3
        (fun h => hn02 h.symm) (hIind hp2I hb₁I hb₁_p2.symm) (hIind hp2I hb₂I hb₂_p2.symm)
        hb₁_np1 hb₂_np1 (hIind hb₁I hb₂I hb12)
        h13ne.symm h03ne.symm (fun h => hp3I (h ▸ hb₁I)) (fun h => hp3I (h ▸ hb₂I))
        h02ne.symm hb₁_p2.symm hb₂_p2.symm (fun h => hp1I (h ▸ hb₁I)) (fun h => hp1I (h ▸ hb₂I)) hb12
    · obtain ⟨b, hb0, hbn1⟩ := Finset.not_subset.mp (hnot_sub hp1I)
      have hbI := hMsub p0 hb0
      by_cases hb2 : b ∈ M p2
      · exact hkill_p2 hp2I h02ne.symm h23ne (fun h => hn02 h.symm) h23 ⟨b, Finset.mem_inter.mpr ⟨hb2, hb0⟩⟩
      · by_cases hex_a : ∃ a ∈ M p3, a ∉ M p1 ∧ a ∉ M p2
        · obtain ⟨a, ha3, han1, han2⟩ := hex_a
          have haI := hMsub p3 ha3
          have hba : b ≠ a := fun h => Finset.disjoint_left.mp hdisj03 hb0 (h ▸ ha3)
          exact no_P6_of_tree_le_five ht5 (mem_indepNbhd.mp hb0).2.symm h01 h12 h23 (mem_indepNbhd.mp ha3).2
            (fun h => hbn1 (mem_indepNbhd.mpr ⟨hbI, h.symm⟩))
            (fun h => hb2 (mem_indepNbhd.mpr ⟨hbI, h.symm⟩))
            (fun h => Finset.disjoint_left.mp hdisj03 hb0 (mem_indepNbhd.mpr ⟨hbI, h.symm⟩))
            (hIind hbI haI hba) hn02 hn03
            (fun h => Finset.disjoint_left.mp hdisj03 (mem_indepNbhd.mpr ⟨haI, h⟩) ha3)
            hn13 (fun h => han1 (mem_indepNbhd.mpr ⟨haI, h⟩)) (fun h => han2 (mem_indepNbhd.mpr ⟨haI, h⟩))
            (fun h => hp1I (h ▸ hbI)) (fun h => hp2I (h ▸ hbI)) (fun h => hp3I (h ▸ hbI)) hba
            h02ne h03ne (fun h => hp0I (h ▸ haI)) h13ne (fun h => hp1I (h ▸ haI)) (fun h => hp2I (h ▸ haI))
        · push Not at hex_a
          have hMp2_ltm : (M p2).card < m := hp2_ltm hp2I
          have hex_inter13 : (M p1 ∩ M p3).Nonempty := by
            have hsub : M p3 ⊆ (M p1 ∩ M p3) ∪ M p2 := fun a ha3 => by
              by_cases ha1 : a ∈ M p1
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha1, ha3⟩)
              · exact Finset.mem_union_right _ (hex_a a ha3 ha1)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hp3_m' : (M p3).card = m := hp3_m
            exact Finset.card_pos.mp (by omega)
          obtain ⟨_, _, _, hdisj_p1_0⟩ := hp1_unique_a hp1I (hp1_ltm hp1I) h01ne.symm h13ne h01 hn13 hex_inter13
          have hdisj_p2_0 : Disjoint (M p2) (M p0) := Finset.disjoint_left.mpr fun x hx2 hx0 =>
            hkill_p2 hp2I h02ne.symm h23ne (fun h => hn02 h.symm) h23 ⟨x, Finset.mem_inter.mpr ⟨hx2, hx0⟩⟩
          obtain ⟨b₁, hb₁0, b₂, hb₂0, hb12⟩ := Finset.one_lt_card.mp (by dsimp only [M]; omega : 1 < (M p0).card)
          have hb₁I := hMsub p0 hb₁0; have hb₂I := hMsub p0 hb₂0
          exact no_broom6_of_tree_le_five ht5 h23.symm h12.symm h01.symm
            (mem_indepNbhd.mp hb₁0).2 (mem_indepNbhd.mp hb₂0).2
            (fun h => hn13 h.symm) (fun h => hn03 h.symm)
            (fun h => Finset.disjoint_left.mp hdisj03 hb₁0 (mem_indepNbhd.mpr ⟨hb₁I, h⟩))
            (fun h => Finset.disjoint_left.mp hdisj03 hb₂0 (mem_indepNbhd.mpr ⟨hb₂I, h⟩))
            (fun h => hn02 h.symm)
            (fun h => Finset.disjoint_left.mp hdisj_p2_0 (mem_indepNbhd.mpr ⟨hb₁I, h⟩) hb₁0)
            (fun h => Finset.disjoint_left.mp hdisj_p2_0 (mem_indepNbhd.mpr ⟨hb₂I, h⟩) hb₂0)
            (fun h => Finset.disjoint_left.mp hdisj_p1_0 (mem_indepNbhd.mpr ⟨hb₁I, h⟩) hb₁0)
            (fun h => Finset.disjoint_left.mp hdisj_p1_0 (mem_indepNbhd.mpr ⟨hb₂I, h⟩) hb₂0)
            (hIind hb₁I hb₂I hb12)
            h13ne.symm h03ne.symm (fun h => hp3I (h ▸ hb₁I)) (fun h => hp3I (h ▸ hb₂I))
            h02ne.symm (fun h => hp2I (h ▸ hb₁I)) (fun h => hp2I (h ▸ hb₂I))
            (fun h => hp1I (h ▸ hb₁I)) (fun h => hp1I (h ▸ hb₂I)) hb12

/-- Helper (`ℓ = 4` / `P.length = 5`) for `k3_no_disjoint_multiLeaf`. -/
private lemma k3_no_disjoint_multiLeaf_len5
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (hm3 : 3 ≤ m)
    {p0 p1 p2 p3 p4 : α}
    (hp0I : p0 ∉ I) (hp4I : p4 ∉ I)
    (hp0_ge2 : 2 ≤ (indepNbhd G I p0).card) (hp4_m : (indepNbhd G I p4).card = m)
    (hdisj04 : Disjoint (indepNbhd G I p0) (indepNbhd G I p4))
    (h01 : G.Adj p0 p1) (h12 : G.Adj p1 p2) (h23 : G.Adj p2 p3) (h34 : G.Adj p3 p4)
    (hn02 : ¬G.Adj p0 p2) (hn03 : ¬G.Adj p0 p3) (hn04 : ¬G.Adj p0 p4)
    (hn13 : ¬G.Adj p1 p3) (hn14 : ¬G.Adj p1 p4) (hn24 : ¬G.Adj p2 p4)
    (h02ne : p0 ≠ p2) (h03ne : p0 ≠ p3) (h04ne : p0 ≠ p4)
    (h13ne : p1 ≠ p3) (h14ne : p1 ≠ p4) (h24ne : p2 ≠ p4)
    (hno_b_p3 : ∀ b ∈ indepNbhd G I p0, ¬G.Adj b p3)
    (hno_a_p1 : ∀ a ∈ indepNbhd G I p4, ¬G.Adj p1 a)
    (hnot_sub : p1 ∉ I → ¬(indepNbhd G I p0 ⊆ indepNbhd G I p1))
    (hp3_ltm : p3 ∉ I → (indepNbhd G I p3).card < m) : False := by
  let M (v : α) : Finset α := indepNbhd G I v
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  have hnot_both_p2 : (∀ b ∈ M p0, ¬G.Adj b p2) ∨ (∀ a ∈ M p4, ¬G.Adj p2 a) := by
    by_cases hp2I : p2 ∈ I
    · left; intro b hb0 hbp2; exact hIind (hMsub p0 hb0) hp2I hbp2.ne hbp2
    · by_contra hboth; push Not at hboth
      obtain ⟨⟨b, hb0, hbp2⟩, ⟨a, ha4, hp2a⟩⟩ := hboth
      have hsd1 := (indepNbhd_symmDiff_bounds ht5 hIind hp0I hp2I h02ne).2 hn02
        ⟨b, Finset.mem_inter.mpr ⟨hb0, mem_indepNbhd.mpr ⟨hMsub p0 hb0, hbp2.symm⟩⟩⟩
      have hsd2 := (indepNbhd_symmDiff_bounds ht5 hIind hp2I hp4I h24ne).2 hn24
        ⟨a, Finset.mem_inter.mpr ⟨mem_indepNbhd.mpr ⟨hMsub p4 ha4, hp2a⟩, ha4⟩⟩
      dsimp only at hsd1 hsd2
      have hsd1' : (M p0 \ M p2).card + (M p2 \ M p0).card ≤ 2 := hsd1
      have hsd2' : (M p2 \ M p4).card + (M p4 \ M p2).card ≤ 2 := hsd2
      have htri := card_symmDiff_triangle (M p0) (M p2) (M p4)
      rw [Finset.sdiff_eq_self_of_disjoint hdisj04, Finset.sdiff_eq_self_of_disjoint hdisj04.symm] at htri
      have hp0_ge2' : 2 ≤ (M p0).card := hp0_ge2
      have hp4_m' : (M p4).card = m := hp4_m
      omega
  rcases hnot_both_p2 with hno_b_p2 | hno_a_p2
  · have hex_b : ∃ b ∈ M p0, b ≠ p1 ∧ ¬G.Adj b p1 := by
      by_cases hp1I : p1 ∈ I
      · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by dsimp only [M]; omega : 1 < (M p0).card)
        by_cases h1 : b₁ = p1
        · exact ⟨b₂, hb₂, fun h => hb12 (h1.trans h.symm), hIind (hMsub p0 hb₂) hp1I (fun h => hb12 (h1.trans h.symm))⟩
        · exact ⟨b₁, hb₁, h1, hIind (hMsub p0 hb₁) hp1I h1⟩
      · obtain ⟨b, hb0, hbn1⟩ := Finset.not_subset.mp (hnot_sub hp1I)
        exact ⟨b, hb0, fun h => hp1I (h ▸ hMsub p0 hb0), fun hadj => hbn1 (mem_indepNbhd.mpr ⟨hMsub p0 hb0, hadj.symm⟩)⟩
    obtain ⟨b, hb0, hbp1_ne, hnbp1⟩ := hex_b
    have hbI := hMsub p0 hb0
    have hbp2_ne : b ≠ p2 := fun h => hn02 (h ▸ (mem_indepNbhd.mp hb0).2)
    have hbp3_ne : b ≠ p3 := fun h => hn03 (h ▸ (mem_indepNbhd.mp hb0).2)
    have hbp4_ne : b ≠ p4 := fun h => hp4I (h ▸ hbI)
    exact no_P6_of_tree_le_five ht5 (mem_indepNbhd.mp hb0).2.symm h01 h12 h23 h34
      hnbp1 (hno_b_p2 b hb0) (hno_b_p3 b hb0)
      (fun h => Finset.disjoint_left.mp hdisj04 hb0 (mem_indepNbhd.mpr ⟨hbI, h.symm⟩))
      hn02 hn03 hn04 hn13 hn14 hn24
      hbp1_ne hbp2_ne hbp3_ne hbp4_ne h02ne h03ne h04ne h13ne h14ne h24ne
  · have hex_a : ∃ a ∈ M p4, a ≠ p3 ∧ ¬G.Adj p3 a := by
      by_cases hp3I : p3 ∈ I
      · obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by dsimp only [M]; omega : 1 < (M p4).card)
        by_cases h1 : a₁ = p3
        · exact ⟨a₂, ha₂, fun h => ha12 (h1.trans h.symm), hIind hp3I (hMsub p4 ha₂) (fun h => ha12 (h1.trans h))⟩
        · exact ⟨a₁, ha₁, h1, hIind hp3I (hMsub p4 ha₁) (Ne.symm h1)⟩
      · have hltm : (M p3).card < m := hp3_ltm hp3I
        have hnotSub : ¬(M p4 ⊆ M p3) := fun hsub => by
          have := Finset.card_le_card hsub; have hp4_m' : (M p4).card = m := hp4_m; omega
        obtain ⟨a, ha4, han3⟩ := Finset.not_subset.mp hnotSub
        exact ⟨a, ha4, fun h => hp3I (h ▸ hMsub p4 ha4), fun hadj => han3 (mem_indepNbhd.mpr ⟨hMsub p4 ha4, hadj⟩)⟩
    obtain ⟨a, ha4, hap3_ne, hnp3a⟩ := hex_a
    have haI := hMsub p4 ha4
    have hap0_ne : p0 ≠ a := fun h => hp0I (h ▸ haI)
    have hap1_ne : p1 ≠ a := fun h => hn14 (h ▸ (mem_indepNbhd.mp ha4).2.symm)
    have hap2_ne : p2 ≠ a := fun h => hn24 (h ▸ (mem_indepNbhd.mp ha4).2.symm)
    exact no_P6_of_tree_le_five ht5 h01 h12 h23 h34 (mem_indepNbhd.mp ha4).2
      hn02 hn03 hn04 (fun h => Finset.disjoint_left.mp hdisj04 (mem_indepNbhd.mpr ⟨haI, h⟩) ha4)
      hn13 hn14 (hno_a_p1 a ha4) hn24 (hno_a_p2 a ha4) hnp3a
      h02ne h03ne h04ne hap0_ne h13ne h14ne hap1_ne h24ne hap2_ne hap3_ne.symm

/-- **Tool 0.6 (`k3_no_disjoint_multiLeaf`)**:
Let `G` be connected with `tree(G) ≤ 5`, `I` an independent set, `m ∈ {3, 4}`, `∀ v ∉ I, (M v).card ≤ m`,
`A := ⋃_{z ∈ S_m} M(z)` (represented by `S_m := Finset.univ.filter (fun z => z ∉ I ∧ (M z).card = m)`),
and `L := I \ A`. Then NO vertex `y ∉ I` can satisfy `M y ⊆ L ∧ 2 ≤ (M y).card`! -/
theorem k3_no_disjoint_multiLeaf
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {m : ℕ} (hm3 : 3 ≤ m)
    (hle : ∀ v : α, v ∉ I → (indepNbhd G I v).card ≤ m)
    (hSm_ne : (Finset.univ.filter (fun z : α => z ∉ I ∧ (indepNbhd G I z).card = m)).Nonempty) :
    let S_m := Finset.univ.filter (fun z : α => z ∉ I ∧ (indepNbhd G I z).card = m)
    let A := S_m.biUnion (indepNbhd G I)
    let L := I \ A
    ∀ y : α, y ∉ I → indepNbhd G I y ⊆ L → (indepNbhd G I y).card ≤ 1 := by
  classical
  intro S_m A L y hyI hyL
  by_contra hgt; push Not at hgt
  let M (v : α) : Finset α := indepNbhd G I v
  have hMsub : ∀ v, M v ⊆ I := fun v a ha => (mem_indepNbhd.mp ha).1
  let Bad (v : α) : Prop := v ∉ I ∧ M v ⊆ L ∧ 2 ≤ (M v).card
  let Good (v : α) : Prop := v ∈ S_m
  obtain ⟨z₀, hz₀⟩ := hSm_ne
  obtain ⟨w⟩ := hconn y z₀
  have hEx : ∃ (P : List α) (hP : P ≠ []), P.IsChain G.Adj ∧ Bad (P.head hP) ∧ Good (P.getLast hP) :=
    ⟨w.support, SimpleGraph.Walk.support_ne_nil w, w.isChain_adj_support,
      by rw [SimpleGraph.Walk.head_support]; exact ⟨hyI, hyL, by dsimp only [M]; omega⟩,
      by rw [SimpleGraph.Walk.getLast_support]; exact hz₀⟩
  obtain ⟨P, hP, hPnd, hPch, hPh, hPl, hnoS, hnoG, hchord, hminP⟩ := exists_min_chain_rel G.Adj Bad Good hEx
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP
  have hP0_bad : Bad (P[0]'hPpos) := by simpa [List.head_eq_getElem_zero hP] using hPh
  have hPl_good : Good (P[P.length - 1]'(by omega)) := by simpa [List.getLast_eq_getElem hP] using hPl
  have hP0_notI : (P[0]'hPpos) ∉ I := hP0_bad.1
  have hP0_subL : M (P[0]'hPpos) ⊆ L := hP0_bad.2.1
  have hP0_ge2 : 2 ≤ (M (P[0]'hPpos)).card := hP0_bad.2.2
  have hPl_notI : (P[P.length - 1]'(by omega)) ∉ I := (Finset.mem_filter.mp hPl_good).2.1
  have hPl_m : (M (P[P.length - 1]'(by omega))).card = m := (Finset.mem_filter.mp hPl_good).2.2
  have hPl_subA : M (P[P.length - 1]'(by omega)) ⊆ A := fun a ha =>
    Finset.mem_biUnion.mpr ⟨P[P.length - 1]'(by omega), hPl_good, ha⟩
  have hdisj0l : Disjoint (M (P[0]'hPpos)) (M (P[P.length - 1]'(by omega))) := Finset.disjoint_left.mpr fun a ha0 hal =>
    (Finset.mem_sdiff.mp (hP0_subL ha0)).2 (hPl_subA hal)
  have hP0_ne_Pl : P[0]'hPpos ≠ P[P.length - 1]'(by omega) := fun heq => by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (M (P[0]'hPpos)).card)
    exact Finset.disjoint_left.mp hdisj0l hb (heq ▸ hb)
  have hPlen2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP; omega
    apply hP0_ne_Pl; congr 1; omega
  have hStep : ∀ (i : ℕ) (hi : i + 1 < P.length), G.Adj P[i] P[i + 1] :=
    fun i hi => List.isChain_iff_getElem.mp hPch i hi
  have hNoChord : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i + 2 ≤ j → ¬G.Adj P[i] P[j] :=
    fun i j hi hj h2 => hchord i j hi hj h2
  have hP_inj : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → P[i] ≠ P[j] :=
    fun i j hi hj hij heq => hij ((List.Nodup.getElem_inj_iff hPnd).mp heq)
  -- Helper: any `u ∉ I` with `¬Bad u` cannot have `M P[0] ⊆ M u`!
  have hnot_sub_M0 : ∀ {u : α}, u ∉ I → ¬Bad u → ¬(M P[0] ⊆ M u) := by
    intro u huI hnotB hsub
    by_cases hhitA : (M u ∩ A).Nonempty
    · obtain ⟨a, ha⟩ := hhitA
      have haMu := (Finset.mem_inter.mp ha).1
      obtain ⟨z', hz'Sm, haz'⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp ha).2
      have hdiff2 : 2 ≤ (M u \ M z').card := by
        have hsub' : M P[0] ⊆ M u \ M z' := fun b hb => Finset.mem_sdiff.mpr
          ⟨hsub hb, fun hbz' => (Finset.mem_sdiff.mp (hP0_subL hb)).2 (Finset.mem_biUnion.mpr ⟨z', hz'Sm, hbz'⟩)⟩
        exact hP0_ge2.trans (Finset.card_le_card hsub')
      exact k3_no_hitA_and_twoL ht5 hIind hm3 hle huI (Finset.mem_filter.mp hz'Sm).2.1
        (Finset.mem_filter.mp hz'Sm).2.2 ⟨a, Finset.mem_inter.mpr ⟨haMu, haz'⟩⟩ hdiff2
    · apply hnotB
      refine ⟨huI, fun a ha => Finset.mem_sdiff.mpr ⟨hMsub u ha, fun haA => hhitA ⟨a, Finset.mem_inter.mpr ⟨ha, haA⟩⟩⟩,
        hP0_ge2.trans (Finset.card_le_card hsub)⟩
  -- Helper: `¬G.Adj` between any `u ∈ M P[0]` and `z` if `u ∉ M z` (and vice versa).
  have hnot_mem_I_P : ∀ {u : α} {a : α}, a ∈ I → u ∉ I → a ∉ M u → ¬G.Adj u a :=
    fun haI _ haM hadj => haM (mem_indepNbhd.mpr ⟨haI, hadj⟩)
  -- Branch on `P.length`: `≥ 6`, `2`, `3`, `4`, `5`!
  by_cases hlen6 : 6 ≤ P.length
  · exact no_P6_of_tree_le_five ht5 (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega))
      (hStep 3 (by omega)) (hStep 4 (by omega))
      (hNoChord 0 2 (by omega) (by omega) (by omega)) (hNoChord 0 3 (by omega) (by omega) (by omega))
      (hNoChord 0 4 (by omega) (by omega) (by omega)) (hNoChord 0 5 (by omega) (by omega) (by omega))
      (hNoChord 1 3 (by omega) (by omega) (by omega)) (hNoChord 1 4 (by omega) (by omega) (by omega))
      (hNoChord 1 5 (by omega) (by omega) (by omega))
      (hNoChord 2 4 (by omega) (by omega) (by omega)) (hNoChord 2 5 (by omega) (by omega) (by omega))
      (hNoChord 3 5 (by omega) (by omega) (by omega))
      (hP_inj 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 3 (by omega) (by omega) (by omega))
      (hP_inj 0 4 (by omega) (by omega) (by omega)) (hP_inj 0 5 (by omega) (by omega) (by omega))
      (hP_inj 1 3 (by omega) (by omega) (by omega)) (hP_inj 1 4 (by omega) (by omega) (by omega))
      (hP_inj 1 5 (by omega) (by omega) (by omega))
      (hP_inj 2 4 (by omega) (by omega) (by omega)) (hP_inj 2 5 (by omega) (by omega) (by omega))
      (hP_inj 3 5 (by omega) (by omega) (by omega))
  · by_cases hlen2 : P.length = 2
    · -- `ℓ = 1`: `P[0] ~ P[1]`, `|M P[0] △ M P[1]| ≥ 2 + m ≥ 5 > 3`!
      have hadj : G.Adj P[0] P[P.length - 1] := by simpa [hlen2] using hStep 0 (by omega)
      have hsd := (indepNbhd_symmDiff_bounds ht5 hIind hP0_notI hPl_notI hP0_ne_Pl).1 hadj
      rw [Finset.sdiff_eq_self_of_disjoint hdisj0l, Finset.sdiff_eq_self_of_disjoint hdisj0l.symm] at hsd
      omega
    · by_cases hlen3 : P.length = 3
      · -- `ℓ = 2`: `P[0] - P[1] - P[2]`, `P[1] ∉ I`, `|M P[1]| ≤ m - 1`, build induced tree of size `≥ 6`!
        have hP2_eq : P[2] = P[P.length - 1] := by congr 1; omega
        have hP2_notI : P[2] ∉ I := hP2_eq ▸ hPl_notI
        have hP2_m : (M P[2]).card = m := hP2_eq ▸ hPl_m
        have hdisj02 : Disjoint (M P[0]) (M P[2]) := hP2_eq ▸ hdisj0l
        have hP1_notI : P[1] ∉ I := fun hI => Finset.disjoint_left.mp hdisj02
          (mem_indepNbhd.mpr ⟨hI, hStep 0 (by omega)⟩) (mem_indepNbhd.mpr ⟨hI, (hStep 1 (by omega)).symm⟩)
        have hP1_ltm : (M P[1]).card < m := by
          have h1 : (M P[1]).card ≤ m := hle P[1] hP1_notI
          by_contra hge
          have heq : (M P[1]).card = m := by omega
          exact hnoG 1 (by omega) (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1_notI, heq⟩)
        -- Build induced tree directly on `{P[2], P[1], P[0]} ∪ ((M P[0] ∪ M P[2]) \ M P[1])`!
        have hLy_eq : ((M P[0] ∪ M P[2]) \ M P[1]).card ≥ 3 := by
          have hU : (M P[0] ∪ M P[2]).card = (M P[0]).card + (M P[2]).card := Finset.card_union_of_disjoint hdisj02
          have hle_s := Finset.le_card_sdiff (M P[1]) (M P[0] ∪ M P[2])
          omega
        let p0 := P[0]'(by omega)
        let p1 := P[1]'(by omega)
        let p2 := P[2]'(by omega)
        have hp01 : G.Adj p0 p1 := hStep 0 (by omega)
        have hp12 : G.Adj p1 p2 := hStep 1 (by omega)
        have hnp02 : ¬G.Adj p0 p2 := hNoChord 0 2 (by omega) (by omega) (by omega)
        have hne10 : p1 ≠ p0 := hP_inj 1 0 (by omega) (by omega) (by omega)
        have hne21 : p2 ≠ p1 := hP_inj 2 1 (by omega) (by omega) (by omega)
        have hne20 : p2 ≠ p0 := hP_inj 2 0 (by omega) (by omega) (by omega)
        let Tbase : Finset α := {p2, p1, p0}
        have hTbase : (G.induce (Tbase : Set α)).IsTree := by
          have hT0 := isTree_induce_singleton G p0
          have hT1 := isTree_induce_insert_of_unique_adj hT0
            (by simp only [Finset.mem_singleton]; exact hne10)
            (Finset.mem_singleton_self p0) hp01.symm
            (fun b hb _ => Finset.mem_singleton.mp hb)
          exact isTree_induce_insert_of_unique_adj hT1
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hne21, hne20⟩)
            (Finset.mem_insert_self p1 _) hp12.symm (fun b hb h2b => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · rfl
              · exact (hnp02 h2b.symm).elim)
        -- Add leaves of `U := (M p0 ∪ M p2) \ M p1` one by one!
        let U : Finset α := (M p0 ∪ M p2) \ M p1
        have hadd : ∀ (V : Finset α), V ⊆ U → (G.induce ((Tbase ∪ V : Finset α) : Set α)).IsTree := by
          intro V; induction V using Finset.induction_on with
          | empty => intro _; rw [Finset.union_empty]; exact hTbase
          | @insert a s has ih =>
            intro hsub
            have haU : a ∈ U := hsub (Finset.mem_insert_self a s)
            have haI : a ∈ I := by
              rcases Finset.mem_union.mp (Finset.mem_sdiff.mp haU).1 with h1 | h2
              · exact hMsub p0 h1
              · exact hMsub p2 h2
            have ha_notT : a ∉ Tbase := by
              simp only [Tbase, Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl | rfl)
              · exact hP2_notI haI
              · exact hP1_notI haI
              · exact hP0_notI haI
            have ha_not_TV : a ∉ Tbase ∪ s := by simp only [Finset.mem_union, ha_notT, has, or_self, not_false_eq_true]
            have ha_not_p1 : ¬G.Adj a p1 := fun h => (Finset.mem_sdiff.mp haU).2 (mem_indepNbhd.mpr ⟨haI, h.symm⟩)
            have ha_not_s : ∀ b ∈ s, ¬G.Adj a b := fun b hb hadj => by
              have hbU : b ∈ U := hsub (Finset.mem_insert_of_mem hb)
              have hbI : b ∈ I := by
                rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hbU).1 with h1 | h2
                · exact hMsub p0 h1
                · exact hMsub p2 h2
              exact hIind haI hbI (fun h => has (h ▸ hb)) hadj
            have hTprev := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
            have heq_ins : Tbase ∪ insert a s = insert a (Tbase ∪ s) := Finset.union_insert a Tbase s
            rw [heq_ins]
            rcases Finset.mem_union.mp (Finset.mem_sdiff.mp haU).1 with ha0 | ha2
            · refine isTree_induce_insert_of_unique_adj hTprev ha_not_TV
                (Finset.mem_union_left s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p0))))
                (mem_indepNbhd.mp ha0).2.symm ?_
              intro b hb hab
              rcases Finset.mem_union.mp hb with hbT | hbs
              · simp only [Tbase, Finset.mem_insert, Finset.mem_singleton] at hbT
                rcases hbT with rfl | rfl | rfl
                · exact (Finset.disjoint_left.mp hdisj02 ha0 (mem_indepNbhd.mpr ⟨haI, hab.symm⟩)).elim
                · exact (ha_not_p1 hab).elim
                · rfl
              · exact (ha_not_s b hbs hab).elim
            · refine isTree_induce_insert_of_unique_adj hTprev ha_not_TV
                (Finset.mem_union_left s (Finset.mem_insert_self p2 _))
                (mem_indepNbhd.mp ha2).2.symm ?_
              intro b hb hab
              rcases Finset.mem_union.mp hb with hbT | hbs
              · simp only [Tbase, Finset.mem_insert, Finset.mem_singleton] at hbT
                rcases hbT with rfl | rfl | rfl
                · rfl
                · exact (ha_not_p1 hab).elim
                · exact (Finset.disjoint_left.mp hdisj02 (mem_indepNbhd.mpr ⟨haI, hab.symm⟩) ha2).elim
              · exact (ha_not_s b hbs hab).elim
        have hTfull := hadd U (Finset.Subset.refl U)
        have hdisjTU : Disjoint Tbase U := Finset.disjoint_left.mpr fun x hxT hxU => by
          have hxI : x ∈ I := by
            rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hxU).1 with h1 | h2
            · exact hMsub p0 h1
            · exact hMsub p2 h2
          simp only [Tbase, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl <;> contradiction
        have hTbase_card : Tbase.card = 3 := by
          simp only [Tbase, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
            Finset.mem_singleton, hne21, hne20, hne10, or_self, not_false_eq_true]
        have hUcard : 3 ≤ U.card := hLy_eq
        have hcard := card_le_largestInducedTreeSize hTfull
        rw [Finset.card_union_of_disjoint hdisjTU, hTbase_card] at hcard; omega
      · by_cases hlen4 : P.length = 4
        · have hP3_eq : P[3] = P[P.length - 1] := by congr 1; omega
          exact k3_no_disjoint_multiLeaf_len4 ht5 hIind hm3 hle hP0_notI (hP3_eq ▸ hPl_notI)
            hP0_ge2 (hP3_eq ▸ hPl_m) (hP3_eq ▸ hdisj0l)
            (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega))
            (hNoChord 0 2 (by omega) (by omega) (by omega)) (hNoChord 0 3 (by omega) (by omega) (by omega))
            (hNoChord 1 3 (by omega) (by omega) (by omega))
            (hP_inj 0 1 (by omega) (by omega) (by omega)) (hP_inj 0 2 (by omega) (by omega) (by omega))
            (hP_inj 0 3 (by omega) (by omega) (by omega)) (hP_inj 1 2 (by omega) (by omega) (by omega))
            (hP_inj 1 3 (by omega) (by omega) (by omega)) (hP_inj 2 3 (by omega) (by omega) (by omega))
            (fun hp1I => hnot_sub_M0 hp1I (hnoS 1 (by omega) (by omega)))
            (fun hp1I => by
              by_contra hge
              exact hnoG 1 (by omega) (by omega)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1I, le_antisymm (hle _ hp1I) (Nat.le_of_not_lt hge)⟩))
            (fun hp2I => by
              by_contra hge
              exact hnoG 2 (by omega) (by omega)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2I, le_antisymm (hle _ hp2I) (Nat.le_of_not_lt hge)⟩))
        · have hlen5 : P.length = 5 := by omega
          have hP4_eq : P[4] = P[P.length - 1] := by congr 1; omega
          have hno_b_p3 : ∀ b ∈ M P[0], ¬G.Adj b P[3] := fun b hb0 hbp3 => by
            have hQ : ([P[0], b, P[3], P[4]] : List α).IsChain G.Adj :=
              List.isChain_cons_cons.mpr ⟨(mem_indepNbhd.mp hb0).2,
                List.isChain_cons_cons.mpr ⟨hbp3,
                  List.isChain_cons_cons.mpr ⟨hStep 3 (by omega), List.isChain_singleton _⟩⟩⟩
            have hle_len := hminP [P[0], b, P[3], P[4]] (List.cons_ne_nil _ _) hQ hP0_bad (by simpa [hP4_eq] using hPl_good)
            simp at hle_len; omega
          have hno_a_p1 : ∀ a ∈ M P[4], ¬G.Adj P[1] a := fun a ha4 hp1a => by
            have hQ : ([P[0], P[1], a, P[4]] : List α).IsChain G.Adj :=
              List.isChain_cons_cons.mpr ⟨hStep 0 (by omega),
                List.isChain_cons_cons.mpr ⟨hp1a,
                  List.isChain_cons_cons.mpr ⟨(mem_indepNbhd.mp ha4).2.symm, List.isChain_singleton _⟩⟩⟩
            have hle_len := hminP [P[0], P[1], a, P[4]] (List.cons_ne_nil _ _) hQ hP0_bad (by simpa [hP4_eq] using hPl_good)
            simp at hle_len; omega
          exact k3_no_disjoint_multiLeaf_len5 ht5 hIind hm3 hP0_notI (hP4_eq ▸ hPl_notI)
            hP0_ge2 (hP4_eq ▸ hPl_m) (hP4_eq ▸ hdisj0l)
            (hStep 0 (by omega)) (hStep 1 (by omega)) (hStep 2 (by omega)) (hStep 3 (by omega))
            (hNoChord 0 2 (by omega) (by omega) (by omega)) (hNoChord 0 3 (by omega) (by omega) (by omega))
            (hNoChord 0 4 (by omega) (by omega) (by omega)) (hNoChord 1 3 (by omega) (by omega) (by omega))
            (hNoChord 1 4 (by omega) (by omega) (by omega)) (hNoChord 2 4 (by omega) (by omega) (by omega))
            (hP_inj 0 2 (by omega) (by omega) (by omega)) (hP_inj 0 3 (by omega) (by omega) (by omega))
            (hP_inj 0 4 (by omega) (by omega) (by omega)) (hP_inj 1 3 (by omega) (by omega) (by omega))
            (hP_inj 1 4 (by omega) (by omega) (by omega)) (hP_inj 2 4 (by omega) (by omega) (by omega))
            hno_b_p3 hno_a_p1
            (fun hp1I => hnot_sub_M0 hp1I (hnoS 1 (by omega) (by omega)))
            (fun hp3I => by
              by_contra hge
              exact hnoG 3 (by omega) (by omega)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3I, le_antisymm (hle _ hp3I) (Nat.le_of_not_lt hge)⟩))

end WOW199
