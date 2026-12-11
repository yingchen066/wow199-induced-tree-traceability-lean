/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.AlphaK3Context

/-!
# Subcase B2 Case B Complete Closure (`WOW199.AlphaK3CaseB`)

This file proves Theorems B2.0, B2.4, B2.5, and B2.6 of the Subcase B2 closure for
`α(G) ≤ κ(G) + 3`:
1. `b2_not_all_segments_cliques` (Theorem B2.0): No valid path `P₀` has all segments cliques.
2. `b2_nonHam_front_clique_cap` (Theorem B2.4): For a non-Hamiltonian front segment `T₀`
   (`|T₀| ≥ 3`), `A(T₀) = segHamHeads T₀ b₀` is a clique, forms an exact prefix of `T₀`, and
   has unique cut-neighbor `z^* ∈ T₀` inside `T₀`.
3. `b2_exists_caseA` (Theorems B2.5 & B2.6): Complete closure of Case B (`B1` + `B2`),
   yielding an explicit Case A witness `(P, hP, w)`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Section 1: Segment-Length, Component-Counting, & Rerouting Helpers -/

private lemma seg_len_ge_two_iff_subset_U (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {T : List α} (hT : T ∈ splitByX ctx.X_G P) :
    2 ≤ T.length ↔ ∀ u ∈ T, u ∈ ctx.U := by
  have hdich := (ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.2.2.2.2.1 T hT
  constructor
  · intro h2
    rcases hdich with ⟨hU, _⟩ | ⟨y, _, rfl⟩
    · exact hU
    · simp at h2
  · intro hU
    rcases hdich with ⟨_, h2⟩ | ⟨y, hy, rfl⟩
    · exact h2
    · exact ((ctx.mem_U.mp (hU y List.mem_cons_self)).2 (Finset.mem_erase.mp hy).2).elim

private lemma seg_not_clique_len_ge_three (ctx : B2Setup α) {T : List α}
    (hch : T.IsChain ctx.G.Adj) (hnc : ¬ ctx.G.IsClique (T.toFinset : Set α)) :
    3 ≤ T.length := by
  by_contra hlt; push Not at hlt
  apply hnc
  intro u hu v hv huv
  rw [Finset.mem_coe, List.mem_toFinset] at hu hv
  cases T with
  | nil => simp at hu
  | cons a t =>
    cases t with
    | nil =>
      rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv] at huv
      exact (huv rfl).elim
    | cons b s =>
      cases s with
      | nil =>
        have hab : ctx.G.Adj a b := (List.isChain_cons_cons.mp hch).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · exact hab
        · exact hab.symm
        · exact (huv rfl).elim
      | cons _ _ => simp at hlt; omega

private noncomputable def uSegIdx (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    Finset (Fin (ctx.k + 1)) :=
  Finset.univ.filter (fun i =>
    2 ≤ ((splitByX ctx.X_G P)[i.1]'(by rw [ctx.splitByX_length_eq hP]; exact i.2)).length)

private lemma uSegIdx_card (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (uSegIdx ctx hP).card = ctx.s := by
  have hlen : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hs : ((splitByX ctx.X_G P).filter (fun T => decide (2 ≤ T.length))).length = ctx.s :=
    (ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hs]
  have hcount : ∀ (L : List (List α)) (n : ℕ) (hn : L.length = n),
      (Finset.univ.filter (fun i : Fin n => 2 ≤ (L[i.1]'(hn.symm ▸ i.2)).length)).card =
      (L.filter (fun T => decide (2 ≤ T.length))).length := by
    intro L
    induction L with
    | nil =>
      intro n hn; subst hn; simp
    | cons a t ih =>
      intro n hn
      have hn' : n = t.length + 1 := hn.symm
      subst hn'
      rw [List.filter_cons]
      have hcard : (Finset.univ.filter (fun i : Fin (t.length + 1) =>
          2 ≤ ((a :: t)[i.1]'i.2).length)).card =
          (if 2 ≤ a.length then 1 else 0) +
          (Finset.univ.filter (fun j : Fin t.length => 2 ≤ (t[j.1]'j.2).length)).card := by
        rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map]
        have hfil : Finset.univ.filter (fun j : Fin t.length =>
            2 ≤ ((a :: t)[(Fin.succEmb t.length j).1]'(Fin.succEmb t.length j).2).length) =
            Finset.univ.filter (fun j : Fin t.length => 2 ≤ (t[j.1]'j.2).length) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        have hnotmem : (0 : Fin (t.length + 1)) ∉
            (Finset.univ.filter (fun j : Fin t.length => 2 ≤ (t[j.1]'j.2).length)).map
              (Fin.succEmb t.length) := by
          simp
        change (if 2 ≤ a.length then
            insert 0 ((Finset.univ.filter (fun j : Fin t.length =>
              2 ≤ ((a :: t)[(Fin.succEmb t.length j).1]'(Fin.succEmb t.length j).2).length)).map (Fin.succEmb t.length))
          else (Finset.univ.filter (fun j : Fin t.length =>
              2 ≤ ((a :: t)[(Fin.succEmb t.length j).1]'(Fin.succEmb t.length j).2).length)).map (Fin.succEmb t.length)).card = _
        rw [hfil]
        by_cases ha : 2 ≤ a.length
        · simp only [ha, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, Finset.card_map, add_comm]
        · simp only [ha, ↓reduceIte, Finset.card_map, zero_add]
      rw [hcard, ih t.length rfl]
      by_cases ha : 2 ≤ a.length <;> simp [ha, add_comm]
  exact hcount (splitByX ctx.X_G P) (ctx.k + 1) hlen

private lemma chain_same_comp (ctx : B2Setup α) {S : Finset α} {L : List α}
    (hch : L.IsChain ctx.G.Adj) (hLS : ∀ u ∈ L, u ∉ S)
    {u v : α} (hu : u ∈ L) (hv : v ∈ L) :
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u, hLS u hu⟩ =
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hLS v hv⟩ := by
  let H := ctx.G.induce ((S : Set α)ᶜ)
  have hhead : ∀ (M : List α) (hM : M ≠ []) (_hMch : M.IsChain ctx.G.Adj)
      (hMS : ∀ x ∈ M, x ∉ S) (x : α) (hx : x ∈ M),
        H.connectedComponentMk ⟨x, hMS x hx⟩ =
        H.connectedComponentMk ⟨M.head hM, hMS _ (List.head_mem hM)⟩ := by
    intro M
    induction M with
    | nil => intro hM; exact (hM rfl).elim
    | cons a t ih =>
      intro _ hMch hMS x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · rfl
      · have htne : t ≠ [] := List.ne_nil_of_mem hxt
        have ⟨hat, htch⟩ := isChain_cons_head_tail htne hMch
        have hstep : H.Adj ⟨a, hMS a List.mem_cons_self⟩
            ⟨t.head htne, hMS _ (List.mem_cons_of_mem a (List.head_mem htne))⟩ := hat
        have h1 := ih htne htch (fun y hy => hMS y (List.mem_cons_of_mem a hy)) x hxt
        exact h1.trans (SimpleGraph.ConnectedComponent.sound (Adj.reachable hstep)).symm
  have hLne : L ≠ [] := List.ne_nil_of_mem hu
  exact (hhead L hLne hch hLS u hu).trans (hhead L hLne hch hLS v hv).symm

/-- A segment `T` is closed in `G - X_G` (every neighbor outside `X_G` stays inside `T`). -/
private def IsClosedInU (ctx : B2Setup α) (T : List α) : Prop :=
  ∀ u ∈ T, ∀ w, ctx.G.Adj u w → w ∉ ctx.X_G → w ∈ T

private lemma closed_seg_props (ctx : B2Setup α) {T : List α} (hTne : T ≠ [])
    (hTch : T.IsChain ctx.G.Adj) (hTU : ∀ u ∈ T, u ∈ ctx.U)
    (hclosed : IsClosedInU ctx T) {z : α} (hzU : z ∈ ctx.U) (hzT : z ∉ T) :
    let S := insert z ctx.X_G
    let H := ctx.G.induce ((S : Set α)ᶜ)
    have hheadS : T.head hTne ∉ S := fun h => by
      rcases Finset.mem_insert.mp h with heq | hx
      · exact hzT (heq ▸ List.head_mem hTne)
      · exact (ctx.mem_U.mp (hTU _ (List.head_mem hTne))).1 hx
    let cT := H.connectedComponentMk ⟨T.head hTne, hheadS⟩
    cT ∈ ctx.uComps S ∧
    (∀ v (hvS : v ∉ S), H.connectedComponentMk ⟨v, hvS⟩ = cT ↔ v ∈ T) ∧
    ¬ adjComp ctx.G S z cT := by
  intro S H hheadS cT
  have hTS : ∀ u ∈ T, u ∉ S := fun u hu h => by
    rcases Finset.mem_insert.mp h with rfl | hx
    · exact hzT hu
    · exact (ctx.mem_U.mp (hTU u hu)).1 hx
  have hcTU : cT ∈ ctx.uComps S :=
    ctx.mk_mem_uComps (Finset.subset_insert z ctx.X_G) (hTU _ (List.head_mem hTne)) hheadS
  have hmem_iff : ∀ v (hvS : v ∉ S), H.connectedComponentMk ⟨v, hvS⟩ = cT ↔ v ∈ T := by
    intro v hvS
    constructor
    · intro hvc
      by_contra hvT
      have hne := ctx.comp_ne_of_closed (S := S) (A := T.toFinset)
        (fun a ha => hTS a (List.mem_toFinset.mp ha))
        (fun a ha w haw hwS => List.mem_toFinset.mpr
          (hclosed a (List.mem_toFinset.mp ha) w haw (fun hwX => hwS (Finset.mem_insert_of_mem hwX))))
        (List.mem_toFinset.mpr (List.head_mem hTne)) hvS (fun h => hvT (List.mem_toFinset.mp h))
      exact hne hvc.symm
    · intro hvT
      exact chain_same_comp ctx hTch hTS hvT (List.head_mem hTne)
  have hnotz : ¬ adjComp ctx.G S z cT := by
    rintro ⟨⟨v, hvS⟩, hvc, hzv⟩
    have hvT : v ∈ T := (hmem_iff v hvS).mp hvc
    have hzX : z ∉ ctx.X_G := (ctx.mem_U.mp hzU).1
    exact hzT (hclosed v hvT z hzv.symm hzX)
  exact ⟨hcTU, hmem_iff, hnotz⟩

/-- **Cut Kill on `S = X_G`**: If at most 2 `U`-segments of a valid path `P` fail to be closed
in `G - X_G`, then `c_cl(H_U) + 2 c_nc(H_U) ≥ s`, contradicting `comp_cut_X_bound`. -/
private lemma at_most_two_nonclosed_contradiction (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {Bad : Finset (Fin (ctx.k + 1))} (hBad_card : Bad.card ≤ 2)
    (hclosed : ∀ i : Fin (ctx.k + 1),
      2 ≤ ((splitByX ctx.X_G P)[i.1]'(by rw [ctx.splitByX_length_eq hP]; exact i.2)).length →
      i ∉ Bad →
      IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by rw [ctx.splitByX_length_eq hP]; exact i.2))) :
    False := by
  classical
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  let H := ctx.G.induce ((ctx.X_G : Set α)ᶜ)
  let U_idx := uSegIdx ctx hP
  have hU_card : U_idx.card = ctx.s := uSegIdx_card ctx hP
  have hnotX : ∀ (i : Fin (ctx.k + 1)), ∀ u ∈ (splitByX ctx.X_G P)[i.1]'(by omega), u ∉ ctx.X_G :=
    fun i u hu => ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) u hu).1
  let compOf : Fin (ctx.k + 1) → H.ConnectedComponent := fun i =>
    H.connectedComponentMk
      ⟨((splitByX ctx.X_G P)[i.1]'(by omega)).head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)),
       hnotX i _ (List.head_mem _)⟩
  have hcomp_mem : ∀ i ∈ U_idx, compOf i ∈ ctx.uComps ctx.X_G := by
    intro i hi
    have h2 : 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length := (Finset.mem_filter.mp hi).2
    have hU := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp h2
    exact ctx.mk_mem_uComps Finset.Subset.rfl (hU _ (List.head_mem _)) (hnotX i _ (List.head_mem _))
  have hfib_sum : ∑ c ∈ ctx.uComps ctx.X_G, (U_idx.filter (fun i => compOf i = c)).card = ctx.s := by
    rw [← hU_card]
    exact (Finset.card_eq_sum_card_fiberwise (f := compOf) (s := U_idx) (t := ctx.uComps ctx.X_G)
      hcomp_mem).symm
  have hwt_sum : ∑ c ∈ ctx.uComps ctx.X_G, (if ctx.isCliqueComp ctx.X_G c then 1 else 2) =
      (ctx.uCliqueComps ctx.X_G).card + 2 * (ctx.uNonCliqueComps ctx.X_G).card := by
    have h1 : ∑ c ∈ ctx.uComps ctx.X_G, (if ctx.isCliqueComp ctx.X_G c then 1 else 2) =
        ∑ c ∈ ctx.uComps ctx.X_G, (1 + if ¬ ctx.isCliqueComp ctx.X_G c then 1 else 0) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : ctx.isCliqueComp ctx.X_G c <;> simp [hc]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    change (ctx.uComps ctx.X_G).card + (ctx.uNonCliqueComps ctx.X_G).card = _
    have hsplit := ctx.uComps_card_split ctx.X_G
    omega
  have hle_wt : ∀ c ∈ ctx.uComps ctx.X_G,
      (U_idx.filter (fun i => compOf i = c)).card ≤ if ctx.isCliqueComp ctx.X_G c then 1 else 2 := by
    intro c _
    set F := U_idx.filter (fun i => compOf i = c)
    by_cases hF1 : F.card ≤ 1
    · by_cases hcl : ctx.isCliqueComp ctx.X_G c <;> simp [hcl] <;> omega
    · push Not at hF1
      have hFsub : F ⊆ Bad := by
        intro i hi
        by_contra hiBad
        have ⟨hiU, hic⟩ := Finset.mem_filter.mp hi
        have h2 : 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length := (Finset.mem_filter.mp hiU).2
        have hcl_i := hclosed i h2 hiBad
        obtain ⟨j, hjF, hji⟩ := Finset.exists_mem_ne hF1 i
        have ⟨_, hjc⟩ := Finset.mem_filter.mp hjF
        have hi_ne : (splitByX ctx.X_G P)[i.1]'(by omega) ≠ [] :=
          ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
        have hj_ne : (splitByX ctx.X_G P)[j.1]'(by omega) ≠ [] :=
          ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
        have hne_c := ctx.comp_ne_of_closed (S := ctx.X_G)
          (A := ((splitByX ctx.X_G P)[i.1]'(by omega)).toFinset)
          (fun a ha => hnotX i a (List.mem_toFinset.mp ha))
          (fun a ha w haw hwX => List.mem_toFinset.mpr (hcl_i a (List.mem_toFinset.mp ha) w haw hwX))
          (a := ((splitByX ctx.X_G P)[i.1]'(by omega)).head hi_ne)
          (b := ((splitByX ctx.X_G P)[j.1]'(by omega)).head hj_ne)
          (List.mem_toFinset.mpr (List.head_mem hi_ne))
          (hnotX j _ (List.head_mem hj_ne))
          (fun hmem => ctx.splitByX_seg_disjoint hP j.1 (by omega) i.1 (by omega)
            (fun h => hji (Fin.ext h)) _ (List.head_mem hj_ne) (List.mem_toFinset.mp hmem))
        exact hne_c (hic.trans hjc.symm)
      have hF2 : F.card ≤ 2 := (Finset.card_le_card hFsub).trans hBad_card
      obtain ⟨i, hiF, j, hjF, hij⟩ := Finset.one_lt_card.mp hF1
      have hic : compOf i = c := (Finset.mem_filter.mp hiF).2
      have hjc : compOf j = c := (Finset.mem_filter.mp hjF).2
      let bi := ((splitByX ctx.X_G P)[i.1]'(by omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
      let bj := ((splitByX ctx.X_G P)[j.1]'(by omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
      have hbi_c : H.connectedComponentMk ⟨bi, hnotX i bi (List.getLast_mem _)⟩ = c :=
        (chain_same_comp ctx (ctx.splitByX_seg_isChain hP _ (List.getElem_mem _))
          (hnotX i) (List.getLast_mem _) (List.head_mem _)).trans hic
      have hbj_c : H.connectedComponentMk ⟨bj, hnotX j bj (List.getLast_mem _)⟩ = c :=
        (chain_same_comp ctx (ctx.splitByX_seg_isChain hP _ (List.getElem_mem _))
          (hnotX j) (List.getLast_mem _) (List.head_mem _)).trans hjc
      have hbibj_ne : bi ≠ bj := fun heq => by
        have hmem_j : bi ∈ (splitByX ctx.X_G P)[j.1]'(by omega) := heq ▸ List.getLast_mem _
        exact ctx.splitByX_seg_disjoint hP i.1 (by omega) j.1 (by omega)
          (fun h => hij (Fin.ext h)) bi (List.getLast_mem _) hmem_j
      have hbibj_nadj : ¬ ctx.G.Adj bi bj :=
        (ctx.I_R_not_adj hP).2 i.1 (by omega) j.1 (by omega)
      have hnc : ¬ ctx.isCliqueComp ctx.X_G c :=
        ctx.not_isCliqueComp_of_nonadj (hnotX i bi (List.getLast_mem _))
          (hnotX j bj (List.getLast_mem _)) hbi_c hbj_c hbibj_ne hbibj_nadj
      simp only [hnc, ite_false]; exact hF2
  have hsum_le : ctx.s ≤ (ctx.uCliqueComps ctx.X_G).card + 2 * (ctx.uNonCliqueComps ctx.X_G).card := by
    rw [← hfib_sum, ← hwt_sum]
    exact Finset.sum_le_sum hle_wt
  have hbd := ctx.comp_cut_X_bound
  have ⟨hs4, _⟩ := ctx.s_bounds
  omega

/-- **Cut Kill on `S = insert z X_G`**: If `G - (X_G ∪ {z})` has at least `s - 3` components in
`Closed` avoiding `z`, plus a distinct component `cA`, plus a distinct non-clique component `cNC`,
then `double_count_kill_cut` is violated. -/
private lemma kill_cut_closed_plus_A_plus_nc (ctx : B2Setup α) {z : α} (hzU : z ∈ ctx.U)
    {Closed : Finset (ctx.G.induce (((insert z ctx.X_G : Finset α) : Set α)ᶜ)).ConnectedComponent}
    (hClosed_sub : Closed ⊆ ctx.uComps (insert z ctx.X_G))
    (hClosed_card : ctx.s - 3 ≤ Closed.card)
    (hClosed_noz : ∀ c ∈ Closed, ¬ adjComp ctx.G (insert z ctx.X_G) z c)
    {cA cNC : (ctx.G.induce (((insert z ctx.X_G : Finset α) : Set α)ᶜ)).ConnectedComponent}
    (hcA_mem : cA ∈ ctx.uComps (insert z ctx.X_G)) (hcA_not : cA ∉ Closed)
    (hcNC_mem : cNC ∈ ctx.uNonCliqueComps (insert z ctx.X_G)) (hcNC_not : cNC ∉ Closed)
    (hANC_ne : cA ≠ cNC) : False := by
  classical
  have ⟨h1, h2, _⟩ := ctx.double_count_kill_cut hzU
  have hsplit := ctx.uComps_card_split (insert z ctx.X_G)
  have ⟨hs4, _⟩ := ctx.s_bounds
  have hk4 := ctx.hk4
  let Known := insert cA (insert cNC Closed)
  have hKnown_sub : Known ⊆ ctx.uComps (insert z ctx.X_G) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hcA_mem
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · exact (Finset.mem_filter.mp hcNC_mem).1
      · exact hClosed_sub hc''
  have hKnown_card : Known.card = Closed.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hANC_ne, hcA_not]),
      Finset.card_insert_of_notMem hcNC_not]
  have hU_ge : Known.card ≤ (ctx.uComps (insert z ctx.X_G)).card := Finset.card_le_card hKnown_sub
  have hNC_ge : 1 ≤ (ctx.uNonCliqueComps (insert z ctx.X_G)).card := Finset.card_pos.mpr ⟨cNC, hcNC_mem⟩
  have hU_eq : (ctx.uComps (insert z ctx.X_G)).card = Known.card := by omega
  have hKnown_eq : ctx.uComps (insert z ctx.X_G) = Known :=
    (Finset.eq_of_subset_of_card_le hKnown_sub (le_of_eq hU_eq)).symm
  have hwt_eq : (ctx.uCliqueComps (insert z ctx.X_G)).card +
      2 * (ctx.uNonCliqueComps (insert z ctx.X_G)).card = ctx.s := by omega
  have hzk : ctx.k ≤ ((ctx.uComps (insert z ctx.X_G)).filter
      (fun c => adjComp ctx.G (insert z ctx.X_G) z c)).card := (h2 hwt_eq).2
  have hsub2 : (ctx.uComps (insert z ctx.X_G)).filter
      (fun c => adjComp ctx.G (insert z ctx.X_G) z c) ⊆ {cA, cNC} := by
    intro c hc
    have ⟨hcU, hcz⟩ := Finset.mem_filter.mp hc
    rw [hKnown_eq] at hcU
    rcases Finset.mem_insert.mp hcU with rfl | hc'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact (hClosed_noz c hc'' hcz).elim
  have hle2 : ((ctx.uComps (insert z ctx.X_G)).filter
      (fun c => adjComp ctx.G (insert z ctx.X_G) z c)).card ≤ 2 :=
    (Finset.card_le_card hsub2).trans Finset.card_le_two
  omega

private lemma segHamHeads_congr (ctx : B2Setup α) {T₁ T₂ : List α} {b : α}
    (hmem : ∀ v, v ∈ T₁ ↔ v ∈ T₂) :
    ctx.segHamHeads T₁ b = ctx.segHamHeads T₂ b := by
  ext u
  simp only [ctx.mem_segHamHeads, hmem]

private lemma clique_mem_segHamHeads (ctx : B2Setup α) {T : List α}
    (hcl : ctx.G.IsClique (T.toFinset : Set α)) {u b : α}
    (hu : u ∈ T) (hb : b ∈ T) (hub : u ≠ b) :
    u ∈ ctx.segHamHeads T b := by
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := clique_chain_between_bj
    (S := T.toFinset) (fun x hx y hy hxy => hcl (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hb) hub
  exact ctx.mem_segHamHeads.mpr ⟨hu, hub, H, hHne, hHnd, hHch,
    fun v => by simpa only [List.mem_toFinset] using hHmem v, hHh, hHl⟩

private lemma front_set_misses_le_one_X (ctx : B2Setup α) {A : Finset α}
    (hAne : A.Nonempty) (hAU : A ⊆ ctx.U) {b : α}
    (hN : ∀ u ∈ A, ∀ w, ctx.G.Adj u w → w ∈ A ∨ w = b ∨ w ∈ ctx.X_G) :
    open scoped Classical in
    (ctx.X_G.filter (fun x => ∀ u ∈ A, ¬ ctx.G.Adj u x)).card ≤ 1 := by
  classical
  have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
  have hsub : Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u v) ⊆
      insert b (ctx.X_G.filter (fun x => ∃ u ∈ A, ctx.G.Adj u x)) := by
    intro v hv
    obtain ⟨hvA, u, huA, huv⟩ := (Finset.mem_filter.mp hv).2
    rcases hN u huA v huv with hvA' | rfl | hvX
    · exact (hvA hvA').elim
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hvX, u, huA, huv⟩)
  have hle : (Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u v)).card ≤
      (ctx.X_G.filter (fun x => ∃ u ∈ A, ctx.G.Adj u x)).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hpart := Finset.card_filter_add_card_filter_not (s := ctx.X_G) (fun x => ∃ u ∈ A, ctx.G.Adj u x)
  rw [ctx.hXcard] at hpart
  have hnot_eq : ctx.X_G.filter (fun x => ∀ u ∈ A, ¬ ctx.G.Adj u x) =
      ctx.X_G.filter (fun x => ¬ ∃ u ∈ A, ctx.G.Adj u x) := by
    ext x; simp
  rw [hnot_eq]; omega

private lemma exists_missed_sep_idx (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {A : Finset α} (hAne : A.Nonempty) (hAU : A ⊆ ctx.U) {b : α}
    (hN : ∀ u ∈ A, ∀ w, ctx.G.Adj u w → w ∈ A ∨ w = b ∨ w ∈ ctx.X_G) :
    (∀ m (hm : m < ctx.k), ∃ u ∈ A, ctx.G.Adj u
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hP]; exact hm))) ∨
    (∃ q, ∃ hq : q < ctx.k,
      (∀ u ∈ A, ¬ ctx.G.Adj u
        ((P.filter (fun u => decide (u ∈ ctx.X_G)))[q]'(by rw [ctx.filter_X_length_eq hP]; exact hq))) ∧
      ∀ m (hm : m < ctx.k), m ≠ q →
        ∃ u ∈ A, ctx.G.Adj u
          ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hP]; exact hm))) := by
  classical
  have hxs_len := ctx.filter_X_length_eq hP
  have hxs_nd := ctx.filter_X_nodup hP
  by_cases hall : ∀ m (hm : m < ctx.k), ∃ u ∈ A, ctx.G.Adj u
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨q, hq, hqno⟩ := hall
    refine ⟨q, hq, hqno, ?_⟩
    intro m hm hmq
    by_contra hmno; push Not at hmno
    have hmiss := front_set_misses_le_one_X ctx hAne hAU hN
    have hqM : (P.filter (fun u => decide (u ∈ ctx.X_G)))[q]'(by omega) ∈
        ctx.X_G.filter (fun x => ∀ u ∈ A, ¬ ctx.G.Adj u x) :=
      Finset.mem_filter.mpr ⟨(ctx.mem_filter_X hP _).mp (List.getElem_mem _), hqno⟩
    have hmM : (P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega) ∈
        ctx.X_G.filter (fun x => ∀ u ∈ A, ¬ ctx.G.Adj u x) :=
      Finset.mem_filter.mpr ⟨(ctx.mem_filter_X hP _).mp (List.getElem_mem _), hmno⟩
    have hne : (P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega) ≠
        (P.filter (fun u => decide (u ∈ ctx.X_G)))[q]'(by omega) := fun heq => by
      have hfin : (⟨m, by omega⟩ : Fin (P.filter (fun u => decide (u ∈ ctx.X_G))).length) =
          ⟨q, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hxs_nd heq
      exact hmq (congrArg Fin.val hfin)
    have h2 : 2 ≤ (ctx.X_G.filter (fun x => ∀ u ∈ A, ¬ ctx.G.Adj u x)).card :=
      Finset.one_lt_card.mpr ⟨_, hmM, _, hqM, hne⟩
    omega

/-- Invariant on valid paths preserved by `reverse`, `reorder_front`, and `rotate_at_x`,
giving clean existential wrappers without unfolding `interleave`. -/
private structure PathInv (ctx : B2Setup α) where
  P : List α → Prop
  rev : ∀ Q, ctx.IsValidPath Q → P Q → P Q.reverse
  reord : ∀ Q (hQ : ctx.IsValidPath Q) (H : List α) (hH : H ≠ []),
    H.Nodup → H.IsChain ctx.G.Adj →
    (∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)) →
    H.getLast hH = ((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)) →
    P Q → P (interleave ((splitByX ctx.X_G Q).set 0 H) (Q.filter (fun u => decide (u ∈ ctx.X_G))))
  rot : ∀ Q (hQ : ctx.IsValidPath Q) (j : ℕ) (hj : j < ctx.k),
    ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
      (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)))
      ((Q.filter (fun u => decide (u ∈ ctx.X_G)))[j]'(by rw [ctx.filter_X_length_eq hQ]; exact hj)) →
    P Q →
    P (interleave (((splitByX ctx.X_G Q).take (j + 1)).reverse.map List.reverse ++
        (splitByX ctx.X_G Q).drop (j + 1))
      (((Q.filter (fun u => decide (u ∈ ctx.X_G))).take j).reverse ++
        (Q.filter (fun u => decide (u ∈ ctx.X_G)))[j]'(by rw [ctx.filter_X_length_eq hQ]; exact hj) ::
        (Q.filter (fun u => decide (u ∈ ctx.X_G))).drop (j + 1)))

private lemma reorder_front_inv (ctx : B2Setup α) (I : PathInv ctx)
    {Q : List α} (hQ : ctx.IsValidPath Q) (hIQ : I.P Q)
    {H : List α} (hH : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega))
    (hHl : H.getLast hH = ((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) :
    ∃ Q' : List α, ctx.IsValidPath Q' ∧ I.P Q' ∧
      splitByX ctx.X_G Q' = (splitByX ctx.X_G Q).set 0 H ∧
      Q'.filter (fun u => decide (u ∈ ctx.X_G)) = Q.filter (fun u => decide (u ∈ ctx.X_G)) := by
  obtain ⟨hQ', hsp', hxs'⟩ := ctx.reorder_front hQ hH hHnd hHch hHmem hHl
  exact ⟨_, hQ', I.reord Q hQ H hH hHnd hHch hHmem hHl hIQ, hsp', hxs'⟩

private lemma rotate_at_x_inv (ctx : B2Setup α) (I : PathInv ctx)
    {Q : List α} (hQ : ctx.IsValidPath Q) (hIQ : I.P Q)
    {j : ℕ} (hj : j < ctx.k)
    (hadj : ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
      (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)))
      ((Q.filter (fun u => decide (u ∈ ctx.X_G)))[j]'(by rw [ctx.filter_X_length_eq hQ]; exact hj))) :
    ∃ (Q' : List α) (hQ' : ctx.IsValidPath Q'), I.P Q' ∧
      (∀ m (hm : m ≤ j),
        (splitByX ctx.X_G Q')[m]'(by rw [ctx.splitByX_length_eq hQ']; omega) =
        ((splitByX ctx.X_G Q)[j - m]'(by rw [ctx.splitByX_length_eq hQ]; omega)).reverse) ∧
      (∀ m, j < m → ∀ (hm : m ≤ ctx.k),
        (splitByX ctx.X_G Q')[m]'(by rw [ctx.splitByX_length_eq hQ']; omega) =
        (splitByX ctx.X_G Q)[m]'(by rw [ctx.splitByX_length_eq hQ]; omega)) ∧
      (∀ m (hm : m < j),
        (Q'.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hQ']; omega) =
        (Q.filter (fun u => decide (u ∈ ctx.X_G)))[j - 1 - m]'(by rw [ctx.filter_X_length_eq hQ]; omega)) ∧
      (∀ m, j ≤ m → ∀ (hm : m < ctx.k),
        (Q'.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hQ']; omega) =
        (Q.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hQ]; omega)) := by
  obtain ⟨hQ', hsp', hxs', hTs_le, hTs_gt, hxs_lt, hxs_ge⟩ := ctx.rotate_at_x hQ hj hadj
  refine ⟨_, hQ', I.rot Q hQ j hj hadj hIQ, ?_, ?_, ?_, ?_⟩
  · intro m hm; simp only [hsp']; exact hTs_le m hm
  · intro m hm1 hm2; simp only [hsp']; exact hTs_gt m hm1 hm2
  · intro m hm; simp only [hxs']; exact hxs_lt m hm
  · intro m hm1 hm2; simp only [hxs']; exact hxs_ge m hm1 hm2

/-- Unified rotation putting `Ts[i].reverse` (`1 ≤ i ≤ k`) at index `0` (`rotate_at_x i` after
front-reordering if `i < k`, or `P.reverse` if `i = k`). -/
private lemma front_reach_rev (ctx : B2Setup α) (I : PathInv ctx)
    {P : List α} (hP : ctx.IsValidPath P) (hIP : I.P P)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ ctx.k)
    (hreach : ∀ hi : i < ctx.k,
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧
        (∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∧
        H.getLast hH = ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∧
        ctx.G.Adj (H.head hH)
          ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by rw [ctx.filter_X_length_eq hP]; exact hi))) :
    ∃ (P' : List α) (hP' : ctx.IsValidPath P'), I.P P' ∧
      (∀ m (hm : m < i),
        (splitByX ctx.X_G P')[m]'(by rw [ctx.splitByX_length_eq hP']; omega) =
        ((splitByX ctx.X_G P)[i - m]'(by rw [ctx.splitByX_length_eq hP]; omega)).reverse) ∧
      (∀ v, v ∈ (splitByX ctx.X_G P')[i]'(by rw [ctx.splitByX_length_eq hP']; omega) ↔
        v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∧
      (∀ m, i < m → ∀ (hm : m ≤ ctx.k),
        (splitByX ctx.X_G P')[m]'(by rw [ctx.splitByX_length_eq hP']; omega) =
        (splitByX ctx.X_G P)[m]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∧
      (∀ m (hm : m < i),
        (P'.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hP']; omega) =
        (P.filter (fun u => decide (u ∈ ctx.X_G)))[i - 1 - m]'(by rw [ctx.filter_X_length_eq hP]; omega)) ∧
      (∀ m, i ≤ m → ∀ (hm : m < ctx.k),
        (P'.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hP']; omega) =
        (P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by rw [ctx.filter_X_length_eq hP]; omega)) := by
  have hTs_len := ctx.splitByX_length_eq hP
  have hxs_len := ctx.filter_X_length_eq hP
  by_cases hik_eq : i = ctx.k
  · subst hik_eq
    have hPrev := ctx.reverse_valid hP
    have ⟨hsp_rev, hxs_rev⟩ := ctx.splitByX_reverse hP
    refine ⟨P.reverse, hPrev, I.rev P hP hIP, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      simp only [hsp_rev, List.getElem_map, List.getElem_reverse]
      congr 2; omega
    · intro v
      have hidx : (splitByX ctx.X_G P.reverse)[ctx.k]'(by rw [ctx.splitByX_length_eq hPrev]; omega) =
          ((splitByX ctx.X_G P)[0]'(by omega)).reverse := by
        simp only [hsp_rev, List.getElem_map, List.getElem_reverse]; congr 2; omega
      rw [hidx, List.mem_reverse]
    · intro m hm1 hm2; omega
    · intro m hm
      simp only [hxs_rev, List.getElem_reverse]
      congr 1; omega
    · intro m hm1 hm2; omega
  · have hilt : i < ctx.k := by omega
    obtain ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHadj⟩ := hreach hilt
    obtain ⟨P1, hP1, hIP1, hsp1, hxs1⟩ := reorder_front_inv ctx I hP hIP hHne hHnd hHch hHmem hHl
    have h01 : (splitByX ctx.X_G P1)[0]'(by rw [ctx.splitByX_length_eq hP1]; omega) = H := by
      simp only [hsp1, List.getElem_set_self]
    have hadj1 : ctx.G.Adj
        (((splitByX ctx.X_G P1)[0]'(by rw [ctx.splitByX_length_eq hP1]; omega)).head
          (ctx.splitByX_seg_ne_nil hP1 _ (List.getElem_mem _)))
        ((P1.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by rw [ctx.filter_X_length_eq hP1]; exact hilt)) := by
      have hx : (P1.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by rw [ctx.filter_X_length_eq hP1]; exact hilt) =
          (P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by omega) := by
        simp only [hxs1]
      simpa only [h01, hx] using hHadj
    obtain ⟨P2, hP2, hIP2, hTs2_le, hTs2_gt, hxs2_lt, hxs2_ge⟩ :=
      rotate_at_x_inv ctx I hP1 hIP1 hilt hadj1
    refine ⟨P2, hP2, hIP2, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rw [hTs2_le m (by omega)]
      simp only [hsp1, List.getElem_set_ne (by omega : 0 ≠ i - m)]
    · intro v
      have h1 := hTs2_le i le_rfl
      simp only [Nat.sub_self, h01] at h1
      rw [h1, List.mem_reverse]
      exact hHmem v
    · intro m hm1 hm2
      rw [hTs2_gt m hm1 hm2]
      simp only [hsp1, List.getElem_set_ne (by omega : 0 ≠ m)]
    · intro m hm
      rw [hxs2_lt m hm]; simp only [hxs1]
    · intro m hm1 hm2
      rw [hxs2_ge m hm1 hm2]; simp only [hxs1]

/-- Helper: reorder front of `Q` to `H` (matching `b₀`, head adjacent to `xs[0]`) and rotate at `0`,
putting `H.reverse` (head `b₀`) at index `0`. -/
private lemma reord_front_rot0_inv (ctx : B2Setup α) (I : PathInv ctx)
    {Q : List α} (hQ : ctx.IsValidPath Q) (hIQ : I.P Q)
    {H : List α} (hH : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega))
    (hHl : H.getLast hH = ((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)))
    (hadj0 : ctx.G.Adj (H.head hH)
      ((Q.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hQ]; have := ctx.hk4; omega))) :
    ∃ (Q' : List α) (hQ' : ctx.IsValidPath Q'), I.P Q' ∧
      (splitByX ctx.X_G Q')[0]'(by rw [ctx.splitByX_length_eq hQ']; omega) = H.reverse := by
  have hk4 := ctx.hk4
  obtain ⟨Q1, hQ1, hIQ1, hsp1, hxs1⟩ := reorder_front_inv ctx I hQ hIQ hH hHnd hHch hHmem hHl
  have h01 : (splitByX ctx.X_G Q1)[0]'(by rw [ctx.splitByX_length_eq hQ1]; omega) = H := by
    simp only [hsp1, List.getElem_set_self]
  have hadj1 : ctx.G.Adj
      (((splitByX ctx.X_G Q1)[0]'(by rw [ctx.splitByX_length_eq hQ1]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ1 _ (List.getElem_mem _)))
      ((Q1.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hQ1]; omega)) := by
    have hx : (Q1.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hQ1]; omega) =
        (Q.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hQ]; omega) := by
      simp only [hxs1]
    simpa only [h01, hx] using hadj0
  obtain ⟨Q2, hQ2, hIQ2, hTs2_le, _, _, _⟩ := rotate_at_x_inv ctx I hQ1 hIQ1 (j := 0) (by omega) hadj1
  refine ⟨Q2, hQ2, hIQ2, ?_⟩
  have h := hTs2_le 0 le_rfl
  simpa only [Nat.sub_zero, h01] using h

/-! ### Section 2: Abstract `B-CLOSE` & Theorem B2.0 (`All-Cliques ⇒ False`) -/

/-- **Theorem `B-CLOSE` (Abstract)**: Under any `PathInv` where `U`-front heads are isolated
(`N(head) ⊆ T₀ ∪ X_G`), at most ONE front-reachable clique segment `T_i ⊆ U` (`1 ≤ i ≤ k`) can
fail to be closed in `G - X_G`. -/
private lemma b_close_at_most_one (ctx : B2Setup α) (I : PathInv ctx)
    (hiso : ∀ Q (hQ : ctx.IsValidPath Q), I.P Q →
      (∀ u ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega), u ∈ ctx.U) →
      ∀ w, ctx.G.Adj
        (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
          (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) w →
      w ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega) ∨ w ∈ ctx.X_G)
    {P : List α} (hP : ctx.IsValidPath P) (hIP : I.P P)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ ctx.k)
    (hi_len : 2 ≤ ((splitByX ctx.X_G P)[i]'(by rw [ctx.splitByX_length_eq hP]; omega)).length)
    (hj_len : 2 ≤ ((splitByX ctx.X_G P)[j]'(by rw [ctx.splitByX_length_eq hP]; omega)).length)
    (hi_cl : ctx.G.IsClique (((splitByX ctx.X_G P)[i]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    (hj_cl : ctx.G.IsClique (((splitByX ctx.X_G P)[j]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    (hreach_i : ∀ hi : i < ctx.k,
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧
        (∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∧
        H.getLast hH = ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∧
        ctx.G.Adj (H.head hH)
          ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by rw [ctx.filter_X_length_eq hP]; exact hi)))
    (hreach_j : ∀ hj : j < ctx.k,
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧
        (∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∧
        H.getLast hH = ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∧
        ctx.G.Adj (H.head hH)
          ((P.filter (fun u => decide (u ∈ ctx.X_G)))[j]'(by rw [ctx.filter_X_length_eq hP]; exact hj))) :
    IsClosedInU ctx ((splitByX ctx.X_G P)[i]'(by rw [ctx.splitByX_length_eq hP]; omega)) ∨
    IsClosedInU ctx ((splitByX ctx.X_G P)[j]'(by rw [ctx.splitByX_length_eq hP]; omega)) := by
  by_contra hboth; push Not at hboth
  obtain ⟨hni, hnj⟩ := hboth
  have hTs_len := ctx.splitByX_length_eq hP
  have hxs_len := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  let Ti := (splitByX ctx.X_G P)[i]'(by omega)
  let Tj := (splitByX ctx.X_G P)[j]'(by omega)
  have hTi_ne : Ti ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  have hTj_ne : Tj ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  have hTi_U : ∀ u ∈ Ti, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hi_len
  have hTj_U : ∀ u ∈ Tj, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hj_len
  let ai := Ti.head hTi_ne
  let aj := Tj.head hTj_ne
  -- Step 1: Reach `Ti.reverse` at front to deduce `ai` has an external neighbor.
  obtain ⟨Pi, hPi, hIPi, hPi_le, _, _, _, _⟩ := front_reach_rev ctx I hP hIP hi1 (by omega) hreach_i
  have hPi0 : (splitByX ctx.X_G Pi)[0]'(by rw [ctx.splitByX_length_eq hPi]; omega) = Ti.reverse := by
    simpa only [Nat.sub_zero] using hPi_le 0 (by omega)
  have hai_ext : ∃ w, ctx.G.Adj ai w ∧ w ∉ Ti ∧ w ∉ ctx.X_G := by
    unfold IsClosedInU at hni; push Not at hni
    obtain ⟨u, huTi, w, huw, hwX, hwTi⟩ := hni
    by_cases hua : u = ai
    · exact ⟨w, hua ▸ huw, hwTi, hwX⟩
    · exfalso
      have hTirev_cl : ctx.G.IsClique (Ti.reverse.toFinset : Set α) := by
        simpa [List.toFinset_reverse] using hi_cl
      have hu_sh : u ∈ ctx.segHamHeads Ti.reverse ai :=
        clique_mem_segHamHeads ctx hTirev_cl (List.mem_reverse.mpr huTi)
          (List.mem_reverse.mpr (List.head_mem hTi_ne)) hua
      obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu_sh
      have hHl' : H.getLast hHne =
          ((splitByX ctx.X_G Pi)[0]'(by rw [ctx.splitByX_length_eq hPi]; omega)).getLast
            (ctx.splitByX_seg_ne_nil hPi _ (List.getElem_mem _)) := by
        simp only [hPi0, List.getLast_reverse]; exact hHl
      obtain ⟨Pi', hPi', hIPi', hspi', _⟩ := reorder_front_inv ctx I hPi hIPi hHne hHnd hHch
        (fun v => by rw [hPi0]; exact hHmem v) hHl'
      have h0' : (splitByX ctx.X_G Pi')[0]'(by rw [ctx.splitByX_length_eq hPi']; omega) = H := by
        simp only [hspi', List.getElem_set_self]
      have hH_U : ∀ v ∈ H, v ∈ ctx.U := fun v hv => hTi_U v (List.mem_reverse.mp ((hHmem v).mp hv))
      have hres := hiso Pi' hPi' hIPi' (by simpa only [h0'] using hH_U) w
        (by simpa only [h0', hHh] using huw)
      simp only [h0'] at hres
      rcases hres with hwH | hwX'
      · exact hwTi (List.mem_reverse.mp ((hHmem w).mp hwH))
      · exact hwX hwX'
  -- Step 2: Reach `Tj.reverse` at front (`Pj`).
  obtain ⟨Pj, hPj, hIPj, hPj_le, _, _, _, _⟩ := front_reach_rev ctx I hP hIP (by omega) hjk hreach_j
  have hPj0 : (splitByX ctx.X_G Pj)[0]'(by rw [ctx.splitByX_length_eq hPj]; omega) = Tj.reverse := by
    simpa only [Nat.sub_zero] using hPj_le 0 (by omega)
  have hTjrev_cl : ctx.G.IsClique (Tj.reverse.toFinset : Set α) := by
    simpa [List.toFinset_reverse] using hj_cl
  have hAj_iso : ∀ u ∈ Tj, u ≠ aj → ∀ w, ctx.G.Adj u w → w ∈ Tj ∨ w ∈ ctx.X_G := by
    intro u huTj huaj w huw
    have hu_sh : u ∈ ctx.segHamHeads Tj.reverse aj :=
      clique_mem_segHamHeads ctx hTjrev_cl (List.mem_reverse.mpr huTj)
        (List.mem_reverse.mpr (List.head_mem hTj_ne)) huaj
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu_sh
    have hHl' : H.getLast hHne =
        ((splitByX ctx.X_G Pj)[0]'(by rw [ctx.splitByX_length_eq hPj]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hPj _ (List.getElem_mem _)) := by
      simp only [hPj0, List.getLast_reverse]; exact hHl
    obtain ⟨Pj', hPj', hIPj', hspj', _⟩ := reorder_front_inv ctx I hPj hIPj hHne hHnd hHch
      (fun v => by rw [hPj0]; exact hHmem v) hHl'
    have h0' : (splitByX ctx.X_G Pj')[0]'(by rw [ctx.splitByX_length_eq hPj']; omega) = H := by
      simp only [hspj', List.getElem_set_self]
    have hH_U : ∀ v ∈ H, v ∈ ctx.U := fun v hv => hTj_U v (List.mem_reverse.mp ((hHmem v).mp hv))
    have hres := hiso Pj' hPj' hIPj' (by simpa only [h0'] using hH_U) w
      (by simpa only [h0', hHh] using huw)
    simp only [h0'] at hres
    rcases hres with hwH | hwX
    · exact Or.inl (List.mem_reverse.mp ((hHmem w).mp hwH))
    · exact Or.inr hwX
  have haj_ext : ∃ w, ctx.G.Adj aj w ∧ w ∉ Tj ∧ w ∉ ctx.X_G := by
    unfold IsClosedInU at hnj; push Not at hnj
    obtain ⟨u, huTj, w, huw, hwX, hwTj⟩ := hnj
    by_cases hua : u = aj
    · exact ⟨w, hua ▸ huw, hwTj, hwX⟩
    · rcases hAj_iso u huTj hua w huw with h1 | h2
      · exact (hwTj h1).elim
      · exact (hwX h2).elim
  have hAj_miss0 : ∀ u ∈ Tj, u ≠ aj →
      ¬ ctx.G.Adj u ((Pj.filter (fun z => decide (z ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hPj]; omega)) := by
    intro u huTj huaj hadj
    have hu_sh : u ∈ ctx.segHamHeads Tj.reverse aj :=
      clique_mem_segHamHeads ctx hTjrev_cl (List.mem_reverse.mpr huTj)
        (List.mem_reverse.mpr (List.head_mem hTj_ne)) huaj
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu_sh
    have hHl' : H.getLast hHne =
        ((splitByX ctx.X_G Pj)[0]'(by rw [ctx.splitByX_length_eq hPj]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hPj _ (List.getElem_mem _)) := by
      simp only [hPj0, List.getLast_reverse]; exact hHl
    obtain ⟨Pj2, hPj2, hIPj2, h02⟩ := reord_front_rot0_inv ctx I hPj hIPj hHne hHnd hHch
      (fun v => by rw [hPj0]; exact hHmem v) hHl' (hHh.symm ▸ hadj)
    obtain ⟨w, hajw, hwTj, hwX⟩ := haj_ext
    have hHrev_U : ∀ v ∈ H.reverse, v ∈ ctx.U := fun v hv =>
      hTj_U v (List.mem_reverse.mp ((hHmem v).mp (List.mem_reverse.mp hv)))
    have hhead2 : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = aj := by
      rw [List.head_reverse, hHl]
    have hres := hiso Pj2 hPj2 hIPj2 (by simpa only [h02] using hHrev_U) w
      (by simpa only [h02, hhead2] using hajw)
    simp only [h02] at hres
    rcases hres with hwH | hwX'
    · exact hwTj (List.mem_reverse.mp ((hHmem w).mp (List.mem_reverse.mp hwH)))
    · exact hwX hwX'
  -- Step 3: `Aj := Tj.toFinset \ {aj}` touches `xs_Pj[j - i]`.
  let Aj : Finset α := Tj.toFinset \ {aj}
  have hAj_ne : Aj.Nonempty := by
    refine ⟨Tj.getLast hTj_ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getLast_mem hTj_ne),
      Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hTj_ne
        (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)) hj_len).symm⟩⟩
  have hAj_U : Aj ⊆ ctx.U := fun u hu => hTj_U u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
  have hAj_N : ∀ u ∈ Aj, ∀ w, ctx.G.Adj u w → w ∈ Aj ∨ w = aj ∨ w ∈ ctx.X_G := by
    intro u hu w huw
    obtain ⟨huT, huaj⟩ := Finset.mem_sdiff.mp hu
    rcases hAj_iso u (List.mem_toFinset.mp huT) (Finset.notMem_singleton.mp huaj) w huw with hwT | hwX
    · by_cases hwa : w = aj
      · exact Or.inr (Or.inl hwa)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwT, Finset.notMem_singleton.mpr hwa⟩)
    · exact Or.inr (Or.inr hwX)
  have hAj_adj_ji : ∃ v ∈ Aj, ctx.G.Adj v
      ((Pj.filter (fun u => decide (u ∈ ctx.X_G)))[j - i]'(by rw [ctx.filter_X_length_eq hPj]; omega)) := by
    rcases exists_missed_sep_idx ctx hPj hAj_ne hAj_U hAj_N with hall | ⟨q, hq, _, hqother⟩
    · exact hall (j - i) (by omega)
    · have hq0 : q = 0 := by
        by_contra hqne0
        obtain ⟨u, huAj, hu0⟩ := hqother 0 (by omega) (Ne.symm hqne0)
        exact hAj_miss0 u (List.mem_toFinset.mp (Finset.mem_sdiff.mp huAj).1)
          (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp huAj).2) hu0
      exact hqother (j - i) (by omega) (by omega)
  obtain ⟨v, hvAj, hvadj⟩ := hAj_adj_ji
  have hvTj : v ∈ Tj := List.mem_toFinset.mp (Finset.mem_sdiff.mp hvAj).1
  have hvaj : v ≠ aj := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hvAj).2
  -- Step 4: Reorder `Tj.reverse` in `Pj` to start at `v`, then `rotate_at_x (j - i)` puts `Ti` forward at front!
  have hv_sh : v ∈ ctx.segHamHeads Tj.reverse aj :=
    clique_mem_segHamHeads ctx hTjrev_cl (List.mem_reverse.mpr hvTj)
      (List.mem_reverse.mpr (List.head_mem hTj_ne)) hvaj
  obtain ⟨_, _, Hv, hHvne, hHvnd, hHvch, hHvmem, hHvh, hHvl⟩ := ctx.mem_segHamHeads.mp hv_sh
  have hHvl' : Hv.getLast hHvne =
      ((splitByX ctx.X_G Pj)[0]'(by rw [ctx.splitByX_length_eq hPj]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hPj _ (List.getElem_mem _)) := by
    simp only [hPj0, List.getLast_reverse]; exact hHvl
  obtain ⟨Pj1, hPj1, hIPj1, hspj1, hxsj1⟩ := reorder_front_inv ctx I hPj hIPj hHvne hHvnd hHvch
    (fun z => by rw [hPj0]; exact hHvmem z) hHvl'
  have h01 : (splitByX ctx.X_G Pj1)[0]'(by rw [ctx.splitByX_length_eq hPj1]; omega) = Hv := by
    simp only [hspj1, List.getElem_set_self]
  have hadj1 : ctx.G.Adj
      (((splitByX ctx.X_G Pj1)[0]'(by rw [ctx.splitByX_length_eq hPj1]; omega)).head
        (ctx.splitByX_seg_ne_nil hPj1 _ (List.getElem_mem _)))
      ((Pj1.filter (fun u => decide (u ∈ ctx.X_G)))[j - i]'(by rw [ctx.filter_X_length_eq hPj1]; omega)) := by
    have hx : (Pj1.filter (fun u => decide (u ∈ ctx.X_G)))[j - i]'(by rw [ctx.filter_X_length_eq hPj1]; omega) =
        (Pj.filter (fun u => decide (u ∈ ctx.X_G)))[j - i]'(by rw [ctx.filter_X_length_eq hPj]; omega) := by
      simp only [hxsj1]
    simpa only [h01, hHvh, hx] using hvadj
  obtain ⟨Pj2, hPj2, hIPj2, hTsj2_le, _, _, _⟩ :=
    rotate_at_x_inv ctx I hPj1 hIPj1 (j := j - i) (by omega) hadj1
  have h02 : (splitByX ctx.X_G Pj2)[0]'(by rw [ctx.splitByX_length_eq hPj2]; omega) = Ti := by
    have h1 := hTsj2_le 0 (by omega)
    simp only [Nat.sub_zero] at h1
    have h2 : (splitByX ctx.X_G Pj1)[j - i]'(by rw [ctx.splitByX_length_eq hPj1]; omega) =
        (splitByX ctx.X_G Pj)[j - i]'(by rw [ctx.splitByX_length_eq hPj]; omega) := by
      simp only [hspj1, List.getElem_set_ne (by omega : 0 ≠ j - i)]
    have h3 : (splitByX ctx.X_G Pj)[j - i]'(by rw [ctx.splitByX_length_eq hPj]; omega) = Ti.reverse := by
      have := hPj_le (j - i) (by omega)
      have heq : j - (j - i) = i := by omega
      simpa only [heq] using this
    rw [h1, h2, h3, List.reverse_reverse]
  obtain ⟨w, haiw, hwTi, hwX⟩ := hai_ext
  have hres := hiso Pj2 hPj2 hIPj2 (by simpa only [h02] using hTi_U) w
    (by simpa only [h02] using haiw)
  simp only [h02] at hres
  rcases hres with h1 | h2
  · exact hwTi h1
  · exact hwX h2

/-- All-cliques `PathInv`. -/
private def allCliquesInv (ctx : B2Setup α) : PathInv ctx where
  P P := ∀ T ∈ splitByX ctx.X_G P, ctx.G.IsClique (T.toFinset : Set α)
  rev Q hQ h := by
    intro T hT
    rw [(ctx.splitByX_reverse hQ).1] at hT
    obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
    simpa [List.toFinset_reverse] using h T' (List.mem_reverse.mp hT')
  reord Q hQ H hH hHnd hHch hHmem hHl h := by
    obtain ⟨_, hsp, _⟩ := ctx.reorder_front hQ hH hHnd hHch hHmem hHl
    intro T hT
    rw [hsp] at hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    by_cases hi0 : i = 0
    · subst hi0; rw [List.getElem_set_self]
      have hset : H.toFinset = ((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).toFinset := by
        ext v; simp [hHmem v]
      rw [hset]; exact h _ (List.getElem_mem _)
    · rw [List.getElem_set_ne (Ne.symm hi0)]
      exact h _ (List.getElem_mem _)
  rot Q hQ j hj hadj h := by
    obtain ⟨_, hsp, _, _, _, _, _⟩ := ctx.rotate_at_x hQ hj hadj
    intro T hT
    rw [hsp] at hT
    rcases List.mem_append.mp hT with h1 | h2
    · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp h1
      simpa [List.toFinset_reverse] using h T' (List.mem_of_mem_take (List.mem_reverse.mp hT'))
    · exact h T (List.mem_of_mem_drop h2)

/-- Split `P = interleave Ts xs` around a middle segment `Ts[j]` (`2 ≤ j < k`). -/
private lemma split_around_seg_ge2_lt (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j < ctx.k) :
    let Ts := splitByX ctx.X_G P
    let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
    ∃ (M R : List α) (hM : M ≠ []) (hR : R ≠ []),
      P = (Ts[0]'(by rw [ctx.splitByX_length_eq hP]; omega)) ++
        (xs[0]'(by rw [ctx.filter_X_length_eq hP]; have := ctx.hk4; omega)) ::
        (M ++ (xs[j - 1]'(by rw [ctx.filter_X_length_eq hP]; omega)) ::
        ((Ts[j]'(by rw [ctx.splitByX_length_eq hP]; omega)) ++
          (xs[j]'(by rw [ctx.filter_X_length_eq hP]; omega)) :: R)) ∧
      M.head hM = (Ts[1]'(by rw [ctx.splitByX_length_eq hP]; have := ctx.hk4; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∧
      M.getLast hM = (Ts[j - 1]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[j + 1]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
  intro Ts xs
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  have hlen : Ts.length = xs.length + 1 := by omega
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  obtain ⟨_, _, hsp0, _, _, _, _, hL0, _⟩ := interleave_split_one hlen hne (i := 0) (by omega)
  let Ts1 := Ts.drop 1
  let xs1 := xs.drop 1
  have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have hne1 : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  obtain ⟨hM, _, hsp1, hMh, hMl, _, _, _, _⟩ :=
    interleave_split_one hlen1 hne1 (i := j - 2) (by simp [xs1]; omega)
  let M := interleave (Ts1.take (j - 2 + 1)) (xs1.take (j - 2))
  let Ts2 := Ts1.drop (j - 2 + 1)
  let xs2 := xs1.drop (j - 2 + 1)
  have hTs2_eq : Ts2 = Ts.drop j := by simp only [Ts2, Ts1, List.drop_drop]; congr 1; omega
  have hxs2_eq : xs2 = xs.drop j := by simp only [xs2, xs1, List.drop_drop]; congr 1; omega
  have hlen2 : Ts2.length = xs2.length + 1 := by simp [hTs2_eq, hxs2_eq]; omega
  have hne2 : ∀ T ∈ Ts2, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop (hTs2_eq ▸ hT))
  obtain ⟨_, hR, hsp2, _, _, hRh, _, hL2, _⟩ :=
    interleave_split_one hlen2 hne2 (i := 0) (by simp [hxs2_eq]; omega)
  let R := interleave (Ts2.drop 1) (xs2.drop 1)
  refine ⟨M, R, hM, hR, ?_, ?_, ?_, ?_⟩
  · have hx1 : xs1[j - 2]'(by simp [xs1]; omega) = xs[j - 1]'(by omega) := by
      simp only [xs1, List.getElem_drop]; congr 1; omega
    have hx2 : xs2[0]'(by simp [hxs2_eq]; omega) = xs[j]'(by omega) := by
      simp only [hxs2_eq, List.getElem_drop, Nat.add_zero]
    have hT20 : Ts2[0]'(by simp [hTs2_eq]; omega) = Ts[j]'(by omega) := by
      simp only [hTs2_eq, List.getElem_drop, Nat.add_zero]
    have hsp2' : interleave Ts2 xs2 = Ts[j]'(by omega) ++ xs[j]'(by omega) :: R := by
      have hL2' := hL2 rfl
      rw [hsp2, hL2', hT20, hx2]
    conv_lhs => rw [hPeq, hsp0, hL0 rfl]
    change Ts[0]'(by omega) ++ xs[0]'(by omega) :: interleave Ts1 xs1 = _
    rw [hsp1, hx1]
    change Ts[0]'(by omega) ++ xs[0]'(by omega) :: (M ++ xs[j - 1]'(by omega) :: interleave Ts2 xs2) = _
    rw [hsp2']
  · have h1 : Ts1[0]'(by simp [Ts1]; omega) = Ts[1]'(by omega) := by simp [Ts1]
    simpa only [h1] using hMh
  · have h1 : Ts1[j - 2]'(by simp [Ts1]; omega) = Ts[j - 1]'(by omega) := by
      simp only [Ts1, List.getElem_drop]; congr 1; omega
    simpa only [h1] using hMl
  · have h1 : Ts2[1]'(by simp [hTs2_eq]; omega) = Ts[j + 1]'(by omega) := by
      simp only [hTs2_eq, List.getElem_drop]
    simpa only [h1] using hRh

/-- Under `allCliquesInv`, `Ts[0].head` cannot have any neighbor outside `Ts[0] ∪ X_G`. -/
private lemma allCliques_head0_isolated (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    (hcl : (allCliquesInv ctx).P P) (w : α)
    (hadj : ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w) :
    w ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∨ w ∈ ctx.X_G := by
  by_contra hnot; push Not at hnot
  obtain ⟨hwT0, hwX⟩ := hnot
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  have h5 := ctx.card_ge_five
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  have hlen : (splitByX ctx.X_G P).length = (P.filter (fun u => decide (u ∈ ctx.X_G))).length + 1 := by omega
  have hne : ∀ T ∈ splitByX ctx.X_G P, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave (splitByX ctx.X_G P) (P.filter (fun u => decide (u ∈ ctx.X_G))) :=
    (interleave_splitByX ctx.X_G P).symm
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  have hT₀ne : T₀ ≠ [] := hne _ (List.getElem_mem _)
  let a₀ := T₀.head hT₀ne
  have hwr₀ : w ≠ ctx.r₀ := fun h => by
    subst h
    have ha₀X : a₀ ∈ ctx.X_G := (ctx.hNr₀ a₀).mp hadj.symm
    exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) a₀ (List.head_mem hT₀ne)).1 ha₀X
  have hwP : w ∈ interleave (splitByX ctx.X_G P) (P.filter (fun u => decide (u ∈ ctx.X_G))) :=
    hPeq ▸ (hP.2.2 w).mpr hwr₀
  rcases (mem_interleave hlen w).mp hwP with ⟨Tj, hTj_mem, hwTj⟩ | hwxs
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hTj_mem
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      subst hj0; exact hwT0 hwTj
    have hjk : j ≤ ctx.k := by omega
    have hTjne : (splitByX ctx.X_G P)[j]'hj ≠ [] := hne _ (List.getElem_mem hj)
    have hwn_last : w ≠ ((splitByX ctx.X_G P)[j]'hj).getLast hTjne := fun h =>
      ctx.not_adj_head0_last_pos hP hj1 hjk (h ▸ hadj)
    have hTj_cl : ctx.G.IsClique (((splitByX ctx.X_G P)[j]'hj).toFinset : Set α) :=
      hcl _ (List.getElem_mem hj)
    obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := clique_chain_between_bj
      (S := ((splitByX ctx.X_G P)[j]'hj).toFinset)
      (fun x hx y hy hxy => hTj_cl (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy)
      (List.mem_toFinset.mpr hwTj) (List.mem_toFinset.mpr (List.getLast_mem hTjne)) hwn_last
    have hHj_mem_iff : ∀ v, v ∈ Hj ↔ v ∈ (splitByX ctx.X_G P)[j]'hj := fun v => by
      simpa only [List.mem_toFinset] using hHjmem v
    have hHj_len : Hj.length = ((splitByX ctx.X_G P)[j]'hj).length := by
      have hset : Hj.toFinset = ((splitByX ctx.X_G P)[j]'hj).toFinset := by ext v; simp [hHj_mem_iff v]
      rw [← List.toFinset_card_of_nodup hHjnd,
        ← List.toFinset_card_of_nodup (ctx.splitByX_seg_nodup hP _ (List.getElem_mem hj)), hset]
    have hT₀ch : T₀.IsChain ctx.G.Adj := ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)
    set xs := P.filter (fun u => decide (u ∈ ctx.X_G))
    have hx0_X : xs[0]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    have hT0_x0 : ctx.G.Adj (T₀.getLast hT₀ne) (xs[0]'(by omega)) :=
      (ctx.splitByX_adj_sep hP (i := 0) (by omega)).1
    by_cases hj1_eq : j = 1
    · -- `j = 1`: `Q := [r₀, x₀] ++ T₀.reverse ++ H₁ ++ (x₁ :: R)`
      subst hj1_eq
      obtain ⟨_, _, hsp0, _, _, _, _, hL0, _⟩ := interleave_split_one hlen hne (i := 0) (by omega)
      let Ts1 := (splitByX ctx.X_G P).drop 1
      let xs1 := xs.drop 1
      have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1, xs]; omega
      have hne1 : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
      obtain ⟨_, hR, hsp1, _, _, _, _, hL1, _⟩ :=
        interleave_split_one hlen1 hne1 (i := 0) (by simp [xs1, xs]; omega)
      let R := interleave (Ts1.drop 1) (xs1.drop 1)
      have hT10 : Ts1[0]'(by simp [Ts1]; omega) = (splitByX ctx.X_G P)[1]'hj := by simp [Ts1]
      have hx10 : xs1[0]'(by simp [xs1, xs]; omega) = xs[1]'(by omega) := by simp [xs1]
      have hPsplit : P = T₀ ++ xs[0]'(by omega) :: ((splitByX ctx.X_G P)[1]'hj ++ xs[1]'(by omega) :: R) := by
        conv_lhs => rw [hPeq, hsp0, hL0 rfl]
        change T₀ ++ xs[0]'(by omega) :: interleave Ts1 xs1 = _
        rw [hsp1, hL1 rfl, hT10, hx10]
      have hx1R_ch : (xs[1]'(by omega) :: R).IsChain ctx.G.Adj :=
        isChain_of_append_r_bj (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hTjne _)
          (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))).2
      have hT1_x1 : ctx.G.Adj (((splitByX ctx.X_G P)[1]'hj).getLast hTjne) (xs[1]'(by omega)) :=
        (ctx.splitByX_adj_sep hP (i := 1) (by omega)).1
      let Q := [ctx.r₀, xs[0]'(by omega)] ++ T₀.reverse ++ Hj ++ (xs[1]'(by omega) :: R)
      have hQlen : Q.length = P.length + 1 := by
        have h1 := congrArg List.length hPsplit
        simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢
        omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · have h12 : ([ctx.r₀, xs[0]'(by omega)] ++ T₀.reverse).IsChain ctx.G.Adj :=
          isChain_append_adj_of
            (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx0_X, List.isChain_singleton _⟩)
            (isChain_reverse_of hT₀ch)
            (fun _ _ => by
              simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
                List.head_reverse]; exact hT0_x0.symm)
        have h123 : ([ctx.r₀, xs[0]'(by omega)] ++ T₀.reverse ++ Hj).IsChain ctx.G.Adj :=
          isChain_append_adj_of h12 hHjch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hT₀ne),
              List.getLast_reverse, hHjh]; exact hadj)
        exact isChain_append_adj_of h123 hx1R_ch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hHjne, hHjl, List.head_cons]; exact hT1_x1)
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hv ▸ List.mem_cons_self)))
        · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
          rcases List.mem_append.mp hvP with hvT0 | hvRest
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvT0)))
          · rcases List.mem_cons.mp hvRest with rfl | hvRest2
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            · rcases List.mem_append.mp hvRest2 with hvT1 | hvR
              · exact List.mem_append_left _ (List.mem_append_right _ ((hHj_mem_iff v).mpr hvT1))
              · exact List.mem_append_right _ hvR
    · by_cases hjk_eq : j = ctx.k
      · -- `j = k`: `Q := [r₀, x_{k-1}] ++ M.reverse ++ [x₀] ++ T₀.reverse ++ H_k`
        subst hjk_eq
        obtain ⟨L, M, R, _, hM, _, hsplit, _, _, _, _, _, _, hL0, hRlast⟩ :=
          interleave_split_two hlen hne (a := 0) (b := ctx.k - 1) (by omega) (by omega)
        have hLeq : L = T₀ := hL0 rfl
        have hReq : R = (splitByX ctx.X_G P)[ctx.k]'hj := by
          have := hRlast (by omega)
          have hTeq : (splitByX ctx.X_G P)[(P.filter (fun u => decide (u ∈ ctx.X_G))).length]'(by omega) =
              (splitByX ctx.X_G P)[ctx.k]'hj := by congr 1
          exact this.trans hTeq
        have hPsplit : P = T₀ ++ xs[0]'(by omega) :: (M ++ xs[ctx.k - 1]'(by omega) :: (splitByX ctx.X_G P)[ctx.k]'hj) := by
          conv_lhs => rw [hPeq, hsplit, hLeq, hReq]
        have hMR_ne : M ++ xs[ctx.k - 1]'(by omega) :: (splitByX ctx.X_G P)[ctx.k]'hj ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hM _
        have ⟨hx0_MR, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
        have hx0_Mh : ctx.G.Adj (xs[0]'(by omega)) (M.head hM) := by
          rwa [List.head_append_of_ne_nil hM] at hx0_MR
        have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
        have hMl_xk1 : ctx.G.Adj (M.getLast hM) (xs[ctx.k - 1]'(by omega)) :=
          adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
        have hxk1_X : xs[ctx.k - 1]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
        let Q := [ctx.r₀, xs[ctx.k - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)] ++ T₀.reverse ++ Hj
        have hQlen : Q.length = P.length + 1 := by
          have h1 := congrArg List.length hPsplit
          simp only [Q, T₀, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢
          omega
        refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
        · have h1 : ([ctx.r₀, xs[ctx.k - 1]'(by omega)] ++ M.reverse).IsChain ctx.G.Adj :=
            isChain_append_adj_of
              (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hxk1_X, List.isChain_singleton _⟩)
              (isChain_reverse_of hMch)
              (fun _ _ => by
                simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
                  List.head_reverse]; exact hMl_xk1.symm)
          have h2 : ([ctx.r₀, xs[ctx.k - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)]).IsChain ctx.G.Adj :=
            isChain_append_adj_of h1 (List.isChain_singleton _) (fun _ _ => by
              rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
                List.getLast_reverse, List.head_singleton]; exact hx0_Mh.symm)
          have h3 : ([ctx.r₀, xs[ctx.k - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)] ++ T₀.reverse).IsChain ctx.G.Adj :=
            isChain_append_adj_of h2 (isChain_reverse_of hT₀ch) (fun _ _ => by
              simp only [List.getLast_append_singleton, List.head_reverse]; exact hT0_x0.symm)
          exact isChain_append_adj_of h3 hHjch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hT₀ne),
              List.getLast_reverse, hHjh]; exact hadj)
        · intro v; by_cases hv : v = ctx.r₀
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (hv ▸ List.mem_cons_self))))
          · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
            rcases List.mem_append.mp hvP with hvT0 | hvRest
            · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvT0))
            · rcases List.mem_cons.mp hvRest with rfl | hvRest2
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              · rcases List.mem_append.mp hvRest2 with hvM | hvRest3
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_reverse.mpr hvM))))
                · rcases List.mem_cons.mp hvRest3 with rfl | hvTk
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  · exact List.mem_append_right _ ((hHj_mem_iff v).mpr hvTk)
      · -- `2 ≤ j < k`: `Q := [r₀, x_{j-1}] ++ M.reverse ++ [x₀] ++ T₀.reverse ++ H_j ++ (x_j :: R)`
        obtain ⟨M, R, hM, _, hPsplit, _, _, _⟩ := split_around_seg_ge2_lt ctx hP (j := j) (by omega) (by omega)
        have htail_ne : (splitByX ctx.X_G P)[j]'hj ++ xs[j]'(by omega) :: R ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hTjne _
        have hMR_ne : M ++ xs[j - 1]'(by omega) :: ((splitByX ctx.X_G P)[j]'hj ++ xs[j]'(by omega) :: R) ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hM _
        have ⟨hx0_MR, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
        have hx0_Mh : ctx.G.Adj (xs[0]'(by omega)) (M.head hM) := by
          rwa [List.head_append_of_ne_nil hM] at hx0_MR
        have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
        have hMl_xj1 : ctx.G.Adj (M.getLast hM) (xs[j - 1]'(by omega)) :=
          adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
        have htail_ch : ((splitByX ctx.X_G P)[j]'hj ++ xs[j]'(by omega) :: R).IsChain ctx.G.Adj :=
          (isChain_cons_head_tail htail_ne (isChain_of_append_r_bj hMRch)).2
        have hxjR_ch : (xs[j]'(by omega) :: R).IsChain ctx.G.Adj := isChain_of_append_r_bj htail_ch
        have hTj_xj : ctx.G.Adj (((splitByX ctx.X_G P)[j]'hj).getLast hTjne) (xs[j]'(by omega)) :=
          (ctx.splitByX_adj_sep hP (i := j) (by omega)).1
        have hxj1_X : xs[j - 1]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
        let Q := [ctx.r₀, xs[j - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)] ++
          T₀.reverse ++ Hj ++ (xs[j]'(by omega) :: R)
        have hQlen : Q.length = P.length + 1 := by
          have h1 := congrArg List.length hPsplit
          simp only [Q, T₀, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢
          omega
        refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
        · have h1 : ([ctx.r₀, xs[j - 1]'(by omega)] ++ M.reverse).IsChain ctx.G.Adj :=
            isChain_append_adj_of
              (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hxj1_X, List.isChain_singleton _⟩)
              (isChain_reverse_of hMch)
              (fun _ _ => by
                simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
                  List.head_reverse]; exact hMl_xj1.symm)
          have h2 : ([ctx.r₀, xs[j - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)]).IsChain ctx.G.Adj :=
            isChain_append_adj_of h1 (List.isChain_singleton _) (fun _ _ => by
              rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
                List.getLast_reverse, List.head_singleton]; exact hx0_Mh.symm)
          have h3 : ([ctx.r₀, xs[j - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)] ++ T₀.reverse).IsChain ctx.G.Adj :=
            isChain_append_adj_of h2 (isChain_reverse_of hT₀ch) (fun _ _ => by
              simp only [List.getLast_append_singleton, List.head_reverse]; exact hT0_x0.symm)
          have h4 : ([ctx.r₀, xs[j - 1]'(by omega)] ++ M.reverse ++ [xs[0]'(by omega)] ++ T₀.reverse ++ Hj).IsChain ctx.G.Adj :=
            isChain_append_adj_of h3 hHjch (fun _ _ => by
              rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hT₀ne),
                List.getLast_reverse, hHjh]; exact hadj)
          exact isChain_append_adj_of h4 hxjR_ch (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ hHjne, hHjl, List.head_cons]; exact hTj_xj)
        · intro v; by_cases hv : v = ctx.r₀
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (hv ▸ List.mem_cons_self)))))
          · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
            rcases List.mem_append.mp hvP with hvT0 | hvRest
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvT0)))
            · rcases List.mem_cons.mp hvRest with rfl | hvRest2
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ List.mem_cons_self)))
              · rcases List.mem_append.mp hvRest2 with hvM | hvRest3
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvM)))))
                · rcases List.mem_cons.mp hvRest3 with rfl | hvRest4
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                  · rcases List.mem_append.mp hvRest4 with hvTj | hvR
                    · exact List.mem_append_left _ (List.mem_append_right _ ((hHj_mem_iff v).mpr hvTj))
                    · exact List.mem_append_right _ hvR
  · exact hwX ((ctx.mem_filter_X hP w).mp hwxs)

end Helpers

/-- **Theorem B2.0 (`All-Cliques ⇒ False`)**: In `ctx : B2Setup α`, the initial valid path `ctx.P₀`
cannot have every segment of `splitByX ctx.X_G ctx.P₀` a clique. -/
theorem b2_not_all_segments_cliques
    {α : Type*} [Fintype α] [DecidableEq α] (ctx : B2Setup α) :
    ¬ (∀ T ∈ splitByX ctx.X_G ctx.P₀, ctx.G.IsClique (T.toFinset : Set α)) := by
  classical
  intro hall
  let P := ctx.P₀
  have hP : ctx.IsValidPath P := ctx.hP₀_valid
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  let b₀ := T₀.getLast hT₀ne
  have hT₀cl : ctx.G.IsClique (T₀.toFinset : Set α) := hall T₀ (List.getElem_mem _)
  have hreach_from_u : ∀ (m : ℕ) (hm : m < ctx.k),
      (∃ u ∈ T₀, (2 ≤ T₀.length → u ≠ b₀) ∧
        ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))) →
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T₀) ∧
        H.getLast hH = b₀ ∧
        ctx.G.Adj (H.head hH) ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := by
    intro m hm ⟨u, huT₀, hune, huadj⟩
    by_cases hlen2 : 2 ≤ T₀.length
    · obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ :=
        ctx.mem_segHamHeads.mp (clique_mem_segHamHeads ctx hT₀cl huT₀ (List.getLast_mem hT₀ne) (hune hlen2))
      exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩
    · have hlen1 : T₀.length = 1 := by have := List.length_pos_of_ne_nil hT₀ne; omega
      cases hT₀ : T₀ with
      | nil => exact (hT₀ne hT₀).elim
      | cons a t =>
        cases t with
        | nil =>
          have hua : u = a := List.mem_singleton.mp (hT₀ ▸ huT₀)
          subst hua
          have hT₀eq : (splitByX ctx.X_G P)[0]'(by omega) = [u] := hT₀
          refine ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
            fun v => by simp, by simp [b₀, T₀, hT₀eq], by simpa using huadj⟩
        | cons _ _ => rw [hT₀] at hlen1; simp at hlen1
  have hbclose : ∀ {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ ctx.k),
      2 ≤ ((splitByX ctx.X_G P)[i]'(by omega)).length →
      2 ≤ ((splitByX ctx.X_G P)[j]'(by omega)).length →
      (∀ hi : i < ctx.k, ∃ u ∈ T₀, (2 ≤ T₀.length → u ≠ b₀) ∧
        ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by omega))) →
      (∀ hj : j < ctx.k, ∃ u ∈ T₀, (2 ≤ T₀.length → u ≠ b₀) ∧
        ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[j]'(by omega))) →
      IsClosedInU ctx ((splitByX ctx.X_G P)[i]'(by omega)) ∨
      IsClosedInU ctx ((splitByX ctx.X_G P)[j]'(by omega)) := by
    intro i j hi1 hij hjk hi2 hj2 hri hrj
    exact b_close_at_most_one ctx (allCliquesInv ctx)
      (fun Q hQ h _ w hadj => allCliques_head0_isolated ctx hQ h w hadj)
      hP hall hi1 hij hjk hi2 hj2 (hall _ (List.getElem_mem _)) (hall _ (List.getElem_mem _))
      (fun hi => hreach_from_u i hi (hri hi)) (fun hj => hreach_from_u j hj (hrj hj))
  by_cases hT₀2 : 2 ≤ T₀.length
  · have hT₀U : ∀ u ∈ T₀, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hT₀2
    let A₀ : Finset α := T₀.toFinset \ {b₀}
    have hA₀ne : A₀.Nonempty := ⟨T₀.head hT₀ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.head_mem hT₀ne),
      Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hT₀ne
        (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)) hT₀2)⟩⟩
    have hA₀U : A₀ ⊆ ctx.U := fun u hu => hT₀U u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
    have hA₀_iso : ∀ u ∈ T₀, u ≠ b₀ → ∀ w, ctx.G.Adj u w → w ∈ T₀ ∨ w ∈ ctx.X_G := by
      intro u huT₀ hub₀ w huw
      obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ :=
        ctx.mem_segHamHeads.mp (clique_mem_segHamHeads ctx hT₀cl huT₀ (List.getLast_mem hT₀ne) hub₀)
      obtain ⟨P1, hP1, hcl1, hsp1, _⟩ := reorder_front_inv ctx (allCliquesInv ctx) hP hall hHne hHnd hHch hHmem hHl
      have h01 : (splitByX ctx.X_G P1)[0]'(by rw [ctx.splitByX_length_eq hP1]; omega) = H := by
        simp only [hsp1, List.getElem_set_self]
      have hres := allCliques_head0_isolated ctx hP1 hcl1 w (by simpa only [h01, hHh] using huw)
      simp only [h01] at hres
      exact hres.imp (fun h => (hHmem w).mp h) id
    have hA₀N : ∀ u ∈ A₀, ∀ w, ctx.G.Adj u w → w ∈ A₀ ∨ w = b₀ ∨ w ∈ ctx.X_G := by
      intro u hu w huw
      obtain ⟨huT, hub⟩ := Finset.mem_sdiff.mp hu
      rcases hA₀_iso u (List.mem_toFinset.mp huT) (Finset.notMem_singleton.mp hub) w huw with hwT | hwX
      · by_cases hwb : w = b₀
        · exact Or.inr (Or.inl hwb)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwT, Finset.notMem_singleton.mpr hwb⟩)
      · exact Or.inr (Or.inr hwX)
    have hex_q : ∃ q : ℕ, q < ctx.k ∧
        (∀ m (hm : m < ctx.k), m ≠ q → ∃ u ∈ A₀,
          ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))) ∧
        (q ≠ 0 → ∃ u ∈ A₀, ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by omega))) := by
      rcases exists_missed_sep_idx ctx hP hA₀ne hA₀U hA₀N with hall_m | ⟨q, hq, _, hqother⟩
      · exact ⟨0, by omega, fun m hm _ => hall_m m hm, fun h => (h rfl).elim⟩
      · exact ⟨q, hq, hqother, fun hq0 => hqother 0 (by omega) (Ne.symm hq0)⟩
    obtain ⟨q, hq, hqreach, hq0_adj⟩ := hex_q
    have hT₀_closed_of_qne0 : q ≠ 0 → IsClosedInU ctx T₀ := by
      intro hq0 u huT₀ w huw hwX
      by_cases hub : u = b₀
      · subst hub
        obtain ⟨v, hvA₀, hvx0⟩ := hq0_adj hq0
        obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ :=
          ctx.mem_segHamHeads.mp (clique_mem_segHamHeads ctx hT₀cl
            (List.mem_toFinset.mp (Finset.mem_sdiff.mp hvA₀).1) (List.getLast_mem hT₀ne)
            (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hvA₀).2))
        obtain ⟨P2, hP2, hcl2, h02⟩ :=
          reord_front_rot0_inv ctx (allCliquesInv ctx) hP hall hHne hHnd hHch hHmem hHl (hHh.symm ▸ hvx0)
        have hhead2 : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = b₀ := by
          rw [List.head_reverse, hHl]
        have hres := allCliques_head0_isolated ctx hP2 hcl2 w (by simpa only [h02, hhead2] using huw)
        simp only [h02] at hres
        rcases hres with hwH | hwX'
        · exact (hHmem w).mp (List.mem_reverse.mp hwH)
        · exact (hwX hwX').elim
      · exact (hA₀_iso u huT₀ hub w huw).resolve_right hwX
    let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
      1 ≤ i.1 ∧ i.1 ≠ q ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
      ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
    have hNC_le1 : NonClosed.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have ⟨hi1, hiq, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
      have ⟨hj1, hjq, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
      have hreach_m : ∀ m (hm : m < ctx.k), m ≠ q →
          ∃ u ∈ T₀, (2 ≤ T₀.length → u ≠ b₀) ∧
          ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := by
        intro m hm hmq
        obtain ⟨u, huA₀, huadj⟩ := hqreach m hm hmq
        exact ⟨u, List.mem_toFinset.mp (Finset.mem_sdiff.mp huA₀).1,
          fun _ => Finset.notMem_singleton.mp (Finset.mem_sdiff.mp huA₀).2, huadj⟩
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
      · rcases hbclose hi1 hlt (by omega) hi2 hj2 (fun hm => hreach_m i.1 hm hiq)
            (fun hm => hreach_m j.1 hm hjq) with h1 | h2
        · exact hni h1
        · exact hnj h2
      · rcases hbclose hj1 hgt' (by omega) hj2 hi2 (fun hm => hreach_m j.1 hm hjq)
            (fun hm => hreach_m i.1 hm hiq) with h1 | h2
        · exact hnj h1
        · exact hni h2
    let Bad : Finset (Fin (ctx.k + 1)) := insert ⟨q, by omega⟩ NonClosed
    have hBad_card : Bad.card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
    refine at_most_two_nonclosed_contradiction ctx hP hBad_card (fun i hi2 hiBad => ?_)
    have hiq : i.1 ≠ q := fun h => hiBad (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    by_cases hi0 : i.1 = 0
    · have hTeq : (splitByX ctx.X_G P)[i.1]'(by omega) = T₀ := by congr 1
      rw [hTeq]; exact hT₀_closed_of_qne0 (by omega)
    · by_contra hni
      exact hiBad (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hiq, hi2, hni⟩))
  · have hT₀1 : T₀.length = 1 := by have := List.length_pos_of_ne_nil hT₀ne; omega
    obtain ⟨y, hyY, hT₀y⟩ := ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _)).mp hT₀1
    have hreach_all : ∀ m (hm : m < ctx.k),
        ∃ u ∈ T₀, (2 ≤ T₀.length → u ≠ b₀) ∧
        ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := by
      intro m hm
      refine ⟨y, hT₀y ▸ List.mem_cons_self, fun h => by omega,
        ctx.Ystar_adj_all_X (Finset.mem_erase.mp hyY).2 ((ctx.mem_filter_X hP _).mp (List.getElem_mem _))⟩
    let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
      1 ≤ i.1 ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
      ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
    have hNC_le1 : NonClosed.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have ⟨hi1, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
      have ⟨hj1, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
      · rcases hbclose hi1 hlt (by omega) hi2 hj2 (hreach_all i.1) (hreach_all j.1) with h1 | h2
        · exact hni h1
        · exact hnj h2
      · rcases hbclose hj1 hgt' (by omega) hj2 hi2 (hreach_all j.1) (hreach_all i.1) with h1 | h2
        · exact hnj h1
        · exact hni h2
    refine at_most_two_nonclosed_contradiction ctx hP (Bad := NonClosed) (by omega) (fun i hi2 hiBad => ?_)
    have hi1 : 1 ≤ i.1 := by
      by_contra h0; have : i.1 = 0 := by omega
      have hTeq : (splitByX ctx.X_G P)[i.1]'(by omega) = T₀ := by congr 1
      rw [hTeq] at hi2; omega
    by_contra hni
    exact hiBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2, hni⟩)

/-! ### Section 3: Theorem B2.4 (Non-Hamiltonian Front Segment Clique-Cap) -/

private lemma isChain_getElem_adj {β : Type*} {R : β → β → Prop} {L : List β}
    (hch : L.IsChain R) {i : ℕ} (hi : i + 1 < L.length) :
    R (L[i]'(by omega)) (L[i + 1]'hi) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      cases i with
      | zero => exact hab
      | succ m => exact ih hrest (by simp at hi ⊢; omega)

/-- Prefix core of Theorem B2.4: `A := segHamHeads T b` is an exact nonempty prefix
`{T[0], …, T[A.card - 1]}` with `1 ≤ A.card` and `A.card + 1 < T.length`. -/
private lemma segHamHeads_prefix {α : Type*} [Fintype α] [DecidableEq α]
    (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    (hAcl : ctx.G.IsClique (ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) : Set α))
    (hno_cyc : ∀ u ∈ ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))),
      ¬ ctx.G.Adj u (T.getLast (List.ne_nil_of_length_pos (by omega)))) :
    let hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
    let b := T.getLast hTne
    let A := ctx.segHamHeads T b
    (1 ≤ A.card ∧ A.card + 1 < T.length) ∧
    (∀ i (hi : i < T.length), T[i]'hi ∈ A ↔ i < A.card) := by
  classical
  intro hTne b A
  have h0_mem : T[0]'(by omega) ∈ A := by
    have h := ctx.head_mem_segHamHeads hTne hnd hch (by omega)
    rwa [List.head_eq_getElem_zero hTne] at h
  have hlast_eq : T[T.length - 1]'(by omega) = b := (List.getLast_eq_getElem hTne).symm
  have hpen_not : T[T.length - 2]'(by omega) ∉ A := by
    intro hmem
    have hadj : ctx.G.Adj (T[T.length - 2]'(by omega)) (T[T.length - 1]'(by omega)) := by
      have := isChain_getElem_adj hch (i := T.length - 2) (by omega)
      have heq : T.length - 2 + 1 = T.length - 1 := by omega
      simpa only [heq] using this
    exact hno_cyc _ hmem (by change ctx.G.Adj _ b; rw [← hlast_eq]; exact hadj)
  have hdown_step : ∀ i (hi : i + 1 < T.length), T[i + 1]'hi ∈ A → T[i]'(by omega) ∈ A := by
    intro i hi hi1A
    by_cases hi0 : i = 0
    · subst hi0; exact h0_mem
    · have hne0 : T[0]'(by omega) ≠ T[i + 1]'hi := fun heq => by
        have hfin : (⟨0, by omega⟩ : Fin T.length) = ⟨i + 1, hi⟩ :=
          List.nodup_iff_injective_getElem.mp hnd heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hadj0 : ctx.G.Adj (T[0]'(by omega)) (T[i + 1]'hi) := hAcl h0_mem hi1A hne0
      let L₁ := T.take (i + 1)
      let L₂ := T.drop (i + 1)
      have hTsplit : T = L₁ ++ L₂ := (List.take_append_drop (i + 1) T).symm
      have hL₁len : L₁.length = i + 1 := by simp [L₁]; omega
      have hL₂len : L₂.length = T.length - (i + 1) := List.length_drop
      have hL₁ne : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL₂ne : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have ⟨hL₁nd, hL₂nd, hdisj⟩ := List.nodup_append.mp (hTsplit ▸ hnd)
      have hL₁ch : L₁.IsChain ctx.G.Adj := isChain_of_append_l_bj (hTsplit ▸ hch)
      have hL₂ch : L₂.IsChain ctx.G.Adj := isChain_of_append_r_bj (hTsplit ▸ hch)
      let H := L₁.reverse ++ L₂
      have hHne : H ≠ [] := List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL₁ne) _
      have hHnd : H.Nodup := List.nodup_append.mpr ⟨List.nodup_reverse.mpr hL₁nd, hL₂nd,
        fun x hx y hy hxy => hdisj x (List.mem_reverse.mp hx) y hy hxy⟩
      have hL₁head : L₁.head hL₁ne = T[0]'(by omega) := by
        rw [List.head_eq_getElem_zero hL₁ne]; simp [L₁]
      have hL₁last : L₁.getLast hL₁ne = T[i]'(by omega) := by
        rw [List.getLast_eq_getElem hL₁ne]; simp only [L₁, hL₁len, List.getElem_take]; congr 1
      have hL₂head : L₂.head hL₂ne = T[i + 1]'hi := by
        rw [List.head_eq_getElem_zero hL₂ne]; simp [L₂]
      have hL₂last : L₂.getLast hL₂ne = b := by
        have : T.getLast hTne = L₂.getLast hL₂ne := by
          conv_lhs => simp only [hTsplit, List.getLast_append_of_ne_nil _ hL₂ne]
        exact this.symm
      have hHch : H.IsChain ctx.G.Adj := isChain_append_adj_of (isChain_reverse_of hL₁ch) hL₂ch
        (fun _ _ => by rw [List.getLast_reverse, hL₁head, hL₂head]; exact hadj0)
      have hHmem : ∀ v, v ∈ H ↔ v ∈ T := fun v => by (conv_rhs => rw [hTsplit]); simp [H]
      have hHhead : H.head hHne = T[i]'(by omega) := by
        rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL₁ne), List.head_reverse, hL₁last]
      have hHlast : H.getLast hHne = b := by
        rw [List.getLast_append_of_ne_nil _ hL₂ne, hL₂last]
      have hneb : T[i]'(by omega) ≠ b := fun heq => by
        rw [← hlast_eq] at heq
        have hfin : (⟨i, by omega⟩ : Fin T.length) = ⟨T.length - 1, by omega⟩ :=
          List.nodup_iff_injective_getElem.mp hnd heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      exact ctx.mem_segHamHeads.mpr ⟨List.getElem_mem _, hneb, H, hHne, hHnd, hHch, hHmem, hHhead, hHlast⟩
  have hdown : ∀ i j (hj : j < T.length) (_hij : i ≤ j), T[j]'hj ∈ A → T[i]'(by omega) ∈ A := by
    intro i j
    induction j with
    | zero =>
      intro hj hij h0
      have hi0 : i = 0 := by omega
      subst hi0; exact h0
    | succ j ih =>
      intro hj hij hjA
      by_cases heq : i = j + 1
      · subst heq; exact hjA
      · exact ih (by omega) (by omega) (hdown_step j hj hjA)
  let Idx : Finset (Fin T.length) := Finset.univ.filter (fun i => T[i.1]'i.2 ∈ A)
  have hIdx_card : Idx.card = A.card := by
    let f : Fin T.length → α := fun i => T[i.1]'i.2
    have hfinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
    have himg : Idx.image f = A := by
      ext v; simp only [Finset.mem_image, Idx, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, hiA, rfl⟩; exact hiA
      · intro hvA
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ctx.mem_segHamHeads.mp hvA).1
        exact ⟨⟨i, hi⟩, hvA, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj]
  have hprefix : ∀ i (hi : i < T.length), T[i]'hi ∈ A ↔ i < A.card := by
    intro i hi
    constructor
    · intro hiA
      have hsub : (Finset.univ : Finset (Fin (i + 1))).image (fun j => (⟨j.1, by omega⟩ : Fin T.length)) ⊆ Idx := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j.1 i hi (by omega) hiA⟩
      have hinj : Function.Injective (fun j : Fin (i + 1) => (⟨j.1, by omega⟩ : Fin T.length)) :=
        fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)
      have hle : i + 1 ≤ Idx.card := by
        calc i + 1 = ((Finset.univ : Finset (Fin (i + 1))).image
              (fun j => (⟨j.1, by omega⟩ : Fin T.length))).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          _ ≤ Idx.card := Finset.card_le_card hsub
      omega
    · intro hilt
      by_contra hnotA
      have hsub : Idx ⊆ (Finset.univ : Finset (Fin i)).image (fun j => (⟨j.1, by omega⟩ : Fin T.length)) := by
        intro x hx
        have hxA : T[x.1]'x.2 ∈ A := (Finset.mem_filter.mp hx).2
        have hxlt : x.1 < i := by
          by_contra hge; exact hnotA (hdown i x.1 x.2 (by omega) hxA)
        exact Finset.mem_image.mpr ⟨⟨x.1, hxlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hinj : Function.Injective (fun j : Fin i => (⟨j.1, by omega⟩ : Fin T.length)) :=
        fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)
      have hle : Idx.card ≤ i := by
        calc Idx.card ≤ ((Finset.univ : Finset (Fin i)).image
              (fun j => (⟨j.1, by omega⟩ : Fin T.length))).card := Finset.card_le_card hsub
          _ = i := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      omega
  have hm1 : 1 ≤ A.card := by have := (hprefix 0 (by omega)).mp h0_mem; omega
  have hm2 : A.card + 1 < T.length := by
    have := mt (hprefix (T.length - 2) (by omega)).mpr hpen_not; omega
  exact ⟨⟨hm1, hm2⟩, hprefix⟩

/-- Helper for Theorem B2.4: any chain `K` on `T.take m` bridging `T[m]` to `T[j]`
(`m < j < T.length - 1`) places `T[j - 1]` into `segHamHeads T b`, contradicting the prefix bound. -/
private lemma segHamHeads_bridge_contra {α : Type*} [Fintype α] [DecidableEq α]
    (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    {m j : ℕ} (hm1 : 1 ≤ m) (hj1 : m < j) (hj2 : j < T.length - 1)
    (hprefix : ∀ i (hi : i < T.length),
      T[i]'hi ∈ ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) ↔ i < m)
    {K : List α} (hKne : K ≠ []) (hKnd : K.Nodup) (hKch : K.IsChain ctx.G.Adj)
    (hKmem : ∀ v, v ∈ K ↔ v ∈ T.take m)
    (hKhead : ctx.G.Adj (T[m]'(by omega)) (K.head hKne))
    (hKlast : ctx.G.Adj (K.getLast hKne) (T[j]'(by omega))) : False := by
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  set b := T.getLast hTne
  have hlast_eq : T[T.length - 1]'(by omega) = b := (List.getLast_eq_getElem hTne).symm
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : List α, P₁ = T.take m := ⟨T.take m, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : List α, P₂ = (T.drop m).take (j - m) := ⟨(T.drop m).take (j - m), rfl⟩
  obtain ⟨P₃, hP₃⟩ : ∃ P₃ : List α, P₃ = T.drop j := ⟨T.drop j, rfl⟩
  have hTsplit : T = P₁ ++ (P₂ ++ P₃) := by
    rw [hP₁, hP₂, hP₃]
    have h1 : T = T.take m ++ T.drop m := (List.take_append_drop m T).symm
    have h2 : T.drop m = (T.drop m).take (j - m) ++ (T.drop m).drop (j - m) :=
      (List.take_append_drop (j - m) (T.drop m)).symm
    have h3 : (T.drop m).drop (j - m) = T.drop j := by rw [List.drop_drop]; congr 1; omega
    rw [h3] at h2
    exact h1.trans (congrArg (T.take m ++ ·) h2)
  have hP₂len : P₂.length = j - m := by rw [hP₂, List.length_take, List.length_drop]; omega
  have hP₂ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP₃ne : P₃ ≠ [] := List.ne_nil_of_length_pos (by rw [hP₃, List.length_drop]; omega)
  have hnd_sp : (P₁ ++ (P₂ ++ P₃)).Nodup := by rwa [← hTsplit]
  have hch_sp : (P₁ ++ (P₂ ++ P₃)).IsChain ctx.G.Adj := by rwa [← hTsplit]
  have ⟨_, hP₂₃nd, hdisj1⟩ := List.nodup_append.mp hnd_sp
  have ⟨hP₂nd, hP₃nd, hdisj23⟩ := List.nodup_append.mp hP₂₃nd
  have hP₂₃ch : (P₂ ++ P₃).IsChain ctx.G.Adj := isChain_of_append_r_bj hch_sp
  have hP₂ch : P₂.IsChain ctx.G.Adj := isChain_of_append_l_bj hP₂₃ch
  have hP₃ch : P₃.IsChain ctx.G.Adj := isChain_of_append_r_bj hP₂₃ch
  have hP₂head : P₂.head hP₂ne = T[m]'(by omega) := by
    rw [List.head_eq_getElem_zero hP₂ne]; subst hP₂; simp
  have hP₂last : P₂.getLast hP₂ne = T[j - 1]'(by omega) := by
    rw [List.getLast_eq_getElem hP₂ne]
    have hidx : P₂.length - 1 < P₂.length := by omega
    have hval : P₂[P₂.length - 1]'hidx = T[m + (j - m - 1)]'(by omega) := by
      subst hP₂; simp [hP₂len]
    rw [hval]; congr 1; omega
  have hP₃head : P₃.head hP₃ne = T[j]'(by omega) := by
    rw [List.head_eq_getElem_zero hP₃ne]; subst hP₃; simp
  have hP₃last : P₃.getLast hP₃ne = b := by
    have hne23 : P₂ ++ P₃ ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP₃ne
    have hne123 : P₁ ++ (P₂ ++ P₃) ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne23
    have h1 : (P₁ ++ (P₂ ++ P₃)).getLast hne123 = P₃.getLast hP₃ne := by
      rw [List.getLast_append_of_ne_nil _ hne23, List.getLast_append_of_ne_nil _ hP₃ne]
    have h2 : (P₁ ++ (P₂ ++ P₃)).getLast hne123 = T.getLast hTne := by
      congr 1; exact hTsplit.symm
    exact h1.symm.trans h2
  have hKmem₁ : ∀ v, v ∈ K ↔ v ∈ P₁ := fun v => by rw [hP₁]; exact hKmem v
  obtain ⟨H, hHdef⟩ : ∃ H : List α, H = P₂.reverse ++ K ++ P₃ := ⟨P₂.reverse ++ K ++ P₃, rfl⟩
  have hHne : H ≠ [] := by
    rw [hHdef]
    exact List.append_ne_nil_of_left_ne_nil
      (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hP₂ne) _) _
  have hHnd : H.Nodup := by
    rw [hHdef]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr hP₂nd, hKnd, ?_⟩, hP₃nd, ?_⟩
    · intro x hx y hy hxy
      exact hdisj1 y ((hKmem₁ y).mp hy) x (List.mem_append_left _ (List.mem_reverse.mp hx)) hxy.symm
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx2 | hxK
      · exact hdisj23 x (List.mem_reverse.mp hx2) y hy hxy
      · exact hdisj1 x ((hKmem₁ x).mp hxK) y (List.mem_append_right _ hy) hxy
  have hH12 : (P₂.reverse ++ K).IsChain ctx.G.Adj :=
    isChain_append_adj_of (isChain_reverse_of hP₂ch) hKch (fun _ _ => by
      rw [List.getLast_reverse, hP₂head]; exact hKhead)
  have hHch : H.IsChain ctx.G.Adj := by
    rw [hHdef]
    exact isChain_append_adj_of hH12 hP₃ch (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hKne, hP₃head]; exact hKlast)
  have hHmem : ∀ v, v ∈ H ↔ v ∈ T := fun v => by
    rw [hHdef, hTsplit]
    simp only [List.mem_append, List.mem_reverse, hKmem₁ v]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hHhead : H.head hHne = T[j - 1]'(by omega) := by
    have hHne' : P₂.reverse ++ K ++ P₃ ≠ [] := by rwa [← hHdef]
    have h1 : H.head hHne = (P₂.reverse ++ K ++ P₃).head hHne' := by congr 1
    rw [h1, List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hP₂ne) _),
      List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hP₂ne), List.head_reverse, hP₂last]
  have hHlast : H.getLast hHne = b := by
    have hHne' : P₂.reverse ++ K ++ P₃ ≠ [] := by rwa [← hHdef]
    have h1 : H.getLast hHne = (P₂.reverse ++ K ++ P₃).getLast hHne' := by congr 1
    rw [h1, List.getLast_append_of_ne_nil _ hP₃ne, hP₃last]
  have hneb : T[j - 1]'(by omega) ≠ b := fun heq => by
    rw [← hlast_eq] at heq
    have hfin : (⟨j - 1, by omega⟩ : Fin T.length) = ⟨T.length - 1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hjm1A : T[j - 1]'(by omega) ∈ ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) := by
    refine ctx.mem_segHamHeads.mpr ⟨List.getElem_mem _, hneb, H, hHne, hHnd, hHch, hHmem, hHhead, hHlast⟩
  have hlt_m : j - 1 < m := (hprefix (j - 1) (by omega)).mp hjm1A
  omega

/-- Pure list/graph core of Theorem B2.4: given a `Nodup` `G`-chain `T` (`3 ≤ |T|`, tail `b`)
whose `A := segHamHeads T b` is a clique with `∀ u ∈ A, ¬ G.Adj u b`, `A` is an exact prefix
`{T[0], …, T[A.card - 1]}` (`1 ≤ A.card`, `A.card + 1 < T.length`) and `T[A.card]` is the
unique neighbor of `A` in `T \ A`. -/
private lemma segHamHeads_prefix_and_cut {α : Type*} [Fintype α] [DecidableEq α]
    (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    (hAcl : ctx.G.IsClique (ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) : Set α))
    (hno_cyc : ∀ u ∈ ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))),
      ¬ ctx.G.Adj u (T.getLast (List.ne_nil_of_length_pos (by omega)))) :
    let hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
    let b := T.getLast hTne
    let A := ctx.segHamHeads T b
    ∃ hm : 1 ≤ A.card ∧ A.card + 1 < T.length,
      (∀ i (hi : i < T.length), T[i]'hi ∈ A ↔ i < A.card) ∧
      let z := T[A.card]'(by omega)
      z ∈ T ∧ z ∉ A ∧ z ≠ b ∧
      ∀ u ∈ A, ∀ w ∈ T, ctx.G.Adj u w → w ∈ A ∨ w = z := by
  classical
  intro hTne b A
  obtain ⟨⟨hm1, hm2⟩, hprefix⟩ := segHamHeads_prefix ctx hT3 hnd hch hAcl hno_cyc
  have hlast_eq : T[T.length - 1]'(by omega) = b := (List.getLast_eq_getElem hTne).symm
  have hcut : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < T.length)
      (hprefix : ∀ i (hi : i < T.length), T[i]'hi ∈ A ↔ i < m),
      let z := T[m]'(by omega)
      z ∈ T ∧ z ∉ A ∧ z ≠ b ∧
      ∀ u ∈ A, ∀ w ∈ T, ctx.G.Adj u w → w ∈ A ∨ w = z := by
    intro m hm1 hm2 hprefix
    let z := T[m]'(by omega)
    have h0_mem : T[0]'(by omega) ∈ A := (hprefix 0 (by omega)).mpr (by omega)
    have hzT : z ∈ T := List.getElem_mem _
    have hznotA : z ∉ A := mt (hprefix m (by omega)).mp (by omega)
    have hzneb : z ≠ b := fun heq => by
      rw [← hlast_eq] at heq
      have hfin : (⟨m, by omega⟩ : Fin T.length) = ⟨T.length - 1, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    have htake_eq_A : ∀ v, v ∈ T.take m ↔ v ∈ A := by
      intro v; constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have hlt : i < m := by simp at hi; omega
        simp only [List.getElem_take]
        exact (hprefix i (by omega)).mpr hlt
      · intro hvA
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ctx.mem_segHamHeads.mp hvA).1
        have hlt : i < m := (hprefix i hi).mp hvA
        have hmem : (T.take m)[i]'(by simp; omega) ∈ T.take m := List.getElem_mem _
        simpa only [List.getElem_take] using hmem
    have hsubcaseA : ∀ (i j : ℕ) (hi : i < m) (hj1 : m < j) (hj2 : j < T.length - 1),
        (m = 1 ∨ i < m - 1) → ¬ ctx.G.Adj (T[i]'(by omega)) (T[j]'(by omega)) := by
      intro i j hi hj1 hj2 hcond hadj
      have htm_adj : ctx.G.Adj (T[m]'(by omega)) (T[m - 1]'(by omega)) := by
        have := isChain_getElem_adj hch (i := m - 1) (by omega)
        have heq : m - 1 + 1 = m := by omega
        exact (by simpa only [heq] using this : ctx.G.Adj (T[m - 1]'(by omega)) (T[m]'(by omega))).symm
      rcases hcond with hm_eq1 | hilt
      · have hi0 : i = 0 := by omega
        have hm1_0 : m - 1 = 0 := by omega
        have hKmem : ∀ v, v ∈ [T[0]'(by omega)] ↔ v ∈ T.take m := fun v => by
          rw [htake_eq_A, List.mem_singleton]
          constructor
          · rintro rfl; exact h0_mem
          · intro hvA
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (ctx.mem_segHamHeads.mp hvA).1
            have hr0 : r = 0 := by have := (hprefix r hr).mp hvA; omega
            subst hr0; rfl
        exact segHamHeads_bridge_contra ctx hT3 hnd hch hm1 hj1 hj2 hprefix
          (List.cons_ne_nil _ _) (List.nodup_singleton _) (List.isChain_singleton _) hKmem
          (by simpa only [List.head_singleton, hm1_0] using htm_adj)
          (by simpa only [List.getLast_singleton, hi0] using hadj)
      · have hne : T[m - 1]'(by omega) ≠ T[i]'(by omega) := fun heq => by
          have hfin : (⟨m - 1, by omega⟩ : Fin T.length) = ⟨i, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hnd heq
          have := congrArg Fin.val hfin; dsimp at this; omega
        obtain ⟨K, hKne, hKnd, hKch, hKmemA, hKh, hKl⟩ := clique_chain_between_bj (S := A)
          (fun x hx y hy hxy => hAcl hx hy hxy)
          ((hprefix (m - 1) (by omega)).mpr (by omega))
          ((hprefix i (by omega)).mpr hi) hne
        exact segHamHeads_bridge_contra ctx hT3 hnd hch hm1 hj1 hj2 hprefix hKne hKnd hKch
          (fun v => (hKmemA v).trans (htake_eq_A v).symm)
          (by rwa [hKh]) (by rwa [hKl])
    refine ⟨hzT, hznotA, hzneb, ?_⟩
    intro u huA w hwT huw
    by_cases hwA : w ∈ A
    · exact Or.inl hwA
    · right
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ctx.mem_segHamHeads.mp huA).1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwT
      have him : i < m := (hprefix i hi).mp huA
      have hjm : m ≤ j := by by_contra hlt; exact hwA ((hprefix j hj).mpr (by omega))
      have hjl : j < T.length - 1 := by
        by_contra hge
        have hjeq : j = T.length - 1 := by omega
        subst hjeq; exact hno_cyc _ huA (by change ctx.G.Adj _ b; rw [← hlast_eq]; exact huw)
      by_cases hjeqm : j = m
      · subst hjeqm; rfl
      · exfalso
        have hjm_lt : m < j := by omega
        by_cases hcond : m = 1 ∨ i < m - 1
        · exact hsubcaseA i j him hjm_lt hjl hcond huw
        · have hm2_ge : 2 ≤ m := by omega
          have hi_eq : i = m - 1 := by omega
          obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp huA
          let A' : Finset α := A.erase (T[m - 1]'(by omega))
          let Sidx : Finset (Fin H.length) := Finset.univ.filter (fun p => H[p.1]'p.2 ∈ A')
          have hS_ne : Sidx.Nonempty := by
            obtain ⟨p0, hp0, hp0_eq⟩ := List.getElem_of_mem ((hHmem (T[0]'(by omega))).mpr (List.getElem_mem _))
            refine ⟨⟨p0, hp0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩⟩
            · intro heq; rw [hp0_eq] at heq
              have hfin : (⟨0, by omega⟩ : Fin T.length) = ⟨m - 1, by omega⟩ :=
                List.nodup_iff_injective_getElem.mp hnd heq
              have := congrArg Fin.val hfin; dsimp at this; omega
            · rw [hp0_eq]; exact h0_mem
          let pmax : Fin H.length := Sidx.max' hS_ne
          have hpmax_mem : H[pmax.1]'pmax.2 ∈ A' := (Finset.mem_filter.mp (Finset.max'_mem Sidx hS_ne)).2
          have hpmax_A : H[pmax.1]'pmax.2 ∈ A := (Finset.mem_erase.mp hpmax_mem).2
          have hpmax_ne : H[pmax.1]'pmax.2 ≠ T[m - 1]'(by omega) := (Finset.mem_erase.mp hpmax_mem).1
          have hpmax_lt : pmax.1 + 1 < H.length := by
            by_contra hge
            have heq : pmax.1 = H.length - 1 := by omega
            have hlastH : H[pmax.1]'pmax.2 = b := by
              have := (List.getLast_eq_getElem hHne).symm.trans hHl
              simpa only [heq] using this
            exact (ctx.mem_segHamHeads.mp hpmax_A).2.1 hlastH
          have hadj_H : ctx.G.Adj (H[pmax.1]'pmax.2) (H[pmax.1 + 1]'hpmax_lt) :=
            isChain_getElem_adj hHch hpmax_lt
          have hnext_notA' : H[pmax.1 + 1]'hpmax_lt ∉ A' := by
            intro hmem
            have hle : (⟨pmax.1 + 1, hpmax_lt⟩ : Fin H.length) ≤ pmax :=
              Finset.le_max' Sidx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
            have : pmax.1 + 1 ≤ pmax.1 := hle
            omega
          have hnext_ne_m1 : H[pmax.1 + 1]'hpmax_lt ≠ T[m - 1]'(by omega) := by
            intro heq
            have hH0 : H[0]'(by omega) = T[m - 1]'(by omega) := by
              rw [← List.head_eq_getElem_zero hHne, hHh]; simp only [hi_eq]
            rw [← hH0] at heq
            have hfin : (⟨pmax.1 + 1, hpmax_lt⟩ : Fin H.length) = ⟨0, by omega⟩ :=
              List.nodup_iff_injective_getElem.mp hHnd heq
            have := congrArg Fin.val hfin; dsimp at this; omega
          have hnext_notA : H[pmax.1 + 1]'hpmax_lt ∉ A := fun hA =>
            hnext_notA' (Finset.mem_erase.mpr ⟨hnext_ne_m1, hA⟩)
          obtain ⟨i', hi', hi'_eq⟩ := List.getElem_of_mem ((hHmem _).mp (List.getElem_mem pmax.2))
          obtain ⟨j', hj', hj'_eq⟩ := List.getElem_of_mem ((hHmem _).mp (List.getElem_mem hpmax_lt))
          have hi'm : i' < m := (hprefix i' hi').mp (hi'_eq ▸ hpmax_A)
          have hi'lt : i' < m - 1 := by
            by_contra hge
            have heq : i' = m - 1 := by omega
            exact hpmax_ne (hi'_eq.symm.trans (by simp only [heq]))
          have hj'm : m ≤ j' := by
            by_contra hlt; exact hnext_notA (hj'_eq ▸ (hprefix j' hj').mpr (by omega))
          have hu'w' : ctx.G.Adj (T[i']'hi') (T[j']'hj') := by rwa [hi'_eq, hj'_eq]
          have hj'l : j' < T.length - 1 := by
            by_contra hge
            have hjeq : j' = T.length - 1 := by omega
            subst hjeq; exact hno_cyc _ (hi'_eq ▸ hpmax_A) (by change ctx.G.Adj _ b; rw [← hlast_eq]; exact hu'w')
          by_cases hj'eqm : j' = m
          · have hne' : T[i']'hi' ≠ T[m - 1]'(by omega) := fun heq => by
              have hfin : (⟨i', hi'⟩ : Fin T.length) = ⟨m - 1, by omega⟩ :=
                List.nodup_iff_injective_getElem.mp hnd heq
              have := congrArg Fin.val hfin; dsimp at this; omega
            obtain ⟨K, hKne, hKnd, hKch, hKmemA, hKh, hKl⟩ := clique_chain_between_bj (S := A)
              (fun x hx y hy hxy => hAcl hx hy hxy)
              ((hprefix i' hi').mpr hi'm)
              ((hprefix (m - 1) (by omega)).mpr (by omega)) hne'
            have hu'm : ctx.G.Adj (T[m]'(by omega)) (T[i']'hi') := by
              have : T[j']'hj' = T[m]'(by omega) := by congr 1
              rw [← this]; exact hu'w'.symm
            exact segHamHeads_bridge_contra ctx hT3 hnd hch hm1 hjm_lt hjl hprefix hKne hKnd hKch
              (fun v => (hKmemA v).trans (htake_eq_A v).symm)
              (by rw [hKh]; exact hu'm)
              (by rw [hKl]; simpa only [hi_eq] using huw)
          · exact hsubcaseA i' j' hi'm (by omega) hj'l (Or.inr hi'lt) hu'w'
  exact ⟨⟨hm1, hm2⟩, hprefix, hcut A.card hm1 hm2 hprefix⟩

/-- **Theorem B2.4 (`Non-Hamiltonian Front Segment Clique-Cap`)**:
For any valid path `P` whose front segment `T₀` (`3 ≤ T₀.length`, tail `b₀`) has no Hamiltonian
cycle (`∀ u ∈ segHamHeads T₀ b₀, ¬ G.Adj u b₀`):
1. `A := segHamHeads T₀ b₀` is a clique in `G`;
2. `A` is a nonempty proper prefix `{T₀[0], …, T₀[A.card - 1]}` (`1 ≤ A.card`, `A.card + 1 < T₀.length`);
3. `z^* := T₀[A.card]` (`z^* ∈ T₀`, `z^* ∉ A`, `z^* ≠ b₀`) is the unique cut-neighbor of `A` inside `T₀`. -/
theorem b2_nonHam_front_clique_cap
    {α : Type*} [Fintype α] [DecidableEq α] (ctx : B2Setup α)
    {P : List α} (hP : ctx.IsValidPath P)
    (hT₀3 : 3 ≤ ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).length)
    (hno_cyc :
      let T₀ := (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)
      let b₀ := T₀.getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
      ∀ u ∈ ctx.segHamHeads T₀ b₀, ¬ ctx.G.Adj u b₀) :
    let T₀ := (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)
    let b₀ := T₀.getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
    let A := ctx.segHamHeads T₀ b₀
    ctx.G.IsClique (A : Set α) ∧
    (∃ hm : 1 ≤ A.card ∧ A.card + 1 < T₀.length,
      (∀ i (hi : i < T₀.length), T₀[i]'hi ∈ A ↔ i < A.card) ∧
      let z := T₀[A.card]'(by omega)
      z ∈ T₀ ∧ z ∉ A ∧ z ≠ b₀ ∧
      ∀ u ∈ A, ∀ w ∈ T₀, ctx.G.Adj u w → w ∈ A ∨ w = z) := by
  classical
  intro T₀ b₀ A
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  have hT₀nd : T₀.Nodup := ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)
  have hT₀ch : T₀.IsChain ctx.G.Adj := ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)
  have hAcl : ctx.G.IsClique (A : Set α) := by
    intro u₁ hu₁ u₂ hu₂ hne
    by_contra hnadj
    obtain ⟨hIR_ind, hIR_card⟩ := ctx.I_R_indep hP
    let f : Fin (ctx.k + 1) → α := fun i =>
      ((splitByX ctx.X_G P)[i.1]'(by omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
    let IR : Finset α := insert ctx.r₀ (Finset.univ.image f)
    have hnot_IR : ∀ u ∈ A, u ∉ IR := by
      intro u hu huIR
      rcases Finset.mem_insert.mp huIR with rfl | himg
      · exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) _
          (ctx.mem_segHamHeads.mp hu).1).2 rfl
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
        by_cases hi0 : i.1 = 0
        · have heq : f i = b₀ := by dsimp only [f, b₀, T₀]; congr 2
          exact (ctx.mem_segHamHeads.mp hu).2.1 (hi.symm.trans heq)
        · exact ctx.splitByX_seg_disjoint hP 0 (by omega) i.1 (by omega) (Ne.symm hi0) u
            (ctx.mem_segHamHeads.mp hu).1 (by rw [← hi]; exact List.getLast_mem _)
    have hnadj_IR : ∀ u ∈ A, ∀ v ∈ IR, ¬ ctx.G.Adj u v := by
      intro u hu v hvIR
      rcases Finset.mem_insert.mp hvIR with rfl | himg
      · intro hadj
        exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) u
          (ctx.mem_segHamHeads.mp hu).1).1 ((ctx.hNr₀ u).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        by_cases hi0 : i.1 = 0
        · have heq : f i = b₀ := by dsimp only [f, b₀, T₀]; congr 2
          rw [heq]; exact hno_cyc u hu
        · exact (ctx.front_nonlast_not_adj_last_pos hP hu (by omega) (by omega)).1
    let I := insert u₁ (insert u₂ IR)
    have hI_ind : ctx.G.IsIndepSet (I : Set α) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · exact hab rfl
      · rcases Finset.mem_insert.mp hb' with rfl | hbIR
        · exact hnadj hadj
        · exact hnadj_IR a hu₁ b hbIR hadj
      · rcases Finset.mem_insert.mp ha' with rfl | haIR
        · exact hnadj hadj.symm
        · exact hnadj_IR b hu₁ a haIR hadj.symm
      · rcases Finset.mem_insert.mp ha' with rfl | haIR <;>
        rcases Finset.mem_insert.mp hb' with rfl | hbIR
        · exact hab rfl
        · exact hnadj_IR a hu₂ b hbIR hadj
        · exact hnadj_IR b hu₂ a haIR hadj.symm
        · exact hIR_ind haIR hbIR hab hadj
    have hI_card : I.card = ctx.k + 4 := by
      have hu1_not : u₁ ∉ insert u₂ IR := fun h => by
        rcases Finset.mem_insert.mp h with rfl | hIR
        · exact hne rfl
        · exact hnot_IR u₁ hu₁ hIR
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem (hnot_IR u₂ hu₂), hIR_card]
    have hle := ctx.hα I hI_ind
    omega
  exact ⟨hAcl, segHamHeads_prefix_and_cut ctx hT₀3 hT₀nd hT₀ch hAcl hno_cyc⟩

/-! ### Section 4: Case B Setup, Theorem B2.5 & Type 1 NC-2 Elimination -/

section CaseBProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Negation of Case A: every valid path with front segment in `U` has its head isolated from `U \ T₀`. -/
private def CaseB (ctx : B2Setup α) : Prop :=
  ∀ (P : List α) (hP : ctx.IsValidPath P),
    (∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U) →
    ∀ w ∈ ctx.U,
      w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) →
      ¬ ctx.G.Adj
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w

private def trivialInv (ctx : B2Setup α) : PathInv ctx where
  P _ := True
  rev _ _ _ := trivial
  reord _ _ _ _ _ _ _ _ _ := trivial
  rot _ _ _ _ _ _ := trivial

private lemma isClosedInU_reverse (ctx : B2Setup α) {T : List α} :
    IsClosedInU ctx T.reverse ↔ IsClosedInU ctx T := by
  unfold IsClosedInU
  simp only [List.mem_reverse]

private lemma caseB_head0_iso (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hT₀U : ∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U)
    {w : α}
    (hadj : ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w) :
    w ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∨ w ∈ ctx.X_G := by
  by_contra hnot; push Not at hnot
  obtain ⟨hwT0, hwX⟩ := hnot
  have hwU : w ∈ ctx.U := ctx.mem_U.mpr ⟨hwX, fun hwY =>
    ctx.Ystar_not_adj_U hwY (hT₀U _ (List.head_mem _)) hadj.symm⟩
  exact hB P hP hT₀U w hwU hwT0 hadj

private lemma caseB_segHamHead_iso (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hT₀U : ∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U)
    {u : α}
    (hu : u ∈ ctx.segHamHeads
      ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega))
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))))
    {w : α} (huw : ctx.G.Adj u w) :
    w ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∨ w ∈ ctx.X_G := by
  obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu
  obtain ⟨P1, hP1, _, hsp1, _⟩ := reorder_front_inv ctx (trivialInv ctx) hP trivial hHne hHnd hHch hHmem hHl
  have h01 : (splitByX ctx.X_G P1)[0]'(by rw [ctx.splitByX_length_eq hP1]; omega) = H := by
    simp only [hsp1, List.getElem_set_self]
  have hHU : ∀ v ∈ H, v ∈ ctx.U := fun v hv => hT₀U v ((hHmem v).mp hv)
  have hres := caseB_head0_iso ctx hB hP1 (by simpa only [h01] using hHU)
    (by simpa only [h01, hHh] using huw)
  simp only [h01] at hres
  exact hres.imp (fun h => (hHmem w).mp h) id

/-- Unified `S = insert z X_G` cut-kill wrapper: if `iA ≠ iNC` have `z ∈ Ts[iA]`, a nonempty
`A ⊆ Ts[iA] \ {z}` closed in `G - (X_G ∪ {z})`, `Ts[iNC]` non-clique, and all `U`-segments outside
`{iA, iNC, iEx}` are closed in `G - X_G`, then `False`. -/
private lemma kill_cut_from_three_excl (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {iA iNC iEx : Fin (ctx.k + 1)} (hi_ne : iA ≠ iNC)
    (hiA_len : 2 ≤ ((splitByX ctx.X_G P)[iA.1]'(by rw [ctx.splitByX_length_eq hP]; exact iA.2)).length)
    {z : α} (hz_mem : z ∈ (splitByX ctx.X_G P)[iA.1]'(by rw [ctx.splitByX_length_eq hP]; exact iA.2))
    {A : Finset α} (hAne : A.Nonempty)
    (hA_sub : ∀ u ∈ A, u ∈ (splitByX ctx.X_G P)[iA.1]'(by rw [ctx.splitByX_length_eq hP]; exact iA.2))
    (hz_notA : z ∉ A)
    (hA_closed : ∀ u ∈ A, ∀ w, ctx.G.Adj u w → w ∈ A ∨ w = z ∨ w ∈ ctx.X_G)
    (hNC : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[iNC.1]'(by rw [ctx.splitByX_length_eq hP]; exact iNC.2)).toFinset : Set α))
    (hClosed : ∀ i : Fin (ctx.k + 1),
      2 ≤ ((splitByX ctx.X_G P)[i.1]'(by rw [ctx.splitByX_length_eq hP]; exact i.2)).length →
      i ≠ iA → i ≠ iNC → i ≠ iEx →
      IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by rw [ctx.splitByX_length_eq hP]; exact i.2))) :
    False := by
  classical
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hTA_U : ∀ u ∈ (splitByX ctx.X_G P)[iA.1]'(by omega), u ∈ ctx.U :=
    (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hiA_len
  have hzU : z ∈ ctx.U := hTA_U z hz_mem
  let S := insert z ctx.X_G
  let H := ctx.G.induce ((S : Set α)ᶜ)
  let GoodIdx : Finset (Fin (ctx.k + 1)) := uSegIdx ctx hP \ {iA, iNC, iEx}
  have hGood_card : ctx.s - 3 ≤ GoodIdx.card := by
    have h1 := Finset.le_card_sdiff ({iA, iNC, iEx} : Finset (Fin (ctx.k + 1))) (uSegIdx ctx hP)
    have h2 : ({iA, iNC, iEx} : Finset (Fin (ctx.k + 1))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    rw [uSegIdx_card ctx hP] at h1
    change ctx.s - 3 ≤ (uSegIdx ctx hP \ {iA, iNC, iEx}).card
    omega
  have hGood_props : ∀ i ∈ GoodIdx,
      (∀ u ∈ (splitByX ctx.X_G P)[i.1]'(by omega), u ∈ ctx.U) ∧
      z ∉ (splitByX ctx.X_G P)[i.1]'(by omega) ∧
      IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)) := by
    intro i hi
    obtain ⟨hiU, hiNot⟩ := Finset.mem_sdiff.mp hi
    have h2 : 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length := (Finset.mem_filter.mp hiU).2
    have hneA : i ≠ iA := fun h => hiNot (by simp [h])
    have hneNC : i ≠ iNC := fun h => hiNot (by simp [h])
    have hneEx : i ≠ iEx := fun h => hiNot (by simp [h])
    exact ⟨(seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp h2,
      fun hz_i => ctx.splitByX_seg_disjoint hP iA.1 (by omega) i.1 (by omega)
        (fun h => hneA (Fin.ext h.symm)) z hz_mem hz_i,
      hClosed i h2 hneA hneNC hneEx⟩
  have hGood_headS : ∀ i (hi : i ∈ GoodIdx),
      ((splitByX ctx.X_G P)[i.1]'(by omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∉ S := by
    intro i hi hmem
    have ⟨hU, hnz, _⟩ := hGood_props i hi
    rcases Finset.mem_insert.mp hmem with heq | hx
    · exact hnz (heq ▸ List.head_mem _)
    · exact (ctx.mem_U.mp (hU _ (List.head_mem _))).1 hx
  let fComp : {i : Fin (ctx.k + 1) // i ∈ GoodIdx} → H.ConnectedComponent := fun i =>
    H.connectedComponentMk ⟨((splitByX ctx.X_G P)[i.1.1]'(by omega)).head
      (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)), hGood_headS i.1 i.2⟩
  have hfComp_spec : ∀ (i : {i : Fin (ctx.k + 1) // i ∈ GoodIdx}),
      fComp i ∈ ctx.uComps S ∧
      (∀ v (hvS : v ∉ S), H.connectedComponentMk ⟨v, hvS⟩ = fComp i ↔
        v ∈ (splitByX ctx.X_G P)[i.1.1]'(by omega)) ∧
      ¬ adjComp ctx.G S z (fComp i) := by
    intro ⟨i, hi⟩
    have ⟨hU, hnz, hcl⟩ := hGood_props i hi
    exact closed_seg_props ctx (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
      (ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)) hU hcl hzU hnz
  have hfComp_inj : Function.Injective fComp := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hij : i.1 ≠ j.1 := fun h => hne (Subtype.ext (Fin.ext h))
    have hmem_j : ((splitByX ctx.X_G P)[i.1]'(by omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) ∈
        (splitByX ctx.X_G P)[j.1]'(by omega) :=
      ((hfComp_spec ⟨j, hj⟩).2.1 _ (hGood_headS i hi)).mp heq
    exact ctx.splitByX_seg_disjoint hP i.1 (by omega) j.1 (by omega) hij _ (List.head_mem _) hmem_j
  let Closed : Finset H.ConnectedComponent := GoodIdx.attach.image fComp
  have hClosed_sub : Closed ⊆ ctx.uComps S := by
    intro c hc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact (hfComp_spec i).1
  have hClosed_card : ctx.s - 3 ≤ Closed.card := by
    rw [Finset.card_image_of_injective _ hfComp_inj, Finset.card_attach]; exact hGood_card
  have hClosed_noz : ∀ c ∈ Closed, ¬ adjComp ctx.G S z c := by
    intro c hc; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact (hfComp_spec i).2.2
  -- Component `cA` for `A ⊆ Ts[iA] \ {z}`
  obtain ⟨a₀, ha₀A⟩ := hAne
  have hA_notS : ∀ u ∈ A, u ∉ S := fun u hu hmem => by
    rcases Finset.mem_insert.mp hmem with rfl | hx
    · exact hz_notA hu
    · exact (ctx.mem_U.mp (hTA_U u (hA_sub u hu))).1 hx
  let cA : H.ConnectedComponent := H.connectedComponentMk ⟨a₀, hA_notS a₀ ha₀A⟩
  have hcA_mem : cA ∈ ctx.uComps S :=
    ctx.mk_mem_uComps (Finset.subset_insert z ctx.X_G) (hTA_U a₀ (hA_sub a₀ ha₀A)) (hA_notS a₀ ha₀A)
  have hcA_not : cA ∉ Closed := by
    intro hc; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hc
    have ha₀_i : a₀ ∈ (splitByX ctx.X_G P)[i.1]'(by omega) :=
      ((hfComp_spec ⟨i, hi⟩).2.1 a₀ (hA_notS a₀ ha₀A)).mp heq.symm
    have hneA : i ≠ iA := fun h => (Finset.mem_sdiff.mp hi).2 (by simp [h])
    exact ctx.splitByX_seg_disjoint hP iA.1 (by omega) i.1 (by omega)
      (fun h => hneA (Fin.ext h.symm)) a₀ (hA_sub a₀ ha₀A) ha₀_i
  -- Non-clique component `cNC` for `Ts[iNC]`
  have hNC_len3 : 3 ≤ ((splitByX ctx.X_G P)[iNC.1]'(by omega)).length :=
    seg_not_clique_len_ge_three ctx (ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)) hNC
  have hTNC_U : ∀ u ∈ (splitByX ctx.X_G P)[iNC.1]'(by omega), u ∈ ctx.U :=
    (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp (by omega)
  have hTNC_notS : ∀ u ∈ (splitByX ctx.X_G P)[iNC.1]'(by omega), u ∉ S := fun u hu hmem => by
    rcases Finset.mem_insert.mp hmem with rfl | hx
    · exact ctx.splitByX_seg_disjoint hP iA.1 (by omega) iNC.1 (by omega)
        (fun h => hi_ne (Fin.ext h)) u hz_mem hu
    · exact (ctx.mem_U.mp (hTNC_U u hu)).1 hx
  have hex_pq : ∃ p ∈ (splitByX ctx.X_G P)[iNC.1]'(by omega),
      ∃ q ∈ (splitByX ctx.X_G P)[iNC.1]'(by omega), p ≠ q ∧ ¬ ctx.G.Adj p q := by
    unfold SimpleGraph.IsClique Set.Pairwise at hNC; push Not at hNC
    obtain ⟨p, hp, q, hq, hpq, hnadj⟩ := hNC
    exact ⟨p, List.mem_toFinset.mp hp, q, List.mem_toFinset.mp hq, hpq, hnadj⟩
  obtain ⟨p, hpT, q, hqT, hpq, hnpq⟩ := hex_pq
  let cNC : H.ConnectedComponent := H.connectedComponentMk ⟨p, hTNC_notS p hpT⟩
  have hcNC_u : cNC ∈ ctx.uComps S :=
    ctx.mk_mem_uComps (Finset.subset_insert z ctx.X_G) (hTNC_U p hpT) (hTNC_notS p hpT)
  have hq_cNC : H.connectedComponentMk ⟨q, hTNC_notS q hqT⟩ = cNC :=
    chain_same_comp ctx (ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)) hTNC_notS hqT hpT
  have hcNC_mem : cNC ∈ ctx.uNonCliqueComps S :=
    Finset.mem_filter.mpr ⟨hcNC_u, ctx.not_isCliqueComp_of_nonadj
      (hTNC_notS p hpT) (hTNC_notS q hqT) rfl hq_cNC hpq hnpq⟩
  have hcNC_not : cNC ∉ Closed := by
    intro hc; obtain ⟨⟨i, hi⟩, _, heq⟩ := Finset.mem_image.mp hc
    have hp_i : p ∈ (splitByX ctx.X_G P)[i.1]'(by omega) :=
      ((hfComp_spec ⟨i, hi⟩).2.1 p (hTNC_notS p hpT)).mp heq.symm
    have hneNC : i ≠ iNC := fun h => (Finset.mem_sdiff.mp hi).2 (by simp [h])
    exact ctx.splitByX_seg_disjoint hP iNC.1 (by omega) i.1 (by omega)
      (fun h => hneNC (Fin.ext h.symm)) p hpT hp_i
  have hANC_ne : cA ≠ cNC :=
    ctx.comp_ne_of_closed hA_notS
      (fun u hu w huw hwS => by
        rcases hA_closed u hu w huw with h1 | rfl | h3
        · exact h1
        · exact (hwS (Finset.mem_insert_self _ _)).elim
        · exact (hwS (Finset.mem_insert_of_mem h3)).elim)
      ha₀A (hTNC_notS p hpT)
      (fun hpA => ctx.splitByX_seg_disjoint hP iA.1 (by omega) iNC.1 (by omega)
        (fun h => hi_ne (Fin.ext h)) p (hA_sub p hpA) hpT)
  exact kill_cut_closed_plus_A_plus_nc ctx hzU hClosed_sub hClosed_card hClosed_noz
    hcA_mem hcA_not hcNC_mem hcNC_not hANC_ne

/-- **Theorem B2.5(3)**: Under `CaseB`, there exists a valid path `P` whose front segment is not a clique. -/
private lemma caseB_exists_nonclique_front (ctx : B2Setup α) (hB : CaseB ctx) :
    ∃ (P : List α) (hP : ctx.IsValidPath P),
      ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α) := by
  classical
  let P := ctx.P₀
  have hP : ctx.IsValidPath P := ctx.hP₀_valid
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  have hnot_all := b2_not_all_segments_cliques ctx
  push Not at hnot_all
  obtain ⟨Tnc, hTnc_mem, hTnc_nc⟩ := hnot_all
  obtain ⟨jnc, hjnc, rfl⟩ := List.getElem_of_mem hTnc_mem
  have hjnc_le : jnc ≤ ctx.k := by change jnc < (splitByX ctx.X_G P).length at hjnc; omega
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  by_cases hT₀cl : ctx.G.IsClique (T₀.toFinset : Set α)
  · have hjnc1 : 1 ≤ jnc := by
      by_contra h0; have : jnc = 0 := by omega
      subst this; exact hTnc_nc hT₀cl
    by_cases hT₀2 : 2 ≤ T₀.length
    · let b₀ := T₀.getLast hT₀ne
      have hT₀U : ∀ u ∈ T₀, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hT₀2
      let A₀ : Finset α := T₀.toFinset \ {b₀}
      have hA₀ne : A₀.Nonempty := ⟨T₀.head hT₀ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.head_mem hT₀ne),
        Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hT₀ne
          (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)) hT₀2)⟩⟩
      have hA₀U : A₀ ⊆ ctx.U := fun u hu => hT₀U u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
      have hA₀N : ∀ u ∈ A₀, ∀ w, ctx.G.Adj u w → w ∈ A₀ ∨ w = b₀ ∨ w ∈ ctx.X_G := by
        intro u hu w huw
        obtain ⟨huT, hub⟩ := Finset.mem_sdiff.mp hu
        have hu_sh := clique_mem_segHamHeads ctx hT₀cl (List.mem_toFinset.mp huT)
          (List.getLast_mem hT₀ne) (Finset.notMem_singleton.mp hub)
        rcases caseB_segHamHead_iso ctx hB hP hT₀U hu_sh huw with hwT | hwX
        · by_cases hwb : w = b₀
          · exact Or.inr (Or.inl hwb)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwT, Finset.notMem_singleton.mpr hwb⟩)
        · exact Or.inr (Or.inr hwX)
      have hex_q : ∃ q : ℕ, q < ctx.k ∧
          (∀ m (hm : m < ctx.k), m ≠ q → ∃ u ∈ A₀,
            ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))) ∧
          (q ≠ 0 → ∃ u ∈ A₀, ctx.G.Adj u ((P.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by omega))) := by
        rcases exists_missed_sep_idx ctx hP hA₀ne hA₀U hA₀N with hall | ⟨q, hq, _, hqother⟩
        · exact ⟨0, by omega, fun m hm _ => hall m hm, fun h => (h rfl).elim⟩
        · exact ⟨q, hq, hqother, fun hq0 => hqother 0 (by omega) (Ne.symm hq0)⟩
      obtain ⟨q, hq, hqreach, hq0_adj⟩ := hex_q
      have hreach_m : ∀ (m : ℕ) (hm : m < ctx.k), m ≠ q →
          ∃ (H : List α) (hH : H ≠ []),
            H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T₀) ∧ H.getLast hH = b₀ ∧
            ctx.G.Adj (H.head hH) ((P.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := by
        intro m hm hmq
        obtain ⟨u, huA₀, huadj⟩ := hqreach m hm hmq
        obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ :=
          ctx.mem_segHamHeads.mp (clique_mem_segHamHeads ctx hT₀cl
            (List.mem_toFinset.mp (Finset.mem_sdiff.mp huA₀).1) (List.getLast_mem hT₀ne)
            (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp huA₀).2))
        exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩
      by_cases hex_nc : ∃ r : ℕ, ∃ hrk : r ≤ ctx.k, 1 ≤ r ∧ r ≠ q ∧
          ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[r]'(by omega)).toFinset : Set α)
      · obtain ⟨r, hrk, hr1, hrq, hrnc⟩ := hex_nc
        obtain ⟨Pr, hPr, _, hPr_le, _, _, _, _⟩ := front_reach_rev ctx (trivialInv ctx) hP trivial hr1 hrk
          (fun hrlt => hreach_m r hrlt hrq)
        refine ⟨Pr, hPr, ?_⟩
        have h0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) =
            ((splitByX ctx.X_G P)[r]'(by omega)).reverse := by
          simpa only [Nat.sub_zero] using hPr_le 0 (by omega)
        simpa only [h0, List.toFinset_reverse] using hrnc
      · exfalso
        push Not at hex_nc
        by_cases hq0 : q = 0
        · exact hTnc_nc (hex_nc jnc hjnc_le hjnc1 (by omega))
        · have hT₀_closed : IsClosedInU ctx T₀ := by
            intro u huT₀ w huw hwX
            by_cases hub : u = b₀
            · subst hub
              obtain ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHadj⟩ := hreach_m 0 (by omega) (Ne.symm hq0)
              obtain ⟨P2, hP2, _, h02⟩ := reord_front_rot0_inv ctx (trivialInv ctx) hP trivial
                hHne hHnd hHch hHmem hHl hHadj
              have hHrev_U : ∀ v ∈ H.reverse, v ∈ ctx.U := fun v hv =>
                hT₀U v ((hHmem v).mp (List.mem_reverse.mp hv))
              have hhead2 : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = b₀ := by
                rw [List.head_reverse, hHl]
              have hres := caseB_head0_iso ctx hB hP2 (by simpa only [h02] using hHrev_U)
                (by simpa only [h02, hhead2] using huw)
              simp only [h02] at hres
              rcases hres with hwH | hwX'
              · exact (hHmem w).mp (List.mem_reverse.mp hwH)
              · exact (hwX hwX').elim
            · exact (caseB_segHamHead_iso ctx hB hP hT₀U
                (clique_mem_segHamHeads ctx hT₀cl huT₀ (List.getLast_mem hT₀ne) hub) huw).resolve_right hwX
          let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
            1 ≤ i.1 ∧ i.1 ≠ q ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
            ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
          have hNC_le1 : NonClosed.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
            have ⟨hi1, hiq, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
            have ⟨hj1, hjq, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
            have hiso : ∀ Q (hQ : ctx.IsValidPath Q), (trivialInv ctx).P Q →
                (∀ u ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega), u ∈ ctx.U) →
                ∀ w, ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
                  (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) w →
                w ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega) ∨ w ∈ ctx.X_G :=
              fun Q hQ _ hU _ hadj => caseB_head0_iso ctx hB hQ hU hadj
            rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
            · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hi1 hlt (by omega)
                  hi2 hj2 (hex_nc i.1 (by omega) hi1 hiq) (hex_nc j.1 (by omega) hj1 hjq)
                  (fun hm => hreach_m i.1 hm hiq) (fun hm => hreach_m j.1 hm hjq) with h1 | h2
              · exact hni h1
              · exact hnj h2
            · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hj1 hgt' (by omega)
                  hj2 hi2 (hex_nc j.1 (by omega) hj1 hjq) (hex_nc i.1 (by omega) hi1 hiq)
                  (fun hm => hreach_m j.1 hm hjq) (fun hm => hreach_m i.1 hm hiq) with h1 | h2
              · exact hnj h1
              · exact hni h2
          let Bad : Finset (Fin (ctx.k + 1)) := insert ⟨q, by omega⟩ NonClosed
          refine at_most_two_nonclosed_contradiction ctx hP (Bad := Bad)
            ((Finset.card_insert_le _ _).trans (by omega)) (fun i hi2 hiBad => ?_)
          have hiq : i.1 ≠ q := fun h => hiBad (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          by_cases hi0 : i.1 = 0
          · have hTeq : (splitByX ctx.X_G P)[i.1]'(by omega) = T₀ := by congr 1
            rw [hTeq]; exact hT₀_closed
          · by_contra hni
            exact hiBad (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hiq, hi2, hni⟩))
    · have hT₀1 : T₀.length = 1 := by have := List.length_pos_of_ne_nil hT₀ne; omega
      obtain ⟨y, hyY, hT₀y⟩ := ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _)).mp hT₀1
      obtain ⟨Pr, hPr, _, hPr_le, _, _, _, _⟩ := front_reach_rev ctx (trivialInv ctx) hP trivial hjnc1 hjnc_le
        (fun hlt => ⟨[y], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
          fun v => by simp [T₀, hT₀y], by simp [T₀, hT₀y],
          by rw [List.head_singleton]; exact ctx.Ystar_adj_all_X (Finset.mem_erase.mp hyY).2
              ((ctx.mem_filter_X hP _).mp (List.getElem_mem _))⟩)
      refine ⟨Pr, hPr, ?_⟩
      have h0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) =
          ((splitByX ctx.X_G P)[jnc]'hjnc).reverse := by
        simpa only [Nat.sub_zero] using hPr_le 0 (by omega)
      simpa only [h0, List.toFinset_reverse] using hTnc_nc
  · exact ⟨P, hP, hT₀cl⟩

/-- **Step 2 Core (`back_pair_forces_front_clique`)**: If a valid path `Q` has back segment `S_k`
with two distinct non-adjacent vertices `p, q ∈ segHamHeads S_k.reverse S_k.head`, then its front
segment `S_0` must be a clique. -/
private lemma back_pair_forces_front_clique (ctx : B2Setup α) {Q : List α} (hQ : ctx.IsValidPath Q)
    {p q : α}
    (hp : p ∈ ctx.segHamHeads
      ((splitByX ctx.X_G Q)[ctx.k]'(by rw [ctx.splitByX_length_eq hQ]; omega)).reverse
      (((splitByX ctx.X_G Q)[ctx.k]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))))
    (hq : q ∈ ctx.segHamHeads
      ((splitByX ctx.X_G Q)[ctx.k]'(by rw [ctx.splitByX_length_eq hQ]; omega)).reverse
      (((splitByX ctx.X_G Q)[ctx.k]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))))
    (hpq : p ≠ q) (hnpq : ¬ ctx.G.Adj p q) :
    ctx.G.IsClique (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).toFinset : Set α) := by
  classical
  have hTs_len : (splitByX ctx.X_G Q).length = ctx.k + 1 := ctx.splitByX_length_eq hQ
  have hk4 := ctx.hk4
  let S₀ := (splitByX ctx.X_G Q)[0]'(by omega)
  let Sk := (splitByX ctx.X_G Q)[ctx.k]'(by omega)
  have hS₀ne : S₀ ≠ [] := ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)
  have hSkne : Sk ≠ [] := ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _)
  let b₀ := S₀.getLast hS₀ne
  -- Reorder back segment `Sk` to end at `p` (giving `Qp`) and to end at `q` (giving `Qq`).
  have hreord_back : ∀ {w : α}, w ∈ ctx.segHamHeads Sk.reverse (Sk.head hSkne) →
      ∃ (Qw : List α) (hQw : ctx.IsValidPath Qw),
        (splitByX ctx.X_G Qw)[0]'(by rw [ctx.splitByX_length_eq hQw]; omega) = S₀ ∧
        (∀ i (hi : i < ctx.k),
          (splitByX ctx.X_G Qw)[i]'(by rw [ctx.splitByX_length_eq hQw]; omega) =
          (splitByX ctx.X_G Q)[i]'(by omega)) ∧
        ((splitByX ctx.X_G Qw)[ctx.k]'(by rw [ctx.splitByX_length_eq hQw]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hQw _ (List.getElem_mem _)) = w := by
    intro w hw
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hw
    obtain ⟨hQw, hspw, _⟩ := ctx.reorder_seg hQ le_rfl (List.reverse_ne_nil_iff.mpr hHne)
      (List.nodup_reverse.mpr hHnd) (isChain_reverse_of hHch)
      (fun v => by rw [List.mem_reverse, hHmem v, List.mem_reverse])
      (fun _ => by rw [List.head_reverse, hHl])
      (fun h => by omega)
    refine ⟨_, hQw, ?_, ?_, ?_⟩
    · simp only [hspw, List.getElem_set_ne (by omega : ctx.k ≠ 0)]; rfl
    · intro i hi; simp only [hspw, List.getElem_set_ne (by omega : ctx.k ≠ i)]
    · have hk : (splitByX ctx.X_G _)[ctx.k]'(by rw [ctx.splitByX_length_eq hQw]; omega) = H.reverse := by
        simp only [hspw, List.getElem_set_self]
      simp only [hk, List.getLast_reverse, hHh]
  obtain ⟨Qp, hQp, hQp0, hQp_lt, hQp_k⟩ := hreord_back hp
  obtain ⟨Qq, hQq, hQq0, hQq_lt, hQq_k⟩ := hreord_back hq
  -- Independent set `I_base := {r₀, p, q} ∪ {S_i.getLast | 0 ≤ i < k}` of size `k + 3`.
  let bFin : Fin ctx.k → α := fun i =>
    ((splitByX ctx.X_G Q)[i.1]'(by omega)).getLast (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))
  have hbFin_inj : Function.Injective bFin := fun i j hij => by
    by_contra hne
    exact ctx.splitByX_seg_disjoint hQ i.1 (by omega) j.1 (by omega) (fun h => hne (Fin.ext h))
      (bFin i) (List.getLast_mem _) (by rw [hij]; exact List.getLast_mem _)
  let B : Finset α := Finset.univ.image bFin
  have hB_card : B.card = ctx.k := by rw [Finset.card_image_of_injective _ hbFin_inj, Finset.card_fin]
  have hpSk : p ∈ Sk := List.mem_reverse.mp (ctx.mem_segHamHeads.mp hp).1
  have hqSk : q ∈ Sk := List.mem_reverse.mp (ctx.mem_segHamHeads.mp hq).1
  have hnotB_Sk : ∀ w ∈ Sk, w ∉ B := fun w hwSk hwB => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hwB
    exact ctx.splitByX_seg_disjoint hQ ctx.k (by omega) i.1 (by omega) (by omega) w hwSk
      (by rw [← hi]; exact List.getLast_mem _)
  have hr₀_notB : ctx.r₀ ∉ B := fun hrB => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hrB
    exact ((ctx.splitByX_spec hQ).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) (bFin i) (List.getLast_mem _)).2 hi
  have hr₀_notSk : ∀ w ∈ Sk, w ≠ ctx.r₀ := fun w hw =>
    ((ctx.splitByX_spec hQ).2.2.2.2.2.2.2.2.1 Sk (List.getElem_mem _) w hw).2
  have hbi_eq_Qp : ∀ (i : Fin ctx.k), bFin i =
      ((splitByX ctx.X_G Qp)[i.1]'(by rw [ctx.splitByX_length_eq hQp]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hQp _ (List.getElem_mem _)) := fun i => by
    simp only [bFin, hQp_lt i.1 i.2]
  have hbi_eq_Qq : ∀ (i : Fin ctx.k), bFin i =
      ((splitByX ctx.X_G Qq)[i.1]'(by rw [ctx.splitByX_length_eq hQq]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hQq _ (List.getElem_mem _)) := fun i => by
    simp only [bFin, hQq_lt i.1 i.2]
  have hB_nadj : ∀ x ∈ B, ∀ y ∈ B, ¬ ctx.G.Adj x y := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (ctx.I_R_not_adj hQ).2 i.1 (by omega) j.1 (by omega)
  have hr₀_nadj_B : ∀ x ∈ B, ¬ ctx.G.Adj ctx.r₀ x := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (ctx.I_R_not_adj hQ).1 i.1 (by omega)
  have hp_nadj_r₀ : ¬ ctx.G.Adj ctx.r₀ p := by
    rw [← hQp_k]; exact (ctx.I_R_not_adj hQp).1 ctx.k (by rw [ctx.splitByX_length_eq hQp]; omega)
  have hq_nadj_r₀ : ¬ ctx.G.Adj ctx.r₀ q := by
    rw [← hQq_k]; exact (ctx.I_R_not_adj hQq).1 ctx.k (by rw [ctx.splitByX_length_eq hQq]; omega)
  have hp_nadj_B : ∀ x ∈ B, ¬ ctx.G.Adj p x := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← hQp_k, hbi_eq_Qp i]
    exact (ctx.I_R_not_adj hQp).2 ctx.k (by rw [ctx.splitByX_length_eq hQp]; omega) i.1
      (by rw [ctx.splitByX_length_eq hQp]; omega)
  have hq_nadj_B : ∀ x ∈ B, ¬ ctx.G.Adj q x := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [← hQq_k, hbi_eq_Qq i]
    exact (ctx.I_R_not_adj hQq).2 ctx.k (by rw [ctx.splitByX_length_eq hQq]; omega) i.1
      (by rw [ctx.splitByX_length_eq hQq]; omega)
  let Ibase : Finset α := insert ctx.r₀ (insert p (insert q B))
  have hIbase_card : Ibase.card = ctx.k + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hr₀_notSk p hpSk |>.symm, hr₀_notSk q hqSk |>.symm, hr₀_notB]),
      Finset.card_insert_of_notMem (by simp [hpq, hnotB_Sk p hpSk]),
      Finset.card_insert_of_notMem (hnotB_Sk q hqSk), hB_card]
  have hIbase_ind : ctx.G.IsIndepSet (Ibase : Set α) := by
    intro x hx y hy _ hadj
    simp only [Ibase, Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | rfl | hxB <;> rcases hy with rfl | rfl | rfl | hyB
    · exact ctx.G.loopless.irrefl _ hadj
    · exact hp_nadj_r₀ hadj
    · exact hq_nadj_r₀ hadj
    · exact hr₀_nadj_B y hyB hadj
    · exact hp_nadj_r₀ hadj.symm
    · exact ctx.G.loopless.irrefl _ hadj
    · exact hnpq hadj
    · exact hp_nadj_B y hyB hadj
    · exact hq_nadj_r₀ hadj.symm
    · exact hnpq hadj.symm
    · exact ctx.G.loopless.irrefl _ hadj
    · exact hq_nadj_B y hyB hadj
    · exact hr₀_nadj_B x hxB hadj.symm
    · exact hp_nadj_B x hxB hadj.symm
    · exact hq_nadj_B x hxB hadj.symm
    · exact hB_nadj x hxB y hyB hadj
  -- Any `u ∈ segHamHeads S₀ b₀` avoids `Ibase \ {b₀}` and is not in `Ibase`.
  have hu_props : ∀ u ∈ ctx.segHamHeads S₀ b₀,
      u ∉ Ibase ∧ ∀ y ∈ Ibase, y ≠ b₀ → ¬ ctx.G.Adj u y := by
    intro u hu
    have huS₀ : u ∈ S₀ := (ctx.mem_segHamHeads.mp hu).1
    have hub₀ : u ≠ b₀ := (ctx.mem_segHamHeads.mp hu).2.1
    have hu_notB : u ∉ B := fun huB => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huB
      by_cases hi0 : i.1 = 0
      · have : bFin i = b₀ := by dsimp only [bFin, b₀, S₀]; congr 2
        exact hub₀ (hi.symm.trans this)
      · exact ctx.splitByX_seg_disjoint hQ 0 (by omega) i.1 (by omega) (Ne.symm hi0) u huS₀
          (by rw [← hi]; exact List.getLast_mem _)
    have hu_notSk : u ∉ Sk := fun huSk =>
      ctx.splitByX_seg_disjoint hQ 0 (by omega) ctx.k (by omega) (by omega) u huS₀ huSk
    have hu_nr₀ : u ≠ ctx.r₀ := ((ctx.splitByX_spec hQ).2.2.2.2.2.2.2.2.1 S₀ (List.getElem_mem _) u huS₀).2
    have hup : u ≠ p := fun h => hu_notSk (h ▸ hpSk)
    have huq : u ≠ q := fun h => hu_notSk (h ▸ hqSk)
    refine ⟨by simp [Ibase, hu_nr₀, hup, huq, hu_notB], ?_⟩
    intro y hy hyb₀
    simp only [Ibase, Finset.mem_insert] at hy
    rcases hy with rfl | rfl | rfl | hyB
    · intro hadj
      exact ((ctx.splitByX_spec hQ).2.2.2.2.2.2.2.2.1 S₀ (List.getElem_mem _) u huS₀).1
        ((ctx.hNr₀ u).mp hadj.symm)
    · rw [← hQp_k]
      exact (ctx.front_nonlast_not_adj_last_pos hQp (by simpa only [hQp0] using hu) (by omega) le_rfl).1
    · rw [← hQq_k]
      exact (ctx.front_nonlast_not_adj_last_pos hQq (by simpa only [hQq0] using hu) (by omega) le_rfl).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyB
      by_cases hi0 : i.1 = 0
      · have : bFin i = b₀ := by dsimp only [bFin, b₀, S₀]; congr 2
        exact (hyb₀ this).elim
      · exact (ctx.front_nonlast_not_adj_last_pos hQ hu (by omega) (by omega)).1
  -- Suppose `S₀` is not a clique; `nonclique_seg_dichotomy` yields a `(k + 4)`-independent set!
  by_contra hnc
  have hS₀3 : 3 ≤ S₀.length := seg_not_clique_len_ge_three ctx (ctx.splitByX_seg_isChain hQ _ (List.getElem_mem _)) hnc
  rcases ctx.nonclique_seg_dichotomy hS₀3 (ctx.splitByX_seg_nodup hQ _ (List.getElem_mem _))
      (ctx.splitByX_seg_isChain hQ _ (List.getElem_mem _)) hnc with
      ⟨v₁, hv₁, v₂, hv₂, hv12, hnv12⟩ | ⟨_, u, hu, hunb⟩
  · have hb₀_mem : b₀ ∈ Ibase := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    let I := insert v₁ (insert v₂ (Ibase.erase b₀))
    have hI_ind : ctx.G.IsIndepSet (I : Set α) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx hy
      rcases hx with rfl | rfl | ⟨hxb, hxI⟩ <;> rcases hy with rfl | rfl | ⟨hyb, hyI⟩
      · exact hxy rfl
      · exact hnv12 hadj
      · exact (hu_props x hv₁).2 y hyI hyb hadj
      · exact hnv12 hadj.symm
      · exact hxy rfl
      · exact (hu_props x hv₂).2 y hyI hyb hadj
      · exact (hu_props y hv₁).2 x hxI hxb hadj.symm
      · exact (hu_props y hv₂).2 x hxI hxb hadj.symm
      · exact hIbase_ind hxI hyI hxy hadj
    have hI_card : I.card = ctx.k + 4 := by
      have hv1_not : v₁ ∉ insert v₂ (Ibase.erase b₀) := fun h => by
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hv12 rfl
        · exact (hu_props v₁ hv₁).1 (Finset.mem_of_mem_erase h')
      have hv2_not : v₂ ∉ Ibase.erase b₀ := fun h => (hu_props v₂ hv₂).1 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hv1_not, Finset.card_insert_of_notMem hv2_not,
        Finset.card_erase_of_mem hb₀_mem, hIbase_card]; omega
    have hle := ctx.hα I hI_ind; omega
  · let I := insert u Ibase
    have hI_ind : ctx.G.IsIndepSet (I : Set α) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact hxy rfl
      · by_cases hyb : y = b₀
        · exact hunb (by change ctx.G.Adj x b₀; rw [← hyb]; exact hadj)
        · exact (hu_props x hu).2 y hyI hyb hadj
      · by_cases hxb : x = b₀
        · exact hunb (by change ctx.G.Adj y b₀; rw [← hxb]; exact hadj.symm)
        · exact (hu_props y hu).2 x hxI hxb hadj.symm
      · exact hIbase_ind hxI hyI hxy hadj
    have hI_card : I.card = ctx.k + 4 := by
      rw [Finset.card_insert_of_notMem (hu_props u hu).1, hIbase_card]
    have hle := ctx.hα I hI_ind; omega

/-- **Theorem B2.6 Step 2 (`Type 1 NC-2 Elimination`)**: Under `CaseB`, for every valid path `P`,
`segHamHeads T₀ b₀` is ALWAYS a clique! -/
private lemma caseB_no_type1_nc2 (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P) :
    ctx.G.IsClique (ctx.segHamHeads
      ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega))
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) : Set α) := by
  classical
  by_contra hnot_cl
  unfold SimpleGraph.IsClique Set.Pairwise at hnot_cl
  push Not at hnot_cl
  obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := hnot_cl
  let Pr := P.reverse
  have hPr : ctx.IsValidPath Pr := ctx.reverse_valid hP
  have hTs_len : (splitByX ctx.X_G Pr).length = ctx.k + 1 := ctx.splitByX_length_eq hPr
  have hxs_len : (Pr.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := ctx.filter_X_length_eq hPr
  have hk4 := ctx.hk4
  have hsp_rev := (ctx.splitByX_reverse hP).1
  have hSk_eq : (splitByX ctx.X_G Pr)[ctx.k]'(by omega) =
      ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).reverse := by
    simp only [Pr, hsp_rev, List.getElem_map, List.getElem_reverse]; congr 2
    rw [ctx.splitByX_length_eq hP]; omega
  have hp_Pr : p ∈ ctx.segHamHeads ((splitByX ctx.X_G Pr)[ctx.k]'(by omega)).reverse
      (((splitByX ctx.X_G Pr)[ctx.k]'(by omega)).head (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _))) := by
    simpa only [hSk_eq, List.reverse_reverse, List.head_reverse] using Finset.mem_coe.mp hp
  have hq_Pr : q ∈ ctx.segHamHeads ((splitByX ctx.X_G Pr)[ctx.k]'(by omega)).reverse
      (((splitByX ctx.X_G Pr)[ctx.k]'(by omega)).head (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _))) := by
    simpa only [hSk_eq, List.reverse_reverse, List.head_reverse] using Finset.mem_coe.mp hq
  -- Step 2a: `S₀ := (splitByX X Pr)[0]` is a clique.
  let S₀ := (splitByX ctx.X_G Pr)[0]'(by omega)
  have hS₀ne : S₀ ≠ [] := ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _)
  have hS₀cl : ctx.G.IsClique (S₀.toFinset : Set α) :=
    back_pair_forces_front_clique ctx hPr hp_Pr hq_Pr hpq hnpq
  -- Note `Sk` is NOT a clique (since `p, q ∈ Sk`, `p ≠ q`, `¬ G.Adj p q`).
  have hSk_nc : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[ctx.k]'(by omega)).toFinset : Set α) := fun hcl =>
    hnpq (hcl (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_reverse.mp (ctx.mem_segHamHeads.mp hp_Pr).1)))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_reverse.mp (ctx.mem_segHamHeads.mp hq_Pr).1))) hpq)
  have hiso : ∀ Q (hQ : ctx.IsValidPath Q), (trivialInv ctx).P Q →
      (∀ u ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega), u ∈ ctx.U) →
      ∀ w, ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) w →
      w ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega) ∨ w ∈ ctx.X_G :=
    fun Q hQ _ hU _ hadj => caseB_head0_iso ctx hB hQ hU hadj
  -- Any `1 ≤ m < k` reachable via `front_reach_rev` on `Pr` keeps `Sk` at index `k`, hence `S_m` is a clique!
  have hreach_cl : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < ctx.k),
      (∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ S₀) ∧ H.getLast hH = S₀.getLast hS₀ne ∧
        ctx.G.Adj (H.head hH) ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))) →
      ctx.G.IsClique (((splitByX ctx.X_G Pr)[m]'(by omega)).toFinset : Set α) := by
    intro m hm1 hmk hreach
    obtain ⟨Qm, hQm, _, hQm_le, _, hQm_gt, _, _⟩ :=
      front_reach_rev ctx (trivialInv ctx) hPr trivial hm1 (by omega) (fun _ => hreach)
    have hQm0 : (splitByX ctx.X_G Qm)[0]'(by rw [ctx.splitByX_length_eq hQm]; omega) =
        ((splitByX ctx.X_G Pr)[m]'(by omega)).reverse := by
      simpa only [Nat.sub_zero] using hQm_le 0 (by omega)
    have hQmk : (splitByX ctx.X_G Qm)[ctx.k]'(by rw [ctx.splitByX_length_eq hQm]; omega) =
        (splitByX ctx.X_G Pr)[ctx.k]'(by omega) := hQm_gt ctx.k hmk le_rfl
    have hcl0 := back_pair_forces_front_clique ctx hQm
      (by simpa only [hQmk] using hp_Pr) (by simpa only [hQmk] using hq_Pr) hpq hnpq
    simpa only [hQm0, List.toFinset_reverse] using hcl0
  -- Split on whether `S₀` is in `Y^*` (`|S₀| = 1`) or in `U` (`2 ≤ |S₀|`).
  by_cases hS₀2 : 2 ≤ S₀.length
  · let b₀' := S₀.getLast hS₀ne
    have hS₀U : ∀ u ∈ S₀, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hPr (List.getElem_mem _)).mp hS₀2
    let A₀' : Finset α := S₀.toFinset \ {b₀'}
    have hA₀'ne : A₀'.Nonempty := ⟨S₀.head hS₀ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.head_mem hS₀ne),
      Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hS₀ne
        (ctx.splitByX_seg_nodup hPr _ (List.getElem_mem _)) hS₀2)⟩⟩
    have hA₀'U : A₀' ⊆ ctx.U := fun u hu => hS₀U u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
    have hA₀'N : ∀ u ∈ A₀', ∀ w, ctx.G.Adj u w → w ∈ A₀' ∨ w = b₀' ∨ w ∈ ctx.X_G := by
      intro u hu w huw
      obtain ⟨huS, hub⟩ := Finset.mem_sdiff.mp hu
      have hu_sh := clique_mem_segHamHeads ctx hS₀cl (List.mem_toFinset.mp huS)
        (List.getLast_mem hS₀ne) (Finset.notMem_singleton.mp hub)
      rcases caseB_segHamHead_iso ctx hB hPr hS₀U hu_sh huw with hwS | hwX
      · by_cases hwb : w = b₀'
        · exact Or.inr (Or.inl hwb)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwS, Finset.notMem_singleton.mpr hwb⟩)
      · exact Or.inr (Or.inr hwX)
    have hex_d : ∃ d : ℕ, d < ctx.k ∧
        (∀ m (hm : m < ctx.k), m ≠ d → ∃ u ∈ A₀',
          ctx.G.Adj u ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega))) ∧
        (d ≠ 0 → ∃ u ∈ A₀', ctx.G.Adj u ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by omega))) := by
      rcases exists_missed_sep_idx ctx hPr hA₀'ne hA₀'U hA₀'N with hall | ⟨d, hd, _, hdother⟩
      · exact ⟨0, by omega, fun m hm _ => hall m hm, fun h => (h rfl).elim⟩
      · exact ⟨d, hd, hdother, fun hd0 => hdother 0 (by omega) (Ne.symm hd0)⟩
    obtain ⟨d, hd, hdreach, hd0_adj⟩ := hex_d
    have hreach_m : ∀ (m : ℕ) (hm : m < ctx.k), m ≠ d →
        ∃ (H : List α) (hH : H ≠ []),
          H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ S₀) ∧ H.getLast hH = b₀' ∧
          ctx.G.Adj (H.head hH) ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := by
      intro m hm hmd
      obtain ⟨u, huA₀', huadj⟩ := hdreach m hm hmd
      obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ :=
        ctx.mem_segHamHeads.mp (clique_mem_segHamHeads ctx hS₀cl
          (List.mem_toFinset.mp (Finset.mem_sdiff.mp huA₀').1) (List.getLast_mem hS₀ne)
          (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp huA₀').2))
      exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩
    have hS₀_closed_of_dne0 : d ≠ 0 → IsClosedInU ctx S₀ := by
      intro hd0 u huS₀ w huw hwX
      by_cases hub : u = b₀'
      · subst hub
        obtain ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHadj⟩ := hreach_m 0 (by omega) (Ne.symm hd0)
        obtain ⟨P2, hP2, _, h02⟩ := reord_front_rot0_inv ctx (trivialInv ctx) hPr trivial
          hHne hHnd hHch hHmem hHl hHadj
        have hHrev_U : ∀ v ∈ H.reverse, v ∈ ctx.U := fun v hv =>
          hS₀U v ((hHmem v).mp (List.mem_reverse.mp hv))
        have hhead2 : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = b₀' := by
          rw [List.head_reverse, hHl]
        have hres := caseB_head0_iso ctx hB hP2 (by simpa only [h02] using hHrev_U)
          (by simpa only [h02, hhead2] using huw)
        simp only [h02] at hres
        rcases hres with hwH | hwX'
        · exact (hHmem w).mp (List.mem_reverse.mp hwH)
        · exact (hwX hwX').elim
      · exact (caseB_segHamHead_iso ctx hB hPr hS₀U
          (clique_mem_segHamHeads ctx hS₀cl huS₀ (List.getLast_mem hS₀ne) hub) huw).resolve_right hwX
    let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
      1 ≤ i.1 ∧ i.1 < ctx.k ∧ i.1 ≠ d ∧ 2 ≤ ((splitByX ctx.X_G Pr)[i.1]'(by omega)).length ∧
      ¬ IsClosedInU ctx ((splitByX ctx.X_G Pr)[i.1]'(by omega)))
    have hNC_le1 : NonClosed.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have ⟨hi1, hik, hid, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
      have ⟨hj1, hjk, hjd, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
      · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hPr trivial hi1 hlt (by omega) hi2 hj2
            (hreach_cl hi1 hik (hreach_m i.1 hik hid)) (hreach_cl hj1 hjk (hreach_m j.1 hjk hjd))
            (fun hm => hreach_m i.1 hm hid) (fun hm => hreach_m j.1 hm hjd) with h1 | h2
        · exact hni h1
        · exact hnj h2
      · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hPr trivial hj1 hgt' (by omega) hj2 hi2
            (hreach_cl hj1 hjk (hreach_m j.1 hjk hjd)) (hreach_cl hi1 hik (hreach_m i.1 hik hid))
            (fun hm => hreach_m j.1 hm hjd) (fun hm => hreach_m i.1 hm hid) with h1 | h2
        · exact hnj h1
        · exact hni h2
    by_cases hNC_empty : NonClosed = ∅
    · let Bad : Finset (Fin (ctx.k + 1)) := {⟨d, by omega⟩, ⟨ctx.k, by omega⟩}
      refine at_most_two_nonclosed_contradiction ctx hPr (Bad := Bad) Finset.card_le_two (fun i hi2 hiBad => ?_)
      have hid : i.1 ≠ d := fun h => hiBad (by simp [Bad, Fin.ext_iff, h])
      have hik : i.1 ≠ ctx.k := fun h => hiBad (by simp [Bad, Fin.ext_iff, h])
      by_cases hi0 : i.1 = 0
      · have hTeq : (splitByX ctx.X_G Pr)[i.1]'(by omega) = S₀ := by congr 1
        rw [hTeq]; exact hS₀_closed_of_dne0 (by omega)
      · by_contra hni
        have hmem : i ∈ NonClosed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hid, hi2, hni⟩
        rw [hNC_empty] at hmem; exact Finset.notMem_empty _ hmem
    · obtain ⟨r₀, hr₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hNC_empty
      have ⟨hr1, hrk, hrd, hr2, _⟩ := (Finset.mem_filter.mp hr₀_mem).2
      have hNC_sub : ∀ i ∈ NonClosed, i = r₀ := fun i hi => by
        by_contra hne
        have h2 : 2 ≤ NonClosed.card := Finset.one_lt_card.mpr ⟨i, hi, r₀, hr₀_mem, hne⟩
        omega
      let Sr := (splitByX ctx.X_G Pr)[r₀.1]'(by omega)
      have hSr_ne : Sr ≠ [] := ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _)
      have hSr_cl : ctx.G.IsClique (Sr.toFinset : Set α) := hreach_cl hr1 hrk (hreach_m r₀.1 hrk hrd)
      have hSr_U : ∀ u ∈ Sr, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hPr (List.getElem_mem _)).mp hr2
      let z := Sr.head hSr_ne
      let A : Finset α := Sr.toFinset \ {z}
      have hA_ne : A.Nonempty := ⟨Sr.getLast hSr_ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getLast_mem hSr_ne),
        Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hSr_ne
          (ctx.splitByX_seg_nodup hPr _ (List.getElem_mem _)) hr2).symm⟩⟩
      obtain ⟨Qr, hQr, _, hQr_le, _, _, _, _⟩ :=
        front_reach_rev ctx (trivialInv ctx) hPr trivial hr1 (by omega) (fun _ => hreach_m r₀.1 hrk hrd)
      have hQr0 : (splitByX ctx.X_G Qr)[0]'(by rw [ctx.splitByX_length_eq hQr]; omega) = Sr.reverse := by
        simpa only [Nat.sub_zero] using hQr_le 0 (by omega)
      have hA_closed : ∀ u ∈ A, ∀ w, ctx.G.Adj u w → w ∈ A ∨ w = z ∨ w ∈ ctx.X_G := by
        intro u hu w huw
        obtain ⟨huSr, huz⟩ := Finset.mem_sdiff.mp hu
        have hu_sh : u ∈ ctx.segHamHeads Sr.reverse z :=
          clique_mem_segHamHeads ctx (by simpa [List.toFinset_reverse] using hSr_cl)
            (List.mem_reverse.mpr (List.mem_toFinset.mp huSr))
            (List.mem_reverse.mpr (List.head_mem hSr_ne)) (Finset.notMem_singleton.mp huz)
        have hres := caseB_segHamHead_iso ctx hB hQr
          (fun v hv => hSr_U v (List.mem_reverse.mp (hQr0 ▸ hv)))
          (by simpa only [hQr0, List.getLast_reverse] using hu_sh) huw
        simp only [hQr0, List.mem_reverse] at hres
        rcases hres with hwSr | hwX
        · by_cases hwz : w = z
          · exact Or.inr (Or.inl hwz)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwSr, Finset.notMem_singleton.mpr hwz⟩)
        · exact Or.inr (Or.inr hwX)
      refine kill_cut_from_three_excl ctx hPr (iA := r₀) (iNC := ⟨ctx.k, by omega⟩) (iEx := ⟨d, by omega⟩)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega) hr2 (List.head_mem hSr_ne)
        hA_ne (fun u hu => List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (by simp [A, z]) hA_closed hSk_nc ?_
      intro i hi2 hir hik hid
      by_cases hi0 : i.1 = 0
      · have hTeq : (splitByX ctx.X_G Pr)[i.1]'(by omega) = S₀ := by congr 1
        rw [hTeq]; exact hS₀_closed_of_dne0 (fun hd0 => hid (Fin.ext (by dsimp; omega)))
      · by_contra hni
        have hmem : i ∈ NonClosed := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by omega, by have : i.1 ≠ ctx.k := fun h => hik (Fin.ext h); omega,
           fun h => hid (Fin.ext h), hi2, hni⟩
        exact hir (hNC_sub i hmem)
  · have hS₀1 : S₀.length = 1 := by have := List.length_pos_of_ne_nil hS₀ne; omega
    obtain ⟨y, hyY, hS₀y⟩ := ((ctx.splitByX_spec hPr).2.2.2.2.2.2.2.2.2.2.2.1 S₀ (List.getElem_mem _)).mp hS₀1
    have hreach_all : ∀ (m : ℕ) (hm : m < ctx.k),
        ∃ (H : List α) (hH : H ≠ []),
          H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ S₀) ∧ H.getLast hH = S₀.getLast hS₀ne ∧
          ctx.G.Adj (H.head hH) ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[m]'(by omega)) := fun m hm =>
      ⟨[y], List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
        fun v => by simp [S₀, hS₀y], by simp [S₀, hS₀y],
        by rw [List.head_singleton]; exact ctx.Ystar_adj_all_X (Finset.mem_erase.mp hyY).2
            ((ctx.mem_filter_X hPr _).mp (List.getElem_mem _))⟩
    let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
      1 ≤ i.1 ∧ i.1 < ctx.k ∧ 2 ≤ ((splitByX ctx.X_G Pr)[i.1]'(by omega)).length ∧
      ¬ IsClosedInU ctx ((splitByX ctx.X_G Pr)[i.1]'(by omega)))
    have hNC_le1 : NonClosed.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have ⟨hi1, hik, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
      have ⟨hj1, hjk, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
      · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hPr trivial hi1 hlt (by omega) hi2 hj2
            (hreach_cl hi1 hik (hreach_all i.1 hik)) (hreach_cl hj1 hjk (hreach_all j.1 hjk))
            (fun hm => hreach_all i.1 hm) (fun hm => hreach_all j.1 hm) with h1 | h2
        · exact hni h1
        · exact hnj h2
      · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hPr trivial hj1 hgt' (by omega) hj2 hi2
            (hreach_cl hj1 hjk (hreach_all j.1 hjk)) (hreach_cl hi1 hik (hreach_all i.1 hik))
            (fun hm => hreach_all j.1 hm) (fun hm => hreach_all i.1 hm) with h1 | h2
        · exact hnj h1
        · exact hni h2
    let Bad : Finset (Fin (ctx.k + 1)) := insert ⟨ctx.k, by omega⟩ NonClosed
    refine at_most_two_nonclosed_contradiction ctx hPr (Bad := Bad)
      ((Finset.card_insert_le _ _).trans (by omega)) (fun i hi2 hiBad => ?_)
    have hik : i.1 ≠ ctx.k := fun h => hiBad (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hi1 : 1 ≤ i.1 := by
      by_contra h0; have : i.1 = 0 := by omega
      have hTeq : (splitByX ctx.X_G Pr)[i.1]'(by omega) = S₀ := by congr 1
      rw [hTeq] at hi2; omega
    by_contra hni
    exact hiBad (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, by omega, hi2, hni⟩))

/-! ### Section 5: Theorem B2.6 Step 3 (Unified NC-1 / Type 2 NC-2 & Sub-Lemma B2 Closure) -/

/-- **Unified Non-Clique Front Cap**: Under `CaseB`, every non-clique front segment `T₀` has
clique `A₀ := segHamHeads T₀ b₀`, a vertex `u₀ ∈ A₀` non-adjacent to `b₀`, and a unique cut-vertex
`z₀ ∈ T₀ \ A₀` separating `A₀` from `G - (X_G ∪ {z₀})`. -/
private lemma caseB_nonclique_front_cap (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hnc : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α)) :
    let T₀ := (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)
    let hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
    let b₀ := T₀.getLast hT₀ne
    let A₀ := ctx.segHamHeads T₀ b₀
    3 ≤ T₀.length ∧
    (∀ v ∈ T₀, v ∈ ctx.U) ∧
    ctx.G.IsClique (A₀ : Set α) ∧
    A₀.Nonempty ∧
    A₀ ⊆ ctx.U ∧
    (∃ u₀ ∈ A₀, ¬ ctx.G.Adj u₀ b₀) ∧
    (∃ z₀ ∈ T₀, z₀ ∉ A₀ ∧ ∀ u ∈ A₀, ∀ w, ctx.G.Adj u w → w ∈ A₀ ∨ w = z₀ ∨ w ∈ ctx.X_G) := by
  classical
  intro T₀ hT₀ne b₀ A₀
  have hT₀nd : T₀.Nodup := ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)
  have hT₀ch : T₀.IsChain ctx.G.Adj := ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)
  have hT₀3 : 3 ≤ T₀.length := seg_not_clique_len_ge_three ctx hT₀ch hnc
  have hT₀U : ∀ v ∈ T₀, v ∈ ctx.U :=
    (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp (by change 2 ≤ T₀.length; omega)
  have hAcl : ctx.G.IsClique (A₀ : Set α) := caseB_no_type1_nc2 ctx hB hP
  have hAne : A₀.Nonempty := ⟨T₀.head hT₀ne, ctx.head_mem_segHamHeads hT₀ne hT₀nd hT₀ch (by omega)⟩
  have hAU : A₀ ⊆ ctx.U := fun u hu => hT₀U u (ctx.mem_segHamHeads.mp hu).1
  refine ⟨hT₀3, hT₀U, hAcl, hAne, hAU, ?_⟩
  by_cases hcyc : ∃ u ∈ A₀, ctx.G.Adj u b₀
  · obtain ⟨u, huA₀, hub₀⟩ := hcyc
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp huA₀
    have hHset : H.toFinset = T₀.toFinset := by ext v; simp [hHmem v]
    have hH3 : 3 ≤ H.length := by
      rw [← List.toFinset_card_of_nodup hHnd, hHset, List.toFinset_card_of_nodup hT₀nd]; exact hT₀3
    have hHnc : ¬ ctx.G.IsClique (H.toFinset : Set α) := by rwa [hHset]
    have hHsh_eq : ctx.segHamHeads H (H.getLast hHne) = A₀ := by
      rw [hHl]; exact segHamHeads_congr ctx hHmem
    have hHcl : ctx.G.IsClique (ctx.segHamHeads H (H.getLast hHne) : Set α) := by rwa [hHsh_eq]
    have hHclose : ctx.G.Adj (H.head hHne) (H.getLast hHne) := by rwa [hHh, hHl]
    have hA₀_eq : A₀ = T₀.toFinset \ {b₀} := by
      have := ctx.ham_cycle_segHamHeads_eq hH3 hHnd hHch hHclose hHcl
      rwa [hHsh_eq, hHset, hHl] at this
    obtain ⟨u₀, hu₀H, hu₀nb⟩ := ctx.ham_cycle_nonclique_exists_nonadj hH3 hHnd hHch hHclose hHnc hHcl
    rw [hHsh_eq] at hu₀H
    rw [hHl] at hu₀nb
    refine ⟨⟨u₀, hu₀H, hu₀nb⟩, b₀, List.getLast_mem hT₀ne, fun hbA => (ctx.mem_segHamHeads.mp hbA).2.1 rfl, ?_⟩
    intro v hvA w hvw
    rcases caseB_segHamHead_iso ctx hB hP hT₀U hvA hvw with hwT | hwX
    · by_cases hwb : w = b₀
      · exact Or.inr (Or.inl hwb)
      · exact Or.inl (hA₀_eq.symm ▸ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwT, Finset.notMem_singleton.mpr hwb⟩)
    · exact Or.inr (Or.inr hwX)
  · push Not at hcyc
    obtain ⟨_, hm, _, hzT, hznotA, _, hzcut⟩ := b2_nonHam_front_clique_cap ctx hP hT₀3 hcyc
    have hm' : 1 ≤ A₀.card ∧ A₀.card + 1 < T₀.length := hm
    refine ⟨⟨T₀.head hT₀ne, ctx.head_mem_segHamHeads hT₀ne hT₀nd hT₀ch (by omega),
      hcyc _ (ctx.head_mem_segHamHeads hT₀ne hT₀nd hT₀ch (by omega))⟩,
      T₀[A₀.card]'(by omega), hzT, hznotA, ?_⟩
    intro v hvA w hvw
    rcases caseB_segHamHead_iso ctx hB hP hT₀U hvA hvw with hwT | hwX
    · rcases hzcut v hvA w hwT hvw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr hwX)

/-- **No Closed Second Non-Clique**: Under `CaseB`, if `P` has non-clique front `T₀` and `Pr`
brings a non-clique segment `T_r` (`1 ≤ r ≤ k`) to the front in reverse orientation, then
`A(T_r.reverse)` MUST miss the first separator `(Pr.filter X)[0]`. -/
private lemma caseB_no_closed_second_nonclique (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hnc0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ ctx.k)
    (hncr : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[r]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    {Pr : List α} (hPr : ctx.IsValidPath Pr)
    (hPr0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) =
      ((splitByX ctx.X_G P)[r]'(by rw [ctx.splitByX_length_eq hP]; omega)).reverse) :
    ∀ v ∈ ctx.segHamHeads
        ((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega))
        (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _))),
      ¬ ctx.G.Adj v
        ((Pr.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hPr]; have := ctx.hk4; omega)) := by
  classical
  intro v hvPr hvx0
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hk4 := ctx.hk4
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  let Tr := (splitByX ctx.X_G P)[r]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  have hTrne : Tr ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  let b₀ := T₀.getLast hT₀ne
  let ar := Tr.head hTrne
  let br := Tr.getLast hTrne
  obtain ⟨_, _, _, _, _, ⟨u₀, hu₀A₀, hu₀nb₀⟩, _⟩ := caseB_nonclique_front_cap ctx hB hP hnc0
  have hnc_Pr0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset : Set α) := by
    simpa only [hPr0, List.toFinset_reverse] using hncr
  obtain ⟨_, hTr_rev_U, _, _, _, ⟨ur, hurAr, hurnar⟩, _⟩ := caseB_nonclique_front_cap ctx hB hPr hnc_Pr0
  have hPr0_last : ((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _)) = ar := by
    simp only [hPr0, List.getLast_reverse]; rfl
  have hurTr : ur ∈ Tr := by
    have := (ctx.mem_segHamHeads.mp hurAr).1; rwa [hPr0, List.mem_reverse] at this
  have hurn_ar_ne : ur ≠ ar := hPr0_last ▸ (ctx.mem_segHamHeads.mp hurAr).2.1
  have hurn_ar : ¬ ctx.G.Adj ur ar := hPr0_last ▸ hurnar
  -- `N(ur) ⊆ Tr ∪ X_G` and `N(ar) ⊆ Tr ∪ X_G`.
  have hur_iso : ∀ w, ctx.G.Adj ur w → w ∈ Tr ∨ w ∈ ctx.X_G := fun w huw => by
    have hres := caseB_segHamHead_iso ctx hB hPr hTr_rev_U hurAr huw
    simpa only [hPr0, List.mem_reverse] using hres
  have har_iso : ∀ w, ctx.G.Adj ar w → w ∈ Tr ∨ w ∈ ctx.X_G := fun w haw => by
    obtain ⟨_, _, Hv, hHvne, hHvnd, hHvch, hHvmem, hHvh, hHvl⟩ := ctx.mem_segHamHeads.mp hvPr
    obtain ⟨Pr2, hPr2, _, h02⟩ := reord_front_rot0_inv ctx (trivialInv ctx) hPr trivial
      hHvne hHvnd hHvch hHvmem hHvl (hHvh.symm ▸ hvx0)
    have hHvrev_U : ∀ x ∈ Hv.reverse, x ∈ ctx.U := fun x hx =>
      hTr_rev_U x ((hHvmem x).mp (List.mem_reverse.mp hx))
    have hhead2 : Hv.reverse.head (List.reverse_ne_nil_iff.mpr hHvne) = ar := by
      rw [List.head_reverse, hHvl, hPr0_last]
    have hres := caseB_head0_iso ctx hB hPr2 (by simpa only [h02] using hHvrev_U)
      (by simpa only [h02, hhead2] using haw)
    simp only [h02] at hres
    rcases hres with hwH | hwX
    · exact Or.inl (List.mem_reverse.mp (hPr0 ▸ (hHvmem w).mp (List.mem_reverse.mp hwH)))
    · exact Or.inr hwX
  -- Construct `(k + 4)`-independent set `insert ur (insert ar (insert u₀ (IR.erase br)))`.
  obtain ⟨hIR_ind, hIR_card⟩ := ctx.I_R_indep hP
  let f : Fin (ctx.k + 1) → α := fun i =>
    ((splitByX ctx.X_G P)[i.1]'(by omega)).getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
  let IR : Finset α := insert ctx.r₀ (Finset.univ.image f)
  have hbr_mem : br ∈ IR := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
  have hI0_notTr : ∀ w ∈ IR.erase br, w ∉ Tr ∧ w ∉ ctx.X_G := by
    intro w hw
    obtain ⟨hwbr, hwIR⟩ := Finset.mem_erase.mp hw
    rcases Finset.mem_insert.mp hwIR with rfl | himg
    · exact ⟨fun hr => ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 Tr (List.getElem_mem _) ctx.r₀ hr).2 rfl, ctx.hr₀X⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      have hir : i.1 ≠ r := fun heq => hwbr (by dsimp only [f, br, Tr]; congr 2)
      exact ⟨fun hmem => ctx.splitByX_seg_disjoint hP i.1 (by omega) r (by omega) hir _ (List.getLast_mem _) hmem,
        ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) _ (List.getLast_mem _)).1⟩
  have hu₀T₀ : u₀ ∈ T₀ := (ctx.mem_segHamHeads.mp hu₀A₀).1
  have hu₀_notTr : u₀ ∉ Tr := fun h => ctx.splitByX_seg_disjoint hP 0 (by omega) r (by omega) (by omega) u₀ hu₀T₀ h
  have hu₀_notX : u₀ ∉ ctx.X_G := ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) u₀ hu₀T₀).1
  have hu₀_notIR : u₀ ∉ IR := fun huIR => by
    rcases Finset.mem_insert.mp huIR with rfl | himg
    · exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) _ hu₀T₀).2 rfl
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      by_cases hi0 : i.1 = 0
      · exact (ctx.mem_segHamHeads.mp hu₀A₀).2.1 (hi.symm.trans (by dsimp only [f, b₀, T₀]; congr 2))
      · exact ctx.splitByX_seg_disjoint hP 0 (by omega) i.1 (by omega) (Ne.symm hi0) u₀ hu₀T₀
          (by rw [← hi]; exact List.getLast_mem _)
  have hu₀_nadj_IR : ∀ w ∈ IR, ¬ ctx.G.Adj u₀ w := by
    intro w hwIR
    rcases Finset.mem_insert.mp hwIR with rfl | himg
    · intro hadj; exact hu₀_notX ((ctx.hNr₀ u₀).mp hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      by_cases hi0 : i.1 = 0
      · have heq : f i = b₀ := by dsimp only [f, b₀, T₀]; congr 2
        rw [heq]; exact hu₀nb₀
      · exact (ctx.front_nonlast_not_adj_last_pos hP hu₀A₀ (by omega) (by omega)).1
  let I1 : Finset α := insert u₀ (IR.erase br)
  have hI1_notTr : ∀ w ∈ I1, w ∉ Tr ∧ w ∉ ctx.X_G := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw0
    · exact ⟨hu₀_notTr, hu₀_notX⟩
    · exact hI0_notTr w hw0
  have hI1_ind : ctx.G.IsIndepSet (I1 : Set α) := by
    intro x hx y hy hxy hadj
    simp only [I1, Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx0 <;> rcases hy with rfl | hy0
    · exact hxy rfl
    · exact hu₀_nadj_IR y (Finset.mem_of_mem_erase hy0) hadj
    · exact hu₀_nadj_IR x (Finset.mem_of_mem_erase hx0) hadj.symm
    · exact hIR_ind (Finset.mem_of_mem_erase hx0) (Finset.mem_of_mem_erase hy0) hxy hadj
  have hI1_card : I1.card = ctx.k + 2 := by
    rw [Finset.card_insert_of_notMem (fun h => hu₀_notIR (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hbr_mem, hIR_card]; omega
  let I : Finset α := insert ur (insert ar I1)
  have hI_ind : ctx.G.IsIndepSet (I : Set α) := by
    intro x hx y hy hxy hadj
    simp only [I, Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx1 <;> rcases hy with rfl | rfl | hy1
    · exact hxy rfl
    · exact hurn_ar hadj
    · rcases hur_iso y hadj with h1 | h2
      · exact (hI1_notTr y hy1).1 h1
      · exact (hI1_notTr y hy1).2 h2
    · exact hurn_ar hadj.symm
    · exact hxy rfl
    · rcases har_iso y hadj with h1 | h2
      · exact (hI1_notTr y hy1).1 h1
      · exact (hI1_notTr y hy1).2 h2
    · rcases hur_iso x hadj.symm with h1 | h2
      · exact (hI1_notTr x hx1).1 h1
      · exact (hI1_notTr x hx1).2 h2
    · rcases har_iso x hadj.symm with h1 | h2
      · exact (hI1_notTr x hx1).1 h1
      · exact (hI1_notTr x hx1).2 h2
    · exact hI1_ind hx1 hy1 hxy hadj
  have hI_card : I.card = ctx.k + 4 := by
    have har_notI1 : ar ∉ I1 := fun h => (hI1_notTr ar h).1 (List.head_mem hTrne)
    have hur_not : ur ∉ insert ar I1 := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact hurn_ar_ne rfl
      · exact (hI1_notTr ur h1).1 hurTr
    rw [Finset.card_insert_of_notMem hur_not, Finset.card_insert_of_notMem har_notI1, hI1_card]
  have hle := ctx.hα I hI_ind
  omega

/-- **Case II.A Steps 1–2 (`J₃` Forcing Lemma)**: Under `CaseB`, if `P` has non-clique front `T₀`
whose `A₀` misses `xs[0]`, and `T_r` (`2 ≤ r ≤ k`) is non-clique, then `b₀ ~ a₁`. -/
private lemma missedX0_forces_last0_adj_head1 (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hnc0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    (hmiss0 : ∀ u ∈ ctx.segHamHeads
        ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega))
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))),
      ¬ ctx.G.Adj u
        ((P.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hP]; have := ctx.hk4; omega)))
    {r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ ctx.k)
    (hncr : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[r]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α)) :
    ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      (((splitByX ctx.X_G P)[1]'(by rw [ctx.splitByX_length_eq hP]; have := ctx.hk4; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) := by
  classical
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  have h5 := ctx.card_ge_five
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  let Tr := (splitByX ctx.X_G P)[r]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  have hTrne : Tr ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  let b₀ := T₀.getLast hT₀ne
  let A₀ := ctx.segHamHeads T₀ b₀
  obtain ⟨_, hT₀U, _, hA₀ne, hA₀U, ⟨u₀, hu₀A₀, hu₀nb₀⟩, ⟨z₀, _, _, hz₀N⟩⟩ :=
    caseB_nonclique_front_cap ctx hB hP hnc0
  have hA₀_adj_pos : ∀ m (hm : m < ctx.k), 1 ≤ m → ∃ u ∈ A₀, ctx.G.Adj u (xs[m]'(by omega)) := by
    rcases exists_missed_sep_idx ctx hP hA₀ne hA₀U hz₀N with hall | ⟨q, hq, _, hqother⟩
    · intro m hm _; exact hall m hm
    · have hq0 : q = 0 := by
        by_contra hne
        obtain ⟨u, huA₀, hu0⟩ := hqother 0 (by omega) (Ne.symm hne)
        exact hmiss0 u huA₀ hu0
      intro m hm hm1; exact hqother m hm (by omega)
  -- Step 1: `b₀` is NOT adjacent to `Ts[m].head` for any `2 ≤ m ≤ r`.
  have hb₀_nadj_am : ∀ m (hm2 : 2 ≤ m) (hmr : m ≤ r),
      ¬ ctx.G.Adj b₀ (((splitByX ctx.X_G P)[m]'(by omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) := by
    intro m hm2 hmr hadj_bm
    obtain ⟨w, hwA₀, hw_xm1⟩ := hA₀_adj_pos (m - 1) (by omega) (by omega)
    obtain ⟨_, _, Hw, hHwne, hHwnd, hHwch, hHwmem, hHwh, hHwl⟩ := ctx.mem_segHamHeads.mp hwA₀
    have hHw_len : Hw.length = T₀.length := by
      have hset : Hw.toFinset = T₀.toFinset := by ext v; simp [hHwmem v]
      rw [← List.toFinset_card_of_nodup hHwnd,
        ← List.toFinset_card_of_nodup (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)), hset]
    have hlen : (splitByX ctx.X_G P).length = xs.length + 1 := by omega
    have hPeq : P = interleave (splitByX ctx.X_G P) xs := (interleave_splitByX ctx.X_G P).symm
    obtain ⟨L, M, R, _, hM, hR, hsplit, _, _, _, _, hRh, _, hL0, _⟩ :=
      interleave_split_two hlen (ctx.splitByX_seg_ne_nil hP) (a := 0) (b := m - 1) (by omega) (by omega)
    have hLeq : L = T₀ := hL0 rfl
    have hPsplit : P = T₀ ++ xs[0]'(by omega) :: (M ++ xs[m - 1]'(by omega) :: R) := by
      conv_lhs => rw [hPeq, hsplit, hLeq]
    have hMR_ne : M ++ xs[m - 1]'(by omega) :: R ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
    have ⟨hx0_MR, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hx0_Mh : ctx.G.Adj (xs[0]'(by omega)) (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hx0_MR
    have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
    have hMl_xm1 : ctx.G.Adj (M.getLast hM) (xs[m - 1]'(by omega)) :=
      adj_across_append_bj hMRch hM (List.cons_ne_nil _ _)
    have ⟨_, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj hMRch)
    have hRhead_eq : R.head hR = ((splitByX ctx.X_G P)[m]'(by omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
      have heq : m - 1 + 1 = m := by omega
      simpa only [heq] using hRh
    have hx0_X : xs[0]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    let Q := [ctx.r₀, xs[0]'(by omega)] ++ M ++ [xs[m - 1]'(by omega)] ++ Hw ++ R
    have hQlen : Q.length = P.length + 1 := by
      have h1 := congrArg List.length hPsplit
      simp only [Q, List.length_append, List.length_cons, List.length_nil] at h1 ⊢; omega
    refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
    · have h1 : ([ctx.r₀, xs[0]'(by omega)] ++ M).IsChain ctx.G.Adj :=
        isChain_append_adj_of
          (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx0_X, List.isChain_singleton _⟩)
          hMch (fun _ _ => by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0_Mh)
      have h2 : ([ctx.r₀, xs[0]'(by omega)] ++ M ++ [xs[m - 1]'(by omega)]).IsChain ctx.G.Adj :=
        isChain_append_adj_of h1 (List.isChain_singleton _) (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ hM, List.head_singleton]; exact hMl_xm1)
      have h3 : ([ctx.r₀, xs[0]'(by omega)] ++ M ++ [xs[m - 1]'(by omega)] ++ Hw).IsChain ctx.G.Adj :=
        isChain_append_adj_of h2 hHwch (fun _ _ => by
          simp only [List.getLast_append_singleton, hHwh]; exact hw_xm1.symm)
      exact isChain_append_adj_of h3 hRch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hHwne, hHwl, hRhead_eq]; exact hadj_bm)
    · intro v; by_cases hv : v = ctx.r₀
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (hv ▸ List.mem_cons_self))))
      · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
        rcases List.mem_append.mp hvP with hvT0 | hvRest
        · exact List.mem_append_left _ (List.mem_append_right _ ((hHwmem v).mpr hvT0))
        · rcases List.mem_cons.mp hvRest with rfl | hvRest2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          · rcases List.mem_append.mp hvRest2 with hvM | hvRest3
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ hvM)))
            · rcases List.mem_cons.mp hvRest3 with rfl | hvR
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              · exact List.mem_append_right _ hvR
  -- Step 2: Force `b₀ ~ Ts[1].head` via `J₃`.
  by_contra hb₀_na1
  obtain ⟨Pr, hPr, _, hPr_le, hPr_r, hPr_gt, _, _⟩ :=
    front_reach_rev ctx (trivialInv ctx) hP trivial (by omega : 1 ≤ r) hrk (fun hrlt => by
      obtain ⟨u, huA₀, huadj⟩ := hA₀_adj_pos r hrlt (by omega)
      obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp huA₀
      exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩)
  have hPr0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) = Tr.reverse := by
    simpa only [Nat.sub_zero] using hPr_le 0 (by omega)
  have hnc_Pr0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset : Set α) := by
    simpa only [hPr0, List.toFinset_reverse] using hncr
  obtain ⟨_, hPr0_U, _, _, _, ⟨ur, hurAr, hurnar⟩, _⟩ := caseB_nonclique_front_cap ctx hB hPr hnc_Pr0
  let ar := Tr.head hTrne
  have hPr0_last : ((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _)) = ar := by
    simp only [hPr0, List.getLast_reverse]; rfl
  have hurTr : ur ∈ Tr := by
    have := (ctx.mem_segHamHeads.mp hurAr).1; rwa [hPr0, List.mem_reverse] at this
  have hurn_ar_ne : ur ≠ ar := hPr0_last ▸ (ctx.mem_segHamHeads.mp hurAr).2.1
  have hurn_ar : ¬ ctx.G.Adj ur ar := hPr0_last ▸ hurnar
  have hur_iso : ∀ w, ctx.G.Adj ur w → w ∈ Tr ∨ w ∈ ctx.X_G := fun w huw => by
    have hres := caseB_segHamHead_iso ctx hB hPr hPr0_U hurAr huw
    simpa only [hPr0, List.mem_reverse] using hres
  have hu₀_iso : ∀ w, ctx.G.Adj u₀ w → w ∈ T₀ ∨ w ∈ ctx.X_G := fun w huw =>
    caseB_segHamHead_iso ctx hB hP hT₀U hu₀A₀ huw
  -- Build `Ibase := I_R(Pr).erase (Ts_Pr[r].getLast)` of size `k + 1`.
  obtain ⟨hIR_ind, hIR_card⟩ := ctx.I_R_indep hPr
  let fPr : Fin (ctx.k + 1) → α := fun i =>
    ((splitByX ctx.X_G Pr)[i.1]'(by rw [ctx.splitByX_length_eq hPr]; exact i.2)).getLast
      (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _))
  let IRPr : Finset α := insert ctx.r₀ (Finset.univ.image fPr)
  let tR := fPr ⟨r, by omega⟩
  have htR_mem : tR ∈ IRPr := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
  let Ibase : Finset α := IRPr.erase tR
  have hIbase_card : Ibase.card = ctx.k + 1 := by rw [Finset.card_erase_of_mem htR_mem, hIR_card]; omega
  have hIbase_ind : ctx.G.IsIndepSet (Ibase : Set α) :=
    fun x hx y hy hxy hadj => hIR_ind (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy hadj
  have hIbase_props : ∀ w ∈ Ibase,
      w ∉ T₀ ∧ w ∉ ctx.X_G ∧ (w ≠ ar → w ∉ Tr) ∧ ¬ ctx.G.Adj b₀ w := by
    intro w hw
    obtain ⟨hwtR, hwIR⟩ := Finset.mem_erase.mp hw
    rcases Finset.mem_insert.mp hwIR with rfl | himg
    · refine ⟨fun h => ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) _ h).2 rfl,
        ctx.hr₀X,
        fun _ h => ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 Tr (List.getElem_mem _) _ h).2 rfl,
        fun hadj => (ctx.I_R_not_adj hP).1 0 (by omega) hadj.symm⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      have hir : i.1 ≠ r := fun h => hwtR (by dsimp only [tR, fPr]; congr 2)
      have hnotT₀ : fPr i ∉ T₀ := fun hT₀ => by
        have hmem_r : fPr i ∈ (splitByX ctx.X_G Pr)[r]'(by rw [ctx.splitByX_length_eq hPr]; omega) :=
          (hPr_r (fPr i)).mpr hT₀
        exact ctx.splitByX_seg_disjoint hPr i.1 (by rw [ctx.splitByX_length_eq hPr]; exact i.2) r
          (by rw [ctx.splitByX_length_eq hPr]; omega) hir (fPr i) (List.getLast_mem _) hmem_r
      have hnotX : fPr i ∉ ctx.X_G :=
        ((ctx.splitByX_spec hPr).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) _ (List.getLast_mem _)).1
      have hnotTr : fPr i ≠ ar → fPr i ∉ Tr := fun hne hmemTr => by
        by_cases hi0 : i.1 = 0
        · exact hne (by dsimp only [fPr]; simp only [hi0, hPr0_last])
        · have hmem0 : fPr i ∈ (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) := by
            rw [hPr0, List.mem_reverse]; exact hmemTr
          exact ctx.splitByX_seg_disjoint hPr i.1 (by rw [ctx.splitByX_length_eq hPr]; exact i.2) 0
            (by rw [ctx.splitByX_length_eq hPr]; omega) hi0 (fPr i) (List.getLast_mem _) hmem0
      have hb₀_nadj : ¬ ctx.G.Adj b₀ (fPr i) := by
        by_cases hilt : i.1 < r
        · have hseg : (splitByX ctx.X_G Pr)[i.1]'(by rw [ctx.splitByX_length_eq hPr]; exact i.2) =
              ((splitByX ctx.X_G P)[r - i.1]'(by omega)).reverse := hPr_le i.1 hilt
          have hfeq : fPr i = ((splitByX ctx.X_G P)[r - i.1]'(by omega)).head
              (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
            dsimp only [fPr]; simp only [hseg, List.getLast_reverse]
          rw [hfeq]
          by_cases h1 : r - i.1 = 1
          · simpa only [h1] using hb₀_na1
          · exact hb₀_nadj_am (r - i.1) (by omega) (by omega)
        · have higt : r < i.1 := by omega
          have hseg : (splitByX ctx.X_G Pr)[i.1]'(by rw [ctx.splitByX_length_eq hPr]; exact i.2) =
              (splitByX ctx.X_G P)[i.1]'(by omega) := hPr_gt i.1 higt (by omega)
          have hfeq : fPr i = ((splitByX ctx.X_G P)[i.1]'(by omega)).getLast
              (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
            dsimp only [fPr]; simp only [hseg]
          rw [hfeq]
          exact (ctx.I_R_not_adj hP).2 0 (by omega) i.1 (by omega)
      exact ⟨hnotT₀, hnotX, hnotTr, hb₀_nadj⟩
  have hu₀T₀ : u₀ ∈ T₀ := (ctx.mem_segHamHeads.mp hu₀A₀).1
  have hu₀_ne_b₀ : u₀ ≠ b₀ := (ctx.mem_segHamHeads.mp hu₀A₀).2.1
  have hb₀_notTr : b₀ ∉ Tr := fun h => ctx.splitByX_seg_disjoint hP 0 (by omega) r (by omega) (by omega) b₀ (List.getLast_mem _) h
  have hb₀_notX : b₀ ∉ ctx.X_G := ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) b₀ (List.getLast_mem _)).1
  have hu₀_notTr : u₀ ∉ Tr := fun h => ctx.splitByX_seg_disjoint hP 0 (by omega) r (by omega) (by omega) u₀ hu₀T₀ h
  have hu₀_notX : u₀ ∉ ctx.X_G := ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 T₀ (List.getElem_mem _) u₀ hu₀T₀).1
  let J3 : Finset α := insert ur (insert b₀ (insert u₀ Ibase))
  have hJ3_ind : ctx.G.IsIndepSet (J3 : Set α) := by
    intro x hx y hy hxy hadj
    simp only [J3, Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | rfl | hxB <;> rcases hy with rfl | rfl | rfl | hyB
    · exact hxy rfl
    · rcases hur_iso b₀ hadj with h1 | h2
      · exact hb₀_notTr h1
      · exact hb₀_notX h2
    · rcases hur_iso y hadj with h1 | h2
      · exact hu₀_notTr h1
      · exact hu₀_notX h2
    · by_cases hyar : y = ar
      · exact hurn_ar (hyar ▸ hadj)
      · rcases hur_iso y hadj with h1 | h2
        · exact (hIbase_props y hyB).2.2.1 hyar h1
        · exact (hIbase_props y hyB).2.1 h2
    · rcases hur_iso b₀ hadj.symm with h1 | h2
      · exact hb₀_notTr h1
      · exact hb₀_notX h2
    · exact hxy rfl
    · exact hu₀nb₀ hadj.symm
    · exact (hIbase_props y hyB).2.2.2 hadj
    · rcases hur_iso x hadj.symm with h1 | h2
      · exact hu₀_notTr h1
      · exact hu₀_notX h2
    · exact hu₀nb₀ hadj
    · exact hxy rfl
    · rcases hu₀_iso y hadj with h1 | h2
      · exact (hIbase_props y hyB).1 h1
      · exact (hIbase_props y hyB).2.1 h2
    · by_cases hxar : x = ar
      · exact hurn_ar (hxar ▸ hadj.symm)
      · rcases hur_iso x hadj.symm with h1 | h2
        · exact (hIbase_props x hxB).2.2.1 hxar h1
        · exact (hIbase_props x hxB).2.1 h2
    · exact (hIbase_props x hxB).2.2.2 hadj.symm
    · rcases hu₀_iso x hadj.symm with h1 | h2
      · exact (hIbase_props x hxB).1 h1
      · exact (hIbase_props x hxB).2.1 h2
    · exact hIbase_ind hxB hyB hxy hadj
  have hJ3_card : J3.card = ctx.k + 4 := by
    have hu₀_notB : u₀ ∉ Ibase := fun h => (hIbase_props u₀ h).1 hu₀T₀
    have hb₀_not : b₀ ∉ insert u₀ Ibase := fun h => by
      rcases Finset.mem_insert.mp h with rfl | hB
      · exact hu₀_ne_b₀ rfl
      · exact (hIbase_props b₀ hB).1 (List.getLast_mem _)
    have hur_not : ur ∉ insert b₀ (insert u₀ Ibase) := fun h => by
      rcases Finset.mem_insert.mp h with rfl | h1
      · exact hb₀_notTr hurTr
      · rcases Finset.mem_insert.mp h1 with rfl | hB
        · exact hu₀_notTr hurTr
        · exact (hIbase_props ur hB).2.2.1 hurn_ar_ne hurTr
    rw [Finset.card_insert_of_notMem hur_not, Finset.card_insert_of_notMem hb₀_not,
      Finset.card_insert_of_notMem hu₀_notB, hIbase_card]
  have hle := ctx.hα J3 hJ3_ind
  omega

/-- **Theorem B2.6 Step 3 Subcase II (`q = 0 ⇒ False`)**: Under `CaseB`, NO valid path can have
a non-clique front segment `T₀` whose `A₀` misses `xs[0]`. -/
private lemma caseB_no_missedX0 (ctx : B2Setup α) (hB : CaseB ctx)
    {P : List α} (hP : ctx.IsValidPath P)
    (hnc0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).toFinset : Set α))
    (hmiss0 : ∀ u ∈ ctx.segHamHeads
        ((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega))
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))),
      ¬ ctx.G.Adj u
        ((P.filter (fun u => decide (u ∈ ctx.X_G)))[0]'(by rw [ctx.filter_X_length_eq hP]; have := ctx.hk4; omega))) :
    False := by
  classical
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  have h5 := ctx.card_ge_five
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  let b₀ := T₀.getLast hT₀ne
  let A₀ := ctx.segHamHeads T₀ b₀
  obtain ⟨hT₀3, hT₀U, _, hA₀ne, hA₀U, _, ⟨z₀, hz₀T₀, hz₀notA₀, hz₀N⟩⟩ :=
    caseB_nonclique_front_cap ctx hB hP hnc0
  have hA₀_adj_pos : ∀ m (hm : m < ctx.k), 1 ≤ m → ∃ u ∈ A₀, ctx.G.Adj u (xs[m]'(by omega)) := by
    rcases exists_missed_sep_idx ctx hP hA₀ne hA₀U hz₀N with hall | ⟨q, hq, _, hqother⟩
    · intro m hm _; exact hall m hm
    · have hq0 : q = 0 := by
        by_contra hne
        obtain ⟨u, huA₀, hu0⟩ := hqother 0 (by omega) (Ne.symm hne)
        exact hmiss0 u huA₀ hu0
      intro m hm hm1; exact hqother m hm (by omega)
  have hreach_m : ∀ (m : ℕ) (hm : m < ctx.k), 1 ≤ m →
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T₀) ∧ H.getLast hH = b₀ ∧
        ctx.G.Adj (H.head hH) (xs[m]'(by omega)) := by
    intro m hm hm1
    obtain ⟨u, huA₀, huadj⟩ := hA₀_adj_pos m hm hm1
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp huA₀
    exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩
  have hiso : ∀ Q (hQ : ctx.IsValidPath Q), (trivialInv ctx).P Q →
      (∀ u ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega), u ∈ ctx.U) →
      ∀ w, ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) w →
      w ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega) ∨ w ∈ ctx.X_G :=
    fun Q hQ _ hU _ hadj => caseB_head0_iso ctx hB hQ hU hadj
  by_cases hex2 : ∃ r : ℕ, ∃ hrk : r ≤ ctx.k, 2 ≤ r ∧
      ¬ ctx.G.IsClique (((splitByX ctx.X_G P)[r]'(by omega)).toFinset : Set α)
  · -- Case II.A: `∃ r ≥ 2` with `T_r` non-clique ⇒ `b₀ ~ a₁`, `a_r ~ b_{r-1}`, explicit `(P.length + 1)`-path!
    obtain ⟨r, hrk, hr2, hncr⟩ := hex2
    let Tr := (splitByX ctx.X_G P)[r]'(by omega)
    have hTrne : Tr ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
    have hb₀_a1 : ctx.G.Adj b₀ (((splitByX ctx.X_G P)[1]'(by omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) :=
      missedX0_forces_last0_adj_head1 ctx hB hP hnc0 hmiss0 hr2 hrk hncr
    obtain ⟨Pr, hPr, _, hPr_le, hPr_r, _, hPr_xs_lt, _⟩ :=
      front_reach_rev ctx (trivialInv ctx) hP trivial (by omega : 1 ≤ r) hrk
        (fun hrlt => hreach_m r hrlt (by omega))
    have hPr0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) = Tr.reverse := by
      simpa only [Nat.sub_zero] using hPr_le 0 (by omega)
    have hPr1 : (splitByX ctx.X_G Pr)[1]'(by rw [ctx.splitByX_length_eq hPr]; omega) =
        ((splitByX ctx.X_G P)[r - 1]'(by omega)).reverse := hPr_le 1 (by omega)
    have hnc_Pr0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset : Set α) := by
      simpa only [hPr0, List.toFinset_reverse] using hncr
    have hnc_Prr : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[r]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset : Set α) := by
      have hset : ((splitByX ctx.X_G Pr)[r]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset = T₀.toFinset := by
        ext v; simp only [List.mem_toFinset]; exact hPr_r v
      rwa [hset]
    have hmiss_Pr0 := caseB_no_closed_second_nonclique ctx hB hP hnc0 (by omega) hrk hncr hPr hPr0
    have har_br1 : ctx.G.Adj (Tr.head hTrne) (((splitByX ctx.X_G P)[r - 1]'(by omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) := by
      have h := missedX0_forces_last0_adj_head1 ctx hB hPr hnc_Pr0 hmiss_Pr0 hr2 hrk hnc_Prr
      simpa only [hPr0, hPr1, List.getLast_reverse, List.head_reverse] using h
    -- Obtain `Hr` on `Tr` from `u_r ~ xs[0]` to `a_r = Tr.head`.
    obtain ⟨_, _, _, hAr_ne, hAr_U, _, ⟨zr, _, _, hzrN⟩⟩ := caseB_nonclique_front_cap ctx hB hPr hnc_Pr0
    have hAr_adj_x0 : ∃ ur ∈ ctx.segHamHeads ((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega))
        (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hPr _ (List.getElem_mem _))),
        ctx.G.Adj ur (xs[0]'(by omega)) := by
      have hxs_eq : (Pr.filter (fun u => decide (u ∈ ctx.X_G)))[r - 1]'(by rw [ctx.filter_X_length_eq hPr]; omega) =
          xs[0]'(by omega) := by
        have := hPr_xs_lt (r - 1) (by omega)
        have heq : r - 1 - (r - 1) = 0 := by omega
        simpa only [heq] using this
      rw [← hxs_eq]
      rcases exists_missed_sep_idx ctx hPr hAr_ne hAr_U hzrN with hall | ⟨q', hq', _, hq'other⟩
      · exact hall (r - 1) (by omega)
      · have hq'0 : q' = 0 := by
          by_contra hne
          obtain ⟨u, huA, hu0⟩ := hq'other 0 (by omega) (Ne.symm hne)
          exact hmiss_Pr0 u huA hu0
        exact hq'other (r - 1) (by omega) (by omega)
    obtain ⟨ur, hurAr, hur_x0⟩ := hAr_adj_x0
    obtain ⟨_, _, Hr, hHrne, hHrnd, hHrch, hHrmem, hHrh, hHrl⟩ := ctx.mem_segHamHeads.mp hurAr
    have hHrmem_Tr : ∀ v, v ∈ Hr ↔ v ∈ Tr := fun v => by rw [hHrmem v, hPr0, List.mem_reverse]
    have hHr_len : Hr.length = Tr.length := by
      have hset : Hr.toFinset = Tr.toFinset := by ext v; simp [hHrmem_Tr v]
      rw [← List.toFinset_card_of_nodup hHrnd,
        ← List.toFinset_card_of_nodup (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)), hset]
    have hHr_last : Hr.getLast hHrne = Tr.head hTrne := by
      simpa only [hPr0, List.getLast_reverse] using hHrl
    have hxr1_X : xs[r - 1]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    have hx0_X : xs[0]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    have htriple : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] : List α).IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨((ctx.hNr₀ _).mpr hxr1_X).symm,
        List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx0_X, List.isChain_singleton _⟩⟩
    by_cases hrk_eq : r = ctx.k
    · -- `r = k`: `Q := [x_{k-1}, r₀, x₀] ++ Hr ++ M.reverse ++ T₀.reverse`
      have hlen : (splitByX ctx.X_G P).length = xs.length + 1 := by omega
      have hPeq : P = interleave (splitByX ctx.X_G P) xs := (interleave_splitByX ctx.X_G P).symm
      obtain ⟨L, M, R, _, hM, _, hsplit, _, _, hMh, hMl, _, _, hL0, hRlast⟩ :=
        interleave_split_two hlen (ctx.splitByX_seg_ne_nil hP) (a := 0) (b := ctx.k - 1) (by omega) (by omega)
      have hLeq : L = T₀ := hL0 rfl
      have hReq : R = Tr := by
        have h1 := hRlast (by omega)
        have h2 : (splitByX ctx.X_G P)[xs.length]'(by omega) = Tr := by dsimp only [Tr]; congr 1; omega
        exact h1.trans h2
      have hPsplit : P = T₀ ++ xs[0]'(by omega) :: (M ++ xs[r - 1]'(by omega) :: Tr) := by
        have hidx : xs[ctx.k - 1]'(by omega) = xs[r - 1]'(by omega) := by congr 1; omega
        conv_lhs => rw [hPeq, hsplit, hLeq, hReq, hidx]
      have hMR_ne : M ++ xs[r - 1]'(by omega) :: Tr ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
      have ⟨_, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
      have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
      have hMhead : M.head hM = ((splitByX ctx.X_G P)[1]'(by omega)).head
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := hMh
      have hMlast : M.getLast hM = ((splitByX ctx.X_G P)[r - 1]'(by omega)).getLast
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
        have heq : ctx.k - 1 = r - 1 := by omega
        simpa only [heq] using hMl
      have hT₀ch : T₀.IsChain ctx.G.Adj := ctx.splitByX_seg_isChain hP _ (List.getElem_mem _)
      let Q := [xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr ++ M.reverse ++ T₀.reverse
      have hQlen : Q.length = P.length + 1 := by
        have h1 := congrArg List.length hPsplit
        simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢; omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · have h1 : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr).IsChain ctx.G.Adj :=
          isChain_append_adj_of htriple hHrch (fun _ _ => by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hHrh]; exact hur_x0.symm)
        have h2 : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr ++ M.reverse).IsChain ctx.G.Adj :=
          isChain_append_adj_of h1 (isChain_reverse_of hMch) (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ hHrne, hHr_last, List.head_reverse, hMlast]; exact har_br1)
        exact isChain_append_adj_of h2 (isChain_reverse_of hT₀ch) (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM), List.getLast_reverse,
            hMhead, List.head_reverse]; exact hb₀_a1.symm)
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_cons_of_mem _ (hv ▸ List.mem_cons_self))))
        · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
          rcases List.mem_append.mp hvP with hvT0 | hvRest
          · exact List.mem_append_right _ (List.mem_reverse.mpr hvT0)
          · rcases List.mem_cons.mp hvRest with rfl | hvRest2
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · rcases List.mem_append.mp hvRest2 with hvM | hvRest3
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvM))
              · rcases List.mem_cons.mp hvRest3 with rfl | hvTr
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ((hHrmem_Tr v).mpr hvTr)))
    · -- `2 ≤ r < k`: `Q := [x_{r-1}, r₀, x₀] ++ Hr ++ M.reverse ++ H₀.reverse ++ (x_r :: R)`
      have hrlt : r < ctx.k := by omega
      obtain ⟨H₀, hH₀ne, hH₀nd, hH₀ch, hH₀mem, hH₀l, hH₀adj⟩ := hreach_m r hrlt (by omega)
      have hH₀_len : H₀.length = T₀.length := by
        have hset : H₀.toFinset = T₀.toFinset := by ext v; simp [hH₀mem v]
        rw [← List.toFinset_card_of_nodup hH₀nd,
          ← List.toFinset_card_of_nodup (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)), hset]
      obtain ⟨M, R, hM, _, hPsplit, hMhead, hMlast, _⟩ := split_around_seg_ge2_lt ctx hP (j := r) hr2 hrlt
      have htail_ne : Tr ++ xs[r]'(by omega) :: R ≠ [] := List.append_ne_nil_of_left_ne_nil hTrne _
      have hMR_ne : M ++ xs[r - 1]'(by omega) :: (Tr ++ xs[r]'(by omega) :: R) ≠ [] :=
        List.append_ne_nil_of_left_ne_nil hM _
      have ⟨_, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
      have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
      have htail_ch : (Tr ++ xs[r]'(by omega) :: R).IsChain ctx.G.Adj :=
        (isChain_cons_head_tail htail_ne (isChain_of_append_r_bj hMRch)).2
      have hxrR_ch : (xs[r]'(by omega) :: R).IsChain ctx.G.Adj := isChain_of_append_r_bj htail_ch
      let Q := [xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr ++ M.reverse ++
        H₀.reverse ++ (xs[r]'(by omega) :: R)
      have hQlen : Q.length = P.length + 1 := by
        have h1 := congrArg List.length hPsplit
        have hT₀_l : T₀.length = ((splitByX ctx.X_G P)[0]'(by omega)).length := rfl
        have hTr_l : Tr.length = ((splitByX ctx.X_G P)[r]'(by omega)).length := rfl
        simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢
        omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · have h1 : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr).IsChain ctx.G.Adj :=
          isChain_append_adj_of htriple hHrch (fun _ _ => by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hHrh]; exact hur_x0.symm)
        have h2 : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr ++ M.reverse).IsChain ctx.G.Adj :=
          isChain_append_adj_of h1 (isChain_reverse_of hMch) (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ hHrne, hHr_last, List.head_reverse, hMlast]; exact har_br1)
        have h3 : ([xs[r - 1]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ Hr ++ M.reverse ++ H₀.reverse).IsChain ctx.G.Adj :=
          isChain_append_adj_of h2 (isChain_reverse_of hH₀ch) (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM), List.getLast_reverse,
              hMhead, List.head_reverse, hH₀l]; exact hb₀_a1.symm)
        exact isChain_append_adj_of h3 hxrR_ch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hH₀ne),
            List.getLast_reverse, List.head_cons]; exact hH₀adj)
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_cons_of_mem _ (hv ▸ List.mem_cons_self)))))
        · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
          rcases List.mem_append.mp hvP with hvT0 | hvRest
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr ((hH₀mem v).mpr hvT0)))
          · rcases List.mem_cons.mp hvRest with rfl | hvRest2
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            · rcases List.mem_append.mp hvRest2 with hvM | hvRest3
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvM)))
              · rcases List.mem_cons.mp hvRest3 with rfl | hvRest4
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ List.mem_cons_self)))
                · rcases List.mem_append.mp hvRest4 with hvTr | hvR
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ ((hHrmem_Tr v).mpr hvTr))))
                  · exact List.mem_append_right _ hvR
  · -- Case II.B: All `T₂, …, T_k` are cliques!
    push Not at hex2
    by_cases h1cl : ctx.G.IsClique (((splitByX ctx.X_G P)[1]'(by omega)).toFinset : Set α)
    · -- All `T₁, …, T_k` are front-reachable cliques ⇒ at most 1 non-closed ⇒ `|Bad| ≤ 2`!
      have hall_cl : ∀ i (hi1 : 1 ≤ i) (hik : i ≤ ctx.k),
          ctx.G.IsClique (((splitByX ctx.X_G P)[i]'(by omega)).toFinset : Set α) := fun i hi1 hik => by
        by_cases h1 : i = 1
        · subst h1; exact h1cl
        · exact hex2 i hik (by omega)
      let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
        1 ≤ i.1 ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
        ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
      have hNC_le1 : NonClosed.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
        have ⟨hi1, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
        have ⟨hj1, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
        · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hi1 hlt (by omega) hi2 hj2
              (hall_cl i.1 hi1 (by omega)) (hall_cl j.1 hj1 (by omega))
              (fun hm => hreach_m i.1 hm hi1) (fun hm => hreach_m j.1 hm hj1) with h1 | h2
          · exact hni h1
          · exact hnj h2
        · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hj1 hgt' (by omega) hj2 hi2
              (hall_cl j.1 hj1 (by omega)) (hall_cl i.1 hi1 (by omega))
              (fun hm => hreach_m j.1 hm hj1) (fun hm => hreach_m i.1 hm hi1) with h1 | h2
          · exact hnj h1
          · exact hni h2
      let Bad : Finset (Fin (ctx.k + 1)) := insert ⟨0, by omega⟩ NonClosed
      refine at_most_two_nonclosed_contradiction ctx hP (Bad := Bad)
        ((Finset.card_insert_le _ _).trans (by omega)) (fun i hi2 hiBad => ?_)
      have hi1 : 1 ≤ i.1 := by
        by_contra h0; exact hiBad (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp; omega))))
      by_contra hni
      exact hiBad (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2, hni⟩))
    · -- `T₁` is non-clique and `T₂, …, T_k` are cliques ⇒ cut at `z₀ ∈ T₀ \ A₀`!
      let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
        2 ≤ i.1 ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
        ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
      have hNC_le1 : NonClosed.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
        have ⟨hi2', hi2, hni⟩ := (Finset.mem_filter.mp hi).2
        have ⟨hj2', hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
        · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial (by omega) hlt (by omega) hi2 hj2
              (hex2 i.1 (by omega) hi2') (hex2 j.1 (by omega) hj2')
              (fun hm => hreach_m i.1 hm (by omega)) (fun hm => hreach_m j.1 hm (by omega)) with h1 | h2
          · exact hni h1
          · exact hnj h2
        · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial (by omega) hgt' (by omega) hj2 hi2
              (hex2 j.1 (by omega) hj2') (hex2 i.1 (by omega) hi2')
              (fun hm => hreach_m j.1 hm (by omega)) (fun hm => hreach_m i.1 hm (by omega)) with h1 | h2
          · exact hnj h1
          · exact hni h2
      have hex_iEx : ∃ iEx : Fin (ctx.k + 1), ∀ i ∈ NonClosed, i = iEx := by
        by_cases hemp : NonClosed = ∅
        · exact ⟨⟨0, by omega⟩, fun i hi => (Finset.notMem_empty i (hemp ▸ hi)).elim⟩
        · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          exact ⟨r₀, fun i hi => by by_contra hne; have := Finset.one_lt_card.mpr ⟨i, hi, r₀, hr₀, hne⟩; omega⟩
      obtain ⟨iEx, hiEx⟩ := hex_iEx
      refine kill_cut_from_three_excl ctx hP (iA := ⟨0, by omega⟩) (iNC := ⟨1, by omega⟩) (iEx := iEx)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp; omega) hz₀T₀ hA₀ne (fun u hu => (ctx.mem_segHamHeads.mp hu).1) hz₀notA₀ hz₀N h1cl ?_
      intro i hi2 hi0 hi1 hiEx_ne
      by_contra hni
      have hge2 : 2 ≤ i.1 := by
        have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      exact hiEx_ne (hiEx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2, hi2, hni⟩))

/-- **Theorem B2.6 (`CaseB ⇒ False`)**: Complete closure of Case B (`B1` + `B2`). -/
private lemma caseB_false (ctx : B2Setup α) (hB : CaseB ctx) : False := by
  classical
  obtain ⟨P, hP, hnc0⟩ := caseB_exists_nonclique_front ctx hB
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 := ctx.hk4
  let T₀ := (splitByX ctx.X_G P)[0]'(by omega)
  have hT₀ne : T₀ ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
  let b₀ := T₀.getLast hT₀ne
  let A₀ := ctx.segHamHeads T₀ b₀
  obtain ⟨_, _, _, hA₀ne, hA₀U, _, ⟨z₀, _, _, hz₀N⟩⟩ := caseB_nonclique_front_cap ctx hB hP hnc0
  have hex_q : ∃ q : ℕ, q < ctx.k ∧
      ∀ m (hm : m < ctx.k), m ≠ q → ∃ u ∈ A₀, ctx.G.Adj u (xs[m]'(by omega)) := by
    rcases exists_missed_sep_idx ctx hP hA₀ne hA₀U hz₀N with hall | ⟨q, hq, _, hqother⟩
    · exact ⟨0, by omega, fun m hm _ => hall m hm⟩
    · exact ⟨q, hq, hqother⟩
  obtain ⟨q, hq, hqreach⟩ := hex_q
  have hreach_m : ∀ (m : ℕ) (hm : m < ctx.k), m ≠ q →
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T₀) ∧ H.getLast hH = b₀ ∧
        ctx.G.Adj (H.head hH) (xs[m]'(by omega)) := by
    intro m hm hmq
    obtain ⟨u, huA₀, huadj⟩ := hqreach m hm hmq
    obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp huA₀
    exact ⟨H, hHne, hHnd, hHch, hHmem, hHl, hHh.symm ▸ huadj⟩
  -- Every front-reachable `T_r` (`1 ≤ r ≤ k, r ≠ q`) MUST be a clique (else `caseB_no_closed_second_nonclique` + `caseB_no_missedX0`!).
  have hall_cl : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), r ≠ q →
      ctx.G.IsClique (((splitByX ctx.X_G P)[r]'(by omega)).toFinset : Set α) := by
    intro r hr1 hrk hrq
    by_contra hncr
    obtain ⟨Pr, hPr, _, hPr_le, _, _, _, _⟩ :=
      front_reach_rev ctx (trivialInv ctx) hP trivial hr1 hrk (fun hrlt => hreach_m r hrlt hrq)
    have hPr0 : (splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega) =
        ((splitByX ctx.X_G P)[r]'(by omega)).reverse := by
      simpa only [Nat.sub_zero] using hPr_le 0 (by omega)
    have hnc_Pr0 : ¬ ctx.G.IsClique (((splitByX ctx.X_G Pr)[0]'(by rw [ctx.splitByX_length_eq hPr]; omega)).toFinset : Set α) := by
      simpa only [hPr0, List.toFinset_reverse] using hncr
    exact caseB_no_missedX0 ctx hB hPr hnc_Pr0
      (caseB_no_closed_second_nonclique ctx hB hP hnc0 hr1 hrk hncr hPr hPr0)
  have hiso : ∀ Q (hQ : ctx.IsValidPath Q), (trivialInv ctx).P Q →
      (∀ u ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega), u ∈ ctx.U) →
      ∀ w, ctx.G.Adj (((splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega)).head
        (ctx.splitByX_seg_ne_nil hQ _ (List.getElem_mem _))) w →
      w ∈ (splitByX ctx.X_G Q)[0]'(by rw [ctx.splitByX_length_eq hQ]; omega) ∨ w ∈ ctx.X_G :=
    fun Q hQ _ hU _ hadj => caseB_head0_iso ctx hB hQ hU hadj
  let NonClosed := (Finset.univ : Finset (Fin (ctx.k + 1))).filter (fun i =>
    1 ≤ i.1 ∧ i.1 ≠ q ∧ 2 ≤ ((splitByX ctx.X_G P)[i.1]'(by omega)).length ∧
    ¬ IsClosedInU ctx ((splitByX ctx.X_G P)[i.1]'(by omega)))
  have hNC_le1 : NonClosed.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
    have ⟨hi1, hiq, hi2, hni⟩ := (Finset.mem_filter.mp hi).2
    have ⟨hj1, hjq, hj2, hnj⟩ := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt'
    · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hi1 hlt (by omega) hi2 hj2
          (hall_cl i.1 hi1 (by omega) hiq) (hall_cl j.1 hj1 (by omega) hjq)
          (fun hm => hreach_m i.1 hm hiq) (fun hm => hreach_m j.1 hm hjq) with h1 | h2
      · exact hni h1
      · exact hnj h2
    · rcases b_close_at_most_one ctx (trivialInv ctx) hiso hP trivial hj1 hgt' (by omega) hj2 hi2
          (hall_cl j.1 hj1 (by omega) hjq) (hall_cl i.1 hi1 (by omega) hiq)
          (fun hm => hreach_m j.1 hm hjq) (fun hm => hreach_m i.1 hm hiq) with h1 | h2
      · exact hnj h1
      · exact hni h2
  by_cases hNC_empty : NonClosed = ∅
  · let Bad : Finset (Fin (ctx.k + 1)) := {⟨0, by omega⟩, ⟨q, by omega⟩}
    refine at_most_two_nonclosed_contradiction ctx hP (Bad := Bad) Finset.card_le_two (fun i hi2 hiBad => ?_)
    have hi0 : i.1 ≠ 0 := fun h => hiBad (by simp [Bad, Fin.ext_iff, h])
    have hiq : i.1 ≠ q := fun h => hiBad (by simp [Bad, Fin.ext_iff, h])
    by_contra hni
    have hmem : i ∈ NonClosed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hiq, hi2, hni⟩
    rw [hNC_empty] at hmem; exact Finset.notMem_empty _ hmem
  · obtain ⟨r₀, hr₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hNC_empty
    have ⟨hr1, hrq, hr2, _⟩ := (Finset.mem_filter.mp hr₀_mem).2
    have hNC_sub : ∀ i ∈ NonClosed, i = r₀ := fun i hi => by
      by_contra hne
      have h2 : 2 ≤ NonClosed.card := Finset.one_lt_card.mpr ⟨i, hi, r₀, hr₀_mem, hne⟩
      omega
    let Tr := (splitByX ctx.X_G P)[r₀.1]'(by omega)
    have hTr_ne : Tr ≠ [] := ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)
    have hTr_cl : ctx.G.IsClique (Tr.toFinset : Set α) := hall_cl r₀.1 hr1 (by omega) hrq
    have hTr_U : ∀ u ∈ Tr, u ∈ ctx.U := (seg_len_ge_two_iff_subset_U ctx hP (List.getElem_mem _)).mp hr2
    let z := Tr.head hTr_ne
    let A : Finset α := Tr.toFinset \ {z}
    have hA_ne : A.Nonempty := ⟨Tr.getLast hTr_ne, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getLast_mem hTr_ne),
      Finset.notMem_singleton.mpr (head_ne_getLast_of_nodup_len2 hTr_ne
        (ctx.splitByX_seg_nodup hP _ (List.getElem_mem _)) hr2).symm⟩⟩
    obtain ⟨Qr, hQr, _, hQr_le, _, _, _, _⟩ :=
      front_reach_rev ctx (trivialInv ctx) hP trivial hr1 (by omega) (fun hlt => hreach_m r₀.1 hlt hrq)
    have hQr0 : (splitByX ctx.X_G Qr)[0]'(by rw [ctx.splitByX_length_eq hQr]; omega) = Tr.reverse := by
      simpa only [Nat.sub_zero] using hQr_le 0 (by omega)
    have hA_closed : ∀ u ∈ A, ∀ w, ctx.G.Adj u w → w ∈ A ∨ w = z ∨ w ∈ ctx.X_G := by
      intro u hu w huw
      obtain ⟨huTr, huz⟩ := Finset.mem_sdiff.mp hu
      have hu_sh : u ∈ ctx.segHamHeads Tr.reverse z :=
        clique_mem_segHamHeads ctx (by simpa [List.toFinset_reverse] using hTr_cl)
          (List.mem_reverse.mpr (List.mem_toFinset.mp huTr))
          (List.mem_reverse.mpr (List.head_mem hTr_ne)) (Finset.notMem_singleton.mp huz)
      have hres := caseB_segHamHead_iso ctx hB hQr
        (fun v hv => hTr_U v (List.mem_reverse.mp (hQr0 ▸ hv)))
        (by simpa only [hQr0, List.getLast_reverse] using hu_sh) huw
      simp only [hQr0, List.mem_reverse] at hres
      rcases hres with hwTr | hwX
      · by_cases hwz : w = z
        · exact Or.inr (Or.inl hwz)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwTr, Finset.notMem_singleton.mpr hwz⟩)
      · exact Or.inr (Or.inr hwX)
    refine kill_cut_from_three_excl ctx hP (iA := r₀) (iNC := ⟨0, by omega⟩) (iEx := ⟨q, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega) hr2 (List.head_mem hTr_ne)
      hA_ne (fun u hu => List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (by simp [A, z]) hA_closed hnc0 ?_
    intro i hi2 hir hi0 hiq
    by_contra hni
    have hi1 : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h); omega
    have hiq' : i.1 ≠ q := fun h => hiq (Fin.ext h)
    exact hir (hNC_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hiq', hi2, hni⟩))

end CaseBProof

/-- **Main Case B Elimination Theorem (`b2_exists_caseA`)**: Every Subcase B2 instance `ctx`
admits a Case A witness: a valid path `P` whose front segment `T₀` lies in `U` and whose head
`T₀.head` is adjacent to some vertex `w ∈ U \ T₀`. -/
theorem b2_exists_caseA
    {α : Type*} [Fintype α] [DecidableEq α] (ctx : B2Setup α) :
    ∃ (P : List α) (hP : ctx.IsValidPath P),
      (∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U) ∧
      ∃ w ∈ ctx.U,
        w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∧
        ctx.G.Adj
          (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
            (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w := by
  by_contra h
  push Not at h
  exact caseB_false ctx h

end WOW199
