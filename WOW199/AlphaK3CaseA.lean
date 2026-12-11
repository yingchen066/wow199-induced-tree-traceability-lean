/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.AlphaK3CaseACore

/-!
# Subcase B2, Case A Final Elimination — Steps 6–8 (`WOW199.AlphaK3CaseA`)

Continuation of `WOW199.AlphaK3CaseACore` completing the 8-step acyclic elimination of Case A
(**Theorem B2.7 (`b2_not_caseA`)**) for all `k ≥ 4`:

- **Section 6 (Step 7)**: `ADJ-MERGE-GLOBAL-MISS` and full `Z-HEAD-MISS` path kills.
- **Section 7 (Step 6)**: `EXACT-CROSS-BLOCK-EDGES` (eliminating all far Type-TH merges and
  classifying all 6 cross-block edge pair types as Adjacent TH or Type Z1/Z2).
- **Section 8 (Step 8)**: `Z-ONLY` kill, final checkmate across `s ≤ k`, `j = k`, and
  `1 ≤ j ≤ k - 1`, and `b2_not_caseA`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 6: Step 7 Core Path Kills (`ADJ-MERGE-GLOBAL-MISS` & Full `Z-HEAD-MISS`) -/

section Step7Paths

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace CaseAData

variable {ctx : B2Setup α}

/-- Segment sub-chain `H - x[lo] - T[lo+1] - ... - x[k-1] - Hk` for `lo < k`, replacing `T[lo]` by `H`
and `T[k]` by `Hk` (with `x_{k-1} ~ Hk.head`). -/
private def HtoTk (d : CaseAData ctx) (H : List α) (lo : ℕ) (Hk : List α) : List α :=
  if h : lo < ctx.k then H ++ d.x lo h :: d.rngToTk (lo + 1) Hk else Hk

private lemma HtoTk_ne (d : CaseAData ctx) {H Hk : List α} {lo : ℕ} (hH : H ≠ []) (hHk : Hk ≠ []) :
    d.HtoTk H lo Hk ≠ [] := by
  unfold HtoTk; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil hH _
  · exact hHk

private lemma HtoTk_head (d : CaseAData ctx) {H Hk : List α} {lo : ℕ} (hlo : lo < ctx.k)
    (hH : H ≠ []) (hHk : Hk ≠ []) :
    (d.HtoTk H lo Hk).head (d.HtoTk_ne hH hHk) = H.head hH := by
  simp only [HtoTk, hlo, ↓reduceDIte]
  exact List.head_append_of_ne_nil hH

private lemma HtoTk_last (d : CaseAData ctx) {H Hk : List α} {lo : ℕ}
    (hH : H ≠ []) (hHk : Hk ≠ []) :
    (d.HtoTk H lo Hk).getLast (d.HtoTk_ne hH hHk) = Hk.getLast hHk := by
  unfold HtoTk; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (d.rngToTk_ne hHk), d.rngToTk_last hHk]
  · rfl

private lemma HtoTk_chain (d : CaseAData ctx) {H Hk : List α} {lo : ℕ} (hlo : lo < ctx.k)
    (hH : H ≠ []) (hHch : H.IsChain ctx.G.Adj) (hHl : H.getLast hH = d.b lo (by omega))
    (hHk : Hk ≠ []) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHk)) :
    (d.HtoTk H lo Hk).IsChain ctx.G.Adj := by
  simp only [HtoTk, hlo, ↓reduceDIte]
  refine chain_app_cons hHch (d.rngToTk_chain hHk hHkch hHx) hH (d.rngToTk_ne hHk) ?_ ?_
  · rw [hHl]; exact d.adj_b_x lo hlo
  · by_cases hlt : lo + 1 < ctx.k
    · rw [d.rngToTk_head hlt hHk]; exact d.adj_x_a lo hlo
    · have hPeq : d.rngToTk (lo + 1) Hk = Hk := by simp only [rngToTk, hlt, ↓reduceDIte]
      have hxeq : d.x lo hlo = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold x; congr 1; omega
      simp only [hPeq, hxeq]; exact hHx

private lemma HtoTk_len (d : CaseAData ctx) {H Hk : List α} {lo : ℕ} (hlo : lo < ctx.k)
    (hHlen : H.length = (d.T lo (by omega)).length)
    (hHklen : Hk.length = (d.T ctx.k le_rfl).length) :
    (d.HtoTk H lo Hk).length = segSumLen d.Ts lo ctx.k + (ctx.k - lo) := by
  simp only [HtoTk, hlo, ↓reduceDIte]
  rw [List.length_append, List.length_cons, d.rngToTk_len (by omega) hHklen, hHlen,
    d.segSumLen_add_head hlo le_rfl]
  omega

private lemma mem_HtoTk_of_H (d : CaseAData ctx) {H Hk : List α} {lo : ℕ} (hlo : lo < ctx.k)
    {v : α} (hv : v ∈ H) : v ∈ d.HtoTk H lo Hk := by
  simp only [HtoTk, hlo, ↓reduceDIte]
  exact List.mem_append_left _ hv

private lemma mem_HtoTk_of_Hk (d : CaseAData ctx) {H Hk : List α} {lo : ℕ}
    {v : α} (hv : v ∈ Hk) : v ∈ d.HtoTk H lo Hk := by
  unfold HtoTk; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToTk_of_Hk hv))
  · exact hv

private lemma mem_HtoTk_of_T (d : CaseAData ctx) {H Hk : List α} {lo r : ℕ}
    (hlor : lo < r) (hrk : r < ctx.k) {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.HtoTk H lo Hk := by
  unfold HtoTk; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToTk_of_T (by omega) hrk hv))
  · omega

private lemma mem_HtoTk_of_x (d : CaseAData ctx) {H Hk : List α} {lo r : ℕ}
    (hlor : lo ≤ r) (hrk : r < ctx.k) :
    d.x r hrk ∈ d.HtoTk H lo Hk := by
  unfold HtoTk; split_ifs with h
  · by_cases heq : r = lo
    · have hxeq : d.x r hrk = d.x lo h := by unfold x; congr 1
      rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToTk_of_x (by omega) hrk))
  · omega

/-- Segment sub-chain `HR - x[j] - T[j+1] - ... - x[hi-1] - Hhi` for `j < hi ≤ k`, replacing `R_j`
by `HR` (`HR.getLast = b_j`) and `T[hi]` by `Hhi` (`x_{hi-1} ~ Hhi.head`). -/
private def HRtoSegAdj (d : CaseAData ctx) (HR : List α) (hi : ℕ) (Hhi : List α) : List α :=
  if h : d.j + 1 < hi ∧ hi ≤ ctx.k then
    HR ++ d.x d.j (by omega) :: (d.rng (d.j + 1) (hi - 1) ++ d.x (hi - 1) (by omega) :: Hhi)
  else if h' : d.j < ctx.k then HR ++ d.x d.j h' :: Hhi
  else Hhi

private lemma HRtoSegAdj_ne (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hHR : HR ≠ []) (hHhi : Hhi ≠ []) : d.HRtoSegAdj HR hi Hhi ≠ [] := by
  unfold HRtoSegAdj; split_ifs
  · exact List.append_ne_nil_of_left_ne_nil hHR _
  · exact List.append_ne_nil_of_left_ne_nil hHR _
  · exact hHhi

private lemma HRtoSegAdj_head (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hjhi : d.j < hi) (hhik : hi ≤ ctx.k) (hHR : HR ≠ []) (hHhi : Hhi ≠ []) :
    (d.HRtoSegAdj HR hi Hhi).head (d.HRtoSegAdj_ne hHR hHhi) = HR.head hHR := by
  unfold HRtoSegAdj; split_ifs
  · exact List.head_append_of_ne_nil hHR
  · exact List.head_append_of_ne_nil hHR
  · omega

private lemma HRtoSegAdj_last (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hHR : HR ≠ []) (hHhi : Hhi ≠ []) :
    (d.HRtoSegAdj HR hi Hhi).getLast (d.HRtoSegAdj_ne hHR hHhi) = Hhi.getLast hHhi := by
  unfold HRtoSegAdj; split_ifs
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.append_ne_nil_of_left_ne_nil (d.rng_ne (by omega) (by omega)) _),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHhi]
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHhi]
  · rfl

private lemma HRtoSegAdj_chain (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hjhi : d.j < hi) (hhik : hi ≤ ctx.k)
    (hHR : HR ≠ []) (hHRch : HR.IsChain ctx.G.Adj) (hHRl : HR.getLast hHR = d.b d.j d.hjk)
    (hHhi : Hhi ≠ []) (hHhich : Hhi.IsChain ctx.G.Adj)
    (hHx : ctx.G.Adj (d.x (hi - 1) (by omega)) (Hhi.head hHhi)) :
    (d.HRtoSegAdj HR hi Hhi).IsChain ctx.G.Adj := by
  unfold HRtoSegAdj; split_ifs with h h'
  · have h2 : (d.rng (d.j + 1) (hi - 1) ++ d.x (hi - 1) (by omega) :: Hhi).IsChain ctx.G.Adj :=
      chain_app_cons (d.rng_chain (by omega) (by omega)) hHhich
        (d.rng_ne (by omega) (by omega)) hHhi
        (by rw [d.rng_last (by omega) (by omega)]; exact d.adj_b_x (hi - 1) (by omega)) hHx
    refine chain_app_cons hHRch h2 hHR (List.append_ne_nil_of_left_ne_nil (d.rng_ne (by omega) (by omega)) _) ?_ ?_
    · rw [hHRl]; exact d.adj_b_x d.j (by omega)
    · rw [List.head_append_of_ne_nil (d.rng_ne (by omega) (by omega)), d.rng_head (by omega) (by omega)]
      exact d.adj_x_a d.j (by omega)
  · refine chain_app_cons hHRch hHhich hHR hHhi ?_ ?_
    · rw [hHRl]; exact d.adj_b_x d.j h'
    · have hxeq : d.x d.j h' = d.x (hi - 1) (by omega) := by unfold x; congr 1; omega
      rw [hxeq]; exact hHx
  · omega

private lemma HRtoSegAdj_len (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hjhi : d.j < hi) (hhik : hi ≤ ctx.k)
    (hHRlen : HR.length = d.Rj.length) (hHhilen : Hhi.length = (d.T hi hhik).length) :
    (d.HRtoSegAdj HR hi Hhi).length = d.Rj.length + segSumLen d.Ts (d.j + 1) hi + (hi - d.j) := by
  unfold HRtoSegAdj; split_ifs with h h'
  · rw [List.length_append, List.length_cons, List.length_append, List.length_cons,
      d.rng_len (by omega) (by omega), hHRlen, hHhilen, d.segSumLen_add_last h.1 hhik]
    omega
  · have heq : d.j + 1 = hi := by omega
    rw [List.length_append, List.length_cons, hHRlen, hHhilen, heq,
      segSumLen_singleton (by rw [d.Ts_len]; omega)]
    change d.Rj.length + ((d.T hi hhik).length + 1) = d.Rj.length + (d.T hi hhik).length + (hi - d.j)
    omega
  · omega

private lemma mem_HRtoSegAdj_of_HR (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    (hjhi : d.j < hi) (hhik : hi ≤ ctx.k) {v : α} (hv : v ∈ HR) :
    v ∈ d.HRtoSegAdj HR hi Hhi := by
  unfold HRtoSegAdj; split_ifs
  · exact List.mem_append_left _ hv
  · exact List.mem_append_left _ hv
  · omega

private lemma mem_HRtoSegAdj_of_Hhi (d : CaseAData ctx) {HR Hhi : List α} {hi : ℕ}
    {v : α} (hv : v ∈ Hhi) : v ∈ d.HRtoSegAdj HR hi Hhi := by
  unfold HRtoSegAdj; split_ifs
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hv)))
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  · exact hv

private lemma mem_HRtoSegAdj_of_T (d : CaseAData ctx) {HR Hhi : List α} {hi r : ℕ}
    (hjr : d.j < r) (hrhi : r < hi) (hhik : hi ≤ ctx.k) {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.HRtoSegAdj HR hi Hhi := by
  unfold HRtoSegAdj; split_ifs
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (d.mem_rng_of_T (by omega) (by omega) (by omega) (by omega) (by omega) hv)))
  · omega
  · omega

private lemma mem_HRtoSegAdj_of_x (d : CaseAData ctx) {HR Hhi : List α} {hi r : ℕ}
    (hjr : d.j ≤ r) (hrhi : r < hi) (hhik : hi ≤ ctx.k) :
    d.x r (by omega) ∈ d.HRtoSegAdj HR hi Hhi := by
  unfold HRtoSegAdj; split_ifs with h h'
  · by_cases hrj : r = d.j
    · have hxeq : d.x r (by omega) = d.x d.j (by omega) := by unfold x; congr 1
      rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
    · by_cases hrhi1 : r = hi - 1
      · have hxeq : d.x r (by omega) = d.x (hi - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (d.mem_rng_of_x (by omega) (by omega) (by omega) (by omega) (by omega))))
  · have hxeq : d.x r (by omega) = d.x d.j h' := by unfold x; congr 1; omega
    rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
  · omega

end CaseAData

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- Adjacent TH merge predicate at index `r < k`: `b_r` has a neighbor in `T_{r+1} \ {b_{r+1}}`
(or `L_j \ {u_j}` when `r + 1 = j`). -/
private def HasAdjTH (d : MinCaseAData ctx) (r : ℕ) (hrk : r < ctx.k) : Prop :=
  if _ : r + 1 = d.j then ∃ w ∈ d.Lj, w ≠ d.uj ∧ ctx.G.Adj (d.b r (by omega)) w
  else ∃ w ∈ d.T (r + 1) (by omega), w ≠ d.b (r + 1) (by omega) ∧ ctx.G.Adj (d.b r (by omega)) w

/-- Type Z1 edge predicate: `u_j` has a neighbor in `R_j \ {b_j}`. -/
private def HasZ1 (d : MinCaseAData ctx) : Prop :=
  ∃ w ∈ d.Rj, w ≠ d.b d.j d.hjk ∧ ctx.G.Adj d.uj w

/-- Type Z2 edge predicate: `a₀` has a neighbor in `R_j \ {b_j}`. -/
private def HasZ2 (d : MinCaseAData ctx) : Prop :=
  ∃ w ∈ d.Rj, w ≠ d.b d.j d.hjk ∧ ctx.G.Adj (d.a 0 (Nat.zero_le _)) w

/-- Extract a Ham path `H` of `T_{r+1}` ending at `b_{r+1}` with `b_r ~ H.head` from `HasAdjTH d r`. -/
private lemma HasAdjTH.exists_hamPath {d : MinCaseAData ctx} {r : ℕ} {hrk : r < ctx.k}
    (h : d.HasAdjTH r hrk) :
    ∃ (H : List α) (hHne : H ≠ []),
      H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ d.T (r + 1) (by omega)) ∧
      ctx.G.Adj (d.b r (by omega)) (H.head hHne) ∧ H.getLast hHne = d.b (r + 1) (by omega) := by
  unfold HasAdjTH at h; split_ifs at h with hrj
  · obtain ⟨w, hwL, hwuj, hbw⟩ := h
    have hcl : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.Lj_clique hx hy hxy
    obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hcl
      (List.mem_toFinset.mpr hwL) (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) hwuj
    let H := HL ++ d.z :: d.Rj
    have hHne : H ≠ [] := List.append_ne_nil_of_left_ne_nil hHLne _
    have hHnd : H.Nodup := by
      refine List.nodup_append.mpr ⟨hHLnd, List.nodup_cons.mpr ⟨d.z_not_mem_Rj, d.Rj_nodup⟩, ?_⟩
      intro x hx y hy hxy; subst hxy
      have hxL : x ∈ d.Lj := List.mem_toFinset.mp ((hHLmem x).mp hx)
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact d.z_not_mem_Lj hxL
      · exact d.Lj_disj_Rj hxL hyR
    have hHch : H.IsChain ctx.G.Adj := chain_app_cons hHLch d.Rj_chain hHLne d.hRj_ne
      (by rw [hHLl]; exact d.adj_uj_z) d.adj_z_zp
    have hHmem : ∀ v, v ∈ H ↔ v ∈ d.T (r + 1) (by omega) := fun v => by
      have hTeq : d.T (r + 1) (by omega) = d.Lj ++ d.z :: d.Rj := by
        have : d.T (r + 1) (by omega) = d.T d.j d.hjk := by unfold CaseAData.T; congr 1
        rw [this]; exact d.Tj_split
      rw [hTeq]; simp only [H, List.mem_append, List.mem_cons, hHLmem, List.mem_toFinset]
    refine ⟨H, hHne, hHnd, hHch, hHmem, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hHLne, hHLh]; exact hbw
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRj_ne, d.Rj_last]
      unfold CaseAData.b CaseAData.T; congr 2; exact hrj.symm
  · obtain ⟨w, hwT, hwb, hbw⟩ := h
    have hcl : ∀ x ∈ (d.T (r + 1) (by omega)).toFinset, ∀ y ∈ (d.T (r + 1) (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.T_clique_ne_j (by omega) hrj hx hy hxy
    obtain ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := clique_chain_between_bj hcl
      (List.mem_toFinset.mpr hwT) (List.mem_toFinset.mpr (List.getLast_mem _)) hwb
    exact ⟨H, hHne, hHnd, hHch, fun v => by rw [hHmem v, List.mem_toFinset], by rw [hHh]; exact hbw, hHl⟩

/-- Extract a Ham path `HR` of `R_j` ending at `b_j` with `u_j ~ HR.head` from `HasZ1 d`. -/
private lemma HasZ1.exists_HR {d : MinCaseAData ctx} (h : d.HasZ1) :
    ∃ (HR : List α) (hHRne : HR ≠ []),
      HR.Nodup ∧ HR.IsChain ctx.G.Adj ∧ (∀ v, v ∈ HR ↔ v ∈ d.Rj) ∧
      ctx.G.Adj d.uj (HR.head hHRne) ∧ HR.getLast hHRne = d.b d.j d.hjk := by
  obtain ⟨w, hwR, hwb, hujw⟩ := h
  have hcl : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Rj_clique hx hy hxy
  obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hcl
    (List.mem_toFinset.mpr hwR) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
  exact ⟨HR, hHRne, hHRnd, hHRch, fun v => by rw [hHRmem v, List.mem_toFinset],
    by rw [hHRh]; exact hujw, hHRl.trans d.Rj_last⟩

/-- Extract a Ham path `HR` of `R_j` ending at `b_j` with `a₀ ~ HR.head` from `HasZ2 d`. -/
private lemma HasZ2.exists_HR {d : MinCaseAData ctx} (h : d.HasZ2) :
    ∃ (HR : List α) (hHRne : HR ≠ []),
      HR.Nodup ∧ HR.IsChain ctx.G.Adj ∧ (∀ v, v ∈ HR ↔ v ∈ d.Rj) ∧
      ctx.G.Adj (d.a 0 (Nat.zero_le _)) (HR.head hHRne) ∧ HR.getLast hHRne = d.b d.j d.hjk := by
  obtain ⟨w, hwR, hwb, ha0w⟩ := h
  have hcl : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Rj_clique hx hy hxy
  obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hcl
    (List.mem_toFinset.mpr hwR) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
  exact ⟨HR, hHRne, hHRnd, hHRch, fun v => by rw [hHRmem v, List.mem_toFinset],
    by rw [hHRh]; exact ha0w, hHRl.trans d.Rj_last⟩

/-- **`ADJ-MERGE-GLOBAL-MISS` on `T_k` ends (`r + 2 ≤ k`)**: For any `Hk` on `T_k` with `x_{k-1} ~ Hk.head`,
`Hk.getLast ≁ x_r`! -/
private lemma adjTH_miss_Tk_end (d : MinCaseAData ctx) {r : ℕ} (hrk2 : r + 2 ≤ ctx.k)
    (hadjTH : d.HasAdjTH r (by omega))
    {Hk : List α} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne)) :
    ¬ ctx.G.Adj (Hk.getLast hHkne) (d.x r (by omega)) := by
  intro hadj
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hbH, hHlast⟩ := hadjTH.exists_hamPath
  have hHlen : H.length = (d.T (r + 1) (by omega)).length :=
    length_eq_of_nodup_mem_iff hHnd (d.T_nodup (r + 1) (by omega)) hHmem
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  let P1 := d.rng 0 r
  let P2 := d.HtoTk H (r + 1) Hk
  let Q := P1 ++ P2 ++ [d.x r (by omega), ctx.r₀]
  have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have hP2ne : P2 ≠ [] := d.HtoTk_ne hHne hHkne
  have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
    chain_app (d.rng_chain (Nat.zero_le _) (by omega))
      (d.HtoTk_chain (by omega) hHne hHch hHlast hHkne hHkch hHx) hP1ne hP2ne
      (by rw [d.rng_last (Nat.zero_le _) (by omega), d.HtoTk_head (by omega) hHne hHkne]; exact hbH)
  have hQch : Q.IsChain ctx.G.Adj :=
    chain_app h12 (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x r (by omega)).symm, List.isChain_singleton _⟩)
      (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _)
      (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoTk_last hHne hHkne, List.head_cons]; exact hadj)
  have hQlen : Q.length ≤ Fintype.card α := by
    have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r) (hi := ctx.k)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hlen1 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
    have hlen2 := d.HtoTk_len (lo := r + 1) (by omega) hHlen hHklen
    simp only [Q, P1, P2, List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
    omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    have hTmem : ∀ (m : ℕ) (hmk : m ≤ ctx.k), v ∈ d.T m hmk → v ∈ Q := by
      intro m hmk hvT
      refine List.mem_append_left _ ?_
      by_cases hmr : m ≤ r
      · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hmr hvT)
      · by_cases hmr1 : m = r + 1
        · subst hmr1; exact List.mem_append_right _ (d.mem_HtoTk_of_H (by omega) ((hHmem _).mpr hvT))
        · by_cases hmkeq : m = ctx.k
          · subst hmkeq; exact List.mem_append_right _ (d.mem_HtoTk_of_Hk ((hHkmem _).mpr hvT))
          · exact List.mem_append_right _ (d.mem_HtoTk_of_T (by omega) (by omega) hvT)
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, _, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
    · exact hTmem m hmk hvT
    · by_cases hmr : m = r
      · have hxeq : d.x m hmk = d.x r (by omega) := by unfold CaseAData.x; congr 1
        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
      · refine List.mem_append_left _ ?_
        by_cases hlt : m < r
        · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hlt)
        · exact List.mem_append_right _ (d.mem_HtoTk_of_x (by omega) hmk)
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **`ADJ-MERGE-GLOBAL-MISS` on `R_k` ends (`j = k`, ALL `0 ≤ r < k`)**: For any `HR` on `R_k`
with `z ~ HR.head`, `HR.getLast ≁ x_r`! -/
private lemma adjTH_miss_Rk_end (d : MinCaseAData ctx) (hjk_eq : d.j = ctx.k)
    {r : ℕ} (hrk : r < ctx.k) (hadjTH : d.HasAdjTH r hrk)
    {HR : List α} (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hzH : ctx.G.Adj d.z (HR.head hHRne)) :
    ¬ ctx.G.Adj (HR.getLast hHRne) (d.x r hrk) := by
  by_cases hrk2 : r + 2 ≤ ctx.k
  · let Hk := d.Lj ++ d.z :: HR
    have hHkne : Hk ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLj_ne _
    have hHknd : Hk.Nodup := by
      refine List.nodup_append.mpr ⟨d.Lj_nodup, List.nodup_cons.mpr ⟨fun hz => d.z_not_mem_Rj ((hHRmem _).mp hz), hHRnd⟩, ?_⟩
      intro u hu v hv huv; subst huv
      rcases List.mem_cons.mp hv with rfl | hvR
      · exact d.z_not_mem_Lj hu
      · exact d.Lj_disj_Rj hu ((hHRmem _).mp hvR)
    have hHkch : Hk.IsChain ctx.G.Adj := chain_app_cons d.Lj_chain hHRch d.hLj_ne hHRne d.adj_uj_z hzH
    have hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl := fun v => by
      have hTk : d.T ctx.k le_rfl = d.Lj ++ d.z :: d.Rj := by
        have heq : d.T ctx.k le_rfl = d.T d.j d.hjk := by unfold CaseAData.T; congr 1; omega
        rw [heq]; exact d.Tj_split
      rw [hTk]; simp only [Hk, List.mem_append, List.mem_cons, hHRmem]
    have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne) := by
      have hh : Hk.head hHkne = d.a ctx.k le_rfl := by
        rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]; unfold CaseAData.a CaseAData.T; congr 2
      rw [hh]
      have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
      have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
        unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
      rwa [heq] at hxa
    have hHkl : Hk.getLast hHkne = HR.getLast hHRne := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHRne]
    simpa only [hHkl] using d.adjTH_miss_Tk_end hrk2 hadjTH hHkne hHknd hHkch hHkmem hHx
  · -- `r = k - 1`, `r + 1 = k = j`: `rng 0 (k-1) ++ HL ++ z :: (HR ++ [x_{k-1}, r₀])`
    intro hadj
    have hr_eq : r = ctx.k - 1 := by omega
    unfold HasAdjTH at hadjTH; split_ifs at hadjTH with hrj
    · obtain ⟨w, hwL, hwuj, hbw⟩ := hadjTH
      have hcl : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.Lj_clique hx hy hxy
      obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr hwL) (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) hwuj
      have hHLlen : HL.length = d.Lj.length :=
        length_eq_of_nodup_mem_iff hHLnd d.Lj_nodup (fun v => by rw [hHLmem v, List.mem_toFinset])
      have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
      have htot := d.total_split_j; have h5 := ctx.card_ge_five
      have hjk_not_lt : ¬ d.j < ctx.k := by omega
      simp only [hjk_not_lt, ↓reduceIte] at htot
      rw [hjk_eq] at htot
      let P1 := d.rng 0 r
      let Q := P1 ++ HL ++ d.z :: (HR ++ [d.x r hrk, ctx.r₀])
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have h12 : (P1 ++ HL).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (Nat.zero_le _) (by omega)) hHLch hP1ne hHLne
          (by rw [d.rng_last (Nat.zero_le _) (by omega), hHLh]; exact hbw)
      have h3 : (HR ++ [d.x r hrk, ctx.r₀]).IsChain ctx.G.Adj :=
        chain_app hHRch (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x r hrk).symm, List.isChain_singleton _⟩)
          hHRne (List.cons_ne_nil _ _) (by rw [List.head_cons]; exact hadj)
      have hQch : Q.IsChain ctx.G.Adj :=
        chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _)
          (List.append_ne_nil_of_left_ne_nil hHRne _)
          (by rw [List.getLast_append_of_ne_nil _ hHLne, hHLl]; exact d.adj_uj_z)
          (by rw [List.head_append_of_ne_nil hHRne]; exact hzH)
      have hQlen : Q.length ≤ Fintype.card α := by
        have hlen1 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
        simp only [Q, P1, List.length_append, List.length_cons, List.length_nil, hlen1, hHLlen, hHRlen]
        rw [hr_eq]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_append_right _ ((hHLmem _).mpr (List.mem_toFinset.mpr hvL)))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((hHRmem _).mpr hvR)))
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT))
        · by_cases hmr : m = r
          · have hxeq : d.x m hmk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega)))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · omega

/-- **`ADJ-MERGE-GLOBAL-MISS` on `T₀` (`1 ≤ r < k`)**: EVERY `u ∈ T₀` misses `x_r`! -/
private lemma adjTH_miss_T0 (d : MinCaseAData ctx) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < ctx.k)
    (hadjTH : d.HasAdjTH r hrk) {u : α} (hu : u ∈ d.T 0 (Nat.zero_le _)) :
    ¬ ctx.G.Adj u (d.x r hrk) := by
  intro hadj
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hbH, hHlast⟩ := hadjTH.exists_hamPath
  have hHlen : H.length = (d.T (r + 1) (by omega)).length :=
    length_eq_of_nodup_mem_iff hHnd (d.T_nodup (r + 1) (by omega)) hHmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r) (hi := ctx.k)
    (Nat.zero_le _) hrk (by rw [d.Ts_len]; omega)
  by_cases hub : u = d.b 0 (Nat.zero_le _)
  · -- `u = b₀`: `T 0 ++ [x_r, r₀, x_0] ++ (rng 1 r ++ HtoSeg H (r+1) k)`
    subst hub
    let P1 := d.rng 1 r
    let P2 := d.HtoSeg H (r + 1) ctx.k
    let Q := d.T 0 (Nat.zero_le _) ++ d.x r hrk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P1 ++ P2)
    have hP1ne : P1 ≠ [] := d.rng_ne hr1 (by omega)
    have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHne
    have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain hr1 (by omega)) (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP1ne hP2ne
        (by rw [d.rng_last hr1 (by omega), d.HtoSeg_head hHne]; exact hbH)
    have hQch : Q.IsChain ctx.G.Adj := by
      refine chain_app_cons (d.T_chain 0 (Nat.zero_le _)) ?_ (d.T_ne 0 (Nat.zero_le _)) (List.cons_ne_nil _ _) hadj (d.r0_adj_x r hrk).symm
      exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
          (by rw [List.head_append_of_ne_nil hP1ne, d.rng_head hr1 (by omega)]; exact d.adj_x_a 0 (by have := ctx.hk4; omega)) h12⟩
    have hQlen : Q.length ≤ Fintype.card α := by
      have h0r := d.segSumLen_add_head (lo := 0) (hi := r) (by omega) (by omega)
      simp only [Nat.zero_add] at h0r
      have hlen1 := d.rng_len (lo := 1) (hi := r) hr1 (by omega)
      have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
      simp only [Q, P1, P2, List.length_append, List.length_cons, hlen1, hlen2]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (m : ℕ) (hmk : m ≤ ctx.k), v ∈ d.T m hmk → v ∈ Q := by
        intro m hmk hvT
        by_cases hm0 : m = 0
        · subst hm0; exact List.mem_append_left _ hvT
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
          by_cases hmr : m ≤ r
          · exact List.mem_append_left _ (d.mem_rng_of_T hr1 (by omega) hmk (by omega) hmr hvT)
          · by_cases hmr1 : m = r + 1
            · subst hmr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
            · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) hmk le_rfl hvT)
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, _, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem m hmk hvT
      · by_cases hm0 : m = 0
        · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · by_cases hmr : m = r
          · have hxeq : d.x m hmk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases hlt : m < r
            · exact List.mem_append_left _ (d.mem_rng_of_x hr1 (by omega) hmk (by omega) hlt)
            · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hmk le_rfl)
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `u ≠ b₀`: `[r₀, x_r] ++ HtoSeg H0 0 r ++ HtoSeg H (r+1) k`
    have hcl : ∀ x ∈ (d.T 0 (Nat.zero_le _)).toFinset, ∀ y ∈ (d.T 0 (Nat.zero_le _)).toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.T0_clique hx hy hxy
    obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl
      (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
    have hH0len : H0.length = (d.T 0 (Nat.zero_le _)).length :=
      length_eq_of_nodup_mem_iff hH0nd (d.T_nodup 0 (Nat.zero_le _)) (fun v => by rw [hH0mem v, List.mem_toFinset])
    let P1 := d.HtoSeg H0 0 r
    let P2 := d.HtoSeg H (r + 1) ctx.k
    let Q := ctx.r₀ :: d.x r hrk :: (P1 ++ P2)
    have hP1ne : P1 ≠ [] := d.HtoSeg_ne hH0ne
    have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHne
    have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
      chain_app (d.HtoSeg_chain (Nat.zero_le _) (by omega) hH0ne hH0ch hH0l)
        (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP1ne hP2ne
        (by rw [d.HtoSeg_last (Nat.zero_le _) (by omega) hH0ne hH0l, d.HtoSeg_head hHne]; exact hbH)
    have hQch : Q.IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
          (by rw [List.head_append_of_ne_nil hP1ne, d.HtoSeg_head hH0ne, hH0h]; exact hadj.symm) h12⟩
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.HtoSeg_len (H := H0) (lo := 0) (hi := r) (Nat.zero_le _) (by omega) hH0len
      have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
      simp only [Q, P1, P2, List.length_append, List.length_cons, hlen1, hlen2]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (m : ℕ) (hmk : m ≤ ctx.k), v ∈ d.T m hmk → v ∈ Q := by
        intro m hmk hvT
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hm0 : m = 0
        · subst hm0; exact List.mem_append_left _ (d.mem_HtoSeg_of_H ((hH0mem _).mpr (List.mem_toFinset.mpr hvT)))
        · by_cases hmr : m ≤ r
          · exact List.mem_append_left _ (d.mem_HtoSeg_of_T (by omega) hmr (by omega) hvT)
          · by_cases hmr1 : m = r + 1
            · subst hmr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
            · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) hmk le_rfl hvT)
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, _, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_cons_self
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem m hmk hvT
      · by_cases hmr : m = r
        · have hxeq : d.x m hmk = d.x r hrk := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          by_cases hlt : m < r
          · exact List.mem_append_left _ (d.mem_HtoSeg_of_x (Nat.zero_le _) hlt (by omega))
          · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hmk le_rfl)
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **`ADJ-MERGE-GLOBAL-MISS` on `T_m` (`1 ≤ m < k`, `m ≠ r, r + 1, j`)**: EVERY `u ∈ T_m` misses `x_r`! -/
private lemma adjTH_miss_Tm (d : MinCaseAData ctx) {r m : ℕ} (hrk : r < ctx.k)
    (hadjTH : d.HasAdjTH r hrk) (hm1 : 1 ≤ m) (hmk : m < ctx.k)
    (hmr : m ≠ r) (hmr1 : m ≠ r + 1) (hmj : m ≠ d.j)
    {u : α} (hu : u ∈ d.T m (by omega)) :
    ¬ ctx.G.Adj u (d.x r hrk) := by
  intro hadj
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hbH, hHlast⟩ := hadjTH.exists_hamPath
  have hHlen : H.length = (d.T (r + 1) (by omega)).length :=
    length_eq_of_nodup_mem_iff hHnd (d.T_nodup (r + 1) (by omega)) hHmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  have hsp_rk := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r) (hi := ctx.k)
    (Nat.zero_le _) hrk (by rw [d.Ts_len]; omega)
  by_cases hlt : m < r
  · by_cases hub : u = d.b m (by omega)
    · -- `m < r`, `u = b_m`: `rng 0 m ++ [x_r, r₀, x_m] ++ (rng (m+1) r ++ HtoSeg H (r+1) k)`
      subst hub
      let P1 := d.rng 0 m
      let P2 := d.rng (m + 1) r
      let P3 := d.HtoSeg H (r + 1) ctx.k
      let Q := P1 ++ d.x r hrk :: ctx.r₀ :: d.x m hmk :: (P2 ++ P3)
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.rng_ne (by omega) (by omega)
      have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHne
      have h23 : (P2 ++ P3).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (by omega) (by omega)) (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP2ne hP3ne
          (by rw [d.rng_last (by omega) (by omega), d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _)
          (by rw [d.rng_last (Nat.zero_le _) (by omega)]; exact hadj) (d.r0_adj_x r hrk).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x m hmk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.head_append_of_ne_nil hP2ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a m hmk) h23⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m) (hi := r) (Nat.zero_le _) hlt (by rw [d.Ts_len]; omega)
        have hlen1 := d.rng_len (lo := 0) (hi := m) (Nat.zero_le _) (by omega)
        have hlen2 := d.rng_len (lo := m + 1) (hi := r) (by omega) (by omega)
        have hlen3 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases htm : t ≤ m
          · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) htm hvT)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases htr : t ≤ r
            · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) htk (by omega) htr hvT)
            · by_cases htr1 : t = r + 1
              · subst htr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
              · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT)
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htm : t = m
          · have hxeq : d.x t htk = d.x m hmk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · by_cases htr : t = r
            · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltm : t < m
              · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltm)
              · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
                by_cases hltr : t < r
                · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) htk (by omega) hltr)
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl)
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `m < r`, `u ≠ b_m`: `rng 0 (m-1) ++ [x_{m-1}, r₀, x_r] ++ (HtoSeg Hm m r ++ HtoSeg H (r+1) k)`
      have hcl : ∀ x ∈ (d.T m (by omega)).toFinset, ∀ y ∈ (d.T m (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j (by omega) hmj hx hy hxy
      obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh, hHml⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
      have hHmlen : Hm.length = (d.T m (by omega)).length :=
        length_eq_of_nodup_mem_iff hHmnd (d.T_nodup m (by omega)) (fun v => by rw [hHmmem v, List.mem_toFinset])
      let P1 := d.rng 0 (m - 1)
      let P2 := d.HtoSeg Hm m r
      let P3 := d.HtoSeg H (r + 1) ctx.k
      let Q := P1 ++ d.x (m - 1) (by omega) :: ctx.r₀ :: d.x r hrk :: (P2 ++ P3)
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHmne
      have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHne
      have h23 : (P2 ++ P3).IsChain ctx.G.Adj :=
        chain_app (d.HtoSeg_chain (by omega) (by omega) hHmne hHmch hHml)
          (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP2ne hP3ne
          (by rw [d.HtoSeg_last (by omega) (by omega) hHmne hHml, d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _)
          (by rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (m - 1) (by omega))
          (d.r0_adj_x (m - 1) (by omega)).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.head_append_of_ne_nil hP2ne, d.HtoSeg_head hHmne, hHmh]; exact hadj.symm) h23⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m - 1) (hi := r) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : m - 1 + 1 = m := by omega
        rw [hstep] at hsp1
        have hlen1 := d.rng_len (lo := 0) (hi := m - 1) (Nat.zero_le _) (by omega)
        have hlen2 := d.HtoSeg_len (H := Hm) (lo := m) (hi := r) (by omega) (by omega) hHmlen
        have hlen3 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases hltm : t < m
          · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases htm : t = m
            · subst htm; exact List.mem_append_left _ (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT)))
            · by_cases htr : t ≤ r
              · exact List.mem_append_left _ (d.mem_HtoSeg_of_T (by omega) htr (by omega) hvT)
              · by_cases htr1 : t = r + 1
                · subst htr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT)
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htm1 : t = m - 1
          · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
          · by_cases htr : t = r
            · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · by_cases hlt1 : t < m - 1
              · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hlt1)
              · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
                by_cases hltr : t < r
                · exact List.mem_append_left _ (d.mem_HtoSeg_of_x (by omega) hltr (by omega))
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl)
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · have hgt : r + 1 < m := by omega
    by_cases hub : u = d.b m (by omega)
    · -- `r + 1 < m`, `u = b_m`: `rng 0 r ++ HtoSeg H (r+1) m ++ [x_r, r₀, x_m] ++ rng (m+1) k`
      subst hub
      let P1 := d.rng 0 r
      let P2 := d.HtoSeg H (r + 1) m
      let P3 := d.rng (m + 1) ctx.k
      let Q := P1 ++ P2 ++ d.x r hrk :: ctx.r₀ :: d.x m hmk :: P3
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHne
      have hP3ne : P3 ≠ [] := d.rng_ne (by omega) le_rfl
      have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (Nat.zero_le _) (by omega))
          (d.HtoSeg_chain (by omega) (by omega) hHne hHch hHlast) hP1ne hP2ne
          (by rw [d.rng_last (Nat.zero_le _) (by omega), d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _)
          (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoSeg_last (by omega) (by omega) hHne hHlast]; exact hadj)
          (d.r0_adj_x r hrk).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x m hmk,
          isChain_cons_of_head hP3ne (by rw [d.rng_head (by omega) le_rfl]; exact d.adj_x_a m hmk)
            (d.rng_chain (by omega) le_rfl)⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp2 := segSumLen_split (Ts := d.Ts) (lo := r + 1) (m := m) (hi := ctx.k) (by omega) hmk (by rw [d.Ts_len]; omega)
        have hlen1 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
        have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := m) (by omega) (by omega) hHlen
        have hlen3 := d.rng_len (lo := m + 1) (hi := ctx.k) (by omega) le_rfl
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases htr : t ≤ r
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) htr hvT))
          · by_cases htr1 : t = r + 1
            · subst htr1; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT)))
            · by_cases htm : t ≤ m
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) htm (by omega) hvT))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (d.mem_rng_of_T (by omega) le_rfl htk (by omega) htk hvT))))
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htr : t = r
          · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
          · by_cases htm : t = m
            · have hxeq : d.x t htk = d.x m hmk := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · by_cases hltr : t < r
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltr))
              · by_cases hltm : t < m
                · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hltm (by omega)))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_rng_of_x (by omega) le_rfl htk (by omega) htk))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `r + 1 < m`, `u ≠ b_m`: `rng 0 r ++ HtoSeg H (r+1) (m-1) ++ [x_{m-1}, r₀, x_r] ++ HtoSeg Hm m k`
      have hcl : ∀ x ∈ (d.T m (by omega)).toFinset, ∀ y ∈ (d.T m (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j (by omega) hmj hx hy hxy
      obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh, hHml⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
      have hHmlen : Hm.length = (d.T m (by omega)).length :=
        length_eq_of_nodup_mem_iff hHmnd (d.T_nodup m (by omega)) (fun v => by rw [hHmmem v, List.mem_toFinset])
      let P1 := d.rng 0 r
      let P2 := d.HtoSeg H (r + 1) (m - 1)
      let P3 := d.HtoSeg Hm m ctx.k
      let Q := P1 ++ P2 ++ d.x (m - 1) (by omega) :: ctx.r₀ :: d.x r hrk :: P3
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHne
      have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHmne
      have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (Nat.zero_le _) (by omega))
          (d.HtoSeg_chain (by omega) (by omega) hHne hHch hHlast) hP1ne hP2ne
          (by rw [d.rng_last (Nat.zero_le _) (by omega), d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _)
          (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoSeg_last (by omega) (by omega) hHne hHlast]; exact d.adj_b_x (m - 1) (by omega))
          (d.r0_adj_x (m - 1) (by omega)).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head hP3ne (by rw [d.HtoSeg_head hHmne, hHmh]; exact hadj.symm)
            (d.HtoSeg_chain (by omega) le_rfl hHmne hHmch hHml)⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp2 := segSumLen_split (Ts := d.Ts) (lo := r + 1) (m := m - 1) (hi := ctx.k) (by omega) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : m - 1 + 1 = m := by omega
        rw [hstep] at hsp2
        have hlen1 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
        have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := m - 1) (by omega) (by omega) hHlen
        have hlen3 := d.HtoSeg_len (H := Hm) (lo := m) (hi := ctx.k) (by omega) le_rfl hHmlen
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases htr : t ≤ r
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) htr hvT))
          · by_cases htr1 : t = r + 1
            · subst htr1; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT)))
            · by_cases hltm : t < m
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
              · by_cases htm : t = m
                · subst htm
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT))))))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT))))
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htr : t = r
          · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · by_cases htm1 : t = m - 1
            · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltr : t < r
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltr))
              · by_cases hltm1 : t < m - 1
                · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hltm1 (by omega)))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_x (by omega) htk le_rfl))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **`ADJ-MERGE-GLOBAL-MISS` on `L_j` (`r + 1 ≠ j`)**: EVERY `u ∈ L_j` misses `x_r`! -/
private lemma adjTH_miss_Lj (d : MinCaseAData ctx) {r : ℕ} (hrk : r < ctx.k)
    (hrj : r + 1 ≠ d.j) (hadjTH : d.HasAdjTH r hrk) {u : α} (hu : u ∈ d.Lj) :
    ¬ ctx.G.Adj u (d.x r hrk) := by
  intro hadj
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hbH, hHlast⟩ := hadjTH.exists_hamPath
  have hHlen : H.length = (d.T (r + 1) (by omega)).length :=
    length_eq_of_nodup_mem_iff hHnd (d.T_nodup (r + 1) (by omega)) hHmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five; have hj1 := d.hj1; have hjk := d.hjk
  have hsp_rk := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r) (hi := ctx.k)
    (Nat.zero_le _) hrk (by rw [d.Ts_len]; omega)
  by_cases huuj : u = d.uj
  · subst huuj
    have htotj := d.total_split_j
    by_cases hlt : r + 1 < d.j
    · -- `r + 1 < j`, `u = u_j`:
      -- `[r₀, x_r] ++ Lj.rev ++ x_{j-1} :: ((HtoSeg H (r+1) (j-1)).rev ++ (rng 0 r).rev ++ z :: RtoRng k)`
      let P1 := d.Lj.reverse
      let P2 := (d.HtoSeg H (r + 1) (d.j - 1)).reverse
      let P3 := (d.rng 0 r).reverse
      let P4 := d.RtoRng ctx.k
      let Q := ctx.r₀ :: d.x r hrk :: (P1 ++ d.x (d.j - 1) (by omega) :: (P2 ++ P3 ++ d.z :: P4))
      have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHne)
      have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
      have hP4ne : P4 ≠ [] := d.HtoRng_ne d.hRj_ne
      have h23 : (P2 ++ P3).IsChain ctx.G.Adj :=
        chain_app (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHne hHch hHlast))
          (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) hP2ne hP3ne
          (by rw [List.getLast_reverse, d.HtoSeg_head hHne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]; exact hbH.symm)
      have h234 : (P2 ++ P3 ++ d.z :: P4).IsChain ctx.G.Adj :=
        chain_app_cons h23 (d.HtoRng_chain hjk le_rfl d.hRj_ne d.Rj_chain d.Rj_last)
          (List.append_ne_nil_of_left_ne_nil hP2ne _) hP4ne
          (by rw [List.getLast_append_of_ne_nil _ hP3ne, List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
          (by rw [d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp)
      have h1234 : (P1 ++ d.x (d.j - 1) (by omega) :: (P2 ++ P3 ++ d.z :: P4)).IsChain ctx.G.Adj := by
        refine chain_app_cons (isChain_reverse_of d.Lj_chain) h234 hP1ne
          (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _) _) ?_ ?_
        · rw [List.getLast_reverse, d.Lj_head]
          have hxa := d.adj_x_a (d.j - 1) (by omega)
          have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [heq] at hxa; exact hxa.symm
        · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _),
            List.head_append_of_ne_nil hP2ne, List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHne hHlast]
          exact (d.adj_b_x (d.j - 1) (by omega)).symm
      have hQch : Q.IsChain ctx.G.Adj :=
        List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
            (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse]; exact hadj.symm) h1234⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r) (hi := d.j - 1)
          (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
        have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := d.j - 1) (by omega) (by omega) hHlen
        have hlen3 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
        have hlen4 := d.HtoRng_len (HR := d.Rj) (hi := ctx.k) hjk le_rfl
        simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse, hlen2, hlen3, hlen4]
        split_ifs at htotj ⊢ <;> omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr hvL)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_HR hvR))))))
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
          by_cases htr : t ≤ r
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) htr hvT)))
          · by_cases htr1 : t = r + 1
            · subst htr1; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))))
            · by_cases hltj : t < d.j
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT)))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_T (by omega) htk le_rfl hvT))
        · by_cases htr : t = r
          · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · by_cases htj1 : t = d.j - 1
            · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
              by_cases hltr : t < r
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltr)))
              · by_cases hltj1 : t < d.j - 1
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (by omega) hltj1 (by omega))))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_x (by omega) htk le_rfl))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `j ≤ r`, `u = u_j`:
      -- `[r₀, x_r] ++ Lj.rev ++ x_{j-1} :: ((rng 0 (j-1)).rev ++ z :: (RtoRng r ++ HtoSeg H (r+1) k))`
      have hjr : d.j ≤ r := by omega
      have hjk_lt : d.j < ctx.k := by omega
      let P1 := d.Lj.reverse
      let P2 := (d.rng 0 (d.j - 1)).reverse
      let P3 := d.RtoRng r
      let P4 := d.HtoSeg H (r + 1) ctx.k
      let Q := ctx.r₀ :: d.x r hrk :: (P1 ++ d.x (d.j - 1) (by omega) :: (P2 ++ d.z :: (P3 ++ P4)))
      have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
      have hP3ne : P3 ≠ [] := d.HtoRng_ne d.hRj_ne
      have hP4ne : P4 ≠ [] := d.HtoSeg_ne hHne
      have h34 : (P3 ++ P4).IsChain ctx.G.Adj :=
        chain_app (d.HtoRng_chain hjr (by omega) d.hRj_ne d.Rj_chain d.Rj_last)
          (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP3ne hP4ne
          (by rw [d.HtoRng_last hjr (by omega) d.hRj_ne (fun _ => d.Rj_last), d.HtoSeg_head hHne]; exact hbH)
      have h234 : (P2 ++ d.z :: (P3 ++ P4)).IsChain ctx.G.Adj :=
        chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h34 hP2ne
          (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
          (by rw [List.head_append_of_ne_nil hP3ne, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp)
      have h1234 : (P1 ++ d.x (d.j - 1) (by omega) :: (P2 ++ d.z :: (P3 ++ P4))).IsChain ctx.G.Adj := by
        refine chain_app_cons (isChain_reverse_of d.Lj_chain) h234 hP1ne
          (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
        · rw [List.getLast_reverse, d.Lj_head]
          have hxa := d.adj_x_a (d.j - 1) (by omega)
          have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [heq] at hxa; exact hxa.symm
        · rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
          exact (d.adj_b_x (d.j - 1) (by omega)).symm
      have hQch : Q.IsChain ctx.G.Adj :=
        List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
            (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse]; exact hadj.symm) h1234⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        simp only [hjk_lt, ↓reduceIte] at htotj
        have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
            (if d.j < r then segSumLen d.Ts (d.j + 1) r else 0) + segSumLen d.Ts (r + 1) ctx.k := by
          split_ifs with hlt'
          · exact segSumLen_split (by omega) hrk (by rw [d.Ts_len]; omega)
          · have heq : d.j + 1 = r + 1 := by omega
            rw [heq, zero_add]
        have hlen2 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
        have hlen3 := d.HtoRng_len (HR := d.Rj) (hi := r) hjr (by omega)
        have hlen4 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
        simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse, hlen2, hlen3, hlen4]
        split_ifs at hjk_sp ⊢ <;> omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr hvL)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_HR hvR)))))))
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
          by_cases hltj : t < d.j
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT))
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
            by_cases htr : t ≤ r
            · exact List.mem_append_left _ (d.mem_HtoRng_of_T (by omega) htr (by omega) hvT)
            · by_cases htr1 : t = r + 1
              · subst htr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
              · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT)
        · by_cases htr : t = r
          · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · by_cases htj1 : t = d.j - 1
            · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
              by_cases hltj1 : t < d.j - 1
              · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltj1))
              · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                by_cases hltr : t < r
                · exact List.mem_append_left _ (d.mem_HtoRng_of_x (by omega) hltr (by omega))
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl)
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `u ≠ u_j`: build `Hj := HL ++ z :: Rj` (Ham path of `T_j` from `u` to `b_j`)!
    have hcl : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.Lj_clique hx hy hxy
    obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hcl
      (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) huuj
    let Hj := HL ++ d.z :: d.Rj
    have hHjne : Hj ≠ [] := List.append_ne_nil_of_left_ne_nil hHLne _
    have hHjnd : Hj.Nodup := by
      refine List.nodup_append.mpr ⟨hHLnd, List.nodup_cons.mpr ⟨d.z_not_mem_Rj, d.Rj_nodup⟩, ?_⟩
      intro x hx y hy hxy; subst hxy
      have hxL : x ∈ d.Lj := List.mem_toFinset.mp ((hHLmem x).mp hx)
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact d.z_not_mem_Lj hxL
      · exact d.Lj_disj_Rj hxL hyR
    have hHjch : Hj.IsChain ctx.G.Adj :=
      chain_app_cons hHLch d.Rj_chain hHLne d.hRj_ne (by rw [hHLl]; exact d.adj_uj_z) d.adj_z_zp
    have hHjmem : ∀ v, v ∈ Hj ↔ v ∈ d.T d.j hjk := fun v => by
      rw [d.Tj_split]; simp only [Hj, List.mem_append, List.mem_cons, hHLmem, List.mem_toFinset]
    have hHjh : Hj.head hHjne = u := by rw [List.head_append_of_ne_nil hHLne, hHLh]
    have hHjl : Hj.getLast hHjne = d.b d.j hjk := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRj_ne, d.Rj_last]
    have hHjlen : Hj.length = (d.T d.j hjk).length :=
      length_eq_of_nodup_mem_iff hHjnd (d.T_nodup d.j hjk) hHjmem
    by_cases hlt : r + 1 < d.j
    · -- `rng 0 r ++ HtoSeg H (r+1) (j-1) ++ [x_{j-1}, r₀, x_r] ++ HtoSeg Hj j k`
      let P1 := d.rng 0 r
      let P2 := d.HtoSeg H (r + 1) (d.j - 1)
      let P3 := d.HtoSeg Hj d.j ctx.k
      let Q := P1 ++ P2 ++ d.x (d.j - 1) (by omega) :: ctx.r₀ :: d.x r hrk :: P3
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHne
      have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHjne
      have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (Nat.zero_le _) (by omega))
          (d.HtoSeg_chain (by omega) (by omega) hHne hHch hHlast) hP1ne hP2ne
          (by rw [d.rng_last (Nat.zero_le _) (by omega), d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _)
          (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoSeg_last (by omega) (by omega) hHne hHlast]; exact d.adj_b_x (d.j - 1) (by omega))
          (d.r0_adj_x (d.j - 1) (by omega)).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head hP3ne (by rw [d.HtoSeg_head hHjne, hHjh]; exact hadj.symm)
            (d.HtoSeg_chain hjk le_rfl hHjne hHjch hHjl)⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp2 := segSumLen_split (Ts := d.Ts) (lo := r + 1) (m := d.j - 1) (hi := ctx.k) (by omega) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : d.j - 1 + 1 = d.j := by omega
        rw [hstep] at hsp2
        have hlen1 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
        have hlen2 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := d.j - 1) (by omega) (by omega) hHlen
        have hlen3 := d.HtoSeg_len (H := Hj) (lo := d.j) (hi := ctx.k) hjk le_rfl hHjlen
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases htr : t ≤ r
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) htr hvT))
          · by_cases htr1 : t = r + 1
            · subst htr1; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT)))
            · by_cases hltj : t < d.j
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
              · by_cases htj : t = d.j
                · subst htj
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_H ((hHjmem _).mpr hvT)))))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT))))
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htr : t = r
          · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · by_cases htj1 : t = d.j - 1
            · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltr : t < r
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltr))
              · by_cases hltj1 : t < d.j - 1
                · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hltj1 (by omega)))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (d.mem_HtoSeg_of_x (by omega) htk le_rfl))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `j ≤ r`: `rng 0 (j-1) ++ [x_{j-1}, r₀, x_r] ++ (HtoSeg Hj j r ++ HtoSeg H (r+1) k)`
      let P1 := d.rng 0 (d.j - 1)
      let P2 := d.HtoSeg Hj d.j r
      let P3 := d.HtoSeg H (r + 1) ctx.k
      let Q := P1 ++ d.x (d.j - 1) (by omega) :: ctx.r₀ :: d.x r hrk :: (P2 ++ P3)
      have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
      have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHjne
      have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHne
      have h23 : (P2 ++ P3).IsChain ctx.G.Adj :=
        chain_app (d.HtoSeg_chain (by omega) (by omega) hHjne hHjch hHjl)
          (d.HtoSeg_chain (by omega) le_rfl hHne hHch hHlast) hP2ne hP3ne
          (by rw [d.HtoSeg_last (by omega) (by omega) hHjne hHjl, d.HtoSeg_head hHne]; exact hbH)
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _)
          (by rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (d.j - 1) (by omega))
          (d.r0_adj_x (d.j - 1) (by omega)).symm
        exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x r hrk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.head_append_of_ne_nil hP2ne, d.HtoSeg_head hHjne, hHjh]; exact hadj.symm) h23⟩
      have hQlen : Q.length ≤ Fintype.card α := by
        have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := d.j - 1) (hi := r) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : d.j - 1 + 1 = d.j := by omega
        rw [hstep] at hsp1
        have hlen1 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
        have hlen2 := d.HtoSeg_len (H := Hj) (lo := d.j) (hi := r) (by omega) (by omega) hHjlen
        have hlen3 := d.HtoSeg_len (H := H) (lo := r + 1) (hi := ctx.k) (by omega) le_rfl hHlen
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3]; omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        have hTmem : ∀ (t : ℕ) (htk : t ≤ ctx.k), v ∈ d.T t htk → v ∈ Q := by
          intro t htk hvT
          by_cases hltj : t < d.j
          · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases htj : t = d.j
            · subst htj; exact List.mem_append_left _ (d.mem_HtoSeg_of_H ((hHjmem _).mpr hvT))
            · by_cases htr : t ≤ r
              · exact List.mem_append_left _ (d.mem_HtoSeg_of_T (by omega) htr (by omega) hvT)
              · by_cases htr1 : t = r + 1
                · subst htr1; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHmem _).mpr hvT))
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT)
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, _, hvT⟩ | ⟨t, htk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem t htk hvT
        · by_cases htj1 : t = d.j - 1
          · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
          · by_cases htr : t = r
            · have hxeq : d.x t htk = d.x r hrk := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · by_cases hltj1 : t < d.j - 1
              · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltj1)
              · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
                by_cases hltr : t < r
                · exact List.mem_append_left _ (d.mem_HtoSeg_of_x (by omega) hltr (by omega))
                · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl)
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Full `Z-HEAD-MISS` (Part 1, `m > j`, ends)**: Under `HasZ1 ∨ HasZ2`, for ANY `j < m ≤ k` and ANY
Ham path `Hm` of `T_m` with `x_{m-1} ~ Hm.head`, `Hm.getLast ≁ z`! (Covers BOTH `b_m` for `j < m < k`
AND arbitrary `Hk.getLast` at `m = k` for `Ak_cannot_miss_two`!) -/
private lemma Z_head_miss_gt_end (d : MinCaseAData ctx) (hZ : d.HasZ1 ∨ d.HasZ2)
    {m : ℕ} (hjm : d.j < m) (hmk : m ≤ ctx.k)
    {Hm : List α} (hHmne : Hm ≠ []) (hHmnd : Hm.Nodup) (hHmch : Hm.IsChain ctx.G.Adj)
    (hHmmem : ∀ v, v ∈ Hm ↔ v ∈ d.T m hmk)
    (hHx : ctx.G.Adj (d.x (m - 1) (by omega)) (Hm.head hHmne)) :
    ¬ ctx.G.Adj (Hm.getLast hHmne) d.z := by
  intro hadj
  have hHmlen : Hm.length = (d.T m hmk).length := length_eq_of_nodup_mem_iff hHmnd (d.T_nodup m hmk) hHmmem
  have hjk_lt : d.j < ctx.k := by omega
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
  simp only [hjk_lt, ↓reduceIte] at htot
  have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
      (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
    split_ifs with h1j
    · exact d.segSumLen_add_head (by omega) (by omega)
    · have hj1eq : d.j - 1 = 0 := by omega
      rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
  have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k = segSumLen d.Ts (d.j + 1) m +
      (if m < ctx.k then segSumLen d.Ts (m + 1) ctx.k else 0) := by
    split_ifs with hlt
    · exact segSumLen_split (by omega) hlt (by rw [d.Ts_len]; omega)
    · have heq : m = ctx.k := by omega
      rw [heq, add_zero]
  let Pre : List α := if h : m < ctx.k then (d.rng (m + 1) ctx.k).reverse ++ [d.x m h] else []
  have hPre_ch : (Pre ++ [ctx.r₀]).IsChain ctx.G.Adj := by
    dsimp only [Pre]; split_ifs with h
    · rw [List.append_assoc, List.singleton_append]
      refine chain_app (isChain_reverse_of (d.rng_chain (by omega) le_rfl))
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m h).symm, List.isChain_singleton _⟩)
        (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) le_rfl)) (List.cons_ne_nil _ _) ?_
      rw [List.getLast_reverse, d.rng_head (by omega) le_rfl, List.head_cons]; exact (d.adj_x_a m h).symm
    · exact List.isChain_singleton _
  have hPre_len : Pre.length = if m < ctx.k then segSumLen d.Ts (m + 1) ctx.k + (ctx.k - m) else 0 := by
    dsimp only [Pre]; split_ifs with h
    · rw [List.length_append, List.length_reverse, List.length_singleton, d.rng_len (by omega) le_rfl]; omega
    · rfl
  rcases hZ with hZ1 | hZ2
  · -- Z1 (`u_j ~ HR.head`): `Pre ++ r₀ :: x_0 :: (rngToL 1 ++ HRtoSegAdj HR m Hm ++ z :: T 0)`
    obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hujHR, hHRl⟩ := hZ1.exists_HR
    have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
    let P1 := d.rngToL 1
    let P2 := d.HRtoSegAdj HR m Hm
    let Q := Pre ++ ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P1 ++ P2 ++ d.z :: d.T 0 (Nat.zero_le _))
    have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have hP2ne : P2 ≠ [] := d.HRtoSegAdj_ne hHRne hHmne
    have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
      chain_app (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head)
        (d.HRtoSegAdj_chain hjm hmk hHRne hHRch hHRl hHmne hHmch hHx) hP1ne hP2ne
        (by rw [d.rngToL_H_last d.hLj_ne, d.HRtoSegAdj_head hjm hmk hHRne hHmne]; exact hujHR)
    have h123 : (P1 ++ P2 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
      chain_app_cons h12 (d.T_chain 0 (Nat.zero_le _))
        (List.append_ne_nil_of_left_ne_nil hP1ne _) (d.T_ne 0 (Nat.zero_le _))
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HRtoSegAdj_last hHRne hHmne]; exact hadj) d.a0_adj_z.symm
    have hTail : (ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P1 ++ P2 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _) _)
          (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _),
              List.head_append_of_ne_nil hP1ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]
              exact d.adj_x_a 0 (by have := ctx.hk4; omega)) h123⟩
    have hQch : Q.IsChain ctx.G.Adj := by
      dsimp only [Q, Pre]; split_ifs with h
      · rw [List.append_assoc, List.singleton_append]
        refine chain_app (isChain_reverse_of (d.rng_chain (by omega) le_rfl))
          (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m h).symm, hTail⟩)
          (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) le_rfl)) (List.cons_ne_nil _ _) ?_
        rw [List.getLast_reverse, d.rng_head (by omega) le_rfl, List.head_cons]; exact (d.adj_x_a m h).symm
      · exact hTail
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      have hlen2 := d.HRtoSegAdj_len (HR := HR) (Hhi := Hm) hjm hmk hHRlen hHmlen
      simp only [Q, P1, P2, List.length_append, List.length_cons, hPre_len, hlen1, hlen2]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_HR hjm hmk ((hHRmem _).mpr hvR))))))
      · by_cases ht0 : t = 0
        · subst ht0
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ hvT))))
        · by_cases hltj : t < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))))
          · by_cases hltm : t < m
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_T (by omega) hltm hmk hvT)))))
            · by_cases htm : t = m
              · subst htm
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_Hhi ((hHmmem _).mpr hvT))))))
              · refine List.mem_append_left _ ?_
                dsimp only [Pre]; split_ifs with h
                · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) le_rfl htk (by omega) htk hvT))
                · omega
      · by_cases ht0 : t = 0
        · have hxeq : d.x t htk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · by_cases hltj : t < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))))
          · by_cases hltm : t < m
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_x (by omega) hltm hmk)))))
            · refine List.mem_append_left _ ?_
              dsimp only [Pre]; split_ifs with h
              · by_cases htm : t = m
                · have hxeq : d.x t htk = d.x m h := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) le_rfl htk (by omega) htk))
              · omega
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Z2 (`a₀ ~ HR.head`): `Pre ++ r₀ :: Mid ++ x_0 :: (T_0.rev ++ HRtoSegAdj HR m Hm ++ z :: Lj.rev)`
    obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, ha0HR, hHRl⟩ := hZ2.exists_HR
    have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
    let Mid : List α := if h : 1 < d.j then d.x (d.j - 1) (by omega) :: (d.rng 1 (d.j - 1)).reverse else []
    let P2 := d.HRtoSegAdj HR m Hm
    let End := d.x 0 (by have := ctx.hk4; omega) :: ((d.T 0 (Nat.zero_le _)).reverse ++ P2 ++ d.z :: d.Lj.reverse)
    let Q := Pre ++ ctx.r₀ :: (Mid ++ End)
    have hP2ne : P2 ≠ [] := d.HRtoSegAdj_ne hHRne hHmne
    have hT0P2 : ((d.T 0 (Nat.zero_le _)).reverse ++ P2).IsChain ctx.G.Adj :=
      chain_app (isChain_reverse_of (d.T_chain 0 (Nat.zero_le _)))
        (d.HRtoSegAdj_chain hjm hmk hHRne hHRch hHRl hHmne hHmch hHx)
        (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) hP2ne
        (by rw [List.getLast_reverse, d.HRtoSegAdj_head hjm hmk hHRne hHmne]; exact ha0HR)
    have hEnd_ch : End.IsChain ctx.G.Adj := by
      refine isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) _) _) ?_ ?_
      · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) _),
          List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))), List.head_reverse]
        exact (d.adj_b_x 0 (by have := ctx.hk4; omega)).symm
      · exact chain_app_cons hT0P2 (isChain_reverse_of d.Lj_chain)
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) _)
          (List.reverse_ne_nil_iff.mpr d.hLj_ne)
          (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HRtoSegAdj_last hHRne hHmne]; exact hadj)
          (by rw [List.head_reverse]; exact d.adj_uj_z.symm)
    have hTail : (ctx.r₀ :: (Mid ++ End)).IsChain ctx.G.Adj := by
      dsimp only [Mid]; split_ifs with h1j
      · have hRne : (d.rng 1 (d.j - 1)).reverse ≠ [] :=
          List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
        rw [List.cons_append]
        refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (d.j - 1) (by omega),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hRne _) ?_ ?_⟩
        · rw [List.head_append_of_ne_nil hRne, List.head_reverse, d.rng_last (by omega) (by omega)]
          exact (d.adj_b_x (d.j - 1) (by omega)).symm
        · refine chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega))) hEnd_ch
            hRne (List.cons_ne_nil _ _) ?_
          rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_cons]
          exact (d.adj_x_a 0 (by have := ctx.hk4; omega)).symm
      · exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega), hEnd_ch⟩
    have hQch : Q.IsChain ctx.G.Adj := by
      dsimp only [Q, Pre]; split_ifs with h
      · rw [List.append_assoc, List.singleton_append]
        refine chain_app (isChain_reverse_of (d.rng_chain (by omega) le_rfl))
          (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m h).symm, hTail⟩)
          (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) le_rfl)) (List.cons_ne_nil _ _) ?_
        rw [List.getLast_reverse, d.rng_head (by omega) le_rfl, List.head_cons]; exact (d.adj_x_a m h).symm
      · exact hTail
    have hQlen : Q.length ≤ Fintype.card α := by
      have hMid_len : Mid.length = if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) + (d.j - 1) else 0 := by
        dsimp only [Mid]; split_ifs with h1j
        · rw [List.length_cons, List.length_reverse, d.rng_len (by omega) (by omega)]; omega
        · rfl
      have hlen2 := d.HRtoSegAdj_len (HR := HR) (Hhi := Hm) hjm hmk hHRlen hHmlen
      simp only [Q, End, P2, List.length_append, List.length_cons, List.length_reverse, hPre_len, hMid_len, hlen2]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr hvL))))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_HR hjm hmk ((hHRmem _).mpr hvR)))))))
      · by_cases ht0 : t = 0
        · subst ht0
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr hvT))))))
        · by_cases hltj : t < d.j
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
            dsimp only [Mid]; split_ifs with h1j
            · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) htk (by omega) (by omega) hvT))
            · omega
          · by_cases hltm : t < m
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_T (by omega) hltm hmk hvT))))))
            · by_cases htm : t = m
              · subst htm
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_Hhi ((hHmmem _).mpr hvT)))))))
              · refine List.mem_append_left _ ?_
                dsimp only [Pre]; split_ifs with h
                · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) le_rfl htk (by omega) htk hvT))
                · omega
      · by_cases ht0 : t = 0
        · have hxeq : d.x t htk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        · by_cases hltj : t < d.j
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
            dsimp only [Mid]; split_ifs with h1j
            · by_cases htj1 : t = d.j - 1
              · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) htk (by omega) (by omega)))
            · omega
          · by_cases hltm : t < m
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_append_right _ (d.mem_HRtoSegAdj_of_x (by omega) hltm hmk))))))
            · refine List.mem_append_left _ ?_
              dsimp only [Pre]; split_ifs with h
              · by_cases htm : t = m
                · have hxeq : d.x t htk = d.x m h := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) le_rfl htk (by omega) htk))
              · omega
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Full `Z-HEAD-MISS` (Complete)**: Under `HasZ1 ∨ HasZ2`, for EVERY `1 ≤ m ≤ k` with `m ≠ j`,
EVERY vertex `u ∈ T_m` misses `z`! -/
private lemma Z_head_miss_Tm (d : MinCaseAData ctx) (hZ : d.HasZ1 ∨ d.HasZ2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ ctx.k) (hmj : m ≠ d.j)
    {u : α} (hu : u ∈ d.T m hmk) : ¬ ctx.G.Adj u d.z := by
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1; have hjk := d.hjk
  by_cases hgt : d.j < m
  · by_cases hub : u = d.b m hmk
    · subst hub
      have hxa := d.adj_x_a (m - 1) (by omega)
      have haeq : d.a (m - 1 + 1) (by omega) = d.a m hmk := by unfold CaseAData.a CaseAData.T; congr 2; omega
      exact d.Z_head_miss_gt_end hZ hgt hmk (d.T_ne m hmk) (d.T_nodup m hmk) (d.T_chain m hmk)
        (fun _ => Iff.rfl) (by rw [haeq] at hxa; exact hxa)
    · -- `j < m ≤ k`, `u ≠ b_m`: clique Ham path `Hm` of `T_m` from `u` to `b_m`!
      intro hadj
      have hcl : ∀ x ∈ (d.T m hmk).toFinset, ∀ y ∈ (d.T m hmk).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j hmk hmj hx hy hxy
      obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh, hHml⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
      have hHmlen : Hm.length = (d.T m hmk).length :=
        length_eq_of_nodup_mem_iff hHmnd (d.T_nodup m hmk) (fun v => by rw [hHmmem v, List.mem_toFinset])
      have hjk_lt : d.j < ctx.k := by omega
      simp only [hjk_lt, ↓reduceIte] at htot
      have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
          (if d.j < m - 1 then segSumLen d.Ts (d.j + 1) (m - 1) else 0) + segSumLen d.Ts m ctx.k := by
        split_ifs with hlt
        · have hsp := segSumLen_split (Ts := d.Ts) (lo := d.j + 1) (m := m - 1) (hi := ctx.k)
            (by omega) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : m - 1 + 1 = m := by omega
          rw [hstep] at hsp; exact hsp
        · have heq : d.j + 1 = m := by omega
          rw [heq, zero_add]
      rcases hZ with hZ1 | hZ2
      · -- Z1, `m > j`, `Hm.head ~ z`:
        -- `[r₀, x_{m-1}] ++ (HtoRng HR (m-1)).rev ++ Lj.rev ++ x_{j-1} :: (rng 0 (j-1)).rev ++ z :: HtoSeg Hm m k`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hujHR, hHRl⟩ := hZ1.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        let P1 := (d.HtoRng HR (m - 1)).reverse
        let P2 := d.Lj.reverse
        let P3 := (d.rng 0 (d.j - 1)).reverse
        let P4 := d.HtoSeg Hm m ctx.k
        let Q := ctx.r₀ :: d.x (m - 1) (by omega) :: (P1 ++ P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ d.z :: P4))
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
        have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
        have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
        have hP4ne : P4 ≠ [] := d.HtoSeg_ne hHmne
        have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
          chain_app (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) hHRne hHRch hHRl))
            (isChain_reverse_of d.Lj_chain) hP1ne hP2ne
            (by rw [List.getLast_reverse, d.HtoRng_head hHRne, List.head_reverse]; exact hujHR.symm)
        have h34 : (P3 ++ d.z :: P4).IsChain ctx.G.Adj :=
          chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega)))
            (d.HtoSeg_chain hmk le_rfl hHmne hHmch hHml) hP3ne hP4ne
            (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
            (by rw [d.HtoSeg_head hHmne, hHmh]; exact hadj.symm)
        have h1234 : (P1 ++ P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ d.z :: P4)).IsChain ctx.G.Adj := by
          refine chain_app_cons h12 h34 (List.append_ne_nil_of_left_ne_nil hP1ne _)
            (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ ?_
          · rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_reverse, d.Lj_head]
            have hxa := d.adj_x_a (d.j - 1) (by omega)
            have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
            rw [heq] at hxa; exact hxa.symm
          · rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
            exact (d.adj_b_x (d.j - 1) (by omega)).symm
        have hQch : Q.IsChain ctx.G.Adj :=
          List.isChain_cons_cons.mpr ⟨d.r0_adj_x (m - 1) (by omega),
            isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _) _)
              (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _),
                  List.head_append_of_ne_nil hP1ne, List.head_reverse,
                  d.HtoRng_last (by omega) (by omega) hHRne (fun _ => hHRl)]
                  exact (d.adj_b_x (m - 1) (by omega)).symm) h1234⟩
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.HtoRng_len (HR := HR) (hi := m - 1) (by omega) (by omega)
          have hlen3 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
          have hlen4 := d.HtoSeg_len (H := Hm) (lo := m) (hi := ctx.k) hmk le_rfl hHmlen
          simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen3, hlen4, hHRlen]
          split_ifs at hjk_sp ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvL))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            by_cases hltj : t < d.j
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT))))
            · by_cases hltm : t < m
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))
              · by_cases htm : t = m
                · subst htm
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT))))))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT))))
          · by_cases htm1 : t = m - 1
            · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · by_cases htj1 : t = d.j - 1
              · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
              · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                by_cases hltj1 : t < d.j - 1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltj1))))
                · by_cases hltm1 : t < m - 1
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hltm1 (by omega))))
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl))))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
      · -- Z2, `m > j`, `Hm.head ~ z`:
        -- `[r₀, x_{m-1}] ++ (HtoRng HR (m-1)).rev ++ T 0 ++ x_0 :: (rngToL 1 ++ z :: HtoSeg Hm m k)`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, ha0HR, hHRl⟩ := hZ2.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
            (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
          split_ifs with h1j
          · exact d.segSumLen_add_head (by omega) (by omega)
          · have hj1eq : d.j - 1 = 0 := by omega
            rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
        let P1 := (d.HtoRng HR (m - 1)).reverse
        let P2 := d.T 0 (Nat.zero_le _)
        let P3 := d.rngToL 1
        let P4 := d.HtoSeg Hm m ctx.k
        let Q := ctx.r₀ :: d.x (m - 1) (by omega) :: (P1 ++ P2 ++ d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: P4))
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
        have hP2ne : P2 ≠ [] := d.T_ne 0 (Nat.zero_le _)
        have hP3ne : P3 ≠ [] := d.rngToL_H_ne d.hLj_ne
        have hP4ne : P4 ≠ [] := d.HtoSeg_ne hHmne
        have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
          chain_app (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) hHRne hHRch hHRl))
            (d.T_chain 0 (Nat.zero_le _)) hP1ne hP2ne
            (by rw [List.getLast_reverse, d.HtoRng_head hHRne]; exact ha0HR.symm)
        have h34 : (P3 ++ d.z :: P4).IsChain ctx.G.Adj :=
          chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head)
            (d.HtoSeg_chain hmk le_rfl hHmne hHmch hHml) hP3ne hP4ne
            (by rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z)
            (by rw [d.HtoSeg_head hHmne, hHmh]; exact hadj.symm)
        have h1234 : (P1 ++ P2 ++ d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: P4)).IsChain ctx.G.Adj :=
          chain_app_cons h12 h34 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
            (by rw [List.getLast_append_of_ne_nil _ hP2ne]; exact d.adj_b_x 0 (by have := ctx.hk4; omega))
            (by rw [List.head_append_of_ne_nil hP3ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
        have hQch : Q.IsChain ctx.G.Adj :=
          List.isChain_cons_cons.mpr ⟨d.r0_adj_x (m - 1) (by omega),
            isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _) _)
              (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _),
                  List.head_append_of_ne_nil hP1ne, List.head_reverse,
                  d.HtoRng_last (by omega) (by omega) hHRne (fun _ => hHRl)]
                  exact (d.adj_b_x (m - 1) (by omega)).symm) h1234⟩
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.HtoRng_len (HR := HR) (hi := m - 1) (by omega) (by omega)
          have hlen3 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
          have hlen4 := d.HtoSeg_len (H := Hm) (lo := m) (hi := ctx.k) hmk le_rfl hHmlen
          simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen3, hlen4, hHRlen]
          split_ifs at h0j hjk_sp ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            by_cases ht0 : t = 0
            · subst ht0; exact List.mem_append_left _ (List.mem_append_right _ hvT)
            · by_cases hltj : t < d.j
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))
              · by_cases hltm : t < m
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))
                · by_cases htm : t = m
                  · subst htm
                    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT))))))
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_T (by omega) htk le_rfl hvT))))
          · by_cases htm1 : t = m - 1
            · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · by_cases ht0 : t = 0
              · have hxeq : d.x t htk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
              · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                by_cases hltj : t < d.j
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))
                · by_cases hltm1 : t < m - 1
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hltm1 (by omega))))
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_x (by omega) htk le_rfl))))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `1 ≤ m < j`!
    intro hadj
    have hmltj : m < d.j := by omega
    by_cases hub : u = d.b m hmk
    · -- `1 ≤ m < j`, `u = b_m` (`b_m ~ z`):
      subst hub
      have h0j_sp : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length + segSumLen d.Ts 1 m +
          (if m + 1 < d.j then segSumLen d.Ts (m + 1) (d.j - 1) else 0) := by
        have h1 := d.segSumLen_add_head (lo := 0) (hi := m) (by omega) hmk
        split_ifs with hlt
        · have h2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m) (hi := d.j - 1) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
          rw [h2, h1]
        · have heq : d.j - 1 = m := by omega
          rw [heq, h1, add_zero]
      let TailJ : List α := if h : m + 1 < d.j then d.x (d.j - 1) (by omega) :: (d.rng (m + 1) (d.j - 1)).reverse else []
      have hTailJ_len : TailJ.length = if m + 1 < d.j then segSumLen d.Ts (m + 1) (d.j - 1) + (d.j - 1 - m) else 0 := by
        dsimp only [TailJ]; split_ifs with h
        · rw [List.length_cons, List.length_reverse, d.rng_len (by omega) (by omega)]; omega
        · rfl
      have hLjTail_ch : (d.Lj.reverse ++ TailJ ++ [d.x m (by omega), ctx.r₀]).IsChain ctx.G.Adj := by
        dsimp only [TailJ]; split_ifs with h
        · have hRne : (d.rng (m + 1) (d.j - 1)).reverse ≠ [] :=
            List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
          have h1 : ((d.rng (m + 1) (d.j - 1)).reverse ++ [d.x m (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
            chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega)))
              (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m (by omega)).symm, List.isChain_singleton _⟩)
              hRne (List.cons_ne_nil _ _)
              (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_cons]; exact (d.adj_x_a m (by omega)).symm)
          rw [List.append_assoc, List.cons_append]
          refine chain_app_cons (isChain_reverse_of d.Lj_chain) h1 (List.reverse_ne_nil_iff.mpr d.hLj_ne)
            (List.append_ne_nil_of_left_ne_nil hRne _) ?_ ?_
          · rw [List.getLast_reverse, d.Lj_head]
            have hxa := d.adj_x_a (d.j - 1) (by omega)
            have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
            rw [heq] at hxa; exact hxa.symm
          · rw [List.head_append_of_ne_nil hRne, List.head_reverse, d.rng_last (by omega) (by omega)]
            exact (d.adj_b_x (d.j - 1) (by omega)).symm
        · rw [List.append_nil]
          refine chain_app (isChain_reverse_of d.Lj_chain)
            (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m (by omega)).symm, List.isChain_singleton _⟩)
            (List.reverse_ne_nil_iff.mpr d.hLj_ne) (List.cons_ne_nil _ _) ?_
          rw [List.getLast_reverse, d.Lj_head, List.head_cons]
          have hxa := d.adj_x_a m (by omega)
          have heq : d.a (m + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [heq] at hxa; exact hxa.symm
      rcases hZ with hZ1 | hZ2
      · -- Z1, `m < j`, `b_m ~ z`:
        -- `(HtoRng HR k).rev ++ Lj.rev ++ TailJ ++ [x_m, r₀, x_0] ++ rng 1 m ++ z :: T 0`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hujHR, hHRl⟩ := hZ1.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        let P1 := (d.HtoRng HR ctx.k).reverse
        let P2 := d.rng 1 m
        let Q := P1 ++ (d.Lj.reverse ++ TailJ ++ [d.x m (by omega), ctx.r₀]) ++
          d.x 0 (by have := ctx.hk4; omega) :: (P2 ++ d.z :: d.T 0 (Nat.zero_le _))
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
        have hP2ne : P2 ≠ [] := d.rng_ne hm1 hmk
        have hMid_ne : d.Lj.reverse ++ TailJ ++ [d.x m (by omega), ctx.r₀] ≠ [] :=
          List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne) _) _
        have h12 : (P1 ++ (d.Lj.reverse ++ TailJ ++ [d.x m (by omega), ctx.r₀])).IsChain ctx.G.Adj :=
          chain_app (isChain_reverse_of (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRl)) hLjTail_ch hP1ne hMid_ne
            (by rw [List.getLast_reverse, d.HtoRng_head hHRne,
                List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne) _),
                List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne), List.head_reverse]; exact hujHR.symm)
        have hEnd : (P2 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
          chain_app_cons (d.rng_chain hm1 hmk) (d.T_chain 0 (Nat.zero_le _)) hP2ne (d.T_ne 0 (Nat.zero_le _))
            (by rw [d.rng_last hm1 hmk]; exact hadj) d.a0_adj_z.symm
        have hQch : Q.IsChain ctx.G.Adj :=
          chain_app_cons h12 hEnd (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.getLast_append_of_ne_nil _ hMid_ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                exact d.r0_adj_x 0 (by have := ctx.hk4; omega))
            (by rw [List.head_append_of_ne_nil hP2ne, d.rng_head hm1 hmk]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
          have hlen2 := d.rng_len (lo := 1) (hi := m) hm1 hmk
          simp only [Q, P1, P2, List.length_append, List.length_cons, List.length_reverse, List.length_nil,
            hlen1, hlen2, hTailJ_len, hHRlen]
          split_ifs at htot h0j_sp ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr hvL))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))
          · by_cases ht0 : t = 0
            · subst ht0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hvT)))
            · by_cases htm : t ≤ m
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rng_of_T hm1 hmk htk (by omega) htm hvT)))
              · by_cases hltj : t < d.j
                · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
                  dsimp only [TailJ]; split_ifs with h
                  · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) htk (by omega) (by omega) hvT))
                  · omega
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) htk le_rfl hvT)))
          · by_cases ht0 : t = 0
            · have hxeq : d.x t htk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases htm : t = m
              · have hxeq : d.x t htk = d.x m (by omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
              · by_cases hltm : t < m
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rng_of_x hm1 hmk htk (by omega) hltm)))
                · by_cases hltj : t < d.j
                  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
                    dsimp only [TailJ]; split_ifs with h
                    · by_cases htj1 : t = d.j - 1
                      · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                        rw [hxeq]; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) htk (by omega) (by omega)))
                    · omega
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) htk le_rfl)))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
      · -- Z2, `m < j`, `b_m ~ z`:
        -- `(HtoRng HR k).rev ++ T 0 ++ x_0 :: (rng 1 m ++ z :: (Lj.rev ++ TailJ ++ [x_m, r₀]))`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, ha0HR, hHRl⟩ := hZ2.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        let P1 := (d.HtoRng HR ctx.k).reverse
        let P2 := d.rng 1 m
        let End := d.Lj.reverse ++ TailJ ++ [d.x m (by omega), ctx.r₀]
        let Q := P1 ++ d.T 0 (Nat.zero_le _) ++ d.x 0 (by have := ctx.hk4; omega) :: (P2 ++ d.z :: End)
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
        have hP2ne : P2 ≠ [] := d.rng_ne hm1 hmk
        have hEndne : End ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne) _) _
        have h12 : (P1 ++ d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
          chain_app (isChain_reverse_of (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRl))
            (d.T_chain 0 (Nat.zero_le _)) hP1ne (d.T_ne 0 (Nat.zero_le _))
            (by rw [List.getLast_reverse, d.HtoRng_head hHRne]; exact ha0HR.symm)
        have h34 : (P2 ++ d.z :: End).IsChain ctx.G.Adj :=
          chain_app_cons (d.rng_chain hm1 hmk) hLjTail_ch hP2ne hEndne
            (by rw [d.rng_last hm1 hmk]; exact hadj)
            (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne) _),
                List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne), List.head_reverse]; exact d.adj_uj_z.symm)
        have hQch : Q.IsChain ctx.G.Adj :=
          chain_app_cons h12 h34 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.getLast_append_of_ne_nil _ (d.T_ne 0 (Nat.zero_le _))]; exact d.adj_b_x 0 (by have := ctx.hk4; omega))
            (by rw [List.head_append_of_ne_nil hP2ne, d.rng_head hm1 hmk]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
          have hlen2 := d.rng_len (lo := 1) (hi := m) hm1 hmk
          simp only [Q, End, P1, P2, List.length_append, List.length_cons, List.length_reverse, List.length_nil,
            hlen1, hlen2, hTailJ_len, hHRlen]
          split_ifs at htot h0j_sp ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr hvL))))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))
          · by_cases ht0 : t = 0
            · subst ht0; exact List.mem_append_left _ (List.mem_append_right _ hvT)
            · by_cases htm : t ≤ m
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rng_of_T hm1 hmk htk (by omega) htm hvT)))
              · by_cases hltj : t < d.j
                · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_right _ ?_)))))
                  dsimp only [TailJ]; split_ifs with h
                  · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) htk (by omega) (by omega) hvT))
                  · omega
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) htk le_rfl hvT)))
          · by_cases ht0 : t = 0
            · have hxeq : d.x t htk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases htm : t = m
              · have hxeq : d.x t htk = d.x m (by omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ List.mem_cons_self))))
              · by_cases hltm : t < m
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rng_of_x hm1 hmk htk (by omega) hltm)))
                · by_cases hltj : t < d.j
                  · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (List.mem_append_right _ ?_)))))
                    dsimp only [TailJ]; split_ifs with h
                    · by_cases htj1 : t = d.j - 1
                      · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                        rw [hxeq]; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) htk (by omega) (by omega)))
                    · omega
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) htk le_rfl)))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `1 ≤ m < j`, `u ≠ b_m`: clique Ham path `Hm` of `T_m` from `u` to `b_m`!
      have hcl : ∀ x ∈ (d.T m hmk).toFinset, ∀ y ∈ (d.T m hmk).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j hmk hmj hx hy hxy
      obtain ⟨Hm, hHmne, hHmnd, hHmch, hHmmem, hHmh, hHml⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
      have hHmlen : Hm.length = (d.T m hmk).length :=
        length_eq_of_nodup_mem_iff hHmnd (d.T_nodup m hmk) (fun v => by rw [hHmmem v, List.mem_toFinset])
      have h0j_sp : segSumLen d.Ts 0 (d.j - 1) = segSumLen d.Ts 0 (m - 1) + segSumLen d.Ts m (d.j - 1) := by
        have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m - 1) (hi := d.j - 1)
          (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : m - 1 + 1 = m := by omega
        rw [hstep] at hsp; exact hsp
      rcases hZ with hZ1 | hZ2
      · -- Z1, `m < j`, `Hm.head ~ z`:
        -- `[r₀, x_{m-1}] ++ (rng 0 (m-1)).rev ++ z :: (HtoSeg Hm m (j-1) ++ x_{j-1} :: (Lj ++ HtoRng HR k))`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hujHR, hHRl⟩ := hZ1.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        let P1 := (d.rng 0 (m - 1)).reverse
        let P2 := d.HtoSeg Hm m (d.j - 1)
        let P3 := d.HtoRng HR ctx.k
        let Q := ctx.r₀ :: d.x (m - 1) (by omega) :: (P1 ++ d.z :: (P2 ++ d.x (d.j - 1) (by omega) :: (d.Lj ++ P3)))
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
        have hP2ne : P2 ≠ [] := d.HtoSeg_ne hHmne
        have hP3ne : P3 ≠ [] := d.HtoRng_ne hHRne
        have hLP3 : (d.Lj ++ P3).IsChain ctx.G.Adj :=
          chain_app d.Lj_chain (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRl) d.hLj_ne hP3ne
            (by rw [d.HtoRng_head hHRne]; exact hujHR)
        have h23 : (P2 ++ d.x (d.j - 1) (by omega) :: (d.Lj ++ P3)).IsChain ctx.G.Adj := by
          refine chain_app_cons (d.HtoSeg_chain (by omega) (by omega) hHmne hHmch hHml) hLP3 hP2ne
            (List.append_ne_nil_of_left_ne_nil d.hLj_ne _) ?_ ?_
          · rw [d.HtoSeg_last (by omega) (by omega) hHmne hHml]; exact d.adj_b_x (d.j - 1) (by omega)
          · rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]
            have hxa := d.adj_x_a (d.j - 1) (by omega)
            have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
            rwa [heq] at hxa
        have h123 : (P1 ++ d.z :: (P2 ++ d.x (d.j - 1) (by omega) :: (d.Lj ++ P3))).IsChain ctx.G.Adj :=
          chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h23 hP1ne
            (List.append_ne_nil_of_left_ne_nil hP2ne _)
            (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
            (by rw [List.head_append_of_ne_nil hP2ne, d.HtoSeg_head hHmne, hHmh]; exact hadj.symm)
        have hQch : Q.IsChain ctx.G.Adj :=
          List.isChain_cons_cons.mpr ⟨d.r0_adj_x (m - 1) (by omega),
            isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
              (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
                  exact (d.adj_b_x (m - 1) (by omega)).symm) h123⟩
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.rng_len (lo := 0) (hi := m - 1) (Nat.zero_le _) (by omega)
          have hlen2 := d.HtoSeg_len (H := Hm) (lo := m) (hi := d.j - 1) (by omega) (by omega) hHmlen
          have hlen3 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
          simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3, hHRlen]
          split_ifs at htot ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hvL))))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))))
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
            by_cases hltm : t < m
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT))
            · by_cases htm : t = m
              · subst htm
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT)))))
              · by_cases hltj : t < d.j
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT)))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (d.mem_HtoRng_of_T (by omega) htk le_rfl hvT)))))
          · by_cases htm1 : t = m - 1
            · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
              by_cases hltm1 : t < m - 1
              · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltm1))
              · by_cases htj1 : t = d.j - 1
                · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                · by_cases hltj1 : t < d.j - 1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoSeg_of_x (by omega) hltj1 (by omega))))
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ (d.mem_HtoRng_of_x (by omega) htk le_rfl)))))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
      · -- Z2, `m < j`, `Hm.head ~ z`:
        -- `(HtoRng HR k).rev ++ rng 0 (m-1) ++ [x_{m-1}, r₀, x_{j-1}] ++ (Lj ++ z :: HtoSeg Hm m (j-1))`
        obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, ha0HR, hHRl⟩ := hZ2.exists_HR
        have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
        let P1 := (d.HtoRng HR ctx.k).reverse
        let P2 := d.rng 0 (m - 1)
        let P3 := d.HtoSeg Hm m (d.j - 1)
        let Q := P1 ++ P2 ++ d.x (m - 1) (by omega) :: ctx.r₀ :: d.x (d.j - 1) (by omega) :: (d.Lj ++ d.z :: P3)
        have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
        have hP2ne : P2 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
        have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHmne
        have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
          chain_app (isChain_reverse_of (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRl))
            (d.rng_chain (Nat.zero_le _) (by omega)) hP1ne hP2ne
            (by rw [List.getLast_reverse, d.HtoRng_head hHRne, d.rng_head (Nat.zero_le _) (by omega)]; exact ha0HR.symm)
        have hEnd : (d.Lj ++ d.z :: P3).IsChain ctx.G.Adj :=
          chain_app_cons d.Lj_chain (d.HtoSeg_chain (by omega) (by omega) hHmne hHmch hHml) d.hLj_ne hP3ne
            d.adj_uj_z (by rw [d.HtoSeg_head hHmne, hHmh]; exact hadj.symm)
        have hQch : Q.IsChain ctx.G.Adj := by
          refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _)
            (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (m - 1) (by omega))
            (d.r0_adj_x (m - 1) (by omega)).symm
          refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (d.j - 1) (by omega),
            isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil d.hLj_ne _) ?_ hEnd⟩
          rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]
          have hxa := d.adj_x_a (d.j - 1) (by omega)
          have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rwa [heq] at hxa
        have hQlen : Q.length ≤ Fintype.card α := by
          have hlen1 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
          have hlen2 := d.rng_len (lo := 0) (hi := m - 1) (Nat.zero_le _) (by omega)
          have hlen3 := d.HtoSeg_len (H := Hm) (lo := m) (hi := d.j - 1) (by omega) (by omega) hHmlen
          simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3, hHRlen]
          split_ifs at htot ⊢ <;> omega
        have hQcov : ∀ v, v ∈ Q := by
          intro v
          rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨t, htk, htj, hvT⟩ | ⟨t, htk, rfl⟩
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hvL))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))
          · by_cases hltm : t < m
            · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) htk (Nat.zero_le _) (by omega) hvT))
            · by_cases htm : t = m
              · subst htm
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_H ((hHmmem _).mpr (List.mem_toFinset.mpr hvT))))))))
              · by_cases hltj : t < d.j
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))))))
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) htk le_rfl hvT)))
          · by_cases htm1 : t = m - 1
            · have hxeq : d.x t htk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases htj1 : t = d.j - 1
              · have hxeq : d.x t htk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · by_cases hltm1 : t < m - 1
                · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) htk (Nat.zero_le _) hltm1))
                · by_cases hltj1 : t < d.j - 1
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_HtoSeg_of_x (by omega) hltj1 (by omega)))))))
                  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) htk le_rfl)))
        exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

end MinCaseAData

end Step7Paths

/-! ### Section 7: Step 6 — `EXACT-CROSS-BLOCK-EDGES` (Eliminating ALL Far Type-TH Merges) -/

section Step6

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- Helper: from `u ∈ L_j \ {u_j}`, build a Ham path `Hj` of `T_j` from `u` to `b_j`. -/
private lemma exists_hamPath_Tj_from_Lj (d : MinCaseAData ctx)
    {u : α} (hu : u ∈ d.Lj) (huuj : u ≠ d.uj) :
    ∃ (Hj : List α) (hHjne : Hj ≠ []),
      Hj.Nodup ∧ Hj.IsChain ctx.G.Adj ∧ (∀ v, v ∈ Hj ↔ v ∈ d.T d.j d.hjk) ∧
      Hj.head hHjne = u ∧ Hj.getLast hHjne = d.b d.j d.hjk := by
  have hcl : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Lj_clique hx hy hxy
  obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hcl
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) huuj
  let Hj := HL ++ d.z :: d.Rj
  have hHjne : Hj ≠ [] := List.append_ne_nil_of_left_ne_nil hHLne _
  have hHjnd : Hj.Nodup := by
    refine List.nodup_append.mpr ⟨hHLnd, List.nodup_cons.mpr ⟨d.z_not_mem_Rj, d.Rj_nodup⟩, ?_⟩
    intro x hx y hy hxy; subst hxy
    have hxL : x ∈ d.Lj := List.mem_toFinset.mp ((hHLmem x).mp hx)
    rcases List.mem_cons.mp hy with rfl | hyR
    · exact d.z_not_mem_Lj hxL
    · exact d.Lj_disj_Rj hxL hyR
  have hHjch : Hj.IsChain ctx.G.Adj :=
    chain_app_cons hHLch d.Rj_chain hHLne d.hRj_ne (by rw [hHLl]; exact d.adj_uj_z) d.adj_z_zp
  have hHjmem : ∀ v, v ∈ Hj ↔ v ∈ d.T d.j d.hjk := fun v => by
    rw [d.Tj_split]; simp only [Hj, List.mem_append, List.mem_cons, hHLmem, List.mem_toFinset]
  refine ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hHLne, hHLh]
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRj_ne, d.Rj_last]

/-- Every vertex `u ∈ L_j \ {u_j}` has ZERO neighbors in `R_j`! -/
private lemma Lj_ne_uj_not_adj_Rj (d : MinCaseAData ctx)
    {u w : α} (hu : u ∈ d.Lj) (huuj : u ≠ d.uj) (hw : w ∈ d.Rj) :
    ¬ ctx.G.Adj u w := by
  intro hadj
  have hclL : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Lj_clique hx hy hxy
  obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hclL
    (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) (List.mem_toFinset.mpr hu) huuj.symm
  have hHLlen : HL.length = d.Lj.length :=
    length_eq_of_nodup_mem_iff hHLnd d.Lj_nodup (fun v => by rw [hHLmem v, List.mem_toFinset])
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1; have hjk := d.hjk
  by_cases hwb : w = d.b d.j hjk
  · -- `w = b_j`: `HL ++ Rj.rev ++ z :: (rng 0 (j-1) ++ x_{j-1} :: r₀ :: Tail)`
    subst hwb
    let Tail : List α := if h : d.j < ctx.k then d.x d.j h :: d.rng (d.j + 1) ctx.k else []
    let P1 := HL ++ d.Rj.reverse
    let P2 := d.rng 0 (d.j - 1) ++ d.x (d.j - 1) (by omega) :: ctx.r₀ :: Tail
    let Q := P1 ++ d.z :: P2
    have hP1ne : P1 ≠ [] := List.append_ne_nil_of_left_ne_nil hHLne _
    have hP2ne : P2 ≠ [] := List.append_ne_nil_of_left_ne_nil (d.rng_ne (Nat.zero_le _) (by omega)) _
    have h1ch : P1.IsChain ctx.G.Adj :=
      chain_app hHLch (isChain_reverse_of d.Rj_chain) hHLne (List.reverse_ne_nil_iff.mpr d.hRj_ne)
        (by rw [hHLl, List.head_reverse, d.Rj_last]; exact hadj)
    have hr0Tail : (ctx.r₀ :: Tail).IsChain ctx.G.Adj := by
      dsimp only [Tail]; split_ifs with h
      · exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x d.j h,
          isChain_cons_of_head (d.rng_ne (by omega) le_rfl)
            (by rw [d.rng_head (by omega) le_rfl]; exact d.adj_x_a d.j h) (d.rng_chain (by omega) le_rfl)⟩
      · exact List.isChain_singleton _
    have h2ch : P2.IsChain ctx.G.Adj :=
      chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) hr0Tail
        (d.rng_ne (Nat.zero_le _) (by omega)) (List.cons_ne_nil _ _)
        (by rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (d.j - 1) (by omega))
        (by rw [List.head_cons]; exact (d.r0_adj_x (d.j - 1) (by omega)).symm)
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h1ch h2ch hP1ne hP2ne
        (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr d.hRj_ne), List.getLast_reverse]; exact d.adj_z_zp.symm)
        (by rw [List.head_append_of_ne_nil (d.rng_ne (Nat.zero_le _) (by omega)), d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z.symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hTaillen : Tail.length = if d.j < ctx.k then segSumLen d.Ts (d.j + 1) ctx.k + (ctx.k - d.j) else 0 := by
        dsimp only [Tail]; split_ifs with h
        · rw [List.length_cons, d.rng_len (by omega) le_rfl]; omega
        · rfl
      have hlen1 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
      simp only [Q, P1, P2, List.length_append, List.length_cons, List.length_reverse, hlen1, hHLlen, hTaillen]
      split_ifs at htot ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_left _ ((hHLmem _).mpr (List.mem_toFinset.mpr hvL)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvR))
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
        by_cases hltj : m < d.j
        · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT)
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
          dsimp only [Tail]; split_ifs with h
          · exact List.mem_cons_of_mem _ (d.mem_rng_of_T (by omega) le_rfl hmk (by omega) hmk hvT)
          · omega
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
        by_cases hmj1 : m = d.j - 1
        · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
        · by_cases hltj1 : m < d.j - 1
          · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hltj1)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
            dsimp only [Tail]; split_ifs with h
            · by_cases hmj : m = d.j
              · have hxeq : d.x m hmk = d.x d.j h := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (d.mem_rng_of_x (by omega) le_rfl hmk (by omega) hmk)
            · omega
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `w ≠ b_j`: `r₀ :: x_{j-1} :: ((rng 0 (j-1)).rev ++ z :: (HL ++ HtoRng HR k))`
    have hclR : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.Rj_clique hx hy hxy
    obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hclR
      (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
    have hHRl' : HR.getLast hHRne = d.b d.j hjk := hHRl.trans d.Rj_last
    have hHRlen : HR.length = d.Rj.length :=
      length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup (fun v => by rw [hHRmem v, List.mem_toFinset])
    let P1 := (d.rng 0 (d.j - 1)).reverse
    let P3 := d.HtoRng HR ctx.k
    let Q := ctx.r₀ :: d.x (d.j - 1) (by omega) :: (P1 ++ d.z :: (HL ++ P3))
    have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
    have hP3ne : P3 ≠ [] := d.HtoRng_ne hHRne
    have h23 : (HL ++ P3).IsChain ctx.G.Adj :=
      chain_app hHLch (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRl') hHLne hP3ne
        (by rw [hHLl, d.HtoRng_head hHRne, hHRh]; exact hadj)
    have h123 : (P1 ++ d.z :: (HL ++ P3)).IsChain ctx.G.Adj :=
      chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h23 hP1ne
        (List.append_ne_nil_of_left_ne_nil hHLne _)
        (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
        (by rw [List.head_append_of_ne_nil hHLne, hHLh]; exact d.adj_uj_z.symm)
    have hQch : Q.IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x (d.j - 1) (by omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
          (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
              exact (d.adj_b_x (d.j - 1) (by omega)).symm) h123⟩
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
      have hlen3 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
      simp only [Q, P1, P3, List.length_cons, List.length_append, List.length_reverse, hlen1, hlen3, hHLlen, hHRlen]
      split_ifs at htot ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ ((hHLmem _).mpr (List.mem_toFinset.mpr hvL))))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr (List.mem_toFinset.mpr hvR)))))))
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hltj : m < d.j
        · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)))
      · by_cases hmeq : m = d.j - 1
        · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          by_cases hltj : m < d.j - 1
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hltj))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_x (by omega) hmk le_rfl)))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- Core 2-path kill for Far Type-TH (`p + 2 ≤ q < k`): `b_p ~ Hq.head` kills BOTH `x_p` and `x_{q-1}`
on ANY Ham path `Hk` of `T_k` with `x_{k-1} ~ Hk.head`. -/
private lemma far_TH_mid_kills_Tk_ends (d : MinCaseAData ctx)
    {p q : ℕ} (hpq : p + 2 ≤ q) (hqk : q < ctx.k)
    {Hq : List α} (hHqne : Hq ≠ []) (hHqnd : Hq.Nodup) (hHqch : Hq.IsChain ctx.G.Adj)
    (hHqmem : ∀ v, v ∈ Hq ↔ v ∈ d.T q (by omega)) (hHqlast : Hq.getLast hHqne = d.b q (by omega))
    (hbpHq : ctx.G.Adj (d.b p (by omega)) (Hq.head hHqne))
    {Hk : List α} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne)) :
    ¬ ctx.G.Adj (Hk.getLast hHkne) (d.x p (by omega)) ∧
    ¬ ctx.G.Adj (Hk.getLast hHkne) (d.x (q - 1) (by omega)) := by
  have hHqlen : Hq.length = (d.T q (by omega)).length :=
    length_eq_of_nodup_mem_iff hHqnd (d.T_nodup q (by omega)) hHqmem
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  have hsp_all : segSumLen d.Ts 0 ctx.k =
      segSumLen d.Ts 0 p + segSumLen d.Ts (p + 1) (q - 1) + segSumLen d.Ts q ctx.k := by
    have h1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p) (hi := q - 1) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have h2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := q - 1) (hi := ctx.k) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hstep : q - 1 + 1 = q := by omega
    rw [hstep] at h2; rw [h2, h1]
  let P1 := d.rng 0 p
  let P2 := d.HtoTk Hq q Hk
  have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have hP2ne : P2 ≠ [] := d.HtoTk_ne hHqne hHkne
  have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
    chain_app (d.rng_chain (Nat.zero_le _) (by omega))
      (d.HtoTk_chain hqk hHqne hHqch hHqlast hHkne hHkch hHx) hP1ne hP2ne
      (by rw [d.rng_last (Nat.zero_le _) (by omega), d.HtoTk_head hqk hHqne hHkne]; exact hbpHq)
  constructor
  · -- Kill `Hk.last ~ x_p`: `P1 ++ P2 ++ x_p :: (rng (p+1) (q-1) ++ [x_{q-1}, r₀])`
    intro hadj
    let P3 := d.rng (p + 1) (q - 1)
    let Q := P1 ++ P2 ++ d.x p (by omega) :: (P3 ++ [d.x (q - 1) (by omega), ctx.r₀])
    have hP3ne : P3 ≠ [] := d.rng_ne (by omega) (by omega)
    have h3 : (P3 ++ [d.x (q - 1) (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega))
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x (q - 1) (by omega)).symm, List.isChain_singleton _⟩)
        hP3ne (List.cons_ne_nil _ _) (by rw [d.rng_last (by omega) (by omega), List.head_cons]; exact d.adj_b_x (q - 1) (by omega))
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoTk_last hHqne hHkne]; exact hadj)
        (by rw [List.head_append_of_ne_nil hP3ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a p (by omega))
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
      have hlen2 := d.HtoTk_len (lo := q) hqk hHqlen hHklen
      have hlen3 := d.rng_len (lo := p + 1) (hi := q - 1) (by omega) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_nil, hlen1, hlen2, hlen3]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → v ∈ Q := by
        intro r hrk hvT
        by_cases hle : r ≤ p
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hvT))
        · by_cases hltq : r < q
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
              (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hvT)))
          · by_cases hrq : r = q
            · subst hrq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_H hqk ((hHqmem _).mpr hvT)))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_Hk ((hHkmem _).mpr hvT)))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_T (by omega) (by omega) hvT))
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem r hrk hvT
      · by_cases hrp : r = p
        · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
        · by_cases hltp : r < p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
          · by_cases hrq1 : r = q - 1
            · have hxeq : d.x r hrk = d.x (q - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            · by_cases hltq1 : r < q - 1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq1)))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_x (by omega) hrk))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Kill `Hk.last ~ x_{q-1}`: `P1 ++ P2 ++ x_{q-1} :: ((rng (p+1) (q-1)).rev ++ [x_p, r₀])`
    intro hadj
    let P3 := (d.rng (p + 1) (q - 1)).reverse
    let Q := P1 ++ P2 ++ d.x (q - 1) (by omega) :: (P3 ++ [d.x p (by omega), ctx.r₀])
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
    have h3 : (P3 ++ [d.x p (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
      chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega)))
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x p (by omega)).symm, List.isChain_singleton _⟩)
        hP3ne (List.cons_ne_nil _ _)
        (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_cons]; exact (d.adj_x_a p (by omega)).symm)
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoTk_last hHqne hHkne]; exact hadj)
        (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rng_last (by omega) (by omega)]; exact (d.adj_b_x (q - 1) (by omega)).symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
      have hlen2 := d.HtoTk_len (lo := q) hqk hHqlen hHklen
      have hlen3 := d.rng_len (lo := p + 1) (hi := q - 1) (by omega) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_nil, List.length_reverse, hlen1, hlen2, hlen3]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → v ∈ Q := by
        intro r hrk hvT
        by_cases hle : r ≤ p
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hvT))
        · by_cases hltq : r < q
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hvT))))
          · by_cases hrq : r = q
            · subst hrq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_H hqk ((hHqmem _).mpr hvT)))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_Hk ((hHkmem _).mpr hvT)))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_T (by omega) (by omega) hvT))
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem r hrk hvT
      · by_cases hrp : r = p
        · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        · by_cases hltp : r < p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
          · by_cases hrq1 : r = q - 1
            · have hxeq : d.x r hrk = d.x (q - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq1 : r < q - 1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq1))))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_x (by omega) hrk))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Far Type-TH Elimination (Part 1, `p + 2 ≤ q < k`)**: `b_p ≁ Hq.head` for ANY Ham path `Hq` of `T_q`
ending at `b_q` (works for BOTH `j < k` and `j = k`)! -/
private lemma no_far_TH_mid (d : MinCaseAData ctx)
    {p q : ℕ} (hpq : p + 2 ≤ q) (hqk : q < ctx.k)
    {Hq : List α} (hHqne : Hq ≠ []) (hHqnd : Hq.Nodup) (hHqch : Hq.IsChain ctx.G.Adj)
    (hHqmem : ∀ v, v ∈ Hq ↔ v ∈ d.T q (by omega)) (hHqlast : Hq.getLast hHqne = d.b q (by omega)) :
    ¬ ctx.G.Adj (d.b p (by omega)) (Hq.head hHqne) := by
  intro hbpHq
  have hne_x : d.x p (by omega) ≠ d.x (q - 1) (by omega) := fun h => by
    have := d.x_inj (by omega) (by omega) h; omega
  by_cases hjk_lt : d.j < ctx.k
  · refine d.Ak_cannot_miss_two hjk_lt
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega, d.x_mem_X _ _⟩))
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega, d.x_mem_X _ _⟩))
      hne_x (fun Hk hHkne hHknd hHkch hHkmem hHx =>
        d.far_TH_mid_kills_Tk_ends hpq hqk hHqne hHqnd hHqch hHqmem hHqlast hbpHq hHkne hHknd hHkch hHkmem hHx)
  · have hjk_eq : d.j = ctx.k := by have := d.hjk; omega
    refine d.AR_cannot_miss_two hjk_eq (d.x_mem_X _ _) (d.x_mem_X _ _) hne_x
      (fun HR hHRne hHRnd hHRch hHRmem hzH => ?_)
    let Hk := d.Lj ++ d.z :: HR
    have hHkne : Hk ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLj_ne _
    have hHknd : Hk.Nodup := by
      refine List.nodup_append.mpr ⟨d.Lj_nodup, List.nodup_cons.mpr ⟨fun hz => d.z_not_mem_Rj ((hHRmem _).mp hz), hHRnd⟩, ?_⟩
      intro u hu v hv huv; subst huv
      rcases List.mem_cons.mp hv with rfl | hvR
      · exact d.z_not_mem_Lj hu
      · exact d.Lj_disj_Rj hu ((hHRmem _).mp hvR)
    have hHkch : Hk.IsChain ctx.G.Adj := chain_app_cons d.Lj_chain hHRch d.hLj_ne hHRne d.adj_uj_z hzH
    have hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl := fun v => by
      have hTk : d.T ctx.k le_rfl = d.Lj ++ d.z :: d.Rj := by
        have heq : d.T ctx.k le_rfl = d.T d.j d.hjk := by unfold CaseAData.T; congr 1; omega
        rw [heq]; exact d.Tj_split
      rw [hTk]; simp only [Hk, List.mem_append, List.mem_cons, hHRmem]
    have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne) := by
      have hh : Hk.head hHkne = d.a ctx.k le_rfl := by
        rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]; unfold CaseAData.a CaseAData.T; congr 2
      rw [hh]
      have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
      have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
        unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
      rwa [heq] at hxa
    have hHkl : Hk.getLast hHkne = HR.getLast hHRne := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHRne]
    simpa only [hHkl] using d.far_TH_mid_kills_Tk_ends hpq hqk hHqne hHqnd hHqch hHqmem hHqlast hbpHq hHkne hHknd hHkch hHkmem hHx

/-- **Far Type-TH Elimination (Part 2, `j = k`, `p + 2 ≤ k`)**: `b_p ≁ u` for `u ∈ L_k \ {u_k}`. -/
private lemma no_far_TH_Lk (d : MinCaseAData ctx) (hjk_eq : d.j = ctx.k)
    {p : ℕ} (hp2 : p + 2 ≤ ctx.k) {u : α} (hu : u ∈ d.Lj) (huuj : u ≠ d.uj) :
    ¬ ctx.G.Adj (d.b p (by omega)) u := by
  intro hbpu
  have hclL : ∀ x ∈ d.Lj.toFinset, ∀ y ∈ d.Lj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Lj_clique hx hy hxy
  obtain ⟨HL, hHLne, hHLnd, hHLch, hHLmem, hHLh, hHLl⟩ := clique_chain_between_bj hclL
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem d.hLj_ne)) huuj
  have hHLlen : HL.length = d.Lj.length :=
    length_eq_of_nodup_mem_iff hHLnd d.Lj_nodup (fun v => by rw [hHLmem v, List.mem_toFinset])
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hjk_not_lt : ¬ d.j < ctx.k := by omega
  simp only [hjk_not_lt, ↓reduceIte] at htot; rw [hjk_eq] at htot
  have hsp : segSumLen d.Ts 0 (ctx.k - 1) = segSumLen d.Ts 0 p + segSumLen d.Ts (p + 1) (ctx.k - 1) :=
    segSumLen_split (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
  have hne_x : d.x p (by omega) ≠ d.x (ctx.k - 1) (by have := ctx.hk4; omega) := fun h => by
    have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega
  refine d.AR_cannot_miss_two hjk_eq (d.x_mem_X _ _) (d.x_mem_X _ _) hne_x
    (fun HR hHRne hHRnd hHRch hHRmem hzH => ?_)
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  let P1 := d.rng 0 p
  have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have h12 : (P1 ++ HL).IsChain ctx.G.Adj :=
    chain_app (d.rng_chain (Nat.zero_le _) (by omega)) hHLch hP1ne hHLne
      (by rw [d.rng_last (Nat.zero_le _) (by omega), hHLh]; exact hbpu)
  constructor
  · -- Kill `HR.last ~ x_p`
    intro hadj
    let P3 := d.rng (p + 1) (ctx.k - 1)
    let Q := P1 ++ HL ++ d.z :: (HR ++ d.x p (by omega) :: (P3 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀]))
    have hP3ne : P3 ≠ [] := d.rng_ne (by omega) (by omega)
    have h3 : (P3 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀]).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega))
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm, List.isChain_singleton _⟩)
        hP3ne (List.cons_ne_nil _ _)
        (by rw [d.rng_last (by omega) (by omega), List.head_cons]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
    have hR3 : (HR ++ d.x p (by omega) :: (P3 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀])).IsChain ctx.G.Adj :=
      chain_app_cons hHRch h3 hHRne (List.append_ne_nil_of_left_ne_nil hP3ne _) hadj
        (by rw [List.head_append_of_ne_nil hP3ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a p (by omega))
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 hR3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hHRne _)
        (by rw [List.getLast_append_of_ne_nil _ hHLne, hHLl]; exact d.adj_uj_z)
        (by rw [List.head_append_of_ne_nil hHRne]; exact hzH)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
      have hlen3 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
      simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_nil, hlen1, hlen3, hHLlen, hHRlen]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_right _ ((hHLmem _).mpr (List.mem_toFinset.mpr hvL)))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((hHRmem _).mpr hvR)))
      · by_cases hle : r ≤ p
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hvT))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hvT)))))
      · by_cases hrp : r = p
        · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        · by_cases hltp : r < p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
          · by_cases hrk1 : r = ctx.k - 1
            · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega))))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Kill `HR.last ~ x_{k-1}`
    intro hadj
    let P3 := (d.rng (p + 1) (ctx.k - 1)).reverse
    let Q := P1 ++ HL ++ d.z :: (HR ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P3 ++ [d.x p (by omega), ctx.r₀]))
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
    have h3 : (P3 ++ [d.x p (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
      chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega)))
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x p (by omega)).symm, List.isChain_singleton _⟩)
        hP3ne (List.cons_ne_nil _ _)
        (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_cons]; exact (d.adj_x_a p (by omega)).symm)
    have hR3 : (HR ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P3 ++ [d.x p (by omega), ctx.r₀])).IsChain ctx.G.Adj :=
      chain_app_cons hHRch h3 hHRne (List.append_ne_nil_of_left_ne_nil hP3ne _) hadj
        (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rng_last (by omega) (by omega)]
            exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm)
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 hR3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hHRne _)
        (by rw [List.getLast_append_of_ne_nil _ hHLne, hHLl]; exact d.adj_uj_z)
        (by rw [List.head_append_of_ne_nil hHRne]; exact hzH)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
      have hlen3 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
      simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_nil, List.length_reverse, hlen1, hlen3, hHLlen, hHRlen]; omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_right _ ((hHLmem _).mpr (List.mem_toFinset.mpr hvL)))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((hHRmem _).mpr hvR)))
      · by_cases hle : r ≤ p
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hvT))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hvT))))))
      · by_cases hrp : r = p
        · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
        · by_cases hltp : r < p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
          · by_cases hrk1 : r = ctx.k - 1
            · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega)))))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Far Type-TH Elimination (Part 3, `j < q < k`)**: `u_j ≁ u` for `u ∈ T_q \ {b_q}`. -/
private lemma no_far_TH_uj_Tq (d : MinCaseAData ctx)
    {q : ℕ} (hjq : d.j < q) (hqk : q < ctx.k)
    {u : α} (hu : u ∈ d.T q (by omega)) (hub : u ≠ d.b q (by omega)) :
    ¬ ctx.G.Adj d.uj u := by
  intro huju
  have hjk_lt : d.j < ctx.k := by omega
  have hclq : ∀ x ∈ (d.T q (by omega)).toFinset, ∀ y ∈ (d.T q (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.T_clique_ne_j (by omega) (by omega) hx hy hxy
  obtain ⟨Hq, hHqne, hHqnd, hHqch, hHqmem, hHqh, hHql⟩ := clique_chain_between_bj hclq
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
  have hHqlen : Hq.length = (d.T q (by omega)).length :=
    length_eq_of_nodup_mem_iff hHqnd (d.T_nodup q (by omega)) (fun v => by rw [hHqmem v, List.mem_toFinset])
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
  simp only [hjk_lt, ↓reduceIte] at htot
  have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
      (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
    split_ifs with h1j
    · exact d.segSumLen_add_head (by omega) (by omega)
    · have hj1eq : d.j - 1 = 0 := by omega
      rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
  have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
      (if d.j < q - 1 then segSumLen d.Ts (d.j + 1) (q - 1) else 0) + segSumLen d.Ts q ctx.k := by
    split_ifs with hlt
    · have hsp := segSumLen_split (Ts := d.Ts) (lo := d.j + 1) (m := q - 1) (hi := ctx.k)
        (by omega) (by omega) (by rw [d.Ts_len]; omega)
      have hstep : q - 1 + 1 = q := by omega
      rw [hstep] at hsp; exact hsp
    · have heq : d.j + 1 = q := by omega
      rw [heq, zero_add]
  refine d.Ak_cannot_miss_two hjk_lt (s₁ := d.z) (s₂ := d.x (q - 1) (by omega))
    (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega, d.x_mem_X (q - 1) (by omega)⟩))
    (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X (q - 1) (by omega)))
    (fun Hk hHkne hHknd hHkch hHkmem hHx => ?_)
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  let P2 := d.HtoTk Hq q Hk
  have hP2ne : P2 ≠ [] := d.HtoTk_ne hHqne hHkne
  have hP2ch : P2.IsChain ctx.G.Adj := d.HtoTk_chain hqk hHqne hHqch hHql hHkne hHkch hHx
  constructor
  · -- Kill `Hk.last ~ z`: `rngToL 0 ++ P2 ++ z :: (RtoRng (q-1) ++ [x_{q-1}, r₀])`
    intro hadj
    let P1 := d.rngToL 0
    let P3 := d.RtoRng (q - 1)
    let Q := P1 ++ P2 ++ d.z :: (P3 ++ [d.x (q - 1) (by omega), ctx.r₀])
    have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have hP3ne : P3 ≠ [] := d.HtoRng_ne d.hRj_ne
    have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
      chain_app (d.rngToL_H_chain (Nat.zero_le _) d.hLj_ne d.Lj_chain d.Lj_head) hP2ch hP1ne hP2ne
        (by rw [d.rngToL_H_last d.hLj_ne, d.HtoTk_head hqk hHqne hHkne, hHqh]; exact huju)
    have h3 : (P3 ++ [d.x (q - 1) (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
      chain_app (d.HtoRng_chain (by omega) (by omega) d.hRj_ne d.Rj_chain d.Rj_last)
        (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x (q - 1) (by omega)).symm, List.isChain_singleton _⟩)
        hP3ne (List.cons_ne_nil _ _)
        (by rw [d.HtoRng_last (by omega) (by omega) d.hRj_ne (fun _ => d.Rj_last), List.head_cons]; exact d.adj_b_x (q - 1) (by omega))
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoTk_last hHqne hHkne]; exact hadj)
        (by rw [List.head_append_of_ne_nil hP3ne, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rngToL_H_len (lo := 0) (HL := d.Lj) (Nat.zero_le _)
      have hlen2 := d.HtoTk_len (lo := q) hqk hHqlen hHklen
      have hlen3 := d.HtoRng_len (HR := d.Rj) (hi := q - 1) (by omega) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_nil, hlen1, hlen2, hlen3]
      split_ifs at hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_HR hvR)))
      · by_cases hltj : r < d.j
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (Nat.zero_le _) hltj hvT))
        · by_cases hltq : r < q
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))
          · by_cases hrq : r = q
            · subst hrq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_H hqk ((hHqmem _).mpr (List.mem_toFinset.mpr hvT))))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_Hk ((hHkmem _).mpr hvT)))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_T (by omega) (by omega) hvT))
      · by_cases hltj : r < d.j
        · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (Nat.zero_le _) hltj))
        · by_cases hrq1 : r = q - 1
          · have hxeq : d.x r hrk = d.x (q - 1) (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · by_cases hltq1 : r < q - 1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_x (by omega) hltq1 (by omega))))
            · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_x (by omega) hrk))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Kill `Hk.last ~ x_{q-1}`: `r₀ :: x_0 :: (rngToL 1 ++ P2 ++ x_{q-1} :: ((RtoRng (q-1)).rev ++ z :: T 0))`
    intro hadj
    let P1 := d.rngToL 1
    let P3 := (d.RtoRng (q - 1)).reverse
    let Q := ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P1 ++ P2 ++ d.x (q - 1) (by omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _)))
    have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne d.hRj_ne)
    have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
      chain_app (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) hP2ch hP1ne hP2ne
        (by rw [d.rngToL_H_last d.hLj_ne, d.HtoTk_head hqk hHqne hHkne, hHqh]; exact huju)
    have h3 : (P3 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
      chain_app_cons (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) d.hRj_ne d.Rj_chain d.Rj_last))
        (d.T_chain 0 (Nat.zero_le _)) hP3ne (d.T_ne 0 (Nat.zero_le _))
        (by rw [List.getLast_reverse, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp.symm) d.a0_adj_z.symm
    have h123 : (P1 ++ P2 ++ d.x (q - 1) (by omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj :=
      chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, d.HtoTk_last hHqne hHkne]; exact hadj)
        (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.HtoRng_last (by omega) (by omega) d.hRj_ne (fun _ => d.Rj_last)]
            exact (d.adj_b_x (q - 1) (by omega)).symm)
    have hQch : Q.IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _) _)
          (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne _),
              List.head_append_of_ne_nil hP1ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]
              exact d.adj_x_a 0 (by have := ctx.hk4; omega)) h123⟩
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      have hlen2 := d.HtoTk_len (lo := q) hqk hHqlen hHklen
      have hlen3 := d.HtoRng_len (HR := d.Rj) (hi := q - 1) (by omega) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR hvR))))))
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hr0 : r = 0
        · subst hr0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hvT)))
        · by_cases hltj : r < d.j
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT))
          · by_cases hltq : r < q
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT))))
            · by_cases hrq : r = q
              · subst hrq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_H hqk ((hHqmem _).mpr (List.mem_toFinset.mpr hvT))))
              · by_cases hrkeq : r = ctx.k
                · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_Hk ((hHkmem _).mpr hvT)))
                · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_T (by omega) (by omega) hvT))
      · by_cases hr0 : r = 0
        · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          by_cases hltj : r < d.j
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj))
          · by_cases hrq1 : r = q - 1
            · have hxeq : d.x r hrk = d.x (q - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq1 : r < q - 1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hltq1 (by omega)))))
              · exact List.mem_append_left _ (List.mem_append_right _ (d.mem_HtoTk_of_x (by omega) hrk))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Far Type-TH Elimination (Part 4, `j < k`)**: `u_j ≁ u` for `u ∈ T_k \ {b_k}`. -/
private lemma no_far_TH_uj_Tk (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {u : α} (hu : u ∈ d.T ctx.k le_rfl) (hub : u ≠ d.b ctx.k le_rfl) :
    ¬ ctx.G.Adj d.uj u := by
  intro huju
  have hclk : ∀ x ∈ (d.T ctx.k le_rfl).toFinset, ∀ y ∈ (d.T ctx.k le_rfl).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Tk_clique hjk_lt hx hy hxy
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, _⟩ := clique_chain_between_bj hclk
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) (fun v => by rw [hHkmem v, List.mem_toFinset])
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
  simp only [hjk_lt, ↓reduceIte] at htot
  have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
      (if d.j < ctx.k - 1 then segSumLen d.Ts (d.j + 1) (ctx.k - 1) else 0) + (d.T ctx.k le_rfl).length := by
    split_ifs with hlt
    · exact d.segSumLen_add_last (by omega) le_rfl
    · have heq : d.j + 1 = ctx.k := by omega
      rw [heq, segSumLen_singleton (by rw [d.Ts_len]; omega), zero_add]; rfl
  let P1 := Hk.reverse
  let P2 := d.Lj.reverse
  let P3 := (d.rng 0 (d.j - 1)).reverse
  let P4 := d.RtoRng (ctx.k - 1)
  let Q := P1 ++ P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ d.z :: (P4 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀]))
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr hHkne
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
  have hP4ne : P4 ≠ [] := d.HtoRng_ne d.hRj_ne
  have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
    chain_app (isChain_reverse_of hHkch) (isChain_reverse_of d.Lj_chain) hP1ne hP2ne
      (by rw [List.getLast_reverse, hHkh, List.head_reverse]; exact huju.symm)
  have h4 : (P4 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀]).IsChain ctx.G.Adj :=
    chain_app (d.HtoRng_chain (by omega) (by omega) d.hRj_ne d.Rj_chain d.Rj_last)
      (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm, List.isChain_singleton _⟩)
      hP4ne (List.cons_ne_nil _ _)
      (by rw [d.HtoRng_last (by omega) (by omega) d.hRj_ne (fun _ => d.Rj_last), List.head_cons]
          exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
  have h34 : (P3 ++ d.z :: (P4 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀])).IsChain ctx.G.Adj :=
    chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h4 hP3ne
      (List.append_ne_nil_of_left_ne_nil hP4ne _)
      (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
      (by rw [List.head_append_of_ne_nil hP4ne, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp)
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons h12 h34 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ ?_
    · rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_reverse, d.Lj_head]
      have hxa := d.adj_x_a (d.j - 1) (by omega)
      have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
      rw [heq] at hxa; exact hxa.symm
    · rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
      exact (d.adj_b_x (d.j - 1) (by omega)).symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hlen3 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
    have hlen4 := d.HtoRng_len (HR := d.Rj) (hi := ctx.k - 1) (by omega) (by omega)
    simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_nil, List.length_reverse, hHklen, hlen3, hlen4]
    split_ifs at hjk_sp ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvL))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (d.mem_HtoRng_of_HR hvR)))))
    · by_cases hltj : r < d.j
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT))))
      · by_cases hrkeq : r = ctx.k
        · subst hrkeq; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr ((hHkmem _).mpr (List.mem_toFinset.mpr hvT))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))))
    · by_cases hrj1 : r = d.j - 1
      · have hxeq : d.x r hrk = d.x (d.j - 1) (by omega) := by unfold CaseAData.x; congr 1
        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
      · by_cases hltj1 : r < d.j - 1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltj1))))
        · by_cases hrk1 : r = ctx.k - 1
          · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (d.mem_HtoRng_of_x (by omega) (by omega) (by omega))))))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Far Type-TH Elimination (Part 5, `j < k`)**: `b₀ ≁ u` for `u ∈ T_k \ {b_k}`. -/
private lemma no_far_TH_b0_Tk (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {u : α} (hu : u ∈ d.T ctx.k le_rfl) (hub : u ≠ d.b ctx.k le_rfl) :
    ¬ ctx.G.Adj (d.b 0 (Nat.zero_le _)) u := by
  intro hb0u
  have hclk : ∀ x ∈ (d.T ctx.k le_rfl).toFinset, ∀ y ∈ (d.T ctx.k le_rfl).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Tk_clique hjk_lt hx hy hxy
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, _⟩ := clique_chain_between_bj hclk
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) (fun v => by rw [hHkmem v, List.mem_toFinset])
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
  simp only [hjk_lt, ↓reduceIte] at htot
  have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
      (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
    split_ifs with h1j
    · exact d.segSumLen_add_head (by omega) (by omega)
    · have hj1eq : d.j - 1 = 0 := by omega
      rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
  have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
      (if d.j < ctx.k - 1 then segSumLen d.Ts (d.j + 1) (ctx.k - 1) else 0) + (d.T ctx.k le_rfl).length := by
    split_ifs with hlt
    · exact d.segSumLen_add_last (by omega) le_rfl
    · have heq : d.j + 1 = ctx.k := by omega
      rw [heq, segSumLen_singleton (by rw [d.Ts_len]; omega), zero_add]; rfl
  let P1 := Hk.reverse
  let P2 := (d.T 0 (Nat.zero_le _)).reverse
  let P3 := d.RtoRng (ctx.k - 1)
  let P4 := d.rngToL 1
  let Q := P1 ++ P2 ++ d.z :: (P3 ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P4)
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr hHkne
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))
  have hP3ne : P3 ≠ [] := d.HtoRng_ne d.hRj_ne
  have hP4ne : P4 ≠ [] := d.rngToL_H_ne d.hLj_ne
  have h12 : (P1 ++ P2).IsChain ctx.G.Adj :=
    chain_app (isChain_reverse_of hHkch) (isChain_reverse_of (d.T_chain 0 (Nat.zero_le _))) hP1ne hP2ne
      (by rw [List.getLast_reverse, hHkh, List.head_reverse]; exact hb0u.symm)
  have h34 : (P3 ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P4).IsChain ctx.G.Adj := by
    refine chain_app_cons (d.HtoRng_chain (by omega) (by omega) d.hRj_ne d.Rj_chain d.Rj_last) ?_ hP3ne (List.cons_ne_nil _ _)
      (by rw [d.HtoRng_last (by omega) (by omega) d.hRj_ne (fun _ => d.Rj_last)]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
      (d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm
    exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
      isChain_cons_of_head hP4ne
        (by rw [d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
        (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head)⟩
  have hQch : Q.IsChain ctx.G.Adj :=
    chain_app_cons h12 h34 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
      (by rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_reverse]; exact d.a0_adj_z)
      (by rw [List.head_append_of_ne_nil hP3ne, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp)
  have hQlen : Q.length ≤ Fintype.card α := by
    have hlen3 := d.HtoRng_len (HR := d.Rj) (hi := ctx.k - 1) (by omega) (by omega)
    have hlen4 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
    simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse, hHklen, hlen3, hlen4]
    have := ctx.hk4
    split_ifs at h0j hjk_sp ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_HL hvL))))))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_HR hvR)))
    · by_cases hr0 : r = 0
      · subst hr0; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hvT))
      · by_cases hltj : r < d.j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_T (by omega) hltj hvT))))))
        · by_cases hrkeq : r = ctx.k
          · subst hrkeq; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr ((hHkmem _).mpr (List.mem_toFinset.mpr hvT))))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))
    · by_cases hr0 : r = 0
      · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      · by_cases hltj : r < d.j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_x (by omega) hltj))))))
        · by_cases hrk1 : r = ctx.k - 1
          · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_HtoRng_of_x (by omega) (by omega) (by omega))))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- If neither `HasAdjTH 0` nor `HasZ2` holds, then `T₀` is completely isolated in `G - S^*`! -/
private lemma T0_isolated_of_no_adj0_no_Z2 (d : MinCaseAData ctx)
    (hno0 : ¬ d.HasAdjTH 0 (by have := ctx.hk4; omega)) (hnoZ2 : ¬ d.HasZ2)
    {u w : α} (hu : u ∈ d.T 0 (Nat.zero_le _)) (hadj : ctx.G.Adj u w) :
    w ∈ d.Sstar ∨ w ∈ d.T 0 (Nat.zero_le _) := by
  have hcl0 : ∀ x ∈ (d.T 0 (Nat.zero_le _)).toFinset, ∀ y ∈ (d.T 0 (Nat.zero_le _)).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.T0_clique hx hy hxy
  rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨q, hqk, hqj, hvT⟩ | ⟨r, hrk, rfl⟩
  · exact (d.not_adj_r0_T (Nat.zero_le _) hu hadj.symm).elim
  · exact Or.inl (Finset.mem_insert_self _ _)
  · by_cases hwuj : w = d.uj
    · subst hwuj; exact (d.huj_T0 u hu hadj.symm).elim
    · by_cases hub0 : u = d.b 0 (Nat.zero_le _)
      · subst hub0
        by_cases hj1 : d.j = 1
        · have h01 : 0 + 1 = d.j := by omega
          exact (hno0 (by simp only [HasAdjTH, h01, ↓reduceDIte]; exact ⟨w, hvL, hwuj, hadj⟩)).elim
        · by_cases hjk_lt : d.j < ctx.k
          · obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hvL hwuj
            exact (d.no_far_TH_mid (p := 0) (q := d.j) (by have := d.hj1; omega) hjk_lt
              hHjne hHjnd hHjch hHjmem hHjl (by rw [hHjh]; exact hadj)).elim
          · exact (d.no_far_TH_Lk (by have := d.hjk; omega) (p := 0) (by have := ctx.hk4; omega) hvL hwuj hadj).elim
      · obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl0
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub0
        obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hvL hwuj
        exact (d.not_adj_hamHead0_hamHead hH0ne hH0nd hH0ch (fun v => by rw [hH0mem v, List.mem_toFinset]) hH0l
          d.hj1 d.hjk hHjne hHjnd hHjch hHjmem hHjl (by rw [hH0h, hHjh]; exact hadj)).elim
  · by_cases hwbj : w = d.b d.j d.hjk
    · subst hwbj
      by_cases hub0 : u = d.b 0 (Nat.zero_le _)
      · subst hub0
        exact ((ctx.I_R_not_adj d.hP).2 0 (by rw [d.Ts_len]; omega) d.j (by rw [d.Ts_len]; have := d.hjk; omega) hadj).elim
      · have huA := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hu hub0
        exact ((ctx.front_nonlast_not_adj_last_pos d.hP huA d.hj1 d.hjk).1 hadj).elim
    · have hclR : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.Rj_clique hx hy hxy
      obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hclR
        (List.mem_toFinset.mpr hvR) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
      have hHRl' : HR.getLast hHRne = d.b d.j d.hjk := hHRl.trans d.Rj_last
      by_cases hub0 : u = d.b 0 (Nat.zero_le _)
      · subst hub0
        exact (d.IL_plus_not_adj_b_lt_j hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
          (r := 0) (by have := d.hj1; omega) (by rw [hHRh]; exact hadj.symm)).elim
      · by_cases hua0 : u = d.a 0 (Nat.zero_le _)
        · subst hua0; exact (hnoZ2 ⟨w, hvR, hwbj, hadj⟩).elim
        · exact (d.T0_ne_a0_not_adj_HR_head hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
            hu hua0 (by rw [hHRh]; exact hadj)).elim
  · by_cases hq0 : q = 0
    · subst hq0; exact Or.inr hvT
    · by_cases hwbq : w = d.b q hqk
      · subst hwbq
        by_cases hub0 : u = d.b 0 (Nat.zero_le _)
        · subst hub0
          exact ((ctx.I_R_not_adj d.hP).2 0 (by rw [d.Ts_len]; omega) q (by rw [d.Ts_len]; omega) hadj).elim
        · have huA := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hu hub0
          exact ((ctx.front_nonlast_not_adj_last_pos d.hP huA (by omega) hqk).1 hadj).elim
      · have hclq : ∀ x ∈ (d.T q hqk).toFinset, ∀ y ∈ (d.T q hqk).toFinset, x ≠ y → ctx.G.Adj x y :=
          fun x hx y hy hxy => d.T_clique_ne_j hqk hqj hx hy hxy
        obtain ⟨Hq, hHqne, hHqnd, hHqch, hHqmem, hHqh, hHql⟩ := clique_chain_between_bj hclq
          (List.mem_toFinset.mpr hvT) (List.mem_toFinset.mpr (List.getLast_mem _)) hwbq
        by_cases hub0 : u = d.b 0 (Nat.zero_le _)
        · subst hub0
          by_cases hq1 : q = 1
          · subst hq1
            have hne1 : ¬ (0 + 1 = d.j) := by omega
            exact (hno0 (by simp only [HasAdjTH, hne1, ↓reduceDIte]; exact ⟨w, hvT, hwbq, hadj⟩)).elim
          · by_cases hqlt : q < ctx.k
            · exact (d.no_far_TH_mid (p := 0) (q := q) (by omega) hqlt hHqne hHqnd hHqch
                (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql (by rw [hHqh]; exact hadj)).elim
            · have hqkeq : q = ctx.k := by omega
              subst hqkeq
              exact (d.no_far_TH_b0_Tk (by have := d.hjk; omega) hvT hwbq hadj).elim
        · obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl0
            (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hub0
          exact (d.not_adj_hamHead0_hamHead hH0ne hH0nd hH0ch (fun v => by rw [hH0mem v, List.mem_toFinset]) hH0l
            (by omega) hqk hHqne hHqnd hHqch (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql
            (by rw [hH0h, hHqh]; exact hadj)).elim
  · exact Or.inl (Finset.mem_insert_of_mem (d.x_mem_X r hrk))

/-- **Far Type-TH Elimination (Part 6, `1 ≤ p ≤ k - 2`, `j < k`)**: `b_p ≁ u` for `u ∈ T_k \ {b_k}`! -/
private lemma no_far_TH_bp_Tk (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p + 2 ≤ ctx.k)
    {u : α} (hu : u ∈ d.T ctx.k le_rfl) (hub : u ≠ d.b ctx.k le_rfl) :
    ¬ ctx.G.Adj (d.b p (by omega)) u := by
  classical
  intro hbpu
  -- Step 1: `u = a_k` (since `T_k \ {a_k}` has neighborhood inside `insert a_k S^*`)
  have huak : u = d.a ctx.k le_rfl := by
    by_contra hne
    have hmem := d.Tk_erase_ak_nhbd_subset hjk_lt (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hu⟩) hbpu.symm
      (fun h => d.T_disj (by omega) le_rfl (by omega) (List.getLast_mem _) (List.mem_toFinset.mp (Finset.mem_of_mem_erase h)))
    rcases Finset.mem_insert.mp hmem with heq | hS
    · have hbp_in : d.b p (by omega) ∈ d.T ctx.k le_rfl :=
        heq.symm ▸ (List.head_mem (d.T_ne ctx.k le_rfl) : d.a ctx.k le_rfl ∈ d.T ctx.k le_rfl)
      exact d.T_disj (i₁ := p) (i₂ := ctx.k) (by omega) le_rfl (by omega) (List.getLast_mem _) hbp_in
    · rcases Finset.mem_insert.mp hS with heq | hX
      · by_cases hpj : p = d.j
        · subst hpj; exact d.z_not_mem_Rj (heq ▸ d.Rj_last ▸ List.getLast_mem d.hRj_ne)
        · have hz_in : d.z ∈ d.T d.j d.hjk := by rw [d.Tj_split]; simp
          have hbp_in : d.b p (by omega) ∈ d.T d.j d.hjk := heq.symm ▸ hz_in
          exact d.T_disj (i₁ := p) (i₂ := d.j) (by omega) d.hjk hpj (List.getLast_mem _) hbp_in
      · exact (d.T_not_X_ne_r0 (by omega) (List.getLast_mem _)).1 hX
  subst huak
  have hTk_len2 : 2 ≤ (d.T ctx.k le_rfl).length := by
    rcases d.T_dich le_rfl with ⟨_, h2⟩ | ⟨y, _, hTky⟩
    · exact h2
    · exfalso; apply hub; unfold CaseAData.a CaseAData.b; simp [hTky]
  have hTkU : ∀ v ∈ d.T ctx.k le_rfl, v ∈ ctx.U := d.T_mem_U_of_len2 le_rfl hTk_len2
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  have hsp_pk : segSumLen d.Ts 0 ctx.k =
      segSumLen d.Ts 0 p + segSumLen d.Ts (p + 1) (ctx.k - 1) + (d.T ctx.k le_rfl).length := by
    have h1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p) (hi := ctx.k - 1) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have h2 := d.segSumLen_add_last (lo := 0) (hi := ctx.k) (by have := ctx.hk4; omega) le_rfl
    rw [h2, h1]
  -- Step 2: `b_p ~ a_k` kills BOTH `x_p` and `x_{k-1}` on EVERY `v ∈ T_k \ {a_k}`!
  have hTk_miss : ∀ v ∈ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl),
      ¬ ctx.G.Adj v (d.x p (by omega)) ∧ ¬ ctx.G.Adj v (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) := by
    intro v hv
    have ⟨hvak, hvT⟩ := Finset.mem_erase.mp hv
    obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl, _, _⟩ :=
      d.exists_withTk_tail_keeping_head hjk_lt (List.mem_toFinset.mp hvT) hvak
    have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
      length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
    let P1 := d.rng 0 p
    have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
    have h12 : (P1 ++ Hk).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (Nat.zero_le _) (by omega)) hHkch hP1ne hHkne
        (by rw [d.rng_last (Nat.zero_le _) (by omega), hHkh]; exact hbpu)
    constructor
    · intro hadj
      let P3 := d.rng (p + 1) (ctx.k - 1)
      let Q := P1 ++ Hk ++ d.x p (by omega) :: (P3 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀])
      have hP3ne : P3 ≠ [] := d.rng_ne (by omega) (by omega)
      have h3 : (P3 ++ [d.x (ctx.k - 1) (by have := ctx.hk4; omega), ctx.r₀]).IsChain ctx.G.Adj :=
        chain_app (d.rng_chain (by omega) (by omega))
          (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm, List.isChain_singleton _⟩)
          hP3ne (List.cons_ne_nil _ _)
          (by rw [d.rng_last (by omega) (by omega), List.head_cons]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
      have hQch : Q.IsChain ctx.G.Adj :=
        chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.getLast_append_of_ne_nil _ hHkne, hHkl]; exact hadj)
          (by rw [List.head_append_of_ne_nil hP3ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a p (by omega))
      have hQlen : Q.length ≤ Fintype.card α := by
        have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
        have hlen3 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
        simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_nil, hlen1, hlen3, hHklen]; omega
      have hQcov : ∀ w, w ∈ Q := by
        intro w
        have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
          intro r hrk hwT
          by_cases hle : r ≤ p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hwT))
          · by_cases hrkeq : r = ctx.k
            · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ ((hHkmem _).mpr hwT))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT)))
        rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem r hrk hvT
        · by_cases hrp : r = p
          · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
          · by_cases hltp : r < p
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
            · by_cases hrk1 : r = ctx.k - 1
              · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · intro hadj
      let P3 := (d.rng (p + 1) (ctx.k - 1)).reverse
      let Q := P1 ++ Hk ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P3 ++ [d.x p (by omega), ctx.r₀])
      have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
      have h3 : (P3 ++ [d.x p (by omega), ctx.r₀]).IsChain ctx.G.Adj :=
        chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega)))
          (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x p (by omega)).symm, List.isChain_singleton _⟩)
          hP3ne (List.cons_ne_nil _ _)
          (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_cons]; exact (d.adj_x_a p (by omega)).symm)
      have hQch : Q.IsChain ctx.G.Adj :=
        chain_app_cons h12 h3 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.getLast_append_of_ne_nil _ hHkne, hHkl]; exact hadj)
          (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rng_last (by omega) (by omega)]
              exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm)
      have hQlen : Q.length ≤ Fintype.card α := by
        have hlen1 := d.rng_len (lo := 0) (hi := p) (Nat.zero_le _) (by omega)
        have hlen3 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
        simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_nil, List.length_reverse, hlen1, hlen3, hHklen]; omega
      have hQcov : ∀ w, w ∈ Q := by
        intro w
        have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
          intro r hrk hwT
          by_cases hle : r ≤ p
          · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hle hwT))
          · by_cases hrkeq : r = ctx.k
            · subst hrkeq; exact List.mem_append_left _ (List.mem_append_right _ ((hHkmem _).mpr hwT))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT))))
        rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
        · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
        · exact hTmem r hrk hvT
        · by_cases hrp : r = p
          · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · by_cases hltp : r < p
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp))
            · by_cases hrk1 : r = ctx.k - 1
              · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega)))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  -- Helper: if `T_k \ {a_k}` misses one more vertex `s ∈ S^* \ {x_p, x_{k-1}}`, contradiction!
  have hkill_extra : ∀ s ∈ d.Sstar, s ≠ d.x p (by omega) → s ≠ d.x (ctx.k - 1) (by have := ctx.hk4; omega) →
      (∀ v ∈ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl), ¬ ctx.G.Adj v s) → False := by
    intro s hsS hsxp hsxk1 hmiss_s
    let A := (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl)
    have hAne : A.Nonempty := ⟨d.b ctx.k le_rfl, Finset.mem_erase.mpr ⟨hub.symm, List.mem_toFinset.mpr (List.getLast_mem _)⟩⟩
    have hAU : A ⊆ ctx.U := fun v hv => hTkU v (List.mem_toFinset.mp (Finset.mem_of_mem_erase hv))
    have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
    have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ v ∈ A, ctx.G.Adj v w) ⊆
        insert (d.a ctx.k le_rfl) (((d.Sstar.erase (d.x p (by omega))).erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega))).erase s) := by
      intro w hw
      obtain ⟨hwA, v, hvA, hvw⟩ := (Finset.mem_filter.mp hw).2
      rcases Finset.mem_insert.mp (d.Tk_erase_ak_nhbd_subset hjk_lt hvA hvw hwA) with rfl | hwS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hmiss_s v hvA (h ▸ hvw),
          Finset.mem_erase.mpr ⟨fun h => (hTk_miss v hvA).2 (h ▸ hvw),
            Finset.mem_erase.mpr ⟨fun h => (hTk_miss v hvA).1 (h ▸ hvw), hwS⟩⟩⟩)
    have hne_pk : d.x (ctx.k - 1) (by have := ctx.hk4; omega) ≠ d.x p (by omega) := fun h => by
      have := d.x_inj (by have := ctx.hk4; omega) (by omega) h; omega
    have hx1 : d.x p (by omega) ∈ d.Sstar := Finset.mem_insert_of_mem (d.x_mem_X _ _)
    have hx2 : d.x (ctx.k - 1) (by have := ctx.hk4; omega) ∈ d.Sstar.erase (d.x p (by omega)) :=
      Finset.mem_erase.mpr ⟨hne_pk, Finset.mem_insert_of_mem (d.x_mem_X _ _)⟩
    have hs3 : s ∈ (d.Sstar.erase (d.x p (by omega))).erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) :=
      Finset.mem_erase.mpr ⟨hsxk1, Finset.mem_erase.mpr ⟨hsxp, hsS⟩⟩
    have hScard : d.Sstar.card = ctx.k + 1 := by
      rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
    have hcard := (hge.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le _ _)
    rw [Finset.card_erase_of_mem hs3, Finset.card_erase_of_mem hx2, Finset.card_erase_of_mem hx1, hScard] at hcard
    have := ctx.hk4; omega
  -- Step 3: Split on `HasAdjTH 0`, `HasZ2`, or neither (`T₀` isolated and misses `x_p, x_{k-1}`)!
  by_cases h0 : d.HasAdjTH 0 (by have := ctx.hk4; omega)
  · refine hkill_extra (d.x 0 (by have := ctx.hk4; omega)) (Finset.mem_insert_of_mem (d.x_mem_X _ _))
      (fun h => by have := d.x_inj (by have := ctx.hk4; omega) (by omega) h; omega)
      (fun h => by have := d.x_inj (by have := ctx.hk4; omega) (by have := ctx.hk4; omega) h; have := ctx.hk4; omega)
      (fun v hv => ?_)
    have ⟨hvak, hvT⟩ := Finset.mem_erase.mp hv
    obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, _, hHkl, hHx, _⟩ :=
      d.exists_withTk_tail_keeping_head hjk_lt (List.mem_toFinset.mp hvT) hvak
    simpa only [hHkl] using d.adjTH_miss_Tk_end (r := 0) (by have := ctx.hk4; omega) h0 hHkne hHknd hHkch hHkmem hHx
  · by_cases hZ2 : d.HasZ2
    · refine hkill_extra d.z (Finset.mem_insert_self _ _)
        (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X _ _))
        (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X _ _))
        (fun v hv => ?_)
      have ⟨hvak, hvT⟩ := Finset.mem_erase.mp hv
      obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, _, hHkl, hHx, _⟩ :=
        d.exists_withTk_tail_keeping_head hjk_lt (List.mem_toFinset.mp hvT) hvak
      simpa only [hHkl] using d.Z_head_miss_gt_end (Or.inr hZ2) hjk_lt le_rfl hHkne hHknd hHkch hHkmem hHx
    · -- Neither `HasAdjTH 0` nor `HasZ2`: `N(T₀) ⊆ S^* \ {x_p, x_{k-1}}` (card ≤ k - 1)!
      have h0p : segSumLen d.Ts 0 p = (d.T 0 (Nat.zero_le _)).length + segSumLen d.Ts 1 p := by
        have h := d.segSumLen_add_head (lo := 0) (hi := p) (by omega) (by omega)
        simpa only [Nat.zero_add] using h
      have hT0_miss : ∀ v ∈ d.T 0 (Nat.zero_le _),
          ¬ ctx.G.Adj v (d.x p (by omega)) ∧ ¬ ctx.G.Adj v (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) := by
        intro v hv
        by_cases hvb0 : v = d.b 0 (Nat.zero_le _)
        · subst hvb0
          let P3 := d.rng 1 p ++ d.T ctx.k le_rfl
          have hP3ne : P3 ≠ [] := List.append_ne_nil_of_left_ne_nil (d.rng_ne hp1 (by omega)) _
          have hP3ch : P3.IsChain ctx.G.Adj :=
            chain_app (d.rng_chain hp1 (by omega)) (d.T_chain ctx.k le_rfl)
              (d.rng_ne hp1 (by omega)) (d.T_ne ctx.k le_rfl)
              (by rw [d.rng_last hp1 (by omega)]; exact hbpu)
          constructor
          · -- `b₀ ~ x_p`: `T 0 ++ x_p :: (rng (p+1) (k-1) ++ x_{k-1} :: r₀ :: x_0 :: P3)`
            intro hadj
            let P1 := d.rng (p + 1) (ctx.k - 1)
            let Q := d.T 0 (Nat.zero_le _) ++ d.x p (by omega) :: (P1 ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P3)
            have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
            have hMid : (P1 ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P3).IsChain ctx.G.Adj := by
              refine chain_app_cons (d.rng_chain (by omega) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _)
                (by rw [d.rng_last (by omega) (by omega)]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
                (d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm
              exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
                isChain_cons_of_head hP3ne
                  (by rw [List.head_append_of_ne_nil (d.rng_ne hp1 (by omega)), d.rng_head hp1 (by omega)]
                      exact d.adj_x_a 0 (by have := ctx.hk4; omega)) hP3ch⟩
            have hQch : Q.IsChain ctx.G.Adj :=
              chain_app_cons (d.T_chain 0 (Nat.zero_le _)) hMid (d.T_ne 0 (Nat.zero_le _))
                (List.append_ne_nil_of_left_ne_nil hP1ne _) hadj
                (by rw [List.head_append_of_ne_nil hP1ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a p (by omega))
            have hQlen : Q.length ≤ Fintype.card α := by
              have hlen1 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
              have hlen3 := d.rng_len (lo := 1) (hi := p) hp1 (by omega)
              simp only [Q, P1, P3, List.length_append, List.length_cons, hlen1, hlen3]; omega
            have hQcov : ∀ w, w ∈ Q := by
              intro w
              have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
                intro r hrk hwT
                by_cases hr0 : r = 0
                · subst hr0; exact List.mem_append_left _ hwT
                · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                  by_cases hrp : r ≤ p
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (d.mem_rng_of_T hp1 (by omega) hrk (by omega) hrp hwT)))))
                  · by_cases hrkeq : r = ctx.k
                    · subst hrkeq; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hwT))))
                    · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT)
              rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
              · exact hTmem r hrk hvT
              · by_cases hrp : r = p
                · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                  by_cases hr0 : r = 0
                  · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                    rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · by_cases hltp : r < p
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_left _ (d.mem_rng_of_x hp1 (by omega) hrk (by omega) hltp)))))
                    · by_cases hrk1 : r = ctx.k - 1
                      · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                      · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega))
            exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
          · -- `b₀ ~ x_{k-1}`: `T 0 ++ x_{k-1} :: ((rng (p+1) (k-1)).rev ++ x_p :: r₀ :: x_0 :: P3)`
            intro hadj
            let P1 := (d.rng (p + 1) (ctx.k - 1)).reverse
            let Q := d.T 0 (Nat.zero_le _) ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P1 ++ d.x p (by omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P3)
            have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
            have hMid : (P1 ++ d.x p (by omega) :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: P3).IsChain ctx.G.Adj := by
              refine chain_app_cons (isChain_reverse_of (d.rng_chain (by omega) (by omega))) ?_ hP1ne (List.cons_ne_nil _ _)
                (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega)]; exact (d.adj_x_a p (by omega)).symm)
                (d.r0_adj_x p (by omega)).symm
              exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
                isChain_cons_of_head hP3ne
                  (by rw [List.head_append_of_ne_nil (d.rng_ne hp1 (by omega)), d.rng_head hp1 (by omega)]
                      exact d.adj_x_a 0 (by have := ctx.hk4; omega)) hP3ch⟩
            have hQch : Q.IsChain ctx.G.Adj :=
              chain_app_cons (d.T_chain 0 (Nat.zero_le _)) hMid (d.T_ne 0 (Nat.zero_le _))
                (List.append_ne_nil_of_left_ne_nil hP1ne _) hadj
                (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (by omega) (by omega)]
                    exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm)
            have hQlen : Q.length ≤ Fintype.card α := by
              have hlen1 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
              have hlen3 := d.rng_len (lo := 1) (hi := p) hp1 (by omega)
              simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen3]; omega
            have hQcov : ∀ w, w ∈ Q := by
              intro w
              have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
                intro r hrk hwT
                by_cases hr0 : r = 0
                · subst hr0; exact List.mem_append_left _ hwT
                · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                  by_cases hrp : r ≤ p
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (d.mem_rng_of_T hp1 (by omega) hrk (by omega) hrp hwT)))))
                  · by_cases hrkeq : r = ctx.k
                    · subst hrkeq; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hwT))))
                    · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT))
              rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
              · exact hTmem r hrk hvT
              · by_cases hrk1 : r = ctx.k - 1
                · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
                  by_cases hr0 : r = 0
                  · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                    rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · by_cases hltp : r < p
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_left _ (d.mem_rng_of_x hp1 (by omega) hrk (by omega) hltp)))))
                    · by_cases hrp : r = p
                      · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
                        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega)))
            exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
        · -- `v ∈ T₀ \ {b₀}`: Ham path `H0` of `T₀` from `v` to `b₀`!
          have hcl0 : ∀ x ∈ (d.T 0 (Nat.zero_le _)).toFinset, ∀ y ∈ (d.T 0 (Nat.zero_le _)).toFinset, x ≠ y → ctx.G.Adj x y :=
            fun x hx y hy hxy => d.T0_clique hx hy hxy
          obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl0
            (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr (List.getLast_mem _)) hvb0
          have hH0len : H0.length = (d.T 0 (Nat.zero_le _)).length :=
            length_eq_of_nodup_mem_iff hH0nd (d.T_nodup 0 (Nat.zero_le _)) (fun w => by rw [hH0mem w, List.mem_toFinset])
          let P3 := H0 ++ d.x 0 (by have := ctx.hk4; omega) :: (d.rng 1 p ++ d.T ctx.k le_rfl)
          have hP3ne : P3 ≠ [] := List.append_ne_nil_of_left_ne_nil hH0ne _
          have hP3ch : P3.IsChain ctx.G.Adj :=
            chain_app_cons hH0ch
              (chain_app (d.rng_chain hp1 (by omega)) (d.T_chain ctx.k le_rfl)
                (d.rng_ne hp1 (by omega)) (d.T_ne ctx.k le_rfl)
                (by rw [d.rng_last hp1 (by omega)]; exact hbpu))
              hH0ne (List.append_ne_nil_of_left_ne_nil (d.rng_ne hp1 (by omega)) _)
              (by rw [hH0l]; exact d.adj_b_x 0 (by have := ctx.hk4; omega))
              (by rw [List.head_append_of_ne_nil (d.rng_ne hp1 (by omega)), d.rng_head hp1 (by omega)]
                  exact d.adj_x_a 0 (by have := ctx.hk4; omega))
          constructor
          · -- `v ~ x_p`: `r₀ :: x_{k-1} :: ((rng (p+1) (k-1)).rev ++ x_p :: P3)`
            intro hadj
            let P1 := (d.rng (p + 1) (ctx.k - 1)).reverse
            let Q := ctx.r₀ :: d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P1 ++ d.x p (by omega) :: P3)
            have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))
            have hQch : Q.IsChain ctx.G.Adj :=
              List.isChain_cons_cons.mpr ⟨d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega),
                isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
                  (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (by omega) (by omega)]
                      exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm)
                  (chain_app_cons (isChain_reverse_of (d.rng_chain (by omega) (by omega))) hP3ch hP1ne hP3ne
                    (by rw [List.getLast_reverse, d.rng_head (by omega) (by omega)]; exact (d.adj_x_a p (by omega)).symm)
                    (by rw [List.head_append_of_ne_nil hH0ne, hH0h]; exact hadj.symm))⟩
            have hQlen : Q.length ≤ Fintype.card α := by
              have hlen1 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
              have hlen2 := d.rng_len (lo := 1) (hi := p) hp1 (by omega)
              simp only [Q, P1, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hH0len]; omega
            have hQcov : ∀ w, w ∈ Q := by
              intro w
              have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
                intro r hrk hwT
                refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                by_cases hr0 : r = 0
                · subst hr0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((hH0mem _).mpr (List.mem_toFinset.mpr hwT))))
                · by_cases hrp : r ≤ p
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (d.mem_rng_of_T hp1 (by omega) hrk (by omega) hrp hwT)))))
                  · by_cases hrkeq : r = ctx.k
                    · subst hrkeq; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hwT))))
                    · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT))
              rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
              · exact List.mem_cons_self
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
              · exact hTmem r hrk hvT
              · by_cases hrk1 : r = ctx.k - 1
                · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
                · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                  by_cases hrp : r = p
                  · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
                    rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                  · by_cases hr0 : r = 0
                    · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                      rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                    · by_cases hltp : r < p
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                          (List.mem_append_left _ (d.mem_rng_of_x hp1 (by omega) hrk (by omega) hltp)))))
                      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega)))
            exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
          · -- `v ~ x_{k-1}`: `r₀ :: x_p :: (rng (p+1) (k-1) ++ x_{k-1} :: P3)`
            intro hadj
            let P1 := d.rng (p + 1) (ctx.k - 1)
            let Q := ctx.r₀ :: d.x p (by omega) :: (P1 ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: P3)
            have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
            have hQch : Q.IsChain ctx.G.Adj :=
              List.isChain_cons_cons.mpr ⟨d.r0_adj_x p (by omega),
                isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
                  (by rw [List.head_append_of_ne_nil hP1ne, d.rng_head (by omega) (by omega)]; exact d.adj_x_a p (by omega))
                  (chain_app_cons (d.rng_chain (by omega) (by omega)) hP3ch hP1ne hP3ne
                    (by rw [d.rng_last (by omega) (by omega)]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega))
                    (by rw [List.head_append_of_ne_nil hH0ne, hH0h]; exact hadj.symm))⟩
            have hQlen : Q.length ≤ Fintype.card α := by
              have hlen1 := d.rng_len (lo := p + 1) (hi := ctx.k - 1) (by omega) (by omega)
              have hlen2 := d.rng_len (lo := 1) (hi := p) hp1 (by omega)
              simp only [Q, P1, P3, List.length_append, List.length_cons, hlen1, hlen2, hH0len]; omega
            have hQcov : ∀ w, w ∈ Q := by
              intro w
              have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), w ∈ d.T r hrk → w ∈ Q := by
                intro r hrk hwT
                refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                by_cases hr0 : r = 0
                · subst hr0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((hH0mem _).mpr (List.mem_toFinset.mpr hwT))))
                · by_cases hrp : r ≤ p
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (d.mem_rng_of_T hp1 (by omega) hrk (by omega) hrp hwT)))))
                  · by_cases hrkeq : r = ctx.k
                    · subst hrkeq; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                        (List.mem_append_right _ hwT))))
                    · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) (by omega) hwT)
              rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
              · exact List.mem_cons_self
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
              · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
              · exact hTmem r hrk hvT
              · by_cases hrp : r = p
                · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
                · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                  by_cases hrk1 : r = ctx.k - 1
                  · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                    rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                  · by_cases hr0 : r = 0
                    · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
                      rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                    · by_cases hltp : r < p
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                          (List.mem_append_left _ (d.mem_rng_of_x hp1 (by omega) hrk (by omega) hltp)))))
                      · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) (by omega))
            exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
      -- Connectivity bound on `T₀`: `N(T₀) ⊆ S^* \ {x_p, x_{k-1}}` has size `k - 1 < k`!
      let A := (d.T 0 (Nat.zero_le _)).toFinset
      have hAne : A.Nonempty := ⟨d.a 0 (Nat.zero_le _), List.mem_toFinset.mpr (List.head_mem _)⟩
      have hAU : A ⊆ ctx.U := fun v hv => d.hT0U v (List.mem_toFinset.mp hv)
      have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
      have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ v ∈ A, ctx.G.Adj v w) ⊆
          (d.Sstar.erase (d.x p (by omega))).erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) := by
        intro w hw
        obtain ⟨hwA, v, hvA, hvw⟩ := (Finset.mem_filter.mp hw).2
        have hv0 : v ∈ d.T 0 (Nat.zero_le _) := List.mem_toFinset.mp hvA
        rcases d.T0_isolated_of_no_adj0_no_Z2 h0 hZ2 hv0 hvw with hwS | hw0
        · exact Finset.mem_erase.mpr ⟨fun h => (hT0_miss v hv0).2 (h ▸ hvw),
            Finset.mem_erase.mpr ⟨fun h => (hT0_miss v hv0).1 (h ▸ hvw), hwS⟩⟩
        · exact (hwA (List.mem_toFinset.mpr hw0)).elim
      have hne_pk : d.x (ctx.k - 1) (by have := ctx.hk4; omega) ≠ d.x p (by omega) := fun h => by
        have := d.x_inj (by have := ctx.hk4; omega) (by omega) h; omega
      have hx1 : d.x p (by omega) ∈ d.Sstar := Finset.mem_insert_of_mem (d.x_mem_X _ _)
      have hx2 : d.x (ctx.k - 1) (by have := ctx.hk4; omega) ∈ d.Sstar.erase (d.x p (by omega)) :=
        Finset.mem_erase.mpr ⟨hne_pk, Finset.mem_insert_of_mem (d.x_mem_X _ _)⟩
      have hScard : d.Sstar.card = ctx.k + 1 := by
        rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
      have hcard := hge.trans (Finset.card_le_card hsub)
      rw [Finset.card_erase_of_mem hx2, Finset.card_erase_of_mem hx1, hScard] at hcard
      have := ctx.hk4; omega

/-! #### Exact Classification of ALL Cross-Block Edges in `G - S^*` (6 Pair Types) -/

/-- Type 1 (`T_p` vs `T_q`, `p < q ≤ k, p ≠ j, q ≠ j`): ONLY Adjacent TH (`q = p + 1 ∧ HasAdjTH p`)! -/
private lemma cross_Tp_Tq (d : MinCaseAData ctx)
    {p q : ℕ} (hpq : p < q) (hqk : q ≤ ctx.k) (hpj : p ≠ d.j) (hqj : q ≠ d.j)
    {u w : α} (hu : u ∈ d.T p (by omega)) (hw : w ∈ d.T q hqk) (hadj : ctx.G.Adj u w) :
    q = p + 1 ∧ d.HasAdjTH p (by omega) := by
  by_cases hwbq : w = d.b q hqk
  · subst hwbq
    by_cases hubp : u = d.b p (by omega)
    · subst hubp
      exact ((ctx.I_R_not_adj d.hP).2 p (by rw [d.Ts_len]; omega) q (by rw [d.Ts_len]; omega) hadj).elim
    · by_cases hp0 : p = 0
      · subst hp0
        have huA := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hu hubp
        exact ((ctx.front_nonlast_not_adj_last_pos d.hP huA (by omega) hqk).1 hadj).elim
      · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
          fun x hx y hy hxy => d.T_clique_ne_j (by omega) hpj hx hy hxy
        obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
        by_cases hqlt : q < ctx.k
        · exact (d.no_opp_end_cycle_Tp (by omega) hpq hqlt hHpne hHpnd hHpch
            (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl (by rw [hHph]; exact hadj)).elim
        · have hqkeq : q = ctx.k := by omega
          subst hqkeq
          exact (d.Q_ap_bk_gen (by omega) (by omega) hHpne hHpnd hHpch
            (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
            (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
            (by rw [hHph]; exact hadj)).elim
  · have hclq : ∀ x ∈ (d.T q hqk).toFinset, ∀ y ∈ (d.T q hqk).toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.T_clique_ne_j hqk hqj hx hy hxy
    obtain ⟨Hq, hHqne, hHqnd, hHqch, hHqmem, hHqh, hHql⟩ := clique_chain_between_bj hclq
      (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (List.getLast_mem _)) hwbq
    by_cases hubp : u = d.b p (by omega)
    · subst hubp
      by_cases hadj_idx : q = p + 1
      · refine ⟨hadj_idx, ?_⟩
        have hnej : ¬ (p + 1 = d.j) := by omega
        simp only [HasAdjTH, hnej, ↓reduceDIte]
        exact ⟨w, hadj_idx ▸ hw, hadj_idx ▸ hwbq, hadj⟩
      · by_cases hqlt : q < ctx.k
        · exact (d.no_far_TH_mid (p := p) (q := q) (by omega) hqlt hHqne hHqnd hHqch
            (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql (by rw [hHqh]; exact hadj)).elim
        · have hqkeq : q = ctx.k := by omega
          subst hqkeq
          have hjk_lt : d.j < ctx.k := by have := d.hjk; omega
          by_cases hp0 : p = 0
          · subst hp0; exact (d.no_far_TH_b0_Tk hjk_lt hw hwbq hadj).elim
          · exact (d.no_far_TH_bp_Tk hjk_lt (by omega) (by omega) hw hwbq hadj).elim
    · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j (by omega) hpj hx hy hxy
      obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
      by_cases hp0 : p = 0
      · subst hp0
        exact (d.not_adj_hamHead0_hamHead hHpne hHpnd hHpch (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
          (by omega) hqk hHqne hHqnd hHqch (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql
          (by rw [hHph, hHqh]; exact hadj)).elim
      · exact (d.hamHead_not_adj_hamHead (by omega) hpq hqk hHpne hHpnd hHpch
          (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
          hHqne hHqnd hHqch (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql
          (by rw [hHph, hHqh]; exact hadj)).elim

/-- Type 2 (`T_p` vs `L_j`, `p < j`): ONLY Adjacent TH (`p + 1 = j ∧ HasAdjTH p`)! -/
private lemma cross_Tp_Lj (d : MinCaseAData ctx)
    {p : ℕ} (hpj : p < d.j) {u w : α} (hu : u ∈ d.T p (by have := d.hjk; omega))
    (hw : w ∈ d.Lj) (hadj : ctx.G.Adj u w) :
    p + 1 = d.j ∧ d.HasAdjTH p (by have := d.hjk; omega) := by
  have hjk := d.hjk
  by_cases hwuj : w = d.uj
  · subst hwuj
    by_cases hp0 : p = 0
    · subst hp0; exact (d.huj_T0 u hu hadj.symm).elim
    · by_cases hubp : u = d.b p (by omega)
      · subst hubp; exact (d.uj_not_adj_b (by omega) hadj.symm).elim
      · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
          fun x hx y hy hxy => d.T_clique_ne_j (by omega) (by omega) hx hy hxy
        obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
        exact (d.uj_not_adj_hamHead_lt_j (by omega) hpj hHpne hHpnd hHpch
          (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl (by rw [hHph]; exact hadj.symm)).elim
  · by_cases hubp : u = d.b p (by omega)
    · subst hubp
      by_cases hadj_idx : p + 1 = d.j
      · refine ⟨hadj_idx, ?_⟩
        simp only [HasAdjTH, hadj_idx, ↓reduceDIte]
        exact ⟨w, hw, hwuj, hadj⟩
      · by_cases hjk_lt : d.j < ctx.k
        · obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hw hwuj
          exact (d.no_far_TH_mid (p := p) (q := d.j) (by omega) hjk_lt hHjne hHjnd hHjch hHjmem hHjl
            (by rw [hHjh]; exact hadj)).elim
        · exact (d.no_far_TH_Lk (by omega) (by omega) hw hwuj hadj).elim
    · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j (by omega) (by omega) hx hy hxy
      obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
      obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hw hwuj
      by_cases hp0 : p = 0
      · subst hp0
        exact (d.not_adj_hamHead0_hamHead hHpne hHpnd hHpch (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
          d.hj1 d.hjk hHjne hHjnd hHjch hHjmem hHjl (by rw [hHph, hHjh]; exact hadj)).elim
      · exact (d.hamHead_not_adj_hamHead (by omega) hpj d.hjk hHpne hHpnd hHpch
          (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl hHjne hHjnd hHjch hHjmem hHjl
          (by rw [hHph, hHjh]; exact hadj)).elim

/-- Type 3 (`L_j` vs `T_q`, `j < q ≤ k`): ZERO edges! -/
private lemma cross_Lj_Tq (d : MinCaseAData ctx)
    {q : ℕ} (hjq : d.j < q) (hqk : q ≤ ctx.k)
    {u w : α} (hu : u ∈ d.Lj) (hw : w ∈ d.T q hqk) :
    ¬ ctx.G.Adj u w := by
  intro hadj
  by_cases hwbq : w = d.b q hqk
  · subst hwbq
    by_cases huuj : u = d.uj
    · subst huuj; exact d.uj_not_adj_b hqk hadj
    · obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hu huuj
      by_cases hqlt : q < ctx.k
      · exact d.no_opp_end_cycle_Tp d.hj1 hjq hqlt hHjne hHjnd hHjch hHjmem hHjl (by rw [hHjh]; exact hadj)
      · have hqkeq : q = ctx.k := by omega
        subst hqkeq
        exact d.Q_ap_bk_gen d.hj1 hjq hHjne hHjnd hHjch hHjmem hHjl
          (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
          (by rw [hHjh]; exact hadj)
  · by_cases huuj : u = d.uj
    · subst huuj
      by_cases hqlt : q < ctx.k
      · exact d.no_far_TH_uj_Tq hjq hqlt hw hwbq hadj
      · have hqkeq : q = ctx.k := by omega
        subst hqkeq
        exact d.no_far_TH_uj_Tk hjq hw hwbq hadj
    · obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ := d.exists_hamPath_Tj_from_Lj hu huuj
      have hclq : ∀ x ∈ (d.T q hqk).toFinset, ∀ y ∈ (d.T q hqk).toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.T_clique_ne_j hqk (by omega) hx hy hxy
      obtain ⟨Hq, hHqne, hHqnd, hHqch, hHqmem, hHqh, hHql⟩ := clique_chain_between_bj hclq
        (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (List.getLast_mem _)) hwbq
      exact d.hamHead_not_adj_hamHead d.hj1 hjq hqk hHjne hHjnd hHjch hHjmem hHjl
        hHqne hHqnd hHqch (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql
        (by rw [hHjh, hHqh]; exact hadj)

/-- Type 4 (`T_p` vs `R_j`, `p < j`): ONLY Type Z2 (`p = 0 ∧ HasZ2`)! -/
private lemma cross_Tp_Rj (d : MinCaseAData ctx)
    {p : ℕ} (hpj : p < d.j) {u w : α} (hu : u ∈ d.T p (by have := d.hjk; omega))
    (hw : w ∈ d.Rj) (hadj : ctx.G.Adj u w) :
    p = 0 ∧ d.HasZ2 := by
  have hjk := d.hjk
  by_cases hwbj : w = d.b d.j hjk
  · subst hwbj
    by_cases hubp : u = d.b p (by omega)
    · subst hubp
      exact ((ctx.I_R_not_adj d.hP).2 p (by rw [d.Ts_len]; omega) d.j (by rw [d.Ts_len]; omega) hadj).elim
    · by_cases hp0 : p = 0
      · subst hp0
        have huA := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hu hubp
        exact ((ctx.front_nonlast_not_adj_last_pos d.hP huA d.hj1 hjk).1 hadj).elim
      · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
          fun x hx y hy hxy => d.T_clique_ne_j (by omega) (by omega) hx hy hxy
        obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
        by_cases hjk_lt : d.j < ctx.k
        · exact (d.no_opp_end_cycle_Tp (by omega) hpj hjk_lt hHpne hHpnd hHpch
            (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl (by rw [hHph]; exact hadj)).elim
        · have hjk_eq : d.j = ctx.k := by omega
          have hbeq : d.b d.j hjk = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2
          exact (d.Q_ap_bk_gen (by omega) (by omega) hHpne hHpnd hHpch
            (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
            (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
            (by rw [hHph]; change ctx.G.Adj u (d.b ctx.k le_rfl); rw [← hbeq]; exact hadj)).elim
  · have hclR : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.Rj_clique hx hy hxy
    obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hclR
      (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
    have hHRl' : HR.getLast hHRne = d.b d.j hjk := hHRl.trans d.Rj_last
    by_cases hubp : u = d.b p (by omega)
    · subst hubp
      exact (d.IL_plus_not_adj_b_lt_j hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
        hpj (by rw [hHRh]; exact hadj.symm)).elim
    · by_cases hp0 : p = 0
      · subst hp0
        by_cases hua0 : u = d.a 0 (Nat.zero_le _)
        · subst hua0; exact ⟨rfl, ⟨w, hw, hwbj, hadj⟩⟩
        · exact (d.T0_ne_a0_not_adj_HR_head hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
            hu hua0 (by rw [hHRh]; exact hadj)).elim
      · have hclp : ∀ x ∈ (d.T p (by omega)).toFinset, ∀ y ∈ (d.T p (by omega)).toFinset, x ≠ y → ctx.G.Adj x y :=
          fun x hx y hy hxy => d.T_clique_ne_j (by omega) (by omega) hx hy hxy
        obtain ⟨Hp, hHpne, hHpnd, hHpch, hHpmem, hHph, hHpl⟩ := clique_chain_between_bj hclp
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem _)) hubp
        exact (d.IL_plus_not_adj_hamHead_ne_j hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
          (by omega) (by omega) (by omega) hHpne hHpnd hHpch (fun v => by rw [hHpmem v, List.mem_toFinset]) hHpl
          (by rw [hHRh, hHph]; exact hadj.symm)).elim

/-- Type 5 (`R_j` vs `T_q`, `j < q ≤ k`): ONLY Adjacent TH (`q = j + 1 ∧ HasAdjTH j`)! -/
private lemma cross_Rj_Tq (d : MinCaseAData ctx)
    {q : ℕ} (hjq : d.j < q) (hqk : q ≤ ctx.k)
    {u w : α} (hu : u ∈ d.Rj) (hw : w ∈ d.T q hqk) (hadj : ctx.G.Adj u w) :
    q = d.j + 1 ∧ d.HasAdjTH d.j (by omega) := by
  have hjk := d.hjk
  by_cases hwbq : w = d.b q hqk
  · subst hwbq
    by_cases hubj : u = d.b d.j hjk
    · subst hubj
      exact ((ctx.I_R_not_adj d.hP).2 d.j (by rw [d.Ts_len]; omega) q (by rw [d.Ts_len]; omega) hadj).elim
    · have hclR : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.Rj_clique hx hy hxy
      obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hclR
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
      have hHRl' : HR.getLast hHRne = d.b d.j hjk := hHRl.trans d.Rj_last
      by_cases hqlt : q < ctx.k
      · exact (d.no_opp_end_cycle_Rj hjq hqlt hHRne hHRnd hHRch
          (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl' (by rw [hHRh]; exact hadj)).elim
      · have hqkeq : q = ctx.k := by omega
        subst hqkeq
        exact (d.IL_plus_not_adj_Tk_end hjq hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
          (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
          (by rw [hHRh]; exact hadj)).elim
  · have hclq : ∀ x ∈ (d.T q hqk).toFinset, ∀ y ∈ (d.T q hqk).toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.T_clique_ne_j hqk (by omega) hx hy hxy
    obtain ⟨Hq, hHqne, hHqnd, hHqch, hHqmem, hHqh, hHql⟩ := clique_chain_between_bj hclq
      (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr (List.getLast_mem _)) hwbq
    by_cases hubj : u = d.b d.j hjk
    · subst hubj
      by_cases hadj_idx : q = d.j + 1
      · refine ⟨hadj_idx, ?_⟩
        have hnej : ¬ (d.j + 1 = d.j) := by omega
        simp only [HasAdjTH, hnej, ↓reduceDIte]
        exact ⟨w, hadj_idx ▸ hw, hadj_idx ▸ hwbq, hadj⟩
      · by_cases hqlt : q < ctx.k
        · exact (d.no_far_TH_mid (p := d.j) (q := q) (by omega) hqlt hHqne hHqnd hHqch
            (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql (by rw [hHqh]; exact hadj)).elim
        · have hqkeq : q = ctx.k := by omega
          subst hqkeq
          exact (d.no_far_TH_bp_Tk (by omega) d.hj1 (by omega) hw hwbq hadj).elim
    · have hclR : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
        fun x hx y hy hxy => d.Rj_clique hx hy hxy
      obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hclR
        (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)) (by rwa [d.Rj_last])
      have hHRl' : HR.getLast hHRne = d.b d.j hjk := hHRl.trans d.Rj_last
      exact (d.IL_plus_not_adj_hamHead_ne_j hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hHRl'
        (by have := d.hj1; omega) hqk (by omega) hHqne hHqnd hHqch
        (fun v => by rw [hHqmem v, List.mem_toFinset]) hHql (by rw [hHRh, hHqh]; exact hadj)).elim

/-- Type 6 (`L_j` vs `R_j`): ONLY Type Z1 (`HasZ1`)! -/
private lemma cross_Lj_Rj (d : MinCaseAData ctx)
    {u w : α} (hu : u ∈ d.Lj) (hw : w ∈ d.Rj) (hadj : ctx.G.Adj u w) :
    d.HasZ1 := by
  by_cases huuj : u = d.uj
  · subst huuj
    by_cases hwbj : w = d.b d.j d.hjk
    · subst hwbj; exact (d.uj_not_adj_b d.hjk hadj).elim
    · exact ⟨w, hw, hwbj, hadj⟩
  · exact (d.Lj_ne_uj_not_adj_Rj hu huuj hw hadj).elim

end MinCaseAData

end Step6

/-! ### Section 8: Step 8 — `Z-ONLY` Kill, Final Checkmate, and `b2_not_caseA` -/

section Step8

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- The `k + 2` clique blocks of `P' - S^*` indexed in path order `Fin (ctx.k + 2)`:
`0..j-1` → `T_0..T_{j-1}`, `j` → `L_j`, `j+1` → `R_j`, `j+2..k+1` → `T_{j+1}..T_k`. -/
private def blockList (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) : List α :=
  if h1 : i.1 < d.j then d.T i.1 (by have := d.hjk; omega)
  else if _ : i.1 = d.j then d.Lj
  else if _ : i.1 = d.j + 1 then d.Rj
  else d.T (i.1 - 1) (by omega)

/-- Canonical representative in each of the `k + 2` blocks (forming the independent set `I_R^{S^*}`). -/
private def blockRep (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) : α :=
  if h1 : i.1 < d.j then d.b i.1 (by have := d.hjk; omega)
  else if _ : i.1 = d.j then d.uj
  else if _ : i.1 = d.j + 1 then d.b d.j d.hjk
  else d.b (i.1 - 1) (by omega)

private lemma blockRep_mem_blockList (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) :
    d.blockRep i ∈ d.blockList i := by
  unfold blockRep blockList; split_ifs
  · exact List.getLast_mem _
  · exact List.getLast_mem _
  · rw [← d.Rj_last]; exact List.getLast_mem _
  · exact List.getLast_mem _

private lemma blockList_clique (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) :
    ctx.G.IsClique ((d.blockList i).toFinset : Set α) := by
  unfold blockList; split_ifs
  · exact d.T_clique_ne_j (by have := d.hjk; omega) (by omega)
  · exact d.Lj_clique
  · exact d.Rj_clique
  · exact d.T_clique_ne_j (by omega) (by omega)

private lemma blockList_not_Sstar (d : MinCaseAData ctx) (i : Fin (ctx.k + 2))
    {v : α} (hv : v ∈ d.blockList i) : v ∉ d.Sstar := by
  unfold blockList at hv; split_ifs at hv
  · intro hS; rcases Finset.mem_insert.mp hS with rfl | hX
    · exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) hv (by rw [d.Tj_split]; simp)
    · exact (d.T_not_X_ne_r0 (by have := d.hjk; omega) hv).1 hX
  · intro hS; rcases Finset.mem_insert.mp hS with rfl | hX
    · exact d.z_not_mem_Lj hv
    · exact (ctx.mem_U.mp (d.Lj_mem_U hv)).1 hX
  · intro hS; rcases Finset.mem_insert.mp hS with rfl | hX
    · exact d.z_not_mem_Rj hv
    · exact (ctx.mem_U.mp (d.Rj_mem_U hv)).1 hX
  · intro hS; rcases Finset.mem_insert.mp hS with rfl | hX
    · exact d.T_disj (by omega) d.hjk (by omega) hv (by rw [d.Tj_split]; simp)
    · exact (d.T_not_X_ne_r0 (by omega) hv).1 hX

private lemma blockList_ne_r0 (d : MinCaseAData ctx) (i : Fin (ctx.k + 2))
    {v : α} (hv : v ∈ d.blockList i) : v ≠ ctx.r₀ := by
  unfold blockList at hv; split_ifs at hv
  · exact (d.T_not_X_ne_r0 (by have := d.hjk; omega) hv).2
  · intro h; exact ctx.r₀_not_mem_U (h ▸ d.Lj_mem_U hv)
  · intro h; exact ctx.r₀_not_mem_U (h ▸ d.Rj_mem_U hv)
  · exact (d.T_not_X_ne_r0 (by omega) hv).2

private lemma blockList_not_adj_r0 (d : MinCaseAData ctx) (i : Fin (ctx.k + 2))
    {v : α} (hv : v ∈ d.blockList i) : ¬ ctx.G.Adj ctx.r₀ v := fun h =>
  d.blockList_not_Sstar i hv (Finset.mem_insert_of_mem ((ctx.hNr₀ v).mp h))

private lemma blockList_disj (d : MinCaseAData ctx) {i₁ i₂ : Fin (ctx.k + 2)}
    (hne : i₁ ≠ i₂) {v : α} (hv1 : v ∈ d.blockList i₁) : v ∉ d.blockList i₂ := by
  intro hv2
  have hneval : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
  unfold blockList at hv1 hv2; split_ifs at hv1 hv2
  · exact d.T_disj (by have := d.hjk; omega) (by have := d.hjk; omega) hneval hv1 hv2
  · exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) hv1 (by rw [d.Tj_split]; exact List.mem_append_left _ hv2)
  · exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) hv1 (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv2))
  · exact d.T_disj (by have := d.hjk; omega) (by omega) (by omega) hv1 hv2
  · exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) hv2 (by rw [d.Tj_split]; exact List.mem_append_left _ hv1)
  · omega
  · exact d.Lj_disj_Rj hv1 hv2
  · exact d.T_disj (by omega) d.hjk (by omega) hv2 (by rw [d.Tj_split]; exact List.mem_append_left _ hv1)
  · exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) hv2 (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv1))
  · exact d.Lj_disj_Rj hv2 hv1
  · omega
  · exact d.T_disj (by omega) d.hjk (by omega) hv2 (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv1))
  · exact d.T_disj (by omega) (by have := d.hjk; omega) (by omega) hv1 hv2
  · exact d.T_disj (by omega) d.hjk (by omega) hv1 (by rw [d.Tj_split]; exact List.mem_append_left _ hv2)
  · exact d.T_disj (by omega) d.hjk (by omega) hv1 (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv2))
  · exact d.T_disj (by omega) (by omega) (by omega) hv1 hv2

private lemma blockRep_inj (d : MinCaseAData ctx) : Function.Injective d.blockRep := fun i₁ i₂ heq => by
  by_contra hne
  exact d.blockList_disj hne (d.blockRep_mem_blockList i₁) (heq ▸ d.blockRep_mem_blockList i₂)

private lemma blockRep_not_adj (d : MinCaseAData ctx) (i₁ i₂ : Fin (ctx.k + 2)) :
    ¬ ctx.G.Adj (d.blockRep i₁) (d.blockRep i₂) := by
  unfold blockRep; split_ifs
  · exact (ctx.I_R_not_adj d.hP).2 i₁.1 (by rw [d.Ts_len]; have := d.hjk; omega) i₂.1 (by rw [d.Ts_len]; have := d.hjk; omega)
  · intro h; exact d.uj_not_adj_b (by have := d.hjk; omega) h.symm
  · exact (ctx.I_R_not_adj d.hP).2 i₁.1 (by rw [d.Ts_len]; have := d.hjk; omega) d.j (by rw [d.Ts_len]; have := d.hjk; omega)
  · exact (ctx.I_R_not_adj d.hP).2 i₁.1 (by rw [d.Ts_len]; have := d.hjk; omega) (i₂.1 - 1) (by rw [d.Ts_len]; omega)
  · exact d.uj_not_adj_b (by have := d.hjk; omega)
  · exact ctx.G.loopless.irrefl _
  · exact d.uj_not_adj_b d.hjk
  · exact d.uj_not_adj_b (by omega)
  · exact (ctx.I_R_not_adj d.hP).2 d.j (by rw [d.Ts_len]; have := d.hjk; omega) i₂.1 (by rw [d.Ts_len]; have := d.hjk; omega)
  · intro h; exact d.uj_not_adj_b d.hjk h.symm
  · exact ctx.G.loopless.irrefl _
  · exact (ctx.I_R_not_adj d.hP).2 d.j (by rw [d.Ts_len]; have := d.hjk; omega) (i₂.1 - 1) (by rw [d.Ts_len]; omega)
  · exact (ctx.I_R_not_adj d.hP).2 (i₁.1 - 1) (by rw [d.Ts_len]; omega) i₂.1 (by rw [d.Ts_len]; have := d.hjk; omega)
  · intro h; exact d.uj_not_adj_b (by omega) h.symm
  · exact (ctx.I_R_not_adj d.hP).2 (i₁.1 - 1) (by rw [d.Ts_len]; omega) d.j (by rw [d.Ts_len]; have := d.hjk; omega)
  · exact (ctx.I_R_not_adj d.hP).2 (i₁.1 - 1) (by rw [d.Ts_len]; omega) (i₂.1 - 1) (by rw [d.Ts_len]; omega)

private lemma exists_block_of_not_Sstar_ne_r0 (d : MinCaseAData ctx)
    {v : α} (hvS : v ∉ d.Sstar) (hvr0 : v ≠ ctx.r₀) :
    ∃ i : Fin (ctx.k + 2), v ∈ d.blockList i := by
  have hjk := d.hjk
  rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
  · exact (hvr0 rfl).elim
  · exact (hvS (Finset.mem_insert_self _ _)).elim
  · refine ⟨⟨d.j, by omega⟩, ?_⟩
    unfold blockList; simp only [lt_self_iff_false, ↓reduceDIte]; exact hvL
  · refine ⟨⟨d.j + 1, by omega⟩, ?_⟩
    have h1 : ¬ d.j + 1 < d.j := by omega
    have h2 : ¬ d.j + 1 = d.j := by omega
    unfold blockList; simp only [h1, h2, ↓reduceDIte]; exact hvR
  · by_cases hlt : r < d.j
    · refine ⟨⟨r, by omega⟩, ?_⟩
      unfold blockList; simp only [hlt, ↓reduceDIte]; exact hvT
    · refine ⟨⟨r + 1, by omega⟩, ?_⟩
      have h1 : ¬ r + 1 < d.j := by omega
      have h2 : ¬ r + 1 = d.j := by omega
      have h3 : ¬ r + 1 = d.j + 1 := by omega
      unfold blockList; simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel]; exact hvT
  · exact (hvS (Finset.mem_insert_of_mem (d.x_mem_X r hrk))).elim

private lemma blockList_subset_U_iff (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) :
    d.blockRep i ∈ ctx.U ↔ ∀ v ∈ d.blockList i, v ∈ ctx.U := by
  constructor
  · intro hrep v hv
    unfold blockRep at hrep; unfold blockList at hv; split_ifs at hrep hv
    · rcases d.T_dich (i := i.1) (by have := d.hjk; omega) with ⟨hU, _⟩ | ⟨y, hy, hTy⟩
      · exact hU v hv
      · exfalso
        have hby : d.b i.1 (by have := d.hjk; omega) = y := by
          have hmem : d.b i.1 (by have := d.hjk; omega) ∈ d.T i.1 (by have := d.hjk; omega) := List.getLast_mem _
          rw [hTy] at hmem; exact List.mem_singleton.mp hmem
        rw [hby] at hrep; exact (ctx.mem_U.mp hrep).2 (Finset.mem_of_mem_erase hy)
    · exact d.Lj_mem_U hv
    · exact d.Rj_mem_U hv
    · rcases d.T_dich (i := i.1 - 1) (by omega) with ⟨hU, _⟩ | ⟨y, hy, hTy⟩
      · exact hU v hv
      · exfalso
        have hby : d.b (i.1 - 1) (by omega) = y := by
          have hmem : d.b (i.1 - 1) (by omega) ∈ d.T (i.1 - 1) (by omega) := List.getLast_mem _
          rw [hTy] at hmem; exact List.mem_singleton.mp hmem
        rw [hby] at hrep; exact (ctx.mem_U.mp hrep).2 (Finset.mem_of_mem_erase hy)
  · intro h; exact h _ (d.blockRep_mem_blockList i)

/-- The `s + 1` clique blocks lying inside `U \ {z}`. -/
private noncomputable def UBlocks (d : MinCaseAData ctx) : Finset (Fin (ctx.k + 2)) :=
  open scoped Classical in Finset.univ.filter (fun i => d.blockRep i ∈ ctx.U)

private lemma UBlocks_card (d : MinCaseAData ctx) : d.UBlocks.card = ctx.s + 1 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (ctx.k + 2))))
    (fun i => d.blockRep i ∈ ctx.U)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have himg : (Finset.univ.filter (fun i : Fin (ctx.k + 2) => d.blockRep i ∉ ctx.U)).image d.blockRep =
      ctx.Ystar.erase ctx.r₀ := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi_notU, rfl⟩
      have hne : d.blockRep i ≠ ctx.r₀ := d.blockList_ne_r0 i (d.blockRep_mem_blockList i)
      have hnotX : d.blockRep i ∉ ctx.X_G := fun hX =>
        d.blockList_not_Sstar i (d.blockRep_mem_blockList i) (Finset.mem_insert_of_mem hX)
      refine ⟨hne, ?_⟩
      by_contra hnotY; exact hi_notU (ctx.mem_U.mpr ⟨hnotX, hnotY⟩)
    · rintro ⟨hyr0, hyY⟩
      have hyS : y ∉ d.Sstar := by
        intro hS; rcases Finset.mem_insert.mp hS with rfl | hX
        · exact (ctx.mem_U.mp d.z_mem_U).2 hyY
        · exact Finset.disjoint_left.mp ctx.Ystar_disjoint_X hyY hX
      obtain ⟨i, hvi⟩ := d.exists_block_of_not_Sstar_ne_r0 hyS hyr0
      have hi_notU : d.blockRep i ∉ ctx.U := fun hU =>
        (ctx.mem_U.mp ((d.blockList_subset_U_iff i).mp hU y hvi)).2 hyY
      have hrep_eq : d.blockRep i = y := by
        unfold blockRep; unfold blockList at hvi; split_ifs at hvi ⊢
        · rcases d.T_dich (i := i.1) (by have := d.hjk; omega) with ⟨hU, _⟩ | ⟨y', _, hTy⟩
          · exact ((ctx.mem_U.mp (hU y hvi)).2 hyY).elim
          · have hy' : y = y' := by rw [hTy] at hvi; exact List.mem_singleton.mp hvi
            subst hy'
            have hmem : d.b i.1 (by have := d.hjk; omega) ∈ d.T i.1 (by have := d.hjk; omega) := List.getLast_mem _
            rw [hTy] at hmem; exact List.mem_singleton.mp hmem
        · exact ((ctx.mem_U.mp (d.Lj_mem_U hvi)).2 hyY).elim
        · exact ((ctx.mem_U.mp (d.Rj_mem_U hvi)).2 hyY).elim
        · rcases d.T_dich (i := i.1 - 1) (by omega) with ⟨hU, _⟩ | ⟨y', _, hTy⟩
          · exact ((ctx.mem_U.mp (hU y hvi)).2 hyY).elim
          · have hy' : y = y' := by rw [hTy] at hvi; exact List.mem_singleton.mp hvi
            subst hy'
            have hmem : d.b (i.1 - 1) (by omega) ∈ d.T (i.1 - 1) (by omega) := List.getLast_mem _
            rw [hTy] at hmem; exact List.mem_singleton.mp hmem
      exact ⟨i, hi_notU, hrep_eq⟩
  have hYcard : (Finset.univ.filter (fun i : Fin (ctx.k + 2) => d.blockRep i ∉ ctx.U)).card = ctx.Ystar.card - 1 := by
    rw [← Finset.card_image_of_injective _ d.blockRep_inj, himg, Finset.card_erase_of_mem ctx.r₀_mem_Ystar]
  have ⟨hY1, hY2⟩ := ctx.Ystar_card_bounds
  change d.UBlocks.card + _ = ctx.k + 2 at hpart
  unfold B2Setup.s; omega

/-- Active cross-block edge relation on `Fin (ctx.k + 2)` from Step 6 (Adjacent TH + Type Z1/Z2). -/
private def blockAdj (d : MinCaseAData ctx) (i₁ i₂ : Fin (ctx.k + 2)) : Prop :=
  (∃ (r : ℕ) (hrk : r < ctx.k), d.HasAdjTH r hrk ∧
    ((r < d.j ∧ ((i₁.1 = r ∧ i₂.1 = r + 1) ∨ (i₁.1 = r + 1 ∧ i₂.1 = r))) ∨
     (d.j ≤ r ∧ ((i₁.1 = r + 1 ∧ i₂.1 = r + 2) ∨ (i₁.1 = r + 2 ∧ i₂.1 = r + 1))))) ∨
  (d.HasZ1 ∧ ((i₁.1 = d.j ∧ i₂.1 = d.j + 1) ∨ (i₁.1 = d.j + 1 ∧ i₂.1 = d.j))) ∨
  (d.HasZ2 ∧ ((i₁.1 = 0 ∧ i₂.1 = d.j + 1) ∨ (i₁.1 = d.j + 1 ∧ i₂.1 = 0)))

private lemma blockAdj_symm (d : MinCaseAData ctx) {i₁ i₂ : Fin (ctx.k + 2)}
    (h : d.blockAdj i₁ i₂) : d.blockAdj i₂ i₁ := by
  rcases h with ⟨r, hrk, hA, (⟨hlt, h1 | h2⟩ | ⟨hge, h1 | h2⟩)⟩ | ⟨hZ1, h1 | h2⟩ | ⟨hZ2, h1 | h2⟩
  · exact Or.inl ⟨r, hrk, hA, Or.inl ⟨hlt, Or.inr ⟨h1.2, h1.1⟩⟩⟩
  · exact Or.inl ⟨r, hrk, hA, Or.inl ⟨hlt, Or.inl ⟨h2.2, h2.1⟩⟩⟩
  · exact Or.inl ⟨r, hrk, hA, Or.inr ⟨hge, Or.inr ⟨h1.2, h1.1⟩⟩⟩
  · exact Or.inl ⟨r, hrk, hA, Or.inr ⟨hge, Or.inl ⟨h2.2, h2.1⟩⟩⟩
  · exact Or.inr (Or.inl ⟨hZ1, Or.inr ⟨h1.2, h1.1⟩⟩)
  · exact Or.inr (Or.inl ⟨hZ1, Or.inl ⟨h2.2, h2.1⟩⟩)
  · exact Or.inr (Or.inr ⟨hZ2, Or.inr ⟨h1.2, h1.1⟩⟩)
  · exact Or.inr (Or.inr ⟨hZ2, Or.inl ⟨h2.2, h2.1⟩⟩)

/-- **Master Step 6 Theorem**: Every edge between distinct blocks of `P' - S^*` is in `d.blockAdj`! -/
private lemma block_edge_imp_blockAdj (d : MinCaseAData ctx)
    {i₁ i₂ : Fin (ctx.k + 2)} (hne : i₁ ≠ i₂)
    {u w : α} (hu : u ∈ d.blockList i₁) (hw : w ∈ d.blockList i₂) (hadj : ctx.G.Adj u w) :
    d.blockAdj i₁ i₂ := by
  have hlt_case : ∀ {a b : Fin (ctx.k + 2)} (_ : a.1 < b.1) {x y : α},
      x ∈ d.blockList a → y ∈ d.blockList b → ctx.G.Adj x y → d.blockAdj a b := by
    intro a b hab x y hx hy hxy
    have hjk := d.hjk
    unfold blockList at hx hy; split_ifs at hx hy
    · have ⟨heq, hA⟩ := d.cross_Tp_Tq hab (by omega) (by omega) (by omega) hx hy hxy
      exact Or.inl ⟨a.1, by omega, hA, Or.inl ⟨by omega, Or.inl ⟨rfl, heq⟩⟩⟩
    · have ⟨heq, hA⟩ := d.cross_Tp_Lj (by omega) hx hy hxy
      exact Or.inl ⟨a.1, by omega, hA, Or.inl ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩⟩
    · have ⟨ha0, hZ2⟩ := d.cross_Tp_Rj (by omega) hx hy hxy
      exact Or.inr (Or.inr ⟨hZ2, Or.inl ⟨ha0, by omega⟩⟩)
    · have ⟨heq, _⟩ := d.cross_Tp_Tq (p := a.1) (q := b.1 - 1) (by omega) (by omega) (by omega) (by omega) hx hy hxy
      omega
    · omega
    · omega
    · exact Or.inr (Or.inl ⟨d.cross_Lj_Rj hx hy hxy, Or.inl ⟨by omega, by omega⟩⟩)
    · exact (d.cross_Lj_Tq (by omega) (by omega) hx hy hxy).elim
    · omega
    · omega
    · omega
    · have ⟨heq, hA⟩ := d.cross_Rj_Tq (q := b.1 - 1) (by omega) (by omega) hx hy hxy
      exact Or.inl ⟨d.j, by omega, hA, Or.inr ⟨le_rfl, Or.inl ⟨by omega, by omega⟩⟩⟩
    · omega
    · omega
    · omega
    · have ⟨heq, hA⟩ := d.cross_Tp_Tq (p := a.1 - 1) (q := b.1 - 1) (by omega) (by omega) (by omega) (by omega) hx hy hxy
      exact Or.inl ⟨a.1 - 1, by omega, hA, Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
  have hval : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · exact hlt_case hlt hu hw hadj
  · exact d.blockAdj_symm (hlt_case hgt hw hu hadj.symm)

/-- Component of block `i` in `G - S^*`. -/
private def compOf (d : MinCaseAData ctx) (i : Fin (ctx.k + 2)) :
    (ctx.G.induce ((d.Sstar : Set α)ᶜ)).ConnectedComponent :=
  (ctx.G.induce ((d.Sstar : Set α)ᶜ)).connectedComponentMk
    ⟨d.blockRep i, d.blockList_not_Sstar i (d.blockRep_mem_blockList i)⟩

private lemma mk_eq_compOf_of_mem_blockList (d : MinCaseAData ctx) (i : Fin (ctx.k + 2))
    {v : α} (hv : v ∈ d.blockList i) :
    (ctx.G.induce ((d.Sstar : Set α)ᶜ)).connectedComponentMk ⟨v, d.blockList_not_Sstar i hv⟩ = d.compOf i := by
  by_cases hveq : v = d.blockRep i
  · subst hveq; rfl
  · have hadj : ctx.G.Adj v (d.blockRep i) :=
      d.blockList_clique i (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr (d.blockRep_mem_blockList i)) hveq
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)

private lemma compOf_mem_uComps (d : MinCaseAData ctx) {i : Fin (ctx.k + 2)} (hi : i ∈ d.UBlocks) :
    d.compOf i ∈ ctx.uComps d.Sstar :=
  ctx.mk_mem_uComps (Finset.subset_insert _ _) (Finset.mem_filter.mp hi).2
    (d.blockList_not_Sstar i (d.blockRep_mem_blockList i))

/-- Any set of blocks `F` closed under `d.blockAdj` is closed in `G - S^*`! -/
private lemma block_set_closed_in_Sstar (d : MinCaseAData ctx)
    {F : Finset (Fin (ctx.k + 2))} (hF : ∀ i₁ ∈ F, ∀ i₂, d.blockAdj i₁ i₂ → i₂ ∈ F)
    {i₁ : Fin (ctx.k + 2)} (hi₁ : i₁ ∈ F) {u w : α}
    (hu : u ∈ d.blockList i₁) (hwS : w ∉ d.Sstar) (hadj : ctx.G.Adj u w) :
    ∃ i₂ ∈ F, w ∈ d.blockList i₂ := by
  have hwr0 : w ≠ ctx.r₀ := fun h => d.blockList_not_adj_r0 i₁ hu (h ▸ hadj.symm)
  obtain ⟨i₂, hwi₂⟩ := d.exists_block_of_not_Sstar_ne_r0 hwS hwr0
  by_cases heq : i₁ = i₂
  · subst heq; exact ⟨i₁, hi₁, hwi₂⟩
  · exact ⟨i₂, hF i₁ hi₁ i₂ (d.block_edge_imp_blockAdj heq hu hwi₂ hadj), hwi₂⟩

private lemma compOf_ne_of_closed_blockSet (d : MinCaseAData ctx)
    {F : Finset (Fin (ctx.k + 2))} (hF : ∀ i₁ ∈ F, ∀ i₂, d.blockAdj i₁ i₂ → i₂ ∈ F)
    {i₁ i₂ : Fin (ctx.k + 2)} (hi₁ : i₁ ∈ F) (hi₂ : i₂ ∉ F) :
    d.compOf i₁ ≠ d.compOf i₂ := by
  classical
  let A : Finset α := F.biUnion (fun i => (d.blockList i).toFinset)
  have hAS : ∀ a ∈ A, a ∉ d.Sstar := fun a ha => by
    obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
    exact d.blockList_not_Sstar i (List.mem_toFinset.mp hai)
  have hclosed : ∀ a ∈ A, ∀ w, ctx.G.Adj a w → w ∉ d.Sstar → w ∈ A := fun a ha w haw hwS => by
    obtain ⟨i, hiF, hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i', hi'F, hwi'⟩ := d.block_set_closed_in_Sstar hF hiF (List.mem_toFinset.mp hai) hwS haw
    exact Finset.mem_biUnion.mpr ⟨i', hi'F, List.mem_toFinset.mpr hwi'⟩
  have hrep1 : d.blockRep i₁ ∈ A :=
    Finset.mem_biUnion.mpr ⟨i₁, hi₁, List.mem_toFinset.mpr (d.blockRep_mem_blockList i₁)⟩
  have hrep2 : d.blockRep i₂ ∉ A := fun h => by
    obtain ⟨i, hiF, hmem⟩ := Finset.mem_biUnion.mp h
    have hne : i ≠ i₂ := fun heq => hi₂ (heq ▸ hiF)
    exact d.blockList_disj hne (List.mem_toFinset.mp hmem) (d.blockRep_mem_blockList i₂)
  exact ctx.comp_ne_of_closed hAS hclosed hrep1 (d.blockList_not_Sstar i₂ (d.blockRep_mem_blockList i₂)) hrep2

/-- Any `G - S^*` component containing `≥ 2` distinct blocks is a NON-CLIQUE component! -/
private lemma comp_nonClique_of_two_blocks (d : MinCaseAData ctx)
    {c : (ctx.G.induce ((d.Sstar : Set α)ᶜ)).ConnectedComponent} (hc : c ∈ ctx.uComps d.Sstar)
    {i₁ i₂ : Fin (ctx.k + 2)} (hne : i₁ ≠ i₂) (h1 : d.compOf i₁ = c) (h2 : d.compOf i₂ = c) :
    c ∈ ctx.uNonCliqueComps d.Sstar := by
  classical
  refine Finset.mem_filter.mpr ⟨hc, ?_⟩
  exact ctx.not_isCliqueComp_of_nonadj
    (d.blockList_not_Sstar i₁ (d.blockRep_mem_blockList i₁))
    (d.blockList_not_Sstar i₂ (d.blockRep_mem_blockList i₂))
    h1 h2 (fun h => hne (d.blockRep_inj h)) (d.blockRep_not_adj i₁ i₂)

/-- Weighted sum identity on `uComps d.Sstar`. -/
private lemma sum_comp_weights_eq (d : MinCaseAData ctx) :
    open scoped Classical in
    (∑ c ∈ ctx.uComps d.Sstar, if c ∈ ctx.uNonCliqueComps d.Sstar then 2 else 1) =
    (ctx.uCliqueComps d.Sstar).card + 2 * (ctx.uNonCliqueComps d.Sstar).card := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h1 : (ctx.uComps d.Sstar).filter (fun c => c ∈ ctx.uNonCliqueComps d.Sstar) = ctx.uNonCliqueComps d.Sstar := by
    ext c; simp [B2Setup.uNonCliqueComps]
  have h2 : (ctx.uComps d.Sstar).filter (fun c => c ∉ ctx.uNonCliqueComps d.Sstar) = ctx.uCliqueComps d.Sstar := by
    ext c; simp only [Finset.mem_filter, B2Setup.uNonCliqueComps, B2Setup.uCliqueComps]; tauto
  rw [h1, h2]; omega

/-- **Counting Corollary 1**: Some component `c₀ ∈ ctx.uComps d.Sstar` contains AT LEAST 3 `U`-blocks! -/
private lemma exists_comp_three_blocks (d : MinCaseAData ctx) :
    open scoped Classical in
    ∃ c₀ ∈ ctx.uComps d.Sstar, 3 ≤ (d.UBlocks.filter (fun i => d.compOf i = c₀)).card := by
  classical
  by_contra hall; push Not at hall
  have hsum_fib : ∑ c ∈ ctx.uComps d.Sstar, (d.UBlocks.filter (fun i => d.compOf i = c)).card = ctx.s + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i hi => d.compOf_mem_uComps hi), d.UBlocks_card]
  have hle : ∑ c ∈ ctx.uComps d.Sstar, (d.UBlocks.filter (fun i => d.compOf i = c)).card ≤
      ∑ c ∈ ctx.uComps d.Sstar, if c ∈ ctx.uNonCliqueComps d.Sstar then 2 else 1 := by
    refine Finset.sum_le_sum (fun c hc => ?_)
    have hlt3 := hall c hc
    by_cases h2 : 2 ≤ (d.UBlocks.filter (fun i => d.compOf i = c)).card
    · obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (d.UBlocks.filter (fun i => d.compOf i = c)).card)
      have hnc := d.comp_nonClique_of_two_blocks hc hne (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
      simp only [hnc, ↓reduceIte]; omega
    · split_ifs <;> omega
  have hbd := (ctx.double_count_kill_cut d.z_mem_U).1
  rw [d.sum_comp_weights_eq] at hle
  change (ctx.uCliqueComps d.Sstar).card + 2 * (ctx.uNonCliqueComps d.Sstar).card ≤ ctx.s at hbd
  omega

/-- **Counting Corollary 2**: Active cross-block edges CANNOT all lie inside a set `F` of size `≤ 2`! -/
private lemma not_all_blockAdj_in_pair (d : MinCaseAData ctx)
    {F : Finset (Fin (ctx.k + 2))} (hFcard : F.card ≤ 2)
    (hFedge : ∀ i₁ i₂, d.blockAdj i₁ i₂ → i₁ ∈ F ∧ i₂ ∈ F) : False := by
  classical
  obtain ⟨c₀, _, h3⟩ := d.exists_comp_three_blocks
  have hne : (d.UBlocks.filter (fun i => d.compOf i = c₀)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀c : d.compOf i₀ = c₀ := (Finset.mem_filter.mp hi₀).2
  by_cases hi₀F : i₀ ∈ F
  · have hsub : d.UBlocks.filter (fun i => d.compOf i = c₀) ⊆ F := by
      intro i hi; by_contra hiF
      exact d.compOf_ne_of_closed_blockSet (fun a _ b hab => (hFedge a b hab).2) hi₀F hiF
        (hi₀c.trans (Finset.mem_filter.mp hi).2.symm)
    have := (Finset.card_le_card hsub).trans hFcard; omega
  · have hsub : d.UBlocks.filter (fun i => d.compOf i = c₀) ⊆ {i₀} := by
      intro i hi; rw [Finset.mem_singleton]; by_contra hne'
      have hcl : ∀ a ∈ ({i₀} : Finset _), ∀ b, d.blockAdj a b → b ∈ ({i₀} : Finset _) := by
        intro a ha b hab; rw [Finset.mem_singleton] at ha; rw [ha] at hab
        exact (hi₀F (hFedge i₀ b hab).1).elim
      exact d.compOf_ne_of_closed_blockSet hcl (Finset.mem_singleton_self i₀)
        (Finset.notMem_singleton.mpr hne') (hi₀c.trans (Finset.mem_filter.mp hi).2.symm)
    have := Finset.card_le_card hsub; simp at this; omega

/-- **Step 8 (`Z-ONLY` Kill)**: There ALWAYS exists at least one Adjacent TH edge `HasAdjTH r`! -/
private lemma exists_HasAdjTH (d : MinCaseAData ctx) :
    ∃ (r : ℕ) (hrk : r < ctx.k), d.HasAdjTH r hrk := by
  classical
  by_contra hno; push Not at hno
  have hjk := d.hjk; have hj1 := d.hj1
  let i0 : Fin (ctx.k + 2) := ⟨0, by omega⟩
  let iL : Fin (ctx.k + 2) := ⟨d.j, by omega⟩
  let iR : Fin (ctx.k + 2) := ⟨d.j + 1, by omega⟩
  let F₀ : Finset (Fin (ctx.k + 2)) := {i0, iL, iR}
  have hZ1 : d.HasZ1 := by
    by_contra hnoZ1
    refine d.not_all_blockAdj_in_pair (F := {i0, iR}) (by exact Finset.card_le_two) (fun a b hab => ?_)
    rcases hab with ⟨r, hrk, hA, _⟩ | ⟨h1, _⟩ | ⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
    · exact (hno r hrk hA).elim
    · exact (hnoZ1 h1).elim
    · exact ⟨Finset.mem_insert.mpr (Or.inl (Fin.ext ha)),
        Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hb))⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ha)),
        Finset.mem_insert.mpr (Or.inl (Fin.ext hb))⟩
  have hZ2 : d.HasZ2 := by
    by_contra hnoZ2
    refine d.not_all_blockAdj_in_pair (F := {iL, iR}) (by exact Finset.card_le_two) (fun a b hab => ?_)
    rcases hab with ⟨r, hrk, hA, _⟩ | ⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ | ⟨h2, _⟩
    · exact (hno r hrk hA).elim
    · exact ⟨Finset.mem_insert.mpr (Or.inl (Fin.ext ha)), Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hb))⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext ha)), Finset.mem_insert.mpr (Or.inl (Fin.ext hb))⟩
    · exact (hnoZ2 h2).elim
  -- All edges lie in `F₀`, and `i0, iL, iR` all lie in the same component `c₀`!
  have hF0_edge : ∀ a b, d.blockAdj a b → a ∈ F₀ ∧ b ∈ F₀ := by
    intro a b hab
    rcases hab with ⟨r, hrk, hA, _⟩ | ⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ | ⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
    · exact (hno r hrk hA).elim
    · exact ⟨by simp [F₀, iL, Fin.ext_iff, ha], by simp [F₀, iR, Fin.ext_iff, hb]⟩
    · exact ⟨by simp [F₀, iR, Fin.ext_iff, ha], by simp [F₀, iL, Fin.ext_iff, hb]⟩
    · exact ⟨by simp [F₀, i0, Fin.ext_iff, ha], by simp [F₀, iR, Fin.ext_iff, hb]⟩
    · exact ⟨by simp [F₀, iR, Fin.ext_iff, ha], by simp [F₀, i0, Fin.ext_iff, hb]⟩
  have hF0_closed : ∀ a ∈ F₀, ∀ b, d.blockAdj a b → b ∈ F₀ := fun a _ b hab => (hF0_edge a b hab).2
  have hL_eq_R : d.compOf iL = d.compOf iR := by
    obtain ⟨w, hwR, _, hujw⟩ := hZ1
    have huj_in : d.uj ∈ d.blockList iL := by
      unfold blockList; simp only [iL, lt_self_iff_false, ↓reduceDIte]; exact List.getLast_mem _
    have hw_in : w ∈ d.blockList iR := by
      unfold blockList; simp only [iR, show ¬ d.j + 1 < d.j by omega, show ¬ d.j + 1 = d.j by omega, ↓reduceDIte]; exact hwR
    have h1 : (ctx.G.induce ((d.Sstar : Set α)ᶜ)).Adj
        ⟨d.uj, d.blockList_not_Sstar iL huj_in⟩
        ⟨w, d.blockList_not_Sstar iR hw_in⟩ := hujw
    exact (d.mk_eq_compOf_of_mem_blockList iL huj_in).symm.trans
      ((SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h1)).trans
        (d.mk_eq_compOf_of_mem_blockList iR hw_in))
  have h0_eq_R : d.compOf i0 = d.compOf iR := by
    obtain ⟨w, hwR, _, ha0w⟩ := hZ2
    have ha0_in : d.a 0 (Nat.zero_le _) ∈ d.blockList i0 := by
      unfold blockList; simp only [i0, show (0 : ℕ) < d.j by omega, ↓reduceDIte]; exact List.head_mem _
    have hw_in : w ∈ d.blockList iR := by
      unfold blockList; simp only [iR, show ¬ d.j + 1 < d.j by omega, show ¬ d.j + 1 = d.j by omega, ↓reduceDIte]; exact hwR
    have h1 : (ctx.G.induce ((d.Sstar : Set α)ᶜ)).Adj ⟨d.a 0 (Nat.zero_le _), d.blockList_not_Sstar i0 ha0_in⟩
        ⟨w, d.blockList_not_Sstar iR hw_in⟩ := ha0w
    exact (d.mk_eq_compOf_of_mem_blockList i0 ha0_in).symm.trans
      ((SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h1)).trans
        (d.mk_eq_compOf_of_mem_blockList iR hw_in))
  let c₀ := d.compOf i0
  have hi0U : i0 ∈ d.UBlocks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold blockRep; simp only [i0, show (0 : ℕ) < d.j by omega, ↓reduceDIte]; exact d.hT0U _ (List.getLast_mem _)⟩
  have hc0U : c₀ ∈ ctx.uComps d.Sstar := d.compOf_mem_uComps hi0U
  have hc0_nc : c₀ ∈ ctx.uNonCliqueComps d.Sstar :=
    d.comp_nonClique_of_two_blocks hc0U (fun h => by have := congrArg Fin.val h; dsimp [i0, iR] at this; omega) rfl h0_eq_R.symm
  -- Every `c ∈ uComps \ {c₀}` is a single block `T_m` (`m ∉ {0, j}`), so misses `z` and touches ALL `X_G`!
  have hother_props : ∀ c ∈ (ctx.uComps d.Sstar).erase c₀,
      (d.UBlocks.filter (fun i => d.compOf i = c)).card ≤ 1 ∧ ∀ x ∈ ctx.X_G, adjComp ctx.G d.Sstar x c := by
    intro c hc_er
    have ⟨hcne, hcU⟩ := Finset.mem_erase.mp hc_er
    obtain ⟨⟨v, hvS⟩, hvc⟩ := Quot.exists_rep c
    have hvU : v ∈ ctx.U := ctx.uComps_mem_U hcU hvS hvc
    have hvr0 : v ≠ ctx.r₀ := fun h => ctx.r₀_not_mem_U (h ▸ hvU)
    obtain ⟨i, hvi⟩ := d.exists_block_of_not_Sstar_ne_r0 hvS hvr0
    have hic : d.compOf i = c := (d.mk_eq_compOf_of_mem_blockList i hvi).symm.trans hvc
    have hiF0 : i ∉ F₀ := by
      intro hmem; apply hcne; rw [← hic]
      simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact hL_eq_R.trans h0_eq_R.symm
      · exact h0_eq_R.symm
    have hi_closed : ∀ a ∈ ({i} : Finset _), ∀ b, d.blockAdj a b → b ∈ ({i} : Finset _) := by
      intro a ha b hab; rw [Finset.mem_singleton] at ha; rw [ha] at hab
      exact (hiF0 (hF0_edge i b hab).1).elim
    constructor
    · have hsub : d.UBlocks.filter (fun t => d.compOf t = c) ⊆ {i} := by
        intro t ht; rw [Finset.mem_singleton]; by_contra hne'
        exact d.compOf_ne_of_closed_blockSet hi_closed (Finset.mem_singleton_self i)
          (Finset.notMem_singleton.mpr hne') (hic.trans (Finset.mem_filter.mp ht).2.symm)
      exact (Finset.card_le_card hsub).trans (by simp)
    · -- Show `¬ adjComp G S^* z c`, hence `∀ x ∈ X_G, adjComp G S^* x c`!
      refine (ctx.uComp_misses_le_one_X hcU).2 ?_
      rintro ⟨⟨u, huS⟩, huc, hzu⟩
      have huU : u ∈ ctx.U := ctx.uComps_mem_U hcU huS huc
      obtain ⟨iu, huiu⟩ := d.exists_block_of_not_Sstar_ne_r0 huS (fun h => ctx.r₀_not_mem_U (h ▸ huU))
      have hiuc : d.compOf iu = c := (d.mk_eq_compOf_of_mem_blockList iu huiu).symm.trans huc
      have hiu_eq : iu = i := by
        by_contra hne'
        exact d.compOf_ne_of_closed_blockSet hi_closed (Finset.mem_singleton_self i)
          (Finset.notMem_singleton.mpr hne') (hic.trans hiuc.symm)
      rw [hiu_eq] at huiu
      have hi0' : i.1 ≠ 0 := fun h => hiF0 (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hij' : i.1 ≠ d.j := fun h => hiF0 (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Fin.ext h))))
      have hij1' : i.1 ≠ d.j + 1 := fun h =>
        hiF0 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h))))
      unfold blockList at huiu; split_ifs at huiu
      · exact d.Z_head_miss_Tm (Or.inl hZ1) (by omega) (by omega) (by omega) huiu hzu.symm
      · exact d.Z_head_miss_Tm (Or.inl hZ1) (by omega) (by omega) (by omega) huiu hzu.symm
  -- Pick `x* ∈ X_G` touching `c₀`, hence touching ALL `c ∈ uComps S^*`!
  have hmiss_c0 : (ctx.X_G.filter (fun x => ¬ adjComp ctx.G d.Sstar x c₀)).card ≤ 1 :=
    (ctx.uComp_misses_le_one_X hc0U).1
  have hpartX := Finset.card_filter_add_card_filter_not (s := ctx.X_G) (fun x => adjComp ctx.G d.Sstar x c₀)
  rw [ctx.hXcard] at hpartX
  have hposX : 0 < (ctx.X_G.filter (fun x => adjComp ctx.G d.Sstar x c₀)).card := by have := ctx.hk4; omega
  obtain ⟨xstar, hxstar⟩ := Finset.card_pos.mp hposX
  have ⟨hxstarX, hxstarc0⟩ := Finset.mem_filter.mp hxstar
  have hall_adj : ∀ c ∈ ctx.uComps d.Sstar, adjComp ctx.G d.Sstar xstar c := by
    intro c hc
    by_cases heq : c = c₀
    · exact heq ▸ hxstarc0
    · exact (hother_props c (Finset.mem_erase.mpr ⟨heq, hc⟩)).2 xstar hxstarX
  have hbd3 : (ctx.uCliqueComps d.Sstar).card + 2 * (ctx.uNonCliqueComps d.Sstar).card ≤ ctx.s - 1 :=
    (ctx.double_count_kill_cut d.z_mem_U).2.2 ⟨xstar, hxstarX, hall_adj⟩
  -- Contradict `s + 1 = ∑ fiber ≤ 1 + (c_cl + 2 * c_nc) ≤ 1 + (s - 1) = s`!
  have hfib_c0_sub : d.UBlocks.filter (fun i => d.compOf i = c₀) ⊆ F₀ := by
    intro i hi; by_contra hiF0
    exact d.compOf_ne_of_closed_blockSet hF0_closed (by simp [F₀]) hiF0 ((Finset.mem_filter.mp hi).2.symm)
  have hfib_c0_le : (d.UBlocks.filter (fun i => d.compOf i = c₀)).card ≤ 3 :=
    (Finset.card_le_card hfib_c0_sub).trans (by
      calc F₀.card ≤ ({iL, iR} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)
  have hsum_fib : ∑ c ∈ ctx.uComps d.Sstar, (d.UBlocks.filter (fun i => d.compOf i = c)).card = ctx.s + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun i hi => d.compOf_mem_uComps hi), d.UBlocks_card]
  rw [← Finset.add_sum_erase _ _ hc0U] at hsum_fib
  have hsum_w := d.sum_comp_weights_eq
  rw [← Finset.add_sum_erase _ _ hc0U] at hsum_w
  simp only [hc0_nc, ↓reduceIte] at hsum_w
  have hrest_le : ∑ c ∈ (ctx.uComps d.Sstar).erase c₀, (d.UBlocks.filter (fun i => d.compOf i = c)).card ≤
      ∑ c ∈ (ctx.uComps d.Sstar).erase c₀, if c ∈ ctx.uNonCliqueComps d.Sstar then 2 else 1 :=
    Finset.sum_le_sum (fun c hc => by have := (hother_props c hc).1; split_ifs <;> omega)
  have ⟨hs4, _⟩ := ctx.s_bounds
  omega

/-- Reusable isolation kill: a `U`-block `i` with NO incident `blockAdj` edges cannot miss TWO distinct
vertices `s₁, s₂ ∈ S^*`! -/
private lemma block_cannot_miss_two (d : MinCaseAData ctx)
    {i : Fin (ctx.k + 2)} (hiU : d.blockRep i ∈ ctx.U)
    (hisol : ∀ i₂, ¬ d.blockAdj i i₂)
    {s₁ s₂ : α} (hs₁ : s₁ ∈ d.Sstar) (hs₂ : s₂ ∈ d.Sstar) (hne : s₁ ≠ s₂)
    (hm1 : ∀ u ∈ d.blockList i, ¬ ctx.G.Adj u s₁)
    (hm2 : ∀ u ∈ d.blockList i, ¬ ctx.G.Adj u s₂) : False := by
  classical
  let A := (d.blockList i).toFinset
  have hAne : A.Nonempty := ⟨d.blockRep i, List.mem_toFinset.mpr (d.blockRep_mem_blockList i)⟩
  have hAU : A ⊆ ctx.U := fun v hv => (d.blockList_subset_U_iff i).mp hiU v (List.mem_toFinset.mp hv)
  have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
  have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
      (d.Sstar.erase s₁).erase s₂ := by
    intro w hw
    obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
    have huL : u ∈ d.blockList i := List.mem_toFinset.mp huA
    have hwS : w ∈ d.Sstar := by
      by_contra hwnS
      have hcl : ∀ a ∈ ({i} : Finset _), ∀ b, d.blockAdj a b → b ∈ ({i} : Finset _) := by
        intro a ha b hab; rw [Finset.mem_singleton] at ha; subst ha; exact (hisol b hab).elim
      obtain ⟨i₂, hi₂, hwi₂⟩ := d.block_set_closed_in_Sstar hcl (Finset.mem_singleton_self i) huL hwnS huw
      rw [Finset.mem_singleton] at hi₂; subst hi₂
      exact hwA (List.mem_toFinset.mpr hwi₂)
    exact Finset.mem_erase.mpr ⟨fun h => hm2 u huL (h ▸ huw), Finset.mem_erase.mpr ⟨fun h => hm1 u huL (h ▸ huw), hwS⟩⟩
  have hs2e : s₂ ∈ d.Sstar.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩
  have hScard : d.Sstar.card = ctx.k + 1 := by
    rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
  have hcard := hge.trans (Finset.card_le_card hsub)
  rw [Finset.card_erase_of_mem hs2e, Finset.card_erase_of_mem hs₁, hScard] at hcard
  have := ctx.hk4; omega

/-- **Step 8 Final Checkmate**: Every `MinCaseAData ctx` yields `False`! -/
private lemma minCaseAData_false (d : MinCaseAData ctx) : False := by
  classical
  have hk4 := ctx.hk4; have hj1 := d.hj1; have hjk := d.hjk
  -- **Case 1 (`s ≤ k`)**: some segment `T_m` is `[y]` with `y ∈ Y^* \ {r₀}`!
  by_cases hexY : ∃ (m : ℕ) (hmk : m ≤ ctx.k), ∃ y ∈ ctx.Ystar.erase ctx.r₀, d.T m hmk = [y]
  · obtain ⟨m, hmk, y, hy, hTmy⟩ := hexY
    obtain ⟨r, hrk, hAdj⟩ := d.exists_HasAdjTH
    have hm0 : m ≠ 0 := fun h => by subst h; have := d.T0_len_ge2; rw [hTmy] at this; simp at this
    have hmj : m ≠ d.j := fun h => by subst h; have := d.Tj_len_ge3; rw [hTmy] at this; simp at this
    have hyY : y ∈ ctx.Ystar := Finset.mem_of_mem_erase hy
    have hmr : m ≠ r := by
      intro h; subst h
      have hbm : d.b m (by omega) = y := by unfold CaseAData.b; simp [hTmy]
      unfold HasAdjTH at hAdj; split_ifs at hAdj with h1
      · obtain ⟨w, hwL, _, hbw⟩ := hAdj
        rw [hbm] at hbw; exact (ctx.mem_U.mp (d.Lj_mem_U hwL)).1 (ctx.Ystar_adj_subset_X hyY hbw)
      · obtain ⟨w, hwT, _, hbw⟩ := hAdj
        rw [hbm] at hbw; exact (d.T_not_X_ne_r0 (by omega) hwT).1 (ctx.Ystar_adj_subset_X hyY hbw)
    have hmr1 : m ≠ r + 1 := by
      intro h; subst h
      have hnej : ¬ (r + 1 = d.j) := hmj
      unfold HasAdjTH at hAdj; simp only [hnej, ↓reduceDIte] at hAdj
      obtain ⟨w, hwT, hwb, _⟩ := hAdj
      have hbm : d.b (r + 1) (by omega) = y := by unfold CaseAData.b; simp [hTmy]
      have hwy : w = y := by simpa [hTmy] using hwT
      exact hwb (hwy.trans hbm.symm)
    have hyx : ctx.G.Adj y (d.x r hrk) := ctx.Ystar_adj_all_X hyY (d.x_mem_X r hrk)
    by_cases hmltk : m < ctx.k
    · exact d.adjTH_miss_Tm hrk hAdj (by omega) hmltk hmr hmr1 hmj (by rw [hTmy]; simp) hyx
    · have hmkeq : m = ctx.k := by omega
      subst hmkeq
      have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by omega)) ((d.T ctx.k le_rfl).head (d.T_ne ctx.k le_rfl)) := by
        have hxa := d.adj_x_a (ctx.k - 1) (by omega)
        have heq : d.a (ctx.k - 1 + 1) (by omega) = d.a ctx.k le_rfl := by unfold CaseAData.a CaseAData.T; congr 2; omega
        rwa [heq] at hxa
      have hno := d.adjTH_miss_Tk_end (r := r) (by omega) hAdj (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl)
        (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl) hHx
      have hlast : (d.T ctx.k le_rfl).getLast (d.T_ne ctx.k le_rfl) = y := by simp [hTmy]
      rw [hlast] at hno; exact hno hyx
  · -- **Cases 2 & 3 (`s = k + 1`)**: EVERY block `i : Fin (ctx.k + 2)` lies in `U`!
    push Not at hexY
    have hallU : ∀ i : Fin (ctx.k + 2), d.blockRep i ∈ ctx.U := by
      intro i; unfold blockRep; split_ifs
      · rcases d.T_dich (i := i.1) (by omega) with ⟨hU, _⟩ | ⟨y, hy, hTy⟩
        · exact hU _ (List.getLast_mem _)
        · exact (hexY i.1 (by omega) y hy hTy).elim
      · exact d.Lj_mem_U (List.getLast_mem _)
      · exact d.Rj_mem_U (d.Rj_last ▸ List.getLast_mem _)
      · rcases d.T_dich (i := i.1 - 1) (by omega) with ⟨hU, _⟩ | ⟨y, hy, hTy⟩
        · exact hU _ (List.getLast_mem _)
        · exact (hexY (i.1 - 1) (by omega) y hy hTy).elim
    by_cases hjk_eq : d.j = ctx.k
    · -- **Case 2 (`s = k + 1`, `j = k`)**
      obtain ⟨r₁, hr₁k, hAdj₁⟩ := d.exists_HasAdjTH
      by_cases hex2 : ∃ (r₂ : ℕ) (hr₂k : r₂ < ctx.k), r₂ ≠ r₁ ∧ d.HasAdjTH r₂ hr₂k
      · obtain ⟨r₂, hr₂k, hr₂ne, hAdj₂⟩ := hex2
        exact d.AR_cannot_miss_two hjk_eq (d.x_mem_X r₁ hr₁k) (d.x_mem_X r₂ hr₂k)
          (fun h => hr₂ne (d.x_inj hr₁k hr₂k h).symm)
          (fun HR hHRne hHRnd hHRch hHRmem hzH =>
            ⟨d.adjTH_miss_Rk_end hjk_eq hr₁k hAdj₁ hHRne hHRnd hHRch hHRmem hzH,
             d.adjTH_miss_Rk_end hjk_eq hr₂k hAdj₂ hHRne hHRnd hHRch hHRmem hzH⟩)
      · push Not at hex2
        by_cases hZ : d.HasZ1 ∨ d.HasZ2
        · -- Unique AdjTH `r₁` + Z1/Z2: pick `m ∈ {1, 3}` avoiding `{r₁, r₁ + 1}`!
          let m : ℕ := if r₁ ≤ 1 then 3 else 1
          have hm1 : 1 ≤ m := by dsimp only [m]; split_ifs <;> omega
          have hmk : m < ctx.k := by dsimp only [m]; split_ifs <;> omega
          have hmr1 : m ≠ r₁ := by dsimp only [m]; split_ifs <;> omega
          have hmr2 : m ≠ r₁ + 1 := by dsimp only [m]; split_ifs <;> omega
          let im : Fin (ctx.k + 2) := ⟨m, by omega⟩
          have hbl : d.blockList im = d.T m (by omega) := by
            unfold blockList; simp only [im, show m < d.j by omega, ↓reduceDIte]
          refine d.block_cannot_miss_two (i := im) (hallU im) ?_
            (Finset.mem_insert_of_mem (d.x_mem_X r₁ hr₁k)) (Finset.mem_insert_self _ _)
            (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X r₁ hr₁k))
            (fun u hu => by rw [hbl] at hu; exact d.adjTH_miss_Tm hr₁k hAdj₁ hm1 hmk hmr1 hmr2 (by omega) hu)
            (fun u hu => by rw [hbl] at hu; exact d.Z_head_miss_Tm hZ hm1 (by omega) (by omega) hu)
          intro i₂ hab
          rcases hab with ⟨r, hrk, hA, (⟨hlt, h1 | h2⟩ | ⟨hge, _⟩)⟩ | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
          · have hr_eq : r = r₁ := by by_contra hne; exact hex2 r hrk hne hA
            dsimp [im] at h1; omega
          · have hr_eq : r = r₁ := by by_contra hne; exact hex2 r hrk hne hA
            dsimp [im] at h2; omega
          · omega
          · dsimp [im] at h1; omega
          · dsimp [im] at h1; omega
          · dsimp [im] at h1; omega
          · dsimp [im] at h1; omega
        · -- Unique AdjTH `r₁` and NO Z1, NO Z2 → all edges in `{r₁, r₁ + 1}`!
          push Not at hZ
          refine d.not_all_blockAdj_in_pair (F := {⟨r₁, by omega⟩, ⟨r₁ + 1, by omega⟩})
            Finset.card_le_two (fun a b hab => ?_)
          rcases hab with ⟨r, hrk, hA, (⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ | ⟨hge, _⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
          · have hr_eq : r = r₁ := by by_contra hne; exact hex2 r hrk hne hA
            subst hr_eq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
          · have hr_eq : r = r₁ := by by_contra hne; exact hex2 r hrk hne hA
            subst hr_eq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
          · omega
          · exact (hZ.1 h1).elim
          · exact (hZ.2 h2).elim
    · -- **Case 3 (`s = k + 1`, `1 ≤ j ≤ k - 1`)**
      have hjk_lt : d.j < ctx.k := by omega
      -- Subcase 3a: two distinct `r₁, r₂ ≤ k - 2` with `HasAdjTH`
      by_cases h2low : ∃ (r₁ : ℕ) (h1 : r₁ + 2 ≤ ctx.k), d.HasAdjTH r₁ (by omega) ∧
          ∃ (r₂ : ℕ) (h2 : r₂ + 2 ≤ ctx.k), r₂ ≠ r₁ ∧ d.HasAdjTH r₂ (by omega)
      · obtain ⟨r₁, h1, hA₁, r₂, h2, hne, hA₂⟩ := h2low
        exact d.Ak_cannot_miss_two hjk_lt (s₁ := d.x r₁ (by omega)) (s₂ := d.x r₂ (by omega))
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by omega) h; omega, d.x_mem_X _ _⟩))
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by omega) h; omega, d.x_mem_X _ _⟩))
          (fun h => hne (d.x_inj (by omega) (by omega) h).symm)
          (fun Hk hHkne hHknd hHkch hHkmem hHx =>
            ⟨d.adjTH_miss_Tk_end h1 hA₁ hHkne hHknd hHkch hHkmem hHx,
             d.adjTH_miss_Tk_end h2 hA₂ hHkne hHknd hHkch hHkmem hHx⟩)
      · push Not at h2low
        -- Subcase 3b: some `r ≤ k - 2` with `HasAdjTH` AND `HasZ1 ∨ HasZ2`
        by_cases hlowZ : ∃ (r : ℕ) (hr : r + 2 ≤ ctx.k), d.HasAdjTH r (by omega) ∧ (d.HasZ1 ∨ d.HasZ2)
        · obtain ⟨r, hr, hA, hZ⟩ := hlowZ
          exact d.Ak_cannot_miss_two hjk_lt (s₁ := d.x r (by omega)) (s₂ := d.z)
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by omega) h; omega, d.x_mem_X _ _⟩))
            (Finset.mem_insert_self _ _)
            (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h.symm ▸ d.x_mem_X _ _))
            (fun Hk hHkne hHknd hHkch hHkmem hHx =>
              ⟨d.adjTH_miss_Tk_end hr hA hHkne hHknd hHkch hHkmem hHx,
               d.Z_head_miss_gt_end hZ hjk_lt le_rfl hHkne hHknd hHkch hHkmem hHx⟩)
        · push Not at hlowZ
          -- Subcase 3c: split on `HasAdjTH (k - 1)`
          by_cases hkm1 : d.HasAdjTH (ctx.k - 1) (by omega)
          · by_cases hmid : ∃ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ ctx.k), d.HasAdjTH r (by omega)
            · -- `HasAdjTH (k - 1)` + `HasAdjTH r` (`1 ≤ r ≤ k - 2`): `T₀` isolated, misses `x_r, x_{k-1}`!
              obtain ⟨r, hr1, hr2, hAr⟩ := hmid
              have hno0 : ¬ d.HasAdjTH 0 (by omega) := fun h0 => h2low r hr2 hAr 0 (by omega) (by omega) h0
              have hnoZ : ¬ d.HasZ1 ∧ ¬ d.HasZ2 := hlowZ r hr2 hAr
              let i0 : Fin (ctx.k + 2) := ⟨0, by omega⟩
              have hbl0 : d.blockList i0 = d.T 0 (Nat.zero_le _) := by
                unfold blockList; simp only [i0, show (0 : ℕ) < d.j by omega, ↓reduceDIte]
              refine d.block_cannot_miss_two (i := i0) (hallU i0) ?_
                (Finset.mem_insert_of_mem (d.x_mem_X r (by omega)))
                (Finset.mem_insert_of_mem (d.x_mem_X (ctx.k - 1) (by omega)))
                (fun h => by have := d.x_inj (by omega) (by omega) h; omega)
                (fun u hu => by rw [hbl0] at hu; exact d.adjTH_miss_T0 hr1 (by omega) hAr hu)
                (fun u hu => by rw [hbl0] at hu; exact d.adjTH_miss_T0 (by omega) (by omega) hkm1 hu)
              intro i₂ hab
              rcases hab with ⟨t, htk, hAt, (⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · dsimp [i0] at h1; subst h1; exact hno0 hAt
              · dsimp [i0] at h1; omega
              · dsimp [i0] at h1; omega
              · dsimp [i0] at h1; omega
              · exact hnoZ.1 h1
              · exact hnoZ.2 h2
            · push Not at hmid
              by_cases h0 : d.HasAdjTH 0 (by omega)
              · -- `HasAdjTH (k - 1)` + `HasAdjTH 0`: `T_2` (if `j ≠ 2`) or `L_2` (if `j = 2`) misses `x_0, x_{k-1}`!
                have hnoZ : ¬ d.HasZ1 ∧ ¬ d.HasZ2 := hlowZ 0 (by omega) h0
                by_cases hj2 : d.j = 2
                · let iL : Fin (ctx.k + 2) := ⟨2, by omega⟩
                  have hblL : d.blockList iL = d.Lj := by
                    unfold blockList; dsimp only [iL]
                    simp only [hj2.symm, lt_self_iff_false, ↓reduceDIte]
                  refine d.block_cannot_miss_two (i := iL) (hallU iL) ?_
                    (Finset.mem_insert_of_mem (d.x_mem_X 0 (by omega)))
                    (Finset.mem_insert_of_mem (d.x_mem_X (ctx.k - 1) (by omega)))
                    (fun h => by have := d.x_inj (by omega) (by omega) h; omega)
                    (fun u hu => by rw [hblL] at hu; exact d.adjTH_miss_Lj (by omega) (by omega) h0 hu)
                    (fun u hu => by rw [hblL] at hu; exact d.adjTH_miss_Lj (by omega) (by omega) hkm1 hu)
                  intro i₂ hab
                  rcases hab with ⟨t, htk, hAt, (⟨hlt, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨hge, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · dsimp [iL] at h1; omega
                  · dsimp [iL] at h1; exact hmid t (by omega) (by omega) hAt
                  · dsimp [iL] at h1; omega
                  · dsimp [iL] at h1; omega
                  · exact hnoZ.1 h1
                  · exact hnoZ.2 h2
                · let i2 : Fin (ctx.k + 2) := if 2 < d.j then ⟨2, by omega⟩ else ⟨3, by omega⟩
                  have hbl2 : d.blockList i2 = d.T 2 (by omega) := by
                    dsimp only [i2]; split_ifs with hlt
                    · unfold blockList; simp only [hlt, ↓reduceDIte]
                    · unfold blockList
                      simp only [show ¬ (3 < d.j) by omega, show ¬ (3 = d.j) by omega, show ¬ (3 = d.j + 1) by omega, ↓reduceDIte]
                  refine d.block_cannot_miss_two (i := i2) (hallU i2) ?_
                    (Finset.mem_insert_of_mem (d.x_mem_X 0 (by omega)))
                    (Finset.mem_insert_of_mem (d.x_mem_X (ctx.k - 1) (by omega)))
                    (fun h => by have := d.x_inj (by omega) (by omega) h; omega)
                    (fun u hu => by rw [hbl2] at hu; exact d.adjTH_miss_Tm (by omega) h0 (by omega) (by omega) (by omega) (by omega) (by omega) hu)
                    (fun u hu => by rw [hbl2] at hu; exact d.adjTH_miss_Tm (by omega) hkm1 (by omega) (by omega) (by omega) (by omega) (by omega) hu)
                  intro i₂ hab
                  rcases hab with ⟨t, htk, hAt, (⟨hlt, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨hge, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · dsimp only [i2] at h1; split_ifs at h1 <;> dsimp only at h1
                    · exact hmid t (by omega) (by omega) hAt
                    · omega
                  · dsimp only [i2] at h1; split_ifs at h1 <;> dsimp only at h1
                    · exact hmid t (by omega) (by omega) hAt
                    · omega
                  · dsimp only [i2] at h1; split_ifs at h1 <;> dsimp only at h1
                    · omega
                    · exact hmid t (by omega) (by omega) hAt
                  · dsimp only [i2] at h1; split_ifs at h1 <;> dsimp only at h1
                    · omega
                    · exact hmid t (by omega) (by omega) hAt
                  · exact hnoZ.1 h1
                  · exact hnoZ.2 h2
              · -- NO `r ≤ k - 2` has `HasAdjTH r`!
                have hnolow : ∀ (t : ℕ) (ht : t + 2 ≤ ctx.k), ¬ d.HasAdjTH t (by omega) := by
                  intro t ht hAt
                  by_cases ht0 : t = 0
                  · subst ht0; exact h0 hAt
                  · exact hmid t (by omega) ht hAt
                by_cases hZ : d.HasZ1 ∨ d.HasZ2
                · -- `HasAdjTH (k - 1)` + Z1/Z2: pick `m ∈ {1, 2}` with `m ≠ j`, `T_m` misses `x_{k-1}, z`!
                  let m : ℕ := if d.j = 1 then 2 else 1
                  have hm1 : 1 ≤ m := by dsimp only [m]; split_ifs <;> omega
                  have hmk2 : m + 2 ≤ ctx.k := by dsimp only [m]; split_ifs <;> omega
                  have hmj : m ≠ d.j := by dsimp only [m]; split_ifs <;> omega
                  let im : Fin (ctx.k + 2) := if m < d.j then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩
                  have hblm : d.blockList im = d.T m (by omega) := by
                    dsimp only [im]; split_ifs with hlt
                    · unfold blockList; simp only [hlt, ↓reduceDIte]
                    · unfold blockList
                      simp only [show ¬ (m + 1 < d.j) by omega, show ¬ (m + 1 = d.j) by omega,
                        show ¬ (m + 1 = d.j + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
                  refine d.block_cannot_miss_two (i := im) (hallU im) ?_
                    (Finset.mem_insert_of_mem (d.x_mem_X (ctx.k - 1) (by omega)))
                    (Finset.mem_insert_self _ _)
                    (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X _ _))
                    (fun u hu => by rw [hblm] at hu; exact d.adjTH_miss_Tm (by omega) hkm1 hm1 (by omega) (by omega) (by omega) hmj hu)
                    (fun u hu => by rw [hblm] at hu; exact d.Z_head_miss_Tm hZ hm1 (by omega) hmj hu)
                  intro i₂ hab
                  rcases hab with ⟨t, htk, hAt, (⟨hlt, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨hge, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)⟩ | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩ | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩
                  · exact hnolow t (by omega) hAt
                  · exact hnolow t (by omega) hAt
                  · by_cases ht : t + 2 ≤ ctx.k
                    · exact hnolow t ht hAt
                    · dsimp only [im] at h1; split_ifs at h1 <;> dsimp only at h1 <;> omega
                  · by_cases ht : t + 2 ≤ ctx.k
                    · exact hnolow t ht hAt
                    · dsimp only [im] at h1; split_ifs at h1 <;> dsimp only at h1 <;> omega
                  · dsimp only [im] at h1; split_ifs at h1 <;> dsimp only at h1 <;> omega
                  · dsimp only [im] at h1; split_ifs at h1 <;> dsimp only at h1 <;> omega
                  · dsimp only [im] at h1; split_ifs at h1; dsimp only at h1; omega
                  · dsimp only [im] at h1; split_ifs at h1 <;> dsimp only at h1 <;> omega
                · -- ONLY `HasAdjTH (k - 1)` and NO Z1/Z2 → all edges in `{k, k + 1}`!
                  push Not at hZ
                  refine d.not_all_blockAdj_in_pair (F := {⟨ctx.k, by omega⟩, ⟨ctx.k + 1, by omega⟩})
                    Finset.card_le_two (fun a b hab => ?_)
                  rcases hab with ⟨t, htk, hAt, (⟨hlt, _⟩ | ⟨hge, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact (hnolow t (by omega) hAt).elim
                  · have hteq : t = ctx.k - 1 := by by_contra hne; exact hnolow t (by omega) hAt
                    exact ⟨by simp [Fin.ext_iff, ha, hteq]; omega, by simp [Fin.ext_iff, hb, hteq]; omega⟩
                  · have hteq : t = ctx.k - 1 := by by_contra hne; exact hnolow t (by omega) hAt
                    exact ⟨by simp [Fin.ext_iff, ha, hteq]; omega, by simp [Fin.ext_iff, hb, hteq]; omega⟩
                  · exact (hZ.1 h1).elim
                  · exact (hZ.2 h2).elim
          · -- `¬ HasAdjTH (k - 1)`: obtain unique `r ≤ k - 2` from `exists_HasAdjTH`!
            obtain ⟨r, hrk, hAr⟩ := d.exists_HasAdjTH
            have hr2 : r + 2 ≤ ctx.k := by
              by_contra hlt; have hreq : r = ctx.k - 1 := by omega
              subst hreq; exact hkm1 hAr
            have hnoZ : ¬ d.HasZ1 ∧ ¬ d.HasZ2 := hlowZ r hr2 hAr
            by_cases hrj : r < d.j
            · refine d.not_all_blockAdj_in_pair (F := {⟨r, by omega⟩, ⟨r + 1, by omega⟩})
                Finset.card_le_two (fun a b hab => ?_)
              rcases hab with ⟨t, htk, hAt, (⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ | ⟨hge, _⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                subst hteq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                subst hteq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                omega
              · exact (hnoZ.1 h1).elim
              · exact (hnoZ.2 h2).elim
            · refine d.not_all_blockAdj_in_pair (F := {⟨r + 1, by omega⟩, ⟨r + 2, by omega⟩})
                Finset.card_le_two (fun a b hab => ?_)
              rcases hab with ⟨t, htk, hAt, (⟨hlt, _⟩ | ⟨_, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩)⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                omega
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                subst hteq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
              · have hteq : t = r := by
                  by_contra hne
                  by_cases ht2 : t + 2 ≤ ctx.k
                  · exact h2low r hr2 hAr t ht2 hne hAt
                  · have htkm1 : t = ctx.k - 1 := by omega
                    subst htkm1; exact hkm1 hAt
                subst hteq; exact ⟨by simp [Fin.ext_iff, ha], by simp [Fin.ext_iff, hb]⟩
              · exact (hnoZ.1 h1).elim
              · exact (hnoZ.2 h2).elim

end MinCaseAData

/-- **Main Case A Elimination Theorem (`b2_not_caseA`, Theorem B2.7)**: Under Subcase B2 (`k ≥ 4`),
NO valid path `P` has `T₀ ⊆ U` with `T₀.head` adjacent to a vertex in `U \ T₀`.
Matches `WOW199.b2_exists_caseA` verbatim so `b2_not_caseA ctx (b2_exists_caseA ctx) : False`. -/
theorem b2_not_caseA
    {α : Type*} [Fintype α] [DecidableEq α] (ctx : B2Setup α) :
    ¬ ∃ (P : List α) (hP : ctx.IsValidPath P),
      (∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U) ∧
      ∃ w ∈ ctx.U,
        w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∧
        ctx.G.Adj
          (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
            (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w := by
  intro hA
  obtain ⟨d⟩ := exists_minCaseAData ctx hA
  exact d.minCaseAData_false

end Step8

end WOW199
