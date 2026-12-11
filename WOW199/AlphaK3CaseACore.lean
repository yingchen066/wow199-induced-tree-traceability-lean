/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.AlphaK3Context

/-!
# Subcase B2, Case A Core Engine & Steps 1–5 (`WOW199.AlphaK3CaseACore`)

First half of the Subcase B2, Case A elimination for all `k ≥ 4`, consumed by
`WOW199.AlphaK3CaseA` for Steps 6–8 and `b2_not_caseA`:

1. **Section 0**: Helper list/chain lemmas, `CaseAData`, and segment-range combinators.
2. **Section 1**: **Theorem B2.1 (`b2_caseA_Wplus_indep`)** — first neighbor `z ∈ int(T_j)` of
   `a₀ := T₀.head` gives an `(s + 1)`-independent set `W^+ ⊆ U \ {z}` and exact `(k + 3)`-MIS
   `I^* = Y^* ∪ W^+` — plus Step 1 minimality (`MinCaseAData`, `S^* := X_G ∪ {z}`).
3. **Section 2 (Step 2)**: `T₀, L_j` cliques, `I_R^{S^*}`, `I_L+` & `UNIVERSAL-DUAL-MIS`,
   `Q_{a_p, b_k}`, `Q_{p ≤ j ≤ q}`, and `T_k` (`j < k`) / `R_k` (`j = k`) cliques.
4. **Section 3 (Step 3)**: `T_k-COMPLETELY-ISOLATED` & `R_k-COMPLETELY-ISOLATED` (`A_k`/`A_R`).
5. **Section 4 (Step 4)**: `NO-OPPOSITE-END-CYCLE-EDGES`.
6. **Section 5 (Step 5)**: `ALL-BLOCKS-ARE-CLIQUES`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Helper List/Chain Lemmas, `CaseAData`, and Segment-Range Engine -/

section ListHelpers

/-- Every vertex in a clique list of length `≥ 2` distinct from `b` is in `segHamHeads`. -/
lemma mem_segHamHeads_of_clique {α : Type*} [Fintype α] [DecidableEq α]
    (ctx : B2Setup α) {T : List α}
    (hTne : T ≠ []) (hcl : ctx.G.IsClique (T.toFinset : Set α))
    {u : α} (hu : u ∈ T) (huneb : u ≠ T.getLast hTne) :
    u ∈ ctx.segHamHeads T (T.getLast hTne) := by
  have hcl' : ∀ x ∈ T.toFinset, ∀ y ∈ T.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => hcl hx hy hxy
  obtain ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := clique_chain_between_bj hcl'
    (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.getLast_mem hTne)) huneb
  exact ctx.mem_segHamHeads.mpr ⟨hu, huneb, H, hHne, hHnd, hHch,
    fun v => by rw [hHmem v, List.mem_toFinset], hHh, hHl⟩

/-- Any list of length `≤ 2` that is a `G`-chain is automatically a clique. -/
lemma isClique_of_chain_len_le_two {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {T : List α} (hch : T.IsChain G.Adj) (hlen : T.length ≤ 2) :
    G.IsClique (T.toFinset : Set α) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, List.mem_toFinset] at hx hy
  match T, hch, hlen, hx, hy with
  | [], _, _, hx, _ => cases hx
  | [a], _, _, hx, hy =>
    simp only [List.mem_singleton] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | [a, b], hch, _, hx, hy =>
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hxy rfl).elim
  | _ :: _ :: _ :: _, _, hlen, _, _ => simp at hlen

/-- A `G`-chain on `L` has length equal to `T.length` if both are `Nodup` with the same elements. -/
lemma length_eq_of_nodup_mem_iff {β : Type*} [DecidableEq β] {L T : List β}
    (hLnd : L.Nodup) (hTnd : T.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ T) :
    L.length = T.length := by
  have hset : L.toFinset = T.toFinset := by ext v; simp [hmem v]
  rw [← List.toFinset_card_of_nodup hLnd, hset, List.toFinset_card_of_nodup hTnd]

/-- Helper for chaining `IsChain G.Adj` across `A ++ B` with explicit `getLast`/`head` proofs. -/
lemma chain_app {α : Type*} {G : SimpleGraph α} {A B : List α}
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hadj : G.Adj (A.getLast hAne) (B.head hBne)) :
    (A ++ B).IsChain G.Adj :=
  isChain_append_adj_of hA hB (fun _ _ => hadj)

/-- Helper for chaining `IsChain G.Adj` across `A ++ x :: B`. -/
lemma chain_app_cons {α : Type*} {G : SimpleGraph α} {A B : List α} {x : α}
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (h1 : G.Adj (A.getLast hAne) x) (h2 : G.Adj x (B.head hBne)) :
    (A ++ x :: B).IsChain G.Adj :=
  chain_app hA (isChain_cons_of_head hBne h2 hB) hAne (List.cons_ne_nil _ _) (by simpa using h1)

/-- Sum of lengths of segments `Ts[lo .. hi]` (inclusive). -/
def segSumLen {α : Type*} (Ts : List (List α)) (lo hi : ℕ) : ℕ :=
  ((Ts.drop lo).take (hi + 1 - lo)).foldr (fun T acc => T.length + acc) 0

lemma segSumLen_singleton {α : Type*} {Ts : List (List α)} {i : ℕ} (hi : i < Ts.length) :
    segSumLen Ts i i = Ts[i].length := by
  unfold segSumLen
  have h1 : i + 1 - i = 1 := by omega
  rw [h1]
  have htake : (Ts.drop i).take 1 = [Ts[i]] := by
    have hlt : 0 < (Ts.drop i).length := by simp; omega
    cases h : Ts.drop i with
    | nil => rw [h] at hlt; simp at hlt
    | cons a t =>
      simp only [List.take_succ_cons, List.take_zero]
      congr 1
      have h0 : (Ts.drop i)[0]'hlt = a := by simp [h]
      rw [← h0, List.getElem_drop]; congr 1
  rw [htake]; simp

lemma segSumLen_split {α : Type*} {Ts : List (List α)} {lo m hi : ℕ}
    (h1 : lo ≤ m) (h2 : m < hi) (_hhi : hi < Ts.length) :
    segSumLen Ts lo hi = segSumLen Ts lo m + segSumLen Ts (m + 1) hi := by
  unfold segSumLen
  have heq : (Ts.drop lo).take (hi + 1 - lo) =
      (Ts.drop lo).take (m + 1 - lo) ++ (Ts.drop (m + 1)).take (hi + 1 - (m + 1)) := by
    have hsplit := (List.take_append_drop (m + 1 - lo) ((Ts.drop lo).take (hi + 1 - lo))).symm
    rw [List.take_take, Nat.min_eq_left (by omega)] at hsplit
    rw [List.drop_take, List.drop_drop] at hsplit
    have ha : lo + (m + 1 - lo) = m + 1 := by omega
    have hb : hi + 1 - lo - (m + 1 - lo) = hi + 1 - (m + 1) := by omega
    rw [ha, hb] at hsplit
    exact hsplit
  rw [heq, List.foldr_append]
  generalize ((Ts.drop (m + 1)).take (hi + 1 - (m + 1))).foldr (fun T acc => T.length + acc) 0 = b
  induction (Ts.drop lo).take (m + 1 - lo) with
  | nil => simp
  | cons a t ih => simp [ih]; omega

lemma interleave_length_foldr {α : Type*} {Ts : List (List α)} {xs : List α}
    (hlen : Ts.length = xs.length + 1) :
    (interleave Ts xs).length = Ts.foldr (fun T acc => T.length + acc) 0 + xs.length := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil => simp [interleave]
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave, List.length_append, List.length_cons, List.foldr_cons]
      rw [ih hlen]; omega

end ListHelpers

section CaseAEngine

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Core Case A configuration: a valid path `P` with `T₀ ⊆ U` and a first neighbor `z ∈ int(T_j)`
of `a₀ := T₀.head` along `T_j = Lj ++ z :: Rj`. -/
structure CaseAData {α : Type*} [Fintype α] [DecidableEq α] (ctx : B2Setup α) where
  P : List α
  hP : ctx.IsValidPath P
  j : ℕ
  hj1 : 1 ≤ j
  hjk : j ≤ ctx.k
  Lj : List α
  z : α
  Rj : List α
  hT0U : ∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U
  hTj_eq : (splitByX ctx.X_G P)[j]'(by rw [ctx.splitByX_length_eq hP]; omega) = Lj ++ z :: Rj
  hLj_ne : Lj ≠ []
  hRj_ne : Rj ≠ []
  ha0z : ctx.G.Adj
    (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
      (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) z
  hmin_z : ∀ u ∈ Lj, ¬ ctx.G.Adj
    (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
      (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) u

namespace CaseAData

variable {ctx : B2Setup α}

abbrev Ts (d : CaseAData ctx) : List (List α) := splitByX ctx.X_G d.P
abbrev xs (d : CaseAData ctx) : List α := d.P.filter (fun u => decide (u ∈ ctx.X_G))

lemma Ts_len (d : CaseAData ctx) : d.Ts.length = ctx.k + 1 := ctx.splitByX_length_eq d.hP
lemma xs_len (d : CaseAData ctx) : d.xs.length = ctx.k := ctx.filter_X_length_eq d.hP
lemma Ts_len_xs (d : CaseAData ctx) : d.Ts.length = d.xs.length + 1 := by rw [d.Ts_len, d.xs_len]
lemma P_eq (d : CaseAData ctx) : d.P = interleave d.Ts d.xs := (interleave_splitByX ctx.X_G d.P).symm
lemma P_len (d : CaseAData ctx) : d.P.length = Fintype.card α - 1 := ctx.valid_length d.hP
lemma seg_ne (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k) : d.Ts[i]'(by rw [d.Ts_len]; omega) ≠ [] :=
  ctx.splitByX_seg_ne_nil d.hP _ (List.getElem_mem _)

def T (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k := by omega) : List α :=
  d.Ts[i]'(by rw [d.Ts_len]; omega)

def x (d : CaseAData ctx) (i : ℕ) (hi : i < ctx.k := by omega) : α :=
  d.xs[i]'(by rw [d.xs_len]; omega)

def a (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k := by omega) : α :=
  (d.T i hi).head (d.seg_ne i hi)

def b (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k := by omega) : α :=
  (d.T i hi).getLast (d.seg_ne i hi)

def uj (d : CaseAData ctx) : α := d.Lj.getLast d.hLj_ne
def zp (d : CaseAData ctx) : α := d.Rj.head d.hRj_ne
def Sstar (d : CaseAData ctx) : Finset α := insert d.z ctx.X_G

lemma T_ne (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k) : d.T i hi ≠ [] := d.seg_ne i hi
lemma T_nodup (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k) : (d.T i hi).Nodup :=
  ctx.splitByX_seg_nodup d.hP _ (List.getElem_mem _)
lemma T_chain (d : CaseAData ctx) (i : ℕ) (hi : i ≤ ctx.k) : (d.T i hi).IsChain ctx.G.Adj :=
  ctx.splitByX_seg_isChain d.hP _ (List.getElem_mem _)

lemma T_disj (d : CaseAData ctx) {i₁ i₂ : ℕ} (h1 : i₁ ≤ ctx.k) (h2 : i₂ ≤ ctx.k) (hne : i₁ ≠ i₂)
    {u : α} (hu1 : u ∈ d.T i₁ h1) : u ∉ d.T i₂ h2 :=
  ctx.splitByX_seg_disjoint d.hP i₁ (by rw [d.Ts_len]; omega) i₂ (by rw [d.Ts_len]; omega) hne u hu1

lemma x_mem_X (d : CaseAData ctx) (i : ℕ) (hi : i < ctx.k) : d.x i hi ∈ ctx.X_G :=
  (ctx.mem_filter_X d.hP _).mp (List.getElem_mem _)

lemma x_inj (d : CaseAData ctx) {i₁ i₂ : ℕ} (h1 : i₁ < ctx.k) (h2 : i₂ < ctx.k)
    (heq : d.x i₁ h1 = d.x i₂ h2) : i₁ = i₂ := by
  have hnd := ctx.filter_X_nodup d.hP
  have hfin : (⟨i₁, by rw [d.xs_len]; omega⟩ : Fin d.xs.length) = ⟨i₂, by rw [d.xs_len]; omega⟩ :=
    List.nodup_iff_injective_getElem.mp hnd heq
  exact congrArg Fin.val hfin

lemma r0_adj_x (d : CaseAData ctx) (i : ℕ) (hi : i < ctx.k) : ctx.G.Adj ctx.r₀ (d.x i hi) :=
  (ctx.hNr₀ _).mpr (d.x_mem_X i hi)

lemma adj_b_x (d : CaseAData ctx) (i : ℕ) (hi : i < ctx.k) :
    ctx.G.Adj (d.b i (by omega)) (d.x i hi) :=
  (ctx.splitByX_adj_sep d.hP (i := i) (by rw [d.xs_len]; omega)).1

lemma adj_x_a (d : CaseAData ctx) (i : ℕ) (hi : i < ctx.k) :
    ctx.G.Adj (d.x i hi) (d.a (i + 1) (by omega)) :=
  (ctx.splitByX_adj_sep d.hP (i := i) (by rw [d.xs_len]; omega)).2

lemma Tj_split (d : CaseAData ctx) : d.T d.j d.hjk = d.Lj ++ d.z :: d.Rj := d.hTj_eq

lemma Tj_len_ge3 (d : CaseAData ctx) : 3 ≤ (d.T d.j d.hjk).length := by
  have h1 := List.length_pos_of_ne_nil d.hLj_ne
  have h2 := List.length_pos_of_ne_nil d.hRj_ne
  have heq := congrArg List.length d.Tj_split
  simp only [List.length_append, List.length_cons] at heq; omega

lemma Tj_len_eq (d : CaseAData ctx) : (d.T d.j d.hjk).length = d.Lj.length + 1 + d.Rj.length := by
  have heq := congrArg List.length d.Tj_split
  simp only [List.length_append, List.length_cons] at heq; omega

lemma Lj_head (d : CaseAData ctx) : d.Lj.head d.hLj_ne = d.a d.j d.hjk := by
  unfold a
  have h1 : (d.Lj ++ d.z :: d.Rj).head (List.append_ne_nil_of_left_ne_nil d.hLj_ne _) = d.Lj.head d.hLj_ne :=
    List.head_append_of_ne_nil d.hLj_ne
  rw [← h1]; simp only [d.Tj_split]

lemma Rj_last (d : CaseAData ctx) : d.Rj.getLast d.hRj_ne = d.b d.j d.hjk := by
  unfold b
  have h1 : (d.Lj ++ d.z :: d.Rj).getLast (List.append_ne_nil_of_left_ne_nil d.hLj_ne _) =
      d.Rj.getLast d.hRj_ne := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRj_ne]
  rw [← h1]; simp only [d.Tj_split]

lemma Lj_nodup (d : CaseAData ctx) : d.Lj.Nodup :=
  (List.nodup_append.mp (d.Tj_split ▸ d.T_nodup d.j d.hjk)).1

lemma Rj_nodup (d : CaseAData ctx) : d.Rj.Nodup :=
  (List.nodup_cons.mp (List.nodup_append.mp (d.Tj_split ▸ d.T_nodup d.j d.hjk)).2.1).2

lemma z_not_mem_Lj (d : CaseAData ctx) : d.z ∉ d.Lj := fun hz =>
  (List.nodup_append.mp (d.Tj_split ▸ d.T_nodup d.j d.hjk)).2.2 d.z hz d.z List.mem_cons_self rfl

lemma z_not_mem_Rj (d : CaseAData ctx) : d.z ∉ d.Rj :=
  (List.nodup_cons.mp (List.nodup_append.mp (d.Tj_split ▸ d.T_nodup d.j d.hjk)).2.1).1

lemma Lj_disj_Rj (d : CaseAData ctx) {u : α} (hu : u ∈ d.Lj) : u ∉ d.Rj := fun huR =>
  (List.nodup_append.mp (d.Tj_split ▸ d.T_nodup d.j d.hjk)).2.2 u hu u (List.mem_cons_of_mem _ huR) rfl

lemma Lj_chain (d : CaseAData ctx) : d.Lj.IsChain ctx.G.Adj :=
  isChain_of_append_l_bj (d.Tj_split ▸ d.T_chain d.j d.hjk)

lemma Rj_chain (d : CaseAData ctx) : d.Rj.IsChain ctx.G.Adj :=
  (isChain_cons_head_tail d.hRj_ne (isChain_of_append_r_bj (d.Tj_split ▸ d.T_chain d.j d.hjk))).2

lemma adj_uj_z (d : CaseAData ctx) : ctx.G.Adj d.uj d.z := by
  have h := adj_across_append_bj (d.Tj_split ▸ d.T_chain d.j d.hjk) d.hLj_ne (List.cons_ne_nil _ _)
  simpa only [uj, List.head_cons] using h

lemma adj_z_zp (d : CaseAData ctx) : ctx.G.Adj d.z d.zp :=
  (isChain_cons_head_tail d.hRj_ne (isChain_of_append_r_bj (d.Tj_split ▸ d.T_chain d.j d.hjk))).1

lemma T_mem_U_of_len2 (d : CaseAData ctx) {i : ℕ} (hi : i ≤ ctx.k) (h2 : 2 ≤ (d.T i hi).length) :
    ∀ v ∈ d.T i hi, v ∈ ctx.U := by
  rcases (ctx.splitByX_spec d.hP).2.2.2.2.2.2.2.2.2.2.2.2.1 (d.T i hi) (List.getElem_mem _) with
    ⟨hU, _⟩ | ⟨y, _, heq⟩
  · exact hU
  · rw [heq] at h2; simp at h2

lemma T_dich (d : CaseAData ctx) {i : ℕ} (hi : i ≤ ctx.k) :
    ((∀ v ∈ d.T i hi, v ∈ ctx.U) ∧ 2 ≤ (d.T i hi).length) ∨
    (∃ y ∈ ctx.Ystar.erase ctx.r₀, d.T i hi = [y]) :=
  (ctx.splitByX_spec d.hP).2.2.2.2.2.2.2.2.2.2.2.2.1 (d.T i hi) (List.getElem_mem _)

lemma T0_len_ge2 (d : CaseAData ctx) : 2 ≤ (d.T 0 (Nat.zero_le _)).length := by
  rcases d.T_dich (Nat.zero_le _) with ⟨_, h2⟩ | ⟨y, hy, heq⟩
  · exact h2
  · have hyU : y ∈ ctx.U := d.hT0U y (by rw [show (splitByX ctx.X_G d.P)[0]'(by rw [d.Ts_len]; omega) = [y] from heq]; simp)
    exact ((ctx.mem_U.mp hyU).2 (Finset.mem_erase.mp hy).2).elim

lemma Tj_U (d : CaseAData ctx) : ∀ v ∈ d.T d.j d.hjk, v ∈ ctx.U :=
  d.T_mem_U_of_len2 d.hjk (by have := d.Tj_len_ge3; omega)

lemma z_mem_U (d : CaseAData ctx) : d.z ∈ ctx.U := d.Tj_U d.z (by rw [d.Tj_split]; simp)
lemma Lj_mem_U (d : CaseAData ctx) {v : α} (hv : v ∈ d.Lj) : v ∈ ctx.U :=
  d.Tj_U v (by rw [d.Tj_split]; exact List.mem_append_left _ hv)
lemma Rj_mem_U (d : CaseAData ctx) {v : α} (hv : v ∈ d.Rj) : v ∈ ctx.U :=
  d.Tj_U v (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))

lemma T_not_X_ne_r0 (d : CaseAData ctx) {i : ℕ} (hi : i ≤ ctx.k) {v : α} (hv : v ∈ d.T i hi) :
    v ∉ ctx.X_G ∧ v ≠ ctx.r₀ :=
  (ctx.splitByX_spec d.hP).2.2.2.2.2.2.2.2.1 (d.T i hi) (List.getElem_mem _) v hv

lemma not_adj_r0_T (d : CaseAData ctx) {i : ℕ} (hi : i ≤ ctx.k) {v : α} (hv : v ∈ d.T i hi) :
    ¬ ctx.G.Adj ctx.r₀ v := fun h => (d.T_not_X_ne_r0 hi hv).1 ((ctx.hNr₀ v).mp h)

lemma a0_adj_z (d : CaseAData ctx) : ctx.G.Adj (d.a 0 (Nat.zero_le _)) d.z := d.ha0z

lemma a0_not_adj_Lj (d : CaseAData ctx) {u : α} (hu : u ∈ d.Lj) :
    ¬ ctx.G.Adj (d.a 0 (Nat.zero_le _)) u := d.hmin_z u hu

/-- Total length identity: `segSumLen d.Ts 0 ctx.k + ctx.k = Fintype.card α - 1`. -/
lemma total_segSumLen (d : CaseAData ctx) : segSumLen d.Ts 0 ctx.k + ctx.k = Fintype.card α - 1 := by
  have h1 := interleave_length_foldr d.Ts_len_xs
  rw [← d.P_eq, d.P_len, d.xs_len] at h1
  have h2 : segSumLen d.Ts 0 ctx.k = d.Ts.foldr (fun T acc => T.length + acc) 0 := by
    unfold segSumLen
    rw [List.drop_zero, List.take_of_length_le (by rw [d.Ts_len]; omega)]
  omega

/-- Exhaustive decomposition of `α` along `P`. -/
lemma mem_univ_decomp (d : CaseAData ctx) (v : α) :
    v = ctx.r₀ ∨ v = d.z ∨ v ∈ d.Lj ∨ v ∈ d.Rj ∨
    (∃ (r : ℕ) (hr : r ≤ ctx.k), r ≠ d.j ∧ v ∈ d.T r hr) ∨
    (∃ (r : ℕ) (hr : r < ctx.k), v = d.x r hr) := by
  by_cases hvr : v = ctx.r₀
  · exact Or.inl hvr
  · have hvP : v ∈ interleave d.Ts d.xs := d.P_eq ▸ (d.hP.2.2 v).mpr hvr
    rw [mem_interleave d.Ts_len_xs] at hvP
    rcases hvP with ⟨S, hS, hvS⟩ | hvxs
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hS
      have hrk : r ≤ ctx.k := by rw [d.Ts_len] at hr; omega
      by_cases hrj : r = d.j
      · subst hrj
        have hvTj : v ∈ d.Lj ++ d.z :: d.Rj := d.Tj_split ▸ hvS
        rcases List.mem_append.mp hvTj with hL | hR
        · exact Or.inr (Or.inr (Or.inl hL))
        · rcases List.mem_cons.mp hR with rfl | hR'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hR')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hrk, hrj, hvS⟩))))
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hvxs
      have hrk : r < ctx.k := by rw [d.xs_len] at hr; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hrk, rfl⟩))))

/-! #### Segment-Range Combinators (`rng`, `rngToL`, `RtoRng`, `HtoSeg`, `HtoRng`, `rngToL_H`, `rngSetLast`) -/

/-- Segment sub-chain `T[lo] - x[lo] - ... - T[hi]` for `lo ≤ hi ≤ k`. -/
def rng (d : CaseAData ctx) (lo hi : ℕ) : List α :=
  interleave ((d.Ts.drop lo).take (hi + 1 - lo)) ((d.xs.drop lo).take (hi - lo))

lemma rng_take_len (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) :
    ((d.Ts.drop lo).take (hi + 1 - lo)).length = ((d.xs.drop lo).take (hi - lo)).length + 1 := by
  simp [d.Ts_len, d.xs_len]; omega

lemma rng_take_ne (d : CaseAData ctx) {lo hi : ℕ} :
    ∀ S ∈ (d.Ts.drop lo).take (hi + 1 - lo), S ≠ [] := fun S hS =>
  ctx.splitByX_seg_ne_nil d.hP S (List.mem_of_mem_drop (List.mem_of_mem_take hS))

lemma rng_ne (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) : d.rng lo hi ≠ [] :=
  (interleave_ne_nil_head_last (d.rng_take_len h1 h2) d.rng_take_ne).1

lemma rng_head (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) :
    (d.rng lo hi).head (d.rng_ne h1 h2) = d.a lo (by omega) := by
  have h := (interleave_ne_nil_head_last (d.rng_take_len h1 h2) d.rng_take_ne).2.1
  have hget : ((d.Ts.drop lo).take (hi + 1 - lo))[0]'(by simp [d.Ts_len]; omega) = d.T lo (by omega) := by
    simp [T]
  simpa only [rng, hget, a] using h

lemma rng_last (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) :
    (d.rng lo hi).getLast (d.rng_ne h1 h2) = d.b hi h2 := by
  have h := (interleave_ne_nil_head_last (d.rng_take_len h1 h2) d.rng_take_ne).2.2
  have hlenx : ((d.xs.drop lo).take (hi - lo)).length = hi - lo := by simp [d.xs_len]; omega
  have hget : ((d.Ts.drop lo).take (hi + 1 - lo))[((d.xs.drop lo).take (hi - lo)).length]'(by
      simp [d.Ts_len, d.xs_len]; omega) = d.T hi h2 := by
    simp only [hlenx, List.getElem_take, List.getElem_drop, T]
    congr 1; omega
  simpa only [rng, hget, b] using h

lemma rng_chain (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) :
    (d.rng lo hi).IsChain ctx.G.Adj := by
  refine interleave_isChain_mk (d.rng_take_len h1 h2) d.rng_take_ne ?_ ?_
  · intro i hi'
    have hget : ((d.Ts.drop lo).take (hi + 1 - lo))[i]'hi' = d.T (lo + i) (by simp [d.Ts_len] at hi'; omega) := by
      simp [T]
    rw [hget]; exact d.T_chain (lo + i) (by simp [d.Ts_len] at hi'; omega)
  · intro i hi'
    have hi_lt : lo + i < ctx.k := by simp [d.xs_len] at hi'; omega
    have hT1 : ((d.Ts.drop lo).take (hi + 1 - lo))[i]'(by simp [d.Ts_len, d.xs_len] at hi' ⊢; omega) =
        d.T (lo + i) (by omega) := by simp [T]
    have hT2 : ((d.Ts.drop lo).take (hi + 1 - lo))[i + 1]'(by simp [d.Ts_len, d.xs_len] at hi' ⊢; omega) =
        d.T (lo + i + 1) (by omega) := by simp [T, Nat.add_assoc]
    have hx : ((d.xs.drop lo).take (hi - lo))[i]'hi' = d.x (lo + i) hi_lt := by simp [x]
    simpa only [hT1, hT2, hx, a, b] using ⟨d.adj_b_x (lo + i) hi_lt, d.adj_x_a (lo + i) hi_lt⟩

lemma rng_len (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) :
    (d.rng lo hi).length = segSumLen d.Ts lo hi + (hi - lo) := by
  unfold rng segSumLen
  rw [interleave_length_foldr (d.rng_take_len h1 h2)]
  have hlenx : ((d.xs.drop lo).take (hi - lo)).length = hi - lo := by simp [d.xs_len]; omega
  rw [hlenx]

lemma mem_rng_iff (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k) (v : α) :
    v ∈ d.rng lo hi ↔
      (∃ (r : ℕ) (hr : r ≤ ctx.k), lo ≤ r ∧ r ≤ hi ∧ v ∈ d.T r hr) ∨
      (∃ (r : ℕ) (hr : r < ctx.k), lo ≤ r ∧ r < hi ∧ v = d.x r hr) := by
  unfold rng
  rw [mem_interleave (d.rng_take_len h1 h2)]
  constructor
  · rintro (⟨S, hS, hvS⟩ | hvx)
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hS
      have hil : i < hi + 1 - lo := by simp [d.Ts_len] at hi'; omega
      left; refine ⟨lo + i, by omega, by omega, by omega, ?_⟩
      simpa only [List.getElem_take, List.getElem_drop, T] using hvS
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hvx
      have hil : i < hi - lo := by simp [d.xs_len] at hi'; omega
      right; refine ⟨lo + i, by omega, by omega, by omega, ?_⟩
      simp [x]
  · rintro (⟨r, hr, hlo, hhi, hvT⟩ | ⟨r, hr, hlo, hhi, rfl⟩)
    · left
      have hi' : r - lo < ((d.Ts.drop lo).take (hi + 1 - lo)).length := by simp [d.Ts_len]; omega
      refine ⟨((d.Ts.drop lo).take (hi + 1 - lo))[r - lo]'hi', List.getElem_mem hi', ?_⟩
      have heq : ((d.Ts.drop lo).take (hi + 1 - lo))[r - lo]'hi' = d.T r hr := by
        simp only [List.getElem_take, List.getElem_drop, T]; congr 1; omega
      rwa [heq]
    · right
      have hi' : r - lo < ((d.xs.drop lo).take (hi - lo)).length := by simp [d.xs_len]; omega
      have heq : ((d.xs.drop lo).take (hi - lo))[r - lo]'hi' = d.x r hr := by
        simp only [List.getElem_take, List.getElem_drop, x]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hi'

lemma rng_self (d : CaseAData ctx) {i : ℕ} (hi : i ≤ ctx.k) : d.rng i i = d.T i hi := by
  unfold rng
  have htake : (d.Ts.drop i).take (i + 1 - i) = [d.T i hi] := by
    have h1 : i + 1 - i = 1 := by omega
    rw [h1]
    have hlt : 0 < (d.Ts.drop i).length := by simp [d.Ts_len]; omega
    cases h : d.Ts.drop i with
    | nil => rw [h] at hlt; simp at hlt
    | cons a t =>
      simp only [List.take_succ_cons, List.take_zero]
      congr 1
      have h0 : (d.Ts.drop i)[0]'hlt = a := by simp [h]
      rw [← h0, List.getElem_drop]; unfold T; congr 1
  have htx : (d.xs.drop i).take (i - i) = [] := by simp
  rw [htake, htx]; rfl

lemma mem_rng_of_T (d : CaseAData ctx) {lo hi r : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    (hr : r ≤ ctx.k) (hlo : lo ≤ r) (hhi : r ≤ hi) {v : α} (hv : v ∈ d.T r hr) :
    v ∈ d.rng lo hi := (d.mem_rng_iff h1 h2 v).mpr (Or.inl ⟨r, hr, hlo, hhi, hv⟩)

lemma mem_rng_of_x (d : CaseAData ctx) {lo hi r : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    (hr : r < ctx.k) (hlo : lo ≤ r) (hhi : r < hi) :
    d.x r hr ∈ d.rng lo hi := (d.mem_rng_iff h1 h2 _).mpr (Or.inr ⟨r, hr, hlo, hhi, rfl⟩)

lemma mem_rng_of_Lj (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ d.j) (h2 : d.j ≤ hi) (h3 : hi ≤ ctx.k)
    {v : α} (hv : v ∈ d.Lj) : v ∈ d.rng lo hi :=
  d.mem_rng_of_T (by omega) h3 d.hjk h1 h2 (by rw [d.Tj_split]; exact List.mem_append_left _ hv)

lemma mem_rng_of_z (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ d.j) (h2 : d.j ≤ hi) (h3 : hi ≤ ctx.k) :
    d.z ∈ d.rng lo hi :=
  d.mem_rng_of_T (by omega) h3 d.hjk h1 h2 (by rw [d.Tj_split]; simp)

lemma mem_rng_of_Rj (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ d.j) (h2 : d.j ≤ hi) (h3 : hi ≤ ctx.k)
    {v : α} (hv : v ∈ d.Rj) : v ∈ d.rng lo hi :=
  d.mem_rng_of_T (by omega) h3 d.hjk h1 h2 (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))

/-- Segment sub-chain `T[lo] - ... - x[j-1] - H_L` for `lo ≤ j` (using `H_L` in place of `L_j`). -/
def rngToL_H (d : CaseAData ctx) (lo : ℕ) (HL : List α) : List α :=
  if h : lo < d.j then d.rng lo (d.j - 1) ++ d.x (d.j - 1) (by have := d.hjk; omega) :: HL
  else HL

lemma rngToL_H_ne (d : CaseAData ctx) {lo : ℕ} {HL : List α} (hHL : HL ≠ []) : d.rngToL_H lo HL ≠ [] := by
  unfold rngToL_H; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil (d.rng_ne (by omega) (by have := d.hjk; omega)) _
  · exact hHL

lemma rngToL_H_head (d : CaseAData ctx) {lo : ℕ} (hlo : lo ≤ d.j) {HL : List α} (hHL : HL ≠ [])
    (hHLh : lo = d.j → HL.head hHL = d.a d.j d.hjk) :
    (d.rngToL_H lo HL).head (d.rngToL_H_ne hHL) = d.a lo (by have := d.hjk; omega) := by
  unfold rngToL_H; split_ifs with h
  · rw [List.head_append_of_ne_nil (d.rng_ne (by omega) (by have := d.hjk; omega))]
    exact d.rng_head (by omega) (by have := d.hjk; omega)
  · have heq : lo = d.j := by omega
    subst heq; exact hHLh rfl

lemma rngToL_H_last (d : CaseAData ctx) {lo : ℕ} {HL : List α} (hHL : HL ≠ []) :
    (d.rngToL_H lo HL).getLast (d.rngToL_H_ne hHL) = HL.getLast hHL := by
  unfold rngToL_H; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHL]
  · rfl

lemma rngToL_H_chain (d : CaseAData ctx) {lo : ℕ} (_hlo : lo ≤ d.j) {HL : List α}
    (hHL : HL ≠ []) (hHLch : HL.IsChain ctx.G.Adj) (hHLh : HL.head hHL = d.a d.j d.hjk) :
    (d.rngToL_H lo HL).IsChain ctx.G.Adj := by
  unfold rngToL_H; split_ifs with h
  · have h1 := d.rng_chain (lo := lo) (hi := d.j - 1) (by omega) (by have := d.hjk; omega)
    have hlast : (d.rng lo (d.j - 1)).getLast (d.rng_ne (by omega) (by have := d.hjk; omega)) =
        d.b (d.j - 1) (by have := d.hjk; omega) := d.rng_last (by omega) (by have := d.hjk; omega)
    refine chain_app_cons h1 hHLch (d.rng_ne (by omega) (by have := d.hjk; omega)) hHL ?_ ?_
    · rw [hlast]; exact d.adj_b_x (d.j - 1) (by have := d.hjk; omega)
    · rw [hHLh]
      have hxa := d.adj_x_a (d.j - 1) (by have := d.hjk; omega)
      have heq : d.a (d.j - 1 + 1) (by have := d.hjk; omega) = d.a d.j d.hjk := by
        unfold a T; congr 2; omega
      rwa [heq] at hxa
  · exact hHLch

lemma rngToL_H_len (d : CaseAData ctx) {lo : ℕ} (_hlo : lo ≤ d.j) {HL : List α} :
    (d.rngToL_H lo HL).length =
      (if lo < d.j then segSumLen d.Ts lo (d.j - 1) + (d.j - lo) else 0) + HL.length := by
  unfold rngToL_H; split_ifs with h
  · rw [List.length_append, List.length_cons, d.rng_len (by omega) (by have := d.hjk; omega)]; omega
  · simp

lemma mem_rngToL_H_of_HL (d : CaseAData ctx) {lo : ℕ} {HL : List α} {v : α} (hv : v ∈ HL) :
    v ∈ d.rngToL_H lo HL := by
  unfold rngToL_H; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  · exact hv

lemma mem_rngToL_H_of_T (d : CaseAData ctx) {lo r : ℕ} (hlo : lo ≤ r) (hrj : r < d.j) {HL : List α}
    {v : α} (hv : v ∈ d.T r (by have := d.hjk; omega)) :
    v ∈ d.rngToL_H lo HL := by
  unfold rngToL_H; split_ifs with h
  · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by have := d.hjk; omega) _ hlo (by omega) hv)
  · omega

lemma mem_rngToL_H_of_x (d : CaseAData ctx) {lo r : ℕ} (hlo : lo ≤ r) (hrj : r < d.j) {HL : List α} :
    d.x r (by have := d.hjk; omega) ∈ d.rngToL_H lo HL := by
  unfold rngToL_H; split_ifs with h
  · by_cases hlast : r = d.j - 1
    · subst hlast; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by have := d.hjk; omega) _ hlo (by omega))
  · omega

/-- Shorthand `rngToL lo := rngToL_H lo d.Lj`. -/
abbrev rngToL (d : CaseAData ctx) (lo : ℕ) : List α := d.rngToL_H lo d.Lj

/-- Segment sub-chain `H_R - x[j] - T[j+1] - ... - T[hi]` for `j ≤ hi ≤ k`. -/
def HtoRng (d : CaseAData ctx) (HR : List α) (hi : ℕ) : List α :=
  if h : d.j < hi ∧ d.j < ctx.k then HR ++ d.x d.j h.2 :: d.rng (d.j + 1) hi
  else HR

lemma HtoRng_ne (d : CaseAData ctx) {HR : List α} {hi : ℕ} (hHR : HR ≠ []) : d.HtoRng HR hi ≠ [] := by
  unfold HtoRng; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil hHR _
  · exact hHR

lemma HtoRng_head (d : CaseAData ctx) {HR : List α} {hi : ℕ} (hHR : HR ≠ []) :
    (d.HtoRng HR hi).head (d.HtoRng_ne hHR) = HR.head hHR := by
  unfold HtoRng; split_ifs with h
  · exact List.head_append_of_ne_nil hHR
  · rfl

lemma HtoRng_last (d : CaseAData ctx) {HR : List α} {hi : ℕ} (h1 : d.j ≤ hi) (h2 : hi ≤ ctx.k)
    (hHR : HR ≠ []) (hHRl : hi = d.j → HR.getLast hHR = d.b d.j d.hjk) :
    (d.HtoRng HR hi).getLast (d.HtoRng_ne hHR) = d.b hi h2 := by
  unfold HtoRng; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (d.rng_ne (by omega) h2)]
    exact d.rng_last (by omega) h2
  · have heq : hi = d.j := by omega
    subst heq; exact hHRl rfl

lemma HtoRng_chain (d : CaseAData ctx) {HR : List α} {hi : ℕ} (_h1 : d.j ≤ hi) (h2 : hi ≤ ctx.k)
    (hHR : HR ≠ []) (hHRch : HR.IsChain ctx.G.Adj) (hHRl : HR.getLast hHR = d.b d.j d.hjk) :
    (d.HtoRng HR hi).IsChain ctx.G.Adj := by
  unfold HtoRng; split_ifs with h
  · refine chain_app_cons hHRch (d.rng_chain (by omega) h2) hHR (d.rng_ne (by omega) h2) ?_ ?_
    · rw [hHRl]; exact d.adj_b_x d.j h.2
    · rw [d.rng_head (by omega) h2]; exact d.adj_x_a d.j h.2
  · exact hHRch

lemma HtoRng_len (d : CaseAData ctx) {HR : List α} {hi : ℕ} (_h1 : d.j ≤ hi) (h2 : hi ≤ ctx.k) :
    (d.HtoRng HR hi).length =
      HR.length + (if d.j < hi then segSumLen d.Ts (d.j + 1) hi + (hi - d.j) else 0) := by
  unfold HtoRng; split_ifs with h h'
  · rw [List.length_append, List.length_cons, d.rng_len (by omega) h2]; omega
  · omega
  · omega
  · simp

lemma mem_HtoRng_of_HR (d : CaseAData ctx) {HR : List α} {hi : ℕ} {v : α} (hv : v ∈ HR) :
    v ∈ d.HtoRng HR hi := by
  unfold HtoRng; split_ifs with h
  · exact List.mem_append_left _ hv
  · exact hv

lemma mem_HtoRng_of_T (d : CaseAData ctx) {HR : List α} {hi r : ℕ} (hjr : d.j < r) (hrhi : r ≤ hi) (hhi : hi ≤ ctx.k)
    {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.HtoRng HR hi := by
  unfold HtoRng; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _
      (d.mem_rng_of_T (by omega) hhi _ (by omega) hrhi hv))
  · omega

lemma mem_HtoRng_of_x (d : CaseAData ctx) {HR : List α} {hi r : ℕ} (hjr : d.j ≤ r) (hrhi : r < hi) (hhi : hi ≤ ctx.k) :
    d.x r (by omega) ∈ d.HtoRng HR hi := by
  unfold HtoRng; split_ifs with h
  · by_cases hrj : r = d.j
    · subst hrj; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (d.mem_rng_of_x (by omega) hhi _ (by omega) hrhi))
  · omega

/-- Shorthand `RtoRng hi := HtoRng d.Rj hi`. -/
abbrev RtoRng (d : CaseAData ctx) (hi : ℕ) : List α := d.HtoRng d.Rj hi

/-- Segment sub-chain `H - x[lo] - T[lo+1] - ... - T[hi]` for `lo ≤ hi ≤ k`, replacing `T[lo]` by `H`. -/
def HtoSeg (d : CaseAData ctx) (H : List α) (lo hi : ℕ) : List α :=
  if h : lo < hi ∧ lo < ctx.k then H ++ d.x lo h.2 :: d.rng (lo + 1) hi
  else H

lemma HtoSeg_ne (d : CaseAData ctx) {H : List α} {lo hi : ℕ} (hH : H ≠ []) : d.HtoSeg H lo hi ≠ [] := by
  unfold HtoSeg; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil hH _
  · exact hH

lemma HtoSeg_head (d : CaseAData ctx) {H : List α} {lo hi : ℕ} (hH : H ≠ []) :
    (d.HtoSeg H lo hi).head (d.HtoSeg_ne hH) = H.head hH := by
  unfold HtoSeg; split_ifs with h
  · exact List.head_append_of_ne_nil hH
  · rfl

lemma HtoSeg_last (d : CaseAData ctx) {H : List α} {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    (hH : H ≠ []) (hHl : H.getLast hH = d.b lo (by omega)) :
    (d.HtoSeg H lo hi).getLast (d.HtoSeg_ne hH) = d.b hi h2 := by
  unfold HtoSeg; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (d.rng_ne (by omega) h2)]
    exact d.rng_last (by omega) h2
  · have heq : lo = hi := by omega
    subst heq; exact hHl

lemma HtoSeg_chain (d : CaseAData ctx) {H : List α} {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    (hH : H ≠ []) (hHch : H.IsChain ctx.G.Adj) (hHl : H.getLast hH = d.b lo (by omega)) :
    (d.HtoSeg H lo hi).IsChain ctx.G.Adj := by
  unfold HtoSeg; split_ifs with h
  · refine chain_app_cons hHch (d.rng_chain (by omega) h2) hH (d.rng_ne (by omega) h2) ?_ ?_
    · rw [hHl]; exact d.adj_b_x lo h.2
    · rw [d.rng_head (by omega) h2]; exact d.adj_x_a lo h.2
  · exact hHch

lemma HtoSeg_len (d : CaseAData ctx) {H : List α} {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    (hHlen : H.length = (d.T lo (by omega)).length) :
    (d.HtoSeg H lo hi).length = segSumLen d.Ts lo hi + (hi - lo) := by
  unfold HtoSeg; split_ifs with h
  · rw [List.length_append, List.length_cons, d.rng_len (by omega) h2, hHlen,
      segSumLen_split (lo := lo) (m := lo) (hi := hi) le_rfl h.1 (by rw [d.Ts_len]; omega),
      segSumLen_singleton (by rw [d.Ts_len]; omega)]
    change (d.T lo (by omega)).length + (segSumLen d.Ts (lo + 1) hi + (hi - (lo + 1)) + 1) =
      (d.T lo (by omega)).length + segSumLen d.Ts (lo + 1) hi + (hi - lo)
    omega
  · have heq : lo = hi := by omega
    subst heq
    rw [segSumLen_singleton (by rw [d.Ts_len]; omega)]
    simpa [T] using hHlen

lemma mem_HtoSeg_of_H (d : CaseAData ctx) {H : List α} {lo hi : ℕ} {v : α} (hv : v ∈ H) :
    v ∈ d.HtoSeg H lo hi := by
  unfold HtoSeg; split_ifs with h
  · exact List.mem_append_left _ hv
  · exact hv

lemma mem_HtoSeg_of_T (d : CaseAData ctx) {H : List α} {lo hi r : ℕ} (hlo : lo < r) (hrhi : r ≤ hi) (hhi : hi ≤ ctx.k)
    {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.HtoSeg H lo hi := by
  unfold HtoSeg; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _
      (d.mem_rng_of_T (by omega) hhi _ (by omega) hrhi hv))
  · omega

lemma mem_HtoSeg_of_x (d : CaseAData ctx) {H : List α} {lo hi r : ℕ} (hlo : lo ≤ r) (hrhi : r < hi) (hhi : hi ≤ ctx.k) :
    d.x r (by omega) ∈ d.HtoSeg H lo hi := by
  unfold HtoSeg; split_ifs with h
  · by_cases hrl : r = lo
    · subst hrl; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (d.mem_rng_of_x (by omega) hhi _ (by omega) hrhi))
  · omega

/-- Segment sub-chain `T[lo] - ... - x[hi-1] - H` for `lo ≤ hi ≤ k`, replacing `T[hi]` by `H`. -/
def rngSetLast (d : CaseAData ctx) (lo hi : ℕ) (H : List α) : List α :=
  if h : lo < hi ∧ hi ≤ ctx.k then d.rng lo (hi - 1) ++ d.x (hi - 1) (by omega) :: H
  else H

lemma rngSetLast_ne (d : CaseAData ctx) {lo hi : ℕ} {H : List α} (hH : H ≠ []) : d.rngSetLast lo hi H ≠ [] := by
  unfold rngSetLast; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil (d.rng_ne (by omega) (by omega)) _
  · exact hH

lemma rngSetLast_head (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    {H : List α} (hH : H ≠ []) (hHh : H.head hH = d.a hi h2) :
    (d.rngSetLast lo hi H).head (d.rngSetLast_ne hH) = d.a lo (by omega) := by
  unfold rngSetLast; split_ifs with h
  · rw [List.head_append_of_ne_nil (d.rng_ne (by omega) (by omega))]
    exact d.rng_head (by omega) (by omega)
  · have heq : lo = hi := by omega
    subst heq; exact hHh

lemma rngSetLast_last (d : CaseAData ctx) {lo hi : ℕ} {H : List α} (hH : H ≠ []) :
    (d.rngSetLast lo hi H).getLast (d.rngSetLast_ne hH) = H.getLast hH := by
  unfold rngSetLast; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hH]
  · rfl

lemma rngSetLast_chain (d : CaseAData ctx) {lo hi : ℕ} (_h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    {H : List α} (hH : H ≠ []) (hHch : H.IsChain ctx.G.Adj) (hHh : H.head hH = d.a hi h2) :
    (d.rngSetLast lo hi H).IsChain ctx.G.Adj := by
  unfold rngSetLast; split_ifs with h
  · refine chain_app_cons (d.rng_chain (by omega) (by omega)) hHch (d.rng_ne (by omega) (by omega)) hH ?_ ?_
    · rw [d.rng_last (by omega) (by omega)]; exact d.adj_b_x (hi - 1) (by omega)
    · rw [hHh]
      have hxa := d.adj_x_a (hi - 1) (by omega)
      have heq : d.a (hi - 1 + 1) (by omega) = d.a hi h2 := by unfold a T; congr 2; omega
      rwa [heq] at hxa
  · exact hHch

lemma rngSetLast_len (d : CaseAData ctx) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ ctx.k)
    {H : List α} (hHlen : H.length = (d.T hi h2).length) :
    (d.rngSetLast lo hi H).length = segSumLen d.Ts lo hi + (hi - lo) := by
  unfold rngSetLast; split_ifs with h
  · rw [List.length_append, List.length_cons, d.rng_len (by omega) (by omega), hHlen,
      segSumLen_split (lo := lo) (m := hi - 1) (hi := hi) (by omega) (by omega) (by rw [d.Ts_len]; omega)]
    have hstep : hi - 1 + 1 = hi := by omega
    rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)]
    change segSumLen d.Ts lo (hi - 1) + (hi - 1 - lo) + ((d.T hi h2).length + 1) =
      segSumLen d.Ts lo (hi - 1) + (d.T hi h2).length + (hi - lo)
    omega
  · have heq : lo = hi := by omega
    subst heq
    rw [segSumLen_singleton (by rw [d.Ts_len]; omega)]
    simpa [T] using hHlen

lemma mem_rngSetLast_of_H (d : CaseAData ctx) {lo hi : ℕ} {H : List α} {v : α} (hv : v ∈ H) :
    v ∈ d.rngSetLast lo hi H := by
  unfold rngSetLast; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  · exact hv

lemma mem_rngSetLast_of_T (d : CaseAData ctx) {lo hi r : ℕ} (hlo : lo ≤ r) (hrhi : r < hi) (hhi : hi ≤ ctx.k)
    {H : List α} {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.rngSetLast lo hi H := by
  unfold rngSetLast; split_ifs with h
  · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) _ hlo (by omega) hv)
  · omega

lemma mem_rngSetLast_of_x (d : CaseAData ctx) {lo hi r : ℕ} (hlo : lo ≤ r) (hrhi : r < hi) (hhi : hi ≤ ctx.k)
    {H : List α} :
    d.x r (by omega) ∈ d.rngSetLast lo hi H := by
  unfold rngSetLast; split_ifs with h
  · by_cases hlast : r = hi - 1
    · subst hlast; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) _ hlo (by omega))
  · omega

/-- Additive decomposition of `segSumLen` across `j`. -/
lemma total_split_j (d : CaseAData ctx) :
    segSumLen d.Ts 0 (d.j - 1) + (d.Lj.length + 1 + d.Rj.length) +
      (if d.j < ctx.k then segSumLen d.Ts (d.j + 1) ctx.k else 0) + ctx.k =
    Fintype.card α - 1 := by
  have htot := d.total_segSumLen
  have hj1 := d.hj1
  have hjk := d.hjk
  have hTj := d.Tj_len_eq
  have h1 : segSumLen d.Ts 0 d.j = segSumLen d.Ts 0 (d.j - 1) + (d.T d.j hjk).length := by
    rw [segSumLen_split (lo := 0) (m := d.j - 1) (hi := d.j) (by omega) (by omega) (by rw [d.Ts_len]; omega)]
    have hstep : d.j - 1 + 1 = d.j := by omega
    rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)]; rfl
  split_ifs with hlt
  · have h2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := d.j) (hi := ctx.k)
      (by omega) hlt (by rw [d.Ts_len]; omega)
    omega
  · have heq : d.j = ctx.k := by omega
    rw [← heq] at htot; omega

/-- Helper: rewire `P` along `a₀ ~ z` into `P^{(z)}`, with exact `splitByX` and `filter X_G` specs. -/
def Ts_rewire_z (d : CaseAData ctx) : List (List α) :=
  d.Lj.reverse ::
  ((((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse) ++
  ((d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj) :: d.Ts.drop (d.j + 1))

def xs_rewire_z (d : CaseAData ctx) : List α :=
  (d.xs.take d.j).reverse ++ d.xs.drop d.j

def P_rewire_z (d : CaseAData ctx) : List α := interleave d.Ts_rewire_z d.xs_rewire_z

lemma Ts_rewire_z_len (d : CaseAData ctx) : d.Ts_rewire_z.length = ctx.k + 1 := by
  have := d.Ts_len; have := d.hj1; have := d.hjk
  simp [Ts_rewire_z]; omega

lemma xs_rewire_z_len (d : CaseAData ctx) : d.xs_rewire_z.length = ctx.k := by
  have := d.xs_len; have := d.hjk
  simp [xs_rewire_z]; omega

lemma Ts_rewire_z_get_zero (d : CaseAData ctx) :
    d.Ts_rewire_z[0]'(by rw [d.Ts_rewire_z_len]; omega) = d.Lj.reverse := rfl

lemma Ts_rewire_z_get_mid (d : CaseAData ctx) {m : ℕ} (hm1 : 1 ≤ m) (hmj : m < d.j) :
    d.Ts_rewire_z[m]'(by rw [d.Ts_rewire_z_len]; have := d.hjk; omega) =
      (d.T (d.j - m) (by have := d.hjk; omega)).reverse := by
  have hTs := d.Ts_len; have hj1 := d.hj1; have hjk := d.hjk
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Ts_rewire_z, List.getElem_cons_succ]
  have hlt : r < (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length := by
    simp [hTs]; omega
  rw [List.getElem_append_left hlt, List.getElem_map, List.getElem_reverse,
    List.getElem_take, List.getElem_drop]
  simp only [List.length_take, List.length_drop, hTs, T]
  congr 2; omega

lemma Ts_rewire_z_get_j (d : CaseAData ctx) :
    d.Ts_rewire_z[d.j]'(by rw [d.Ts_rewire_z_len]; have := d.hjk; omega) =
      (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
  have hTs := d.Ts_len; have hj1 := d.hj1; have hjk := d.hjk
  obtain ⟨r, hr⟩ : ∃ r, d.j = r + 1 := ⟨d.j - 1, by omega⟩
  have hlen : (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length = r := by
    simp [hTs]; omega
  have hge : (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length ≤ r := by omega
  have hsub : r - (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length = 0 := by omega
  have h1 : d.Ts_rewire_z[d.j]'(by rw [d.Ts_rewire_z_len]; omega) =
      d.Ts_rewire_z[r + 1]'(by rw [d.Ts_rewire_z_len]; omega) := by congr 1
  have hstep : d.Ts_rewire_z[r + 1]'(by rw [d.Ts_rewire_z_len]; omega) =
      ((((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse) ++
       ((d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj) :: d.Ts.drop (d.j + 1))[r]'(by simp [hTs]; omega) := rfl
  rw [h1, hstep, List.getElem_append_right hge]
  simp only [hsub, List.getElem_cons_zero]

lemma Ts_rewire_z_get_gt (d : CaseAData ctx) {m : ℕ} (hmj : d.j < m) (hmk : m ≤ ctx.k) :
    d.Ts_rewire_z[m]'(by rw [d.Ts_rewire_z_len]; omega) = d.T m hmk := by
  have hTs := d.Ts_len; have hj1 := d.hj1; have hjk := d.hjk
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hlen : (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length = d.j - 1 := by
    simp [hTs]; omega
  have hge : (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length ≤ r := by omega
  have hdiff : r - (((d.Ts.drop 1).take (d.j - 1)).reverse.map List.reverse).length = (r - d.j) + 1 := by
    rw [hlen]; omega
  simp only [Ts_rewire_z, List.getElem_cons_succ, List.getElem_append_right hge,
    hdiff, List.getElem_cons_succ, List.getElem_drop, T]
  congr 1; omega

lemma xs_rewire_z_get_lt (d : CaseAData ctx) {m : ℕ} (hmj : m < d.j) :
    d.xs_rewire_z[m]'(by rw [d.xs_rewire_z_len]; have := d.hjk; omega) =
      d.x (d.j - 1 - m) (by have := d.hjk; omega) := by
  have hxs := d.xs_len; have hjk := d.hjk
  have hlt : m < (d.xs.take d.j).reverse.length := by simp [hxs]; omega
  simp only [xs_rewire_z, List.getElem_append_left hlt, List.getElem_reverse,
    List.getElem_take, List.length_take, hxs, x]
  congr 1; omega

lemma xs_rewire_z_get_ge (d : CaseAData ctx) {m : ℕ} (hmj : d.j ≤ m) (hmk : m < ctx.k) :
    d.xs_rewire_z[m]'(by rw [d.xs_rewire_z_len]; omega) = d.x m hmk := by
  have hxs := d.xs_len; have hjk := d.hjk
  have hlen : (d.xs.take d.j).reverse.length = d.j := by simp [hxs]; omega
  have hge : (d.xs.take d.j).reverse.length ≤ m := by rw [hlen]; exact hmj
  simp only [xs_rewire_z, List.getElem_append_right hge, hlen, List.getElem_drop, x]
  congr 1; omega

/-- `P^{(z)}` is a valid path with exact `splitByX` = `Ts_rewire_z` and `filter X_G` = `xs_rewire_z`. -/
lemma P_rewire_z_spec (d : CaseAData ctx) :
    ctx.IsValidPath d.P_rewire_z ∧
    splitByX ctx.X_G d.P_rewire_z = d.Ts_rewire_z ∧
    d.P_rewire_z.filter (fun u => decide (u ∈ ctx.X_G)) = d.xs_rewire_z := by
  have hTlen := d.Ts_rewire_z_len
  have hxlen := d.xs_rewire_z_len
  have hlen : d.Ts_rewire_z.length = d.xs_rewire_z.length + 1 := by omega
  have hne : ∀ S ∈ d.Ts_rewire_z, S ≠ [] := by
    intro S hS; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hS
    have hmk : m ≤ ctx.k := by omega
    by_cases hm0 : m = 0
    · subst hm0; rw [d.Ts_rewire_z_get_zero]; exact List.reverse_ne_nil_iff.mpr d.hLj_ne
    · by_cases hmj : m < d.j
      · rw [d.Ts_rewire_z_get_mid (by omega) hmj]
        exact List.reverse_ne_nil_iff.mpr (d.T_ne _ _)
      · by_cases hmeq : m = d.j
        · subst hmeq; rw [d.Ts_rewire_z_get_j]
          exact List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) _
        · rw [d.Ts_rewire_z_get_gt (by omega) hmk]; exact d.T_ne m hmk
  have hch : d.P_rewire_z.IsChain ctx.G.Adj := by
    refine interleave_isChain_mk hlen hne ?_ ?_
    · intro m hm
      have hmk : m ≤ ctx.k := by omega
      by_cases hm0 : m = 0
      · subst hm0; rw [d.Ts_rewire_z_get_zero]; exact isChain_reverse_of d.Lj_chain
      · by_cases hmj : m < d.j
        · rw [d.Ts_rewire_z_get_mid (by omega) hmj]
          exact isChain_reverse_of (d.T_chain _ _)
        · by_cases hmeq : m = d.j
          · subst hmeq; rw [d.Ts_rewire_z_get_j]
            refine chain_app_cons (isChain_reverse_of (d.T_chain 0 (Nat.zero_le _)))
              d.Rj_chain (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) d.hRj_ne ?_ ?_
            · rw [List.getLast_reverse]; exact d.a0_adj_z
            · exact d.adj_z_zp
          · rw [d.Ts_rewire_z_get_gt (by omega) hmk]; exact d.T_chain m hmk
    · intro m hm
      have hmk : m < ctx.k := by omega
      by_cases hmj : m < d.j
      · rw [d.xs_rewire_z_get_lt hmj]
        constructor
        · by_cases hm0 : m = 0
          · subst hm0
            have hget := d.Ts_rewire_z_get_zero
            simp only [hget, List.getLast_reverse, d.Lj_head, Nat.sub_zero]
            have hxa := d.adj_x_a (d.j - 1) (by have := d.hjk; omega)
            have heq : d.a (d.j - 1 + 1) (by have := d.hjk; omega) = d.a d.j d.hjk := by
              unfold a T; congr 2; have := d.hj1; omega
            rw [heq] at hxa; exact hxa.symm
          · have hget := d.Ts_rewire_z_get_mid (m := m) (by omega) hmj
            simp only [hget, List.getLast_reverse]
            have hxa := d.adj_x_a (d.j - 1 - m) (by have := d.hjk; omega)
            have heq : d.a (d.j - 1 - m + 1) (by have := d.hjk; omega) =
                d.a (d.j - m) (by have := d.hjk; omega) := by
              unfold a T; congr 2; omega
            rw [heq] at hxa; exact hxa.symm
        · by_cases hnext : m + 1 < d.j
          · have hget := d.Ts_rewire_z_get_mid (m := m + 1) (by omega) hnext
            simp only [hget, List.head_reverse]
            have hbx := d.adj_b_x (d.j - 1 - m) (by have := d.hjk; omega)
            have heq : d.b (d.j - (m + 1)) (by have := d.hjk; omega) =
                d.b (d.j - 1 - m) (by have := d.hjk; omega) := by
              unfold b T; congr 2; omega
            change ctx.G.Adj _ (d.b (d.j - (m + 1)) (by have := d.hjk; omega))
            rw [heq]; exact hbx.symm
          · have hmeq : m + 1 = d.j := by omega
            have hget : d.Ts_rewire_z[m + 1]'(by omega) =
                (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
              simpa only [hmeq] using d.Ts_rewire_z_get_j
            simp only [hget, List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))),
              List.head_reverse]
            have hbx := d.adj_b_x 0 (by have := ctx.hk4; omega)
            have hidx : d.j - 1 - m = 0 := by omega
            have hx0 : d.x (d.j - 1 - m) (by have := d.hjk; omega) = d.x 0 (by have := ctx.hk4; omega) := by
              unfold x; congr 1
            rw [hx0]; exact hbx.symm
      · rw [d.xs_rewire_z_get_ge (by omega) hmk]
        constructor
        · by_cases hmeq : m = d.j
          · subst hmeq
            have hget := d.Ts_rewire_z_get_j
            simp only [hget, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast_cons d.hRj_ne, d.Rj_last]
            exact d.adj_b_x d.j hmk
          · have hget := d.Ts_rewire_z_get_gt (m := m) (by omega) (by omega)
            simp only [hget]
            exact d.adj_b_x m hmk
        · have hget := d.Ts_rewire_z_get_gt (m := m + 1) (by omega) (by omega)
          simp only [hget]
          exact d.adj_x_a m hmk
  have hTdisjX : ∀ S ∈ d.Ts_rewire_z, ∀ u ∈ S, u ∉ ctx.X_G := by
    intro S hS u hu
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hS
    have hmk : m ≤ ctx.k := by omega
    by_cases hm0 : m = 0
    · subst hm0; rw [d.Ts_rewire_z_get_zero] at hu
      exact (ctx.mem_U.mp (d.Lj_mem_U (List.mem_reverse.mp hu))).1
    · by_cases hmj : m < d.j
      · rw [d.Ts_rewire_z_get_mid (by omega) hmj] at hu
        exact (d.T_not_X_ne_r0 _ (List.mem_reverse.mp hu)).1
      · by_cases hmeq : m = d.j
        · subst hmeq; rw [d.Ts_rewire_z_get_j] at hu
          rcases List.mem_append.mp hu with h0 | hzR
          · exact (d.T_not_X_ne_r0 (Nat.zero_le _) (List.mem_reverse.mp h0)).1
          · rcases List.mem_cons.mp hzR with rfl | hR
            · exact (ctx.mem_U.mp d.z_mem_U).1
            · exact (ctx.mem_U.mp (d.Rj_mem_U hR)).1
        · rw [d.Ts_rewire_z_get_gt (by omega) hmk] at hu
          exact (d.T_not_X_ne_r0 hmk hu).1
  have hxmemX : ∀ u ∈ d.xs_rewire_z, u ∈ ctx.X_G := by
    intro u hu; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
    have hmk : m < ctx.k := by omega
    by_cases hmj : m < d.j
    · rw [d.xs_rewire_z_get_lt hmj]; exact d.x_mem_X _ _
    · rw [d.xs_rewire_z_get_ge (by omega) hmk]; exact d.x_mem_X m hmk
  have hcov : ∀ v, v ∈ d.P_rewire_z ↔ v ≠ ctx.r₀ := by
    intro v; unfold P_rewire_z; rw [mem_interleave hlen]
    constructor
    · rintro (⟨S, hS, hvS⟩ | hvx)
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hS
        have hmk : m ≤ ctx.k := by omega
        by_cases hm0 : m = 0
        · subst hm0; rw [d.Ts_rewire_z_get_zero] at hvS
          intro hr; exact ctx.r₀_not_mem_U (hr ▸ d.Lj_mem_U (List.mem_reverse.mp hvS))
        · by_cases hmj : m < d.j
          · rw [d.Ts_rewire_z_get_mid (by omega) hmj] at hvS
            exact (d.T_not_X_ne_r0 _ (List.mem_reverse.mp hvS)).2
          · by_cases hmeq : m = d.j
            · subst hmeq; rw [d.Ts_rewire_z_get_j] at hvS
              rcases List.mem_append.mp hvS with h0 | hzR
              · exact (d.T_not_X_ne_r0 (Nat.zero_le _) (List.mem_reverse.mp h0)).2
              · rcases List.mem_cons.mp hzR with rfl | hR
                · intro hr; exact ctx.r₀_not_mem_U (hr ▸ d.z_mem_U)
                · intro hr; exact ctx.r₀_not_mem_U (hr ▸ d.Rj_mem_U hR)
            · rw [d.Ts_rewire_z_get_gt (by omega) hmk] at hvS
              exact (d.T_not_X_ne_r0 hmk hvS).2
      · intro hr; exact ctx.hr₀X (hr ▸ hxmemX v hvx)
    · intro hvr
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact (hvr rfl).elim
      · left; refine ⟨d.Ts_rewire_z[d.j]'(by have := d.hjk; omega), List.getElem_mem _, ?_⟩
        rw [d.Ts_rewire_z_get_j]; exact List.mem_append_right _ List.mem_cons_self
      · left; refine ⟨d.Ts_rewire_z[0]'(by omega), List.getElem_mem _, ?_⟩
        rw [d.Ts_rewire_z_get_zero]; exact List.mem_reverse.mpr hvL
      · left; refine ⟨d.Ts_rewire_z[d.j]'(by have := d.hjk; omega), List.getElem_mem _, ?_⟩
        rw [d.Ts_rewire_z_get_j]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR)
      · left
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨d.Ts_rewire_z[d.j]'(by have := d.hjk; omega), List.getElem_mem _, ?_⟩
          rw [d.Ts_rewire_z_get_j]; exact List.mem_append_left _ (List.mem_reverse.mpr hvT)
        · by_cases hlt : r < d.j
          · refine ⟨d.Ts_rewire_z[d.j - r]'(by have := d.hjk; omega), List.getElem_mem _, ?_⟩
            rw [d.Ts_rewire_z_get_mid (by omega) (by omega)]
            have heq : d.T (d.j - (d.j - r)) (by have := d.hjk; omega) = d.T r hrk := by
              unfold T; congr 1; omega
            rw [heq]; exact List.mem_reverse.mpr hvT
          · refine ⟨d.Ts_rewire_z[r]'(by omega), List.getElem_mem _, ?_⟩
            rw [d.Ts_rewire_z_get_gt (by omega) hrk]; exact hvT
      · right
        by_cases hlt : r < d.j
        · have hm : d.j - 1 - r < d.xs_rewire_z.length := by have := d.hjk; omega
          have heq := d.xs_rewire_z_get_lt (m := d.j - 1 - r) (by omega)
          have hidx : d.x (d.j - 1 - (d.j - 1 - r)) (by have := d.hjk; omega) = d.x r hrk := by
            unfold x; congr 1; omega
          rw [← hidx, ← heq]; exact List.getElem_mem hm
        · have hm : r < d.xs_rewire_z.length := by omega
          rw [← d.xs_rewire_z_get_ge (by omega) hrk]; exact List.getElem_mem hm
  have hPlen : d.P_rewire_z.length ≤ Fintype.card α - 1 := by
    have hfold_rev : ∀ L : List (List α),
        (L.reverse.map List.reverse).foldr (fun T acc => T.length + acc) 0 =
        L.foldr (fun T acc => T.length + acc) 0 := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, List.length_reverse, add_zero]
        have hadd : ∀ (M : List (List α)) (c : ℕ),
            M.foldr (fun T acc => T.length + acc) c =
            M.foldr (fun T acc => T.length + acc) 0 + c := by
          intro M c; induction M with
          | nil => simp
          | cons b s ihs => simp [ihs]; omega
        rw [hadd, ih]; omega
    have h1 := interleave_length_foldr hlen
    change d.P_rewire_z.length = d.Ts_rewire_z.foldr (fun T acc => T.length + acc) 0 + d.xs_rewire_z.length at h1
    rw [hxlen] at h1
    have hfold_T : d.Ts_rewire_z.foldr (fun T acc => T.length + acc) 0 =
        d.Lj.length + ((d.Ts.drop 1).take (d.j - 1)).foldr (fun T acc => T.length + acc) 0 +
        ((d.T 0 (Nat.zero_le _)).length + 1 + d.Rj.length) +
        (d.Ts.drop (d.j + 1)).foldr (fun T acc => T.length + acc) 0 := by
      unfold Ts_rewire_z
      simp only [List.foldr_cons, List.foldr_append, List.length_reverse, List.length_append,
        List.length_cons]
      have hadd : ∀ (M : List (List α)) (c : ℕ),
          M.foldr (fun T acc => T.length + acc) c =
          M.foldr (fun T acc => T.length + acc) 0 + c := by
        intro M c; induction M with
        | nil => simp
        | cons b s ihs => simp [ihs]; omega
      rw [hadd, hfold_rev]; omega
    have htot := d.total_split_j
    have hmid : (d.T 0 (Nat.zero_le _)).length +
        ((d.Ts.drop 1).take (d.j - 1)).foldr (fun T acc => T.length + acc) 0 =
        segSumLen d.Ts 0 (d.j - 1) := by
      by_cases hj1 : d.j = 1
      · rw [hj1]; simp only [Nat.sub_self, List.take_zero, List.foldr_nil, add_zero, T]
        exact (segSumLen_singleton (by rw [d.Ts_len]; omega)).symm
      · have hjge1 := d.hj1
        have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := 0) (hi := d.j - 1)
          le_rfl (by omega) (by rw [d.Ts_len]; have := d.hjk; omega)
        rw [segSumLen_singleton (by rw [d.Ts_len]; omega)] at hsp
        rw [hsp]; unfold segSumLen
        have hsub : d.j - 1 + 1 - 1 = d.j - 1 := by omega
        rw [hsub]; rfl
    have htail : (d.Ts.drop (d.j + 1)).foldr (fun T acc => T.length + acc) 0 =
        if d.j < ctx.k then segSumLen d.Ts (d.j + 1) ctx.k else 0 := by
      split_ifs with hlt
      · unfold segSumLen
        rw [List.take_of_length_le (by simp [d.Ts_len])]
      · have hnil : d.Ts.drop (d.j + 1) = [] := List.drop_eq_nil_iff.mpr (by rw [d.Ts_len]; have := d.hjk; omega)
        rw [hnil]; rfl
    omega
  have hsp := splitByX_interleave ctx.X_G hlen hxmemX hTdisjX
  exact ⟨ctx.isValidPath_of_length_le hch hcov hPlen, hsp.1, hsp.2⟩

lemma Lj_len_ge2 (d : CaseAData ctx) : 2 ≤ d.Lj.length := by
  have ⟨hPv, hsp, _⟩ := d.P_rewire_z_spec
  rcases (ctx.splitByX_spec hPv).2.2.2.2.2.2.2.2.2.2.2.2.1
      ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPv]; omega))
      (List.getElem_mem _) with ⟨_, h2⟩ | ⟨y, hy, heq⟩
  · have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPv]; omega) = d.Lj.reverse := by
      simp only [hsp]; exact d.Ts_rewire_z_get_zero
    rw [h0, List.length_reverse] at h2; exact h2
  · have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPv]; omega) = d.Lj.reverse := by
      simp only [hsp]; exact d.Ts_rewire_z_get_zero
    rw [h0] at heq
    have hyL : y ∈ d.Lj := List.mem_reverse.mp (by rw [heq]; simp)
    exact ((ctx.mem_U.mp (d.Lj_mem_U hyL)).2 (Finset.mem_erase.mp hy).2).elim

/-- Dual `CaseAData` on `P^{(z)}` when `N(u_j) ∩ T₀ = ∅` (exact symmetry `(T₀, L_j) ↔ (L_j^{rev}, T₀^{rev})`). -/
def dual (d : CaseAData ctx) (huj_T0 : ∀ u ∈ d.T 0 (Nat.zero_le _), ¬ ctx.G.Adj d.uj u) : CaseAData ctx where
  P := d.P_rewire_z
  hP := d.P_rewire_z_spec.1
  j := d.j
  hj1 := d.hj1
  hjk := d.hjk
  Lj := (d.T 0 (Nat.zero_le _)).reverse
  z := d.z
  Rj := d.Rj
  hT0U := fun v hv => by
    have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega) =
        d.Lj.reverse := by simp only [d.P_rewire_z_spec.2.1]; exact d.Ts_rewire_z_get_zero
    rw [h0] at hv; exact d.Lj_mem_U (List.mem_reverse.mp hv)
  hTj_eq := by
    simp only [d.P_rewire_z_spec.2.1]; exact d.Ts_rewire_z_get_j
  hLj_ne := List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))
  hRj_ne := d.hRj_ne
  ha0z := by
    have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega) =
        d.Lj.reverse := by simp only [d.P_rewire_z_spec.2.1]; exact d.Ts_rewire_z_get_zero
    have hh : ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega)).head
        (ctx.splitByX_seg_ne_nil d.P_rewire_z_spec.1 _ (List.getElem_mem _)) = d.uj := by
      simp only [h0, List.head_reverse, uj]
    rw [hh]; exact d.adj_uj_z
  hmin_z := fun u hu => by
    have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega) =
        d.Lj.reverse := by simp only [d.P_rewire_z_spec.2.1]; exact d.Ts_rewire_z_get_zero
    have hh : ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega)).head
        (ctx.splitByX_seg_ne_nil d.P_rewire_z_spec.1 _ (List.getElem_mem _)) = d.uj := by
      simp only [h0, List.head_reverse, uj]
    rw [hh]; exact huj_T0 u (List.mem_reverse.mp hu)

/-- Reorder segment `T_k` (when `j < k`) to a Ham path `H` on `T_k` with `H.head ~ x_{k-1}`,
preserving `T_0..T_{k-1}, Lj, z, Rj` and `xs` verbatim! -/
def withTk (d : CaseAData ctx) (hjk_lt : d.j < ctx.k) {H : List α}
    (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ d.T ctx.k le_rfl)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (H.head hHne)) :
    CaseAData ctx :=
  let hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHne hHnd hHch hHmem
    (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
  { P := interleave (d.Ts.set ctx.k H) d.xs
    hP := hre.1
    j := d.j
    hj1 := d.hj1
    hjk := d.hjk
    Lj := d.Lj
    z := d.z
    Rj := d.Rj
    hT0U := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      intro v hv; rw [h0] at hv; exact d.hT0U v hv
    hTj_eq := by
      have hj : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[d.j]'(by rw [ctx.splitByX_length_eq hre.1]; have := d.hjk; omega) =
          d.T d.j d.hjk := by
        simp only [hre.2.1, List.getElem_set_ne (by omega : ctx.k ≠ d.j)]; rfl
      rw [hj]; exact d.Tj_split
    hLj_ne := d.hLj_ne
    hRj_ne := d.hRj_ne
    ha0z := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      simpa only [h0, a] using d.a0_adj_z
    hmin_z := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      simpa only [h0, T] using d.hmin_z }

/-- Reorder `R_k` (when `j = k`) to a Ham path `HR` on `R_k` with `z ~ HR.head`,
preserving `T_0..T_{k-1}, L_k, z` and `xs` verbatim! -/
def withRk (d : CaseAData ctx) (hjk_eq : d.j = ctx.k) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj)
    (hzH : ctx.G.Adj d.z (HR.head hHRne)) :
    CaseAData ctx :=
  let H := d.Lj ++ d.z :: HR
  have hHne : H ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLj_ne _
  have hHnd : H.Nodup := by
    refine List.nodup_append.mpr ⟨d.Lj_nodup, List.nodup_cons.mpr ⟨fun hz => d.z_not_mem_Rj ((hHRmem _).mp hz), hHRnd⟩, ?_⟩
    intro u hu v hv huv; subst huv
    rcases List.mem_cons.mp hv with rfl | hvR
    · exact d.z_not_mem_Lj hu
    · exact d.Lj_disj_Rj hu ((hHRmem _).mp hvR)
  have hHch : H.IsChain ctx.G.Adj := chain_app_cons d.Lj_chain hHRch d.hLj_ne hHRne d.adj_uj_z hzH
  have hHmem : ∀ v, v ∈ H ↔ v ∈ d.T ctx.k le_rfl := fun v => by
    have hTk : d.T ctx.k le_rfl = d.Lj ++ d.z :: d.Rj := by
      have heq : d.T ctx.k le_rfl = d.T d.j d.hjk := by unfold T; congr 1; omega
      rw [heq]; exact d.Tj_split
    rw [hTk]; simp only [H, List.mem_append, List.mem_cons, hHRmem]
  have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (H.head hHne) := by
    have hh : H.head hHne = d.a ctx.k le_rfl := by
      rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]
      unfold a T; congr 2
    rw [hh]
    have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
    have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
      unfold a T; congr 2; have := ctx.hk4; omega
    rwa [heq] at hxa
  let hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHne hHnd hHch hHmem
    (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
  { P := interleave (d.Ts.set ctx.k H) d.xs
    hP := hre.1
    j := d.j
    hj1 := d.hj1
    hjk := d.hjk
    Lj := d.Lj
    z := d.z
    Rj := HR
    hT0U := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      intro v hv; rw [h0] at hv; exact d.hT0U v hv
    hTj_eq := by
      have hj : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[d.j]'(by rw [ctx.splitByX_length_eq hre.1]; have := d.hjk; omega) = H := by
        simp only [hre.2.1, hjk_eq, List.getElem_set_self]
      exact hj
    hLj_ne := d.hLj_ne
    hRj_ne := hHRne
    ha0z := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      simpa only [h0, a] using d.a0_adj_z
    hmin_z := by
      have h0 : (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'(by rw [ctx.splitByX_length_eq hre.1]; omega) =
          d.T 0 (Nat.zero_le _) := by
        simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      simpa only [h0, T] using d.hmin_z }

end CaseAData

end CaseAEngine

/-! ### Section 1: Theorem B2.1 (`b2_caseA_Wplus_indep`) & Step 1 Minimality -/

section WPlusAndStep1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Extract a `CaseAData` (first neighbor `z ∈ int(T_j)` of `a₀`) from any Case A hypothesis. -/
lemma exists_caseAData_of_hA (ctx : B2Setup α)
    {P : List α} (hP : ctx.IsValidPath P)
    (hT0U : ∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U)
    {w : α} (hwU : w ∈ ctx.U)
    (hwT0 : w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega))
    (hadj : ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w) :
    ∃ d : CaseAData ctx, d.P = P := by
  classical
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  have hwP : w ∈ interleave Ts xs := hPeq ▸ (hP.2.2 w).mpr (fun h => ctx.r₀_not_mem_U (h ▸ hwU))
  rw [mem_interleave hlen] at hwP
  rcases hwP with ⟨S, hS, hwS⟩ | hwxs
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hS
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      subst hj0; exact hwT0 hwS
    have hjk : j ≤ ctx.k := by omega
    let a₀ := (Ts[0]'(by omega)).head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
    have hex : ∃ idx : ℕ, ∃ hidx : idx < Ts[j].length, ctx.G.Adj a₀ Ts[j][idx] := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hwS
      exact ⟨idx, hidx, hadj⟩
    let idx := Nat.find hex
    obtain ⟨hidx, ha0z⟩ := Nat.find_spec hex
    have hidx_pos : 0 < idx := by
      by_contra h0; have hi0 : idx = 0 := by omega
      have hzhead : Ts[j][idx]'hidx = Ts[j].head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hzhead] at ha0z
      exact ctx.not_adj_head0_head_pos hP hj1 hjk ha0z
    have hidx_lt : idx + 1 < Ts[j].length := by
      by_contra hge
      have hilast : idx = Ts[j].length - 1 := by omega
      have hzlast : Ts[j][idx]'hidx = Ts[j].getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)) := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hzlast] at ha0z
      exact ctx.not_adj_head0_last_pos hP hj1 hjk ha0z
    let Lj := Ts[j].take idx
    let z := Ts[j][idx]'hidx
    let Rj := Ts[j].drop (idx + 1)
    have hTj_eq : Ts[j] = Lj ++ z :: Rj := by
      have h1 := (List.take_append_drop idx Ts[j]).symm
      have h2 : Ts[j].drop idx = z :: Rj := List.drop_eq_getElem_cons hidx
      rw [h2] at h1; exact h1
    have hLj_ne : Lj ≠ [] := List.ne_nil_of_length_pos (by simp [Lj]; omega)
    have hRj_ne : Rj ≠ [] := List.ne_nil_of_length_pos (by simp [Rj]; omega)
    have hmin_z : ∀ u ∈ Lj, ¬ ctx.G.Adj a₀ u := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
      have hmlt : m < idx := by simp [Lj] at hm; omega
      have heq : Lj[m]'hm = Ts[j][m]'(by omega) := List.getElem_take
      rw [heq]
      intro hadjm
      exact Nat.find_min hex hmlt ⟨by omega, hadjm⟩
    exact ⟨⟨P, hP, j, hj1, hjk, Lj, z, Rj, hT0U, hTj_eq, hLj_ne, hRj_ne, ha0z, hmin_z⟩, rfl⟩
  · exact ((ctx.mem_U.mp hwU).1 ((ctx.mem_filter_X hP w).mp hwxs)).elim

/-- Construct the `(s + 1)`-independent set `W^+ ⊆ U \ {z}` and exact `(k + 3)`-MIS
`I^* = Y^* ∪ W^+` from any `CaseAData`. -/
lemma caseAData_Wplus_indep {ctx : B2Setup α} (d : CaseAData ctx) :
    ∃ W : Finset α,
      W ⊆ ctx.U.erase d.z ∧
      Disjoint ctx.Ystar W ∧
      W.card = ctx.s + 1 ∧
      ctx.G.IsIndepSet (W : Set α) ∧
      ctx.G.IsIndepSet ((ctx.Ystar ∪ W : Finset α) : Set α) ∧
      (ctx.Ystar ∪ W).card = ctx.k + 3 := by
  classical
  have ⟨hPz, hsp_z, _⟩ := d.P_rewire_z_spec
  have ⟨hr0_z, hbb_z⟩ := ctx.I_R_not_adj hPz
  -- Map `Fin (k + 1) → α` giving `{a_0, a_1..a_{j-1}, b_j..b_k}` plus `u_j` and `r_0`
  let f : Fin (ctx.k + 1) → α := fun i =>
    if h0 : i.1 = 0 then d.a 0 (Nat.zero_le _)
    else if hlt : i.1 < d.j then d.a i.1 (by omega)
    else d.b i.1 (by omega)
  have hf_mem_T : ∀ i : Fin (ctx.k + 1), f i ∈ d.T i.1 (by omega) := fun i => by
    dsimp only [f]; split_ifs with h0
    · simp only [h0]; exact List.head_mem _
    · exact List.head_mem _
    · exact List.getLast_mem _
  have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
    by_contra hne
    exact d.T_disj (by omega) (by omega) (fun h => hne (Fin.ext h)) (hf_mem_T i₁) (heq ▸ hf_mem_T i₂)
  let I : Finset α := insert ctx.r₀ (insert d.uj (Finset.univ.image f))
  have huj_not_img : d.uj ∉ Finset.univ.image f := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have huTj : d.uj ∈ d.T d.j d.hjk := by
      rw [d.Tj_split]; exact List.mem_append_left _ (List.getLast_mem d.hLj_ne)
    by_cases hij : i.1 = d.j
    · have hf_eq : f i = d.b d.j d.hjk := by
        dsimp only [f]
        split_ifs with h0 hlt
        · have := d.hj1; omega
        · omega
        · unfold CaseAData.b CaseAData.T; congr 2
      rw [hf_eq, ← d.Rj_last] at hi
      exact d.Lj_disj_Rj (List.getLast_mem d.hLj_ne) (by change d.uj ∈ d.Rj; rw [← hi]; exact List.getLast_mem d.hRj_ne)
    · exact d.T_disj (by omega) d.hjk hij (hf_mem_T i) (hi ▸ huTj)
  have hr0_not_mem : ctx.r₀ ∉ insert d.uj (Finset.univ.image f) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | himg
    · exact ctx.r₀_not_mem_U (heq ▸ d.Lj_mem_U (List.getLast_mem d.hLj_ne))
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      exact (d.T_not_X_ne_r0 (by omega) (hf_mem_T i)).2 hi
  have hI_card : I.card = ctx.k + 3 := by
    rw [Finset.card_insert_of_notMem hr0_not_mem, Finset.card_insert_of_notMem huj_not_img,
      Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  -- Correspondence between `f i` (`1 ≤ i ≤ k`) and tails of `P^{(z)}`
  have hf_tail_z : ∀ i : Fin (ctx.k + 1), 1 ≤ i.1 →
      ∃ (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ ctx.k),
        f i = ((splitByX ctx.X_G d.P_rewire_z)[m]'(by rw [ctx.splitByX_length_eq hPz]; omega)).getLast
          (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _)) := by
    intro i hi1
    by_cases hlt : i.1 < d.j
    · refine ⟨d.j - i.1, by omega, by have := d.hjk; omega, ?_⟩
      have hfi : f i = d.a i.1 (by omega) := by
        dsimp only [f]; split_ifs <;> first | rfl | omega
      rw [hfi]
      have hseg : (splitByX ctx.X_G d.P_rewire_z)[d.j - i.1]'(by rw [ctx.splitByX_length_eq hPz]; have := d.hjk; omega) =
          (d.T i.1 (by omega)).reverse := by
        simp only [hsp_z]
        rw [d.Ts_rewire_z_get_mid (by omega) (by omega)]
        congr 1; unfold CaseAData.T; congr 1; omega
      simp only [hseg, List.getLast_reverse]; rfl
    · refine ⟨i.1, hi1, by omega, ?_⟩
      have hfi : f i = d.b i.1 (by omega) := by
        dsimp only [f]; split_ifs <;> first | rfl | omega
      rw [hfi]
      by_cases heq : i.1 = d.j
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
          simp only [hsp_z, heq]; exact d.Ts_rewire_z_get_j
        simp only [hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons d.hRj_ne, d.Rj_last]
        unfold CaseAData.b CaseAData.T; congr 2
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            d.T i.1 (by omega) := by
          simp only [hsp_z]; exact d.Ts_rewire_z_get_gt (by omega) (by omega)
        simp only [hseg]; rfl
  have huj_head_z : d.uj = ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).head
      (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _)) := by
    have hseg : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) = d.Lj.reverse := by
      simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
    simp only [hseg, List.head_reverse, CaseAData.uj]
  have hf0_eq : ∀ i : Fin (ctx.k + 1), i.1 = 0 → f i = d.a 0 (Nat.zero_le _) := fun i hi => by
    dsimp only [f]; split_ifs; rfl
  have hI_indep : ctx.G.IsIndepSet (I : Set α) := by
    have hnot_adj_fi_fj : ∀ i₁ i₂ : Fin (ctx.k + 1), ¬ ctx.G.Adj (f i₁) (f i₂) := by
      intro i₁ i₂
      by_cases h1 : i₁.1 = 0
      · rw [hf0_eq i₁ h1]
        by_cases h2 : i₂.1 = 0
        · rw [hf0_eq i₂ h2]; exact ctx.G.loopless.irrefl _
        · dsimp only [f]; split_ifs with hlt
          · exact ctx.not_adj_head0_head_pos d.hP (by omega) (by omega)
          · exact ctx.not_adj_head0_last_pos d.hP (by omega) (by omega)
      · by_cases h2 : i₂.1 = 0
        · rw [hf0_eq i₂ h2]
          intro hadj; have hadj' := hadj.symm
          dsimp only [f] at hadj'; split_ifs at hadj' with hlt
          · exact ctx.not_adj_head0_head_pos d.hP (by omega) (by omega) hadj'
          · exact ctx.not_adj_head0_last_pos d.hP (by omega) (by omega) hadj'
        · obtain ⟨m₁, _, hm₁k, hm₁⟩ := hf_tail_z i₁ (by omega)
          obtain ⟨m₂, _, hm₂k, hm₂⟩ := hf_tail_z i₂ (by omega)
          rw [hm₁, hm₂]
          exact hbb_z m₁ (by rw [ctx.splitByX_length_eq hPz]; omega)
            m₂ (by rw [ctx.splitByX_length_eq hPz]; omega)
    have hnot_adj_uj_fi : ∀ i : Fin (ctx.k + 1), ¬ ctx.G.Adj d.uj (f i) := by
      intro i
      by_cases hi0 : i.1 = 0
      · rw [hf0_eq i hi0]; intro h
        exact d.a0_not_adj_Lj (List.getLast_mem d.hLj_ne) h.symm
      · obtain ⟨m, hm1, hmk, hm⟩ := hf_tail_z i (by omega)
        rw [huj_head_z, hm]
        exact ctx.not_adj_head0_last_pos hPz hm1 hmk
    intro u hu v hv _ hadj
    rw [Finset.mem_coe] at hu hv
    rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact ctx.G.loopless.irrefl _ hadj
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact (ctx.mem_U.mp (d.Lj_mem_U (List.getLast_mem d.hLj_ne))).1 ((ctx.hNr₀ _).mp hadj)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
        exact d.not_adj_r0_T (by omega) (hf_mem_T i) hadj
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact (ctx.mem_U.mp (d.Lj_mem_U (List.getLast_mem d.hLj_ne))).1 ((ctx.hNr₀ _).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu2
        exact d.not_adj_r0_T (by omega) (hf_mem_T i) hadj.symm
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2 <;>
      rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact ctx.G.loopless.irrefl _ hadj
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2; exact hnot_adj_uj_fi i hadj
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu2; exact hnot_adj_uj_fi i hadj.symm
      · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu2
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv2
        exact hnot_adj_fi_fj i₁ i₂ hadj
  have hYsubI : ctx.Ystar ⊆ I := by
    intro y hy
    by_cases hyr : y = ctx.r₀
    · exact hyr ▸ Finset.mem_insert_self _ _
    · have hsing : [y] ∈ d.Ts := (ctx.splitByX_spec d.hP).2.2.2.2.2.2.2.2.2.2.1 y
        (Finset.mem_erase.mpr ⟨hyr, hy⟩)
      obtain ⟨r, hr, hry⟩ := List.getElem_of_mem hsing
      have hrk : r ≤ ctx.k := by rw [d.Ts_len] at hr; omega
      have hr0 : r ≠ 0 := by
        intro h0; subst h0
        have := d.T0_len_ge2; change 2 ≤ (d.Ts[0]'hr).length at this
        rw [hry] at this; simp at this
      have hrj : r ≠ d.j := by
        intro hj; subst hj
        have := d.Tj_len_ge3; change 3 ≤ (d.Ts[d.j]'hr).length at this
        rw [hry] at this; simp at this
      have hfr : f ⟨r, by omega⟩ = y := by
        dsimp only [f]; split_ifs with h0'
        · omega
        · unfold CaseAData.a CaseAData.T; simp [hry]
        · unfold CaseAData.b CaseAData.T; simp [hry]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, hfr⟩))
  let W : Finset α := I \ ctx.Ystar
  have hWsub : W ⊆ ctx.U.erase d.z := by
    intro v hv
    have ⟨hvI, hvY⟩ := Finset.mem_sdiff.mp hv
    have hvnotz : v ≠ d.z := by
      rcases Finset.mem_insert.mp hvI with rfl | hv1
      · intro h; exact ctx.r₀_not_mem_U (h ▸ d.z_mem_U)
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · intro h; exact d.z_not_mem_Lj (h ▸ List.getLast_mem d.hLj_ne)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
          by_cases hij : i.1 = d.j
          · have hf_eq : f i = d.b d.j d.hjk := by
              dsimp only [f]; split_ifs with h0' hlt'
              · have := d.hj1; omega
              · omega
              · unfold CaseAData.b CaseAData.T; congr 2
            rw [hf_eq, ← d.Rj_last]
            intro h; exact d.z_not_mem_Rj (h ▸ List.getLast_mem d.hRj_ne)
          · intro h
            exact d.T_disj (by omega) d.hjk hij (hf_mem_T i) (h ▸ by rw [d.Tj_split]; simp)
    have hvnotX : v ∉ ctx.X_G := by
      rcases Finset.mem_insert.mp hvI with rfl | hv1
      · exact ctx.hr₀X
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · exact (ctx.mem_U.mp (d.Lj_mem_U (List.getLast_mem d.hLj_ne))).1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
          exact (d.T_not_X_ne_r0 (by omega) (hf_mem_T i)).1
    exact Finset.mem_erase.mpr ⟨hvnotz, ctx.mem_U.mpr ⟨hvnotX, hvY⟩⟩
  have hdisj : Disjoint ctx.Ystar W := disjoint_sdiff_self_right
  have hunion : ctx.Ystar ∪ W = I := Finset.union_sdiff_of_subset hYsubI
  have hWcard : W.card = ctx.s + 1 := by
    have h1 : W.card = I.card - ctx.Ystar.card := by
      simpa [W, Finset.inter_eq_left.mpr hYsubI] using Finset.card_sdiff (s := ctx.Ystar) (t := I)
    have ⟨_, hY2⟩ := ctx.Ystar_card_bounds
    rw [hI_card] at h1
    unfold B2Setup.s; omega
  have hWindep : ctx.G.IsIndepSet (W : Set α) :=
    hI_indep.mono (by intro v hv; exact (Finset.mem_sdiff.mp hv).1)
  exact ⟨W, hWsub, hdisj, hWcard, hWindep, hunion ▸ hI_indep, hunion ▸ hI_card⟩

/-- **Theorem B2.1 (Lemma `W+`)**: In Case A (`a₀ := T₀.head` has a neighbor in `U \ T₀`),
picking the first neighbor `z ∈ int(T_j)` along `T_j = L_j ++ [z] ++ R_j` yields an
`(s + 1)`-independent set `W^+ ⊆ U \ {z}` and an exact `(k + 3)`-MIS `I^* = Y^* ∪ W^+`. -/
theorem b2_caseA_Wplus_indep
    {ctx : B2Setup α} {P : List α} (hP : ctx.IsValidPath P)
    (hT0U : ∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U)
    (hw : ∃ w ∈ ctx.U,
      w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∧
      ctx.G.Adj
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w) :
    ∃ (j : ℕ) (_ : 1 ≤ j) (hjk : j ≤ ctx.k) (Lj Rj : List α) (z : α),
      (splitByX ctx.X_G P)[j]'(by rw [ctx.splitByX_length_eq hP]; omega) = Lj ++ z :: Rj ∧
      Lj ≠ [] ∧ Rj ≠ [] ∧
      ctx.G.Adj
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) z ∧
      (∀ u ∈ Lj, ¬ ctx.G.Adj
        (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
          (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) u) ∧
      z ∈ ctx.U ∧
      ∃ W : Finset α,
        W ⊆ ctx.U.erase z ∧
        Disjoint ctx.Ystar W ∧
        W.card = ctx.s + 1 ∧
        ctx.G.IsIndepSet (W : Set α) ∧
        ctx.G.IsIndepSet ((ctx.Ystar ∪ W : Finset α) : Set α) ∧
        (ctx.Ystar ∪ W).card = ctx.k + 3 := by
  obtain ⟨w, hwU, hwT0, hadj⟩ := hw
  obtain ⟨d, hdP⟩ := exists_caseAData_of_hA ctx hP hT0U hwU hwT0 hadj
  refine ⟨d.j, d.hj1, d.hjk, d.Lj, d.Rj, d.z, ?_, d.hLj_ne, d.hRj_ne,
    ?_, ?_, d.z_mem_U, caseAData_Wplus_indep d⟩
  · simpa only [hdP] using d.hTj_eq
  · simpa only [hdP] using d.ha0z
  · simpa only [hdP] using d.hmin_z

/-- **Step 1**: A minimal Case A configuration minimizing `|T₀| + |L_j|` satisfies
`N(u_j) ∩ T₀ = ∅`, so `(P^{(z)}, z)` is a symmetric minimal Case A configuration. -/
structure MinCaseAData (ctx : B2Setup α) extends CaseAData ctx where
  huj_T0 : ∀ u ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega),
    ¬ ctx.G.Adj (Lj.getLast hLj_ne) u

def MinCaseAData.dual {ctx : B2Setup α} (d : MinCaseAData ctx) : MinCaseAData ctx where
  toCaseAData := d.toCaseAData.dual (fun u hu => d.huj_T0 u hu)
  huj_T0 := fun u hu => by
    have h0 : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega) =
        d.Lj.reverse := by simp only [d.P_rewire_z_spec.2.1]; exact d.Ts_rewire_z_get_zero
    change u ∈ (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq d.P_rewire_z_spec.1]; omega) at hu
    rw [h0] at hu
    have hlast : (d.T 0 (Nat.zero_le _)).reverse.getLast
        (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))) = d.a 0 (Nat.zero_le _) :=
      List.getLast_reverse _
    change ¬ ctx.G.Adj ((d.T 0 (Nat.zero_le _)).reverse.getLast _) u
    rw [hlast]; exact d.a0_not_adj_Lj (List.mem_reverse.mp hu)

/-- Existence of a `MinCaseAData` minimizing `|T₀| + |L_j|` from any Case A hypothesis. -/
lemma exists_minCaseAData (ctx : B2Setup α)
    (hA : ∃ (P : List α) (hP : ctx.IsValidPath P),
      (∀ v ∈ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega), v ∈ ctx.U) ∧
      ∃ w ∈ ctx.U,
        w ∉ (splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega) ∧
        ctx.G.Adj
          (((splitByX ctx.X_G P)[0]'(by rw [ctx.splitByX_length_eq hP]; omega)).head
            (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) w) :
    Nonempty (MinCaseAData ctx) := by
  classical
  have hex_n : ∃ n : ℕ, ∃ d : CaseAData ctx, (d.T 0 (Nat.zero_le _)).length + d.Lj.length = n := by
    obtain ⟨P, hP, hT0U, w, hwU, hwT0, hadj⟩ := hA
    obtain ⟨d, _⟩ := exists_caseAData_of_hA ctx hP hT0U hwU hwT0 hadj
    exact ⟨_, d, rfl⟩
  let n₀ := Nat.find hex_n
  obtain ⟨d, hdn⟩ := Nat.find_spec hex_n
  have huj_T0 : ∀ u ∈ d.T 0 (Nat.zero_le _), ¬ ctx.G.Adj d.uj u := by
    intro u hu hadj
    have ⟨hPz, hsp_z, _⟩ := d.P_rewire_z_spec
    have h0_z : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
        d.Lj.reverse := by simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
    have hj_z : (splitByX ctx.X_G d.P_rewire_z)[d.j]'(by rw [ctx.splitByX_length_eq hPz]; have := d.hjk; omega) =
        (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
      simp only [hsp_z]; exact d.Ts_rewire_z_get_j
    have hhead_z : ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).head
        (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _)) = d.uj := by
      simp only [h0_z, List.head_reverse]; rfl
    let Tj' := (splitByX ctx.X_G d.P_rewire_z)[d.j]'(by rw [ctx.splitByX_length_eq hPz]; have := d.hjk; omega)
    have hlenTj' : Tj'.length = (d.T 0 (Nat.zero_le _)).length + 1 + d.Rj.length := by
      simp only [Tj', hj_z, List.length_append, List.length_reverse, List.length_cons]; omega
    have hu_mem : u ∈ (d.T 0 (Nat.zero_le _)).reverse := List.mem_reverse.mpr hu
    obtain ⟨idx0, hidx0, rfl⟩ := List.getElem_of_mem hu_mem
    have hidx0_lt : idx0 < (d.T 0 (Nat.zero_le _)).length := by simpa only [List.length_reverse] using hidx0
    have hidx0_Tj' : idx0 < Tj'.length := by omega
    have hTj'_idx0 : Tj'[idx0]'hidx0_Tj' = (d.T 0 (Nat.zero_le _)).reverse[idx0]'hidx0 := by
      simp only [Tj', hj_z, List.getElem_append_left hidx0]
    have hex_idx : ∃ idx : ℕ, ∃ hidx : idx < Tj'.length, ctx.G.Adj d.uj Tj'[idx] :=
      ⟨idx0, hidx0_Tj', by rwa [hTj'_idx0]⟩
    let idx := Nat.find hex_idx
    obtain ⟨hidx, huj_adj⟩ := Nat.find_spec hex_idx
    have hidx_le : idx ≤ idx0 := Nat.find_min' hex_idx ⟨hidx0_Tj', by rwa [hTj'_idx0]⟩
    have hidx_lt_T0 : idx < (d.T 0 (Nat.zero_le _)).length := by omega
    have hidx_pos : 0 < idx := by
      by_contra h0; have hi0 : idx = 0 := by omega
      have hhead_j : Tj'[idx]'hidx = Tj'.head (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _)) := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hhead_j, ← hhead_z] at huj_adj
      exact ctx.not_adj_head0_head_pos hPz d.hj1 d.hjk huj_adj
    have hidx_lt : idx + 1 < Tj'.length := by
      have := List.length_pos_of_ne_nil d.hRj_ne; omega
    let Lj' := Tj'.take idx
    let z' := Tj'[idx]'hidx
    let Rj' := Tj'.drop (idx + 1)
    have hTj'_eq : Tj' = Lj' ++ z' :: Rj' := by
      have h1 := (List.take_append_drop idx Tj').symm
      rw [List.drop_eq_getElem_cons hidx] at h1; exact h1
    let d' : CaseAData ctx :=
      { P := d.P_rewire_z
        hP := hPz
        j := d.j
        hj1 := d.hj1
        hjk := d.hjk
        Lj := Lj'
        z := z'
        Rj := Rj'
        hT0U := fun v hv => by rw [h0_z] at hv; exact d.Lj_mem_U (List.mem_reverse.mp hv)
        hTj_eq := hTj'_eq
        hLj_ne := List.ne_nil_of_length_pos (by simp [Lj']; omega)
        hRj_ne := List.ne_nil_of_length_pos (by simp [Rj']; omega)
        ha0z := by rwa [hhead_z]
        hmin_z := fun v hv => by
          rw [hhead_z]
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
          have hmlt : m < idx := by simp [Lj'] at hm; omega
          have heq : Lj'[m]'hm = Tj'[m]'(by omega) := List.getElem_take
          rw [heq]; intro hadjm; exact Nat.find_min hex_idx hmlt ⟨by omega, hadjm⟩ }
    have hsum_lt : (d'.T 0 (Nat.zero_le _)).length + d'.Lj.length < n₀ := by
      have h0' : (d'.T 0 (Nat.zero_le _)).length = d.Lj.length := by
        change ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).length = _
        rw [h0_z, List.length_reverse]
      have hL' : d'.Lj.length = idx := by simp [d', Lj']; omega
      omega
    exact Nat.find_min hex_n hsum_lt ⟨d', rfl⟩
  exact ⟨⟨d, huj_T0⟩⟩

end WPlusAndStep1

/-! ### Section 2: Step 2 — `T₀, L_j` Cliques, `I_R^{S^*}`, `I_L+` / `I_L^*`, `Q_{a_p, b_k}`, `Q_{p ≤ j ≤ q}`, `T_k / R_k` Cliques -/

section Step2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An independent set `I` of size `k + 3` cannot be extended by any vertex `u ∉ I` avoiding `I`. -/
lemma not_avoid_indep_k3 (ctx : B2Setup α) {I : Finset α}
    (hI : ctx.G.IsIndepSet (I : Set α)) (hIcard : I.card = ctx.k + 3)
    {u : α} (huI : u ∉ I) (havoid : ∀ w ∈ I, ¬ ctx.G.Adj u w) : False := by
  have hind : ctx.G.IsIndepSet ((insert u I : Finset α) : Set α) := by
    intro a ha b hb hab hadj
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_insert.mp ha with rfl | haI <;>
    rcases Finset.mem_insert.mp hb with rfl | hbI
    · exact hab rfl
    · exact havoid b hbI hadj
    · exact havoid a haI hadj.symm
    · exact hI haI hbI hab hadj
  have hle := ctx.hα (insert u I) hind
  rw [Finset.card_insert_of_notMem huI, hIcard] at hle
  omega

/-- Any set `A` disjoint from `I.erase c` whose vertices all avoid `I.erase c` (for an independent
set `I` of size `k + 3` with `c ∈ I`) is automatically a clique. -/
lemma isClique_of_avoid_MIS_erase (ctx : B2Setup α) {I : Finset α}
    (hI : ctx.G.IsIndepSet (I : Set α)) (hIcard : I.card = ctx.k + 3) {c : α} (hcI : c ∈ I)
    {A : Finset α} (hdisj : ∀ u ∈ A, u ∉ I.erase c)
    (havoid : ∀ u ∈ A, ∀ w ∈ I.erase c, ¬ ctx.G.Adj u w) :
    ctx.G.IsClique (A : Set α) := by
  intro u hu v hv huv
  rw [Finset.mem_coe] at hu hv
  by_contra hnadj
  let J : Finset α := insert u (insert v (I.erase c))
  have hJind : ctx.G.IsIndepSet (J : Set α) := by
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe] at hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact hxy rfl
    · rcases Finset.mem_insert.mp hy1 with rfl | hyI
      · exact hnadj hadj
      · exact havoid x hu y hyI hadj
    · rcases Finset.mem_insert.mp hx1 with rfl | hxI
      · exact hnadj hadj.symm
      · exact havoid y hu x hxI hadj.symm
    · rcases Finset.mem_insert.mp hx1 with rfl | hxI <;>
      rcases Finset.mem_insert.mp hy1 with rfl | hyI
      · exact hxy rfl
      · exact havoid x hv y hyI hadj
      · exact havoid y hv x hxI hadj.symm
      · exact hI (Finset.mem_of_mem_erase hxI) (Finset.mem_of_mem_erase hyI) hxy hadj
  have hu_not : u ∉ insert v (I.erase c) := fun h => by
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact huv rfl
    · exact hdisj u hu h'
  have hcard : J.card = ctx.k + 4 := by
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem (hdisj v hv),
      Finset.card_erase_of_mem hcI, hIcard]
    omega
  have hle := ctx.hα J hJind
  omega

/-- Universal clique deduction from `HAM-CYCLE-TAIL-CLIQUE`: if `T` is a `Nodup` `G`-chain ending
at `c ∈ I` (`|I| = k + 3` independent), no vertex of `T \ {c}` is in `I`, and every `u ∈ A(T, c)`
avoids `I.erase c`, then `T` is a clique! -/
lemma clique_of_segHamHeads_avoid_MIS (ctx : B2Setup α) {I : Finset α}
    (hI : ctx.G.IsIndepSet (I : Set α)) (hIcard : I.card = ctx.k + 3) {c : α} (hcI : c ∈ I)
    {T : List α} (hTne : T ≠ []) (hTnd : T.Nodup) (hTch : T.IsChain ctx.G.Adj)
    (hTlast : T.getLast hTne = c)
    (hdisj : ∀ u ∈ T, u ≠ c → u ∉ I)
    (havoid : ∀ u ∈ ctx.segHamHeads T c, ∀ w ∈ I.erase c, ¬ ctx.G.Adj u w) :
    ctx.G.IsClique (T.toFinset : Set α) := by
  by_cases hlen2 : T.length ≤ 2
  · exact isClique_of_chain_len_le_two hTch hlen2
  · have hT3 : 3 ≤ T.length := by omega
    have hAcl : ctx.G.IsClique (ctx.segHamHeads T c : Set α) :=
      isClique_of_avoid_MIS_erase ctx hI hIcard hcI
        (fun u hu hmem => by
          have ⟨huT, huc, _⟩ := ctx.mem_segHamHeads.mp hu
          exact hdisj u huT huc (Finset.mem_of_mem_erase hmem))
        havoid
    have hall_adj_c : ∀ u ∈ ctx.segHamHeads T c, ctx.G.Adj u c := by
      intro u hu
      have ⟨huT, huc, _⟩ := ctx.mem_segHamHeads.mp hu
      by_contra hnadj
      refine not_avoid_indep_k3 ctx hI hIcard (hdisj u huT huc) (fun w hw => ?_)
      by_cases hwc : w = c
      · exact hwc ▸ hnadj
      · exact havoid u hu w (Finset.mem_erase.mpr ⟨hwc, hw⟩)
    have hhead_mem : T.head hTne ∈ ctx.segHamHeads T c := by
      rw [← hTlast]; exact ctx.head_mem_segHamHeads hTne hTnd hTch (by omega)
    have hclose : ctx.G.Adj (T.head hTne) (T.getLast hTne) := by
      rw [hTlast]; exact hall_adj_c _ hhead_mem
    by_contra hnc
    obtain ⟨u, huA, hnu⟩ := ctx.ham_cycle_nonclique_exists_nonadj hT3 hTnd hTch hclose hnc
      (by rwa [hTlast])
    rw [hTlast] at huA hnu
    exact hnu (hall_adj_c u huA)

namespace CaseAData

variable {ctx : B2Setup α}

/-- `L_j` is unconditionally a clique (using `I_1^* := I_R(P^{(z)}) ∪ {a₀}`). -/
lemma Lj_clique (d : CaseAData ctx) : ctx.G.IsClique (d.Lj.toFinset : Set α) := by
  classical
  have ⟨hPz, hsp_z, _⟩ := d.P_rewire_z_spec
  have ⟨hIR_ind, hIR_card⟩ := ctx.I_R_indep hPz
  let f : Fin (ctx.k + 1) → α := fun i =>
    ((splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega)).getLast
      (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _))
  let IR : Finset α := insert ctx.r₀ (Finset.univ.image f)
  have hf0 : f ⟨0, by omega⟩ = d.a d.j d.hjk := by
    have hseg : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) = d.Lj.reverse := by
      simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
    change ((splitByX ctx.X_G d.P_rewire_z)[0]'_).getLast _ = _
    simp only [hseg, List.getLast_reverse, d.Lj_head]
  have hf_pos : ∀ i : Fin (ctx.k + 1), 1 ≤ i.1 →
      (i.1 < d.j ∧ f i = d.a (d.j - i.1) (by have := d.hjk; omega)) ∨
      (d.j ≤ i.1 ∧ f i = d.b i.1 (by omega)) := by
    intro i hi1
    by_cases hlt : i.1 < d.j
    · left; refine ⟨hlt, ?_⟩
      have hseg : (splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
          (d.T (d.j - i.1) (by have := d.hjk; omega)).reverse := by
        simp only [hsp_z]; exact d.Ts_rewire_z_get_mid hi1 hlt
      change ((splitByX ctx.X_G d.P_rewire_z)[i.1]'_).getLast _ = _
      simp only [hseg, List.getLast_reverse]; rfl
    · right; refine ⟨by omega, ?_⟩
      by_cases heq : i.1 = d.j
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
          simp only [hsp_z, heq]; exact d.Ts_rewire_z_get_j
        change ((splitByX ctx.X_G d.P_rewire_z)[i.1]'_).getLast _ = _
        simp only [hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons d.hRj_ne, d.Rj_last]
        unfold b T; congr 2; exact heq.symm
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[i.1]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            d.T i.1 (by omega) := by
          simp only [hsp_z]; exact d.Ts_rewire_z_get_gt (by omega) (by omega)
        change ((splitByX ctx.X_G d.P_rewire_z)[i.1]'_).getLast _ = _
        simp only [hseg]; rfl
  have ha0_not_IR : d.a 0 (Nat.zero_le _) ∉ IR := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | himg
    · exact (d.T_not_X_ne_r0 (Nat.zero_le _) (List.head_mem _)).2 heq
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      by_cases hi0 : i.1 = 0
      · have hfeq : f i = d.a d.j d.hjk := by
          have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hf0]
        rw [hfeq] at hi
        exact d.T_disj d.hjk (Nat.zero_le _) (by have := d.hj1; omega)
          (List.head_mem _) (by change d.a d.j d.hjk ∈ _; rw [hi]; exact List.head_mem _)
      · rcases hf_pos i (by omega) with ⟨hlt, hfeq⟩ | ⟨hge, hfeq⟩
        · rw [hfeq] at hi
          exact d.T_disj (i₁ := d.j - i.1) (i₂ := 0) (by have := d.hjk; omega) (Nat.zero_le _) (by omega)
            (List.head_mem _) (by change d.a (d.j - i.1) _ ∈ _; rw [hi]; exact List.head_mem _)
        · rw [hfeq] at hi
          exact d.T_disj (i₁ := i.1) (i₂ := 0) (by omega) (Nat.zero_le _) (by have := d.hj1; omega)
            (List.getLast_mem _) (by change d.b i.1 _ ∈ _; rw [hi]; exact List.head_mem _)
  have ha0_avoid_IR : ∀ w ∈ IR, ¬ ctx.G.Adj (d.a 0 (Nat.zero_le _)) w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | himg
    · intro h; exact d.not_adj_r0_T (Nat.zero_le _) (List.head_mem _) h.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this, hf0]
        exact ctx.not_adj_head0_head_pos d.hP d.hj1 d.hjk
      · rcases hf_pos i (by omega) with ⟨hlt, hfeq⟩ | ⟨hge, hfeq⟩
        · rw [hfeq]; exact ctx.not_adj_head0_head_pos d.hP (by omega) (by have := d.hjk; omega)
        · rw [hfeq]; exact ctx.not_adj_head0_last_pos d.hP (by have := d.hj1; omega) (by omega)
  let I1 : Finset α := insert (d.a 0 (Nat.zero_le _)) IR
  have hI1_ind : ctx.G.IsIndepSet (I1 : Set α) := by
    intro u hu v hv huv hadj
    rw [Finset.mem_coe] at hu hv
    rcases Finset.mem_insert.mp hu with rfl | huI <;>
    rcases Finset.mem_insert.mp hv with rfl | hvI
    · exact huv rfl
    · exact ha0_avoid_IR v hvI hadj
    · exact ha0_avoid_IR u huI hadj.symm
    · exact hIR_ind huI hvI huv hadj
  have hI1_card : I1.card = ctx.k + 3 := by
    rw [Finset.card_insert_of_notMem ha0_not_IR, hIR_card]
  have haj_mem_I1 : d.a d.j d.hjk ∈ I1 :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hf0⟩))
  have hcl_rev : ctx.G.IsClique (d.Lj.reverse.toFinset : Set α) := by
    refine clique_of_segHamHeads_avoid_MIS ctx hI1_ind hI1_card haj_mem_I1
      (List.reverse_ne_nil_iff.mpr d.hLj_ne) (List.nodup_reverse.mpr d.Lj_nodup)
      (isChain_reverse_of d.Lj_chain) (by rw [List.getLast_reverse, d.Lj_head]) ?_ ?_
    · intro u hu huaj huI1
      have huL : u ∈ d.Lj := List.mem_reverse.mp hu
      have huTj : u ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_left _ huL
      rcases Finset.mem_insert.mp huI1 with rfl | huIR
      · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) (List.head_mem _) huTj
      · rcases Finset.mem_insert.mp huIR with rfl | himg
        · exact ctx.r₀_not_mem_U (d.Lj_mem_U huL)
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          by_cases hi0 : i.1 = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [this, hf0] at hi; exact huaj hi.symm
          · rcases hf_pos i (by omega) with ⟨hlt, hfeq⟩ | ⟨hge, hfeq⟩
            · rw [hfeq] at hi
              exact d.T_disj (by have := d.hjk; omega) d.hjk (by omega) (List.head_mem _) (hi ▸ huTj)
            · rw [hfeq] at hi
              by_cases hij : i.1 = d.j
              · have hbj : d.b i.1 (by omega) = d.Rj.getLast d.hRj_ne := by
                  rw [d.Rj_last]; unfold b T; congr 2
                rw [hbj] at hi
                exact d.Lj_disj_Rj huL (hi ▸ List.getLast_mem d.hRj_ne)
              · exact d.T_disj (by omega) d.hjk hij (List.getLast_mem _) (hi ▸ huTj)
    · intro u hu w hw
      have ⟨hu_mem, _, _⟩ := ctx.mem_segHamHeads.mp hu
      have huL : u ∈ d.Lj := List.mem_reverse.mp hu_mem
      have ⟨hwne, hwI1⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI1 with rfl | hwIR
      · intro hadj; exact d.a0_not_adj_Lj huL hadj.symm
      · rcases Finset.mem_insert.mp hwIR with rfl | himg
        · intro hadj; exact (ctx.mem_U.mp (d.Lj_mem_U huL)).1 ((ctx.hNr₀ u).mp hadj.symm)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
          have hi1 : 1 ≤ i.1 := by
            by_contra h0
            have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (show i.1 = 0 by omega)
            rw [hi0, hf0] at hwne; exact hwne rfl
          have h0z : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
              d.Lj.reverse := by simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
          have hu' : u ∈ ctx.segHamHeads
              ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega))
              (((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).getLast
                (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _))) := by
            simp only [h0z, List.getLast_reverse, d.Lj_head]; exact hu
          exact (ctx.front_nonlast_not_adj_last_pos hPz hu' hi1 (by omega)).1
  simpa only [List.toFinset_reverse] using hcl_rev

/-- Universal Right MIS `I_R^{S^*}(P') = {r₀, u_j, b₀, …, b_k}`: `u_j` is non-adjacent to `r₀`
and to every `b_m` (`0 ≤ m ≤ k`). -/
lemma uj_not_adj_b (d : CaseAData ctx) {m : ℕ} (hm : m ≤ ctx.k) :
    ¬ ctx.G.Adj d.uj (d.b m hm) := by
  have ⟨hPz, hsp_z, _⟩ := d.P_rewire_z_spec
  have h0z : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
      d.Lj.reverse := by simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
  have hh0 : ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).head
      (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _)) = d.uj := by
    simp only [h0z, List.head_reverse]; rfl
  by_cases hm0 : m = 0
  · subst hm0
    have hseg : (splitByX ctx.X_G d.P_rewire_z)[d.j]'(by rw [ctx.splitByX_length_eq hPz]; have := d.hjk; omega) =
        (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
      simp only [hsp_z]; exact d.Ts_rewire_z_get_j
    have hhead := ctx.not_adj_head0_head_pos hPz d.hj1 d.hjk
    simp only [hh0, hseg, List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (d.T_ne 0 (Nat.zero_le _))),
      List.head_reverse] at hhead
    exact hhead
  · by_cases hmj : m < d.j
    · have hseg : (splitByX ctx.X_G d.P_rewire_z)[d.j - m]'(by rw [ctx.splitByX_length_eq hPz]; have := d.hjk; omega) =
          (d.T m hm).reverse := by
        simp only [hsp_z]
        rw [d.Ts_rewire_z_get_mid (by omega) (by omega)]
        congr 1; unfold T; congr 1; omega
      have hhead := ctx.not_adj_head0_head_pos hPz (i := d.j - m) (by omega) (by have := d.hjk; omega)
      simp only [hh0, hseg, List.head_reverse] at hhead
      exact hhead
    · have hlast := ctx.not_adj_head0_last_pos hPz (i := m) (by have := d.hj1; omega) hm
      by_cases hmeq : m = d.j
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[m]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
          simp only [hsp_z, hmeq]; exact d.Ts_rewire_z_get_j
        simp only [hh0, hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons d.hRj_ne, d.Rj_last] at hlast
        have heq : d.b d.j d.hjk = d.b m hm := by unfold b T; congr 2; omega
        rwa [heq] at hlast
      · have hseg : (splitByX ctx.X_G d.P_rewire_z)[m]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            d.T m hm := by
          simp only [hsp_z]; exact d.Ts_rewire_z_get_gt (by omega) hm
        simp only [hh0, hseg] at hlast
        exact hlast

/-- Helper: `segSumLen` splits into three pieces around `0 ≤ r₁ < r₂ ≤ k` (general utility). -/
lemma segSumLen_add_head (d : CaseAData ctx) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ ctx.k) :
    segSumLen d.Ts lo hi = (d.T lo (by omega)).length + segSumLen d.Ts (lo + 1) hi := by
  rw [segSumLen_split (lo := lo) (m := lo) (hi := hi) le_rfl hlt (by rw [d.Ts_len]; omega),
    segSumLen_singleton (by rw [d.Ts_len]; omega)]; rfl

lemma segSumLen_add_last (d : CaseAData ctx) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ ctx.k) :
    segSumLen d.Ts lo hi = segSumLen d.Ts lo (hi - 1) + (d.T hi hhi).length := by
  rw [segSumLen_split (lo := lo) (m := hi - 1) (hi := hi) (by omega) (by omega) (by rw [d.Ts_len]; omega)]
  have hstep : hi - 1 + 1 = hi := by omega
  rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)]; rfl

/-- Helper: any vertex `u ∈ A(T₀)` (via Ham path `H0` of `T₀` ending at `b₀`) is non-adjacent
to any `v ∈ A(T_r)` (via Ham path `Hr` of `T_r` ending at `b_r`) for all `1 ≤ r ≤ k`! -/
lemma not_adj_hamHead0_hamHead (d : CaseAData ctx) {H0 : List α}
    (hH0ne : H0 ≠ []) (hH0nd : H0.Nodup) (hH0ch : H0.IsChain ctx.G.Adj)
    (hH0mem : ∀ v, v ∈ H0 ↔ v ∈ d.T 0 (Nat.zero_le _))
    (hH0last : H0.getLast hH0ne = d.b 0 (Nat.zero_le _))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ ctx.k) {Hr : List α}
    (hHrne : Hr ≠ []) (hHrnd : Hr.Nodup) (hHrch : Hr.IsChain ctx.G.Adj)
    (hHrmem : ∀ v, v ∈ Hr ↔ v ∈ d.T r hrk)
    (hHrlast : Hr.getLast hHrne = d.b r hrk) :
    ¬ ctx.G.Adj (H0.head hH0ne) (Hr.head hHrne) := by
  intro hadj
  have hH0len : H0.length = (d.T 0 (Nat.zero_le _)).length :=
    length_eq_of_nodup_mem_iff hH0nd (d.T_nodup 0 (Nat.zero_le _)) hH0mem
  have hHrlen : Hr.length = (d.T r hrk).length :=
    length_eq_of_nodup_mem_iff hHrnd (d.T_nodup r hrk) hHrmem
  let L := (d.HtoSeg H0 0 (r - 1)).reverse
  let R := d.HtoSeg Hr r ctx.k
  let Q := ctx.r₀ :: d.x (r - 1) (by omega) :: (L ++ R)
  have hLne : L ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hH0ne)
  have hRne : R ≠ [] := d.HtoSeg_ne hHrne
  have hLRch : (L ++ R).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of (d.HtoSeg_chain (Nat.zero_le _) (by omega) hH0ne hH0ch hH0last))
      (d.HtoSeg_chain hrk le_rfl hHrne hHrch hHrlast) hLne hRne ?_
    rw [List.getLast_reverse, d.HtoSeg_head hH0ne, d.HtoSeg_head hHrne]
    exact hadj
  have hQch : Q.IsChain ctx.G.Adj := by
    refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (r - 1) (by omega),
      isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hLne _) ?_ hLRch⟩
    rw [List.head_append_of_ne_nil hLne, List.head_reverse,
      d.HtoSeg_last (Nat.zero_le _) (by omega) hH0ne hH0last]
    exact (d.adj_b_x (r - 1) (by omega)).symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have htot := d.total_segSumLen
    have h5 := ctx.card_ge_five
    have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r - 1) (hi := ctx.k)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hstep : r - 1 + 1 = r := by omega
    rw [hstep] at hsp
    have hlen1 := d.HtoSeg_len (H := H0) (lo := 0) (hi := r - 1) (Nat.zero_le _) (by omega) hH0len
    have hlen2 := d.HtoSeg_len (H := Hr) (lo := r) (hi := ctx.k) hrk le_rfl hHrlen
    simp only [Q, L, R, List.length_cons, List.length_append, List.length_reverse, hlen1, hlen2]
    omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, _, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_cons_self
    · have hvTj : d.z ∈ d.T d.j d.hjk := by rw [d.Tj_split]; simp
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      by_cases hlt : d.j < r
      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T d.hj1 (by omega) (by omega) hvTj))
      · by_cases heq : d.j = r
        · have hvTr : d.z ∈ d.T r hrk := by
            have : d.T d.j d.hjk = d.T r hrk := by unfold T; congr 1
            rwa [← this]
          exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvTr))
        · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) d.hjk le_rfl hvTj)
    · have hvTj : v ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_left _ hvL
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      by_cases hlt : d.j < r
      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T d.hj1 (by omega) (by omega) hvTj))
      · by_cases heq : d.j = r
        · have hvTr : v ∈ d.T r hrk := by
            have : d.T d.j d.hjk = d.T r hrk := by unfold T; congr 1
            rwa [← this]
          exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvTr))
        · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) d.hjk le_rfl hvTj)
    · have hvTj : v ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR)
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      by_cases hlt : d.j < r
      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T d.hj1 (by omega) (by omega) hvTj))
      · by_cases heq : d.j = r
        · have hvTr : v ∈ d.T r hrk := by
            have : d.T d.j d.hjk = d.T r hrk := by unfold T; congr 1
            rwa [← this]
          exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvTr))
        · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) d.hjk le_rfl hvTj)
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      by_cases hm0 : m = 0
      · subst hm0; exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hH0mem _).mpr hvT)))
      · by_cases hlt : m < r
        · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
        · by_cases heq : m = r
          · subst heq; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvT))
          · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) hmk le_rfl hvT)
    · by_cases heq : m = r - 1
      · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hlt : m < r - 1
        · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (Nat.zero_le _) hlt (by omega)))
        · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hmk le_rfl)
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Lemma `I_L+` (Part 1)**: For any Ham path `HR` of `R_j` ending at `b_j` (with `v' = HR.head`)
and any Ham path `Hr` of `T_r` ending at `b_r` (`1 ≤ r ≤ k`, `r ≠ j`), `v' ≁ Hr.head`. -/
lemma IL_plus_not_adj_hamHead_ne_j (d : CaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ ctx.k) (hrj : r ≠ d.j) {Hr : List α}
    (hHrne : Hr ≠ []) (hHrnd : Hr.Nodup) (hHrch : Hr.IsChain ctx.G.Adj)
    (hHrmem : ∀ v, v ∈ Hr ↔ v ∈ d.T r hrk) (hHrlast : Hr.getLast hHrne = d.b r hrk) :
    ¬ ctx.G.Adj (HR.head hHRne) (Hr.head hHrne) := by
  intro hadj
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have hHrlen : Hr.length = (d.T r hrk).length := length_eq_of_nodup_mem_iff hHrnd (d.T_nodup r hrk) hHrmem
  have htot := d.total_split_j
  have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  by_cases hlt : r < d.j
  · -- `[r₀, x_{r-1}] ++ (rng 0 (r-1)).reverse ++ [z] ++ Lj.reverse ++ [x_{j-1}] ++ (HtoSeg Hr r (j-1)).reverse ++ HtoRng HR k`
    let P1 := (d.rng 0 (r - 1)).reverse
    let P2 := d.Lj.reverse
    let P3 := (d.HtoSeg Hr r (d.j - 1)).reverse
    let P4 := d.HtoRng HR ctx.k
    let Q := ctx.r₀ :: d.x (r - 1) (by omega) :: (P1 ++ d.z :: (P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ P4)))
    have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHrne)
    have hP4ne : P4 ≠ [] := d.HtoRng_ne hHRne
    have h34 : (P3 ++ P4).IsChain ctx.G.Adj := by
      refine chain_app (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHrne hHrch hHrlast))
        (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRlast) hP3ne hP4ne ?_
      rw [List.getLast_reverse, d.HtoSeg_head hHrne, d.HtoRng_head hHRne]; exact hadj.symm
    have h234 : (P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ P4)).IsChain ctx.G.Adj := by
      refine chain_app_cons (isChain_reverse_of d.Lj_chain) h34 hP2ne (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ ?_
      · rw [List.getLast_reverse, d.Lj_head]
        have hxa := d.adj_x_a (d.j - 1) (by omega)
        have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold a T; congr 2; omega
        rw [heq] at hxa; exact hxa.symm
      · rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHrne hHrlast]
        exact (d.adj_b_x (d.j - 1) (by omega)).symm
    have h1234 : (P1 ++ d.z :: (P2 ++ d.x (d.j - 1) (by omega) :: (P3 ++ P4))).IsChain ctx.G.Adj := by
      refine chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h234 hP1ne
        (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
      · rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z
      · rw [List.head_append_of_ne_nil hP2ne, List.head_reverse]; exact d.adj_uj_z.symm
    have hQch : Q.IsChain ctx.G.Adj := by
      refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (r - 1) (by omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _) ?_ h1234⟩
      rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
      exact (d.adj_b_x (r - 1) (by omega)).symm
    have hQlen : Q.length ≤ Fintype.card α := by
      have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r - 1) (hi := d.j - 1)
        (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
      have hstep : r - 1 + 1 = r := by omega
      rw [hstep] at hsp
      have hlen1 := d.rng_len (lo := 0) (hi := r - 1) (Nat.zero_le _) (by omega)
      have hlen3 := d.HtoSeg_len (H := Hr) (lo := r) (hi := d.j - 1) (by omega) (by omega) hHrlen
      have hlen4 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
      simp only [Q, P1, P2, P3, P4, List.length_cons, List.length_append, List.length_reverse,
        hlen1, hlen3, hlen4, hHRlen]
      split_ifs at htot ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr hvL)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))))
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hmr : m < r
        · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT))
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
          by_cases hmeq : m = r
          · subst hmeq; exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvT)))
          · by_cases hltj : m < d.j
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
            · exact List.mem_append_right _ (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)
      · by_cases hmeq : m = r - 1
        · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
          rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          by_cases hlt1 : m < r - 1
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hlt1))
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
            by_cases hmj1 : m = d.j - 1
            · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold x; congr 1
              rw [hxeq]; exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              by_cases hltj : m < d.j - 1
              · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (by omega) hltj (by omega)))
              · exact List.mem_append_right _ (d.mem_HtoRng_of_x (by omega) hmk le_rfl)
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `j < r ≤ k`: `rngToL 1 ++ [z] ++ T 0 ++ [x_0, r_0, x_{r-1}] ++ (HtoRng HR (r-1)).reverse ++ HtoSeg Hr r k`
    have hjr : d.j < r := by omega
    let P1 := d.rngToL 1
    let P2 := d.T 0 (Nat.zero_le _)
    let P3 := (d.HtoRng HR (r - 1)).reverse
    let P4 := d.HtoSeg Hr r ctx.k
    let Q := P1 ++ d.z :: (P2 ++ d.x 0 (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x (r - 1) (by omega) :: (P3 ++ P4))
    have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have hP2ne : P2 ≠ [] := d.T_ne 0 (Nat.zero_le _)
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
    have hP4ne : P4 ≠ [] := d.HtoSeg_ne hHrne
    have h34 : (P3 ++ P4).IsChain ctx.G.Adj := by
      refine chain_app (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) hHRne hHRch hHRlast))
        (d.HtoSeg_chain hrk le_rfl hHrne hHrch hHrlast) hP3ne hP4ne ?_
      rw [List.getLast_reverse, d.HtoRng_head hHRne, d.HtoSeg_head hHrne]; exact hadj
    have h234 : (P2 ++ d.x 0 (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x (r - 1) (by omega) :: (P3 ++ P4)).IsChain ctx.G.Adj := by
      refine chain_app_cons (d.T_chain 0 (Nat.zero_le _)) ?_ hP2ne (List.cons_ne_nil _ _) ?_ ?_
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (r - 1) (by omega),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ h34⟩
        rw [List.head_append_of_ne_nil hP3ne, List.head_reverse,
          d.HtoRng_last (by omega) (by omega) hHRne (fun _ => hHRlast)]
        exact (d.adj_b_x (r - 1) (by omega)).symm
      · exact d.adj_b_x 0 (by have := ctx.hk4; omega)
      · exact (d.r0_adj_x 0 (by have := ctx.hk4; omega)).symm
    have hQch : Q.IsChain ctx.G.Adj := by
      refine chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) h234 hP1ne
        (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
      · rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z
      · rw [List.head_append_of_ne_nil hP2ne]; exact d.a0_adj_z.symm
    have hQlen : Q.length ≤ Fintype.card α := by
      have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
          (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
        split_ifs with h1j
        · exact d.segSumLen_add_head (by omega) (by omega)
        · have hj1eq : d.j - 1 = 0 := by omega
          rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [T]
      have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
          (if d.j < r - 1 then segSumLen d.Ts (d.j + 1) (r - 1) else 0) + segSumLen d.Ts r ctx.k := by
        split_ifs with hjr1
        · have hsp := segSumLen_split (Ts := d.Ts) (lo := d.j + 1) (m := r - 1) (hi := ctx.k)
            (by omega) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : r - 1 + 1 = r := by omega
          rw [hstep] at hsp; exact hsp
        · have heq : d.j + 1 = r := by omega
          rw [heq, zero_add]
      have hlen1 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      have hlen3 := d.HtoRng_len (HR := HR) (hi := r - 1) (by omega) (by omega)
      have hlen4 := d.HtoSeg_len (H := Hr) (lo := r) (hi := ctx.k) hrk le_rfl hHrlen
      have hjlt : d.j < ctx.k := by omega
      simp only [hjlt, ↓reduceIte] at htot
      simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse,
        hlen1, hlen3, hlen4, hHRlen]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR)))))))))
      · by_cases hm0 : m = 0
        · subst hm0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hvT))
        · by_cases hltj : m < d.j
          · exact List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))))
            by_cases hmr : m < r
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT))
            · by_cases hmeq : m = r
              · subst hmeq; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvT))
              · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) hmk le_rfl hvT)
      · by_cases hm0 : m = 0
        · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        · by_cases hltj : m < d.j
          · exact List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))))
            by_cases hmeq : m = r - 1
            · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
              rw [hxeq]; exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              by_cases hmr : m < r - 1
              · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hmr (by omega)))
              · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hmk le_rfl)
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Lemma `I_L+` (Part 2, `r = j`)**: For any Ham path `HR` of `R_j` ending at `b_j`,
`HR.head ≁ a_j`. -/
lemma IL_plus_not_adj_aj (d : CaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk) :
    ¬ ctx.G.Adj (HR.head hHRne) (d.a d.j d.hjk) := by
  intro hadj
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  let P1 := (d.rng 0 (d.j - 1)).reverse
  let P2 := d.Lj.reverse
  let P3 := d.HtoRng HR ctx.k
  let Q := ctx.r₀ :: d.x (d.j - 1) (by omega) :: (P1 ++ d.z :: (P2 ++ P3))
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
  have hP3ne : P3 ≠ [] := d.HtoRng_ne hHRne
  have h23 : (P2 ++ P3).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of d.Lj_chain) (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRlast) hP2ne hP3ne ?_
    rw [List.getLast_reverse, d.Lj_head, d.HtoRng_head hHRne]; exact hadj.symm
  have h123 : (P1 ++ d.z :: (P2 ++ P3)).IsChain ctx.G.Adj := by
    refine chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h23 hP1ne
      (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
    · rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z
    · rw [List.head_append_of_ne_nil hP2ne, List.head_reverse]; exact d.adj_uj_z.symm
  have hQch : Q.IsChain ctx.G.Adj := by
    refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (d.j - 1) (by omega),
      isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _) ?_ h123⟩
    rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
    exact (d.adj_b_x (d.j - 1) (by omega)).symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hlen1 := d.rng_len (lo := 0) (hi := d.j - 1) (Nat.zero_le _) (by omega)
    have hlen3 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
    simp only [Q, P1, P2, P3, List.length_cons, List.length_append, List.length_reverse,
      hlen1, hlen3, hHRlen]
    split_ifs at htot ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr hvL)))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      by_cases hltj : m < d.j
      · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)))
    · by_cases hmeq : m = d.j - 1
      · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
        by_cases hltj : m < d.j - 1
        · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hltj))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_x (by omega) hmk le_rfl)))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Lemma `I_L+` (Part 3, `Q_{b_r, v'}`)**: For any Ham path `HR` of `R_j` ending at `b_j`
and any `0 ≤ r < j`, `HR.head ≁ b_r`. -/
lemma IL_plus_not_adj_b_lt_j (d : CaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    {r : ℕ} (hrj : r < d.j) :
    ¬ ctx.G.Adj (HR.head hHRne) (d.b r (by have := d.hjk; omega)) := by
  intro hadj
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  let P1 := (d.HtoRng HR ctx.k).reverse
  let P2 := (d.rng 0 r).reverse
  let P3 := (d.rngToL (r + 1)).reverse
  let Q := P1 ++ P2 ++ d.z :: (P3 ++ [d.x r (by omega), ctx.r₀])
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToL_H_ne d.hLj_ne)
  have h12 : (P1 ++ P2).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRlast))
      (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) hP1ne hP2ne ?_
    rw [List.getLast_reverse, d.HtoRng_head hHRne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
    exact hadj
  have h3x : (P3 ++ [d.x r (by omega), ctx.r₀]).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of (d.rngToL_H_chain (by omega) d.hLj_ne d.Lj_chain d.Lj_head))
      (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x r (by omega)).symm, List.isChain_singleton _⟩)
      hP3ne (List.cons_ne_nil _ _) ?_
    rw [List.getLast_reverse, d.rngToL_H_head (by omega) d.hLj_ne (fun _ => d.Lj_head), List.head_cons]
    exact (d.adj_x_a r (by omega)).symm
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons h12 h3x (List.append_ne_nil_of_left_ne_nil hP1ne _)
      (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ ?_
    · rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]
      exact d.a0_adj_z
    · rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rngToL_H_last d.hLj_ne]
      exact d.adj_uj_z.symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hsp : segSumLen d.Ts 0 (d.j - 1) = segSumLen d.Ts 0 r +
        (if r + 1 < d.j then segSumLen d.Ts (r + 1) (d.j - 1) else 0) := by
      split_ifs with hlt
      · exact segSumLen_split (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
      · have heq : d.j - 1 = r := by omega
        rw [heq]; simp
    have hlen1 := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
    have hlen2 := d.rng_len (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
    have hlen3 := d.rngToL_H_len (lo := r + 1) (HL := d.Lj) (by omega)
    simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, List.length_nil,
      hlen1, hlen2, hlen3, hHRlen]
    split_ifs at htot hsp ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_HL hvL))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))
    · by_cases hmr : m ≤ r
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hmr hvT)))
      · by_cases hltj : m < d.j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_T (by omega) hltj hvT))))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)))
    · by_cases hmeq : m = r
      · have hxeq : d.x m hmk = d.x r (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · by_cases hmr : m < r
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hmr)))
        · by_cases hltj : m < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_x (by omega) hltj))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hmk le_rfl)))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Lemma `I_L+` (Part 4, `j < k`)**: For any Ham path `HR` of `R_j` ending at `b_j` and any
Ham path `Hk` of `T_k`, `HR.head ≁ Hk.getLast` (covers both `b_k` and every `v ∈ A(T_k^{rev})`). -/
lemma IL_plus_not_adj_Tk_end (d : CaseAData ctx) (hjk_lt : d.j < ctx.k) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    {Hk : List α} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl) :
    ¬ ctx.G.Adj (HR.head hHRne) (Hk.getLast hHkne) := by
  intro hadj
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length := length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  let P1 := d.rngToL 1
  let P2 := d.T 0 (Nat.zero_le _)
  let P3 := (d.HtoRng HR (ctx.k - 1)).reverse
  let P4 := Hk.reverse
  let Q := P1 ++ d.z :: (P2 ++ d.x 0 (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P3 ++ P4))
  have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
  have hP2ne : P2 ≠ [] := d.T_ne 0 (Nat.zero_le _)
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
  have hP4ne : P4 ≠ [] := List.reverse_ne_nil_iff.mpr hHkne
  have h34 : (P3 ++ P4).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) hHRne hHRch hHRlast))
      (isChain_reverse_of hHkch) hP3ne hP4ne ?_
    rw [List.getLast_reverse, d.HtoRng_head hHRne, List.head_reverse]; exact hadj
  have h234 : (P2 ++ d.x 0 (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P3 ++ P4)).IsChain ctx.G.Adj := by
    refine chain_app_cons (d.T_chain 0 (Nat.zero_le _)) ?_ hP2ne (List.cons_ne_nil _ _) ?_ ?_
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ h34⟩
      rw [List.head_append_of_ne_nil hP3ne, List.head_reverse,
        d.HtoRng_last (by omega) (by omega) hHRne (fun _ => hHRlast)]
      exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm
    · exact d.adj_b_x 0 (by have := ctx.hk4; omega)
    · exact (d.r0_adj_x 0 (by have := ctx.hk4; omega)).symm
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) h234 hP1ne
      (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
    · rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z
    · rw [List.head_append_of_ne_nil hP2ne]; exact d.a0_adj_z.symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
        (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
      split_ifs with h1j
      · exact d.segSumLen_add_head (by omega) (by omega)
      · have hj1eq : d.j - 1 = 0 := by omega
        rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [T]
    have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
        (if d.j < ctx.k - 1 then segSumLen d.Ts (d.j + 1) (ctx.k - 1) else 0) + (d.T ctx.k le_rfl).length := by
      split_ifs with hlt
      · exact d.segSumLen_add_last (by omega) le_rfl
      · have heq : d.j + 1 = ctx.k := by omega
        rw [heq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [T]
    have hlen1 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
    have hlen3 := d.HtoRng_len (HR := HR) (hi := ctx.k - 1) (by omega) (by omega)
    simp only [hjk_lt, ↓reduceIte] at htot
    simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse,
      hlen1, hlen3, hHRlen, hHklen]
    split_ifs at h0j hjk_sp ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR)))))))))
    · by_cases hm0 : m = 0
      · subst hm0; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hvT))
      · by_cases hltj : m < d.j
        · exact List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))))
          by_cases hmk' : m = ctx.k
          · subst hmk'; exact List.mem_append_right _ (List.mem_reverse.mpr ((hHkmem _).mpr hvT))
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT))
    · by_cases hm0 : m = 0
      · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · by_cases hltj : m < d.j
        · exact List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))))
          by_cases hmeq : m = ctx.k - 1
          · have hxeq : d.x m hmk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold x; congr 1
            rw [hxeq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr
              (d.mem_HtoRng_of_x (by omega) (by omega) (by omega))))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Universal `Q_{a_p, b_k}`**: For `1 ≤ p < k`, any Ham path `Hp` of `T_p` ending at `b_p`,
and any Ham path `Hk` of `T_k`, `Hp.head ≁ Hk.getLast` (works for BOTH `j < k` and `j = k`!). -/
lemma Q_ap_bk_gen (d : CaseAData ctx) {p : ℕ} (hp1 : 1 ≤ p) (hpk : p < ctx.k)
    {Hp : List α} (hHpne : Hp ≠ []) (hHpnd : Hp.Nodup) (hHpch : Hp.IsChain ctx.G.Adj)
    (hHpmem : ∀ v, v ∈ Hp ↔ v ∈ d.T p (by omega)) (hHplast : Hp.getLast hHpne = d.b p (by omega))
    {Hk : List α} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl) :
    ¬ ctx.G.Adj (Hp.head hHpne) (Hk.getLast hHkne) := by
  intro hadj
  have hHplen : Hp.length = (d.T p (by omega)).length := length_eq_of_nodup_mem_iff hHpnd (d.T_nodup p (by omega)) hHpmem
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length := length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  let P1 := d.rng 0 (p - 1)
  let P2 := (d.HtoSeg Hp p (ctx.k - 1)).reverse
  let P3 := Hk.reverse
  let Q := P1 ++ d.x (p - 1) (by omega) :: ctx.r₀ :: d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: (P2 ++ P3)
  have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHpne)
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hHkne
  have h23 : (P2 ++ P3).IsChain ctx.G.Adj := by
    refine chain_app (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHpne hHpch hHplast))
      (isChain_reverse_of hHkch) hP2ne hP3ne ?_
    rw [List.getLast_reverse, d.HtoSeg_head hHpne, List.head_reverse]; exact hadj
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _) ?_ ?_
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (ctx.k - 1) (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
      rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHpne hHplast]
      exact (d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)).symm
    · rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (p - 1) (by omega)
    · exact (d.r0_adj_x (p - 1) (by omega)).symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hsp1 := d.segSumLen_add_last (lo := 0) (hi := ctx.k) (by have := ctx.hk4; omega) le_rfl
    have hsp2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p - 1) (hi := ctx.k - 1)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hstep : p - 1 + 1 = p := by omega
    rw [hstep] at hsp2
    have hlen1 := d.rng_len (lo := 0) (hi := p - 1) (Nat.zero_le _) (by omega)
    have hlen2 := d.HtoSeg_len (H := Hp) (lo := p) (hi := ctx.k - 1) (by omega) (by omega) hHplen
    simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse,
      hlen1, hlen2, hHklen]
    omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    have hTmem : ∀ (m : ℕ) (hmk : m ≤ ctx.k), v ∈ d.T m hmk → v ∈ Q := by
      intro m hmk hvT
      by_cases hltp : m < p
      · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT)
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
        by_cases hmkeq : m = ctx.k
        · subst hmkeq; exact List.mem_append_right _ (List.mem_reverse.mpr ((hHkmem _).mpr hvT))
        · by_cases hmp : m = p
          · subst hmp; exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hHpmem _).mpr hvT)))
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, _, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
    · exact hTmem m hmk hvT
    · by_cases hmp1 : m = p - 1
      · have hxeq : d.x m hmk = d.x (p - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
      · by_cases hmk1 : m = ctx.k - 1
        · have hxeq : d.x m hmk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold x; congr 1
          rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · by_cases hlt : m < p - 1
          · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hlt)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (by omega) (by omega) (by omega)))))))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Universal `Q_{p ≤ j ≤ q}`**: For `1 ≤ p ≤ j ≤ q ≤ k`, with `Hp` a Ham path of `T_p` ending at
`b_p` (ignored if `p = j`, where `v = a_j`), `HR` a Ham path of `R_j` starting at `z^+` (and ending
at `b_j` if `j < q`), `Hq` a Ham path of `T_q` starting at `a_q` (ignored if `q = j`), we have
`(if p < j then Hp.head else a_j) ≁ (if j < q then Hq.getLast else HR.getLast)`. -/
lemma Q_pjq_gen (d : CaseAData ctx) {p q : ℕ} (hp1 : 1 ≤ p) (hpj : p ≤ d.j) (hjq : d.j ≤ q) (hqk : q ≤ ctx.k)
    {Hp : List α} (hHpne : Hp ≠ []) (hHpnd : Hp.Nodup) (hHpch : Hp.IsChain ctx.G.Adj)
    (hHpmem : p < d.j → ∀ v, v ∈ Hp ↔ v ∈ d.T p (by have := d.hjk; omega))
    (hHplast : p < d.j → Hp.getLast hHpne = d.b p (by have := d.hjk; omega))
    {HR : List α} (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRhead : HR.head hHRne = d.zp)
    (hHRlast : d.j < q → HR.getLast hHRne = d.b d.j d.hjk)
    {Hq : List α} (hHqne : Hq ≠ []) (hHqnd : Hq.Nodup) (hHqch : Hq.IsChain ctx.G.Adj)
    (hHqmem : d.j < q → ∀ v, v ∈ Hq ↔ v ∈ d.T q hqk)
    (hHqhead : d.j < q → Hq.head hHqne = d.a q hqk) :
    ¬ ctx.G.Adj (if p < d.j then Hp.head hHpne else d.a d.j d.hjk)
                (if d.j < q then Hq.getLast hHqne else HR.getLast hHRne) := by
  intro hadj
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  let Lpart : List α :=
    if h : p < d.j then d.Lj.reverse ++ d.x (d.j - 1) (by omega) :: (d.HtoSeg Hp p (d.j - 1)).reverse
    else d.Lj.reverse
  let Rpart : List α :=
    if h : d.j < q then (d.rngSetLast (d.j + 1) q Hq).reverse ++ d.x d.j (by omega) :: HR.reverse
    else HR.reverse
  let Tail : List α :=
    if h : q < ctx.k then d.x q h :: d.rng (q + 1) ctx.k
    else []
  let Q := Lpart ++ Rpart ++ d.z :: (d.rng 0 (p - 1) ++ d.x (p - 1) (by omega) :: ctx.r₀ :: Tail)
  have hLne : Lpart ≠ [] := by
    dsimp only [Lpart]; split_ifs
    · exact List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hLj_ne) _
    · exact List.reverse_ne_nil_iff.mpr d.hLj_ne
  have hRne : Rpart ≠ [] := by
    dsimp only [Rpart]; split_ifs
    · exact List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr (d.rngSetLast_ne hHqne)) _
    · exact List.reverse_ne_nil_iff.mpr hHRne
  have hLch : Lpart.IsChain ctx.G.Adj := by
    dsimp only [Lpart]; split_ifs with hlt
    · refine chain_app_cons (isChain_reverse_of d.Lj_chain)
        (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHpne hHpch (hHplast hlt)))
        (List.reverse_ne_nil_iff.mpr d.hLj_ne) (List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHpne)) ?_ ?_
      · rw [List.getLast_reverse, d.Lj_head]
        have hxa := d.adj_x_a (d.j - 1) (by omega)
        have heq : d.a (d.j - 1 + 1) (by omega) = d.a d.j hjk := by unfold a T; congr 2; omega
        rw [heq] at hxa; exact hxa.symm
      · rw [List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHpne (hHplast hlt)]
        exact (d.adj_b_x (d.j - 1) (by omega)).symm
    · exact isChain_reverse_of d.Lj_chain
  have hLlast : Lpart.getLast hLne = if p < d.j then Hp.head hHpne else d.a d.j d.hjk := by
    dsimp only [Lpart]; split_ifs with hlt
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHpne)),
        List.getLast_reverse, d.HtoSeg_head hHpne]
    · rw [List.getLast_reverse, d.Lj_head]
  have hRch : Rpart.IsChain ctx.G.Adj := by
    dsimp only [Rpart]; split_ifs with hlt
    · refine chain_app_cons (isChain_reverse_of (d.rngSetLast_chain (by omega) hqk hHqne hHqch (hHqhead hlt)))
        (isChain_reverse_of hHRch) (List.reverse_ne_nil_iff.mpr (d.rngSetLast_ne hHqne))
        (List.reverse_ne_nil_iff.mpr hHRne) ?_ ?_
      · rw [List.getLast_reverse, d.rngSetLast_head (by omega) hqk hHqne (hHqhead hlt)]
        exact (d.adj_x_a d.j (by omega)).symm
      · rw [List.head_reverse, hHRlast hlt]; exact (d.adj_b_x d.j (by omega)).symm
    · exact isChain_reverse_of hHRch
  have hRhead : Rpart.head hRne = if d.j < q then Hq.getLast hHqne else HR.getLast hHRne := by
    dsimp only [Rpart]; split_ifs with hlt
    · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (d.rngSetLast_ne hHqne)),
        List.head_reverse, d.rngSetLast_last hHqne]
    · rw [List.head_reverse]
  have hRlast : Rpart.getLast hRne = d.zp := by
    dsimp only [Rpart]; split_ifs with hlt
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.reverse_ne_nil_iff.mpr hHRne), List.getLast_reverse, hHRhead]
    · rw [List.getLast_reverse, hHRhead]
  have hLRch : (Lpart ++ Rpart).IsChain ctx.G.Adj :=
    chain_app hLch hRch hLne hRne (by rw [hLlast, hRhead]; exact hadj)
  have hTail_ch : (ctx.r₀ :: Tail).IsChain ctx.G.Adj := by
    dsimp only [Tail]; split_ifs with hlt
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x q hlt,
        isChain_cons_of_head (d.rng_ne (by omega) le_rfl) ?_ (d.rng_chain (by omega) le_rfl)⟩
      rw [d.rng_head (by omega) le_rfl]; exact d.adj_x_a q hlt
    · exact List.isChain_singleton _
  have hEnd_ch : (d.rng 0 (p - 1) ++ d.x (p - 1) (by omega) :: ctx.r₀ :: Tail).IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) hTail_ch
      (d.rng_ne (Nat.zero_le _) (by omega)) (List.cons_ne_nil _ _) ?_ ?_
    · rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (p - 1) (by omega)
    · exact (d.r0_adj_x (p - 1) (by omega)).symm
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons hLRch hEnd_ch (List.append_ne_nil_of_left_ne_nil hLne _)
      (List.append_ne_nil_of_left_ne_nil (d.rng_ne (Nat.zero_le _) (by omega)) _) ?_ ?_
    · rw [List.getLast_append_of_ne_nil _ hRne, hRlast]; exact d.adj_z_zp.symm
    · rw [List.head_append_of_ne_nil (d.rng_ne (Nat.zero_le _) (by omega)),
        d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z.symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hLlen : Lpart.length = d.Lj.length + (if p < d.j then segSumLen d.Ts p (d.j - 1) + (d.j - p) else 0) := by
      dsimp only [Lpart]; split_ifs with hlt
      · have hHplen : Hp.length = (d.T p (by omega)).length :=
          length_eq_of_nodup_mem_iff hHpnd (d.T_nodup p (by omega)) (hHpmem hlt)
        rw [List.length_append, List.length_reverse, List.length_cons, List.length_reverse,
          d.HtoSeg_len (by omega) (by omega) hHplen]; omega
      · simp
    have hRlen : Rpart.length = d.Rj.length + (if d.j < q then segSumLen d.Ts (d.j + 1) q + (q - d.j) else 0) := by
      dsimp only [Rpart]; split_ifs with hlt
      · have hHqlen : Hq.length = (d.T q hqk).length :=
          length_eq_of_nodup_mem_iff hHqnd (d.T_nodup q hqk) (hHqmem hlt)
        rw [List.length_append, List.length_reverse, List.length_cons, List.length_reverse,
          d.rngSetLast_len (by omega) hqk hHqlen, hHRlen]; omega
      · simp [hHRlen]
    have hTlen : Tail.length = if q < ctx.k then segSumLen d.Ts (q + 1) ctx.k + (ctx.k - q) else 0 := by
      dsimp only [Tail]; split_ifs with hlt
      · rw [List.length_cons, d.rng_len (by omega) le_rfl]; omega
      · simp
    have hspL : segSumLen d.Ts 0 (d.j - 1) = segSumLen d.Ts 0 (p - 1) +
        (if p < d.j then segSumLen d.Ts p (d.j - 1) else 0) := by
      split_ifs with hlt
      · have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p - 1) (hi := d.j - 1)
          (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
        have hstep : p - 1 + 1 = p := by omega
        rw [hstep] at hsp; exact hsp
      · have heq : d.j - 1 = p - 1 := by omega
        rw [heq]; simp
    have hspR : (if d.j < ctx.k then segSumLen d.Ts (d.j + 1) ctx.k else 0) =
        (if d.j < q then segSumLen d.Ts (d.j + 1) q else 0) +
        (if q < ctx.k then segSumLen d.Ts (q + 1) ctx.k else 0) := by
      split_ifs with h1 h2 h3
      · exact segSumLen_split (by omega) h3 (by rw [d.Ts_len]; omega)
      · have heq : q = ctx.k := by omega
        rw [heq, add_zero]
      · have heq : d.j = q := by omega
        rw [heq, zero_add]
      · omega
      · omega
      · omega
      · omega
      · simp
    have hlen_r := d.rng_len (lo := 0) (hi := p - 1) (Nat.zero_le _) (by omega)
    simp only [Q, List.length_append, List.length_cons, hLlen, hRlen, hTlen, hlen_r]
    split_ifs at htot hspL hspR ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ List.mem_cons_self
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      dsimp only [Lpart]; split_ifs
      · exact List.mem_append_left _ (List.mem_reverse.mpr hvL)
      · exact List.mem_reverse.mpr hvL
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      dsimp only [Rpart]; split_ifs
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr ((hHRmem _).mpr hvR)))
      · exact List.mem_reverse.mpr ((hHRmem _).mpr hvR)
    · by_cases hltp : m < p
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT)))
      · by_cases hltj : m < d.j
        · refine List.mem_append_left _ (List.mem_append_left _ ?_)
          dsimp only [Lpart]; split_ifs with hpj_lt
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr ?_))
            by_cases hmp : m = p
            · subst hmp; exact d.mem_HtoSeg_of_H ((hHpmem hpj_lt _).mpr hvT)
            · exact d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT
          · omega
        · by_cases hleq : m ≤ q
          · refine List.mem_append_left _ (List.mem_append_right _ ?_)
            dsimp only [Rpart]; split_ifs with hjq_lt
            · refine List.mem_append_left _ (List.mem_reverse.mpr ?_)
              by_cases hmq : m = q
              · subst hmq; exact d.mem_rngSetLast_of_H ((hHqmem hjq_lt _).mpr hvT)
              · exact d.mem_rngSetLast_of_T (by omega) (by omega) hqk hvT
            · omega
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))))
            dsimp only [Tail]; split_ifs with hqk_lt
            · exact List.mem_cons_of_mem _ (d.mem_rng_of_T (by omega) le_rfl hmk (by omega) hmk hvT)
            · omega
    · by_cases hmp1 : m = p - 1
      · have hxeq : d.x m hmk = d.x (p - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · by_cases hltp : m < p - 1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hltp)))
        · by_cases hltj : m < d.j
          · refine List.mem_append_left _ (List.mem_append_left _ ?_)
            dsimp only [Lpart]; split_ifs with hpj_lt
            · by_cases hmj1 : m = d.j - 1
              · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold x; congr 1
                rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr
                  (d.mem_HtoSeg_of_x (by omega) (by omega) (by omega))))
            · omega
          · by_cases hltq : m < q
            · refine List.mem_append_left _ (List.mem_append_right _ ?_)
              dsimp only [Rpart]; split_ifs with hjq_lt
              · by_cases hmj' : m = d.j
                · have hxeq : d.x m hmk = d.x d.j (by omega) := by unfold x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngSetLast_of_x (by omega) hltq hqk))
              · omega
            · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))))
              dsimp only [Tail]; split_ifs with hqk_lt
              · by_cases hmq : m = q
                · have hxeq : d.x m hmk = d.x q hqk_lt := by unfold x; congr 1
                  rw [hxeq]; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (d.mem_rng_of_x (by omega) le_rfl hmk (by omega) hmk)
              · omega
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- Helper for `|T₀| = 2, a₀ ~ v'`: `b₀ ≁ Hr.head` for every `1 ≤ r ≤ k` (using `Hr` of `T_r`
ending at `b_r`, or `Hr = T_j` when `r = j`). -/
lemma b0_not_adj_hamHead_of_T0_pair_a0_adj (d : CaseAData ctx)
    (hT0_len2 : (d.T 0 (Nat.zero_le _)).length = 2)
    {HR : List α} (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    (ha0v' : ctx.G.Adj (d.a 0 (Nat.zero_le _)) (HR.head hHRne))
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ ctx.k)
    {Hr : List α} (hHrne : Hr ≠ []) (hHrnd : Hr.Nodup) (hHrch : Hr.IsChain ctx.G.Adj)
    (hHrmem : r ≠ d.j → ∀ v, v ∈ Hr ↔ v ∈ d.T r hrk)
    (hHrlast : r ≠ d.j → Hr.getLast hHrne = d.b r hrk)
    (hHreq_j : r = d.j → Hr = d.T d.j d.hjk) :
    ¬ ctx.G.Adj (d.b 0 (Nat.zero_le _)) (Hr.head hHrne) := by
  intro hadj
  have hT0eq : d.T 0 (Nat.zero_le _) = [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] := by
    cases h : d.T 0 (Nat.zero_le _) with
    | nil => rw [h] at hT0_len2; simp at hT0_len2
    | cons x t =>
      cases t with
      | nil => rw [h] at hT0_len2; simp at hT0_len2
      | cons y s =>
        cases s with
        | nil =>
          have hx : d.a 0 (Nat.zero_le _) = x := by unfold a; simp [h]
          have hy : d.b 0 (Nat.zero_le _) = y := by unfold b; simp [h]
          rw [hx, hy]
        | cons _ _ => rw [h] at hT0_len2; simp at hT0_len2
  have ha0b0 : ctx.G.Adj (d.a 0 (Nat.zero_le _)) (d.b 0 (Nat.zero_le _)) :=
    (List.isChain_cons_cons.mp (hT0eq ▸ d.T_chain 0 (Nat.zero_le _))).1
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  by_cases hrj_le : r ≤ d.j
  · -- `1 ≤ r ≤ j`:
    -- Let `Hmid := if r < j then Hr ++ x_r :: rngToL (r + 1) else Lj`
    -- `r = 1`: `[r₀, x₀, b₀] ++ Hmid ++ [z, a₀] ++ HtoRng HR k`
    -- `2 ≤ r ≤ j`: `[r₀, x_{r-1}] ++ (rng 1 (r-1)).reverse ++ [x₀, b₀] ++ Hmid ++ [z, a₀] ++ HtoRng HR k`
    let Hmid : List α :=
      if h : r < d.j then Hr ++ d.x r (by omega) :: d.rngToL (r + 1)
      else d.Lj
    have hHmid_ne : Hmid ≠ [] := by
      dsimp only [Hmid]; split_ifs
      · exact List.append_ne_nil_of_left_ne_nil hHrne _
      · exact d.hLj_ne
    have hHmid_head : Hmid.head hHmid_ne = Hr.head hHrne := by
      dsimp only [Hmid]; split_ifs with hlt
      · exact List.head_append_of_ne_nil hHrne
      · have hreq : r = d.j := by omega
        have hHrj := hHreq_j hreq
        rw [d.Lj_head]
        have heq : Hr.head hHrne = d.a d.j d.hjk := by
          unfold a; simp only [hHrj]
        exact heq.symm
    have hHmid_last : Hmid.getLast hHmid_ne = d.uj := by
      dsimp only [Hmid]; split_ifs with hlt
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (d.rngToL_H_ne d.hLj_ne), d.rngToL_H_last d.hLj_ne]; rfl
      · rfl
    have hHmid_ch : Hmid.IsChain ctx.G.Adj := by
      dsimp only [Hmid]; split_ifs with hlt
      · refine chain_app_cons hHrch (d.rngToL_H_chain (by omega) d.hLj_ne d.Lj_chain d.Lj_head)
          hHrne (d.rngToL_H_ne d.hLj_ne) ?_ ?_
        · rw [hHrlast (by omega)]; exact d.adj_b_x r (by omega)
        · rw [d.rngToL_H_head (by omega) d.hLj_ne (fun _ => d.Lj_head)]; exact d.adj_x_a r (by omega)
      · exact d.Lj_chain
    have hHmid_len : Hmid.length = d.Lj.length + (if r < d.j then segSumLen d.Ts r (d.j - 1) + (d.j - r) else 0) := by
      dsimp only [Hmid]; split_ifs with hlt
      · have hHrlen : Hr.length = (d.T r hrk).length :=
          length_eq_of_nodup_mem_iff hHrnd (d.T_nodup r hrk) (hHrmem (by omega))
        rw [List.length_append, List.length_cons, d.rngToL_H_len (by omega), hHrlen]
        by_cases hstep : r + 1 < d.j
        · simp only [hstep, ↓reduceIte]
          rw [d.segSumLen_add_head (lo := r) (hi := d.j - 1) (by omega) (by omega)]; omega
        · simp only [hstep, ↓reduceIte]
          have heq : d.j - 1 = r := by omega
          rw [heq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [T]; omega
      · simp
    let Post := d.b 0 (Nat.zero_le _) :: (Hmid ++ d.z :: d.a 0 (Nat.zero_le _) :: d.HtoRng HR ctx.k)
    have hPost_ch : Post.IsChain ctx.G.Adj := by
      refine isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hHmid_ne _)
        (by rw [List.head_append_of_ne_nil hHmid_ne, hHmid_head]; exact hadj) ?_
      refine chain_app_cons hHmid_ch
        (isChain_cons_of_head (d.HtoRng_ne hHRne) (by rw [d.HtoRng_head hHRne]; exact ha0v')
          (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRlast))
        hHmid_ne (List.cons_ne_nil _ _) ?_ ?_
      · rw [hHmid_last]; exact d.adj_uj_z
      · exact d.a0_adj_z.symm
    let Pref : List α :=
      if h : 1 < r then ctx.r₀ :: d.x (r - 1) (by omega) :: ((d.rng 1 (r - 1)).reverse ++ [d.x 0 (by have := ctx.hk4; omega)])
      else [ctx.r₀, d.x 0 (by have := ctx.hk4; omega)]
    let Q := Pref ++ Post
    have hPref_ne : Pref ≠ [] := by dsimp only [Pref]; split_ifs <;> simp
    have hPref_ch : Pref.IsChain ctx.G.Adj := by
      dsimp only [Pref]; split_ifs with h1r
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (r - 1) (by omega),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil
            (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))) _) ?_ ?_⟩
        · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega))),
            List.head_reverse, d.rng_last (by omega) (by omega)]
          exact (d.adj_b_x (r - 1) (by omega)).symm
        · refine chain_app (isChain_reverse_of (d.rng_chain (by omega) (by omega)))
            (List.isChain_singleton _) (List.reverse_ne_nil_iff.mpr (d.rng_ne (by omega) (by omega)))
            (List.cons_ne_nil _ _) ?_
          rw [List.getLast_reverse, d.rng_head (by omega) (by omega), List.head_singleton]
          exact (d.adj_x_a 0 (by have := ctx.hk4; omega)).symm
      · exact List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega), List.isChain_singleton _⟩
    have hPref_last : Pref.getLast hPref_ne = d.x 0 (by have := ctx.hk4; omega) := by
      dsimp only [Pref]; split_ifs with h1r
      · rw [List.getLast_cons (List.cons_ne_nil _ _),
          List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_singleton]
      · simp
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app hPref_ch hPost_ch hPref_ne (List.cons_ne_nil _ _)
        (by rw [hPref_last]; exact (d.adj_b_x 0 (by have := ctx.hk4; omega)).symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hPref_len : Pref.length = 2 + (if 1 < r then segSumLen d.Ts 1 (r - 1) + (r - 1) else 0) := by
        dsimp only [Pref]; split_ifs with h1r
        · have hlr := d.rng_len (lo := 1) (hi := r - 1) (by omega) (by omega)
          simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil, hlr]; omega
        · simp
      have h0j : segSumLen d.Ts 0 (d.j - 1) = 2 +
          (if 1 < r then segSumLen d.Ts 1 (r - 1) else 0) +
          (if r < d.j then segSumLen d.Ts r (d.j - 1) else 0) := by
        by_cases hj1eq : d.j = 1
        · have hr1eq : r = 1 := by omega
          rw [hj1eq, hr1eq]; simp only [Nat.sub_self, lt_self_iff_false, ↓reduceIte, add_zero]
          rw [segSumLen_singleton (by rw [d.Ts_len]; omega)]; simpa [T] using hT0_len2
        · have hhead := d.segSumLen_add_head (lo := 0) (hi := d.j - 1) (by omega) (by omega)
          simp only [Nat.zero_add, hT0_len2] at hhead
          rw [hhead]
          split_ifs with h1r hrj
          · have hsp := segSumLen_split (Ts := d.Ts) (lo := 1) (m := r - 1) (hi := d.j - 1)
              (by omega) (by omega) (by rw [d.Ts_len]; omega)
            have hstep : r - 1 + 1 = r := by omega
            rw [hstep] at hsp; omega
          · have heq : d.j - 1 = r - 1 := by omega
            rw [heq]; omega
          · have hr1eq : r = 1 := by omega
            rw [hr1eq]
          · omega
      have hlenR := d.HtoRng_len (HR := HR) (hi := ctx.k) hjk le_rfl
      simp only [Q, Post, List.length_append, List.length_cons, hPref_len, hHmid_len, hlenR, hHRlen]
      split_ifs at htot h0j ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · refine List.mem_append_left _ ?_
        dsimp only [Pref]; split_ifs <;> exact List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        dsimp only [Hmid]; split_ifs
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_HL hvL))
        · exact hvL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))
      · by_cases hm0 : m = 0
        · subst hm0
          have hv0 : v ∈ [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] := hT0eq ▸ hvT
          rcases List.mem_cons.mp hv0 with rfl | hv0'
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          · have hvb : v = d.b 0 (Nat.zero_le _) := by simpa using hv0'
            rw [hvb]; exact List.mem_append_right _ List.mem_cons_self
        · by_cases hmr : m < r
          · refine List.mem_append_left _ ?_
            dsimp only [Pref]; split_ifs with h1r
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_reverse.mpr (d.mem_rng_of_T (by omega) (by omega) hmk (by omega) (by omega) hvT))))
            · omega
          · by_cases hltj : m < d.j
            · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
              dsimp only [Hmid]; split_ifs with hrj
              · by_cases hmeq : m = r
                · subst hmeq; exact List.mem_append_left _ ((hHrmem (by omega) _).mpr hvT)
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_T (by omega) hltj hvT))
              · omega
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)))))
      · by_cases hm0 : m = 0
        · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold x; congr 1
          rw [hxeq]; refine List.mem_append_left _ ?_
          dsimp only [Pref]; split_ifs
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        · by_cases hmr : m < r
          · refine List.mem_append_left _ ?_
            dsimp only [Pref]; split_ifs with h1r
            · by_cases hmeq : m = r - 1
              · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
                rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rng_of_x (by omega) (by omega) hmk (by omega) (by omega)))))
            · omega
          · by_cases hltj : m < d.j
            · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
              dsimp only [Hmid]; split_ifs with hrj
              · by_cases hmeq : m = r
                · have hxeq : d.x m hmk = d.x r (by omega) := by unfold x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_x (by omega) hltj))
              · omega
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (d.mem_HtoRng_of_x (by omega) hmk le_rfl)))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- `j < r ≤ k`: `[z] ++ (rngToL 1).reverse ++ [x_0, r_0, x_{r-1}] ++ (HtoRng HR (r-1)).reverse ++ [a_0, b_0] ++ HtoSeg Hr r k`
    have hjr : d.j < r := by omega
    have hHrlen : Hr.length = (d.T r hrk).length :=
      length_eq_of_nodup_mem_iff hHrnd (d.T_nodup r hrk) (hHrmem (by omega))
    let P1 := (d.rngToL 1).reverse
    let P2 := (d.HtoRng HR (r - 1)).reverse
    let P3 := d.HtoSeg Hr r ctx.k
    let Q := d.z :: (P1 ++ d.x 0 (by have := ctx.hk4; omega) :: ctx.r₀ :: d.x (r - 1) (by omega) ::
      (P2 ++ d.a 0 (Nat.zero_le _) :: d.b 0 (Nat.zero_le _) :: P3))
    have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToL_H_ne d.hLj_ne)
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne hHRne)
    have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHrne
    have h23 : (P2 ++ d.a 0 (Nat.zero_le _) :: d.b 0 (Nat.zero_le _) :: P3).IsChain ctx.G.Adj := by
      refine chain_app_cons (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) hHRne hHRch hHRlast))
        (isChain_cons_of_head hP3ne (by rw [d.HtoSeg_head hHrne]; exact hadj)
          (d.HtoSeg_chain hrk le_rfl hHrne hHrch (hHrlast (by omega))))
        hP2ne (List.cons_ne_nil _ _) ?_ ?_
      · rw [List.getLast_reverse, d.HtoRng_head hHRne]; exact ha0v'.symm
      · exact ha0b0
    have hQch : Q.IsChain ctx.G.Adj := by
      refine isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
        (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z.symm) ?_
      refine chain_app_cons (isChain_reverse_of (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head)) ?_
        hP1ne (List.cons_ne_nil _ _) ?_ ?_
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (r - 1) (by omega),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
        rw [List.head_append_of_ne_nil hP2ne, List.head_reverse,
          d.HtoRng_last (by omega) (by omega) hHRne (fun _ => hHRlast)]
        exact (d.adj_b_x (r - 1) (by omega)).symm
      · rw [List.getLast_reverse, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]
        exact (d.adj_x_a 0 (by have := ctx.hk4; omega)).symm
      · exact (d.r0_adj_x 0 (by have := ctx.hk4; omega)).symm
    have hQlen : Q.length ≤ Fintype.card α := by
      have h0j : segSumLen d.Ts 0 (d.j - 1) = 2 + (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
        split_ifs with h1j
        · rw [d.segSumLen_add_head (by omega) (by omega), hT0_len2]
        · have hj1eq : d.j - 1 = 0 := by omega
          rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simpa [T] using hT0_len2
      have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
          (if d.j < r - 1 then segSumLen d.Ts (d.j + 1) (r - 1) else 0) + segSumLen d.Ts r ctx.k := by
        split_ifs with hjr1
        · have hsp := segSumLen_split (Ts := d.Ts) (lo := d.j + 1) (m := r - 1) (hi := ctx.k)
            (by omega) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : r - 1 + 1 = r := by omega
          rw [hstep] at hsp; exact hsp
        · have heq : d.j + 1 = r := by omega
          rw [heq, zero_add]
      have hjlt : d.j < ctx.k := by omega
      have hlen1 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      have hlen2 := d.HtoRng_len (HR := HR) (hi := r - 1) (by omega) (by omega)
      have hlen3 := d.HtoSeg_len (H := Hr) (lo := r) (hi := ctx.k) hrk le_rfl hHrlen
      simp only [hjlt, ↓reduceIte] at htot
      simp only [Q, P1, P2, P3, List.length_cons, List.length_append, List.length_reverse,
        hlen1, hlen2, hlen3, hHRlen]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_HL hvL)))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))))
      · by_cases hm0 : m = 0
        · subst hm0
          have hv0 : v ∈ [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] := hT0eq ▸ hvT
          refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)))))
          rcases List.mem_cons.mp hv0 with rfl | hv0'
          · exact List.mem_cons_self
          · have hvb : v = d.b 0 (Nat.zero_le _) := by simpa using hv0'
            rw [hvb]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · by_cases hltj : m < d.j
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_T (by omega) hltj hvT)))
          · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))))
            by_cases hmr : m < r
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT))
            · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
              by_cases hmeq : m = r
              · subst hmeq; exact d.mem_HtoSeg_of_H ((hHrmem (by omega) _).mpr hvT)
              · exact d.mem_HtoSeg_of_T (by omega) hmk le_rfl hvT
      · by_cases hm0 : m = 0
        · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold x; congr 1
          rw [hxeq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        · by_cases hltj : m < d.j
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_x (by omega) hltj)))
          · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases hmeq : m = r - 1
            · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
              rw [hxeq]; exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              by_cases hmr : m < r - 1
              · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hmr (by omega)))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (d.mem_HtoSeg_of_x (by omega) hmk le_rfl)))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

end CaseAData

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- `T₀` is unconditionally a clique (by duality with `L_j` on `d.dual`). -/
lemma T0_clique (d : MinCaseAData ctx) :
    ctx.G.IsClique ((d.T 0 (Nat.zero_le _)).toFinset : Set α) := by
  have hcl := d.dual.toCaseAData.Lj_clique
  simpa only [MinCaseAData.dual, CaseAData.dual, List.toFinset_reverse] using hcl

/-- When `a₀ ~ HR.head`, NO vertex `u ∈ T₀ \ {a₀}` is adjacent to `HR.head`! -/
lemma T0_ne_a0_not_adj_HR_head (d : MinCaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    {u : α} (huT0 : u ∈ d.T 0 (Nat.zero_le _)) (hua0 : u ≠ d.a 0 (Nat.zero_le _)) :
    ¬ ctx.G.Adj u (HR.head hHRne) := by
  intro hadj
  have hcl : ∀ x ∈ (d.T 0 (Nat.zero_le _)).toFinset, ∀ y ∈ (d.T 0 (Nat.zero_le _)).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.T0_clique hx hy hxy
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl
    (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr huT0) hua0.symm
  have hH0len : H0.length = (d.T 0 (Nat.zero_le _)).length :=
    length_eq_of_nodup_mem_iff hH0nd (d.T_nodup 0 (Nat.zero_le _)) (fun v => by rw [hH0mem v, List.mem_toFinset])
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five
  have hj1 := d.hj1; have hjk := d.hjk
  let P1 := d.rngToL 1
  let P3 := d.HtoRng HR ctx.k
  let Q := ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P1 ++ d.z :: (H0 ++ P3))
  have hP1ne : P1 ≠ [] := d.rngToL_H_ne d.hLj_ne
  have hP3ne : P3 ≠ [] := d.HtoRng_ne hHRne
  have h23 : (H0 ++ P3).IsChain ctx.G.Adj :=
    chain_app hH0ch (d.HtoRng_chain hjk le_rfl hHRne hHRch hHRlast) hH0ne hP3ne
      (by rw [hH0l, d.HtoRng_head hHRne]; exact hadj)
  have h123 : (P1 ++ d.z :: (H0 ++ P3)).IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) h23 hP1ne
      (List.append_ne_nil_of_left_ne_nil hH0ne _) ?_ ?_
    · rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z
    · rw [List.head_append_of_ne_nil hH0ne, hH0h]; exact d.a0_adj_z.symm
  have hQch : Q.IsChain ctx.G.Adj := by
    refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
      isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _) ?_ h123⟩
    rw [List.head_append_of_ne_nil hP1ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]
    exact d.adj_x_a 0 (by have := ctx.hk4; omega)
  have hQlen : Q.length ≤ Fintype.card α := by
    have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
        (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
      split_ifs with h1j
      · exact d.segSumLen_add_head (by omega) (by omega)
      · have hj1eq : d.j - 1 = 0 := by omega
        rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
    simp only [Q, P1, P3, List.length_cons, List.length_append, d.rngToL_H_len hj1,
      d.HtoRng_len hjk le_rfl, hH0len, hHRlen]
    split_ifs at htot h0j ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_HR ((hHRmem _).mpr hvR))))))
    · by_cases hm0 : m = 0
      · subst hm0
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_left _ ((hH0mem _).mpr (List.mem_toFinset.mpr hvT))))))
      · by_cases hltj : m < d.j
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT)))))
    · by_cases hm0 : m = 0
      · have hxeq : d.x m hmk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
        rw [hxeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · by_cases hltj : m < d.j
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (d.mem_HtoRng_of_x (by omega) hmk le_rfl)))))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **UNIVERSAL-DUAL-MIS (`I_L^*(v')`)**: For ANY Ham path `HR` of `R_j` ending at `b_j` (`v' = HR.head`),
there exists `w₀ ∈ T₀` forming an exact `(k + 3)`-MIS `{r₀, w₀, a₁, …, a_k, v'}` with `w₀` also avoiding
all `b_1..b_k`, `u_j`, every `Hr.head` (`1 ≤ r ≤ k`), every `Hk.getLast` (`Hk` on `T_k` with `Hk.head = a_k`),
and every `HR_k.getLast` (`j = k`, `HR_k` on `R_k` with `HR_k.head = z^+`)! -/
lemma universal_dual_MIS (d : MinCaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk) :
    ∃ w₀ ∈ d.T 0 (Nat.zero_le _),
      ¬ ctx.G.Adj ctx.r₀ w₀ ∧
      ¬ ctx.G.Adj w₀ (HR.head hHRne) ∧
      ¬ ctx.G.Adj w₀ d.uj ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.a r hrk)) ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.b r hrk)) ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k) (_hrj : r ≠ d.j) {Hr : List α}
        (hHrne : Hr ≠ []) (_hHrnd : Hr.Nodup) (_hHrch : Hr.IsChain ctx.G.Adj)
        (_hHrmem : ∀ v, v ∈ Hr ↔ v ∈ d.T r hrk) (_hHrlast : Hr.getLast hHrne = d.b r hrk),
        ¬ ctx.G.Adj w₀ (Hr.head hHrne)) ∧
      (∀ {Hk : List α} (hHkne : Hk ≠ []) (_hHknd : Hk.Nodup) (_hHkch : Hk.IsChain ctx.G.Adj)
        (_hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl) (_hHkhead : Hk.head hHkne = d.a ctx.k le_rfl),
        ¬ ctx.G.Adj w₀ (Hk.getLast hHkne)) := by
  have hw0_nonlast : ∀ w₀ ∈ d.T 0 (Nat.zero_le _), w₀ ≠ d.b 0 (Nat.zero_le _) →
      ¬ ctx.G.Adj w₀ (HR.head hHRne) →
      ¬ ctx.G.Adj ctx.r₀ w₀ ∧ ¬ ctx.G.Adj w₀ (HR.head hHRne) ∧ ¬ ctx.G.Adj w₀ d.uj ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.a r hrk)) ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.b r hrk)) ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k) (_hrj : r ≠ d.j) {Hr : List α}
        (hHrne : Hr ≠ []) (_hHrnd : Hr.Nodup) (_hHrch : Hr.IsChain ctx.G.Adj)
        (_hHrmem : ∀ v, v ∈ Hr ↔ v ∈ d.T r hrk) (_hHrlast : Hr.getLast hHrne = d.b r hrk),
        ¬ ctx.G.Adj w₀ (Hr.head hHrne)) ∧
      (∀ {Hk : List α} (hHkne : Hk ≠ []) (_hHknd : Hk.Nodup) (_hHkch : Hk.IsChain ctx.G.Adj)
        (_hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl) (_hHkhead : Hk.head hHkne = d.a ctx.k le_rfl),
        ¬ ctx.G.Adj w₀ (Hk.getLast hHkne)) := by
    intro w₀ hw₀ hw₀b hw₀v'
    have hw₀A := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hw₀ hw₀b
    obtain ⟨_, _, H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := ctx.mem_segHamHeads.mp hw₀A
    refine ⟨d.not_adj_r0_T (Nat.zero_le _) hw₀, hw₀v', fun h => d.huj_T0 w₀ hw₀ h.symm,
      fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP hw₀A hr1 hrk).2,
      fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP hw₀A hr1 hrk).1,
      fun r hr1 hrk _ {Hr} hHrne hHrnd hHrch hHrmem hHrlast => by
        rw [← hH0h]
        exact d.not_adj_hamHead0_hamHead hH0ne hH0nd hH0ch hH0mem hH0l hr1 hrk hHrne hHrnd hHrch hHrmem hHrlast,
      fun {Hk} hHkne hHknd hHkch hHkmem hHkhead => ?_⟩
    have hre1 := ctx.reorder_front d.hP hH0ne hH0nd hH0ch hH0mem hH0l
    set P1 := interleave ((splitByX ctx.X_G d.P).set 0 H0) (d.P.filter (fun u => decide (u ∈ ctx.X_G)))
    obtain ⟨hP1v, hsp1, _⟩ := hre1
    have hTk1 : (splitByX ctx.X_G P1)[ctx.k]'(by rw [ctx.splitByX_length_eq hP1v]; omega) =
        d.T ctx.k le_rfl := by
      simp only [hsp1, List.getElem_set_ne (by have := ctx.hk4; omega : 0 ≠ ctx.k)]; rfl
    have hre2 := ctx.reorder_seg hP1v le_rfl hHkne hHknd hHkch
      (fun v => by rw [hTk1]; exact hHkmem v)
      (fun _ => by simp only [hTk1]; exact hHkhead)
      (fun h => (Nat.lt_irrefl _ h).elim)
    set P2 := interleave ((splitByX ctx.X_G P1).set ctx.k Hk) (P1.filter (fun u => decide (u ∈ ctx.X_G)))
    obtain ⟨hP2v, hsp2, _⟩ := hre2
    have h0_2 : (splitByX ctx.X_G P2)[0]'(by rw [ctx.splitByX_length_eq hP2v]; omega) = H0 := by
      have h1 : (splitByX ctx.X_G P2)[0]'(by rw [ctx.splitByX_length_eq hP2v]; omega) =
          ((splitByX ctx.X_G P1).set ctx.k Hk)[0]'(by rw [List.length_set, ctx.splitByX_length_eq hP1v]; omega) := by
        simp only [hsp2]
      rw [h1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]
      simp only [hsp1, List.getElem_set_self]
    have hk_2 : (splitByX ctx.X_G P2)[ctx.k]'(by rw [ctx.splitByX_length_eq hP2v]; omega) = Hk := by
      simp only [hsp2, List.getElem_set_self]
    have hno := ctx.not_adj_head0_last_pos hP2v (by have := ctx.hk4; omega) le_rfl
    simp only [h0_2, hk_2, hH0h] at hno
    exact hno
  by_cases ha0v' : ctx.G.Adj (d.a 0 (Nat.zero_le _)) (HR.head hHRne)
  · by_cases hlen3 : 3 ≤ (d.T 0 (Nat.zero_le _)).length
    · -- Pick `w₀ ∈ T₀ \ {a₀, b₀}`
      have hcard : 3 ≤ (d.T 0 (Nat.zero_le _)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (d.T_nodup 0 (Nat.zero_le _))]; exact hlen3
      have hne_sdiff : ((d.T 0 (Nat.zero_le _)).toFinset \ {d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)}).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hle := Finset.card_sdiff_add_card_inter (d.T 0 (Nat.zero_le _)).toFinset
          ({d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)} : Finset α)
        have hinter : ((d.T 0 (Nat.zero_le _)).toFinset ∩ {d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
        omega
      obtain ⟨w₀, hw₀s⟩ := hne_sdiff
      have ⟨hw₀T, hw₀ab⟩ := Finset.mem_sdiff.mp hw₀s
      have hw₀ : w₀ ∈ d.T 0 (Nat.zero_le _) := List.mem_toFinset.mp hw₀T
      have hw₀a : w₀ ≠ d.a 0 (Nat.zero_le _) := fun h => hw₀ab (by simp [h])
      have hw₀b : w₀ ≠ d.b 0 (Nat.zero_le _) := fun h => hw₀ab (by simp [h])
      exact ⟨w₀, hw₀, hw0_nonlast w₀ hw₀ hw₀b (d.T0_ne_a0_not_adj_HR_head hHRne hHRnd hHRch hHRmem hHRlast hw₀ hw₀a)⟩
    · -- `|T₀| = 2`: pick `w₀ := b₀`!
      have hT0_len2 : (d.T 0 (Nat.zero_le _)).length = 2 := by have := d.T0_len_ge2; omega
      refine ⟨d.b 0 (Nat.zero_le _), List.getLast_mem _,
        d.not_adj_r0_T (Nat.zero_le _) (List.getLast_mem _),
        fun h => d.IL_plus_not_adj_b_lt_j hHRne hHRnd hHRch hHRmem hHRlast d.hj1 h.symm,
        fun h => d.huj_T0 _ (List.getLast_mem _) h.symm,
        fun r hr1 hrk => d.b0_not_adj_hamHead_of_T0_pair_a0_adj hT0_len2 hHRne hHRnd hHRch hHRmem hHRlast ha0v'
          hr1 hrk (d.T_ne r hrk) (d.T_nodup r hrk) (d.T_chain r hrk)
          (fun _ _ => Iff.rfl) (fun _ => rfl) (fun heq => by unfold CaseAData.T; congr 1),
        fun r hr1 hrk => (ctx.I_R_not_adj d.hP).2 0 (by rw [d.Ts_len]; omega) r (by rw [d.Ts_len]; omega),
        fun r hr1 hrk hrj {Hr} hHrne hHrnd hHrch hHrmem hHrlast =>
          d.b0_not_adj_hamHead_of_T0_pair_a0_adj hT0_len2 hHRne hHRnd hHRch hHRmem hHRlast ha0v'
            hr1 hrk hHrne hHrnd hHrch (fun _ => hHrmem) (fun _ => hHrlast) (fun h => (hrj h).elim),
        fun {Hk} hHkne hHknd hHkch hHkmem hHkhead => ?_⟩
      obtain ⟨hPv, hsp, _⟩ := ctx.reorder_seg d.hP le_rfl hHkne hHknd hHkch hHkmem
        (fun _ => hHkhead) (fun h => (Nat.lt_irrefl _ h).elim)
      have h0' : (splitByX ctx.X_G _)[0]'(by rw [ctx.splitByX_length_eq hPv]; omega) = d.T 0 (Nat.zero_le _) := by
        simp only [hsp, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
      have hk' : (splitByX ctx.X_G _)[ctx.k]'(by rw [ctx.splitByX_length_eq hPv]; omega) = Hk := by
        simp only [hsp, List.getElem_set_self]
      have hno := (ctx.I_R_not_adj hPv).2 0 (by rw [ctx.splitByX_length_eq hPv]; omega)
        ctx.k (by rw [ctx.splitByX_length_eq hPv]; omega)
      simp only [h0', hk'] at hno
      exact hno
  · -- `a₀ ≁ v'`: pick `w₀ := a₀`!
    have ha0b0 : d.a 0 (Nat.zero_le _) ≠ d.b 0 (Nat.zero_le _) :=
      head_ne_getLast_of_nodup_len2 (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) d.T0_len_ge2
    exact ⟨d.a 0 (Nat.zero_le _), List.head_mem _, hw0_nonlast _ (List.head_mem _) ha0b0 ha0v'⟩

/-- Construct the exact `(k + 3)`-MIS `I_L^*(HR) = {r₀, w₀, a₁, …, a_k, HR.head}` with all properties! -/
lemma IL_star_indep (d : MinCaseAData ctx) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk)
    {w₀ : α} (hw₀T0 : w₀ ∈ d.T 0 (Nat.zero_le _))
    (hw₀r0 : ¬ ctx.G.Adj ctx.r₀ w₀) (hw₀v' : ¬ ctx.G.Adj w₀ (HR.head hHRne))
    (hw₀a : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.a r hrk)) :
    let f : Fin ctx.k → α := fun i => d.a (i.1 + 1) (by omega)
    let I : Finset α := insert ctx.r₀ (insert w₀ (insert (HR.head hHRne) (Finset.univ.image f)))
    ctx.G.IsIndepSet (I : Set α) ∧ I.card = ctx.k + 3 := by
  intro f I
  have hv'R : HR.head hHRne ∈ d.Rj := (hHRmem _).mp (List.head_mem hHRne)
  have hv'Tj : HR.head hHRne ∈ d.T d.j d.hjk := by
    rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv'R)
  have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
    by_contra hne
    exact d.T_disj (i₁ := i₁.1 + 1) (i₂ := i₂.1 + 1) (by omega) (by omega)
      (fun h => hne (Fin.ext (by omega)))
      (List.head_mem _) (by change f i₁ ∈ _; rw [heq]; exact List.head_mem _)
  have hv'_not_img : HR.head hHRne ∉ Finset.univ.image f := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    by_cases hij : i.1 + 1 = d.j
    · have hfeq : f i = d.a d.j d.hjk := by dsimp only [f]; unfold CaseAData.a CaseAData.T; congr 2
      rw [hfeq, ← d.Lj_head] at hi
      exact d.Lj_disj_Rj (List.head_mem d.hLj_ne) (hi ▸ hv'R)
    · exact d.T_disj (by omega) d.hjk hij (List.head_mem _) (hi ▸ hv'Tj)
  have hw0_not_mem : w₀ ∉ insert (HR.head hHRne) (Finset.univ.image f) := by
    intro hm
    rcases Finset.mem_insert.mp hm with rfl | himg
    · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 hv'Tj
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      exact d.T_disj (by omega) (Nat.zero_le _) (by omega) (List.head_mem _) (hi ▸ hw₀T0)
  have hr0_not_mem : ctx.r₀ ∉ insert w₀ (insert (HR.head hHRne) (Finset.univ.image f)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact (d.T_not_X_ne_r0 (Nat.zero_le _) hw₀T0).2 heq.symm
    · rcases Finset.mem_insert.mp hm1 with heq | himg
      · exact ctx.r₀_not_mem_U (heq ▸ d.Rj_mem_U hv'R)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
        exact (d.T_not_X_ne_r0 (by omega) (List.head_mem _)).2 hi
  have hcard : I.card = ctx.k + 3 := by
    rw [Finset.card_insert_of_notMem hr0_not_mem, Finset.card_insert_of_notMem hw0_not_mem,
      Finset.card_insert_of_notMem hv'_not_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hind : ctx.G.IsIndepSet (I : Set α) := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe] at hu hv
    have hv'_not_a : ∀ i : Fin ctx.k, ¬ ctx.G.Adj (HR.head hHRne) (f i) := fun i => by
      dsimp only [f]
      by_cases hij : i.1 + 1 = d.j
      · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
        rw [heq]; exact d.IL_plus_not_adj_aj hHRne hHRnd hHRch hHRmem hHRlast
      · exact d.IL_plus_not_adj_hamHead_ne_j hHRne hHRnd hHRch hHRmem hHRlast (by omega) (by omega) hij
          (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
    rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact ctx.G.loopless.irrefl _ hadj
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact hw₀r0 hadj
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact d.not_adj_r0_T d.hjk hv'Tj hadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv3
          exact d.not_adj_r0_T (by omega) (List.head_mem _) hadj
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact hw₀r0 hadj.symm
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3
        · exact d.not_adj_r0_T d.hjk hv'Tj hadj.symm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu3
          exact d.not_adj_r0_T (by omega) (List.head_mem _) hadj.symm
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2 <;>
      rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact ctx.G.loopless.irrefl _ hadj
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact hw₀v' hadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv3; exact hw₀a (i.1 + 1) (by omega) (by omega) hadj
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3
        · exact hw₀v' hadj.symm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu3; exact hw₀a (i.1 + 1) (by omega) (by omega) hadj.symm
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3 <;>
        rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact ctx.G.loopless.irrefl _ hadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv3; exact hv'_not_a i hadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu3; exact hv'_not_a i hadj.symm
        · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu3
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv3
          exact (ctx.I_L_not_adj d.hP).2 (i₁.1 + 1) (by rw [d.Ts_len]; omega)
            (i₂.1 + 1) (by rw [d.Ts_len]; omega) hadj
  exact ⟨hind, hcard⟩

/-- **`T_k` is unconditionally a clique when `j < k`**. -/
lemma Tk_clique (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k) :
    ctx.G.IsClique ((d.T ctx.k le_rfl).toFinset : Set α) := by
  obtain ⟨w₀, hw₀T0, hw₀r0, hw₀zp, _, hw₀a, _, _, hw₀Hk⟩ :=
    d.universal_dual_MIS d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
  have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
    hw₀T0 hw₀r0 hw₀zp hw₀a
  let f : Fin ctx.k → α := fun i => d.a (i.1 + 1) (by omega)
  let I : Finset α := insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image f)))
  have hak_mem : d.a ctx.k le_rfl ∈ I := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨ctx.k - 1, by have := ctx.hk4; omega⟩, Finset.mem_univ _, ?_⟩)))
    dsimp only [f]; unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
  have hcl_rev : ctx.G.IsClique ((d.T ctx.k le_rfl).reverse.toFinset : Set α) := by
    refine clique_of_segHamHeads_avoid_MIS ctx hIL_ind hIL_card hak_mem
      (List.reverse_ne_nil_iff.mpr (d.T_ne ctx.k le_rfl))
      (List.nodup_reverse.mpr (d.T_nodup ctx.k le_rfl))
      (isChain_reverse_of (d.T_chain ctx.k le_rfl))
      (List.getLast_reverse _) ?_ ?_
    · intro u hu huak huI
      have huTk : u ∈ d.T ctx.k le_rfl := List.mem_reverse.mp hu
      rcases Finset.mem_insert.mp huI with rfl | hu1
      · exact (d.T_not_X_ne_r0 le_rfl huTk).2 rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact d.T_disj (Nat.zero_le _) le_rfl (by have := ctx.hk4; omega) hw₀T0 huTk
        · rcases Finset.mem_insert.mp hu2 with rfl | himg
          · exact d.T_disj d.hjk le_rfl (by omega)
              (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))) huTk
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
            by_cases hik : i.1 + 1 = ctx.k
            · have hfeq : d.a (i.1 + 1) (by omega) = d.a ctx.k le_rfl := by unfold CaseAData.a CaseAData.T; congr 2
              rw [hfeq] at hi; exact huak hi.symm
            · exact d.T_disj (by omega) le_rfl hik (List.head_mem _) (hi ▸ huTk)
    · intro u hu w hw
      have ⟨hu_mem, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu
      have huTk : u ∈ d.T ctx.k le_rfl := List.mem_reverse.mp hu_mem
      let Hk := H.reverse
      have hHkne : Hk ≠ [] := List.reverse_ne_nil_iff.mpr hHne
      have hHknd : Hk.Nodup := List.nodup_reverse.mpr hHnd
      have hHkch : Hk.IsChain ctx.G.Adj := isChain_reverse_of hHch
      have hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl := fun v => by
        rw [List.mem_reverse, hHmem v, List.mem_reverse]
      have hHkh : Hk.head hHkne = d.a ctx.k le_rfl := by rw [List.head_reverse, hHl]
      have hHkl : Hk.getLast hHkne = u := by rw [List.getLast_reverse, hHh]
      have ⟨hwne, hwI⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI with rfl | hw1
      · intro h; exact d.not_adj_r0_T le_rfl huTk h.symm
      · rcases Finset.mem_insert.mp hw1 with rfl | hw2
        · intro h; exact hw₀Hk hHkne hHknd hHkch hHkmem hHkh (hHkl ▸ h.symm)
        · rcases Finset.mem_insert.mp hw2 with rfl | himg
          · intro h
            exact d.IL_plus_not_adj_Tk_end hjk_lt d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
              hHkne hHknd hHkch hHkmem (hHkl ▸ h.symm)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
            have hilt : i.1 + 1 < ctx.k := by
              by_contra hge
              have heq : f i = d.a ctx.k le_rfl := by dsimp only [f]; unfold CaseAData.a CaseAData.T; congr 2; omega
              exact hwne heq
            intro h
            exact d.Q_ap_bk_gen (by omega) hilt (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
              hHkne hHknd hHkch hHkmem (hHkl ▸ h.symm)
  simpa only [List.toFinset_reverse] using hcl_rev

/-- **`R_k` is unconditionally a clique when `j = k`**. -/
lemma Rk_clique (d : MinCaseAData ctx) (hjk_eq : d.j = ctx.k) :
    ctx.G.IsClique (d.Rj.toFinset : Set α) := by
  obtain ⟨w₀, hw₀T0, hw₀r0, hw₀zp, _, hw₀a, _, _, hw₀Hk⟩ :=
    d.universal_dual_MIS d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
  have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
    hw₀T0 hw₀r0 hw₀zp hw₀a
  let f : Fin ctx.k → α := fun i => d.a (i.1 + 1) (by omega)
  let I : Finset α := insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image f)))
  have hzp_mem : d.zp ∈ I := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcl_rev : ctx.G.IsClique (d.Rj.reverse.toFinset : Set α) := by
    refine clique_of_segHamHeads_avoid_MIS ctx hIL_ind hIL_card hzp_mem
      (List.reverse_ne_nil_iff.mpr d.hRj_ne) (List.nodup_reverse.mpr d.Rj_nodup)
      (isChain_reverse_of d.Rj_chain) (List.getLast_reverse _) ?_ ?_
    · intro u hu huzp huI
      have huR : u ∈ d.Rj := List.mem_reverse.mp hu
      have huTj : u ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ huR)
      rcases Finset.mem_insert.mp huI with rfl | hu1
      · exact ctx.r₀_not_mem_U (d.Rj_mem_U huR)
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 huTj
        · rcases Finset.mem_insert.mp hu2 with rfl | himg
          · exact huzp rfl
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
            by_cases hij : i.1 + 1 = d.j
            · have hfeq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
              rw [hfeq, ← d.Lj_head] at hi
              exact d.Lj_disj_Rj (List.head_mem d.hLj_ne) (hi ▸ huR)
            · exact d.T_disj (by omega) d.hjk hij (List.head_mem _) (hi ▸ huTj)
    · intro u hu w hw
      have ⟨hu_mem, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu
      have huR : u ∈ d.Rj := List.mem_reverse.mp hu_mem
      let HRk := H.reverse
      have hHRkne : HRk ≠ [] := List.reverse_ne_nil_iff.mpr hHne
      have hHRknd : HRk.Nodup := List.nodup_reverse.mpr hHnd
      have hHRkch : HRk.IsChain ctx.G.Adj := isChain_reverse_of hHch
      have hHRkmem : ∀ v, v ∈ HRk ↔ v ∈ d.Rj := fun v => by
        rw [List.mem_reverse, hHmem v, List.mem_reverse]
      have hHRkh : HRk.head hHRkne = d.zp := by rw [List.head_reverse, hHl]
      have hHRkl : HRk.getLast hHRkne = u := by rw [List.getLast_reverse, hHh]
      let Hk := d.Lj ++ d.z :: HRk
      have hHkne : Hk ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLj_ne _
      have hHknd : Hk.Nodup := by
        refine List.nodup_append.mpr ⟨d.Lj_nodup,
          List.nodup_cons.mpr ⟨fun hz => d.z_not_mem_Rj ((hHRkmem _).mp hz), hHRknd⟩, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_cons.mp hy with rfl | hyR
        · exact d.z_not_mem_Lj hx
        · exact d.Lj_disj_Rj hx ((hHRkmem _).mp hyR)
      have hHkch : Hk.IsChain ctx.G.Adj := chain_app_cons d.Lj_chain hHRkch d.hLj_ne hHRkne
        d.adj_uj_z (by rw [hHRkh]; exact d.adj_z_zp)
      have hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl := fun v => by
        have hTk : d.T ctx.k le_rfl = d.Lj ++ d.z :: d.Rj := by
          have : d.T ctx.k le_rfl = d.T d.j d.hjk := by unfold CaseAData.T; congr 1; omega
          rw [this]; exact d.Tj_split
        rw [hTk]; simp only [Hk, List.mem_append, List.mem_cons, hHRkmem]
      have hHkh : Hk.head hHkne = d.a ctx.k le_rfl := by
        rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]; unfold CaseAData.a CaseAData.T; congr 2
      have hHkl : Hk.getLast hHkne = u := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHRkne, hHRkl]
      have ⟨hwne, hwI⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI with rfl | hw1
      · intro h; exact (ctx.mem_U.mp (d.Rj_mem_U huR)).1 ((ctx.hNr₀ u).mp h.symm)
      · rcases Finset.mem_insert.mp hw1 with rfl | hw2
        · intro h; exact hw₀Hk hHkne hHknd hHkch hHkmem hHkh (hHkl ▸ h.symm)
        · rcases Finset.mem_insert.mp hw2 with rfl | himg
          · exact (hwne rfl).elim
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
            by_cases hilt : i.1 + 1 < ctx.k
            · intro h
              exact d.Q_ap_bk_gen (by omega) hilt (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
                hHkne hHknd hHkch hHkmem (hHkl ▸ h.symm)
            · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2; omega
              rw [heq]; intro h
              have hq := d.Q_pjq_gen d.hj1 le_rfl le_rfl d.hjk
                (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
                (fun hlt => by omega) (fun hlt => by omega)
                hHRkne hHRknd hHRkch hHRkmem hHRkh (fun hlt => by omega)
                (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
                (fun hlt => by omega) (fun hlt => by omega)
              simp only [lt_self_iff_false, ↓reduceIte, hHRkl] at hq
              exact hq h.symm
  simpa only [List.toFinset_reverse] using hcl_rev

end MinCaseAData

end Step2

/-! ### Section 3: Step 3 — `T_k-COMPLETELY-ISOLATED` (`j < k`) & `R_k-COMPLETELY-ISOLATED` (`j = k`) -/

section Step3

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Split a `Nodup` `G`-chain `L` at an interior vertex `w ∈ L \ {L.head, L.getLast}`. -/
lemma list_split_int {G : SimpleGraph α} {L : List α} (hLne : L ≠ [])
    (hLnd : L.Nodup) (hLch : L.IsChain G.Adj) {w : α} (hw : w ∈ L)
    (hwh : w ≠ L.head hLne) (hwl : w ≠ L.getLast hLne) :
    ∃ (L1 L2 : List α) (hL1ne : L1 ≠ []) (hL2ne : L2 ≠ []),
      L = L1 ++ w :: L2 ∧
      L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧
      G.Adj (L1.getLast hL1ne) w ∧ G.Adj w (L2.head hL2ne) ∧
      L1.head hL1ne = L.head hLne ∧ L2.getLast hL2ne = L.getLast hLne ∧
      L1.length + 1 + L2.length = L.length ∧
      L1.Nodup ∧ L2.Nodup ∧ w ∉ L1 ∧ w ∉ L2 := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
  have hpos : 0 < idx := by
    by_contra h0; have hi0 : idx = 0 := by omega
    apply hwh; rw [List.head_eq_getElem_zero]; congr 1
  have hlt : idx + 1 < L.length := by
    by_contra hge; have hilast : idx = L.length - 1 := by omega
    apply hwl; rw [List.getLast_eq_getElem]; congr 1
  let L1 := L.take idx
  let L2 := L.drop (idx + 1)
  have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by simp [L1]; omega)
  have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by simp [L2]; omega)
  have hEq : L = L1 ++ L[idx]'hidx :: L2 := by
    have h1 := (List.take_append_drop idx L).symm
    rw [List.drop_eq_getElem_cons hidx] at h1; exact h1
  have hL1ch : L1.IsChain G.Adj := isChain_of_append_l_bj (hEq ▸ hLch)
  have h2ch := isChain_cons_head_tail hL2ne (isChain_of_append_r_bj (hEq ▸ hLch))
  have hadj1 : G.Adj (L1.getLast hL1ne) L[idx] := by
    have h := adj_across_append_bj (hEq ▸ hLch) hL1ne (List.cons_ne_nil _ _)
    simpa only [List.head_cons] using h
  have hhead : L1.head hL1ne = L.head hLne := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L1]
  have hlast : L2.getLast hL2ne = L.getLast hLne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [L2, List.getElem_drop, List.length_drop]; congr 1; omega
  have hlen : L1.length + 1 + L2.length = L.length := by
    have h := congrArg List.length hEq; simp only [List.length_append, List.length_cons] at h; omega
  have ⟨hL1nd, hcons_nd, hdisj⟩ := List.nodup_append.mp (hEq ▸ hLnd)
  have ⟨hwnL2, hL2nd⟩ := List.nodup_cons.mp hcons_nd
  have hwnL1 : L[idx]'hidx ∉ L1 := fun h => hdisj _ h _ List.mem_cons_self rfl
  exact ⟨L1, L2, hL1ne, hL2ne, hEq, hL1ch, h2ch.2, hadj1, h2ch.1, hhead, hlast, hlen, hL1nd, hL2nd, hwnL1, hwnL2⟩

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- Reorder `T_k` (when `j < k`) preserving `MinCaseAData` (`T₀` and `L_j` are untouched). -/
def withTk (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k) {H : List α}
    (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ d.T ctx.k le_rfl)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (H.head hHne)) :
    MinCaseAData ctx where
  toCaseAData := d.toCaseAData.withTk hjk_lt hHne hHnd hHch hHmem hHx
  huj_T0 := fun u hu => by
    have hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHne hHnd hHch hHmem
      (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
    have h0 : (d.toCaseAData.withTk hjk_lt hHne hHnd hHch hHmem hHx).T 0 (Nat.zero_le _) =
        d.T 0 (Nat.zero_le _) := by
      unfold CaseAData.T CaseAData.Ts CaseAData.withTk
      simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]
    have hu' : u ∈ (d.toCaseAData.withTk hjk_lt hHne hHnd hHch hHmem hHx).T 0 (Nat.zero_le _) := hu
    rw [h0] at hu'
    exact d.huj_T0 u hu'

/-- Reorder `R_k` (when `j = k`) preserving `MinCaseAData` (`T₀` and `L_k` are untouched). -/
def withRk (d : MinCaseAData ctx) (hjk_eq : d.j = ctx.k) {HR : List α}
    (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj)
    (hzH : ctx.G.Adj d.z (HR.head hHRne)) :
    MinCaseAData ctx where
  toCaseAData := d.toCaseAData.withRk hjk_eq hHRne hHRnd hHRch hHRmem hzH
  huj_T0 := fun u hu => by
    let H := d.Lj ++ d.z :: HR
    have hHne : H ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLj_ne _
    have hHnd : H.Nodup := by
      refine List.nodup_append.mpr ⟨d.Lj_nodup, List.nodup_cons.mpr ⟨fun hz => d.z_not_mem_Rj ((hHRmem _).mp hz), hHRnd⟩, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_cons.mp hb with rfl | hbR
      · exact d.z_not_mem_Lj ha
      · exact d.Lj_disj_Rj ha ((hHRmem _).mp hbR)
    have hHch : H.IsChain ctx.G.Adj := chain_app_cons d.Lj_chain hHRch d.hLj_ne hHRne d.adj_uj_z hzH
    have hHmem : ∀ v, v ∈ H ↔ v ∈ d.T ctx.k le_rfl := fun v => by
      have hTk : d.T ctx.k le_rfl = d.Lj ++ d.z :: d.Rj := by
        have heq : d.T ctx.k le_rfl = d.T d.j d.hjk := by unfold CaseAData.T; congr 1; omega
        rw [heq]; exact d.Tj_split
      rw [hTk]; simp only [H, List.mem_append, List.mem_cons, hHRmem]
    have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (H.head hHne) := by
      have hh : H.head hHne = d.a ctx.k le_rfl := by
        rw [List.head_append_of_ne_nil d.hLj_ne, d.Lj_head]; unfold CaseAData.a CaseAData.T; congr 2
      rw [hh]
      have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
      have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
        unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
      rwa [heq] at hxa
    have hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHne hHnd hHch hHmem
      (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
    have h0 : (d.toCaseAData.withRk hjk_eq hHRne hHRnd hHRch hHRmem hzH).T 0 (Nat.zero_le _) =
        d.T 0 (Nat.zero_le _) := by
      change (splitByX ctx.X_G (interleave (d.Ts.set ctx.k H) d.xs))[0]'_ = d.T 0 (Nat.zero_le _)
      simp only [hre.2.1, List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0)]; rfl
    have hu' : u ∈ (d.toCaseAData.withRk hjk_eq hHRne hHRnd hHRch hHRmem hzH).T 0 (Nat.zero_le _) := hu
    rw [h0] at hu'
    exact d.huj_T0 u hu'

/-- Universal `Q^{(w)}` valid-path constructor shared by both `w ∈ int(R_j)` (`m = j`) and
`w ∈ int(T_m)` (`1 ≤ m < k, m ≠ j`): puts `L2` at index `0`, `T_{m+1}..T_{k-1}` at `1..k-m-1`,
`Mid` at `k - m` (head `a_k`, last `a_m`), and `T_{m-1}.rev..T_0.rev` at `k-m+1..k`. -/
lemma Qw_head_not_adj_IL_except_zp (d : MinCaseAData ctx)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < ctx.k)
    {L2 Mid : List α} (hL2ne : L2 ≠ []) (hMidne : Mid ≠ [])
    (hL2ch : L2.IsChain ctx.G.Adj) (hMidch : Mid.IsChain ctx.G.Adj)
    (hL2last : L2.getLast hL2ne = d.b m (by omega))
    (hMidhead : Mid.head hMidne = d.a ctx.k le_rfl)
    (hMidlast : Mid.getLast hMidne = d.a m (by omega))
    (hL2_noXr : ∀ u ∈ L2, u ∉ ctx.X_G ∧ u ≠ ctx.r₀)
    (hMid_noXr : ∀ u ∈ Mid, u ∉ ctx.X_G ∧ u ≠ ctx.r₀)
    (hcov_m : ∀ v ∈ d.T m (by omega), v ∈ L2 ∨ v ∈ Mid)
    (hcov_k : ∀ v ∈ d.T ctx.k le_rfl, v ∈ Mid)
    (hlen_eq : L2.length + Mid.length = (d.T m (by omega)).length + (d.T ctx.k le_rfl).length)
    {w₀ : α} (hw₀T0 : w₀ ∈ d.T 0 (Nat.zero_le _)) :
    ¬ ctx.G.Adj ctx.r₀ (L2.head hL2ne) ∧
    ¬ ctx.G.Adj (L2.head hL2ne) w₀ ∧
    ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj (L2.head hL2ne) (d.a r hrk) := by
  let Ts_w : List (List α) :=
    L2 :: (((d.Ts.drop (m + 1)).take (ctx.k - m - 1)) ++
      (Mid :: ((d.Ts.take m).reverse.map List.reverse)))
  let xs_w : List α := d.xs.drop m ++ (d.xs.take m).reverse
  have hTs := d.Ts_len; have hxs := d.xs_len
  have hTw_len : Ts_w.length = ctx.k + 1 := by simp [Ts_w, hTs]; omega
  have hxw_len : xs_w.length = ctx.k := by simp [xs_w, hxs]; omega
  have hlen : Ts_w.length = xs_w.length + 1 := by omega
  have hmid_len : ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).length = ctx.k - m - 1 := by simp [hTs]
  have hTw_0 : Ts_w[0]'(by omega) = L2 := rfl
  have hTw_mid : ∀ idx (h1 : 1 ≤ idx) (h2 : idx < ctx.k - m),
      Ts_w[idx]'(by omega) = d.T (m + idx) (by omega) := by
    intro idx h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, idx = r + 1 := ⟨idx - 1, by omega⟩
    have hlt : r < ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).length := by omega
    simp only [Ts_w, List.getElem_cons_succ, List.getElem_append_left hlt, List.getElem_take,
      List.getElem_drop, CaseAData.T]
    congr 1; omega
  have hTw_km : Ts_w[ctx.k - m]'(by omega) = Mid := by
    obtain ⟨r, hr⟩ : ∃ r, ctx.k - m = r + 1 := ⟨ctx.k - m - 1, by omega⟩
    have h1 : Ts_w[ctx.k - m]'(by omega) = Ts_w[r + 1]'(by omega) := by congr 1
    have hge : ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).length ≤ r := by omega
    have hsub : r - ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).length = 0 := by omega
    rw [h1]
    simp only [Ts_w, List.getElem_cons_succ, List.getElem_append_right hge, hsub, List.getElem_cons_zero]
  have hTw_back : ∀ idx (h1 : ctx.k - m < idx) (h2 : idx ≤ ctx.k),
      Ts_w[idx]'(by omega) = (d.T (ctx.k - idx) (by omega)).reverse := by
    intro idx h1 h2
    obtain ⟨r, rfl⟩ : ∃ r, idx = r + 1 := ⟨idx - 1, by omega⟩
    have hge : ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).length ≤ r := by omega
    have hdiff : r - (ctx.k - m - 1) = (r - (ctx.k - m)) + 1 := by omega
    simp only [Ts_w, List.getElem_cons_succ, List.getElem_append_right hge]
    simp only [hmid_len, hdiff, List.getElem_cons_succ, List.getElem_map, List.getElem_reverse,
      List.getElem_take, List.length_take, hTs, CaseAData.T]
    congr 2; omega
  have hxw_lt : ∀ idx (h1 : idx < ctx.k - m), xs_w[idx]'(by omega) = d.x (m + idx) (by omega) := by
    intro idx h1
    have hlt : idx < (d.xs.drop m).length := by simp [hxs]; omega
    simp only [xs_w, List.getElem_append_left hlt, List.getElem_drop, CaseAData.x]
  have hxw_ge : ∀ idx (h1 : ctx.k - m ≤ idx) (h2 : idx < ctx.k),
      xs_w[idx]'(by omega) = d.x (ctx.k - 1 - idx) (by omega) := by
    intro idx h1 h2
    have hdl : (d.xs.drop m).length = ctx.k - m := by simp [hxs]
    have hge : (d.xs.drop m).length ≤ idx := by omega
    simp only [xs_w, List.getElem_append_right hge, hdl, List.getElem_reverse, List.getElem_take,
      List.length_take, hxs, CaseAData.x]
    congr 1; omega
  have hne : ∀ S ∈ Ts_w, S ≠ [] := by
    intro S hS; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hS
    by_cases h0 : idx = 0
    · subst h0; exact hL2ne
    · by_cases hlt : idx < ctx.k - m
      · rw [hTw_mid idx (by omega) hlt]; exact d.T_ne _ _
      · by_cases heq : idx = ctx.k - m
        · subst heq; rw [hTw_km]; exact hMidne
        · rw [hTw_back idx (by omega) (by omega)]; exact List.reverse_ne_nil_iff.mpr (d.T_ne _ _)
  let Qw := interleave Ts_w xs_w
  have hQw_ch : Qw.IsChain ctx.G.Adj := by
    refine interleave_isChain_mk hlen hne ?_ ?_
    · intro idx hidx
      by_cases h0 : idx = 0
      · subst h0; exact hL2ch
      · by_cases hlt : idx < ctx.k - m
        · rw [hTw_mid idx (by omega) hlt]; exact d.T_chain _ _
        · by_cases heq : idx = ctx.k - m
          · subst heq; rw [hTw_km]; exact hMidch
          · rw [hTw_back idx (by omega) (by omega)]; exact isChain_reverse_of (d.T_chain _ _)
    · intro idx hidx
      have hidx_k : idx < ctx.k := by omega
      by_cases hlt : idx < ctx.k - m
      · rw [hxw_lt idx hlt]
        constructor
        · by_cases h0 : idx = 0
          · subst h0; simp only [hTw_0, hL2last, Nat.add_zero]; exact d.adj_b_x m hmk
          · simp only [hTw_mid idx (by omega) hlt]; exact d.adj_b_x (m + idx) (by omega)
        · by_cases hnext : idx + 1 < ctx.k - m
          · simp only [hTw_mid (idx + 1) (by omega) hnext]
            have hxa := d.adj_x_a (m + idx) (by omega)
            have heq : d.a (m + idx + 1) (by omega) = d.a (m + (idx + 1)) (by omega) := by
              unfold CaseAData.a CaseAData.T; congr 2
            rwa [heq] at hxa
          · have hkeq : idx + 1 = ctx.k - m := by omega
            have hget : Ts_w[idx + 1]'(by omega) = Mid := by simpa only [hkeq] using hTw_km
            simp only [hget, hMidhead]
            have hxa := d.adj_x_a (m + idx) (by omega)
            have heq : d.a (m + idx + 1) (by omega) = d.a ctx.k le_rfl := by
              unfold CaseAData.a CaseAData.T; congr 2; omega
            rwa [heq] at hxa
      · rw [hxw_ge idx (by omega) hidx_k]
        constructor
        · by_cases heq : idx = ctx.k - m
          · have hget : Ts_w[idx]'(by omega) = Mid := by simpa only [heq] using hTw_km
            simp only [hget, hMidlast]
            have hxa := d.adj_x_a (ctx.k - 1 - idx) (by omega)
            have haeq : d.a (ctx.k - 1 - idx + 1) (by omega) = d.a m (by omega) := by
              unfold CaseAData.a CaseAData.T; congr 2; omega
            rw [haeq] at hxa; exact hxa.symm
          · simp only [hTw_back idx (by omega) (by omega), List.getLast_reverse]
            have hxa := d.adj_x_a (ctx.k - 1 - idx) (by omega)
            have haeq : d.a (ctx.k - 1 - idx + 1) (by omega) = d.a (ctx.k - idx) (by omega) := by
              unfold CaseAData.a CaseAData.T; congr 2; omega
            rw [haeq] at hxa; exact hxa.symm
        · simp only [hTw_back (idx + 1) (by omega) (by omega), List.head_reverse]
          have hbx := d.adj_b_x (ctx.k - 1 - idx) (by omega)
          have hbeq : d.b (ctx.k - (idx + 1)) (by omega) = d.b (ctx.k - 1 - idx) (by omega) := by
            unfold CaseAData.b CaseAData.T; congr 2; omega
          change ctx.G.Adj _ (d.b (ctx.k - (idx + 1)) (by omega))
          rw [hbeq]; exact hbx.symm
  have hTdisjX : ∀ S ∈ Ts_w, ∀ u ∈ S, u ∉ ctx.X_G := by
    intro S hS u hu; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hS
    by_cases h0 : idx = 0
    · subst h0; exact (hL2_noXr u hu).1
    · by_cases hlt : idx < ctx.k - m
      · rw [hTw_mid idx (by omega) hlt] at hu; exact (d.T_not_X_ne_r0 _ hu).1
      · by_cases heq : idx = ctx.k - m
        · subst heq; rw [hTw_km] at hu; exact (hMid_noXr u hu).1
        · rw [hTw_back idx (by omega) (by omega)] at hu; exact (d.T_not_X_ne_r0 _ (List.mem_reverse.mp hu)).1
  have hxmemX : ∀ u ∈ xs_w, u ∈ ctx.X_G := by
    intro u hu; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
    by_cases hlt : idx < ctx.k - m
    · rw [hxw_lt idx hlt]; exact d.x_mem_X _ _
    · rw [hxw_ge idx (by omega) (by omega)]; exact d.x_mem_X _ _
  have hQw_cov : ∀ v, v ∈ Qw ↔ v ≠ ctx.r₀ := by
    intro v; unfold Qw; rw [mem_interleave hlen]
    constructor
    · rintro (⟨S, hS, hvS⟩ | hvx)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hS
        by_cases h0 : idx = 0
        · subst h0; exact (hL2_noXr v hvS).2
        · by_cases hlt : idx < ctx.k - m
          · rw [hTw_mid idx (by omega) hlt] at hvS; exact (d.T_not_X_ne_r0 _ hvS).2
          · by_cases heq : idx = ctx.k - m
            · subst heq; rw [hTw_km] at hvS; exact (hMid_noXr v hvS).2
            · rw [hTw_back idx (by omega) (by omega)] at hvS; exact (d.T_not_X_ne_r0 _ (List.mem_reverse.mp hvS)).2
      · intro hr; exact ctx.hr₀X (hr ▸ hxmemX v hvx)
    · intro hvr
      have hTcov : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → ∃ S ∈ Ts_w, v ∈ S := by
        intro r hrk hvT
        by_cases hrm : r = m
        · subst hrm
          rcases hcov_m v hvT with hv2 | hvM
          · exact ⟨Ts_w[0]'(by omega), List.getElem_mem _, hv2⟩
          · exact ⟨Ts_w[ctx.k - r]'(by omega), List.getElem_mem _, by rwa [hTw_km]⟩
        · by_cases hrkeq : r = ctx.k
          · subst hrkeq
            exact ⟨Ts_w[ctx.k - m]'(by omega), List.getElem_mem _, by rw [hTw_km]; exact hcov_k v hvT⟩
          · by_cases hlt : r < m
            · refine ⟨Ts_w[ctx.k - r]'(by omega), List.getElem_mem _, ?_⟩
              rw [hTw_back (ctx.k - r) (by omega) (by omega)]
              have heq : d.T (ctx.k - (ctx.k - r)) (by omega) = d.T r hrk := by unfold CaseAData.T; congr 1; omega
              rw [heq]; exact List.mem_reverse.mpr hvT
            · refine ⟨Ts_w[r - m]'(by omega), List.getElem_mem _, ?_⟩
              rw [hTw_mid (r - m) (by omega) (by omega)]
              have heq : d.T (m + (r - m)) (by omega) = d.T r hrk := by unfold CaseAData.T; congr 1; omega
              rwa [heq]
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact (hvr rfl).elim
      · exact Or.inl (hTcov d.j d.hjk (by rw [d.Tj_split]; simp))
      · exact Or.inl (hTcov d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL))
      · exact Or.inl (hTcov d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR)))
      · exact Or.inl (hTcov r hrk hvT)
      · right
        by_cases hlt : r < m
        · have hidx : ctx.k - 1 - r < xs_w.length := by omega
          have heq := hxw_ge (ctx.k - 1 - r) (by omega) (by omega)
          have hxeq : d.x (ctx.k - 1 - (ctx.k - 1 - r)) (by omega) = d.x r hrk := by unfold CaseAData.x; congr 1; omega
          rw [← hxeq, ← heq]; exact List.getElem_mem hidx
        · have hidx : r - m < xs_w.length := by omega
          have heq := hxw_lt (r - m) (by omega)
          have hxeq : d.x (m + (r - m)) (by omega) = d.x r hrk := by unfold CaseAData.x; congr 1; omega
          rw [← hxeq, ← heq]; exact List.getElem_mem hidx
  have hQw_len : Qw.length ≤ Fintype.card α - 1 := by
    have hadd : ∀ (M : List (List α)) (c : ℕ),
        M.foldr (fun T acc => T.length + acc) c = M.foldr (fun T acc => T.length + acc) 0 + c := by
      intro M c; induction M with
      | nil => simp
      | cons b s ihs => simp [ihs]; omega
    have hfold_rev : ∀ L : List (List α),
        (L.reverse.map List.reverse).foldr (fun T acc => T.length + acc) 0 =
        L.foldr (fun T acc => T.length + acc) 0 := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, List.length_reverse, add_zero]
        rw [hadd, ih]; omega
    have h1 := interleave_length_foldr hlen
    change Qw.length = Ts_w.foldr (fun T acc => T.length + acc) 0 + xs_w.length at h1
    rw [hxw_len] at h1
    have hfold_T : Ts_w.foldr (fun T acc => T.length + acc) 0 =
        L2.length + ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).foldr (fun T acc => T.length + acc) 0 +
        Mid.length + (d.Ts.take m).foldr (fun T acc => T.length + acc) 0 := by
      simp only [Ts_w, List.foldr_cons, List.foldr_append]
      rw [hadd, hfold_rev]; omega
    have hleft : (d.Ts.take m).foldr (fun T acc => T.length + acc) 0 = segSumLen d.Ts 0 (m - 1) := by
      unfold segSumLen; rw [List.drop_zero]; congr 2; omega
    have hmid : ((d.Ts.drop (m + 1)).take (ctx.k - m - 1)).foldr (fun T acc => T.length + acc) 0 =
        if m + 1 < ctx.k then segSumLen d.Ts (m + 1) (ctx.k - 1) else 0 := by
      split_ifs with hlt
      · unfold segSumLen; congr 2; omega
      · have h0 : ctx.k - m - 1 = 0 := by omega
        rw [h0]; simp
    have htot := d.total_segSumLen
    have hsp1 := d.segSumLen_add_last (lo := 0) (hi := ctx.k) (by have := ctx.hk4; omega) le_rfl
    have hsp2 : segSumLen d.Ts 0 (ctx.k - 1) = segSumLen d.Ts 0 (m - 1) + (d.T m (by omega)).length +
        (if m + 1 < ctx.k then segSumLen d.Ts (m + 1) (ctx.k - 1) else 0) := by
      have hspL := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m - 1) (hi := m) (Nat.zero_le _) (by omega) (by rw [hTs]; omega)
      have hstep : m - 1 + 1 = m := by omega
      rw [hstep, segSumLen_singleton (by rw [hTs]; omega)] at hspL
      split_ifs with hlt
      · have hspR := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m) (hi := ctx.k - 1) (Nat.zero_le _) (by omega) (by rw [hTs]; omega)
        change segSumLen d.Ts 0 m = segSumLen d.Ts 0 (m - 1) + (d.T m (by omega)).length at hspL
        omega
      · have heq : ctx.k - 1 = m := by omega
        rw [heq]; change segSumLen d.Ts 0 m = segSumLen d.Ts 0 (m - 1) + (d.T m (by omega)).length at hspL; omega
    omega
  have hQwv : ctx.IsValidPath Qw := ctx.isValidPath_of_length_le hQw_ch hQw_cov hQw_len
  have hspw : splitByX ctx.X_G Qw = Ts_w := (splitByX_interleave ctx.X_G hlen hxmemX hTdisjX).1
  refine ⟨fun h => (hL2_noXr _ (List.head_mem hL2ne)).1 ((ctx.hNr₀ _).mp h), ?_, ?_⟩
  · -- `L2.head ≁ w₀` using `Ts_w[k] = (d.T 0).reverse` and `T0_clique`!
    have hseg0 : (splitByX ctx.X_G Qw)[0]'(by rw [ctx.splitByX_length_eq hQwv]; omega) = L2 := by
      simp only [hspw]; exact hTw_0
    have hsegk : (splitByX ctx.X_G Qw)[ctx.k]'(by rw [ctx.splitByX_length_eq hQwv]; omega) =
        (d.T 0 (Nat.zero_le _)).reverse := by
      simp only [hspw]; simpa only [Nat.sub_self] using hTw_back ctx.k (by omega) le_rfl
    by_cases hw0b : w₀ = d.b 0 (Nat.zero_le _)
    · subst hw0b
      have hno := ctx.not_adj_head0_head_pos hQwv (by have := ctx.hk4; omega) le_rfl
      simp only [hseg0, hsegk, List.head_reverse] at hno; exact hno
    · have hcl : ∀ x ∈ (d.T 0 (Nat.zero_le _)).toFinset, ∀ y ∈ (d.T 0 (Nat.zero_le _)).toFinset,
          x ≠ y → ctx.G.Adj x y := fun x hx y hy hxy => d.T0_clique hx hy hxy
      obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr (List.getLast_mem _)) (List.mem_toFinset.mpr hw₀T0) (Ne.symm hw0b)
      have hre := ctx.reorder_seg hQwv le_rfl hH0ne hH0nd hH0ch
        (fun v => by rw [hsegk, List.mem_reverse, hH0mem v, List.mem_toFinset])
        (fun _ => by simp only [hsegk, List.head_reverse, hH0h])
        (fun h => (Nat.lt_irrefl _ h).elim)
      set Qw' := interleave ((splitByX ctx.X_G Qw).set ctx.k H0) (Qw.filter (fun u => decide (u ∈ ctx.X_G)))
      obtain ⟨hQw'v, hsp', _⟩ := hre
      have h0' : (splitByX ctx.X_G Qw')[0]'(by rw [ctx.splitByX_length_eq hQw'v]; omega) = L2 := by
        simp only [hsp', List.getElem_set_ne (by have := ctx.hk4; omega : ctx.k ≠ 0), hseg0]
      have hk' : (splitByX ctx.X_G Qw')[ctx.k]'(by rw [ctx.splitByX_length_eq hQw'v]; omega) = H0 := by
        simp only [hsp', List.getElem_set_self]
      have hno := ctx.not_adj_head0_last_pos hQw'v (by have := ctx.hk4; omega) le_rfl
      simp only [h0', hk', hH0l] at hno; exact hno
  · -- `L2.head ≁ a_r` for ALL `1 ≤ r ≤ k`!
    intro r hr1 hrk
    have hseg0 : (splitByX ctx.X_G Qw)[0]'(by rw [ctx.splitByX_length_eq hQwv]; omega) = L2 := by
      simp only [hspw]; exact hTw_0
    by_cases hlt : r < m
    · have hsegr : (splitByX ctx.X_G Qw)[ctx.k - r]'(by rw [ctx.splitByX_length_eq hQwv]; omega) =
          (d.T r hrk).reverse := by
        simp only [hspw]; rw [hTw_back (ctx.k - r) (by omega) (by omega)]
        congr 1; unfold CaseAData.T; congr 1; omega
      have hno := ctx.not_adj_head0_last_pos hQwv (i := ctx.k - r) (by omega) (by omega)
      simp only [hseg0, hsegr, List.getLast_reverse] at hno; exact hno
    · by_cases heq : r = m
      · subst heq
        have hsegm : (splitByX ctx.X_G Qw)[ctx.k - r]'(by rw [ctx.splitByX_length_eq hQwv]; omega) = Mid := by
          simp only [hspw]; exact hTw_km
        have hno := ctx.not_adj_head0_last_pos hQwv (i := ctx.k - r) (by omega) (by omega)
        simp only [hseg0, hsegm, hMidlast] at hno; exact hno
      · by_cases hrkeq : r = ctx.k
        · subst hrkeq
          have hsegm : (splitByX ctx.X_G Qw)[ctx.k - m]'(by rw [ctx.splitByX_length_eq hQwv]; omega) = Mid := by
            simp only [hspw]; exact hTw_km
          have hno := ctx.not_adj_head0_head_pos hQwv (i := ctx.k - m) (by omega) (by omega)
          simp only [hseg0, hsegm, hMidhead] at hno; exact hno
        · have hsegr : (splitByX ctx.X_G Qw)[r - m]'(by rw [ctx.splitByX_length_eq hQwv]; omega) = d.T r hrk := by
            simp only [hspw]; rw [hTw_mid (r - m) (by omega) (by omega)]
            unfold CaseAData.T; congr 1; omega
          have hno := ctx.not_adj_head0_head_pos hQwv (i := r - m) (by omega) (by omega)
          simp only [hseg0, hsegr] at hno; exact hno

/-- No interior vertex `w ∈ int(R_j)` (`j < k`) is adjacent to `b_k`. -/
lemma bk_not_adj_int_Rj (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {w : α} (hwR : w ∈ d.Rj) (hwzp : w ≠ d.zp) (hwbj : w ≠ d.b d.j d.hjk) :
    ¬ ctx.G.Adj (d.b ctx.k le_rfl) w := by
  intro hbk_w
  obtain ⟨L1, L2, hL1ne, hL2ne, hRj_eq, hL1ch, hL2ch, hL1w, hwL2, hL1h, hL2l, hlenR, _, _, hwnL1, hwnL2⟩ :=
    list_split_int d.hRj_ne d.Rj_nodup d.Rj_chain hwR hwzp (by rwa [d.Rj_last])
  obtain ⟨w₀, hw₀T0, hw₀r0, hw₀zp, _, hw₀a, _, _, _⟩ :=
    d.universal_dual_MIS d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
  have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
    hw₀T0 hw₀r0 hw₀zp hw₀a
  let Mid := d.T ctx.k le_rfl ++ w :: L1.reverse ++ d.z :: d.Lj.reverse
  have hMidne : Mid ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (d.T_ne ctx.k le_rfl) _) _
  have hMidch : Mid.IsChain ctx.G.Adj := by
    have h1 : (d.T ctx.k le_rfl ++ w :: L1.reverse).IsChain ctx.G.Adj :=
      chain_app_cons (d.T_chain ctx.k le_rfl) (isChain_reverse_of hL1ch) (d.T_ne ctx.k le_rfl)
        (List.reverse_ne_nil_iff.mpr hL1ne) hbk_w (by rw [List.head_reverse]; exact hL1w.symm)
    refine chain_app_cons h1 (isChain_reverse_of d.Lj_chain)
      (List.append_ne_nil_of_left_ne_nil (d.T_ne ctx.k le_rfl) _) (List.reverse_ne_nil_iff.mpr d.hLj_ne) ?_ ?_
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.reverse_ne_nil_iff.mpr hL1ne), List.getLast_reverse, hL1h]
      exact d.adj_z_zp.symm
    · rw [List.head_reverse]; exact d.adj_uj_z.symm
  have hMidhead : Mid.head hMidne = d.a ctx.k le_rfl := by
    rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (d.T_ne ctx.k le_rfl) _),
      List.head_append_of_ne_nil (d.T_ne ctx.k le_rfl)]; rfl
  have hMidlast : Mid.getLast hMidne = d.a d.j d.hjk := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.reverse_ne_nil_iff.mpr d.hLj_ne), List.getLast_reverse, d.Lj_head]
  have hL2_noXr : ∀ u ∈ L2, u ∉ ctx.X_G ∧ u ≠ ctx.r₀ := fun u hu =>
    d.T_not_X_ne_r0 d.hjk (by rw [d.Tj_split, hRj_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu))))
  have hMid_noXr : ∀ u ∈ Mid, u ∉ ctx.X_G ∧ u ≠ ctx.r₀ := fun u hu => by
    simp only [Mid, List.mem_append, List.mem_cons, List.mem_reverse] at hu
    rcases hu with (hTk | rfl | hL1) | rfl | hLj
    · exact d.T_not_X_ne_r0 le_rfl hTk
    · exact d.T_not_X_ne_r0 d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwR))
    · exact d.T_not_X_ne_r0 d.hjk (by rw [d.Tj_split, hRj_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hL1)))
    · exact d.T_not_X_ne_r0 d.hjk (by rw [d.Tj_split]; simp)
    · exact d.T_not_X_ne_r0 d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hLj)
  have hcov_j : ∀ v ∈ d.T d.j d.hjk, v ∈ L2 ∨ v ∈ Mid := fun v hv => by
    rw [d.Tj_split, hRj_eq] at hv
    simp only [Mid, List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢
    tauto
  have hcov_k : ∀ v ∈ d.T ctx.k le_rfl, v ∈ Mid := fun v hv =>
    List.mem_append_left _ (List.mem_append_left _ hv)
  have hlen_eq : L2.length + Mid.length = (d.T d.j d.hjk).length + (d.T ctx.k le_rfl).length := by
    have hTj := d.Tj_len_eq
    simp only [Mid, List.length_append, List.length_cons, List.length_reverse]; omega
  have ⟨hwp_r0, hwp_w0, hwp_a⟩ := d.Qw_head_not_adj_IL_except_zp d.hj1 hjk_lt hL2ne hMidne hL2ch hMidch
    (hL2l.trans d.Rj_last) hMidhead hMidlast hL2_noXr hMid_noXr hcov_j hcov_k hlen_eq hw₀T0
  -- Force `w^+ ~ z^+` via `I_L^*`!
  have hwp_R : L2.head hL2ne ∈ d.Rj := by rw [hRj_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hL2ne))
  have hwp_ne_zp : L2.head hL2ne ≠ d.zp := by
    intro h
    have hmem1 : d.zp ∈ L1 := by
      change d.Rj.head d.hRj_ne ∈ L1; rw [← hL1h]; exact List.head_mem hL1ne
    have ⟨_, hcons_nd, hdisj⟩ := List.nodup_append.mp (hRj_eq ▸ d.Rj_nodup)
    exact hdisj d.zp hmem1 (L2.head hL2ne) (List.mem_cons_of_mem _ (List.head_mem hL2ne)) h.symm
  have hwp_not_IL : L2.head hL2ne ∉ insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image (fun i : Fin ctx.k => d.a (i.1 + 1) (by omega))))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact ctx.r₀_not_mem_U (heq ▸ d.Rj_mem_U hwp_R)
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) (heq ▸ hw₀T0)
          (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwp_R))
      · rcases Finset.mem_insert.mp hm2 with heq | himg
        · exact hwp_ne_zp heq
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          by_cases hij : i.1 + 1 = d.j
          · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
            rw [heq, ← d.Lj_head] at hi
            exact d.Lj_disj_Rj (List.head_mem d.hLj_ne) (hi ▸ hwp_R)
          · have hwp_Tj : L2.head hL2ne ∈ d.T d.j d.hjk := by
              rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwp_R)
            exact d.T_disj (by omega) d.hjk hij (List.head_mem _) (hi ▸ hwp_Tj)
  have hwp_zp : ctx.G.Adj (L2.head hL2ne) d.zp := by
    by_contra hnadj
    refine not_avoid_indep_k3 ctx hIL_ind hIL_card hwp_not_IL (fun u hu => ?_)
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · intro h; exact hwp_r0 h.symm
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact hwp_w0
      · rcases Finset.mem_insert.mp hu2 with rfl | himg
        · exact hnadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega)
  -- Kill `w^+ ~ z^+` via `rng (j+1) k ++ w :: L1.reverse ++ L2 ++ [x_j, r₀, x_0] ++ rngToL 1 ++ [z] ++ T 0`!
  let P1 := d.rng (d.j + 1) ctx.k
  let P2 := d.rngToL 1
  let Q := P1 ++ w :: (L1.reverse ++ L2 ++ d.x d.j hjk_lt :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) ::
    (P2 ++ d.z :: d.T 0 (Nat.zero_le _)))
  have hP1ne : P1 ≠ [] := d.rng_ne (by omega) le_rfl
  have hP2ne : P2 ≠ [] := d.rngToL_H_ne d.hLj_ne
  have hL12 : (L1.reverse ++ L2).IsChain ctx.G.Adj :=
    chain_app (isChain_reverse_of hL1ch) hL2ch (List.reverse_ne_nil_iff.mpr hL1ne) hL2ne
      (by rw [List.getLast_reverse, hL1h]; exact hwp_zp.symm)
  have hEnd : (P2 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
    chain_app_cons (d.rngToL_H_chain d.hj1 d.hLj_ne d.Lj_chain d.Lj_head) (d.T_chain 0 (Nat.zero_le _))
      hP2ne (d.T_ne 0 (Nat.zero_le _)) (by rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z) d.a0_adj_z.symm
  have hMidQ : (L1.reverse ++ L2 ++ d.x d.j hjk_lt :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) ::
      (P2 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj := by
    refine chain_app_cons hL12 ?_ (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
      (List.cons_ne_nil _ _) ?_ ?_
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ hEnd⟩
      rw [List.head_append_of_ne_nil hP2ne, d.rngToL_H_head d.hj1 d.hLj_ne (fun _ => d.Lj_head)]
      exact d.adj_x_a 0 (by have := ctx.hk4; omega)
    · rw [List.getLast_append_of_ne_nil _ hL2ne, hL2l, d.Rj_last]; exact d.adj_b_x d.j hjk_lt
    · exact (d.r0_adj_x d.j hjk_lt).symm
  have hQch : Q.IsChain ctx.G.Adj :=
    chain_app_cons (d.rng_chain (by omega) le_rfl) hMidQ hP1ne
      (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _) _)
      (by rw [d.rng_last (by omega) le_rfl]; exact hbk_w)
      (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _),
          List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
  have hQlen : Q.length ≤ Fintype.card α := by
    have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
    simp only [hjk_lt, ↓reduceIte] at htot
    have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
        (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
      split_ifs with h1j
      · exact d.segSumLen_add_head (by omega) (by omega)
      · have hj1eq : d.j - 1 = 0 := by omega
        rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
    have hlen1 := d.rng_len (lo := d.j + 1) (hi := ctx.k) (by omega) le_rfl
    have hlen2 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
    simp only [Q, P1, P2, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2]
    split_ifs at h0j ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))))))
    · rw [hRj_eq] at hvR
      rcases List.mem_append.mp hvR with h1 | h2
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr h1))))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h3)))
    · by_cases hr0 : r = 0
      · subst hr0
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hvT)))))))
      · by_cases hltj : r < d.j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))))))
        · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) le_rfl hrk (by omega) hrk hvT)
    · by_cases hr0 : r = 0
      · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
        rw [hxeq]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      · by_cases hltj : r < d.j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))))))
        · by_cases hrj : r = d.j
          · have hxeq : d.x r hrk = d.x d.j hjk_lt := by unfold CaseAData.x; congr 1
            rw [hxeq]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) le_rfl hrk (by omega) hrk)
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- No interior vertex `w ∈ int(T_m)` (`1 ≤ m < k, m ≠ j`) is adjacent to `b_k` (works for BOTH `j < k` and `j = k`!). -/
lemma bk_not_adj_int_Tm (d : MinCaseAData ctx) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < ctx.k) (hmj : m ≠ d.j)
    {w : α} (hwT : w ∈ d.T m (by omega)) (hwa : w ≠ d.a m (by omega)) (hwb : w ≠ d.b m (by omega)) :
    ¬ ctx.G.Adj (d.b ctx.k le_rfl) w := by
  intro hbk_w
  obtain ⟨L1, L2, hL1ne, hL2ne, hTm_eq, hL1ch, hL2ch, hL1w, hwL2, hL1h, hL2l, hlenT, _, _, _, _⟩ :=
    list_split_int (d.T_ne m (by omega)) (d.T_nodup m (by omega)) (d.T_chain m (by omega)) hwT hwa hwb
  obtain ⟨w₀, hw₀T0, hw₀r0, hw₀zp, _, hw₀a, _, _, _⟩ :=
    d.universal_dual_MIS d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
  have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
    hw₀T0 hw₀r0 hw₀zp hw₀a
  let Mid := d.T ctx.k le_rfl ++ w :: L1.reverse
  have hMidne : Mid ≠ [] := List.append_ne_nil_of_left_ne_nil (d.T_ne ctx.k le_rfl) _
  have hMidch : Mid.IsChain ctx.G.Adj :=
    chain_app_cons (d.T_chain ctx.k le_rfl) (isChain_reverse_of hL1ch) (d.T_ne ctx.k le_rfl)
      (List.reverse_ne_nil_iff.mpr hL1ne) hbk_w (by rw [List.head_reverse]; exact hL1w.symm)
  have hMidhead : Mid.head hMidne = d.a ctx.k le_rfl := by
    rw [List.head_append_of_ne_nil (d.T_ne ctx.k le_rfl)]; rfl
  have hMidlast : Mid.getLast hMidne = d.a m (by omega) := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.reverse_ne_nil_iff.mpr hL1ne), List.getLast_reverse, hL1h]; rfl
  have hL2_noXr : ∀ u ∈ L2, u ∉ ctx.X_G ∧ u ≠ ctx.r₀ := fun u hu =>
    d.T_not_X_ne_r0 (i := m) (by omega) (by rw [hTm_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  have hMid_noXr : ∀ u ∈ Mid, u ∉ ctx.X_G ∧ u ≠ ctx.r₀ := fun u hu => by
    simp only [Mid, List.mem_append, List.mem_cons, List.mem_reverse] at hu
    rcases hu with hTk | rfl | hL1
    · exact d.T_not_X_ne_r0 le_rfl hTk
    · exact d.T_not_X_ne_r0 (i := m) (by omega) hwT
    · exact d.T_not_X_ne_r0 (i := m) (by omega) (by rw [hTm_eq]; exact List.mem_append_left _ hL1)
  have hcov_m : ∀ v ∈ d.T m (by omega), v ∈ L2 ∨ v ∈ Mid := fun v hv => by
    rw [hTm_eq] at hv
    simp only [Mid, List.mem_append, List.mem_cons, List.mem_reverse] at hv ⊢; tauto
  have hcov_k : ∀ v ∈ d.T ctx.k le_rfl, v ∈ Mid := fun v hv => List.mem_append_left _ hv
  have hlen_eq : L2.length + Mid.length = (d.T m (by omega)).length + (d.T ctx.k le_rfl).length := by
    simp only [Mid, List.length_append, List.length_cons, List.length_reverse]; omega
  have ⟨hwp_r0, hwp_w0, hwp_a⟩ := d.Qw_head_not_adj_IL_except_zp hm1 hmk hL2ne hMidne hL2ch hMidch
    hL2l hMidhead hMidlast hL2_noXr hMid_noXr hcov_m hcov_k hlen_eq hw₀T0
  have hwp_Tm : L2.head hL2ne ∈ d.T m (by omega) := by
    rw [hTm_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hL2ne))
  have hwp_ne_am : L2.head hL2ne ≠ d.a m (by omega) := by
    intro h
    have hmem1 : d.a m (by omega) ∈ L1 := by
      change (d.T m (by omega)).head _ ∈ L1; rw [← hL1h]; exact List.head_mem hL1ne
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp (hTm_eq ▸ d.T_nodup m (by omega))
    exact hdisj _ hmem1 (L2.head hL2ne) (List.mem_cons_of_mem _ (List.head_mem hL2ne)) h.symm
  have hwp_not_IL : L2.head hL2ne ∉ insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image (fun i : Fin ctx.k => d.a (i.1 + 1) (by omega))))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact (d.T_not_X_ne_r0 (by omega) hwp_Tm).2 heq
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · exact d.T_disj (Nat.zero_le _) (by omega) (by omega) (heq ▸ hw₀T0) hwp_Tm
      · rcases Finset.mem_insert.mp hm2 with heq | himg
        · exact d.T_disj d.hjk (by omega) hmj.symm
            (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))) (heq ▸ hwp_Tm)
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          by_cases him : i.1 + 1 = m
          · have heq : d.a (i.1 + 1) (by omega) = d.a m (by omega) := by unfold CaseAData.a CaseAData.T; congr 2
            rw [heq] at hi; exact hwp_ne_am hi.symm
          · exact d.T_disj (by omega) (by omega) him (List.head_mem _) (hi ▸ hwp_Tm)
  have hwp_zp : ctx.G.Adj (L2.head hL2ne) d.zp := by
    by_contra hnadj
    refine not_avoid_indep_k3 ctx hIL_ind hIL_card hwp_not_IL (fun u hu => ?_)
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · intro h; exact hwp_r0 h.symm
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact hwp_w0
      · rcases Finset.mem_insert.mp hu2 with rfl | himg
        · exact hnadj
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega)
  -- Kill `w^+ ~ z^+` in 3 cases: `m > j`, `m < j < k`, `m < j = k`!
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1; have hjk := d.hjk
  by_cases hgt : d.j < m
  · -- `j < m < k`: `rng (m+1) k ++ w :: L1.rev ++ x_{m-1} :: (RtoRng (m-1)).rev ++ L2 ++ [x_m, r₀, x_0] ++ rngToL 1 ++ z :: T 0`
    let P1 := d.rng (m + 1) ctx.k
    let P2 := (d.RtoRng (m - 1)).reverse
    let P3 := d.rngToL 1
    let Q := P1 ++ w :: (L1.reverse ++ d.x (m - 1) (by omega) :: (P2 ++ L2 ++
      d.x m hmk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _))))
    have hP1ne : P1 ≠ [] := d.rng_ne (by omega) le_rfl
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne d.hRj_ne)
    have hP3ne : P3 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have hEnd : (P3 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
      chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) (d.T_chain 0 (Nat.zero_le _))
        hP3ne (d.T_ne 0 (Nat.zero_le _)) (by rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z) d.a0_adj_z.symm
    have hP2L2 : (P2 ++ L2).IsChain ctx.G.Adj :=
      chain_app (isChain_reverse_of (d.HtoRng_chain (by omega) (by omega) d.hRj_ne d.Rj_chain d.Rj_last))
        hL2ch hP2ne hL2ne (by rw [List.getLast_reverse, d.HtoRng_head d.hRj_ne]; exact hwp_zp.symm)
    have hMid2 : (P2 ++ L2 ++ d.x m hmk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) ::
        (P3 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj := by
      refine chain_app_cons hP2L2 ?_ (List.append_ne_nil_of_left_ne_nil hP2ne _) (List.cons_ne_nil _ _) ?_ ?_
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ hEnd⟩
        rw [List.head_append_of_ne_nil hP3ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]
        exact d.adj_x_a 0 (by have := ctx.hk4; omega)
      · rw [List.getLast_append_of_ne_nil _ hL2ne, hL2l]; exact d.adj_b_x m hmk
      · exact (d.r0_adj_x m hmk).symm
    have hMid1 : (L1.reverse ++ d.x (m - 1) (by omega) :: (P2 ++ L2 ++
        d.x m hmk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _)))).IsChain ctx.G.Adj := by
      refine chain_app_cons (isChain_reverse_of hL1ch) hMid2 (List.reverse_ne_nil_iff.mpr hL1ne)
        (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _) _) ?_ ?_
      · rw [List.getLast_reverse, hL1h]
        have hxa := d.adj_x_a (m - 1) (by omega)
        have heq : d.a (m - 1 + 1) (by omega) = d.a m (by omega) := by unfold CaseAData.a CaseAData.T; congr 2; omega
        rw [heq] at hxa; exact hxa.symm
      · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _),
          List.head_append_of_ne_nil hP2ne, List.head_reverse,
          d.HtoRng_last (by omega) (by omega) d.hRj_ne (fun _ => d.Rj_last)]
        exact (d.adj_b_x (m - 1) (by omega)).symm
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons (d.rng_chain (by omega) le_rfl) hMid1 hP1ne
        (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
        (by rw [d.rng_last (by omega) le_rfl]; exact hbk_w)
        (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hjlt : d.j < ctx.k := by omega
      simp only [hjlt, ↓reduceIte] at htot
      have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
          (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
        split_ifs with h1j
        · exact d.segSumLen_add_head (by omega) (by omega)
        · have hj1eq : d.j - 1 = 0 := by omega
          rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
      have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
          (if d.j < m - 1 then segSumLen d.Ts (d.j + 1) (m - 1) else 0) +
          (d.T m (by omega)).length + segSumLen d.Ts (m + 1) ctx.k := by
        have hsp2 := d.segSumLen_add_head (lo := m) (hi := ctx.k) hmk le_rfl
        split_ifs with hltm
        · have hsp1 := segSumLen_split (Ts := d.Ts) (lo := d.j + 1) (m := m - 1) (hi := ctx.k)
            (by omega) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : m - 1 + 1 = m := by omega
          rw [hstep] at hsp1; omega
        · have heq : d.j + 1 = m := by omega
          rw [heq]; omega
      have hlen1 := d.rng_len (lo := m + 1) (hi := ctx.k) (by omega) le_rfl
      have hlen2 := d.HtoRng_len (HR := d.Rj) (hi := m - 1) (by omega) (by omega)
      have hlen3 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3]
      split_ifs at h0j hjk_sp ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))))))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR hvR)))))))
      · by_cases hr0 : r = 0
        · subst hr0
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hvT)))))))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))))))))
          · by_cases hltm : r < m
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) (by omega) (by omega) hvT)))))))
            · by_cases hrm : r = m
              · subst hrm; rw [hTm_eq] at hvT
                rcases List.mem_append.mp hvT with h1 | h2
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr h1)))
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact List.mem_append_right _ List.mem_cons_self
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (List.mem_append_right _ h3)))))
              · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) le_rfl hrk (by omega) hrk hvT)
      · by_cases hr0 : r = 0
        · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))))))))
          · by_cases hrm1 : r = m - 1
            · have hxeq : d.x r hrk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
            · by_cases hltm1 : r < m - 1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hltm1 (by omega))))))))
              · by_cases hrm : r = m
                · have hxeq : d.x r hrk = d.x m hmk := by unfold CaseAData.x; congr 1
                  rw [hxeq]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ List.mem_cons_self))))
                · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) le_rfl hrk (by omega) hrk)
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · have hmltj : m < d.j := by omega
    by_cases hjk_lt : d.j < ctx.k
    · -- `1 ≤ m < j < k`:
      -- `rng (j+1) k ++ w :: L1.rev ++ x_{m-1} :: (rng 0 (m-1)).rev ++ z :: (rngToL (m+1)).rev ++ [x_m, r₀, x_j] ++ Rj.rev ++ L2`
      let P1 := d.rng (d.j + 1) ctx.k
      let P2 := (d.rng 0 (m - 1)).reverse
      let P3 := (d.rngToL (m + 1)).reverse
      let Q := P1 ++ w :: (L1.reverse ++ d.x (m - 1) (by omega) :: (P2 ++ d.z :: (P3 ++
        d.x m hmk :: ctx.r₀ :: d.x d.j hjk_lt :: (d.Rj.reverse ++ L2))))
      have hP1ne : P1 ≠ [] := d.rng_ne (by omega) le_rfl
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
      have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToL_H_ne d.hLj_ne)
      have hRL2 : (d.Rj.reverse ++ L2).IsChain ctx.G.Adj :=
        chain_app (isChain_reverse_of d.Rj_chain) hL2ch (List.reverse_ne_nil_iff.mpr d.hRj_ne) hL2ne
          (by rw [List.getLast_reverse]; exact hwp_zp.symm)
      have h34 : (P3 ++ d.x m hmk :: ctx.r₀ :: d.x d.j hjk_lt :: (d.Rj.reverse ++ L2)).IsChain ctx.G.Adj := by
        refine chain_app_cons (isChain_reverse_of (d.rngToL_H_chain (by omega) d.hLj_ne d.Lj_chain d.Lj_head)) ?_
          hP3ne (List.cons_ne_nil _ _) ?_ ?_
        · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x d.j hjk_lt,
            isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hRj_ne) _) ?_ hRL2⟩
          rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr d.hRj_ne), List.head_reverse, d.Rj_last]
          exact (d.adj_b_x d.j hjk_lt).symm
        · rw [List.getLast_reverse, d.rngToL_H_head (by omega) d.hLj_ne (fun _ => d.Lj_head)]
          exact (d.adj_x_a m hmk).symm
        · exact (d.r0_adj_x m hmk).symm
      have h234 : (P2 ++ d.z :: (P3 ++ d.x m hmk :: ctx.r₀ :: d.x d.j hjk_lt :: (d.Rj.reverse ++ L2))).IsChain ctx.G.Adj :=
        chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) h34 hP2ne
          (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
          (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z.symm)
      have h1234 : (L1.reverse ++ d.x (m - 1) (by omega) :: (P2 ++ d.z :: (P3 ++
          d.x m hmk :: ctx.r₀ :: d.x d.j hjk_lt :: (d.Rj.reverse ++ L2)))).IsChain ctx.G.Adj := by
        refine chain_app_cons (isChain_reverse_of hL1ch) h234 (List.reverse_ne_nil_iff.mpr hL1ne)
          (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
        · rw [List.getLast_reverse, hL1h]
          have hxa := d.adj_x_a (m - 1) (by omega)
          have heq : d.a (m - 1 + 1) (by omega) = d.a m (by omega) := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [heq] at hxa; exact hxa.symm
        · rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
          exact (d.adj_b_x (m - 1) (by omega)).symm
      have hQch : Q.IsChain ctx.G.Adj :=
        chain_app_cons (d.rng_chain (by omega) le_rfl) h1234 hP1ne
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
          (by rw [d.rng_last (by omega) le_rfl]; exact hbk_w)
          (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
      have hQlen : Q.length ≤ Fintype.card α := by
        simp only [hjk_lt, ↓reduceIte] at htot
        have h0j : segSumLen d.Ts 0 (d.j - 1) = segSumLen d.Ts 0 (m - 1) + (d.T m (by omega)).length +
            (if m + 1 < d.j then segSumLen d.Ts (m + 1) (d.j - 1) else 0) := by
          have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m - 1) (hi := m) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : m - 1 + 1 = m := by omega
          rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)] at hsp1
          split_ifs with hlt
          · have hsp2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m) (hi := d.j - 1) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
            rw [hsp2, hsp1]; rfl
          · have heq : d.j - 1 = m := by omega
            rw [heq, hsp1]; rfl
        have hlen1 := d.rng_len (lo := d.j + 1) (hi := ctx.k) (by omega) le_rfl
        have hlen2 := d.rng_len (lo := 0) (hi := m - 1) (Nat.zero_le _) (by omega)
        have hlen3 := d.rngToL_H_len (lo := m + 1) (HL := d.Lj) (by omega)
        simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3]
        split_ifs at h0j ⊢ <;> omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_HL hvL))))))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr hvR)))))))))))
        · by_cases hltm : r < m
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT))))))
          · by_cases hrm : r = m
            · subst hrm; rw [hTm_eq] at hvT
              rcases List.mem_append.mp hvT with h1 | h2
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr h1)))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h3))))))))))
            · by_cases hltj : r < d.j
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_T (by omega) hltj hvT))))))))
              · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) le_rfl hrk (by omega) hrk hvT)
        · by_cases hrm1 : r = m - 1
          · have hxeq : d.x r hrk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · by_cases hltm1 : r < m - 1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltm1))))))
            · by_cases hrm : r = m
              · have hxeq : d.x r hrk = d.x m hmk := by unfold CaseAData.x; congr 1
                rw [hxeq]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
              · by_cases hltj : r < d.j
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_x (by omega) hltj))))))))
                · by_cases hrj : r = d.j
                  · have hxeq : d.x r hrk = d.x d.j hjk_lt := by unfold CaseAData.x; congr 1
                    rw [hxeq]
                    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self))))))))
                  · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) le_rfl hrk (by omega) hrk)
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
    · -- `1 ≤ m < j = k`:
      -- `L2.rev ++ Rj ++ w :: L1.rev ++ x_{m-1} :: (rng 0 (m-1)).rev ++ z :: (rngToL (m+1)).rev ++ [x_m, r₀]`
      have hjk_eq : d.j = ctx.k := by omega
      let P1 := (d.rng 0 (m - 1)).reverse
      let P2 := (d.rngToL (m + 1)).reverse
      let Q := L2.reverse ++ d.Rj ++ w :: (L1.reverse ++ d.x (m - 1) (by omega) :: (P1 ++ d.z :: (P2 ++ [d.x m hmk, ctx.r₀])))
      have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToL_H_ne d.hLj_ne)
      have hL2R : (L2.reverse ++ d.Rj).IsChain ctx.G.Adj :=
        chain_app (isChain_reverse_of hL2ch) d.Rj_chain (List.reverse_ne_nil_iff.mpr hL2ne) d.hRj_ne
          (by rw [List.getLast_reverse]; exact hwp_zp)
      have hEnd : (P2 ++ [d.x m hmk, ctx.r₀]).IsChain ctx.G.Adj :=
        chain_app (isChain_reverse_of (d.rngToL_H_chain (by omega) d.hLj_ne d.Lj_chain d.Lj_head))
          (List.isChain_cons_cons.mpr ⟨(d.r0_adj_x m hmk).symm, List.isChain_singleton _⟩)
          hP2ne (List.cons_ne_nil _ _)
          (by rw [List.getLast_reverse, d.rngToL_H_head (by omega) d.hLj_ne (fun _ => d.Lj_head), List.head_cons]; exact (d.adj_x_a m hmk).symm)
      have h12 : (P1 ++ d.z :: (P2 ++ [d.x m hmk, ctx.r₀])).IsChain ctx.G.Adj :=
        chain_app_cons (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega))) hEnd hP1ne
          (List.append_ne_nil_of_left_ne_nil hP2ne _)
          (by rw [List.getLast_reverse, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z)
          (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z.symm)
      have hMid : (L1.reverse ++ d.x (m - 1) (by omega) :: (P1 ++ d.z :: (P2 ++ [d.x m hmk, ctx.r₀]))).IsChain ctx.G.Adj := by
        refine chain_app_cons (isChain_reverse_of hL1ch) h12 (List.reverse_ne_nil_iff.mpr hL1ne)
          (List.append_ne_nil_of_left_ne_nil hP1ne _) ?_ ?_
        · rw [List.getLast_reverse, hL1h]
          have hxa := d.adj_x_a (m - 1) (by omega)
          have heq : d.a (m - 1 + 1) (by omega) = d.a m (by omega) := by unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [heq] at hxa; exact hxa.symm
        · rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]
          exact (d.adj_b_x (m - 1) (by omega)).symm
      have hQch : Q.IsChain ctx.G.Adj := by
        refine chain_app_cons hL2R hMid (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL2ne) _)
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _) ?_ ?_
        · rw [List.getLast_append_of_ne_nil _ d.hRj_ne, d.Rj_last]
          have hbeq : d.b d.j d.hjk = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2
          rw [hbeq]; exact hbk_w
        · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm
      have hQlen : Q.length ≤ Fintype.card α := by
        simp only [hjk_lt, ↓reduceIte] at htot
        have h0j : segSumLen d.Ts 0 (d.j - 1) = segSumLen d.Ts 0 (m - 1) + (d.T m (by omega)).length +
            (if m + 1 < d.j then segSumLen d.Ts (m + 1) (d.j - 1) else 0) := by
          have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m - 1) (hi := m) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
          have hstep : m - 1 + 1 = m := by omega
          rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)] at hsp1
          split_ifs with hlt
          · have hsp2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := m) (hi := d.j - 1) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
            rw [hsp2, hsp1]; rfl
          · have heq : d.j - 1 = m := by omega
            rw [heq, hsp1]; rfl
        have hlen1 := d.rng_len (lo := 0) (hi := m - 1) (Nat.zero_le _) (by omega)
        have hlen2 := d.rngToL_H_len (lo := m + 1) (HL := d.Lj) (by omega)
        simp only [Q, P1, P2, List.length_append, List.length_cons, List.length_reverse, List.length_nil, hlen1, hlen2]
        split_ifs at h0j ⊢ <;> omega
      have hQcov : ∀ v, v ∈ Q := by
        intro v
        rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_HL hvL))))))))
        · exact List.mem_append_left _ (List.mem_append_right _ hvR)
        · by_cases hltm : r < m
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT))))))
          · by_cases hrm : r = m
            · subst hrm; rw [hTm_eq] at hvT
              rcases List.mem_append.mp hvT with h1 | h2
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr h1)))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr h3))
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_T (by omega) (by omega) hvT))))))))
        · by_cases hrm1 : r = m - 1
          · have hxeq : d.x r hrk = d.x (m - 1) (by omega) := by unfold CaseAData.x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          · by_cases hltm1 : r < m - 1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltm1))))))
            · by_cases hrm : r = m
              · have hxeq : d.x r hrk = d.x m hmk := by unfold CaseAData.x; congr 1
                rw [hxeq]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mpr (d.mem_rngToL_H_of_x (by omega) (by omega)))))))))
      exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **`T_k` / `R_k` Tail Isolation**: Every neighbor `w` of `b_k` outside `S^*` lies in `T_k` (if `j < k`)
or in `R_k` (if `j = k`)! -/
lemma bk_isolated (d : MinCaseAData ctx) {w : α} (hadj : ctx.G.Adj (d.b ctx.k le_rfl) w) :
    w ∈ d.Sstar ∨ (d.j < ctx.k ∧ w ∈ d.T ctx.k le_rfl) ∨ (d.j = ctx.k ∧ w ∈ d.Rj) := by
  have hbk_not_T0 : ∀ v ∈ d.T 0 (Nat.zero_le _), ¬ ctx.G.Adj (d.b ctx.k le_rfl) v := by
    intro v hv h
    by_cases hvb : v = d.b 0 (Nat.zero_le _)
    · subst hvb
      exact (ctx.I_R_not_adj d.hP).2 ctx.k (by rw [d.Ts_len]; omega) 0 (by rw [d.Ts_len]; omega) h
    · have hvA := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hv hvb
      exact (ctx.front_nonlast_not_adj_last_pos d.hP hvA (by have := ctx.hk4; omega) le_rfl).1 h.symm
  have hbk_not_Lj : ∀ v ∈ d.Lj, ¬ ctx.G.Adj (d.b ctx.k le_rfl) v := by
    intro v hv h
    by_cases hvaj : v = d.a d.j d.hjk
    · subst hvaj
      by_cases hjk_lt : d.j < ctx.k
      · exact d.Q_ap_bk_gen d.hj1 hjk_lt (d.T_ne d.j d.hjk) (d.T_nodup d.j d.hjk) (d.T_chain d.j d.hjk)
          (fun _ => Iff.rfl) rfl (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl)
          (fun _ => Iff.rfl) h.symm
      · have hjk_eq : d.j = ctx.k := by have := d.hjk; omega
        have hq := d.Q_pjq_gen d.hj1 le_rfl le_rfl d.hjk
          (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
          (fun hlt => by omega) (fun hlt => by omega)
          d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) rfl (fun hlt => by omega)
          (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
          (fun hlt => by omega) (fun hlt => by omega)
        simp only [lt_self_iff_false, ↓reduceIte, d.Rj_last] at hq
        have hbeq : d.b d.j d.hjk = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2
        rw [hbeq] at hq; exact hq h.symm
    · have ⟨hPz, hsp_z, _⟩ := d.P_rewire_z_spec
      have h0z : (splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
          d.Lj.reverse := by simp only [hsp_z]; exact d.Ts_rewire_z_get_zero
      have hvA : v ∈ ctx.segHamHeads d.Lj.reverse (d.Lj.reverse.getLast (List.reverse_ne_nil_iff.mpr d.hLj_ne)) := by
        refine mem_segHamHeads_of_clique ctx (List.reverse_ne_nil_iff.mpr d.hLj_ne)
          (by simpa only [List.toFinset_reverse] using d.Lj_clique) (List.mem_reverse.mpr hv) ?_
        rw [List.getLast_reverse, d.Lj_head]; exact hvaj
      have hvA' : v ∈ ctx.segHamHeads
          ((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega))
          (((splitByX ctx.X_G d.P_rewire_z)[0]'(by rw [ctx.splitByX_length_eq hPz]; omega)).getLast
            (ctx.splitByX_seg_ne_nil hPz _ (List.getElem_mem _))) := by
        simp only [h0z]; exact hvA
      have hno := (ctx.front_nonlast_not_adj_last_pos hPz hvA' (by have := ctx.hk4; omega) le_rfl).1
      by_cases hjk_lt : d.j < ctx.k
      · have hkz : (splitByX ctx.X_G d.P_rewire_z)[ctx.k]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            d.T ctx.k le_rfl := by simp only [hsp_z]; exact d.Ts_rewire_z_get_gt hjk_lt le_rfl
        simp only [hkz] at hno; exact hno h.symm
      · have hjk_eq : d.j = ctx.k := by have := d.hjk; omega
        have hkz : (splitByX ctx.X_G d.P_rewire_z)[ctx.k]'(by rw [ctx.splitByX_length_eq hPz]; omega) =
            (d.T 0 (Nat.zero_le _)).reverse ++ d.z :: d.Rj := by
          simp only [hsp_z, ← hjk_eq]; exact d.Ts_rewire_z_get_j
        simp only [hkz, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons d.hRj_ne, d.Rj_last] at hno
        have hbeq : d.b d.j d.hjk = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2
        rw [hbeq] at hno; exact hno h.symm
  rcases d.mem_univ_decomp w with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
  · exact (d.not_adj_r0_T le_rfl (List.getLast_mem _) hadj.symm).elim
  · exact Or.inl (Finset.mem_insert_self _ _)
  · exact (hbk_not_Lj w hvL hadj).elim
  · by_cases hjk_lt : d.j < ctx.k
    · by_cases hwzp : w = d.zp
      · subst hwzp
        exact (d.IL_plus_not_adj_Tk_end hjk_lt d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
          (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl) hadj.symm).elim
      · by_cases hwbj : w = d.b d.j d.hjk
        · subst hwbj
          exact ((ctx.I_R_not_adj d.hP).2 ctx.k (by rw [d.Ts_len]; omega) d.j (by rw [d.Ts_len]; have := d.hjk; omega) hadj).elim
        · exact (d.bk_not_adj_int_Rj hjk_lt hvR hwzp hwbj hadj).elim
    · exact Or.inr (Or.inr ⟨by have := d.hjk; omega, hvR⟩)
  · by_cases hm0 : m = 0
    · subst hm0; exact (hbk_not_T0 w hvT hadj).elim
    · by_cases hmkeq : m = ctx.k
      · subst hmkeq; exact Or.inr (Or.inl ⟨by have := d.hjk; omega, hvT⟩)
      · have hmltk : m < ctx.k := by omega
        by_cases hwa : w = d.a m hmk
        · subst hwa
          exact (d.Q_ap_bk_gen (by omega) hmltk (d.T_ne m hmk) (d.T_nodup m hmk) (d.T_chain m hmk)
            (fun _ => Iff.rfl) rfl (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl)
            (fun _ => Iff.rfl) hadj.symm).elim
        · by_cases hwb : w = d.b m hmk
          · subst hwb
            exact ((ctx.I_R_not_adj d.hP).2 ctx.k (by rw [d.Ts_len]; omega) m (by rw [d.Ts_len]; omega) hadj).elim
          · exact (d.bk_not_adj_int_Tm (by omega) hmltk hmj hvT hwa hwb hadj).elim
  · exact Or.inl (Finset.mem_insert_of_mem (d.x_mem_X m hmk))

/-- Helper: when `j < k` and `2 ≤ |T_k|`, every `u ∈ T_k \ {a_k}` can be placed at the tail of `T_k`
by `d.withTk` keeping `a_k` at the head of `T_k` (and preserving `T_0..T_{k-1}, L_j, z, R_j, xs`). -/
lemma exists_withTk_tail_keeping_head (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {u : α} (hu : u ∈ d.T ctx.k le_rfl) (huak : u ≠ d.a ctx.k le_rfl) :
    ∃ (Hk : List α) (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
      (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl)
      (hHkh : Hk.head hHkne = d.a ctx.k le_rfl)
      (_hHkl : Hk.getLast hHkne = u)
      (_hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne)),
      True := by
  have hcl : ∀ x ∈ (d.T ctx.k le_rfl).toFinset, ∀ y ∈ (d.T ctx.k le_rfl).toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Tk_clique hjk_lt hx hy hxy
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl⟩ := clique_chain_between_bj hcl
    (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr hu) huak.symm
  have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne) := by
    rw [hHkh]
    have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
    have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
      unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
    rwa [heq] at hxa
  exact ⟨Hk, hHkne, hHknd, hHkch, fun v => by rw [hHkmem v, List.mem_toFinset], hHkh, hHkl, hHx, trivial⟩

/-- **Step 3 Bound for `T_k \ {a_k}` (`j < k`)**: If `2 ≤ |T_k|`, every neighbor `w` of `T_k \ {a_k}`
outside `T_k \ {a_k}` lies in `insert a_k S^*`. -/
lemma Tk_erase_ak_nhbd_subset (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {u w : α} (hu : u ∈ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl))
    (huw : ctx.G.Adj u w) (hw : w ∉ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl)) :
    w ∈ insert (d.a ctx.k le_rfl) d.Sstar := by
  have ⟨huak, huT⟩ := Finset.mem_erase.mp hu
  have huTk : u ∈ d.T ctx.k le_rfl := List.mem_toFinset.mp huT
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, _, hHkl, hHx, _⟩ :=
    d.exists_withTk_tail_keeping_head hjk_lt huTk huak
  let d' := d.withTk hjk_lt hHkne hHknd hHkch hHkmem hHx
  have hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHkne hHknd hHkch hHkmem
    (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
  have hTk' : d'.T ctx.k le_rfl = Hk := by
    change (splitByX ctx.X_G (interleave (d.Ts.set ctx.k Hk) d.xs))[ctx.k]'_ = Hk
    simp only [hre.2.1, List.getElem_set_self]
  have hbk' : d'.b ctx.k le_rfl = u := by
    change (d'.T ctx.k le_rfl).getLast _ = u; simp only [hTk', hHkl]
  rcases d'.bk_isolated (hbk'.symm ▸ huw) with hwS | ⟨_, hwTk'⟩ | ⟨heq, _⟩
  · exact Finset.mem_insert_of_mem hwS
  · have hwTk : w ∈ d.T ctx.k le_rfl := (hHkmem w).mp (hTk' ▸ hwTk')
    by_cases hwak : w = d.a ctx.k le_rfl
    · exact hwak ▸ Finset.mem_insert_self _ _
    · exact (hw (Finset.mem_erase.mpr ⟨hwak, List.mem_toFinset.mpr hwTk⟩)).elim
  · change d.j = ctx.k at heq; omega

/-- **Step 3 Connectivity Bound (`j < k`)**: No two distinct vertices `s₁, s₂ ∈ insert z (X_G \ {x_{k-1}})`
can BOTH be non-adjacent to `d'.b ctx.k` across every `withTk` reordering `d'` of `d`! -/
lemma Ak_cannot_miss_two (d : MinCaseAData ctx) (hjk_lt : d.j < ctx.k)
    {s₁ s₂ : α} (hs₁ : s₁ ∈ insert d.z (ctx.X_G.erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega))))
    (hs₂ : s₂ ∈ insert d.z (ctx.X_G.erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega))))
    (hne : s₁ ≠ s₂)
    (hmiss : ∀ (Hk : List α) (hHkne : Hk ≠ []) (_hHknd : Hk.Nodup) (_hHkch : Hk.IsChain ctx.G.Adj)
      (_hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl)
      (_hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne)),
      ¬ ctx.G.Adj (Hk.getLast hHkne) s₁ ∧ ¬ ctx.G.Adj (Hk.getLast hHkne) s₂) :
    False := by
  classical
  have hs_sub : ∀ s ∈ insert d.z (ctx.X_G.erase (d.x (ctx.k - 1) (by have := ctx.hk4; omega))),
      s = d.z ∨ (s ∈ ctx.X_G ∧ s ≠ d.x (ctx.k - 1) (by have := ctx.hk4; omega)) := by
    intro s hs; rcases Finset.mem_insert.mp hs with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr ⟨Finset.mem_of_mem_erase h', (Finset.mem_erase.mp h').1⟩
  rcases d.T_dich le_rfl with ⟨hTkU, hTk2⟩ | ⟨y, hy, hTky⟩
  · -- `2 ≤ |T_k|`, `T_k ⊆ U`
    have hcl : ∀ x ∈ (d.T ctx.k le_rfl).toFinset, ∀ y ∈ (d.T ctx.k le_rfl).toFinset, x ≠ y → ctx.G.Adj x y :=
      fun x hx y hy hxy => d.Tk_clique hjk_lt hx hy hxy
    have hmiss_erase : ∀ u ∈ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl),
        ¬ ctx.G.Adj u s₁ ∧ ¬ ctx.G.Adj u s₂ := by
      intro u hu
      have ⟨huak, huT⟩ := Finset.mem_erase.mp hu
      obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, _, hHkl, hHx, _⟩ :=
        d.exists_withTk_tail_keeping_head hjk_lt (List.mem_toFinset.mp huT) huak
      simpa only [hHkl] using hmiss Hk hHkne hHknd hHkch hHkmem hHx
    by_cases hex_x : ∃ v ∈ (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl),
        ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) v
    · -- `A_k := T_k`! Every `u ∈ T_k` is rotatable to tail, `N(T_k) ⊆ S^* \ {s₁, s₂}` (card ≤ k - 1)!
      obtain ⟨v₀, hv₀e, hv₀x⟩ := hex_x
      have ⟨hv₀ak, hv₀T⟩ := Finset.mem_erase.mp hv₀e
      have hmiss_ak : ¬ ctx.G.Adj (d.a ctx.k le_rfl) s₁ ∧ ¬ ctx.G.Adj (d.a ctx.k le_rfl) s₂ := by
        obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl⟩ := clique_chain_between_bj hcl
          hv₀T (List.mem_toFinset.mpr (List.head_mem _)) hv₀ak
        have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne) := by
          rw [hHkh]; exact hv₀x
        simpa only [hHkl, CaseAData.a] using hmiss Hk hHkne hHknd hHkch (fun v => by rw [hHkmem v, List.mem_toFinset]) hHx
      let A := (d.T ctx.k le_rfl).toFinset
      have hAne : A.Nonempty := ⟨d.b ctx.k le_rfl, List.mem_toFinset.mpr (List.getLast_mem _)⟩
      have hAU : A ⊆ ctx.U := fun u hu => hTkU u (List.mem_toFinset.mp hu)
      have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
      have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
          (d.Sstar.erase s₁).erase s₂ := by
        intro w hw
        obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
        have hws1 : w ≠ s₁ := fun h => by
          subst h
          by_cases huak : u = d.a ctx.k le_rfl
          · exact hmiss_ak.1 (huak ▸ huw)
          · exact (hmiss_erase u (Finset.mem_erase.mpr ⟨huak, huA⟩)).1 huw
        have hws2 : w ≠ s₂ := fun h => by
          subst h
          by_cases huak : u = d.a ctx.k le_rfl
          · exact hmiss_ak.2 (huak ▸ huw)
          · exact (hmiss_erase u (Finset.mem_erase.mpr ⟨huak, huA⟩)).2 huw
        have hwS : w ∈ d.Sstar := by
          by_cases huak : u = d.a ctx.k le_rfl
          · subst huak
            obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl⟩ := clique_chain_between_bj hcl
              hv₀T (List.mem_toFinset.mpr (List.head_mem _)) hv₀ak
            have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne) := by rw [hHkh]; exact hv₀x
            let d' := d.withTk hjk_lt hHkne hHknd hHkch (fun v => by rw [hHkmem v, List.mem_toFinset]) hHx
            have hre := ctx.reorder_seg_adj d.hP (i := ctx.k) le_rfl hHkne hHknd hHkch
              (fun v => by rw [hHkmem v, List.mem_toFinset]; rfl) (fun _ => hHx) (fun h => (Nat.lt_irrefl _ h).elim)
            have hTk' : d'.T ctx.k le_rfl = Hk := by
              change (splitByX ctx.X_G (interleave (d.Ts.set ctx.k Hk) d.xs))[ctx.k]'_ = Hk
              simp only [hre.2.1, List.getElem_set_self]
            have hbk' : d'.b ctx.k le_rfl = d.a ctx.k le_rfl := by
              change (d'.T ctx.k le_rfl).getLast _ = _; simp only [hTk', hHkl]; rfl
            rcases d'.bk_isolated (hbk'.symm ▸ huw) with hwS | ⟨_, hwTk'⟩ | ⟨heq, _⟩
            · exact hwS
            · exact (hwA (List.mem_toFinset.mpr ((hHkmem w).mp (hTk' ▸ hwTk') |> List.mem_toFinset.mp))).elim
            · change d.j = ctx.k at heq; omega
          · have hmem := d.Tk_erase_ak_nhbd_subset hjk_lt (Finset.mem_erase.mpr ⟨huak, huA⟩) huw
              (fun h => hwA (Finset.mem_of_mem_erase h))
            rcases Finset.mem_insert.mp hmem with rfl | hwS
            · exact (hwA (List.mem_toFinset.mpr (List.head_mem _))).elim
            · exact hwS
        exact Finset.mem_erase.mpr ⟨hws2, Finset.mem_erase.mpr ⟨hws1, hwS⟩⟩
      have hs1S : s₁ ∈ d.Sstar := by
        rcases hs_sub s₁ hs₁ with rfl | ⟨hx, _⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hx
      have hs2S : s₂ ∈ d.Sstar.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, by
        rcases hs_sub s₂ hs₂ with rfl | ⟨hx, _⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hx⟩
      have hScard : d.Sstar.card = ctx.k + 1 := by
        rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
      have hcard := (hge.trans (Finset.card_le_card hsub))
      rw [Finset.card_erase_of_mem hs2S, Finset.card_erase_of_mem hs1S, hScard] at hcard
      omega
    · -- `A_k := T_k \ {a_k}`! Misses `x_{k-1}`, `s₁`, `s₂`, so `N(A_k) ⊆ insert a_k (S^* \ {x_{k-1}, s₁, s₂})` (card ≤ k - 1)!
      push Not at hex_x
      let A := (d.T ctx.k le_rfl).toFinset.erase (d.a ctx.k le_rfl)
      have hAne : A.Nonempty := ⟨d.b ctx.k le_rfl, Finset.mem_erase.mpr
        ⟨(head_ne_getLast_of_nodup_len2 (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) hTk2).symm,
          List.mem_toFinset.mpr (List.getLast_mem _)⟩⟩
      have hAU : A ⊆ ctx.U := fun u hu => hTkU u (List.mem_toFinset.mp (Finset.mem_of_mem_erase hu))
      have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
      let xkm1 := d.x (ctx.k - 1) (by have := ctx.hk4; omega)
      have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
          insert (d.a ctx.k le_rfl) (((d.Sstar.erase xkm1).erase s₁).erase s₂) := by
        intro w hw
        obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
        have hmem := d.Tk_erase_ak_nhbd_subset hjk_lt huA huw hwA
        rcases Finset.mem_insert.mp hmem with rfl | hwS
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hwS⟩⟩⟩)
          · intro h; subst h; exact (hmiss_erase u huA).2 huw
          · intro h; subst h; exact (hmiss_erase u huA).1 huw
          · intro h; subst h; exact hex_x u huA huw.symm
      have hxkm1_S : xkm1 ∈ d.Sstar := Finset.mem_insert_of_mem (d.x_mem_X _ _)
      have hs1_S : s₁ ∈ d.Sstar.erase xkm1 := Finset.mem_erase.mpr
        ⟨by rcases hs_sub s₁ hs₁ with rfl | ⟨_, hne'⟩
            · intro h; exact (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X _ _)
            · exact hne',
         by rcases hs_sub s₁ hs₁ with rfl | ⟨hx, _⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hx⟩
      have hs2_S : s₂ ∈ (d.Sstar.erase xkm1).erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr
        ⟨by rcases hs_sub s₂ hs₂ with rfl | ⟨_, hne'⟩
            · intro h; exact (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X _ _)
            · exact hne',
         by rcases hs_sub s₂ hs₂ with rfl | ⟨hx, _⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hx⟩⟩
      have hScard : d.Sstar.card = ctx.k + 1 := by
        rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
      have hcard := (hge.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem hs2_S, Finset.card_erase_of_mem hs1_S,
        Finset.card_erase_of_mem hxkm1_S, hScard] at hcard
      have := ctx.hk4; omega
  · -- `T_k = [y]` with `y ∈ Y^* \ {r₀}`: `y` touches ALL of `X_G`, yet at least one of `s₁, s₂` is in `X_G`!
    have hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) ((d.T ctx.k le_rfl).head (d.T_ne ctx.k le_rfl)) := by
      have hxa := d.adj_x_a (ctx.k - 1) (by have := ctx.hk4; omega)
      have heq : d.a (ctx.k - 1 + 1) (by have := ctx.hk4; omega) = d.a ctx.k le_rfl := by
        unfold CaseAData.a CaseAData.T; congr 2; have := ctx.hk4; omega
      rwa [heq] at hxa
    have ⟨hm1, hm2⟩ := hmiss (d.T ctx.k le_rfl) (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl)
      (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl) hHx
    have hlast_y : (d.T ctx.k le_rfl).getLast (d.T_ne ctx.k le_rfl) = y := by simp [hTky]
    rw [hlast_y] at hm1 hm2
    rcases hs_sub s₁ hs₁ with rfl | ⟨hx1, _⟩
    · rcases hs_sub s₂ hs₂ with rfl | ⟨hx2, _⟩
      · exact hne rfl
      · exact hm2 (ctx.Ystar_adj_all_X (Finset.mem_of_mem_erase hy) hx2)
    · exact hm1 (ctx.Ystar_adj_all_X (Finset.mem_of_mem_erase hy) hx1)

/-- **Step 3 Connectivity Bound (`j = k`)**: No two distinct vertices `s₁, s₂ ∈ X_G` can BOTH be
non-adjacent to `d'.b ctx.k` across every `withRk` reordering `d'` of `d`! -/
lemma AR_cannot_miss_two (d : MinCaseAData ctx) (hjk_eq : d.j = ctx.k)
    {s₁ s₂ : α} (hs₁ : s₁ ∈ ctx.X_G) (hs₂ : s₂ ∈ ctx.X_G) (hne : s₁ ≠ s₂)
    (hmiss : ∀ (HR : List α) (hHRne : HR ≠ []) (_hHRnd : HR.Nodup) (_hHRch : HR.IsChain ctx.G.Adj)
      (_hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (_hzH : ctx.G.Adj d.z (HR.head hHRne)),
      ¬ ctx.G.Adj (HR.getLast hHRne) s₁ ∧ ¬ ctx.G.Adj (HR.getLast hHRne) s₂) :
    False := by
  classical
  have hcl : ∀ x ∈ d.Rj.toFinset, ∀ y ∈ d.Rj.toFinset, x ≠ y → ctx.G.Adj x y :=
    fun x hx y hy hxy => d.Rk_clique hjk_eq hx hy hxy
  have hisol_HR : ∀ (HR : List α) (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
      (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hzH : ctx.G.Adj d.z (HR.head hHRne)) {w : α},
      ctx.G.Adj (HR.getLast hHRne) w → w ∈ d.Sstar ∨ w ∈ d.Rj := by
    intro HR hHRne hHRnd hHRch hHRmem hzH w hadj
    let d' := d.withRk hjk_eq hHRne hHRnd hHRch hHRmem hzH
    have hbk' : d'.b ctx.k le_rfl = HR.getLast hHRne := by
      have heq : d'.b ctx.k le_rfl = d'.b d'.j d'.hjk := by unfold CaseAData.b CaseAData.T; congr 2; exact hjk_eq.symm
      rw [heq, ← d'.Rj_last]; rfl
    rcases d'.bk_isolated (hbk'.symm ▸ hadj) with hwS | ⟨hlt, _⟩ | ⟨_, hwR'⟩
    · exact Or.inl hwS
    · change d.j < ctx.k at hlt; omega
    · exact Or.inr ((hHRmem w).mp hwR')
  by_cases hlen1 : d.Rj.length = 1
  · -- `R_k = [z^+] = [b_k]`: `N({b_k}) ⊆ S^* \ {s₁, s₂}` (card ≤ k - 1)!
    let u₀ := d.Rj.getLast d.hRj_ne
    have hRu : ∀ v, v ∈ d.Rj ↔ v = u₀ := fun v => by
      cases h : d.Rj with
      | nil => exact (d.hRj_ne h).elim
      | cons a t =>
        cases t with
        | nil => simp [u₀, h]
        | cons _ _ => rw [h] at hlen1; simp at hlen1
    have hAne : ({u₀} : Finset α).Nonempty := Finset.singleton_nonempty u₀
    have hAU : ({u₀} : Finset α) ⊆ ctx.U := Finset.singleton_subset_iff.mpr (d.Rj_mem_U (List.getLast_mem d.hRj_ne))
    have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
    have ⟨hm1, hm2⟩ := hmiss d.Rj d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.adj_z_zp
    have hsub : Finset.univ.filter (fun w => w ∉ ({u₀} : Finset α) ∧ ∃ u ∈ ({u₀} : Finset α), ctx.G.Adj u w) ⊆
        (d.Sstar.erase s₁).erase s₂ := by
      intro w hw
      obtain ⟨hwu, u, hu, huw⟩ := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_singleton] at hu hwu; subst hu
      have hwS : w ∈ d.Sstar := by
        rcases hisol_HR d.Rj d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.adj_z_zp huw with hS | hR
        · exact hS
        · exact (hwu ((hRu w).mp hR)).elim
      exact Finset.mem_erase.mpr ⟨fun h => hm2 (h ▸ huw), Finset.mem_erase.mpr ⟨fun h => hm1 (h ▸ huw), hwS⟩⟩
    have hs1S : s₁ ∈ d.Sstar := Finset.mem_insert_of_mem hs₁
    have hs2S : s₂ ∈ d.Sstar.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_insert_of_mem hs₂⟩
    have hScard : d.Sstar.card = ctx.k + 1 := by
      rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
    have hcard := hge.trans (Finset.card_le_card hsub)
    rw [Finset.card_erase_of_mem hs2S, Finset.card_erase_of_mem hs1S, hScard] at hcard; have := ctx.hk4; omega
  · have hlen2 : 2 ≤ d.Rj.length := by have := List.length_pos_of_ne_nil d.hRj_ne; omega
    have hrot_erase : ∀ u ∈ d.Rj.toFinset.erase d.zp,
        (¬ ctx.G.Adj u s₁ ∧ ¬ ctx.G.Adj u s₂) ∧ (∀ w, ctx.G.Adj u w → w ∈ d.Sstar ∨ w ∈ d.Rj) := by
      intro u hu
      have ⟨huzp, huR⟩ := Finset.mem_erase.mp hu
      obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hcl
        (List.mem_toFinset.mpr (List.head_mem d.hRj_ne)) huR huzp.symm
      have hzH : ctx.G.Adj d.z (HR.head hHRne) := by rw [hHRh]; exact d.adj_z_zp
      exact ⟨by simpa only [hHRl] using hmiss HR hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hzH,
        fun w hadj => hisol_HR HR hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hzH (hHRl.symm ▸ hadj)⟩
    by_cases hex_z : ∃ v ∈ d.Rj.toFinset.erase d.zp, ctx.G.Adj d.z v
    · -- `A_R := R_k`: every `u ∈ R_k` is rotatable to tail, `N(R_k) ⊆ S^* \ {s₁, s₂}`!
      obtain ⟨v₀, hv₀e, hv₀z⟩ := hex_z
      have ⟨hv₀zp, hv₀R⟩ := Finset.mem_erase.mp hv₀e
      obtain ⟨HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := clique_chain_between_bj hcl
        hv₀R (List.mem_toFinset.mpr (List.head_mem d.hRj_ne)) hv₀zp
      have hzH : ctx.G.Adj d.z (HR.head hHRne) := by rw [hHRh]; exact hv₀z
      have hzp_miss := by simpa only [hHRl] using hmiss HR hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hzH
      let A := d.Rj.toFinset
      have hAne : A.Nonempty := ⟨d.zp, List.mem_toFinset.mpr (List.head_mem d.hRj_ne)⟩
      have hAU : A ⊆ ctx.U := fun u hu => d.Rj_mem_U (List.mem_toFinset.mp hu)
      have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
      have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
          (d.Sstar.erase s₁).erase s₂ := by
        intro w hw
        obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
        by_cases huzp : u = d.zp
        · subst huzp
          have hwS : w ∈ d.Sstar := by
            have huw' : ctx.G.Adj (HR.getLast hHRne) w := by rw [hHRl]; exact huw
            rcases hisol_HR HR hHRne hHRnd hHRch (fun v => by rw [hHRmem v, List.mem_toFinset]) hzH huw' with hS | hR
            · exact hS
            · exact (hwA (List.mem_toFinset.mpr hR)).elim
          exact Finset.mem_erase.mpr ⟨fun h => hzp_miss.2 (h ▸ huw), Finset.mem_erase.mpr ⟨fun h => hzp_miss.1 (h ▸ huw), hwS⟩⟩
        · have ⟨⟨hm1, hm2⟩, his⟩ := hrot_erase u (Finset.mem_erase.mpr ⟨huzp, huA⟩)
          have hwS : w ∈ d.Sstar := by
            rcases his w huw with hS | hR
            · exact hS
            · exact (hwA (List.mem_toFinset.mpr hR)).elim
          exact Finset.mem_erase.mpr ⟨fun h => hm2 (h ▸ huw), Finset.mem_erase.mpr ⟨fun h => hm1 (h ▸ huw), hwS⟩⟩
      have hs1S : s₁ ∈ d.Sstar := Finset.mem_insert_of_mem hs₁
      have hs2S : s₂ ∈ d.Sstar.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_insert_of_mem hs₂⟩
      have hScard : d.Sstar.card = ctx.k + 1 := by
        rw [CaseAData.Sstar, Finset.card_insert_of_notMem (ctx.mem_U.mp d.z_mem_U).1, ctx.hXcard]
      have hcard := hge.trans (Finset.card_le_card hsub)
      rw [Finset.card_erase_of_mem hs2S, Finset.card_erase_of_mem hs1S, hScard] at hcard; have := ctx.hk4; omega
    · -- `A_R := R_k \ {z^+}`: misses `z, s₁, s₂`, so `N(A_R) ⊆ insert z^+ (X_G \ {s₁, s₂})` (card ≤ k - 1)!
      push Not at hex_z
      let A := d.Rj.toFinset.erase d.zp
      have hAne : A.Nonempty := ⟨d.Rj.getLast d.hRj_ne, Finset.mem_erase.mpr
        ⟨(head_ne_getLast_of_nodup_len2 d.hRj_ne d.Rj_nodup hlen2).symm,
          List.mem_toFinset.mpr (List.getLast_mem d.hRj_ne)⟩⟩
      have hAU : A ⊆ ctx.U := fun u hu => d.Rj_mem_U (List.mem_toFinset.mp (Finset.mem_of_mem_erase hu))
      have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
      have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
          insert d.zp ((ctx.X_G.erase s₁).erase s₂) := by
        intro w hw
        obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
        have ⟨⟨hm1, hm2⟩, his⟩ := hrot_erase u huA
        rcases his w huw with hwS | hwR
        · rcases Finset.mem_insert.mp hwS with rfl | hwX
          · exact (hex_z u huA huw.symm).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hm2 (h ▸ huw),
              Finset.mem_erase.mpr ⟨fun h => hm1 (h ▸ huw), hwX⟩⟩)
        · by_cases hwzp : w = d.zp
          · exact hwzp ▸ Finset.mem_insert_self _ _
          · exact (hwA (Finset.mem_erase.mpr ⟨hwzp, List.mem_toFinset.mpr hwR⟩)).elim
      have hs2_e : s₂ ∈ ctx.X_G.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩
      have hcard := (hge.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem hs2_e, Finset.card_erase_of_mem hs₁, ctx.hXcard] at hcard; have := ctx.hk4; omega

end MinCaseAData

end Step3

/-! ### Section 4: Step 4 — `NO-OPPOSITE-END-CYCLE-EDGES` -/

section Step4

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace CaseAData

variable {ctx : B2Setup α}

/-- Helper: `rng lo (k - 1) ++ x_{k-1} :: Hk` (or just `Hk` when `lo = k`), replacing `T_k`
by a Ham path `Hk` with `x_{k-1} ~ Hk.head` (needed across Steps 4, 6, 7). -/
def rngToTk (d : CaseAData ctx) (lo : ℕ) (Hk : List α) : List α :=
  if _ : lo < ctx.k then d.rng lo (ctx.k - 1) ++ d.x (ctx.k - 1) (by have := ctx.hk4; omega) :: Hk
  else Hk

lemma rngToTk_ne (d : CaseAData ctx) {lo : ℕ} {Hk : List α} (hHk : Hk ≠ []) :
    d.rngToTk lo Hk ≠ [] := by
  unfold rngToTk; split_ifs with h
  · exact List.append_ne_nil_of_left_ne_nil (d.rng_ne (by omega) (by omega)) _
  · exact hHk

lemma rngToTk_head (d : CaseAData ctx) {lo : ℕ} (hlo : lo < ctx.k) {Hk : List α} (hHk : Hk ≠ []) :
    (d.rngToTk lo Hk).head (d.rngToTk_ne hHk) = d.a lo (by omega) := by
  simp only [rngToTk, hlo, ↓reduceDIte]
  rw [List.head_append_of_ne_nil (d.rng_ne (by omega) (by omega))]
  exact d.rng_head (by omega) (by omega)

lemma rngToTk_last (d : CaseAData ctx) {lo : ℕ} {Hk : List α} (hHk : Hk ≠ []) :
    (d.rngToTk lo Hk).getLast (d.rngToTk_ne hHk) = Hk.getLast hHk := by
  unfold rngToTk; split_ifs with h
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHk]
  · rfl

lemma rngToTk_chain (d : CaseAData ctx) {lo : ℕ} {Hk : List α}
    (hHk : Hk ≠ []) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHk)) :
    (d.rngToTk lo Hk).IsChain ctx.G.Adj := by
  unfold rngToTk; split_ifs with h
  · refine chain_app_cons (d.rng_chain (by omega) (by omega)) hHkch
      (d.rng_ne (by omega) (by omega)) hHk ?_ hHx
    rw [d.rng_last (by omega) (by omega)]; exact d.adj_b_x (ctx.k - 1) (by have := ctx.hk4; omega)
  · exact hHkch

lemma rngToTk_len (d : CaseAData ctx) {lo : ℕ} (hlo : lo ≤ ctx.k) {Hk : List α}
    (hHklen : Hk.length = (d.T ctx.k le_rfl).length) :
    (d.rngToTk lo Hk).length = segSumLen d.Ts lo ctx.k + (ctx.k - lo) := by
  unfold rngToTk; split_ifs with h
  · rw [List.length_append, List.length_cons, d.rng_len (by omega) (by omega), hHklen,
      d.segSumLen_add_last h le_rfl]
    omega
  · have heq : lo = ctx.k := by omega
    subst heq
    rw [segSumLen_singleton (by rw [d.Ts_len]; omega)]
    simpa [CaseAData.T] using hHklen

lemma mem_rngToTk_of_Hk (d : CaseAData ctx) {lo : ℕ} {Hk : List α} {v : α} (hv : v ∈ Hk) :
    v ∈ d.rngToTk lo Hk := by
  unfold rngToTk; split_ifs with h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  · exact hv

lemma mem_rngToTk_of_T (d : CaseAData ctx) {lo r : ℕ} (hlo : lo ≤ r) (hrk : r < ctx.k)
    {Hk : List α} {v : α} (hv : v ∈ d.T r (by omega)) :
    v ∈ d.rngToTk lo Hk := by
  unfold rngToTk; split_ifs with h
  · exact List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) (by omega) hlo (by omega) hv)
  · omega

lemma mem_rngToTk_of_x (d : CaseAData ctx) {lo r : ℕ} (hlo : lo ≤ r) (hrk : r < ctx.k)
    {Hk : List α} :
    d.x r hrk ∈ d.rngToTk lo Hk := by
  unfold rngToTk; split_ifs with h
  · by_cases hlast : r = ctx.k - 1
    · have hxeq : d.x r hrk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
      rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk hlo (by omega))
  · omega

end CaseAData

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- Core 2-path kill for Step 4 (`1 ≤ p < q < k`): if `Hp.head ~ b_q` (`Hp` on `T_p` ending at `b_p`),
then for ANY Ham path `Hk` on `T_k` with `x_{k-1} ~ Hk.head`, `Hk.getLast` misses BOTH `x_{p-1}` and `x_p`! -/
lemma opp_end_cycle_Tp_kills_Tk_ends (d : MinCaseAData ctx)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqk : q < ctx.k)
    {Hp : List α} (hHpne : Hp ≠ []) (hHpnd : Hp.Nodup) (hHpch : Hp.IsChain ctx.G.Adj)
    (hHpmem : ∀ v, v ∈ Hp ↔ v ∈ d.T p (by omega)) (hHplast : Hp.getLast hHpne = d.b p (by omega))
    (hcyc : ctx.G.Adj (Hp.head hHpne) (d.b q (by omega)))
    {Hk : List α} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain ctx.G.Adj)
    (hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.T ctx.k le_rfl)
    (hHx : ctx.G.Adj (d.x (ctx.k - 1) (by have := ctx.hk4; omega)) (Hk.head hHkne)) :
    ¬ ctx.G.Adj (Hk.getLast hHkne) (d.x (p - 1) (by omega)) ∧
    ¬ ctx.G.Adj (Hk.getLast hHkne) (d.x p (by omega)) := by
  have hHplen : Hp.length = (d.T p (by omega)).length :=
    length_eq_of_nodup_mem_iff hHpnd (d.T_nodup p (by omega)) hHpmem
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  have hsp_all : segSumLen d.Ts 0 ctx.k =
      segSumLen d.Ts 0 (p - 1) + (d.T p (by omega)).length +
      segSumLen d.Ts (p + 1) q + segSumLen d.Ts (q + 1) ctx.k := by
    have h1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p - 1) (hi := p) (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hstep : p - 1 + 1 = p := by omega
    rw [hstep, segSumLen_singleton (by rw [d.Ts_len]; omega)] at h1
    have h2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p) (hi := q) (Nat.zero_le _) hpq (by rw [d.Ts_len]; omega)
    have h3 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := q) (hi := ctx.k) (Nat.zero_le _) hqk (by rw [d.Ts_len]; omega)
    rw [h3, h2, h1]; rfl
  constructor
  · -- Kill `Hk.getLast ~ x_{p-1}`:
    -- `rng (p+1) q ++ Hp ++ [x_p, r₀, x_q] ++ rngToTk (q+1) Hk ++ x_{p-1} :: (rng 0 (p-1)).reverse`
    intro hadj
    let P1 := d.rng (p + 1) q
    let P2 := d.rngToTk (q + 1) Hk
    let P3 := (d.rng 0 (p - 1)).reverse
    let Q := P1 ++ Hp ++ d.x p (by omega) :: ctx.r₀ :: d.x q hqk :: (P2 ++ d.x (p - 1) (by omega) :: P3)
    have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
    have hP2ne : P2 ≠ [] := d.rngToTk_ne hHkne
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
    have h12 : (P1 ++ Hp).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega)) hHpch hP1ne hHpne
        (by rw [d.rng_last (by omega) (by omega)]; exact hcyc.symm)
    have h23 : (P2 ++ d.x (p - 1) (by omega) :: P3).IsChain ctx.G.Adj :=
      chain_app_cons (d.rngToTk_chain hHkne hHkch hHx) (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega)))
        hP2ne hP3ne (by rw [d.rngToTk_last hHkne]; exact hadj)
        (by rw [List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]; exact (d.adj_b_x (p - 1) (by omega)).symm)
    have hxq_P2 : ctx.G.Adj (d.x q hqk) (P2.head hP2ne) := by
      by_cases hlt : q + 1 < ctx.k
      · rw [d.rngToTk_head hlt hHkne]; exact d.adj_x_a q hqk
      · have hP2eq : P2 = Hk := by simp only [P2, CaseAData.rngToTk, hlt, ↓reduceDIte]
        have hxeq : d.x q hqk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1; omega
        simp only [hP2eq, hxeq]; exact hHx
    have hQch : Q.IsChain ctx.G.Adj := by
      refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _) ?_ ?_
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x q hqk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
        rw [List.head_append_of_ne_nil hP2ne]; exact hxq_P2
      · rw [List.getLast_append_of_ne_nil _ hHpne, hHplast]; exact d.adj_b_x p (by omega)
      · exact (d.r0_adj_x p (by omega)).symm
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := p + 1) (hi := q) (by omega) (by omega)
      have hlen2 := d.rngToTk_len (lo := q + 1) (by omega) hHklen
      have hlen3 := d.rng_len (lo := 0) (hi := p - 1) (Nat.zero_le _) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse,
        hlen1, hlen2, hlen3, hHplen]
      omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → v ∈ Q := by
        intro r hrk hvT
        by_cases hltp : r < p
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT)))))))
        · by_cases hrp : r = p
          · subst hrp; exact List.mem_append_left _ (List.mem_append_right _ ((hHpmem _).mpr hvT))
          · by_cases hleq : r ≤ q
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) hleq hvT))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_Hk ((hHkmem _).mpr hvT))))))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_T (by omega) (by omega) hvT)))))
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem r hrk hvT
      · by_cases hrp1 : r = p - 1
        · have hxeq : d.x r hrk = d.x (p - 1) (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
        · by_cases hltp1 : r < p - 1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp1)))))))
          · by_cases hrp : r = p
            · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq : r < q
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq))
              · by_cases hrq : r = q
                · have hxeq : d.x r hrk = d.x q hqk := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_x (by omega) hrk)))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Kill `Hk.getLast ~ x_p`:
    -- `rng (p+1) q ++ Hp ++ x_p :: ((rngToTk (q+1) Hk).reverse ++ x_q :: r₀ :: x_{p-1} :: (rng 0 (p-1)).reverse)`
    intro hadj
    let P1 := d.rng (p + 1) q
    let P2 := (d.rngToTk (q + 1) Hk).reverse
    let P3 := (d.rng 0 (p - 1)).reverse
    let Q := P1 ++ Hp ++ d.x p (by omega) :: (P2 ++ d.x q hqk :: ctx.r₀ :: d.x (p - 1) (by omega) :: P3)
    have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToTk_ne hHkne)
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rng_ne (Nat.zero_le _) (by omega))
    have h12 : (P1 ++ Hp).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega)) hHpch hP1ne hHpne
        (by rw [d.rng_last (by omega) (by omega)]; exact hcyc.symm)
    have hEnd : (ctx.r₀ :: d.x (p - 1) (by omega) :: P3).IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x (p - 1) (by omega),
        isChain_cons_of_head hP3ne (by rw [List.head_reverse, d.rng_last (Nat.zero_le _) (by omega)]; exact (d.adj_b_x (p - 1) (by omega)).symm)
          (isChain_reverse_of (d.rng_chain (Nat.zero_le _) (by omega)))⟩
    have hP2last_xq : ctx.G.Adj (P2.getLast hP2ne) (d.x q hqk) := by
      rw [List.getLast_reverse]
      by_cases hlt : q + 1 < ctx.k
      · rw [d.rngToTk_head hlt hHkne]; exact (d.adj_x_a q hqk).symm
      · have hP2eq : d.rngToTk (q + 1) Hk = Hk := by simp only [CaseAData.rngToTk, hlt, ↓reduceDIte]
        have hxeq : d.x q hqk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1; omega
        simp only [hP2eq, hxeq]; exact hHx.symm
    have h23 : (P2 ++ d.x q hqk :: ctx.r₀ :: d.x (p - 1) (by omega) :: P3).IsChain ctx.G.Adj :=
      chain_app_cons (isChain_reverse_of (d.rngToTk_chain hHkne hHkch hHx)) hEnd hP2ne (List.cons_ne_nil _ _)
        hP2last_xq (d.r0_adj_x q hqk).symm
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 h23 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP2ne _)
        (by rw [List.getLast_append_of_ne_nil _ hHpne, hHplast]; exact d.adj_b_x p (by omega))
        (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.rngToTk_last hHkne]; exact hadj.symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := p + 1) (hi := q) (by omega) (by omega)
      have hlen2 := d.rngToTk_len (lo := q + 1) (by omega) hHklen
      have hlen3 := d.rng_len (lo := 0) (hi := p - 1) (Nat.zero_le _) (by omega)
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse,
        hlen1, hlen2, hlen3, hHplen]
      omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → v ∈ Q := by
        intro r hrk hvT
        by_cases hltp : r < p
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_reverse.mpr (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT)))))))
        · by_cases hrp : r = p
          · subst hrp; exact List.mem_append_left _ (List.mem_append_right _ ((hHpmem _).mpr hvT))
          · by_cases hleq : r ≤ q
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) hleq hvT))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rngToTk_of_Hk ((hHkmem _).mpr hvT)))))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rngToTk_of_T (by omega) (by omega) hvT))))
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
      · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
      · exact hTmem r hrk hvT
      · by_cases hrp1 : r = p - 1
        · have hxeq : d.x r hrk = d.x (p - 1) (by omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · by_cases hltp1 : r < p - 1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_reverse.mpr (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp1)))))))
          · by_cases hrp : r = p
            · have hxeq : d.x r hrk = d.x p (by omega) := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq : r < q
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq))
              · by_cases hrq : r = q
                · have hxeq : d.x r hrk = d.x q hqk := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_reverse.mpr (d.mem_rngToTk_of_x (by omega) hrk))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- **Step 4A (`NO-OPPOSITE-END-CYCLE-EDGES` on `T_p`)**: For ALL `1 ≤ p < q < k` and ANY Ham path `Hp`
of `T_p` ending at `b_p`, `Hp.head ≁ b_q` (works for BOTH `j < k` and `j = k`, all positions of `j`!). -/
lemma no_opp_end_cycle_Tp (d : MinCaseAData ctx)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqk : q < ctx.k)
    {Hp : List α} (hHpne : Hp ≠ []) (hHpnd : Hp.Nodup) (hHpch : Hp.IsChain ctx.G.Adj)
    (hHpmem : ∀ v, v ∈ Hp ↔ v ∈ d.T p (by omega)) (hHplast : Hp.getLast hHpne = d.b p (by omega)) :
    ¬ ctx.G.Adj (Hp.head hHpne) (d.b q (by omega)) := by
  intro hcyc
  have hne_x : d.x (p - 1) (by omega) ≠ d.x p (by omega) := fun h => by
    have := d.x_inj (by omega) (by omega) h; omega
  by_cases hjk_lt : d.j < ctx.k
  · refine d.Ak_cannot_miss_two hjk_lt
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega, d.x_mem_X _ _⟩))
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj (by omega) (by have := ctx.hk4; omega) h; omega, d.x_mem_X _ _⟩))
      hne_x (fun Hk hHkne hHknd hHkch hHkmem hHx =>
        d.opp_end_cycle_Tp_kills_Tk_ends hp1 hpq hqk hHpne hHpnd hHpch hHpmem hHplast hcyc hHkne hHknd hHkch hHkmem hHx)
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
    simpa only [hHkl] using d.opp_end_cycle_Tp_kills_Tk_ends hp1 hpq hqk hHpne hHpnd hHpch hHpmem hHplast hcyc hHkne hHknd hHkch hHkmem hHx

/-- **Step 4B (`NO-OPPOSITE-END-CYCLE-EDGES` on `R_j`)**: For `j < q < k` and ANY Ham path `HR`
of `R_j` ending at `b_j`, `HR.head ≁ b_q` (kills `x_j` and `z` on `A_k`). -/
lemma no_opp_end_cycle_Rj (d : MinCaseAData ctx)
    {q : ℕ} (hjq : d.j < q) (hqk : q < ctx.k)
    {HR : List α} (hHRne : HR ≠ []) (hHRnd : HR.Nodup) (hHRch : HR.IsChain ctx.G.Adj)
    (hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (hHRlast : HR.getLast hHRne = d.b d.j d.hjk) :
    ¬ ctx.G.Adj (HR.head hHRne) (d.b q (by omega)) := by
  intro hcyc
  have hjk_lt : d.j < ctx.k := by omega
  have hHRlen : HR.length = d.Rj.length := length_eq_of_nodup_mem_iff hHRnd d.Rj_nodup hHRmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hj1 := d.hj1
  simp only [hjk_lt, ↓reduceIte] at htot
  have h0j : segSumLen d.Ts 0 (d.j - 1) = (d.T 0 (Nat.zero_le _)).length +
      (if 1 < d.j then segSumLen d.Ts 1 (d.j - 1) else 0) := by
    split_ifs with h1j
    · exact d.segSumLen_add_head (by omega) (by omega)
    · have hj1eq : d.j - 1 = 0 := by omega
      rw [hj1eq, segSumLen_singleton (by rw [d.Ts_len]; omega)]; simp [CaseAData.T]
  have hjk_sp : segSumLen d.Ts (d.j + 1) ctx.k =
      segSumLen d.Ts (d.j + 1) q + segSumLen d.Ts (q + 1) ctx.k :=
    segSumLen_split (by omega) hqk (by rw [d.Ts_len]; omega)
  refine d.Ak_cannot_miss_two hjk_lt
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => by have := d.x_inj hjk_lt (by have := ctx.hk4; omega) h; omega, d.x_mem_X _ _⟩))
    (Finset.mem_insert_self _ _)
    (fun h => (ctx.mem_U.mp d.z_mem_U).1 (h ▸ d.x_mem_X d.j hjk_lt))
    (fun Hk hHkne hHknd hHkch hHkmem hHx => ?_)
  have hHklen : Hk.length = (d.T ctx.k le_rfl).length :=
    length_eq_of_nodup_mem_iff hHknd (d.T_nodup ctx.k le_rfl) hHkmem
  constructor
  · -- Kill `Hk.getLast ~ x_j`:
    -- `rng (j+1) q ++ HR ++ x_j :: ((rngToTk (q+1) Hk).reverse ++ x_q :: r₀ :: x_0 :: (rngToL 1 ++ z :: T 0))`
    intro hadj
    let P1 := d.rng (d.j + 1) q
    let P2 := (d.rngToTk (q + 1) Hk).reverse
    let P3 := d.rngToL 1
    let Q := P1 ++ HR ++ d.x d.j hjk_lt :: (P2 ++ d.x q hqk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _)))
    have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.rngToTk_ne hHkne)
    have hP3ne : P3 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have h12 : (P1 ++ HR).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega)) hHRch hP1ne hHRne
        (by rw [d.rng_last (by omega) (by omega)]; exact hcyc.symm)
    have hEnd : (P3 ++ d.z :: d.T 0 (Nat.zero_le _)).IsChain ctx.G.Adj :=
      chain_app_cons (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head) (d.T_chain 0 (Nat.zero_le _))
        hP3ne (d.T_ne 0 (Nat.zero_le _)) (by rw [d.rngToL_H_last d.hLj_ne]; exact d.adj_uj_z) d.a0_adj_z.symm
    have hMid : (ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj :=
      List.isChain_cons_cons.mpr ⟨d.r0_adj_x 0 (by have := ctx.hk4; omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.head_append_of_ne_nil hP3ne, d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
          hEnd⟩
    have hP2last_xq : ctx.G.Adj (P2.getLast hP2ne) (d.x q hqk) := by
      rw [List.getLast_reverse]
      by_cases hlt : q + 1 < ctx.k
      · rw [d.rngToTk_head hlt hHkne]; exact (d.adj_x_a q hqk).symm
      · have hP2eq : d.rngToTk (q + 1) Hk = Hk := by simp only [CaseAData.rngToTk, hlt, ↓reduceDIte]
        have hxeq : d.x q hqk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1; omega
        simp only [hP2eq, hxeq]; exact hHx.symm
    have h23 : (P2 ++ d.x q hqk :: ctx.r₀ :: d.x 0 (by have := ctx.hk4; omega) :: (P3 ++ d.z :: d.T 0 (Nat.zero_le _))).IsChain ctx.G.Adj :=
      chain_app_cons (isChain_reverse_of (d.rngToTk_chain hHkne hHkch hHx)) hMid hP2ne (List.cons_ne_nil _ _)
        hP2last_xq (d.r0_adj_x q hqk).symm
    have hQch : Q.IsChain ctx.G.Adj :=
      chain_app_cons h12 h23 (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP2ne _)
        (by rw [List.getLast_append_of_ne_nil _ hHRne, hHRlast]; exact d.adj_b_x d.j hjk_lt)
        (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.rngToTk_last hHkne]; exact hadj.symm)
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := d.j + 1) (hi := q) (by omega) (by omega)
      have hlen2 := d.rngToTk_len (lo := q + 1) (by omega) hHklen
      have hlen3 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse,
        hlen1, hlen2, hlen3, hHRlen]
      split_ifs at h0j ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_HL hvL)))))))
      · exact List.mem_append_left _ (List.mem_append_right _ ((hHRmem _).mpr hvR))
      · by_cases hr0 : r = 0
        · subst hr0
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hvT)))))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_T (by omega) hltj hvT)))))))
          · by_cases hleq : r ≤ q
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) hleq hvT))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rngToTk_of_Hk ((hHkmem _).mpr hvT)))))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_rngToTk_of_T (by omega) (by omega) hvT))))
      · by_cases hr0 : r = 0
        · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToL_H_of_x (by omega) hltj)))))))
          · by_cases hrj : r = d.j
            · have hxeq : d.x r hrk = d.x d.j hjk_lt := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq : r < q
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq))
              · by_cases hrq : r = q
                · have hxeq : d.x r hrk = d.x q hqk := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_reverse.mpr (d.mem_rngToTk_of_x (by omega) hrk))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen
  · -- Kill `Hk.getLast ~ z`:
    -- `rng (j+1) q ++ HR ++ x_j :: r₀ :: x_q :: (rngToTk (q+1) Hk ++ z :: (T 0 ++ x_0 :: rngToL 1))`
    intro hadj
    let P1 := d.rng (d.j + 1) q
    let P2 := d.rngToTk (q + 1) Hk
    let P3 := d.rngToL 1
    let Q := P1 ++ HR ++ d.x d.j hjk_lt :: ctx.r₀ :: d.x q hqk :: (P2 ++ d.z :: (d.T 0 (Nat.zero_le _) ++ d.x 0 (by have := ctx.hk4; omega) :: P3))
    have hP1ne : P1 ≠ [] := d.rng_ne (by omega) (by omega)
    have hP2ne : P2 ≠ [] := d.rngToTk_ne hHkne
    have hP3ne : P3 ≠ [] := d.rngToL_H_ne d.hLj_ne
    have h12 : (P1 ++ HR).IsChain ctx.G.Adj :=
      chain_app (d.rng_chain (by omega) (by omega)) hHRch hP1ne hHRne
        (by rw [d.rng_last (by omega) (by omega)]; exact hcyc.symm)
    have hEnd : (d.T 0 (Nat.zero_le _) ++ d.x 0 (by have := ctx.hk4; omega) :: P3).IsChain ctx.G.Adj :=
      chain_app_cons (d.T_chain 0 (Nat.zero_le _)) (d.rngToL_H_chain hj1 d.hLj_ne d.Lj_chain d.Lj_head)
        (d.T_ne 0 (Nat.zero_le _)) hP3ne (d.adj_b_x 0 (by have := ctx.hk4; omega))
        (by rw [d.rngToL_H_head hj1 d.hLj_ne (fun _ => d.Lj_head)]; exact d.adj_x_a 0 (by have := ctx.hk4; omega))
    have h23 : (P2 ++ d.z :: (d.T 0 (Nat.zero_le _) ++ d.x 0 (by have := ctx.hk4; omega) :: P3)).IsChain ctx.G.Adj :=
      chain_app_cons (d.rngToTk_chain hHkne hHkch hHx) hEnd hP2ne
        (List.append_ne_nil_of_left_ne_nil (d.T_ne 0 (Nat.zero_le _)) _)
        (by rw [d.rngToTk_last hHkne]; exact hadj)
        (by rw [List.head_append_of_ne_nil (d.T_ne 0 (Nat.zero_le _))]; exact d.a0_adj_z.symm)
    have hxq_P2 : ctx.G.Adj (d.x q hqk) (P2.head hP2ne) := by
      by_cases hlt : q + 1 < ctx.k
      · rw [d.rngToTk_head hlt hHkne]; exact d.adj_x_a q hqk
      · have hP2eq : P2 = Hk := by simp only [P2, CaseAData.rngToTk, hlt, ↓reduceDIte]
        have hxeq : d.x q hqk = d.x (ctx.k - 1) (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1; omega
        simp only [hP2eq, hxeq]; exact hHx
    have hQch : Q.IsChain ctx.G.Adj := by
      refine chain_app_cons h12 ?_ (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.cons_ne_nil _ _) ?_ ?_
      · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x q hqk,
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
        rw [List.head_append_of_ne_nil hP2ne]; exact hxq_P2
      · rw [List.getLast_append_of_ne_nil _ hHRne, hHRlast]; exact d.adj_b_x d.j hjk_lt
      · exact (d.r0_adj_x d.j hjk_lt).symm
    have hQlen : Q.length ≤ Fintype.card α := by
      have hlen1 := d.rng_len (lo := d.j + 1) (hi := q) (by omega) (by omega)
      have hlen2 := d.rngToTk_len (lo := q + 1) (by omega) hHklen
      have hlen3 := d.rngToL_H_len (lo := 1) (HL := d.Lj) hj1
      simp only [Q, P1, P2, P3, List.length_append, List.length_cons, hlen1, hlen2, hlen3, hHRlen]
      split_ifs at h0j ⊢ <;> omega
    have hQcov : ∀ v, v ∈ Q := by
      intro v
      rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, hrj, hvT⟩ | ⟨r, hrk, rfl⟩
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_HL hvL))))))))
      · exact List.mem_append_left _ (List.mem_append_right _ ((hHRmem _).mpr hvR))
      · by_cases hr0 : r = 0
        · subst hr0
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hvT))))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_T (by omega) hltj hvT))))))))
          · by_cases hleq : r ≤ q
            · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_T (by omega) (by omega) hrk (by omega) hleq hvT))
            · by_cases hrkeq : r = ctx.k
              · subst hrkeq
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_Hk ((hHkmem _).mpr hvT))))))
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_T (by omega) (by omega) hvT)))))
      · by_cases hr0 : r = 0
        · have hxeq : d.x r hrk = d.x 0 (by have := ctx.hk4; omega) := by unfold CaseAData.x; congr 1
          rw [hxeq]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ List.mem_cons_self))))))
        · by_cases hltj : r < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (d.mem_rngToL_H_of_x (by omega) hltj))))))))
          · by_cases hrj : r = d.j
            · have hxeq : d.x r hrk = d.x d.j hjk_lt := by unfold CaseAData.x; congr 1
              rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
            · by_cases hltq : r < q
              · exact List.mem_append_left _ (List.mem_append_left _ (d.mem_rng_of_x (by omega) (by omega) hrk (by omega) hltq))
              · by_cases hrq : r = q
                · have hxeq : d.x r hrk = d.x q hqk := by unfold CaseAData.x; congr 1
                  rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_append_left _ (d.mem_rngToTk_of_x (by omega) hrk)))))
    exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

end MinCaseAData

end Step4

/-! ### Section 5: Step 5 — `ALL-BLOCKS-ARE-CLIQUES` -/

section Step5

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- General clique deduction: if `A(T, T.getLast)` is a clique and every `v ∈ A(T, T.getLast)` is
adjacent to `T.getLast`, then `T` is a clique! -/
lemma clique_of_segHamHeads_clique_and_adj_last (ctx : B2Setup α)
    {T : List α} (hTne : T ≠ []) (hTnd : T.Nodup) (hTch : T.IsChain ctx.G.Adj)
    (hAcl : ctx.G.IsClique (ctx.segHamHeads T (T.getLast hTne) : Set α))
    (hall : ∀ v ∈ ctx.segHamHeads T (T.getLast hTne), ctx.G.Adj v (T.getLast hTne)) :
    ctx.G.IsClique (T.toFinset : Set α) := by
  by_cases hlen2 : T.length ≤ 2
  · exact isClique_of_chain_len_le_two hTch hlen2
  · have hT3 : 3 ≤ T.length := by omega
    have hclose : ctx.G.Adj (T.head hTne) (T.getLast hTne) :=
      hall _ (ctx.head_mem_segHamHeads hTne hTnd hTch (by omega))
    by_contra hnc
    obtain ⟨u, huA, hnu⟩ := ctx.ham_cycle_nonclique_exists_nonadj hT3 hTnd hTch hclose hnc hAcl
    exact hnu (hall u huA)

namespace CaseAData

variable {ctx : B2Setup α}

/-- For ANY `1 ≤ p < q ≤ k` and ANY Ham paths `Hp` of `T_p` ending at `b_p` and `Hq` of `T_q`
ending at `b_q`, `Hp.head ≁ Hq.head`! -/
lemma hamHead_not_adj_hamHead (d : CaseAData ctx)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqk : q ≤ ctx.k)
    {Hp : List α} (hHpne : Hp ≠ []) (hHpnd : Hp.Nodup) (hHpch : Hp.IsChain ctx.G.Adj)
    (hHpmem : ∀ v, v ∈ Hp ↔ v ∈ d.T p (by omega)) (hHplast : Hp.getLast hHpne = d.b p (by omega))
    {Hq : List α} (hHqne : Hq ≠ []) (hHqnd : Hq.Nodup) (hHqch : Hq.IsChain ctx.G.Adj)
    (hHqmem : ∀ v, v ∈ Hq ↔ v ∈ d.T q hqk) (hHqlast : Hq.getLast hHqne = d.b q hqk) :
    ¬ ctx.G.Adj (Hp.head hHpne) (Hq.head hHqne) := by
  intro hadj
  have hHplen : Hp.length = (d.T p (by omega)).length :=
    length_eq_of_nodup_mem_iff hHpnd (d.T_nodup p (by omega)) hHpmem
  have hHqlen : Hq.length = (d.T q hqk).length :=
    length_eq_of_nodup_mem_iff hHqnd (d.T_nodup q hqk) hHqmem
  have htot := d.total_segSumLen; have h5 := ctx.card_ge_five
  let P1 := d.rng 0 (p - 1)
  let P2 := (d.HtoSeg Hp p (q - 1)).reverse
  let P3 := d.HtoSeg Hq q ctx.k
  let Q := P1 ++ d.x (p - 1) (by omega) :: ctx.r₀ :: d.x (q - 1) (by omega) :: (P2 ++ P3)
  have hP1ne : P1 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHpne)
  have hP3ne : P3 ≠ [] := d.HtoSeg_ne hHqne
  have h23 : (P2 ++ P3).IsChain ctx.G.Adj :=
    chain_app (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHpne hHpch hHplast))
      (d.HtoSeg_chain hqk le_rfl hHqne hHqch hHqlast) hP2ne hP3ne
      (by rw [List.getLast_reverse, d.HtoSeg_head hHpne, d.HtoSeg_head hHqne]; exact hadj)
  have hQch : Q.IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP1ne (List.cons_ne_nil _ _) ?_ ?_
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (q - 1) (by omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
      rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHpne hHplast]
      exact (d.adj_b_x (q - 1) (by omega)).symm
    · rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (p - 1) (by omega)
    · exact (d.r0_adj_x (p - 1) (by omega)).symm
  have hQlen : Q.length ≤ Fintype.card α := by
    have hsp1 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := p - 1) (hi := q - 1)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hsp2 := segSumLen_split (Ts := d.Ts) (lo := 0) (m := q - 1) (hi := ctx.k)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hs1 : p - 1 + 1 = p := by omega
    have hs2 : q - 1 + 1 = q := by omega
    rw [hs1] at hsp1; rw [hs2] at hsp2
    have hlen1 := d.rng_len (lo := 0) (hi := p - 1) (Nat.zero_le _) (by omega)
    have hlen2 := d.HtoSeg_len (H := Hp) (lo := p) (hi := q - 1) (by omega) (by omega) hHplen
    have hlen3 := d.HtoSeg_len (H := Hq) (lo := q) (hi := ctx.k) hqk le_rfl hHqlen
    simp only [Q, P1, P2, P3, List.length_append, List.length_cons, List.length_reverse, hlen1, hlen2, hlen3]
    omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    have hTmem : ∀ (r : ℕ) (hrk : r ≤ ctx.k), v ∈ d.T r hrk → v ∈ Q := by
      intro r hrk hvT
      by_cases hltp : r < p
      · exact List.mem_append_left _ (d.mem_rng_of_T (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) (by omega) hvT)
      · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
        by_cases hrp : r = p
        · subst hrp; exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hHpmem _).mpr hvT)))
        · by_cases hltq : r < q
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))
          · by_cases hrq : r = q
            · subst hrq; exact List.mem_append_right _ (d.mem_HtoSeg_of_H ((hHqmem _).mpr hvT))
            · exact List.mem_append_right _ (d.mem_HtoSeg_of_T (by omega) hrk le_rfl hvT)
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨r, hrk, _, hvT⟩ | ⟨r, hrk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; simp)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_left _ hvL)
    · exact hTmem d.j d.hjk (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR))
    · exact hTmem r hrk hvT
    · by_cases hrp1 : r = p - 1
      · have hxeq : d.x r hrk = d.x (p - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ List.mem_cons_self
      · by_cases hltp1 : r < p - 1
        · exact List.mem_append_left _ (d.mem_rng_of_x (Nat.zero_le _) (by omega) hrk (Nat.zero_le _) hltp1)
        · by_cases hrq1 : r = q - 1
          · have hxeq : d.x r hrk = d.x (q - 1) (by omega) := by unfold x; congr 1
            rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
            by_cases hltq1 : r < q - 1
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (by omega) hltq1 (by omega)))
            · exact List.mem_append_right _ (d.mem_HtoSeg_of_x (by omega) hrk le_rfl)
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

/-- For `1 ≤ r < j` and ANY Ham path `Hr` of `T_r` ending at `b_r`, `u_j ≁ Hr.head`! -/
lemma uj_not_adj_hamHead_lt_j (d : CaseAData ctx)
    {r : ℕ} (hr1 : 1 ≤ r) (hrj : r < d.j)
    {Hr : List α} (hHrne : Hr ≠ []) (hHrnd : Hr.Nodup) (hHrch : Hr.IsChain ctx.G.Adj)
    (hHrmem : ∀ v, v ∈ Hr ↔ v ∈ d.T r (by have := d.hjk; omega))
    (hHrlast : Hr.getLast hHrne = d.b r (by have := d.hjk; omega)) :
    ¬ ctx.G.Adj d.uj (Hr.head hHrne) := by
  intro hadj
  have hHrlen : Hr.length = (d.T r (by have := d.hjk; omega)).length :=
    length_eq_of_nodup_mem_iff hHrnd (d.T_nodup r (by have := d.hjk; omega)) hHrmem
  have htot := d.total_split_j; have h5 := ctx.card_ge_five; have hjk := d.hjk
  -- `(RtoRng k).reverse ++ z :: (rng 0 (r-1) ++ x_{r-1} :: r₀ :: x_{j-1} :: ((HtoSeg Hr r (j-1)).reverse ++ Lj.reverse))`
  let P1 := (d.RtoRng ctx.k).reverse
  let P2 := d.rng 0 (r - 1)
  let P3 := (d.HtoSeg Hr r (d.j - 1)).reverse
  let P4 := d.Lj.reverse
  let Q := P1 ++ d.z :: (P2 ++ d.x (r - 1) (by omega) :: ctx.r₀ :: d.x (d.j - 1) (by omega) :: (P3 ++ P4))
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoRng_ne d.hRj_ne)
  have hP2ne : P2 ≠ [] := d.rng_ne (Nat.zero_le _) (by omega)
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (d.HtoSeg_ne hHrne)
  have hP4ne : P4 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLj_ne
  have h34 : (P3 ++ P4).IsChain ctx.G.Adj :=
    chain_app (isChain_reverse_of (d.HtoSeg_chain (by omega) (by omega) hHrne hHrch hHrlast))
      (isChain_reverse_of d.Lj_chain) hP3ne hP4ne
      (by rw [List.getLast_reverse, d.HtoSeg_head hHrne, List.head_reverse]; exact hadj.symm)
  have h234 : (P2 ++ d.x (r - 1) (by omega) :: ctx.r₀ :: d.x (d.j - 1) (by omega) :: (P3 ++ P4)).IsChain ctx.G.Adj := by
    refine chain_app_cons (d.rng_chain (Nat.zero_le _) (by omega)) ?_ hP2ne (List.cons_ne_nil _ _) ?_ ?_
    · refine List.isChain_cons_cons.mpr ⟨d.r0_adj_x (d.j - 1) (by omega),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ h34⟩
      rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, d.HtoSeg_last (by omega) (by omega) hHrne hHrlast]
      exact (d.adj_b_x (d.j - 1) (by omega)).symm
    · rw [d.rng_last (Nat.zero_le _) (by omega)]; exact d.adj_b_x (r - 1) (by omega)
    · exact (d.r0_adj_x (r - 1) (by omega)).symm
  have hQch : Q.IsChain ctx.G.Adj :=
    chain_app_cons (isChain_reverse_of (d.HtoRng_chain hjk le_rfl d.hRj_ne d.Rj_chain d.Rj_last))
      h234 hP1ne (List.append_ne_nil_of_left_ne_nil hP2ne _)
      (by rw [List.getLast_reverse, d.HtoRng_head d.hRj_ne]; exact d.adj_z_zp.symm)
      (by rw [List.head_append_of_ne_nil hP2ne, d.rng_head (Nat.zero_le _) (by omega)]; exact d.a0_adj_z.symm)
  have hQlen : Q.length ≤ Fintype.card α := by
    have hsp := segSumLen_split (Ts := d.Ts) (lo := 0) (m := r - 1) (hi := d.j - 1)
      (Nat.zero_le _) (by omega) (by rw [d.Ts_len]; omega)
    have hstep : r - 1 + 1 = r := by omega
    rw [hstep] at hsp
    have hlen1 := d.HtoRng_len (HR := d.Rj) (hi := ctx.k) hjk le_rfl
    have hlen2 := d.rng_len (lo := 0) (hi := r - 1) (Nat.zero_le _) (by omega)
    have hlen3 := d.HtoSeg_len (H := Hr) (lo := r) (hi := d.j - 1) (by omega) (by omega) hHrlen
    simp only [Q, P1, P2, P3, P4, List.length_append, List.length_cons, List.length_reverse,
      hlen1, hlen2, hlen3]
    split_ifs at htot ⊢ <;> omega
  have hQcov : ∀ v, v ∈ Q := by
    intro v
    rcases d.mem_univ_decomp v with rfl | rfl | hvL | hvR | ⟨m, hmk, hmj, hvT⟩ | ⟨m, hmk, rfl⟩
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_reverse.mpr hvL)))))))
    · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_HR hvR))
    · by_cases hlt : m < r
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (d.mem_rng_of_T (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) (by omega) hvT)))
      · by_cases hmr : m = r
        · subst hmr
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_reverse.mpr (d.mem_HtoSeg_of_H ((hHrmem _).mpr hvT)))))))))
        · by_cases hltj : m < d.j
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_reverse.mpr (d.mem_HtoSeg_of_T (by omega) (by omega) (by omega) hvT))))))))
          · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_T (by omega) hmk le_rfl hvT))
    · by_cases hmr1 : m = r - 1
      · have hxeq : d.x m hmk = d.x (r - 1) (by omega) := by unfold x; congr 1
        rw [hxeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      · by_cases hlt1 : m < r - 1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (d.mem_rng_of_x (Nat.zero_le _) (by omega) hmk (Nat.zero_le _) hlt1)))
        · by_cases hmj1 : m = d.j - 1
          · have hxeq : d.x m hmk = d.x (d.j - 1) (by omega) := by unfold x; congr 1
            rw [hxeq]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          · by_cases hltj1 : m < d.j - 1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_reverse.mpr (d.mem_HtoSeg_of_x (by omega) hltj1 (by omega)))))))))
            · exact List.mem_append_left _ (List.mem_reverse.mpr (d.mem_HtoRng_of_x (by omega) hmk le_rfl))
  exact ctx.not_spanning_chain_of_length_le hQch hQcov hQlen

end CaseAData

namespace MinCaseAData

variable {ctx : B2Setup α}

/-- Simultaneous `w₀ ∈ T₀` avoiding `r₀, u_j`, all `a₁..a_k, b₁..b_k`, AND `HR.head` for EVERY
Ham path `HR` of `R_j` ending at `b_j`! (Used to prove `A(R_j)` is a clique!) -/
lemma universal_w0_for_all_ARj (d : MinCaseAData ctx) :
    ∃ w₀ ∈ d.T 0 (Nat.zero_le _),
      ¬ ctx.G.Adj ctx.r₀ w₀ ∧
      ¬ ctx.G.Adj w₀ d.uj ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.a r hrk)) ∧
      (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r ≤ ctx.k), ¬ ctx.G.Adj w₀ (d.b r hrk)) ∧
      (∀ {HR : List α} (hHRne : HR ≠ []) (_hHRnd : HR.Nodup) (_hHRch : HR.IsChain ctx.G.Adj)
        (_hHRmem : ∀ v, v ∈ HR ↔ v ∈ d.Rj) (_hHRlast : HR.getLast hHRne = d.b d.j d.hjk),
        ¬ ctx.G.Adj w₀ (HR.head hHRne)) := by
  classical
  by_cases hex : ∃ (HR₀ : List α) (hHR₀ne : HR₀ ≠ []),
      HR₀.Nodup ∧ HR₀.IsChain ctx.G.Adj ∧ (∀ v, v ∈ HR₀ ↔ v ∈ d.Rj) ∧
      HR₀.getLast hHR₀ne = d.b d.j d.hjk ∧ ctx.G.Adj (d.a 0 (Nat.zero_le _)) (HR₀.head hHR₀ne)
  · obtain ⟨HR₀, hHR₀ne, hHR₀nd, hHR₀ch, hHR₀mem, hHR₀last, ha0v0⟩ := hex
    by_cases hlen3 : 3 ≤ (d.T 0 (Nat.zero_le _)).length
    · have hcard : 3 ≤ (d.T 0 (Nat.zero_le _)).toFinset.card := by
        rw [List.toFinset_card_of_nodup (d.T_nodup 0 (Nat.zero_le _))]; exact hlen3
      have hne_sdiff : ((d.T 0 (Nat.zero_le _)).toFinset \ {d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)}).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hle := Finset.card_sdiff_add_card_inter (d.T 0 (Nat.zero_le _)).toFinset
          ({d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)} : Finset α)
        have hinter : ((d.T 0 (Nat.zero_le _)).toFinset ∩ {d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      obtain ⟨w₀, hw₀s⟩ := hne_sdiff
      have ⟨hw₀T, hw₀ab⟩ := Finset.mem_sdiff.mp hw₀s
      have hw₀ : w₀ ∈ d.T 0 (Nat.zero_le _) := List.mem_toFinset.mp hw₀T
      have hw₀a : w₀ ≠ d.a 0 (Nat.zero_le _) := fun h => hw₀ab (by simp [h])
      have hw₀b : w₀ ≠ d.b 0 (Nat.zero_le _) := fun h => hw₀ab (by simp [h])
      have hw₀A := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique hw₀ hw₀b
      exact ⟨w₀, hw₀, d.not_adj_r0_T (Nat.zero_le _) hw₀, fun h => d.huj_T0 w₀ hw₀ h.symm,
        fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP hw₀A hr1 hrk).2,
        fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP hw₀A hr1 hrk).1,
        fun {HR} hHRne hHRnd hHRch hHRmem hHRlast =>
          d.T0_ne_a0_not_adj_HR_head hHRne hHRnd hHRch hHRmem hHRlast hw₀ hw₀a⟩
    · have hT0_len2 : (d.T 0 (Nat.zero_le _)).length = 2 := by have := d.T0_len_ge2; omega
      exact ⟨d.b 0 (Nat.zero_le _), List.getLast_mem _,
        d.not_adj_r0_T (Nat.zero_le _) (List.getLast_mem _),
        fun h => d.huj_T0 _ (List.getLast_mem _) h.symm,
        fun r hr1 hrk => d.b0_not_adj_hamHead_of_T0_pair_a0_adj hT0_len2 hHR₀ne hHR₀nd hHR₀ch hHR₀mem hHR₀last ha0v0
          hr1 hrk (d.T_ne r hrk) (d.T_nodup r hrk) (d.T_chain r hrk)
          (fun _ _ => Iff.rfl) (fun _ => rfl) (fun heq => by unfold CaseAData.T; congr 1),
        fun r hr1 hrk => (ctx.I_R_not_adj d.hP).2 0 (by rw [d.Ts_len]; omega) r (by rw [d.Ts_len]; omega),
        fun {HR} hHRne hHRnd hHRch hHRmem hHRlast => fun h =>
          d.IL_plus_not_adj_b_lt_j hHRne hHRnd hHRch hHRmem hHRlast d.hj1 h.symm⟩
  · push Not at hex
    have ha0b0 : d.a 0 (Nat.zero_le _) ≠ d.b 0 (Nat.zero_le _) :=
      head_ne_getLast_of_nodup_len2 (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) d.T0_len_ge2
    have ha0A := mem_segHamHeads_of_clique ctx (d.T_ne 0 (Nat.zero_le _)) d.T0_clique (List.head_mem _) ha0b0
    exact ⟨d.a 0 (Nat.zero_le _), List.head_mem _, d.not_adj_r0_T (Nat.zero_le _) (List.head_mem _),
      fun h => d.huj_T0 _ (List.head_mem _) h.symm,
      fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP ha0A hr1 hrk).2,
      fun r hr1 hrk => (ctx.front_nonlast_not_adj_last_pos d.hP ha0A hr1 hrk).1,
      fun {HR} hHRne hHRnd hHRch hHRmem hHRlast => hex HR hHRne hHRnd hHRch hHRmem hHRlast⟩

/-- **Step 5A**: Every segment `T_r` with `1 ≤ r < k` and `r ≠ j` is a clique! -/
lemma T_clique_mid (d : MinCaseAData ctx) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r < ctx.k) (hrj : r ≠ d.j) :
    ctx.G.IsClique ((d.T r (by omega)).toFinset : Set α) := by
  classical
  obtain ⟨w₀, hw₀T0, hw₀r0, hw₀zp, hw₀uj, hw₀a, hw₀b, hw₀Hr, _⟩ :=
    d.universal_dual_MIS d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
  have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
    hw₀T0 hw₀r0 hw₀zp hw₀a
  let f : Fin ctx.k → α := fun i => d.a (i.1 + 1) (by omega)
  let I : Finset α := insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image f)))
  have har_mem : d.a r (by omega) ∈ I := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩)))
    dsimp only [f]; unfold CaseAData.a CaseAData.T; congr 2; omega
  have hAcl : ctx.G.IsClique (ctx.segHamHeads (d.T r (by omega)) (d.b r (by omega)) : Set α) := by
    refine isClique_of_avoid_MIS_erase ctx hIL_ind hIL_card har_mem ?_ ?_
    · intro u hu huI
      have ⟨huT, _, _⟩ := ctx.mem_segHamHeads.mp hu
      have ⟨hune, huI'⟩ := Finset.mem_erase.mp huI
      rcases Finset.mem_insert.mp huI' with rfl | hu1
      · exact (d.T_not_X_ne_r0 (by omega) huT).2 rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact d.T_disj (Nat.zero_le _) (by omega) (by omega) hw₀T0 huT
        · rcases Finset.mem_insert.mp hu2 with rfl | himg
          · exact d.T_disj d.hjk (by omega) hrj.symm
              (by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))) huT
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
            by_cases hir : i.1 + 1 = r
            · have heq : d.a (i.1 + 1) (by omega) = d.a r (by omega) := by unfold CaseAData.a CaseAData.T; congr 2
              rw [heq] at hi; exact hune hi.symm
            · exact d.T_disj (by omega) (by omega) hir (List.head_mem _) (hi ▸ huT)
    · intro u hu w hw
      have ⟨huT, _, Hr, hHrne, hHrnd, hHrch, hHrmem, hHrh, hHrl⟩ := ctx.mem_segHamHeads.mp hu
      have ⟨hwne, hwI⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hwI with rfl | hw1
      · intro h; exact d.not_adj_r0_T (by omega) huT h.symm
      · rcases Finset.mem_insert.mp hw1 with rfl | hw2
        · intro h; exact hw₀Hr r hr1 (by omega) hrj hHrne hHrnd hHrch hHrmem hHrl (hHrh.symm ▸ h.symm)
        · rcases Finset.mem_insert.mp hw2 with rfl | himg
          · intro h
            exact d.IL_plus_not_adj_hamHead_ne_j d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
              hr1 (by omega) hrj hHrne hHrnd hHrch hHrmem hHrl (hHrh.symm ▸ h.symm)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
            have hne_ir : i.1 + 1 ≠ r := fun heq => by
              apply hwne; unfold CaseAData.a CaseAData.T; congr 2
            by_cases hilt : i.1 + 1 < r
            · intro h
              exact d.hamHead_not_adj_hamHead (by omega) hilt (by omega)
                (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
                hHrne hHrnd hHrch hHrmem hHrl (hHrh.symm ▸ h.symm)
            · intro h
              exact d.hamHead_not_adj_hamHead hr1 (by omega) (by omega)
                hHrne hHrnd hHrch hHrmem hHrl
                (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl (hHrh.symm ▸ h)
  refine clique_of_segHamHeads_clique_and_adj_last ctx (d.T_ne r (by omega)) (d.T_nodup r (by omega))
    (d.T_chain r (by omega)) hAcl (fun v hv => ?_)
  by_contra hv_not_br
  have ⟨hvT, hvneb, Hr, hHrne, hHrnd, hHrch, hHrmem, hHrh, hHrl⟩ := ctx.mem_segHamHeads.mp hv
  -- Construct `(k + 4)`-independent set `J` (`J(r, v)` if `j < r`, `J_left(r, v)` if `r < j`)!
  let mid : α := if d.j < r then d.zp else d.uj
  let g : Fin ctx.k → α := fun i =>
    if h : i.1 + 1 < r then d.a (i.1 + 1) (by omega) else d.b (i.1 + 1) (by omega)
  let J : Finset α := insert ctx.r₀ (insert w₀ (insert mid (insert v (Finset.univ.image g))))
  have hg_mem_T : ∀ i : Fin ctx.k, g i ∈ d.T (i.1 + 1) (by omega) := fun i => by
    dsimp only [g]; split_ifs
    · exact List.head_mem _
    · exact List.getLast_mem _
  have hg_inj : Function.Injective g := fun i₁ i₂ heq => by
    by_contra hne
    exact d.T_disj (by omega) (by omega) (fun h => hne (Fin.ext (by omega)))
      (hg_mem_T i₁) (heq ▸ hg_mem_T i₂)
  have hv_not_img : v ∉ Finset.univ.image g := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    by_cases hir : i.1 + 1 = r
    · have hge : g i = d.b r (by omega) := by
        dsimp only [g]; split_ifs; omega; unfold CaseAData.b CaseAData.T; congr 2
      rw [hge] at hi; exact hvneb hi.symm
    · exact d.T_disj (by omega) (by omega) hir (hg_mem_T i) (hi ▸ hvT)
  have hmid_Tj : mid ∈ d.T d.j d.hjk := by
    dsimp only [mid]; split_ifs
    · rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))
    · rw [d.Tj_split]; exact List.mem_append_left _ (List.getLast_mem _)
  have hmid_not_mem : mid ∉ insert v (Finset.univ.image g) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | himg
    · exact d.T_disj d.hjk (by omega) hrj.symm hmid_Tj (heq ▸ hvT)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
      by_cases hij : i.1 + 1 = d.j
      · dsimp only [mid] at hi; split_ifs at hi with hlt
        · have hgi : g i = d.a d.j d.hjk := by
            dsimp only [g]; split_ifs; unfold CaseAData.a CaseAData.T; congr 2; omega
          rw [hgi, ← d.Lj_head] at hi
          exact d.Lj_disj_Rj (List.head_mem d.hLj_ne) (hi.symm ▸ List.head_mem d.hRj_ne)
        · have hgi : g i = d.b d.j d.hjk := by
            dsimp only [g]; split_ifs; omega; unfold CaseAData.b CaseAData.T; congr 2
          rw [hgi, ← d.Rj_last] at hi
          exact d.Lj_disj_Rj (List.getLast_mem _) (hi.symm ▸ List.getLast_mem _)
      · exact d.T_disj (by omega) d.hjk hij (hg_mem_T i) (hi ▸ hmid_Tj)
  have hw0_not_mem : w₀ ∉ insert mid (insert v (Finset.univ.image g)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 (heq ▸ hmid_Tj)
    · rcases Finset.mem_insert.mp hm1 with heq | himg
      · exact d.T_disj (Nat.zero_le _) (by omega) (by omega) hw₀T0 (heq ▸ hvT)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
        exact d.T_disj (by omega) (Nat.zero_le _) (by omega) (hg_mem_T i) (hi ▸ hw₀T0)
  have hr0_not_mem : ctx.r₀ ∉ insert w₀ (insert mid (insert v (Finset.univ.image g))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm1
    · exact (d.T_not_X_ne_r0 (Nat.zero_le _) hw₀T0).2 heq.symm
    · rcases Finset.mem_insert.mp hm1 with heq | hm2
      · exact (d.T_not_X_ne_r0 d.hjk hmid_Tj).2 heq.symm
      · rcases Finset.mem_insert.mp hm2 with heq | himg
        · exact (d.T_not_X_ne_r0 (by omega) hvT).2 heq.symm
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          exact (d.T_not_X_ne_r0 (by omega) (hg_mem_T i)).2 hi
  have hJcard : J.card = ctx.k + 4 := by
    rw [Finset.card_insert_of_notMem hr0_not_mem, Finset.card_insert_of_notMem hw0_not_mem,
      Finset.card_insert_of_notMem hmid_not_mem, Finset.card_insert_of_notMem hv_not_img,
      Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hnot_w0_mid : ¬ ctx.G.Adj w₀ mid := by dsimp only [mid]; split_ifs <;> assumption
  have hnot_w0_v : ¬ ctx.G.Adj w₀ v :=
    hHrh ▸ hw₀Hr r hr1 (by omega) hrj hHrne hHrnd hHrch hHrmem hHrl
  have hnot_w0_g : ∀ i : Fin ctx.k, ¬ ctx.G.Adj w₀ (g i) := fun i => by
    dsimp only [g]; split_ifs
    · exact hw₀a (i.1 + 1) (by omega) (by omega)
    · exact hw₀b (i.1 + 1) (by omega) (by omega)
  have hnot_mid_v : ¬ ctx.G.Adj mid v := by
    dsimp only [mid]; split_ifs with hlt
    · exact hHrh ▸ d.IL_plus_not_adj_hamHead_ne_j d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
        hr1 (by omega) hrj hHrne hHrnd hHrch hHrmem hHrl
    · exact hHrh ▸ d.uj_not_adj_hamHead_lt_j hr1 (by omega) hHrne hHrnd hHrch hHrmem hHrl
  have hnot_mid_g : ∀ i : Fin ctx.k, ¬ ctx.G.Adj mid (g i) := fun i => by
    dsimp only [mid, g]; split_ifs with hjr hir
    · by_cases hij : i.1 + 1 = d.j
      · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
        rw [heq]; exact d.IL_plus_not_adj_aj d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
      · exact d.IL_plus_not_adj_hamHead_ne_j d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
          (by omega) (by omega) hij (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
    · by_cases hik : i.1 + 1 < ctx.k
      · exact d.no_opp_end_cycle_Rj (by omega) hik d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
      · have heq : d.b (i.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
        rw [heq]
        exact d.IL_plus_not_adj_Tk_end (by omega) d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
          (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
    · exact d.uj_not_adj_hamHead_lt_j (by omega) (by omega) (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
    · exact d.uj_not_adj_b (by omega)
  have hnot_v_g : ∀ i : Fin ctx.k, ¬ ctx.G.Adj v (g i) := fun i => by
    dsimp only [g]; split_ifs with hir
    · intro h
      exact d.hamHead_not_adj_hamHead (by omega) hir (by omega)
        (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
        hHrne hHrnd hHrch hHrmem hHrl (hHrh.symm ▸ h.symm)
    · by_cases heq : i.1 + 1 = r
      · have hbe : d.b (i.1 + 1) (by omega) = d.b r (by omega) := by unfold CaseAData.b CaseAData.T; congr 2
        rw [hbe]; exact hv_not_br
      · by_cases hik : i.1 + 1 < ctx.k
        · exact hHrh ▸ d.no_opp_end_cycle_Tp hr1 (by omega) hik hHrne hHrnd hHrch hHrmem hHrl
        · have hbe : d.b (i.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
          rw [hbe]
          exact hHrh ▸ d.Q_ap_bk_gen hr1 hrk hHrne hHrnd hHrch hHrmem hHrl
            (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
  have hnot_g_g : ∀ i₁ i₂ : Fin ctx.k, ¬ ctx.G.Adj (g i₁) (g i₂) := by
    have haux : ∀ i₁ i₂ : Fin ctx.k, i₁.1 + 1 < r → ¬ (i₂.1 + 1 < r) → ¬ ctx.G.Adj (d.a (i₁.1 + 1) (by omega)) (d.b (i₂.1 + 1) (by omega)) := by
      intro i₁ i₂ h1 h2
      by_cases hik : i₂.1 + 1 < ctx.k
      · exact d.no_opp_end_cycle_Tp (by omega) (by omega) hik
          (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
      · have hbe : d.b (i₂.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
        rw [hbe]
        exact d.Q_ap_bk_gen (by omega) (by omega) (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
          (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
    intro i₁ i₂; dsimp only [g]; split_ifs with h1 h2 h2
    · exact (ctx.I_L_not_adj d.hP).2 (i₁.1 + 1) (by rw [d.Ts_len]; omega) (i₂.1 + 1) (by rw [d.Ts_len]; omega)
    · exact haux i₁ i₂ h1 h2
    · intro h; exact haux i₂ i₁ h2 h1 h.symm
    · exact (ctx.I_R_not_adj d.hP).2 (i₁.1 + 1) (by rw [d.Ts_len]; omega) (i₂.1 + 1) (by rw [d.Ts_len]; omega)
  have hJind : ctx.G.IsIndepSet (J : Set α) := by
    intro x hx y hy _ hadj
    rw [Finset.mem_coe] at hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact ctx.G.loopless.irrefl _ hadj
    · rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · exact hw₀r0 hadj
      · rcases Finset.mem_insert.mp hy2 with rfl | hy3
        · exact d.not_adj_r0_T d.hjk hmid_Tj hadj
        · rcases Finset.mem_insert.mp hy3 with rfl | hy4
          · exact d.not_adj_r0_T (by omega) hvT hadj
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact d.not_adj_r0_T (by omega) (hg_mem_T i) hadj
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hw₀r0 hadj.symm
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact d.not_adj_r0_T d.hjk hmid_Tj hadj.symm
        · rcases Finset.mem_insert.mp hx3 with rfl | hx4
          · exact d.not_adj_r0_T (by omega) hvT hadj.symm
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact d.not_adj_r0_T (by omega) (hg_mem_T i) hadj.symm
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;>
      rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · exact ctx.G.loopless.irrefl _ hadj
      · rcases Finset.mem_insert.mp hy2 with rfl | hy3
        · exact hnot_w0_mid hadj
        · rcases Finset.mem_insert.mp hy3 with rfl | hy4
          · exact hnot_w0_v hadj
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact hnot_w0_g i hadj
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact hnot_w0_mid hadj.symm
        · rcases Finset.mem_insert.mp hx3 with rfl | hx4
          · exact hnot_w0_v hadj.symm
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact hnot_w0_g i hadj.symm
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3 <;>
        rcases Finset.mem_insert.mp hy2 with rfl | hy3
        · exact ctx.G.loopless.irrefl _ hadj
        · rcases Finset.mem_insert.mp hy3 with rfl | hy4
          · exact hnot_mid_v hadj
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact hnot_mid_g i hadj
        · rcases Finset.mem_insert.mp hx3 with rfl | hx4
          · exact hnot_mid_v hadj.symm
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact hnot_mid_g i hadj.symm
        · rcases Finset.mem_insert.mp hx3 with rfl | hx4 <;>
          rcases Finset.mem_insert.mp hy3 with rfl | hy4
          · exact ctx.G.loopless.irrefl _ hadj
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact hnot_v_g i hadj
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact hnot_v_g i hadj.symm
          · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx4
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy4
            exact hnot_g_g i₁ i₂ hadj
  have hle := ctx.hα J hJind
  omega

/-- **Step 5B**: Every segment `T_r` with `0 ≤ r ≤ k` and `r ≠ j` is a clique! -/
lemma T_clique_ne_j (d : MinCaseAData ctx) {r : ℕ} (hrk : r ≤ ctx.k) (hrj : r ≠ d.j) :
    ctx.G.IsClique ((d.T r hrk).toFinset : Set α) := by
  by_cases hr0 : r = 0
  · subst hr0; exact d.T0_clique
  · by_cases hrkeq : r = ctx.k
    · subst hrkeq; exact d.Tk_clique (by have := d.hjk; omega)
    · exact d.T_clique_mid (by omega) (by omega) hrj

/-- **Step 5C**: `R_j` is unconditionally a clique (for BOTH `j < k` and `j = k`)! -/
lemma Rj_clique (d : MinCaseAData ctx) :
    ctx.G.IsClique (d.Rj.toFinset : Set α) := by
  classical
  by_cases hjk_eq : d.j = ctx.k
  · exact d.Rk_clique hjk_eq
  · have hjk_lt : d.j < ctx.k := by have := d.hjk; omega
    obtain ⟨w₀, hw₀T0, hw₀r0, _, hw₀a, hw₀b, hw₀HR⟩ := d.universal_w0_for_all_ARj
    have ⟨hIL_ind, hIL_card⟩ := d.IL_star_indep d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last
      hw₀T0 hw₀r0 (hw₀HR d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) d.Rj_last) hw₀a
    let f : Fin ctx.k → α := fun i => d.a (i.1 + 1) (by omega)
    let I : Finset α := insert ctx.r₀ (insert w₀ (insert d.zp (Finset.univ.image f)))
    have hzp_mem : d.zp ∈ I := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hAcl : ctx.G.IsClique (ctx.segHamHeads d.Rj (d.Rj.getLast d.hRj_ne) : Set α) := by
      refine isClique_of_avoid_MIS_erase ctx hIL_ind hIL_card hzp_mem ?_ ?_
      · intro u hu huI
        have ⟨huR, _, _⟩ := ctx.mem_segHamHeads.mp hu
        have ⟨hune, huI'⟩ := Finset.mem_erase.mp huI
        have huTj : u ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ huR)
        rcases Finset.mem_insert.mp huI' with rfl | hu1
        · exact ctx.r₀_not_mem_U (d.Rj_mem_U huR)
        · rcases Finset.mem_insert.mp hu1 with rfl | hu2
          · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 huTj
          · rcases Finset.mem_insert.mp hu2 with rfl | himg
            · exact hune rfl
            · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
              by_cases hij : i.1 + 1 = d.j
              · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
                rw [heq, ← d.Lj_head] at hi
                exact d.Lj_disj_Rj (List.head_mem _) (hi ▸ huR)
              · exact d.T_disj (by omega) d.hjk hij (List.head_mem _) (hi ▸ huTj)
      · intro u hu w hw
        have ⟨huR, _, HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := ctx.mem_segHamHeads.mp hu
        have hHRl' : HR.getLast hHRne = d.b d.j d.hjk := hHRl.trans d.Rj_last
        have ⟨hwne, hwI⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwI with rfl | hw1
        · intro h; exact (ctx.mem_U.mp (d.Rj_mem_U huR)).1 ((ctx.hNr₀ u).mp h.symm)
        · rcases Finset.mem_insert.mp hw1 with rfl | hw2
          · intro h; exact hw₀HR hHRne hHRnd hHRch hHRmem hHRl' (hHRh.symm ▸ h.symm)
          · rcases Finset.mem_insert.mp hw2 with rfl | himg
            · exact (hwne rfl).elim
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
              by_cases hij : i.1 + 1 = d.j
              · have heq : d.a (i.1 + 1) (by omega) = d.a d.j d.hjk := by unfold CaseAData.a CaseAData.T; congr 2
                rw [heq]; exact hHRh ▸ d.IL_plus_not_adj_aj hHRne hHRnd hHRch hHRmem hHRl'
              · exact hHRh ▸ d.IL_plus_not_adj_hamHead_ne_j hHRne hHRnd hHRch hHRmem hHRl'
                  (by omega) (by omega) hij (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
    refine clique_of_segHamHeads_clique_and_adj_last ctx d.hRj_ne d.Rj_nodup d.Rj_chain hAcl (fun v hv => ?_)
    by_contra hv_not_bj
    have ⟨hvR, hvneb, HR, hHRne, hHRnd, hHRch, hHRmem, hHRh, hHRl⟩ := ctx.mem_segHamHeads.mp hv
    have hHRl' : HR.getLast hHRne = d.b d.j d.hjk := hHRl.trans d.Rj_last
    have hv_not_bj' : ¬ ctx.G.Adj v (d.b d.j d.hjk) := by rwa [← d.Rj_last]
    have hvneb' : v ≠ d.b d.j d.hjk := by rwa [← d.Rj_last]
    -- Construct `J_{R_j}(v) = {r₀, w₀, a_j, v} ∪ {a₁..a_{j-1}, b_j..b_k}` (size `k + 4`)!
    let g : Fin ctx.k → α := fun i =>
      if h : i.1 + 1 < d.j then d.a (i.1 + 1) (by omega) else d.b (i.1 + 1) (by omega)
    let J : Finset α := insert ctx.r₀ (insert w₀ (insert (d.a d.j d.hjk) (insert v (Finset.univ.image g))))
    have hg_mem_T : ∀ i : Fin ctx.k, g i ∈ d.T (i.1 + 1) (by omega) := fun i => by
      dsimp only [g]; split_ifs
      · exact List.head_mem _
      · exact List.getLast_mem _
    have hg_inj : Function.Injective g := fun i₁ i₂ heq => by
      by_contra hne
      exact d.T_disj (by omega) (by omega) (fun h => hne (Fin.ext (by omega)))
        (hg_mem_T i₁) (heq ▸ hg_mem_T i₂)
    have hvTj : v ∈ d.T d.j d.hjk := by rw [d.Tj_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hvR)
    have hv_not_img : v ∉ Finset.univ.image g := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      by_cases hij : i.1 + 1 = d.j
      · have hgi : g i = d.b d.j d.hjk := by
          dsimp only [g]; split_ifs; omega; unfold CaseAData.b CaseAData.T; congr 2
        rw [hgi] at hi; exact hvneb' hi.symm
      · exact d.T_disj (by omega) d.hjk hij (hg_mem_T i) (hi ▸ hvTj)
    have haj_not_mem : d.a d.j d.hjk ∉ insert v (Finset.univ.image g) := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | himg
      · rw [← d.Lj_head] at heq; exact d.Lj_disj_Rj (List.head_mem _) (heq ▸ hvR)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
        by_cases hij : i.1 + 1 = d.j
        · have hgi : g i = d.b d.j d.hjk := by
            dsimp only [g]; split_ifs; omega; unfold CaseAData.b CaseAData.T; congr 2
          rw [hgi, ← d.Lj_head, ← d.Rj_last] at hi
          exact d.Lj_disj_Rj (List.head_mem _) (hi.symm ▸ List.getLast_mem _)
        · exact d.T_disj (by omega) d.hjk hij (hg_mem_T i) (hi ▸ List.head_mem _)
    have hw0_not_mem : w₀ ∉ insert (d.a d.j d.hjk) (insert v (Finset.univ.image g)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm1
      · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 (heq ▸ List.head_mem _)
      · rcases Finset.mem_insert.mp hm1 with heq | himg
        · exact d.T_disj (Nat.zero_le _) d.hjk (by have := d.hj1; omega) hw₀T0 (heq ▸ hvTj)
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          exact d.T_disj (by omega) (Nat.zero_le _) (by omega) (hg_mem_T i) (hi ▸ hw₀T0)
    have hr0_not_mem : ctx.r₀ ∉ insert w₀ (insert (d.a d.j d.hjk) (insert v (Finset.univ.image g))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm1
      · exact (d.T_not_X_ne_r0 (Nat.zero_le _) hw₀T0).2 heq.symm
      · rcases Finset.mem_insert.mp hm1 with heq | hm2
        · exact (d.T_not_X_ne_r0 d.hjk (List.head_mem _)).2 heq.symm
        · rcases Finset.mem_insert.mp hm2 with heq | himg
          · exact (d.T_not_X_ne_r0 d.hjk hvTj).2 heq.symm
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
            exact (d.T_not_X_ne_r0 (by omega) (hg_mem_T i)).2 hi
    have hJcard : J.card = ctx.k + 4 := by
      rw [Finset.card_insert_of_notMem hr0_not_mem, Finset.card_insert_of_notMem hw0_not_mem,
        Finset.card_insert_of_notMem haj_not_mem, Finset.card_insert_of_notMem hv_not_img,
        Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hnot_aj_bj : ¬ ctx.G.Adj (d.a d.j d.hjk) (d.b d.j d.hjk) := by
      have hq := d.Q_pjq_gen d.hj1 le_rfl le_rfl d.hjk
        (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
        (fun hlt => by omega) (fun hlt => by omega)
        d.hRj_ne d.Rj_nodup d.Rj_chain (fun _ => Iff.rfl) rfl (fun hlt => by omega)
        (d.T_ne 0 (Nat.zero_le _)) (d.T_nodup 0 (Nat.zero_le _)) (d.T_chain 0 (Nat.zero_le _))
        (fun hlt => by omega) (fun hlt => by omega)
      simpa only [lt_self_iff_false, ↓reduceIte, d.Rj_last] using hq
    have hnot_aj_g : ∀ i : Fin ctx.k, ¬ ctx.G.Adj (d.a d.j d.hjk) (g i) := fun i => by
      dsimp only [g]; split_ifs with hij
      · exact (ctx.I_L_not_adj d.hP).2 d.j (by rw [d.Ts_len]; have := d.hjk; omega) (i.1 + 1) (by rw [d.Ts_len]; omega)
      · by_cases heq : i.1 + 1 = d.j
        · have hbe : d.b (i.1 + 1) (by omega) = d.b d.j d.hjk := by unfold CaseAData.b CaseAData.T; congr 2
          rw [hbe]; exact hnot_aj_bj
        · by_cases hik : i.1 + 1 < ctx.k
          · exact d.no_opp_end_cycle_Tp d.hj1 (by omega) hik
              (d.T_ne d.j d.hjk) (d.T_nodup d.j d.hjk) (d.T_chain d.j d.hjk) (fun _ => Iff.rfl) rfl
          · have hbe : d.b (i.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
            rw [hbe]
            exact d.Q_ap_bk_gen d.hj1 hjk_lt (d.T_ne d.j d.hjk) (d.T_nodup d.j d.hjk) (d.T_chain d.j d.hjk)
              (fun _ => Iff.rfl) rfl (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
    have hnot_v_g : ∀ i : Fin ctx.k, ¬ ctx.G.Adj v (g i) := fun i => by
      dsimp only [g]; split_ifs with hij
      · exact hHRh ▸ d.IL_plus_not_adj_hamHead_ne_j hHRne hHRnd hHRch hHRmem hHRl'
          (by omega) (by omega) (by omega) (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
      · by_cases heq : i.1 + 1 = d.j
        · have hbe : d.b (i.1 + 1) (by omega) = d.b d.j d.hjk := by unfold CaseAData.b CaseAData.T; congr 2
          rw [hbe]; exact hv_not_bj'
        · by_cases hik : i.1 + 1 < ctx.k
          · exact hHRh ▸ d.no_opp_end_cycle_Rj (by omega) hik hHRne hHRnd hHRch hHRmem hHRl'
          · have hbe : d.b (i.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
            rw [hbe]
            exact hHRh ▸ d.IL_plus_not_adj_Tk_end hjk_lt hHRne hHRnd hHRch hHRmem hHRl'
              (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
    have hnot_g_g : ∀ i₁ i₂ : Fin ctx.k, ¬ ctx.G.Adj (g i₁) (g i₂) := by
      have haux : ∀ i₁ i₂ : Fin ctx.k, i₁.1 + 1 < d.j → ¬ (i₂.1 + 1 < d.j) →
          ¬ ctx.G.Adj (d.a (i₁.1 + 1) (by omega)) (d.b (i₂.1 + 1) (by omega)) := by
        intro i₁ i₂ h1 h2
        by_cases hik : i₂.1 + 1 < ctx.k
        · exact d.no_opp_end_cycle_Tp (by omega) (by omega) hik
            (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
        · have hbe : d.b (i₂.1 + 1) (by omega) = d.b ctx.k le_rfl := by unfold CaseAData.b CaseAData.T; congr 2; omega
          rw [hbe]
          exact d.Q_ap_bk_gen (by omega) (by omega) (d.T_ne _ _) (d.T_nodup _ _) (d.T_chain _ _) (fun _ => Iff.rfl) rfl
            (d.T_ne ctx.k le_rfl) (d.T_nodup ctx.k le_rfl) (d.T_chain ctx.k le_rfl) (fun _ => Iff.rfl)
      intro i₁ i₂; dsimp only [g]; split_ifs with h1 h2 h2
      · exact (ctx.I_L_not_adj d.hP).2 (i₁.1 + 1) (by rw [d.Ts_len]; omega) (i₂.1 + 1) (by rw [d.Ts_len]; omega)
      · exact haux i₁ i₂ h1 h2
      · intro h; exact haux i₂ i₁ h2 h1 h.symm
      · exact (ctx.I_R_not_adj d.hP).2 (i₁.1 + 1) (by rw [d.Ts_len]; omega) (i₂.1 + 1) (by rw [d.Ts_len]; omega)
    have hJind : ctx.G.IsIndepSet (J : Set α) := by
      intro x hx y hy _ hadj
      rw [Finset.mem_coe] at hx hy
      rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact ctx.G.loopless.irrefl _ hadj
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact hw₀r0 hadj
        · rcases Finset.mem_insert.mp hy2 with rfl | hy3
          · exact d.not_adj_r0_T d.hjk (List.head_mem _) hadj
          · rcases Finset.mem_insert.mp hy3 with rfl | hy4
            · exact d.not_adj_r0_T d.hjk hvTj hadj
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact d.not_adj_r0_T (by omega) (hg_mem_T i) hadj
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hw₀r0 hadj.symm
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · exact d.not_adj_r0_T d.hjk (List.head_mem _) hadj.symm
          · rcases Finset.mem_insert.mp hx3 with rfl | hx4
            · exact d.not_adj_r0_T d.hjk hvTj hadj.symm
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact d.not_adj_r0_T (by omega) (hg_mem_T i) hadj.symm
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;>
        rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact ctx.G.loopless.irrefl _ hadj
        · rcases Finset.mem_insert.mp hy2 with rfl | hy3
          · exact hw₀a d.j d.hj1 d.hjk hadj
          · rcases Finset.mem_insert.mp hy3 with rfl | hy4
            · exact hw₀HR hHRne hHRnd hHRch hHRmem hHRl' (hHRh.symm ▸ hadj)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4
              dsimp only [g] at hadj; split_ifs at hadj
              · exact hw₀a _ (by omega) (by omega) hadj
              · exact hw₀b _ (by omega) (by omega) hadj
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3
          · exact hw₀a d.j d.hj1 d.hjk hadj.symm
          · rcases Finset.mem_insert.mp hx3 with rfl | hx4
            · exact hw₀HR hHRne hHRnd hHRch hHRmem hHRl' (hHRh.symm ▸ hadj.symm)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4
              dsimp only [g] at hadj; split_ifs at hadj
              · exact hw₀a _ (by omega) (by omega) hadj.symm
              · exact hw₀b _ (by omega) (by omega) hadj.symm
        · rcases Finset.mem_insert.mp hx2 with rfl | hx3 <;>
          rcases Finset.mem_insert.mp hy2 with rfl | hy3
          · exact ctx.G.loopless.irrefl _ hadj
          · rcases Finset.mem_insert.mp hy3 with rfl | hy4
            · exact d.IL_plus_not_adj_aj hHRne hHRnd hHRch hHRmem hHRl' (hHRh.symm ▸ hadj.symm)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact hnot_aj_g i hadj
          · rcases Finset.mem_insert.mp hx3 with rfl | hx4
            · exact d.IL_plus_not_adj_aj hHRne hHRnd hHRch hHRmem hHRl' (hHRh.symm ▸ hadj)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact hnot_aj_g i hadj.symm
          · rcases Finset.mem_insert.mp hx3 with rfl | hx4 <;>
            rcases Finset.mem_insert.mp hy3 with rfl | hy4
            · exact ctx.G.loopless.irrefl _ hadj
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy4; exact hnot_v_g i hadj
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4; exact hnot_v_g i hadj.symm
            · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx4
              obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy4
              exact hnot_g_g i₁ i₂ hadj
    have hle := ctx.hα J hJind
    omega

end MinCaseAData

end Step5

end WOW199
