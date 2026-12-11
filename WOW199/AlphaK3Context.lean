/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.BigalkeJungContraction

/-!
# Subcase B2 Shared Interface & Path Engine (`WOW199.AlphaK3Context`)

Shared foundation for the `α(G) ≤ κ(G) + 3` closure (imported by `AlphaK3Base`,
`AlphaK3Subcases`, `AlphaK3CaseB`, `AlphaK3CaseACore`, `AlphaK3CaseA`, and `AlphaK3Main`):

1. **Section 0**: `nonCliqueCompNbhd` and reusable `List` / `IsChain` / `interleave` lemmas.
2. **Section 1**: `B2Setup`, `IsValidPath`, `Ystar`, `U`, `s`, `segHamHeads`, and automatic
   `Nodup` spanning-chain / valid-path constructors.
3. **Section 2**: Vertex-connectivity neighborhood bounds (`cut_neighborhood_ge_k`,
   `deg_ge_k_of_not_mem_X`), `Ystar_adj_all_X`, and cardinality bounds.
4. **Section 3**: `splitByX_spec`, `splitByX_reverse`, independent-end sets (`I_R_indep`,
   `I_L_indep`), and Formulas F1 (`not_adj_head0_last_pos`, `not_adj_head0_head_pos`).
5. **Section 4**: Path rerouting engine (`reorder_seg_adj`, `reorder_seg`, `reorder_front`,
   `front_nonlast_not_adj_last_pos`, `rotate_at_x`, `rotate_back_at_x`).
6. **Section 5**: `ham_cycle_tail_clique` (`HAM-CYCLE-TAIL-CLIQUE`), `ham_cycle_segHamHeads_eq`,
   and `nonclique_seg_dichotomy`.
7. **Section 6**: Component partition on cuts `S ⊇ X_G` avoiding `Ystar`, `comp_cut_X_bound`,
   and `double_count_kill_cut` (Theorem B2.2).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: `nonCliqueCompNbhd` & Reusable List / Chain / `interleave` Infrastructure -/

/-- The finset of **non-clique** connected components of `G - S` adjacent to `x`. -/
noncomputable def nonCliqueCompNbhd {α : Type*} [Fintype α]
    (G : SimpleGraph α) (S : Finset α) (x : α) :
    Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  open scoped Classical in
  (compNbhd G S x).filter (fun c =>
    ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c})

@[simp]
lemma mem_nonCliqueCompNbhd {α : Type*} [Fintype α]
    {G : SimpleGraph α} {S : Finset α} {x : α}
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} :
    c ∈ nonCliqueCompNbhd G S x ↔
      adjComp G S x c ∧ ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
        (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c} := by
  classical
  simp [nonCliqueCompNbhd]

lemma isChain_cons_of_head {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (ha : R a (L.head hL)) (hch : L.IsChain R) :
    (a :: L).IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mpr ⟨ha, hch⟩

lemma isChain_cons_head_tail {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (h : (a :: L).IsChain R) :
    R a (L.head hL) ∧ L.IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mp h

lemma exists_adj_in_chain_of_len_ge_two {β : Type*} {G : SimpleGraph β}
    {L : List β} (hch : L.IsChain G.Adj) (hlen : 2 ≤ L.length) {u : β} (hu : u ∈ L) :
    ∃ z ∈ L, G.Adj u z := by
  induction L with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b s =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
      rcases List.mem_cons.mp hu with hua | hut
      · subst hua; exact ⟨b, List.mem_cons_of_mem u List.mem_cons_self, hab⟩
      · cases s with
        | nil =>
          have hub : u = b := by simpa using hut
          subst hub
          exact ⟨a, List.mem_cons_self, hab.symm⟩
        | cons _ _ =>
          obtain ⟨z, hz, huz⟩ := ih hrest (by simp) hut
          exact ⟨z, List.mem_cons_of_mem a hz, huz⟩

lemma head_ne_getLast_of_nodup_len2 {β : Type*} {L : List β} (hL : L ≠ [])
    (hnd : L.Nodup) (hlen : 2 ≤ L.length) : L.head hL ≠ L.getLast hL := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b s =>
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b s)]
      intro heq
      exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getLast_mem (List.cons_ne_nil b s))

lemma nodup_of_card_toFinset_ge_length {β : Type*} [DecidableEq β]
    {L : List β} (h : L.length ≤ L.toFinset.card) : L.Nodup := by
  have hcard : L.toFinset.card = L.length := le_antisymm (List.toFinset_card_le L) h
  have hdedup : L.dedup.length = L.length := by rw [← List.card_toFinset, hcard]
  rw [← (List.dedup_sublist L).eq_of_length hdedup]
  exact List.nodup_dedup L

lemma interleave_ne_nil_head_last {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ []) :
    ∃ hI : interleave Ts xs ≠ [],
      (interleave Ts xs).head hI = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      (interleave Ts xs).getLast hI =
        (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil => exact ⟨hne T List.mem_cons_self, rfl, rfl⟩
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hT : T ≠ [] := hne T List.mem_cons_self
      obtain ⟨hIr, _, hIl⟩ := ih hlen (fun S hS => hne S (List.mem_cons_of_mem T hS))
      have hI : interleave (T :: Tt) (x :: xt) ≠ [] := by
        simp only [interleave]; exact List.append_ne_nil_of_left_ne_nil hT _
      refine ⟨hI, ?_, ?_⟩
      · simp only [interleave, List.head_append_of_ne_nil hT, List.getElem_cons_zero]
      · simp only [interleave, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons hIr, List.length_cons, List.getElem_cons_succ]
        exact hIl

lemma interleave_nodup_props {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hnd : (interleave Ts xs).Nodup) :
    xs.Nodup ∧
    (∀ i (hi : i < Ts.length), Ts[i].Nodup) ∧
    (∀ i (hi : i < Ts.length) j (hj : j < Ts.length), i ≠ j → ∀ u ∈ Ts[i], u ∉ Ts[j]) ∧
    (∀ T ∈ Ts, ∀ x ∈ xs, x ∉ T) := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil =>
        refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
        · intro i hi; have : i = 0 := by simp at hi; omega
          subst this; simpa [interleave] using hnd
        · intro i hi j hj hne; simp at hi hj; omega
        · intro _ _ x hx; exact (List.not_mem_nil hx).elim
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave] at hnd
      have ⟨hTnd, hxrest, hdisj⟩ := List.nodup_append.mp hnd
      have ⟨hx_notrest, hrest_nd⟩ := List.nodup_cons.mp hxrest
      have ⟨hxt_nd, hTt_nd, hTt_disj, hTt_x⟩ := ih hlen hrest_nd
      refine ⟨List.nodup_cons.mpr ⟨fun h => hx_notrest ((mem_interleave hlen x).mpr (Or.inr h)), hxt_nd⟩,
        ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hTnd
        | succ m => simpa using hTt_nd m (by simp at hi; omega)
      · intro i hi j hj hne u hu
        cases i with
        | zero =>
          cases j with
          | zero => exact (hne rfl).elim
          | succ m =>
            intro hum
            exact hdisj u hu u (List.mem_cons_of_mem x ((mem_interleave hlen u).mpr
              (Or.inl ⟨Tt[m]'(by simp at hj; omega), List.getElem_mem _, hum⟩))) rfl
        | succ m =>
          cases j with
          | zero =>
            intro huT
            exact hdisj u huT u (List.mem_cons_of_mem x ((mem_interleave hlen u).mpr
              (Or.inl ⟨Tt[m]'(by simp at hi; omega), List.getElem_mem _, hu⟩))) rfl
          | succ n =>
            exact hTt_disj m (by simp at hi; omega) n (by simp at hj; omega) (by omega) u hu
      · intro S hS y hy
        rcases List.mem_cons.mp hS with rfl | hSt
        · rcases List.mem_cons.mp hy with rfl | hyt
          · intro hxT; exact hdisj y hxT y List.mem_cons_self rfl
          · intro hyT; exact hdisj y hyT y
              (List.mem_cons_of_mem x ((mem_interleave hlen y).mpr (Or.inr hyt))) rfl
        · rcases List.mem_cons.mp hy with rfl | hyt
          · intro hxS; exact hx_notrest ((mem_interleave hlen y).mpr (Or.inl ⟨S, hSt, hxS⟩))
          · exact hTt_x S hSt y hyt

lemma interleave_nodup_mk {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1)
    (hxs : xs.Nodup)
    (hTnd : ∀ i (hi : i < Ts.length), Ts[i].Nodup)
    (hdisj : ∀ i (hi : i < Ts.length) j (hj : j < Ts.length), i ≠ j → ∀ u ∈ Ts[i], u ∉ Ts[j])
    (hTx : ∀ T ∈ Ts, ∀ x ∈ xs, x ∉ T) :
    (interleave Ts xs).Nodup := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil => simpa [interleave] using hTnd 0 (by simp)
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ⟨hx_notxt, hxt_nd⟩ := List.nodup_cons.mp hxs
      have hrest : (interleave Tt xt).Nodup := ih hlen hxt_nd
        (fun i hi => hTnd (i + 1) (by simp; omega))
        (fun i hi j hj hne => hdisj (i + 1) (by simp; omega) (j + 1) (by simp; omega) (by omega))
        (fun S hS y hy => hTx S (List.mem_cons_of_mem T hS) y (List.mem_cons_of_mem x hy))
      have hx_notrest : x ∉ interleave Tt xt := by
        rw [mem_interleave hlen]
        rintro (⟨S, hS, hxS⟩ | hxxt)
        · exact hTx S (List.mem_cons_of_mem T hS) x List.mem_cons_self hxS
        · exact hx_notxt hxxt
      have hT0 : T.Nodup := hTnd 0 (by simp)
      simp only [interleave]
      refine List.nodup_append.mpr ⟨hT0, List.nodup_cons.mpr ⟨hx_notrest, hrest⟩, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.mp hb with rfl | hbrest
      · exact hTx T List.mem_cons_self a List.mem_cons_self ha
      · rw [mem_interleave hlen] at hbrest
        rcases hbrest with ⟨S, hS, haS⟩ | haxt
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hS
          exact hdisj 0 (by simp) (j + 1) (by simp; omega) (by omega) a ha haS
        · exact hTx T List.mem_cons_self a (List.mem_cons_of_mem x haxt) ha

lemma interleave_isChain_props {β : Type*} {R : β → β → Prop}
    {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    (hch : (interleave Ts xs).IsChain R) :
    (∀ i (hi : i < Ts.length), Ts[i].IsChain R) ∧
    (∀ i (hi : i < xs.length),
      R (Ts[i].getLast (hne _ (List.getElem_mem _))) xs[i] ∧
      R xs[i] (Ts[i + 1].head (hne _ (List.getElem_mem _)))) := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil =>
        refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
        have : i = 0 := by simp at hi; omega
        subst this; simpa [interleave] using hch
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleave] at hch
      have hT : T ≠ [] := hne T List.mem_cons_self
      have hTch : T.IsChain R := isChain_of_append_l_bj hch
      have hxrest_ch : (x :: interleave Tt xt).IsChain R := isChain_of_append_r_bj hch
      obtain ⟨hIr, hIhead, _⟩ := interleave_ne_nil_head_last hlen
        (fun S hS => hne S (List.mem_cons_of_mem T hS))
      have ⟨hx_Ir, hrest_ch⟩ := isChain_cons_head_tail hIr hxrest_ch
      have ⟨hTt_ch, hTt_adj⟩ := ih hlen (fun S hS => hne S (List.mem_cons_of_mem T hS)) hrest_ch
      have hTx : R (T.getLast hT) x := adj_across_append_bj hch hT (List.cons_ne_nil _ _)
      have hxT1 : R x (Tt[0].head (hne _ (List.mem_cons_of_mem T (List.getElem_mem _)))) := by
        rwa [← hIhead]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hTch
        | succ m => simpa using hTt_ch m (by simp at hi; omega)
      · cases i with
        | zero => exact ⟨hTx, hxT1⟩
        | succ m => exact hTt_adj m (by simp at hi; omega)

lemma interleave_isChain_mk {β : Type*} {G : SimpleGraph β}
    {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    (hTch : ∀ i (hi : i < Ts.length), Ts[i].IsChain G.Adj)
    (hadj : ∀ i (hi : i < xs.length),
      G.Adj (Ts[i].getLast (hne _ (List.getElem_mem _))) xs[i] ∧
      G.Adj xs[i] (Ts[i + 1].head (hne _ (List.getElem_mem _)))) :
    (interleave Ts xs).IsChain G.Adj := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil => simpa [interleave] using hTch 0 (by simp)
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrest_ne : ∀ S ∈ Tt, S ≠ [] := fun S hS => hne S (List.mem_cons_of_mem T hS)
      have hrest : (interleave Tt xt).IsChain G.Adj := ih hlen hrest_ne
        (fun i hi => hTch (i + 1) (by simp; omega))
        (fun i hi => hadj (i + 1) (by simp; omega))
      obtain ⟨hIr, hIh, _⟩ := interleave_ne_nil_head_last hlen hrest_ne
      have ⟨hTx, hxT1⟩ := hadj 0 (by simp)
      have hT0 : T.IsChain G.Adj := hTch 0 (by simp)
      have hxrest : (x :: interleave Tt xt).IsChain G.Adj :=
        isChain_cons_of_head hIr (hIh.symm ▸ hxT1) hrest
      simp only [interleave]
      exact isChain_append_adj_of hT0 hxrest (fun _ _ => by rw [List.head_cons]; exact hTx)

lemma interleave_split_one {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {i : ℕ} (hi : i < xs.length) :
    let L := interleave (Ts.take (i + 1)) (xs.take i)
    let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
    ∃ (hL : L ≠ []) (hR : R ≠ []),
      interleave Ts xs = L ++ xs[i] :: R ∧
      L.head hL = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      L.getLast hL = (Ts[i]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[i + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      (i = 0 → L = Ts[0]'(by omega)) ∧
      (i + 1 = xs.length → R = Ts[xs.length]'(by omega)) := by
  intro L R
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hRlen : (Ts.drop (i + 1)).length = (xs.drop (i + 1)).length + 1 := by simp; omega
  have hLne_all : ∀ T ∈ Ts.take (i + 1), T ≠ [] := fun T hT => hne T (List.mem_of_mem_take hT)
  have hRne_all : ∀ T ∈ Ts.drop (i + 1), T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  obtain ⟨hL, hLh, hLl⟩ := interleave_ne_nil_head_last hLlen hLne_all
  obtain ⟨hR, hRh, hRl⟩ := interleave_ne_nil_head_last hRlen hRne_all
  refine ⟨hL, hR, interleave_split_at hlen hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.getElem_take] using hLh
  · have heq : (Ts.take (i + 1))[(xs.take i).length]'(by simp; omega) = Ts[i]'(by omega) := by
      simp only [List.getElem_take, List.length_take]; congr 1; omega
    simpa only [heq] using hLl
  · have heq : (Ts.drop (i + 1))[0]'(by simp; omega) = Ts[i + 1]'(by omega) := by simp
    simpa only [heq] using hRh
  · have heq : (Ts.drop (i + 1))[(xs.drop (i + 1)).length]'(by simp; omega) = Ts[xs.length]'(by omega) := by
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    simpa only [heq] using hRl
  · intro hi0; subst hi0
    have ht1 : Ts.take 1 = [Ts[0]'(by omega)] := by
      cases Ts with
      | nil => simp at hlen
      | cons _ _ => simp
    simp only [L, ht1, List.take_zero, interleave]
  · intro hilast
    have hd1 : Ts.drop (i + 1) = [Ts[xs.length]'(by omega)] := by
      have hlen1 : (Ts.drop (i + 1)).length = 1 := by simp; omega
      cases h' : Ts.drop (i + 1) with
      | nil => rw [h'] at hlen1; simp at hlen1
      | cons a t =>
        cases t with
        | nil =>
          congr 1
          have h0 : (Ts.drop (i + 1))[0]'(by omega) = a := by simp [h']
          rw [← h0, List.getElem_drop]; congr 1
        | cons _ _ => rw [h'] at hlen1; simp at hlen1
    have hdx : xs.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp only [R, hd1, hdx, interleave]

lemma interleave_split_two {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {a b : ℕ} (hab : a < b) (hb : b < xs.length) :
    ∃ (L M R : List β) (hL : L ≠ []) (hM : M ≠ []) (hR : R ≠ []),
      interleave Ts xs = L ++ xs[a] :: (M ++ xs[b] :: R) ∧
      L.head hL = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      L.getLast hL = (Ts[a]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      M.head hM = (Ts[a + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M.getLast hM = (Ts[b]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[b + 1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      R.getLast hR = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      (a = 0 → L = Ts[0]'(by omega)) ∧
      (b + 1 = xs.length → R = Ts[xs.length]'(by omega)) := by
  obtain ⟨hL, _, hP1, hLh, hLl, _, _, hL0, _⟩ := interleave_split_one hlen hne (by omega : a < xs.length)
  let L := interleave (Ts.take (a + 1)) (xs.take a)
  let Ts1 := Ts.drop (a + 1)
  let xs1 := xs.drop (a + 1)
  have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have hb' : b - (a + 1) < xs1.length := by simp [xs1]; omega
  obtain ⟨hM, hR, hR1, hMh, hMl, hRh, hRl, _, hRlast⟩ := interleave_split_one h1len h1ne hb'
  let M := interleave (Ts1.take (b - (a + 1) + 1)) (xs1.take (b - (a + 1)))
  let R := interleave (Ts1.drop (b - (a + 1) + 1)) (xs1.drop (b - (a + 1) + 1))
  have hxsb : xs1[b - (a + 1)]'hb' = xs[b]'hb := by
    simp only [xs1, List.getElem_drop]; congr 1; omega
  have hTs1_0 : Ts1[0]'(by omega) = Ts[a + 1]'(by omega) := by simp [Ts1]
  have hTs1_b : Ts1[b - (a + 1)]'(by omega) = Ts[b]'(by omega) := by
    simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTs1_b1 : Ts1[b - (a + 1) + 1]'(by omega) = Ts[b + 1]'(by omega) := by
    simp only [Ts1, List.getElem_drop]; congr 1; omega
  have hTs1_last : Ts1[xs1.length]'(by omega) = Ts[xs.length]'(by omega) := by
    simp only [Ts1, xs1, List.getElem_drop, List.length_drop]; congr 1; omega
  refine ⟨L, M, R, hL, hM, hR, ?_, hLh, hLl, ?_, ?_, ?_, ?_, hL0, ?_⟩
  · rw [hP1, hR1, hxsb]
  · simpa only [hTs1_0] using hMh
  · simpa only [hTs1_b] using hMl
  · simpa only [hTs1_b1] using hRh
  · simpa only [hTs1_last] using hRl
  · intro hbl; have := hRlast (by simp [xs1]; omega); simpa only [hTs1_last] using this

/-! ### Section 1: `B2Setup` Structure & Core Definitions -/

/-- Shared Subcase B2 context after contracting the extremal clique component `R` to `r₀`. -/
structure B2Setup (α : Type*) [Fintype α] [DecidableEq α] where
  G : SimpleGraph α
  k : ℕ
  hk4 : 4 ≤ k
  hconn : G.Connected
  r₀ : α
  hconn_away : ∀ S : Finset α, r₀ ∉ S → S.card < k →
    (G.induce ((S : Set α)ᶜ)).Connected
  hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3
  hno_ham : ¬ HasHamiltonianPath G
  X_G : Finset α
  hr₀X : r₀ ∉ X_G
  hXcard : X_G.card = k
  hNr₀ : ∀ v, G.Adj r₀ v ↔ v ∈ X_G
  P₀ : List α
  hP₀_nodup : P₀.Nodup
  hP₀_chain : P₀.IsChain G.Adj
  hP₀_cov : ∀ v, v ∈ P₀ ↔ v ≠ r₀
  hscat : ∀ S : Finset α, r₀ ∉ S →
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1
  hnc_bound : ∀ S : Finset α, r₀ ∉ S → ∀ x ∈ S,
    (compNbhd G S x).card + (nonCliqueCompNbhd G S x).card ≤ k + 1
  hno_sing_U : ∀ (P : List α), P.Nodup → P.IsChain G.Adj → (∀ v, v ∈ P ↔ v ≠ r₀) →
    ∀ T ∈ splitByX X_G P, T.length = 1 → ∀ y ∈ T, ∀ z, G.Adj y z → z ∈ X_G
  hs_ge4 : open scoped Classical in
    4 ≤ k + 2 - (Finset.univ.filter (fun y =>
      y = r₀ ∨ (y ∉ X_G ∧ ∀ z, G.Adj y z → z ∈ X_G))).card

namespace B2Setup

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A valid path `P ∈ 𝒫` covering `V(G) \ {r₀}`. -/
def IsValidPath (ctx : B2Setup α) (P : List α) : Prop :=
  P.Nodup ∧ P.IsChain ctx.G.Adj ∧ ∀ v, v ∈ P ↔ v ≠ ctx.r₀

/-- The singleton components `Y^*` of `G - X_G` (including `r₀`). -/
noncomputable def Ystar (ctx : B2Setup α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun y => y = ctx.r₀ ∨ (y ∉ ctx.X_G ∧ ∀ z, ctx.G.Adj y z → z ∈ ctx.X_G))

/-- The non-singleton vertex set `U := V(G) \ (X_G ∪ Y^*)`. -/
noncomputable def U (ctx : B2Setup α) : Finset α :=
  Finset.univ \ (ctx.X_G ∪ ctx.Ystar)

/-- Number of segments of any valid `P ∈ 𝒫` lying in `U`: `s := k + 2 - |Y^*|`. -/
noncomputable def s (ctx : B2Setup α) : ℕ :=
  ctx.k + 2 - ctx.Ystar.card

/-- Start vertices `A(T)` of Hamiltonian paths of segment `T` ending at `b`. -/
noncomputable def segHamHeads (ctx : B2Setup α) (T : List α) (b : α) : Finset α :=
  open scoped Classical in
  (T.toFinset \ {b}).filter (fun u =>
    ∃ (H : List α) (hH : H ≠ []),
      H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T) ∧
      H.head hH = u ∧ H.getLast hH = b)

lemma hP₀_valid (ctx : B2Setup α) : ctx.IsValidPath ctx.P₀ :=
  ⟨ctx.hP₀_nodup, ctx.hP₀_chain, ctx.hP₀_cov⟩

lemma card_ge_five (ctx : B2Setup α) : 5 ≤ Fintype.card α := by
  have hle := Finset.card_le_card (Finset.subset_univ (insert ctx.r₀ ctx.X_G))
  rw [Finset.card_insert_of_notMem ctx.hr₀X, ctx.hXcard, Finset.card_univ] at hle
  have := ctx.hk4; omega

lemma nontrivial (ctx : B2Setup α) : Nontrivial α :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := ctx.card_ge_five; omega)

/-- No `Nodup` `G`-chain covers all vertices of `α`. -/
lemma not_spanning_chain (ctx : B2Setup α) {Q : List α}
    (hnd : Q.Nodup) (hch : Q.IsChain ctx.G.Adj) (hcov : ∀ v, v ∈ Q) : False := by
  have : Nonempty α := ⟨ctx.r₀⟩
  exact ctx.hno_ham (hasHamiltonianPath_of_chain Q hnd hch hcov)

/-- Any `G`-chain `Q` of length `≤ Fintype.card α` covering all vertices of `α` is automatically
`Nodup` and contradicts `hno_ham`! (Eliminates all manual `Nodup` boilerplate on spanning paths.) -/
lemma not_spanning_chain_of_length_le (ctx : B2Setup α) {Q : List α}
    (hch : Q.IsChain ctx.G.Adj) (hcov : ∀ v, v ∈ Q) (hlen : Q.length ≤ Fintype.card α) : False := by
  have huniv : Q.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (hcov v))
  have hnd : Q.Nodup := nodup_of_card_toFinset_ge_length (by rw [huniv, Finset.card_univ]; exact hlen)
  exact ctx.not_spanning_chain hnd hch hcov

/-- No `Nodup` `G`-chain has length `≥ Fintype.card α`. -/
lemma not_longer_chain (ctx : B2Setup α) {Q : List α}
    (hnd : Q.Nodup) (hch : Q.IsChain ctx.G.Adj) (hlen : Fintype.card α ≤ Q.length) : False := by
  have hcard : Q.toFinset.card = Fintype.card α :=
    le_antisymm (Finset.card_le_univ _) (by rw [List.toFinset_card_of_nodup hnd]; exact hlen)
  have huniv : Q.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  exact ctx.not_spanning_chain hnd hch (fun v => List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v))

lemma valid_length (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    P.length = Fintype.card α - 1 := by
  have hset : P.toFinset = Finset.univ.erase ctx.r₀ := by
    ext v; simp [hP.2.2 v]
  rw [← List.toFinset_card_of_nodup hP.1, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

lemma not_longer_than_valid (ctx : B2Setup α) {P Q : List α}
    (hP : ctx.IsValidPath P) (hQnd : Q.Nodup) (hQch : Q.IsChain ctx.G.Adj)
    (hgt : P.length < Q.length) : False := by
  have hlen := ctx.valid_length hP
  have h5 := ctx.card_ge_five
  exact ctx.not_longer_chain hQnd hQch (by omega)

/-- Any `G`-chain `Q` of length `≤ Fintype.card α - 1` with `v ∈ Q ↔ v ≠ r₀` is automatically `IsValidPath`. -/
lemma isValidPath_of_length_le (ctx : B2Setup α) {Q : List α}
    (hch : Q.IsChain ctx.G.Adj) (hcov : ∀ v, v ∈ Q ↔ v ≠ ctx.r₀)
    (hlen : Q.length ≤ Fintype.card α - 1) : ctx.IsValidPath Q := by
  have hset : Q.toFinset = Finset.univ.erase ctx.r₀ := by ext v; simp [hcov v]
  have hnd : Q.Nodup := nodup_of_card_toFinset_ge_length (by
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; exact hlen)
  exact ⟨hnd, hch, hcov⟩

lemma reverse_valid (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ctx.IsValidPath P.reverse :=
  ⟨List.nodup_reverse.mpr hP.1, isChain_reverse_of hP.2.1,
    fun v => by rw [List.mem_reverse]; exact hP.2.2 v⟩

lemma mem_Ystar (ctx : B2Setup α) {y : α} :
    y ∈ ctx.Ystar ↔ y = ctx.r₀ ∨ (y ∉ ctx.X_G ∧ ∀ z, ctx.G.Adj y z → z ∈ ctx.X_G) := by
  classical
  simp [Ystar]

lemma r₀_mem_Ystar (ctx : B2Setup α) : ctx.r₀ ∈ ctx.Ystar :=
  ctx.mem_Ystar.mpr (Or.inl rfl)

lemma Ystar_disjoint_X (ctx : B2Setup α) : Disjoint ctx.Ystar ctx.X_G := by
  refine Finset.disjoint_left.mpr (fun y hyY hyX => ?_)
  rcases ctx.mem_Ystar.mp hyY with rfl | ⟨hnX, _⟩
  · exact ctx.hr₀X hyX
  · exact hnX hyX

lemma Ystar_adj_subset_X (ctx : B2Setup α) {y z : α}
    (hy : y ∈ ctx.Ystar) (hyz : ctx.G.Adj y z) : z ∈ ctx.X_G := by
  rcases ctx.mem_Ystar.mp hy with rfl | ⟨_, hall⟩
  · exact (ctx.hNr₀ z).mp hyz
  · exact hall z hyz

lemma mem_U (ctx : B2Setup α) {v : α} :
    v ∈ ctx.U ↔ v ∉ ctx.X_G ∧ v ∉ ctx.Ystar := by
  simp [U]

lemma r₀_not_mem_U (ctx : B2Setup α) : ctx.r₀ ∉ ctx.U := fun h =>
  (ctx.mem_U.mp h).2 ctx.r₀_mem_Ystar

lemma U_disjoint_X (ctx : B2Setup α) : Disjoint ctx.U ctx.X_G :=
  Finset.disjoint_left.mpr (fun _ hu => (ctx.mem_U.mp hu).1)

lemma U_disjoint_Ystar (ctx : B2Setup α) : Disjoint ctx.U ctx.Ystar :=
  Finset.disjoint_left.mpr (fun _ hu => (ctx.mem_U.mp hu).2)

lemma mem_segHamHeads (ctx : B2Setup α) {T : List α} {b u : α} :
    u ∈ ctx.segHamHeads T b ↔
      u ∈ T ∧ u ≠ b ∧
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ v, v ∈ H ↔ v ∈ T) ∧
        H.head hH = u ∧ H.getLast hH = b := by
  classical
  simp only [segHamHeads, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
    Finset.mem_singleton, and_assoc]

lemma head_mem_segHamHeads (ctx : B2Setup α) {T : List α} (hT : T ≠ [])
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj) (hlen : 2 ≤ T.length) :
    T.head hT ∈ ctx.segHamHeads T (T.getLast hT) :=
  ctx.mem_segHamHeads.mpr ⟨List.head_mem hT, head_ne_getLast_of_nodup_len2 hT hnd hlen,
    T, hT, hnd, hch, fun _ => Iff.rfl, rfl, rfl⟩

/-! ### Section 2: Connectivity Bounds & `Y^*` Properties -/

/-- If `A` is nonempty, avoids `r₀`, and has no neighbor of `r₀`, then its external
neighborhood avoids `r₀` and has size at least `k`. -/
lemma cut_neighborhood_ge_k (ctx : B2Setup α) {A : Finset α}
    (hAne : A.Nonempty) (hr₀A : ctx.r₀ ∉ A) (hr₀no : ∀ u ∈ A, ¬ ctx.G.Adj u ctx.r₀) :
    open scoped Classical in
    ctx.k ≤ (Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u v)).card := by
  classical
  let N : Finset α := Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u v)
  obtain ⟨a, haA⟩ := hAne
  have haN : a ∉ N := fun h => (Finset.mem_filter.mp h).2.1 haA
  have hr₀N : ctx.r₀ ∉ N := fun h => by
    obtain ⟨u, huA, hur⟩ := (Finset.mem_filter.mp h).2.2
    exact hr₀no u huA hur
  have hsep : ¬ (ctx.G.induce ((N : Set α)ᶜ)).Connected := by
    intro hconnN
    obtain ⟨w⟩ := hconnN ⟨a, haN⟩ ⟨ctx.r₀, hr₀N⟩
    have hstay : ∀ {x y : ↥((N : Set α)ᶜ)} (p : (ctx.G.induce ((N : Set α)ᶜ)).Walk x y),
        x.1 ∈ A → y.1 ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y hxz _ ih =>
        intro hxA; apply ih; by_contra hzA
        exact z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA, x.1, hxA, hxz⟩)
    exact hr₀A (hstay w haA)
  change ctx.k ≤ N.card
  by_contra hlt
  exact hsep (ctx.hconn_away N hr₀N (by omega))

/-- Any nonempty subset `A ⊆ U` has external neighborhood of size at least `k`. -/
lemma cut_neighborhood_ge_k_of_subset_U (ctx : B2Setup α) {A : Finset α}
    (hAne : A.Nonempty) (hAU : A ⊆ ctx.U) :
    open scoped Classical in
    ctx.k ≤ (Finset.univ.filter (fun v => v ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u v)).card := by
  refine ctx.cut_neighborhood_ge_k hAne (fun h => ctx.r₀_not_mem_U (hAU h)) ?_
  intro u huA hur
  exact (ctx.mem_U.mp (hAU huA)).1 ((ctx.hNr₀ u).mp hur.symm)

/-- Every vertex outside `X_G` has degree at least `k`. -/
lemma deg_ge_k_of_not_mem_X (ctx : B2Setup α) {v : α} (hvX : v ∉ ctx.X_G) :
    open scoped Classical in
    ctx.k ≤ (Finset.univ.filter (ctx.G.Adj v)).card := by
  classical
  by_cases hvr₀ : v = ctx.r₀
  · subst hvr₀
    have heq : Finset.univ.filter (ctx.G.Adj ctx.r₀) = ctx.X_G := by
      ext x; simp [ctx.hNr₀]
    rw [heq, ctx.hXcard]
  · have hge := ctx.cut_neighborhood_ge_k (A := {v}) (Finset.singleton_nonempty v)
      (by simp [Ne.symm hvr₀]) (fun u hu hadj => by
        rw [Finset.mem_singleton.mp hu] at hadj
        exact hvX ((ctx.hNr₀ v).mp hadj.symm))
    have heq : Finset.univ.filter (fun w => w ∉ ({v} : Finset α) ∧ ∃ u ∈ ({v} : Finset α), ctx.G.Adj u w) =
        Finset.univ.filter (ctx.G.Adj v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
      exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
    rwa [heq] at hge

/-- Every vertex `y ∈ Y^*` is adjacent to every vertex `x ∈ X_G`. -/
lemma Ystar_adj_all_X (ctx : B2Setup α) {y x : α}
    (hy : y ∈ ctx.Ystar) (hx : x ∈ ctx.X_G) : ctx.G.Adj y x := by
  classical
  rcases ctx.mem_Ystar.mp hy with rfl | ⟨hyX, hall⟩
  · exact (ctx.hNr₀ x).mpr hx
  · let Ny : Finset α := Finset.univ.filter (ctx.G.Adj y)
    have hsub : Ny ⊆ ctx.X_G := fun z hz => hall z (Finset.mem_filter.mp hz).2
    have hcard : ctx.X_G.card ≤ Ny.card := by
      rw [ctx.hXcard]; exact ctx.deg_ge_k_of_not_mem_X hyX
    have heq : Ny = ctx.X_G := Finset.eq_of_subset_of_card_le hsub hcard
    exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2

lemma Ystar_indep (ctx : B2Setup α) : ctx.G.IsIndepSet (ctx.Ystar : Set α) := fun _ hy₁ _ hy₂ _ hadj =>
  Finset.disjoint_left.mp ctx.Ystar_disjoint_X hy₂ (ctx.Ystar_adj_subset_X hy₁ hadj)

lemma Ystar_not_adj_U (ctx : B2Setup α) {y u : α}
    (hy : y ∈ ctx.Ystar) (hu : u ∈ ctx.U) : ¬ ctx.G.Adj y u := fun hadj =>
  (ctx.mem_U.mp hu).1 (ctx.Ystar_adj_subset_X hy hadj)

lemma Ystar_card_bounds (ctx : B2Setup α) :
    1 ≤ ctx.Ystar.card ∧ ctx.Ystar.card + 4 ≤ ctx.k + 2 := by
  have h1 : 1 ≤ ctx.Ystar.card := Finset.card_pos.mpr ⟨ctx.r₀, ctx.r₀_mem_Ystar⟩
  have h4 : 4 ≤ ctx.k + 2 - ctx.Ystar.card := ctx.hs_ge4
  exact ⟨h1, by omega⟩

lemma s_bounds (ctx : B2Setup α) : 4 ≤ ctx.s ∧ ctx.s ≤ ctx.k + 1 := by
  have ⟨h1, h2⟩ := ctx.Ystar_card_bounds
  unfold s; omega

/-! ### Section 3: Segment Decomposition (`splitByX_spec`), Independent Ends & Formula F1 -/

private lemma filter_X_props (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (P.filter (fun u => decide (u ∈ ctx.X_G))).Nodup ∧
    (∀ x, x ∈ P.filter (fun u => decide (u ∈ ctx.X_G)) ↔ x ∈ ctx.X_G) ∧
    (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := by
  have hnd : (P.filter (fun u => decide (u ∈ ctx.X_G))).Nodup := hP.1.filter _
  have hmem : ∀ x, x ∈ P.filter (fun u => decide (u ∈ ctx.X_G)) ↔ x ∈ ctx.X_G := fun x => by
    simp only [List.mem_filter, decide_eq_true_eq, hP.2.2 x, and_iff_right_iff_imp]
    intro hx hxr; exact ctx.hr₀X (hxr ▸ hx)
  have hset : (P.filter (fun u => decide (u ∈ ctx.X_G))).toFinset = ctx.X_G := by
    ext x; rw [List.mem_toFinset, hmem x]
  have hlen : (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := by
    rw [← List.toFinset_card_of_nodup hnd, hset, ctx.hXcard]
  exact ⟨hnd, hmem, hlen⟩

private lemma splitByX_seg_ne_nil_aux (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ∀ T ∈ splitByX ctx.X_G P, T ≠ [] := by
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hfp := ctx.filter_X_props hP
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ ctx.X_G := hfp.2.1
  have hxs_len : xs.length = ctx.k := hfp.2.2
  have hTs_len : Ts.length = xs.length + 1 := splitByX_length ctx.X_G P
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  have hk4 : 4 ≤ ctx.k := ctx.hk4
  have h5 : 5 ≤ Fintype.card α := ctx.card_ge_five
  intro T hT hTnil
  obtain ⟨i, hi, hTi⟩ := List.getElem_of_mem hT
  have hi' : i < Ts.length := hi
  have hTi_nil : Ts[i]'hi' = [] := hTi.trans hTnil
  by_cases hi0 : i = 0
  · subst hi0
    cases hTs : Ts with
    | nil => simp [hTs] at hi'
    | cons T₀ Tt =>
      cases hxs : xs with
      | nil => simp [hxs] at hxs_len; omega
      | cons x₀ xt =>
        have hT₀ : T₀ = [] := by simpa [hTs] using hTi_nil
        have hP' : P = x₀ :: interleave Tt xt := by
          rw [hPeq, hTs, hxs, hT₀]; simp [interleave]
        have hx₀X : x₀ ∈ ctx.X_G := (hxs_mem x₀).mp (by rw [hxs]; simp)
        refine ctx.not_spanning_chain_of_length_le (Q := ctx.r₀ :: P) ?_ ?_ (by simp [hPlen]; omega)
        · rw [hP']
          exact List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ x₀).mpr hx₀X, hP' ▸ hP.2.1⟩
        · intro v; by_cases hv : v = ctx.r₀
          · exact hv ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hP.2.2 v).mpr hv)
  · by_cases hik : i = xs.length
    · have hj : xs.length - 1 < xs.length := by omega
      have hsplit := interleave_split_at hTs_len hj
      have hstep : xs.length - 1 + 1 = xs.length := by omega
      have hdrop_Ts : Ts.drop xs.length = [[]] := by
        have hlen1 : (Ts.drop xs.length).length = 1 := by simp; omega
        cases hd : Ts.drop xs.length with
        | nil => rw [hd] at hlen1; simp at hlen1
        | cons a t =>
          cases t with
          | nil =>
            congr 1
            have h0 : (Ts.drop xs.length)[0]'(by omega) = a := by simp [hd]
            rw [← h0, List.getElem_drop]
            have hidx : Ts[xs.length + 0]'(by omega) = Ts[i]'hi' := by congr 1; omega
            exact hidx.trans hTi_nil
          | cons _ _ => rw [hd] at hlen1; simp at hlen1
      have hdrop_xs : xs.drop xs.length = [] := List.drop_eq_nil_iff.mpr le_rfl
      let L := interleave (Ts.take xs.length) (xs.take (xs.length - 1))
      have hP' : P = L ++ [xs[xs.length - 1]'hj] := by
        rw [hPeq, hsplit, hstep, hdrop_Ts, hdrop_xs]; simp [L, interleave]
      have hPne : P ≠ [] := by rw [hP']; simp
      have hPlast : P.getLast hPne = xs[xs.length - 1]'hj := by simp [hP']
      have hxX : xs[xs.length - 1]'hj ∈ ctx.X_G := (hxs_mem _).mp (List.getElem_mem hj)
      refine ctx.not_spanning_chain_of_length_le (Q := P ++ [ctx.r₀]) ?_ ?_ (by simp [hPlen]; omega)
      · exact isChain_append_adj_of hP.2.1 (List.isChain_singleton _) (fun _ _ => by
          rw [hPlast, List.head_singleton]; exact ((ctx.hNr₀ _).mpr hxX).symm)
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_right _ (by simp [hv])
        · exact List.mem_append_left _ ((hP.2.2 v).mpr hv)
    · have hi_lt : i < xs.length := by omega
      have hi1_lt : i - 1 < xs.length := by omega
      have hsplit1 := interleave_split_at hTs_len hi1_lt
      let Ts1 := Ts.drop i
      let xs1 := xs.drop i
      have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
      have h0xs1 : 0 < xs1.length := by simp [xs1]; omega
      have hsplit2 := interleave_split_at h1len h0xs1
      have htake1 : Ts1.take 1 = [[]] := by
        cases h' : Ts1 with
        | nil => simp [h'] at h1len
        | cons a t =>
          have h0 : Ts1[0]'(by omega) = a := by simp [h']
          have ha : a = [] := by
            rw [← h0]; simp only [Ts1, List.getElem_drop, Nat.add_zero]; exact hTi_nil
          simp [ha]
      let L := interleave (Ts.take i) (xs.take (i - 1))
      let R := interleave (Ts1.drop 1) (xs1.drop 1)
      have hP' : P = (L ++ [xs[i - 1]'hi1_lt]) ++ (xs[i]'hi_lt :: R) := by
        have hstep : i - 1 + 1 = i := by omega
        have hx0 : xs1[0]'h0xs1 = xs[i]'hi_lt := by simp [xs1]
        have h2 : interleave Ts1 xs1 = xs[i]'hi_lt :: R := by
          rw [hsplit2, htake1, List.take_zero, hx0]; simp [R, interleave]
        rw [hPeq, hsplit1, hstep]
        change L ++ xs[i - 1]'hi1_lt :: interleave Ts1 xs1 = _
        rw [h2]; simp
      have hLch : (L ++ [xs[i - 1]'hi1_lt]).IsChain ctx.G.Adj := isChain_of_append_l_bj (hP' ▸ hP.2.1)
      have hRch : (xs[i]'hi_lt :: R).IsChain ctx.G.Adj := isChain_of_append_r_bj (hP' ▸ hP.2.1)
      have hx1X : xs[i - 1]'hi1_lt ∈ ctx.X_G := (hxs_mem _).mp (List.getElem_mem hi1_lt)
      have hx2X : xs[i]'hi_lt ∈ ctx.X_G := (hxs_mem _).mp (List.getElem_mem hi_lt)
      let Q := (L ++ [xs[i - 1]'hi1_lt]) ++ (ctx.r₀ :: xs[i]'hi_lt :: R)
      have hQlen : Q.length = P.length + 1 := by
        have hlenP := congrArg List.length hP'
        simp only [Q, List.length_append, List.length_cons, List.length_nil] at hlenP ⊢; omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · refine isChain_append_adj_of hLch
          (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx2X, hRch⟩) (fun _ _ => ?_)
        simp only [List.getLast_append_singleton, List.head_cons]
        exact ((ctx.hNr₀ _).mpr hx1X).symm
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_right _ (hv ▸ List.mem_cons_self)
        · have hvP := hP' ▸ (hP.2.2 v).mpr hv
          rcases List.mem_append.mp hvP with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

/-- Full structural specification of `splitByX ctx.X_G P` for any valid `P ∈ 𝒫`. -/
lemma splitByX_spec (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    let Ts := splitByX ctx.X_G P
    let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
    Ts.length = ctx.k + 1 ∧
    xs.length = ctx.k ∧
    xs.Nodup ∧
    (∀ x, x ∈ xs ↔ x ∈ ctx.X_G) ∧
    interleave Ts xs = P ∧
    (∀ T ∈ Ts, T ≠ []) ∧
    (∀ T ∈ Ts, T.Nodup) ∧
    (∀ T ∈ Ts, T.IsChain ctx.G.Adj) ∧
    (∀ T ∈ Ts, ∀ u ∈ T, u ∉ ctx.X_G ∧ u ≠ ctx.r₀) ∧
    (∀ i (hi : i < Ts.length) j (hj : j < Ts.length), i ≠ j → ∀ u ∈ Ts[i], u ∉ Ts[j]) ∧
    (∀ y ∈ ctx.Ystar.erase ctx.r₀, [y] ∈ Ts) ∧
    (∀ T ∈ Ts, T.length = 1 ↔ ∃ y ∈ ctx.Ystar.erase ctx.r₀, T = [y]) ∧
    (∀ T ∈ Ts, ((∀ u ∈ T, u ∈ ctx.U) ∧ 2 ≤ T.length) ∨ (∃ y ∈ ctx.Ystar.erase ctx.r₀, T = [y])) ∧
    (Ts.filter (fun T => decide (2 ≤ T.length))).length = ctx.s ∧
    ctx.Ystar.card ≤ ctx.k + 1 ∧
    ctx.s ≤ ctx.k + 1 ∧
    4 ≤ ctx.s := by
  intro Ts xs
  have hfp := ctx.filter_X_props hP
  have hxs_nd : xs.Nodup := hfp.1
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ ctx.X_G := hfp.2.1
  have hxs_len : xs.length = ctx.k := hfp.2.2
  have hTs_len_xs : Ts.length = xs.length + 1 := splitByX_length ctx.X_G P
  have hTs_len : Ts.length = ctx.k + 1 := by omega
  have hinter : interleave Ts xs = P := interleave_splitByX ctx.X_G P
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil_aux hP
  have ⟨_, hTnd_idx, hTdisj, _⟩ := interleave_nodup_props hTs_len_xs (hinter.symm ▸ hP.1)
  have ⟨hTch_idx, _⟩ := interleave_isChain_props hTs_len_xs hne (hinter.symm ▸ hP.2.1)
  have hTnd : ∀ T ∈ Ts, T.Nodup := fun T hT => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT; exact hTnd_idx i hi
  have hTch : ∀ T ∈ Ts, T.IsChain ctx.G.Adj := fun T hT => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT; exact hTch_idx i hi
  have hTdisj_Xr : ∀ T ∈ Ts, ∀ u ∈ T, u ∉ ctx.X_G ∧ u ≠ ctx.r₀ := fun T hT u hu =>
    ⟨splitByX_disjoint_X ctx.X_G P T hT u hu,
     (hP.2.2 u).mp (hinter ▸ (mem_interleave hTs_len_xs u).mpr (Or.inl ⟨T, hT, hu⟩))⟩
  have hsing_iff : ∀ T ∈ Ts, T.length = 1 ↔ ∃ y ∈ ctx.Ystar.erase ctx.r₀, T = [y] := by
    intro T hT; constructor
    · intro hlen1
      cases T with
      | nil => simp at hlen1
      | cons y t =>
        cases t with
        | nil =>
          have ⟨hyX, hyr⟩ := hTdisj_Xr [y] hT y List.mem_cons_self
          have hyadj := ctx.hno_sing_U P hP.1 hP.2.1 hP.2.2 [y] hT rfl y List.mem_cons_self
          exact ⟨y, Finset.mem_erase.mpr ⟨hyr, ctx.mem_Ystar.mpr (Or.inr ⟨hyX, hyadj⟩)⟩, rfl⟩
        | cons _ _ => simp at hlen1
    · rintro ⟨y, _, rfl⟩; rfl
  have hYstar_sing : ∀ y ∈ ctx.Ystar.erase ctx.r₀, [y] ∈ Ts := by
    intro y hy
    have ⟨hyr, hyY⟩ := Finset.mem_erase.mp hy
    have hyP : y ∈ P := (hP.2.2 y).mpr hyr
    rw [← hinter, mem_interleave hTs_len_xs] at hyP
    rcases hyP with ⟨T, hT, hyT⟩ | hyxs
    · by_cases hlen2 : 2 ≤ T.length
      · obtain ⟨z, hzT, hyz⟩ := exists_adj_in_chain_of_len_ge_two (hTch T hT) hlen2 hyT
        exact ((hTdisj_Xr T hT z hzT).1 (ctx.Ystar_adj_subset_X hyY hyz)).elim
      · have hlen1 : T.length = 1 := by have := List.length_pos_of_ne_nil (hne T hT); omega
        cases T with
        | nil => simp at hlen1
        | cons a t =>
          cases t with
          | nil => exact (List.mem_singleton.mp hyT) ▸ hT
          | cons _ _ => simp at hlen1
    · exact (Finset.disjoint_left.mp ctx.Ystar_disjoint_X hyY ((hxs_mem y).mp hyxs)).elim
  have hdich : ∀ T ∈ Ts,
      ((∀ u ∈ T, u ∈ ctx.U) ∧ 2 ≤ T.length) ∨ (∃ y ∈ ctx.Ystar.erase ctx.r₀, T = [y]) := by
    intro T hT
    by_cases hlen2 : 2 ≤ T.length
    · left
      refine ⟨fun u hu => ctx.mem_U.mpr ⟨(hTdisj_Xr T hT u hu).1, fun huY => ?_⟩, hlen2⟩
      obtain ⟨z, hzT, huz⟩ := exists_adj_in_chain_of_len_ge_two (hTch T hT) hlen2 hu
      exact (hTdisj_Xr T hT z hzT).1 (ctx.Ystar_adj_subset_X huY huz)
    · right
      have hlen1 : T.length = 1 := by have := List.length_pos_of_ne_nil (hne T hT); omega
      exact (hsing_iff T hT).mp hlen1
  have hTs_nd : Ts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    have hne_val : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
    have hTi_ne : Ts[i.1]'i.2 ≠ [] := hne _ (List.getElem_mem i.2)
    have hmem_j : (Ts[i.1]'i.2).head hTi_ne ∈ Ts[j.1]'j.2 := by
      dsimp only at hij; rw [← hij]; exact List.head_mem hTi_ne
    exact hTdisj i.1 i.2 j.1 j.2 hne_val _ (List.head_mem hTi_ne) hmem_j
  let Ts1 := Ts.filter (fun T => decide (T.length = 1))
  let Ts2 := Ts.filter (fun T => decide (2 ≤ T.length))
  have hTs1_set : Ts1.toFinset = (ctx.Ystar.erase ctx.r₀).image (fun y => [y]) := by
    ext T
    simp only [Ts1, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image]
    exact ⟨fun ⟨hT, h1⟩ => by obtain ⟨y, hy, rfl⟩ := (hsing_iff T hT).mp h1; exact ⟨y, hy, rfl⟩,
      fun ⟨y, hy, hTy⟩ => hTy ▸ ⟨hYstar_sing y hy, rfl⟩⟩
  have hTs1_len : Ts1.length = ctx.Ystar.card - 1 := by
    rw [← List.toFinset_card_of_nodup (hTs_nd.filter _), hTs1_set,
      Finset.card_image_of_injective _ (fun _ _ h => List.singleton_injective h),
      Finset.card_erase_of_mem ctx.r₀_mem_Ystar]
  have hsum_len : Ts2.length + Ts1.length = Ts.length := by
    have hpart : ∀ L : List (List α), (∀ T ∈ L, 1 ≤ T.length) →
        (L.filter (fun T => decide (2 ≤ T.length))).length +
        (L.filter (fun T => decide (T.length = 1))).length = L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons T t ih =>
        intro h1
        have hT1 : 1 ≤ T.length := h1 T List.mem_cons_self
        have iht := ih (fun S hS => h1 S (List.mem_cons_of_mem T hS))
        by_cases h2 : 2 ≤ T.length
        · have hne1 : T.length ≠ 1 := by omega
          simp [h2, hne1]; omega
        · have heq1 : T.length = 1 := by omega
          simp [heq1]; omega
    exact hpart Ts (fun T hT => List.length_pos_of_ne_nil (hne T hT))
  have ⟨hY1, hY2⟩ := ctx.Ystar_card_bounds
  have ⟨hs4, hsk1⟩ := ctx.s_bounds
  have hTs2_len : Ts2.length = ctx.s := by unfold s; omega
  exact ⟨hTs_len, hxs_len, hxs_nd, hxs_mem, hinter, hne, hTnd, hTch, hTdisj_Xr, hTdisj,
    hYstar_sing, hsing_iff, hdich, hTs2_len, by omega, hsk1, hs4⟩

/-! #### Named Projections of `splitByX_spec` -/

lemma splitByX_length_eq (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (splitByX ctx.X_G P).length = ctx.k + 1 := (ctx.splitByX_spec hP).1

lemma filter_X_length_eq (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (P.filter (fun u => decide (u ∈ ctx.X_G))).length = ctx.k := (ctx.splitByX_spec hP).2.1

lemma filter_X_nodup (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (P.filter (fun u => decide (u ∈ ctx.X_G))).Nodup := (ctx.splitByX_spec hP).2.2.1

lemma mem_filter_X (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) (x : α) :
    x ∈ P.filter (fun u => decide (u ∈ ctx.X_G)) ↔ x ∈ ctx.X_G := (ctx.splitByX_spec hP).2.2.2.1 x

lemma splitByX_seg_ne_nil (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ∀ T ∈ splitByX ctx.X_G P, T ≠ [] := (ctx.splitByX_spec hP).2.2.2.2.2.1

lemma splitByX_seg_nodup (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ∀ T ∈ splitByX ctx.X_G P, T.Nodup := (ctx.splitByX_spec hP).2.2.2.2.2.2.1

lemma splitByX_seg_isChain (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ∀ T ∈ splitByX ctx.X_G P, T.IsChain ctx.G.Adj := (ctx.splitByX_spec hP).2.2.2.2.2.2.2.1

lemma splitByX_seg_disjoint (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    ∀ i (hi : i < (splitByX ctx.X_G P).length) j (hj : j < (splitByX ctx.X_G P).length),
      i ≠ j → ∀ u ∈ (splitByX ctx.X_G P)[i], u ∉ (splitByX ctx.X_G P)[j] :=
  (ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.2.1

lemma splitByX_adj_sep (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi : i < (P.filter (fun u => decide (u ∈ ctx.X_G))).length) :
    ctx.G.Adj
      (((splitByX ctx.X_G P)[i]'(by have := splitByX_length ctx.X_G P; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'hi) ∧
    ctx.G.Adj
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'hi)
      (((splitByX ctx.X_G P)[i + 1]'(by have := splitByX_length ctx.X_G P; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) :=
  (interleave_isChain_props (splitByX_length ctx.X_G P) (ctx.splitByX_seg_ne_nil hP)
    ((interleave_splitByX ctx.X_G P).symm ▸ hP.2.1)).2 i hi

lemma splitByX_reverse (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    splitByX ctx.X_G P.reverse = (splitByX ctx.X_G P).reverse.map List.reverse ∧
    P.reverse.filter (fun z => decide (z ∈ ctx.X_G)) =
      (P.filter (fun z => decide (z ∈ ctx.X_G))).reverse := by
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun z => decide (z ∈ ctx.X_G))
  have hlen : Ts.length = xs.length + 1 := splitByX_length ctx.X_G P
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  have hrev : P.reverse = interleave (Ts.reverse.map List.reverse) xs.reverse := by
    conv_lhs => rw [hPeq]; exact interleave_reverse hlen
  rw [hrev]
  refine splitByX_interleave ctx.X_G (by simp [hlen])
    (fun x hx => (ctx.mem_filter_X hP x).mp (List.mem_reverse.mp hx)) ?_
  intro T hT u hu
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
  exact splitByX_disjoint_X ctx.X_G P T₀ (List.mem_reverse.mp hT₀) u (List.mem_reverse.mp hu)

/-- Pairwise non-adjacency of `{r₀} ∪ {Ts[i].getLast}` (zero `hα`). -/
lemma I_R_not_adj (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (∀ i (hi : i < (splitByX ctx.X_G P).length),
      ¬ ctx.G.Adj ctx.r₀ ((splitByX ctx.X_G P)[i].getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)))) ∧
    (∀ i (hi : i < (splitByX ctx.X_G P).length) j (hj : j < (splitByX ctx.X_G P).length),
      ¬ ctx.G.Adj ((splitByX ctx.X_G P)[i].getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)))
                  ((splitByX ctx.X_G P)[j].getLast (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hj)))) := by
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun z => decide (z ∈ ctx.X_G))
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hlen : Ts.length = xs.length + 1 := by omega
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  have h5 : 5 ≤ Fintype.card α := ctx.card_ge_five
  have hlt_case : ∀ i j (hi : i < Ts.length) (hj : j < Ts.length), i < j →
      ¬ ctx.G.Adj (Ts[i].getLast (hne _ (List.getElem_mem hi)))
                  (Ts[j].getLast (hne _ (List.getElem_mem hj))) := by
    intro i j hi hj hij hadj
    by_cases hjk : j = xs.length
    · -- `L ++ R.reverse ++ [x_i, r₀]`
      obtain ⟨hL, hR, hsplit, _, hLl, _, hRl, _, _⟩ :=
        interleave_split_one hlen hne (by omega : i < xs.length)
      let L := interleave (Ts.take (i + 1)) (xs.take i)
      let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
      have hPsplit : P = L ++ xs[i]'(by omega) :: R := hPeq.trans hsplit
      have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
      have ⟨hxi_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
      have hxi_X : xs[i]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
      let Q := L ++ R.reverse ++ [xs[i]'(by omega), ctx.r₀]
      have hQlen : Q.length = P.length + 1 := by
        have h1 := congrArg List.length hPsplit
        simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢; omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · have hLR : (L ++ R.reverse).IsChain ctx.G.Adj := isChain_append_adj_of hLch (isChain_reverse_of hRch)
          (fun _ _ => by
            rw [hLl, List.head_reverse, hRl]
            have hTeq : Ts[xs.length]'(by omega) = Ts[j]'hj := by congr 1; omega
            simpa only [hTeq] using hadj)
        refine isChain_append_adj_of hLR
          (List.isChain_cons_cons.mpr ⟨((ctx.hNr₀ _).mpr hxi_X).symm, List.isChain_singleton _⟩) (fun _ _ => ?_)
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hR),
          List.getLast_reverse, List.head_cons]
        exact hxi_Rh.symm
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_right _ (by simp [hv])
        · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
          simp only [Q, List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hvP ⊢
          tauto
    · -- `L ++ M.reverse ++ [x_i, r₀, x_j] ++ R`
      obtain ⟨L, M, R, hL, hM, hR, hsplit, _, hLl, _, hMl, _, _, _, _⟩ :=
        interleave_split_two hlen hne hij (by omega : j < xs.length)
      have hPsplit : P = L ++ xs[i]'(by omega) :: (M ++ xs[j]'(by omega) :: R) := hPeq.trans hsplit
      have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
      have hMR_ne : M ++ xs[j]'(by omega) :: R ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
      have ⟨hxi_MRh, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
      have hxi_Mh : ctx.G.Adj (xs[i]'(by omega)) (M.head hM) := by
        rwa [List.head_append_of_ne_nil hM] at hxi_MRh
      have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
      have ⟨hxj_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj hMRch)
      have hxi_X : xs[i]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
      have hxj_X : xs[j]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
      let Q := L ++ M.reverse ++ [xs[i]'(by omega), ctx.r₀, xs[j]'(by omega)] ++ R
      have hQlen : Q.length = P.length + 1 := by
        have h1 := congrArg List.length hPsplit
        simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢; omega
      refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
      · have hmid : ([xs[i]'(by omega), ctx.r₀, xs[j]'(by omega)] : List α).IsChain ctx.G.Adj :=
          List.isChain_cons_cons.mpr ⟨((ctx.hNr₀ _).mpr hxi_X).symm,
            List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hxj_X, List.isChain_singleton _⟩⟩
        have h12 : (L ++ M.reverse).IsChain ctx.G.Adj := isChain_append_adj_of hLch (isChain_reverse_of hMch)
          (fun _ _ => by rw [hLl, List.head_reverse, hMl]; exact hadj)
        have h123 : (L ++ M.reverse ++ [xs[i]'(by omega), ctx.r₀, xs[j]'(by omega)]).IsChain ctx.G.Adj :=
          isChain_append_adj_of h12 hmid (fun _ _ => by
            rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM),
              List.getLast_reverse, List.head_cons]; exact hxi_Mh.symm)
        exact isChain_append_adj_of h123 hRch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxj_Rh)
      · intro v; by_cases hv : v = ctx.r₀
        · exact List.mem_append_left _ (List.mem_append_right _ (by simp [hv]))
        · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
          simp only [Q, List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hvP ⊢
          tauto
  constructor
  · intro i hi hadj
    exact splitByX_disjoint_X ctx.X_G P Ts[i] (List.getElem_mem hi) _ (List.getLast_mem _)
      ((ctx.hNr₀ _).mp hadj)
  · intro i hi j hj hadj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_case i j hi hj hij hadj
    · exact ctx.G.loopless.irrefl _ hadj
    · exact hlt_case j i hj hi hji hadj.symm

/-- Independent set `I_R(P) := {r₀} ∪ {Ts[i].getLast | i}` of size `k + 2`. -/
lemma I_R_indep (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    let f : Fin (ctx.k + 1) → α := fun i =>
      ((splitByX ctx.X_G P)[i.1]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
    let I := insert ctx.r₀ (Finset.univ.image f)
    ctx.G.IsIndepSet (I : Set α) ∧ I.card = ctx.k + 2 := by
  intro f I
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hdisj := ctx.splitByX_seg_disjoint hP
  have ⟨hr_no, hbb_no⟩ := ctx.I_R_not_adj hP
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hmem_j : f i ∈ (splitByX ctx.X_G P)[j.1]'(by omega) := hij ▸ List.getLast_mem _
    exact hdisj i.1 (by omega) j.1 (by omega) (fun h => hne (Fin.ext h)) (f i) (List.getLast_mem _) hmem_j
  have hr₀_not_img : ctx.r₀ ∉ Finset.univ.image f := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) (f i) (List.getLast_mem _)).2 hi
  constructor
  · intro a ha b hb _ hadj
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact ctx.G.loopless.irrefl _ hadj
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hr_no j.1 (by omega) hadj
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'; exact hr_no i.1 (by omega) hadj.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact hbb_no i.1 (by omega) j.1 (by omega) hadj
  · rw [Finset.card_insert_of_notMem hr₀_not_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Pairwise non-adjacency of `{r₀} ∪ {Ts[i].head}` (via `I_R_not_adj` on `P.reverse`). -/
lemma I_L_not_adj (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    (∀ i (hi : i < (splitByX ctx.X_G P).length),
      ¬ ctx.G.Adj ctx.r₀ ((splitByX ctx.X_G P)[i].head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)))) ∧
    (∀ i (hi : i < (splitByX ctx.X_G P).length) j (hj : j < (splitByX ctx.X_G P).length),
      ¬ ctx.G.Adj ((splitByX ctx.X_G P)[i].head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)))
                  ((splitByX ctx.X_G P)[j].head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hj)))) := by
  have hrev := ctx.reverse_valid hP
  have hsp_rev := (ctx.splitByX_reverse hP).1
  have ⟨hr_rev, hbb_rev⟩ := ctx.I_R_not_adj hrev
  have hrev_len : (splitByX ctx.X_G P.reverse).length = (splitByX ctx.X_G P).length := by
    rw [hsp_rev]; simp
  have hhead_eq : ∀ i (hi : i < (splitByX ctx.X_G P).length),
      ((splitByX ctx.X_G P)[i]'hi).head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)) =
      ((splitByX ctx.X_G P.reverse)[(splitByX ctx.X_G P).length - 1 - i]'(by omega)).getLast
        (ctx.splitByX_seg_ne_nil hrev _ (List.getElem_mem _)) := by
    intro i hi
    have hmap : (splitByX ctx.X_G P.reverse)[(splitByX ctx.X_G P).length - 1 - i]'(by omega) =
        ((splitByX ctx.X_G P)[i]'hi).reverse := by
      simp only [hsp_rev, List.getElem_map, List.getElem_reverse]; congr 2; omega
    have hlast : ((splitByX ctx.X_G P)[i]'hi).reverse.getLast
        (List.reverse_ne_nil_iff.mpr (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi))) =
        ((splitByX ctx.X_G P)[i]'hi).head (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem hi)) :=
      List.getLast_reverse _
    rw [← hlast]; simp only [hmap]
  constructor
  · intro i hi; rw [hhead_eq i hi]; exact hr_rev _ (by omega)
  · intro i hi j hj; rw [hhead_eq i hi, hhead_eq j hj]; exact hbb_rev _ (by omega) _ (by omega)

/-- Independent set `I_L(P) := {r₀} ∪ {Ts[i].head | i}` of size `k + 2`. -/
lemma I_L_indep (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P) :
    let f : Fin (ctx.k + 1) → α := fun i =>
      ((splitByX ctx.X_G P)[i.1]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))
    let I := insert ctx.r₀ (Finset.univ.image f)
    ctx.G.IsIndepSet (I : Set α) ∧ I.card = ctx.k + 2 := by
  intro f I
  have hTs_len : (splitByX ctx.X_G P).length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hdisj := ctx.splitByX_seg_disjoint hP
  have ⟨hr_no, haa_no⟩ := ctx.I_L_not_adj hP
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hmem_j : f i ∈ (splitByX ctx.X_G P)[j.1]'(by omega) := hij ▸ List.head_mem _
    exact hdisj i.1 (by omega) j.1 (by omega) (fun h => hne (Fin.ext h)) (f i) (List.head_mem _) hmem_j
  have hr₀_not_img : ctx.r₀ ∉ Finset.univ.image f := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ((ctx.splitByX_spec hP).2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) (f i) (List.head_mem _)).2 hi
  constructor
  · intro a ha b hb _ hadj
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact ctx.G.loopless.irrefl _ hadj
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hr_no j.1 (by omega) hadj
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'; exact hr_no i.1 (by omega) hadj.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact haa_no i.1 (by omega) j.1 (by omega) hadj
  · rw [Finset.card_insert_of_notMem hr₀_not_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- **Formula F1**: For `1 ≤ i ≤ k`, `Ts[0].head` is NOT adjacent to `Ts[i].getLast`. -/
lemma not_adj_head0_last_pos (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ ctx.k) :
    ¬ ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      (((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) := by
  intro hadj
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun z => decide (z ∈ ctx.X_G))
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hk4 : 4 ≤ ctx.k := ctx.hk4
  have hlen : Ts.length = xs.length + 1 := by omega
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  have hPlen : P.length = Fintype.card α - 1 := ctx.valid_length hP
  have h5 : 5 ≤ Fintype.card α := ctx.card_ge_five
  have hadj' : ctx.G.Adj ((Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)))
      ((Ts[i]'(by omega)).getLast (hne _ (List.getElem_mem _))) := hadj
  by_cases hik_eq : i = ctx.k
  · -- `[r₀, x_0] ++ R ++ L`
    obtain ⟨hL, hR, hsplit, hLh, _, _, hRl, _, _⟩ :=
      interleave_split_one hlen hne (by omega : 0 < xs.length)
    let L := interleave (Ts.take 1) (xs.take 0)
    let R := interleave (Ts.drop 1) (xs.drop 1)
    have hPsplit : P = L ++ xs[0]'(by omega) :: R := hPeq.trans hsplit
    have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have ⟨hx0_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hx0_X : xs[0]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    let Q := [ctx.r₀, xs[0]'(by omega)] ++ R ++ L
    have hQlen : Q.length = P.length + 1 := by
      have h1 := congrArg List.length hPsplit
      simp only [Q, List.length_append, List.length_cons, List.length_nil] at h1 ⊢; omega
    refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
    · have h12 : ([ctx.r₀, xs[0]'(by omega)] ++ R).IsChain ctx.G.Adj :=
        isChain_append_adj_of
          (List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx0_X, List.isChain_singleton _⟩)
          hRch (fun _ _ => by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
            exact hx0_Rh)
      refine isChain_append_adj_of h12 hLch (fun _ _ => ?_)
      rw [List.getLast_append_of_ne_nil _ hR, hRl, hLh]
      have hTeq : Ts[xs.length]'(by omega) = Ts[i]'(by omega) := by congr 1; omega
      simpa only [hTeq] using hadj'.symm
    · intro v; by_cases hv : v = ctx.r₀
      · exact List.mem_append_left _ (List.mem_append_left _ (hv ▸ List.mem_cons_self))
      · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
        simp only [Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvP ⊢
        tauto
  · -- `R.reverse ++ [x_i, r₀, x_0] ++ M ++ L`
    obtain ⟨L, M, R, hL, hM, hR, hsplit, hLh, _, _, hMl, _, _, _, _⟩ :=
      interleave_split_two hlen hne (by omega : 0 < i) (by omega : i < xs.length)
    have hPsplit : P = L ++ xs[0]'(by omega) :: (M ++ xs[i]'(by omega) :: R) := hPeq.trans hsplit
    have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
    have hMR_ne : M ++ xs[i]'(by omega) :: R ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
    have ⟨hx0_MRh, hMRch⟩ := isChain_cons_head_tail hMR_ne (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
    have hx0_Mh : ctx.G.Adj (xs[0]'(by omega)) (M.head hM) := by
      rwa [List.head_append_of_ne_nil hM] at hx0_MRh
    have hMch : M.IsChain ctx.G.Adj := isChain_of_append_l_bj hMRch
    have ⟨hxi_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj hMRch)
    have hx0_X : xs[0]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    have hxi_X : xs[i]'(by omega) ∈ ctx.X_G := (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
    let Q := R.reverse ++ [xs[i]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ M ++ L
    have hQlen : Q.length = P.length + 1 := by
      have h1 := congrArg List.length hPsplit
      simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h1 ⊢; omega
    refine ctx.not_spanning_chain_of_length_le (Q := Q) ?_ ?_ (by omega)
    · have hmid : ([xs[i]'(by omega), ctx.r₀, xs[0]'(by omega)] : List α).IsChain ctx.G.Adj :=
        List.isChain_cons_cons.mpr ⟨((ctx.hNr₀ _).mpr hxi_X).symm,
          List.isChain_cons_cons.mpr ⟨(ctx.hNr₀ _).mpr hx0_X, List.isChain_singleton _⟩⟩
      have h12 : (R.reverse ++ [xs[i]'(by omega), ctx.r₀, xs[0]'(by omega)]).IsChain ctx.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hRch) hmid (fun _ _ => by
          rw [List.getLast_reverse, List.head_cons]; exact hxi_Rh.symm)
      have h123 : (R.reverse ++ [xs[i]'(by omega), ctx.r₀, xs[0]'(by omega)] ++ M).IsChain ctx.G.Adj :=
        isChain_append_adj_of h12 hMch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hx0_Mh)
      exact isChain_append_adj_of h123 hLch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hM, hMl, hLh]; exact hadj'.symm)
    · intro v; by_cases hv : v = ctx.r₀
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp [hv])))
      · have hvP := hPsplit ▸ (hP.2.2 v).mpr hv
        simp only [Q, List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hvP ⊢
        tauto

/-- For `1 ≤ i ≤ k`, `Ts[0].head` is NOT adjacent to `Ts[i].head` (zero `hα`). -/
lemma not_adj_head0_head_pos (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (_hi1 : 1 ≤ i) (hik : i ≤ ctx.k) :
    ¬ ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      (((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) :=
  (ctx.I_L_not_adj hP).2 0 (by have := ctx.splitByX_length_eq hP; omega)
    i (by have := ctx.splitByX_length_eq hP; omega)

/-! ### Section 4: Path Rerouting Engine (`reorder_seg`, `reorder_front`, `rotate_at_x`) -/

/-- Replace segment `Ts[i]` by any valid `G`-chain `H` on the same vertex set that preserves
required separator adjacencies. -/
lemma reorder_seg_adj (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi : i ≤ ctx.k) {H : List α}
    (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega))
    (hHhead : ∀ (hi0 : 0 < i),
      ctx.G.Adj ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i - 1]'(by have := ctx.filter_X_length_eq hP; omega))
        (H.head hHne))
    (hHlast : ∀ (hik : i < ctx.k),
      ctx.G.Adj (H.getLast hHne)
        ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by have := ctx.filter_X_length_eq hP; omega))) :
    let P' := interleave ((splitByX ctx.X_G P).set i H) (P.filter (fun u => decide (u ∈ ctx.X_G)))
    ctx.IsValidPath P' ∧
    splitByX ctx.X_G P' = (splitByX ctx.X_G P).set i H ∧
    P'.filter (fun u => decide (u ∈ ctx.X_G)) = P.filter (fun u => decide (u ∈ ctx.X_G)) := by
  intro P'
  let Ts := splitByX ctx.X_G P
  let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hlen : Ts.length = xs.length + 1 := by omega
  have hlen' : (Ts.set i H).length = xs.length + 1 := by simp [hlen]
  have hinter : interleave Ts xs = P := interleave_splitByX ctx.X_G P
  have ⟨hxs_nd, hTnd, hTdisj, hTx⟩ := interleave_nodup_props hlen (hinter.symm ▸ hP.1)
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have ⟨hTch, hadj⟩ := interleave_isChain_props hlen hne (hinter.symm ▸ hP.2.1)
  have hget_mem : ∀ j (hj : j < (Ts.set i H).length) (v : α),
      v ∈ (Ts.set i H)[j]'hj ↔ v ∈ Ts[j]'(by simp at hj; omega) := by
    intro j hj v
    by_cases hji : j = i
    · subst hji; rw [List.getElem_set_self (by omega)]; exact hHmem v
    · rw [List.getElem_set_ne (Ne.symm hji)]
  have hne' : ∀ T ∈ Ts.set i H, T ≠ [] := by
    intro T hT; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
    by_cases hji : j = i
    · subst hji; rw [List.getElem_set_self (by omega)]; exact hHne
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hne _ (List.getElem_mem _)
  have hP'nd : P'.Nodup := by
    refine interleave_nodup_mk hlen' hxs_nd ?_ ?_ ?_
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [List.getElem_set_self (by omega)]; exact hHnd
      · rw [List.getElem_set_ne (Ne.symm hji)]; exact hTnd j (by simp at hj; omega)
    · intro a ha b hb hab u hua hub
      exact hTdisj a (by simp at ha; omega) b (by simp at hb; omega) hab u
        ((hget_mem a ha u).mp hua) ((hget_mem b hb u).mp hub)
    · intro T hT x hx hxT
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
      exact hTx Ts[j] (List.getElem_mem _) x hx ((hget_mem j hj x).mp hxT)
  have hP'ch : P'.IsChain ctx.G.Adj := by
    change (interleave (Ts.set i H) xs).IsChain ctx.G.Adj
    refine interleave_isChain_mk hlen' hne' ?_ ?_
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [List.getElem_set_self (by omega)]; exact hHch
      · rw [List.getElem_set_ne (Ne.symm hji)]; exact hTch j (by simp at hj; omega)
    · intro j hj
      constructor
      · by_cases hji : j = i
        · subst hji
          have heq : (Ts.set j H)[j]'(by omega) = H := List.getElem_set_self (by omega)
          simpa only [heq] using hHlast (by omega)
        · have heq : (Ts.set i H)[j]'(by simp; omega) = Ts[j]'(by omega) :=
            List.getElem_set_ne (Ne.symm hji) _
          simpa only [heq] using (hadj j hj).1
      · by_cases hji : j + 1 = i
        · have heq : (Ts.set i H)[j + 1]'(by simp; omega) = H := by
            simp only [hji, List.getElem_set_self]
          have hxj : xs[j]'hj = xs[i - 1]'(by omega) := by congr 1; omega
          simpa only [heq, hxj] using hHhead (by omega)
        · have heq : (Ts.set i H)[j + 1]'(by simp; omega) = Ts[j + 1]'(by omega) :=
            List.getElem_set_ne (Ne.symm hji) _
          simpa only [heq] using (hadj j hj).2
  have hP'cov : ∀ v, v ∈ P' ↔ v ≠ ctx.r₀ := fun v => by
    change v ∈ interleave (Ts.set i H) xs ↔ v ≠ ctx.r₀
    rw [mem_interleave hlen', ← hP.2.2 v, ← hinter, mem_interleave hlen]
    constructor
    · rintro (⟨T, hT, hvT⟩ | hvx)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
        exact Or.inl ⟨Ts[j]'(by simp at hj; omega), List.getElem_mem _, (hget_mem j hj v).mp hvT⟩
      · exact Or.inr hvx
    · rintro (⟨T, hT, hvT⟩ | hvx)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
        exact Or.inl ⟨(Ts.set i H)[j]'(by simp; omega), List.getElem_mem _, (hget_mem j (by simp; omega) v).mpr hvT⟩
      · exact Or.inr hvx
  have hsp := splitByX_interleave ctx.X_G hlen'
    (fun x hx => (ctx.mem_filter_X hP x).mp hx)
    (fun T hT u hu => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
      exact splitByX_disjoint_X ctx.X_G P Ts[j] (List.getElem_mem _) u ((hget_mem j hj u).mp hu))
  exact ⟨⟨hP'nd, hP'ch, hP'cov⟩, hsp.1, hsp.2⟩

/-- Replace segment `Ts[i]` (`0 ≤ i ≤ k`) by a valid `G`-chain `H` on the same vertex set
matching required boundary endpoints (`head` if `0 < i`, `getLast` if `i < k`). -/
lemma reorder_seg (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi : i ≤ ctx.k) {H : List α}
    (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega))
    (hHhead : 0 < i → H.head hHne =
      ((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
    (hHlast : i < ctx.k → H.getLast hHne =
      ((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) :
    let P' := interleave ((splitByX ctx.X_G P).set i H) (P.filter (fun u => decide (u ∈ ctx.X_G)))
    ctx.IsValidPath P' ∧
    splitByX ctx.X_G P' = (splitByX ctx.X_G P).set i H ∧
    P'.filter (fun u => decide (u ∈ ctx.X_G)) = P.filter (fun u => decide (u ∈ ctx.X_G)) := by
  have hxs_len := ctx.filter_X_length_eq hP
  refine ctx.reorder_seg_adj hP hi hHne hHnd hHch hHmem ?_ ?_
  · intro hi0
    rw [hHhead hi0]
    have h1 := (ctx.splitByX_adj_sep hP (i := i - 1) (by omega)).2
    have heq : (splitByX ctx.X_G P)[i - 1 + 1]'(by have := ctx.splitByX_length_eq hP; omega) =
        (splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega) := by congr 1; omega
    simpa only [heq] using h1
  · intro hik
    rw [hHlast hik]
    exact (ctx.splitByX_adj_sep hP (i := i) (by omega)).1

/-- Replace the front segment `Ts[0]` by any valid `G`-chain `H` on the same vertex set ending at `b₀`. -/
lemma reorder_front (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {H : List α} (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain ctx.G.Adj)
    (hHmem : ∀ v, v ∈ H ↔ v ∈ (splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega))
    (hHlast : H.getLast hHne =
      ((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) :
    let P' := interleave ((splitByX ctx.X_G P).set 0 H) (P.filter (fun u => decide (u ∈ ctx.X_G)))
    ctx.IsValidPath P' ∧
    splitByX ctx.X_G P' = (splitByX ctx.X_G P).set 0 H ∧
    P'.filter (fun u => decide (u ∈ ctx.X_G)) = P.filter (fun u => decide (u ∈ ctx.X_G)) :=
  ctx.reorder_seg hP (Nat.zero_le _) hHne hHnd hHch hHmem (fun h => by omega) (fun _ => hHlast)

/-- **Formulas F2/F3**: Any `u ∈ segHamHeads Ts[0] b₀` is non-adjacent to BOTH `Ts[i].getLast`
and `Ts[i].head` for every `1 ≤ i ≤ k`. -/
lemma front_nonlast_not_adj_last_pos (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {u : α}
    (hu : u ∈ ctx.segHamHeads
      ((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega))
      (((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ ctx.k) :
    ¬ ctx.G.Adj u (((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) ∧
    ¬ ctx.G.Adj u (((splitByX ctx.X_G P)[i]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _))) := by
  obtain ⟨_, _, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := ctx.mem_segHamHeads.mp hu
  obtain ⟨hP'v, hsp', _⟩ := ctx.reorder_front hP hHne hHnd hHch hHmem hHl
  have hTs_len := ctx.splitByX_length_eq hP
  have h0' : (splitByX ctx.X_G (interleave ((splitByX ctx.X_G P).set 0 H)
      (P.filter (fun z => decide (z ∈ ctx.X_G)))))[0]'(by rw [ctx.splitByX_length_eq hP'v]; omega) = H := by
    simp only [hsp', List.getElem_set_self]
  have hi' : (splitByX ctx.X_G (interleave ((splitByX ctx.X_G P).set 0 H)
      (P.filter (fun z => decide (z ∈ ctx.X_G)))))[i]'(by rw [ctx.splitByX_length_eq hP'v]; omega) =
      (splitByX ctx.X_G P)[i]'(by omega) := by
    simp only [hsp', List.getElem_set_ne (by omega : 0 ≠ i)]
  have h1 := ctx.not_adj_head0_last_pos hP'v hi1 hik
  have h2 := ctx.not_adj_head0_head_pos hP'v hi1 hik
  simp only [h0', hi', hHh] at h1 h2
  exact ⟨h1, h2⟩

/-- **Front Rotation (`rotate_at_x`)**: If `Ts[0].head ~ xs[i]` (`0 ≤ i < k`), reversing the
prefix up to `xs[i]` yields a valid path `P'` putting `Ts[i].reverse` at index `0` and
`Ts[0].reverse` at index `i`, while keeping `Ts[m]` unchanged for `i < m`. -/
lemma rotate_at_x (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi : i < ctx.k)
    (hadj : ctx.G.Adj
      (((splitByX ctx.X_G P)[0]'(by have := ctx.splitByX_length_eq hP; omega)).head
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by have := ctx.filter_X_length_eq hP; omega))) :
    let Ts := splitByX ctx.X_G P
    let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
    let Ts' := ((Ts.take (i + 1)).reverse.map List.reverse) ++ Ts.drop (i + 1)
    let xs' := (xs.take i).reverse ++
      xs[i]'(by have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; omega) :: xs.drop (i + 1)
    let P' := interleave Ts' xs'
    ctx.IsValidPath P' ∧
    splitByX ctx.X_G P' = Ts' ∧
    P'.filter (fun u => decide (u ∈ ctx.X_G)) = xs' ∧
    (∀ m (hm : m ≤ i), Ts'[m]'(by
        have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; simp [Ts']; omega) =
      (Ts[i - m]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; omega)).reverse) ∧
    (∀ m, i < m → ∀ (hm2 : m ≤ ctx.k),
      Ts'[m]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; simp [Ts']; omega) =
        Ts[m]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; omega)) ∧
    (∀ m (hm : m < i), xs'[m]'(by
        have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; simp [xs']; omega) =
      xs[i - 1 - m]'(by have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; omega)) ∧
    (∀ m, i ≤ m → ∀ (hm2 : m < ctx.k),
      xs'[m]'(by have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; simp [xs']; omega) =
        xs[m]'(by have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; omega)) := by
  intro Ts xs Ts' xs' P'
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hlen : Ts.length = xs.length + 1 := by omega
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  obtain ⟨hL, hR, hsplit, hLh, _, _, _, _, _⟩ :=
    interleave_split_one hlen hne (by omega : i < xs.length)
  let L := interleave (Ts.take (i + 1)) (xs.take i)
  let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
  have hPsplit : P = L ++ xs[i]'(by omega) :: R := hPeq.trans hsplit
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hP'eq : P' = L.reverse ++ xs[i]'(by omega) :: R := by
    have h1 := interleave_reverse (Ts := Ts.take (i + 1)) (xs := xs.take i) hLlen
    have h2 := interleave_concat (As := (Ts.take (i + 1)).reverse.map List.reverse)
      (Bs := Ts.drop (i + 1)) (as := (xs.take i).reverse) (bs := xs.drop (i + 1))
      (xs[i]'(by omega)) (by rw [List.length_map, List.length_reverse, List.length_reverse, hLlen])
    rw [← h1] at h2; exact h2.symm
  have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have hxRch : (xs[i]'(by omega) :: R).IsChain ctx.G.Adj := isChain_of_append_r_bj (hPsplit ▸ hP.2.1)
  have hP'ch : P'.IsChain ctx.G.Adj := by
    rw [hP'eq]
    refine isChain_append_adj_of (isChain_reverse_of hLch) hxRch (fun _ _ => ?_)
    rw [List.getLast_reverse, hLh, List.head_cons]; exact hadj
  have hP'cov : ∀ v, v ∈ P' ↔ v ≠ ctx.r₀ := fun v => by
    rw [← hP.2.2 v, hP'eq]
    have hmemP : v ∈ P ↔ v ∈ L ++ xs[i]'(by omega) :: R := by
      conv_lhs => rw [hPsplit]
    rw [hmemP, List.mem_append, List.mem_append, List.mem_reverse]
  have hP'len : P'.length ≤ Fintype.card α - 1 := by
    have h1 := congrArg List.length hPsplit
    have hPlen := ctx.valid_length hP
    rw [hP'eq]; simp only [List.length_append, List.length_reverse, List.length_cons] at h1 ⊢; omega
  have hTs'len : Ts'.length = xs'.length + 1 := by simp [Ts', xs']; omega
  have hsp' := splitByX_interleave ctx.X_G hTs'len
    (fun x hx => by
      simp only [xs', List.mem_append, List.mem_reverse, List.mem_cons] at hx
      rcases hx with h1 | rfl | h2
      · exact (ctx.mem_filter_X hP x).mp (List.mem_of_mem_take h1)
      · exact (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
      · exact (ctx.mem_filter_X hP x).mp (List.mem_of_mem_drop h2))
    (fun T hT u hu => by
      simp only [Ts', List.mem_append, List.mem_map, List.mem_reverse] at hT
      rcases hT with ⟨T₀, hT₀, rfl⟩ | hT'
      · exact splitByX_disjoint_X ctx.X_G P T₀ (List.mem_of_mem_take hT₀) u (List.mem_reverse.mp hu)
      · exact splitByX_disjoint_X ctx.X_G P T (List.mem_of_mem_drop hT') u hu)
  refine ⟨ctx.isValidPath_of_length_le hP'ch hP'cov hP'len, hsp'.1, hsp'.2, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hlt : m < ((Ts.take (i + 1)).reverse.map List.reverse).length := by simp; omega
    simp only [Ts', List.getElem_append_left hlt, List.getElem_map, List.getElem_reverse,
      List.length_take, List.getElem_take]
    congr 2; omega
  · intro m hm1 hm2
    have hge : ((Ts.take (i + 1)).reverse.map List.reverse).length ≤ m := by simp; omega
    have hlen_l : ((Ts.take (i + 1)).reverse.map List.reverse).length = i + 1 := by simp; omega
    simp only [Ts', List.getElem_append_right hge, hlen_l, List.getElem_drop]; congr 1; omega
  · intro m hm
    have hlt : m < (xs.take i).reverse.length := by simp; omega
    simp only [xs', List.getElem_append_left hlt, List.getElem_reverse, List.length_take, List.getElem_take]
    congr 1; omega
  · intro m hm1 hm2
    have hge : (xs.take i).reverse.length ≤ m := by simp; omega
    have hlen_l : (xs.take i).reverse.length = i := by simp; omega
    simp only [xs', List.getElem_append_right hge, hlen_l]
    by_cases hmi : m = i
    · subst hmi; simp
    · obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := ⟨m - i - 1, by omega⟩
      simp only [hd, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

/-- **Back Rotation (`rotate_back_at_x`)**: If `Ts[k].getLast ~ xs[i]` (`0 ≤ i < k`), rotating
to `R ++ xs[i] :: L.reverse` produces a valid path `P'` putting `Ts[i + 1]` forward at index `0`
and `Ts[0].reverse` at index `k`. -/
lemma rotate_back_at_x (ctx : B2Setup α) {P : List α} (hP : ctx.IsValidPath P)
    {i : ℕ} (hi : i < ctx.k)
    (hadj : ctx.G.Adj
      (((splitByX ctx.X_G P)[ctx.k]'(by have := ctx.splitByX_length_eq hP; omega)).getLast
        (ctx.splitByX_seg_ne_nil hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ ctx.X_G)))[i]'(by have := ctx.filter_X_length_eq hP; omega))) :
    let Ts := splitByX ctx.X_G P
    let xs := P.filter (fun u => decide (u ∈ ctx.X_G))
    let Ts' := Ts.drop (i + 1) ++ ((Ts.take (i + 1)).reverse.map List.reverse)
    let xs' := xs.drop (i + 1) ++
      xs[i]'(by have h : xs.length = ctx.k := ctx.filter_X_length_eq hP; omega) :: (xs.take i).reverse
    let P' := interleave Ts' xs'
    ctx.IsValidPath P' ∧
    splitByX ctx.X_G P' = Ts' ∧
    P'.filter (fun u => decide (u ∈ ctx.X_G)) = xs' ∧
    Ts'[0]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; simp [Ts']; omega) =
      Ts[i + 1]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; omega) ∧
    Ts'[ctx.k]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; simp [Ts']; omega) =
      (Ts[0]'(by have h : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP; omega)).reverse := by
  intro Ts xs Ts' xs' P'
  have hTs_len : Ts.length = ctx.k + 1 := ctx.splitByX_length_eq hP
  have hxs_len : xs.length = ctx.k := ctx.filter_X_length_eq hP
  have hlen : Ts.length = xs.length + 1 := by omega
  have hne : ∀ T ∈ Ts, T ≠ [] := ctx.splitByX_seg_ne_nil hP
  have hPeq : P = interleave Ts xs := (interleave_splitByX ctx.X_G P).symm
  obtain ⟨hL, hR, hsplit, _, _, _, hRl, _, _⟩ :=
    interleave_split_one hlen hne (by omega : i < xs.length)
  let L := interleave (Ts.take (i + 1)) (xs.take i)
  let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
  have hPsplit : P = L ++ xs[i]'(by omega) :: R := hPeq.trans hsplit
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hRlen : (Ts.drop (i + 1)).length = (xs.drop (i + 1)).length + 1 := by simp; omega
  have hP'eq : P' = R ++ xs[i]'(by omega) :: L.reverse := by
    have h1 := interleave_reverse (Ts := Ts.take (i + 1)) (xs := xs.take i) hLlen
    have h2 := interleave_concat (As := Ts.drop (i + 1))
      (Bs := (Ts.take (i + 1)).reverse.map List.reverse)
      (as := xs.drop (i + 1)) (bs := (xs.take i).reverse) (xs[i]'(by omega)) hRlen
    rw [← h1] at h2; exact h2.symm
  have hLch : L.IsChain ctx.G.Adj := isChain_of_append_l_bj (hPsplit ▸ hP.2.1)
  have ⟨_, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj (hPsplit ▸ hP.2.1))
  have hLl_xi : ctx.G.Adj (L.getLast hL) (xs[i]'(by omega)) :=
    adj_across_append_bj (hPsplit ▸ hP.2.1) hL (List.cons_ne_nil _ _)
  have hP'ch : P'.IsChain ctx.G.Adj := by
    rw [hP'eq]
    refine isChain_append_adj_of hRch
      (isChain_cons_of_head (List.reverse_ne_nil_iff.mpr hL)
        (by rw [List.head_reverse]; exact hLl_xi.symm) (isChain_reverse_of hLch)) (fun _ _ => ?_)
    rw [hRl, List.head_cons]
    have hTeq : Ts[xs.length]'(by omega) = Ts[ctx.k]'(by omega) := by congr 1
    simpa only [hTeq] using hadj
  have hP'cov : ∀ v, v ∈ P' ↔ v ≠ ctx.r₀ := fun v => by
    rw [← hP.2.2 v, hP'eq]
    have hmemP : v ∈ P ↔ v ∈ L ++ xs[i]'(by omega) :: R := by conv_lhs => rw [hPsplit]
    rw [hmemP]; simp only [List.mem_append, List.mem_cons, List.mem_reverse]; tauto
  have hP'len : P'.length ≤ Fintype.card α - 1 := by
    have h1 := congrArg List.length hPsplit
    have hPlen := ctx.valid_length hP
    rw [hP'eq]; simp only [List.length_append, List.length_reverse, List.length_cons] at h1 ⊢; omega
  have hTs'len : Ts'.length = xs'.length + 1 := by simp [Ts', xs']; omega
  have hsp' := splitByX_interleave ctx.X_G hTs'len
    (fun x hx => by
      simp only [xs', List.mem_append, List.mem_reverse, List.mem_cons] at hx
      rcases hx with h1 | rfl | h2
      · exact (ctx.mem_filter_X hP x).mp (List.mem_of_mem_drop h1)
      · exact (ctx.mem_filter_X hP _).mp (List.getElem_mem _)
      · exact (ctx.mem_filter_X hP x).mp (List.mem_of_mem_take h2))
    (fun T hT u hu => by
      simp only [Ts', List.mem_append, List.mem_map, List.mem_reverse] at hT
      rcases hT with hT' | ⟨T₀, hT₀, rfl⟩
      · exact splitByX_disjoint_X ctx.X_G P T (List.mem_of_mem_drop hT') u hu
      · exact splitByX_disjoint_X ctx.X_G P T₀ (List.mem_of_mem_take hT₀) u (List.mem_reverse.mp hu))
  refine ⟨ctx.isValidPath_of_length_le hP'ch hP'cov hP'len, hsp'.1, hsp'.2, ?_, ?_⟩
  · have hlt : 0 < (Ts.drop (i + 1)).length := by simp; omega
    simp only [Ts', List.getElem_append_left hlt, List.getElem_drop, Nat.add_zero]
  · have hge : (Ts.drop (i + 1)).length ≤ ctx.k := by simp; omega
    have hlen_d : (Ts.drop (i + 1)).length = ctx.k - i := by simp; omega
    simp only [Ts', List.getElem_append_right hge, hlen_d, List.getElem_map, List.getElem_reverse,
      List.length_take, List.getElem_take]
    congr 2; omega

/-! ### Section 5: `HAM-CYCLE-TAIL-CLIQUE` & Non-Clique Segment Dichotomy -/

/-- **`HAM-CYCLE-TAIL-CLIQUE`**: If `C` is a simple cycle (`3 ≤ C.length`) with head `v₀` and the
set `A` of vertices `v ∈ C \ {v₀}` reachable from `v₀` by a Hamiltonian path of `C` is a clique,
then `A = C.toFinset \ {v₀}`. -/
lemma ham_cycle_tail_clique (ctx : B2Setup α) {C : List α} (hC : IsSimpleCycle ctx.G C) :
    let hCne : C ≠ [] := List.ne_nil_of_length_pos (by have := hC.1; omega)
    let v₀ := C.head hCne
    open scoped Classical in
    let A := (C.toFinset \ {v₀}).filter (fun v =>
      ∃ (H : List α) (hH : H ≠ []),
        H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ w, w ∈ H ↔ w ∈ C) ∧
        H.head hH = v₀ ∧ H.getLast hH = v)
    ctx.G.IsClique (A : Set α) → A = C.toFinset \ {v₀} := by
  classical
  intro hCne v₀ A hAclique
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  have hCch : C.IsChain ctx.G.Adj := hC.2.2.1
  have hCcl : ctx.G.Adj (C.getLast hCne) v₀ := hC.2.2.2 hCne
  have hC0 : C[0]'(by omega) = v₀ := (List.head_eq_getElem_zero hCne).symm
  have hClast : C[C.length - 1]'(by omega) = C.getLast hCne := (List.getLast_eq_getElem hCne).symm
  have hmem_last : C[C.length - 1]'(by omega) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
      Finset.notMem_singleton.mpr ?_⟩, C, hCne, hCnd, hCch, fun _ => Iff.rfl, rfl, hClast.symm⟩
    rw [hClast]; exact (head_ne_getLast_of_nodup_len2 hCne hCnd (by omega)).symm
  have hidx_mem : ∀ d (hd : d < C.length), 1 ≤ d → C[d]'hd ∈ A := by
    intro d
    induction d with
    | zero => intro _ h1; omega
    | succ d ih =>
      intro hd _
      cases d with
      | zero =>
        let D := C.drop 1
        have hCeq : C = v₀ :: D := by
          cases C with
          | nil => exact (hCne rfl).elim
          | cons _ _ => rfl
        have hDne : D ≠ [] := by intro h; rw [h] at hCeq; have := congrArg List.length hCeq; simp at this; omega
        have ⟨hv₀_notD, hDnd⟩ := List.nodup_cons.mp (hCeq ▸ hCnd)
        have ⟨_, hDch⟩ := isChain_cons_head_tail hDne (hCeq ▸ hCch)
        have hDlast : D.getLast hDne = C.getLast hCne := by simp only [hCeq, List.getLast_cons hDne]
        have hDhead : D.head hDne = C[1]'hd := by rw [List.head_eq_getElem_zero hDne]; simp [D]
        let H := v₀ :: D.reverse
        have hHne : H ≠ [] := List.cons_ne_nil _ _
        have hHnd : H.Nodup := List.nodup_cons.mpr
          ⟨fun h => hv₀_notD (List.mem_reverse.mp h), List.nodup_reverse.mpr hDnd⟩
        have hHch : H.IsChain ctx.G.Adj := isChain_cons_of_head (List.reverse_ne_nil_iff.mpr hDne)
          (by rw [List.head_reverse, hDlast]; exact hCcl.symm) (isChain_reverse_of hDch)
        have hHmem : ∀ w, w ∈ H ↔ w ∈ C := fun w => by (conv_rhs => rw [hCeq]); simp [H]
        have hHlast : H.getLast hHne = C[1]'hd := by
          rw [List.getLast_cons (List.reverse_ne_nil_iff.mpr hDne), List.getLast_reverse, hDhead]
        have hne10 : C[1]'hd ≠ v₀ := fun h => hv₀_notD (h ▸ hDhead ▸ List.head_mem hDne)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem hd), Finset.notMem_singleton.mpr hne10⟩,
          H, hHne, hHnd, hHch, hHmem, rfl, hHlast⟩
      | succ m =>
        have hprev : C[m + 1]'(by omega) ∈ A := ih (by omega) (by omega)
        have hne_pl : C[m + 1]'(by omega) ≠ C[C.length - 1]'(by omega) := fun h => by
          have hfin : (⟨m + 1, by omega⟩ : Fin C.length) = ⟨C.length - 1, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hCnd h
          have := congrArg Fin.val hfin; dsimp at this; omega
        have hadj : ctx.G.Adj (C[m + 1]'(by omega)) (C[C.length - 1]'(by omega)) :=
          hAclique hprev hmem_last hne_pl
        let L₁ := C.take (m + 2)
        let L₂ := C.drop (m + 2)
        have hCsplit : C = L₁ ++ L₂ := (List.take_append_drop (m + 2) C).symm
        have hL₁len : L₁.length = m + 2 := by simp [L₁]; omega
        have hL₂len : L₂.length = C.length - (m + 2) := List.length_drop
        have hL₁ne : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hL₂ne : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have ⟨hL₁nd, hL₂nd, hdisj⟩ := List.nodup_append.mp (hCsplit ▸ hCnd)
        have hL₁ch : L₁.IsChain ctx.G.Adj := isChain_of_append_l_bj (hCsplit ▸ hCch)
        have hL₂ch : L₂.IsChain ctx.G.Adj := isChain_of_append_r_bj (hCsplit ▸ hCch)
        let H := L₁ ++ L₂.reverse
        have hHne : H ≠ [] := List.append_ne_nil_of_left_ne_nil hL₁ne _
        have hHnd : H.Nodup := List.nodup_append.mpr ⟨hL₁nd, List.nodup_reverse.mpr hL₂nd,
          fun a ha b hb hab => hdisj a ha b (List.mem_reverse.mp hb) hab⟩
        have hL₁last : L₁.getLast hL₁ne = C[m + 1]'(by omega) := by
          rw [List.getLast_eq_getElem hL₁ne]; simp only [L₁, hL₁len, List.getElem_take]; congr 1
        have hL₂last : L₂.getLast hL₂ne = C[C.length - 1]'(by omega) := by
          rw [List.getLast_eq_getElem hL₂ne]; simp only [L₂, hL₂len, List.getElem_drop]; congr 1; omega
        have hL₂head : L₂.head hL₂ne = C[m + 2]'hd := by
          rw [List.head_eq_getElem_zero hL₂ne]; simp [L₂]
        have hHch : H.IsChain ctx.G.Adj := isChain_append_adj_of hL₁ch (isChain_reverse_of hL₂ch)
          (fun _ _ => by rw [hL₁last, List.head_reverse, hL₂last]; exact hadj)
        have hHmem : ∀ w, w ∈ H ↔ w ∈ C := fun w => by (conv_rhs => rw [hCsplit]); simp [H]
        have hHhead : H.head hHne = v₀ := by
          rw [List.head_append_of_ne_nil hL₁ne, List.head_eq_getElem_zero hL₁ne]; simp [L₁, hC0]
        have hHlast : H.getLast hHne = C[m + 2]'hd := by
          rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hL₂ne),
            List.getLast_reverse, hL₂head]
        have hne0 : C[m + 2]'hd ≠ v₀ := fun h => by
          rw [← hC0] at h
          have hfin : (⟨m + 2, hd⟩ : Fin C.length) = ⟨0, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hCnd h
          have := congrArg Fin.val hfin; dsimp at this; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem hd), Finset.notMem_singleton.mpr hne0⟩,
          H, hHne, hHnd, hHch, hHmem, hHhead, hHlast⟩
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro v hv
  obtain ⟨hvC, hvnv₀⟩ := Finset.mem_sdiff.mp hv
  rw [Finset.mem_singleton] at hvnv₀
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvC)
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0; exact hvnv₀ hC0
  exact hidx_mem d hd hd1

/-- Reversed-endpoint `HAM-CYCLE-TAIL-CLIQUE` directly in terms of `ctx.segHamHeads T b`. -/
lemma ham_cycle_segHamHeads_eq (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    (hclose : ctx.G.Adj (T.head (List.ne_nil_of_length_pos (by omega)))
                        (T.getLast (List.ne_nil_of_length_pos (by omega))))
    (hclique : ctx.G.IsClique (ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) : Set α)) :
    ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) =
      T.toFinset \ {T.getLast (List.ne_nil_of_length_pos (by omega))} := by
  classical
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  let b := T.getLast hTne
  have hTrev_cyc : IsSimpleCycle ctx.G T.reverse := by
    refine ⟨by simp; omega, List.nodup_reverse.mpr hnd, isChain_reverse_of hch, fun _ => ?_⟩
    rw [List.getLast_reverse, List.head_reverse]; exact hclose
  have hTrev_ne : T.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hTne
  have hTrev_head : T.reverse.head hTrev_ne = b := List.head_reverse hTrev_ne
  have hA_eq : ctx.segHamHeads T b =
      (T.reverse.toFinset \ {T.reverse.head hTrev_ne}).filter (fun v =>
        ∃ (H : List α) (hH : H ≠ []),
          H.Nodup ∧ H.IsChain ctx.G.Adj ∧ (∀ w, w ∈ H ↔ w ∈ T.reverse) ∧
          H.head hH = T.reverse.head hTrev_ne ∧ H.getLast hH = v) := by
    ext u
    simp only [ctx.mem_segHamHeads, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
      List.mem_reverse, Finset.mem_singleton, hTrev_head]
    constructor
    · rintro ⟨huT, hub, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      refine ⟨⟨huT, hub⟩, H.reverse, List.reverse_ne_nil_iff.mpr hHne,
        List.nodup_reverse.mpr hHnd, isChain_reverse_of hHch,
        fun w => by rw [List.mem_reverse]; exact hHmem w,
        by rw [List.head_reverse, hHl], by rw [List.getLast_reverse, hHh]⟩
    · rintro ⟨⟨huT, hub⟩, H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      refine ⟨huT, hub, H.reverse, List.reverse_ne_nil_iff.mpr hHne,
        List.nodup_reverse.mpr hHnd, isChain_reverse_of hHch,
        fun w => by rw [List.mem_reverse]; exact hHmem w,
        by rw [List.head_reverse, hHl], by rw [List.getLast_reverse, hHh]⟩
  have hres := ctx.ham_cycle_tail_clique hTrev_cyc (hA_eq ▸ hclique)
  rw [hA_eq, hres, hTrev_head]; ext u; simp [b]

/-- Non-clique segment with a Hamiltonian cycle and clique `segHamHeads` has a vertex in
`segHamHeads` non-adjacent to `b`. -/
lemma ham_cycle_nonclique_exists_nonadj (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    (hclose : ctx.G.Adj (T.head (List.ne_nil_of_length_pos (by omega)))
                        (T.getLast (List.ne_nil_of_length_pos (by omega))))
    (hnc : ¬ ctx.G.IsClique (T.toFinset : Set α))
    (hclique : ctx.G.IsClique (ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))) : Set α)) :
    ∃ u ∈ ctx.segHamHeads T (T.getLast (List.ne_nil_of_length_pos (by omega))),
      ¬ ctx.G.Adj u (T.getLast (List.ne_nil_of_length_pos (by omega))) := by
  have heq := ctx.ham_cycle_segHamHeads_eq hT3 hnd hch hclose hclique
  let hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  let b := T.getLast hTne
  by_contra hall; push Not at hall; apply hnc
  intro x hx y hy hxy
  by_cases hxb : x = b
  · subst hxb
    exact (hall y (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr hxy.symm⟩)).symm
  · by_cases hyb : y = b
    · subst hyb
      exact hall x (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxy⟩)
    · exact hclique
        (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxb⟩)
        (heq.symm ▸ Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr hyb⟩) hxy

/-- **Unified Non-Clique Segment Dichotomy**: Every non-clique segment `T` (`3 ≤ |T|`) has
either two non-adjacent vertices in `segHamHeads T b` (Type 1 NC-2) OR `segHamHeads T b` is a
clique containing a vertex non-adjacent to `b` (NC-1 or Type 2 NC-2). -/
lemma nonclique_seg_dichotomy (ctx : B2Setup α) {T : List α} (hT3 : 3 ≤ T.length)
    (hnd : T.Nodup) (hch : T.IsChain ctx.G.Adj)
    (hnc : ¬ ctx.G.IsClique (T.toFinset : Set α)) :
    let hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
    let b := T.getLast hTne
    (∃ p ∈ ctx.segHamHeads T b, ∃ q ∈ ctx.segHamHeads T b, p ≠ q ∧ ¬ ctx.G.Adj p q) ∨
    (ctx.G.IsClique (ctx.segHamHeads T b : Set α) ∧
      ∃ u ∈ ctx.segHamHeads T b, ¬ ctx.G.Adj u b) := by
  intro hTne b
  by_cases hcl : ctx.G.IsClique (ctx.segHamHeads T b : Set α)
  · right; refine ⟨hcl, ?_⟩
    by_cases hclose : ctx.G.Adj (T.head hTne) b
    · exact ctx.ham_cycle_nonclique_exists_nonadj hT3 hnd hch hclose hnc hcl
    · exact ⟨T.head hTne, ctx.head_mem_segHamHeads hTne hnd hch (by omega), hclose⟩
  · left
    unfold SimpleGraph.IsClique Set.Pairwise at hcl
    push Not at hcl
    obtain ⟨p, hp, q, hq, hpq, hnadj⟩ := hcl
    exact ⟨p, hp, q, hq, hpq, hnadj⟩

/-! ### Section 6: Component Partition on Cuts `S ⊇ X_G` & Double-Counting Kills (Theorem B2.2) -/

/-- Predicate asserting that a component `c` of `G - S` is a clique in `G`. -/
def isCliqueComp (ctx : B2Setup α) (S : Finset α)
    (c : (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  ctx.G.IsClique {v : α | ∃ hv : v ∉ S,
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}

/-- Connected components of `G - S` whose vertices lie inside `U`. -/
noncomputable def uComps (ctx : B2Setup α) (S : Finset α) :
    Finset (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  open scoped Classical in
  have : Finite (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  Finset.univ.filter (fun c => ∀ v : ↥((S : Set α)ᶜ),
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk v = c → v.1 ∈ ctx.U)

/-- Clique components of `G - S` inside `U`. -/
noncomputable def uCliqueComps (ctx : B2Setup α) (S : Finset α) :
    Finset (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  open scoped Classical in
  (ctx.uComps S).filter (fun c => ctx.isCliqueComp S c)

/-- Non-clique components of `G - S` inside `U`. -/
noncomputable def uNonCliqueComps (ctx : B2Setup α) (S : Finset α) :
    Finset (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
  open scoped Classical in
  (ctx.uComps S).filter (fun c => ¬ ctx.isCliqueComp S c)

private lemma reach_eq_of_mem_Ystar (ctx : B2Setup α) {S : Finset α}
    (hXS : ctx.X_G ⊆ S) {u v : ↥((S : Set α)ᶜ)}
    (hu : u.1 ∈ ctx.Ystar) (hr : (ctx.G.induce ((S : Set α)ᶜ)).Reachable u v) :
    u = v := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => rfl
  | @cons _ z _ huz _ => exact (z.2 (hXS (ctx.Ystar_adj_subset_X hu huz))).elim

lemma mk_mem_uComps (ctx : B2Setup α) {S : Finset α}
    (hXS : ctx.X_G ⊆ S) {v : α} (hvU : v ∈ ctx.U) (hvS : v ∉ S) :
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hvS⟩ ∈ ctx.uComps S := by
  classical
  have : Finite (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  unfold uComps
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwc => ?_⟩
  refine ctx.mem_U.mpr ⟨fun hwX => w.2 (hXS hwX), fun hwY => ?_⟩
  have heq : w = ⟨v, hvS⟩ := ctx.reach_eq_of_mem_Ystar hXS hwY
    (SimpleGraph.ConnectedComponent.exact hwc)
  have hwv : w.1 = v := congrArg Subtype.val heq
  exact (ctx.mem_U.mp hvU).2 (hwv ▸ hwY)

lemma uComps_mem_U (ctx : B2Setup α) {S : Finset α}
    {c : (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent} (hc : c ∈ ctx.uComps S)
    {v : α} (hvS : v ∉ S)
    (hvc : (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hvS⟩ = c) :
    v ∈ ctx.U := by
  classical
  unfold uComps at hc
  exact (Finset.mem_filter.mp hc).2 ⟨v, hvS⟩ hvc

lemma not_isCliqueComp_of_nonadj (ctx : B2Setup α) {S : Finset α}
    {c : (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    {u v : α} (huS : u ∉ S) (hvS : v ∉ S)
    (huc : (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u, huS⟩ = c)
    (hvc : (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hvS⟩ = c)
    (huv : u ≠ v) (hnadj : ¬ ctx.G.Adj u v) :
    ¬ ctx.isCliqueComp S c := fun hcl =>
  hnadj (hcl ⟨huS, huc⟩ ⟨hvS, hvc⟩ huv)

lemma comp_ne_of_closed (ctx : B2Setup α) {S A : Finset α}
    (hAS : ∀ a ∈ A, a ∉ S)
    (hclosed : ∀ a ∈ A, ∀ w, ctx.G.Adj a w → w ∉ S → w ∈ A)
    {a b : α} (ha : a ∈ A) (hbS : b ∉ S) (hbA : b ∉ A) :
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨a, hAS a ha⟩ ≠
    (ctx.G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨b, hbS⟩ := by
  intro heq
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
  have hstay : ∀ {x y : ↥((S : Set α)ᶜ)} (p : (ctx.G.induce ((S : Set α)ᶜ)).Walk x y),
      x.1 ∈ A → y.1 ∈ A := by
    intro x y p; induction p with
    | nil => exact id
    | @cons x z _ hxz _ ih => intro hxA; exact ih (hclosed x.1 hxA z.1 hxz z.2)
  exact hbA (hstay w ha)

lemma uComps_card_split (ctx : B2Setup α) (S : Finset α) :
    (ctx.uCliqueComps S).card + (ctx.uNonCliqueComps S).card = (ctx.uComps S).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := ctx.uComps S) (fun c => ctx.isCliqueComp S c)

/-- Every component `c ∈ uComps S` (`X_G ⊆ S`) has at least `k` neighbors in `S`. -/
lemma uComp_adj_S_card_ge (ctx : B2Setup α) {S : Finset α}
    {c : (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent} (hc : c ∈ ctx.uComps S) :
    open scoped Classical in
    ctx.k ≤ (S.filter (fun x => adjComp ctx.G S x c)).card := by
  classical
  let H := ctx.G.induce ((S : Set α)ᶜ)
  let A : Finset α := Finset.univ.filter (fun v => ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c)
  obtain ⟨⟨v₀, hv₀S⟩, hv₀c⟩ := Quot.exists_rep c
  have hAne : A.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀S, hv₀c⟩⟩
  have hAU : A ⊆ ctx.U := fun v hv => by
    obtain ⟨hvS, hvc⟩ := (Finset.mem_filter.mp hv).2; exact ctx.uComps_mem_U hc hvS hvc
  have hge := ctx.cut_neighborhood_ge_k_of_subset_U hAne hAU
  have hsub : Finset.univ.filter (fun w => w ∉ A ∧ ∃ u ∈ A, ctx.G.Adj u w) ⊆
      S.filter (fun x => adjComp ctx.G S x c) := by
    intro w hw
    obtain ⟨hwA, u, huA, huw⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨huS, huc⟩ := (Finset.mem_filter.mp huA).2
    have hwS : w ∈ S := by
      by_contra hwnS
      have hstep : H.Adj ⟨u, huS⟩ ⟨w, hwnS⟩ := huw
      exact hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnS,
        (SimpleGraph.ConnectedComponent.sound (Adj.reachable hstep)).symm.trans huc⟩)
    exact Finset.mem_filter.mpr ⟨hwS, ⟨u, huS⟩, huc, huw.symm⟩
  exact hge.trans (Finset.card_le_card hsub)

/-- On `S = X_G`, EVERY component `c ∈ uComps X_G` touches EVERY `x ∈ X_G`. -/
lemma uComp_adj_all_X (ctx : B2Setup α)
    {c : (ctx.G.induce ((ctx.X_G : Set α)ᶜ)).ConnectedComponent} (hc : c ∈ ctx.uComps ctx.X_G)
    {x : α} (hx : x ∈ ctx.X_G) : adjComp ctx.G ctx.X_G x c := by
  classical
  have hge := ctx.uComp_adj_S_card_ge hc
  have heq : ctx.X_G.filter (fun y => adjComp ctx.G ctx.X_G y c) = ctx.X_G :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [ctx.hXcard]; exact hge)
  have hx' : x ∈ ctx.X_G.filter (fun y => adjComp ctx.G ctx.X_G y c) := heq.symm ▸ hx
  exact (Finset.mem_filter.mp hx').2

/-- On `S = insert z X_G` (`z ∈ U`), every `c ∈ uComps S` misses at most ONE `x ∈ X_G`,
and misses ZERO `x ∈ X_G` if `¬ adjComp ctx.G S z c`. -/
lemma uComp_misses_le_one_X (ctx : B2Setup α) {z : α}
    {c : (ctx.G.induce (((insert z ctx.X_G : Finset α) : Set α)ᶜ)).ConnectedComponent}
    (hc : c ∈ ctx.uComps (insert z ctx.X_G)) :
    open scoped Classical in
    let S := insert z ctx.X_G
    (ctx.X_G.filter (fun x => ¬ adjComp ctx.G S x c)).card ≤ 1 ∧
    (¬ adjComp ctx.G S z c → ∀ x ∈ ctx.X_G, adjComp ctx.G S x c) := by
  classical
  intro S
  have hge : ctx.k ≤ (S.filter (fun x => adjComp ctx.G S x c)).card := ctx.uComp_adj_S_card_ge hc
  have hpart := Finset.card_filter_add_card_filter_not (s := ctx.X_G) (fun x => adjComp ctx.G S x c)
  rw [ctx.hXcard] at hpart
  have hsub : S.filter (fun x => adjComp ctx.G S x c) ⊆
      insert z (ctx.X_G.filter (fun x => adjComp ctx.G S x c)) := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hx).1 with rfl | hxX
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxX, (Finset.mem_filter.mp hx).2⟩)
  have hle1 : (S.filter (fun x => adjComp ctx.G S x c)).card ≤
      (ctx.X_G.filter (fun x => adjComp ctx.G S x c)).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  constructor
  · omega
  · intro hnz x hx
    have hsub2 : S.filter (fun y => adjComp ctx.G S y c) ⊆
        ctx.X_G.filter (fun y => adjComp ctx.G S y c) := by
      intro y hy
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hy).1 with rfl | hyX
      · exact (hnz (Finset.mem_filter.mp hy).2).elim
      · exact Finset.mem_filter.mpr ⟨hyX, (Finset.mem_filter.mp hy).2⟩
    have hge2 : ctx.k ≤ (ctx.X_G.filter (fun y => adjComp ctx.G S y c)).card :=
      hge.trans (Finset.card_le_card hsub2)
    have heq : ctx.X_G.filter (fun y => adjComp ctx.G S y c) = ctx.X_G :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [ctx.hXcard]; exact hge2)
    have hx' : x ∈ ctx.X_G.filter (fun y => adjComp ctx.G S y c) := heq.symm ▸ hx
    exact (Finset.mem_filter.mp hx').2

/-- Universal per-vertex `X_G` score bound on any cut `S ⊇ X_G` disjoint from `Y^*`:
every `x ∈ X_G` touches at most `s - 1` weighted `U`-components (cliques weight 1, non-cliques weight 2). -/
lemma score_X_le (ctx : B2Setup α) {S : Finset α}
    (hXS : ctx.X_G ⊆ S) (hSY : Disjoint S ctx.Ystar)
    {x : α} (hx : x ∈ ctx.X_G) :
    open scoped Classical in
    ((ctx.uComps S).filter (fun c => adjComp ctx.G S x c)).card +
    ((ctx.uNonCliqueComps S).filter (fun c => adjComp ctx.G S x c)).card ≤ ctx.s - 1 := by
  classical
  let H := ctx.G.induce ((S : Set α)ᶜ)
  have hr₀S : ctx.r₀ ∉ S := fun h => Finset.disjoint_left.mp hSY h ctx.r₀_mem_Ystar
  have hbd := ctx.hnc_bound S hr₀S x (hXS hx)
  let fY : {y // y ∈ ctx.Ystar} → H.ConnectedComponent := fun y =>
    H.connectedComponentMk ⟨y.1, fun h => Finset.disjoint_left.mp hSY h y.2⟩
  have hfY_inj : Function.Injective fY := fun y₁ y₂ h => by
    have heq := ctx.reach_eq_of_mem_Ystar hXS y₁.2 (SimpleGraph.ConnectedComponent.exact h)
    have hval : y₁.1 = y₂.1 := congrArg (fun z : ↥((S : Set α)ᶜ) => z.1) heq
    exact Subtype.ext hval
  let Ycomps : Finset H.ConnectedComponent := ctx.Ystar.attach.image fY
  have hYcomps_card : Ycomps.card = ctx.Ystar.card := by
    rw [Finset.card_image_of_injective _ hfY_inj, Finset.card_attach]
  have hYcomps_sub : Ycomps ⊆ compNbhd ctx.G S x := by
    intro c hc; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    exact mem_compNbhd.mpr ⟨⟨y.1, fun h => Finset.disjoint_left.mp hSY h y.2⟩, rfl,
      (ctx.Ystar_adj_all_X y.2 hx).symm⟩
  have hU_sub : (ctx.uComps S).filter (fun c => adjComp ctx.G S x c) ⊆ compNbhd ctx.G S x :=
    fun _ hc => mem_compNbhd.mpr (Finset.mem_filter.mp hc).2
  have hdisj_YU : Disjoint Ycomps ((ctx.uComps S).filter (fun c => adjComp ctx.G S x c)) := by
    refine Finset.disjoint_left.mpr (fun c hcY hcU => ?_)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hcY
    exact (ctx.mem_U.mp (ctx.uComps_mem_U (Finset.mem_filter.mp hcU).1
      (fun h => Finset.disjoint_left.mp hSY h y.2) rfl)).2 y.2
  have h1 : ctx.Ystar.card + ((ctx.uComps S).filter (fun c => adjComp ctx.G S x c)).card ≤
      (compNbhd ctx.G S x).card := by
    rw [← hYcomps_card, ← Finset.card_union_of_disjoint hdisj_YU]
    exact Finset.card_le_card (Finset.union_subset hYcomps_sub hU_sub)
  have h2 : ((ctx.uNonCliqueComps S).filter (fun c => adjComp ctx.G S x c)).card ≤
      (nonCliqueCompNbhd ctx.G S x).card :=
    Finset.card_le_card (fun _ hc =>
      mem_nonCliqueCompNbhd.mpr ⟨(Finset.mem_filter.mp hc).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2⟩)
  have ⟨_, hY2⟩ := ctx.Ystar_card_bounds
  unfold s; omega

/-- **Component Cut Bound on `S = X_G`**: `c_cl(H_U) + 2 * c_nc(H_U) ≤ s - 1`. -/
lemma comp_cut_X_bound (ctx : B2Setup α) :
    (ctx.uCliqueComps ctx.X_G).card + 2 * (ctx.uNonCliqueComps ctx.X_G).card ≤ ctx.s - 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ : ctx.X_G.Nonempty := Finset.card_pos.mp (by have := ctx.hk4; rw [ctx.hXcard]; omega)
  have hsc := ctx.score_X_le Finset.Subset.rfl ctx.Ystar_disjoint_X.symm hx₀
  have hfil1 : (ctx.uComps ctx.X_G).filter (fun c => adjComp ctx.G ctx.X_G x₀ c) = ctx.uComps ctx.X_G := by
    ext c; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hc => ctx.uComp_adj_all_X hc hx₀
  have hfil2 : (ctx.uNonCliqueComps ctx.X_G).filter (fun c => adjComp ctx.G ctx.X_G x₀ c) =
      ctx.uNonCliqueComps ctx.X_G := by
    ext c; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hc => ctx.uComp_adj_all_X (Finset.mem_filter.mp hc).1 hx₀
  rw [hfil1, hfil2] at hsc
  have hsplit := ctx.uComps_card_split ctx.X_G; omega

/-- **Theorem B2.2 (`S^* = X_G ∪ {z}` Double-Count Kill)**: For every `z ∈ U`, letting
`S := insert z ctx.X_G`:
1. `c_cl(H_U - {z}) + 2 * c_nc(H_U - {z}) ≤ s`,
2. if equality `= s` holds, then at least `k` components of `H_U - {z}` miss some vertex of `X_G`
   (and hence at least `k` components of `H_U - {z}` touch `z`),
3. if some `x ∈ X_G` touches every component of `H_U - {z}`, then `c_cl + 2 * c_nc ≤ s - 1`. -/
lemma double_count_kill_cut (ctx : B2Setup α) {z : α} (hz : z ∈ ctx.U) :
    open scoped Classical in
    let S := insert z ctx.X_G
    (ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card ≤ ctx.s ∧
    ((ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card = ctx.s →
      ctx.k ≤ ((ctx.uComps S).filter (fun c => ∃ x ∈ ctx.X_G, ¬ adjComp ctx.G S x c)).card ∧
      ctx.k ≤ ((ctx.uComps S).filter (fun c => adjComp ctx.G S z c)).card) ∧
    ((∃ x ∈ ctx.X_G, ∀ c ∈ ctx.uComps S, adjComp ctx.G S x c) →
      (ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card ≤ ctx.s - 1) := by
  classical
  intro S
  have hXS : ctx.X_G ⊆ S := Finset.subset_insert z ctx.X_G
  have hSY : Disjoint S ctx.Ystar := Finset.disjoint_insert_left.mpr
    ⟨(ctx.mem_U.mp hz).2, ctx.Ystar_disjoint_X.symm⟩
  have hsplit := ctx.uComps_card_split S
  have hpart3 : (∃ x ∈ ctx.X_G, ∀ c ∈ ctx.uComps S, adjComp ctx.G S x c) →
      (ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card ≤ ctx.s - 1 := by
    rintro ⟨x, hx, hall⟩
    have hsc := ctx.score_X_le hXS hSY hx
    have h1 : (ctx.uComps S).filter (fun c => adjComp ctx.G S x c) = ctx.uComps S := by
      ext c; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall c
    have h2 : (ctx.uNonCliqueComps S).filter (fun c => adjComp ctx.G S x c) = ctx.uNonCliqueComps S := by
      ext c; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hc => hall c (Finset.mem_filter.mp hc).1
    rw [h1, h2] at hsc; omega
  have hpart1 : (ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card ≤ ctx.s := by
    have hsum_ub : ∑ x ∈ ctx.X_G,
        (((ctx.uComps S).filter (fun c => adjComp ctx.G S x c)).card +
         ((ctx.uNonCliqueComps S).filter (fun c => adjComp ctx.G S x c)).card) ≤
        ctx.k * (ctx.s - 1) := by
      calc _ ≤ ∑ _x ∈ ctx.X_G, (ctx.s - 1) :=
            Finset.sum_le_sum (fun x hx => ctx.score_X_le hXS hSY hx)
        _ = ctx.k * (ctx.s - 1) := by rw [Finset.sum_const, ctx.hXcard, smul_eq_mul]
    have hswap : ∀ F : Finset (ctx.G.induce ((S : Set α)ᶜ)).ConnectedComponent,
        F ⊆ ctx.uComps S →
        (ctx.k - 1) * F.card ≤ ∑ x ∈ ctx.X_G, (F.filter (fun c => adjComp ctx.G S x c)).card := by
      intro F hFU
      have heq : ∑ x ∈ ctx.X_G, (F.filter (fun c => adjComp ctx.G S x c)).card =
          ∑ c ∈ F, (ctx.X_G.filter (fun x => adjComp ctx.G S x c)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [heq]
      calc (ctx.k - 1) * F.card = ∑ _c ∈ F, (ctx.k - 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ F, (ctx.X_G.filter (fun x => adjComp ctx.G S x c)).card := by
              refine Finset.sum_le_sum (fun c hc => ?_)
              have hmiss : (ctx.X_G.filter (fun x => ¬ adjComp ctx.G S x c)).card ≤ 1 :=
                (ctx.uComp_misses_le_one_X (hFU hc)).1
              have hpart := Finset.card_filter_add_card_filter_not (s := ctx.X_G)
                (fun x => adjComp ctx.G S x c)
              rw [ctx.hXcard] at hpart; omega
    have hlb1 := hswap (ctx.uComps S) Finset.Subset.rfl
    have hlb2 := hswap (ctx.uNonCliqueComps S) (Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib] at hsum_ub
    have hlb : (ctx.k - 1) * ((ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card) ≤
        ctx.k * (ctx.s - 1) := by
      have hmul : (ctx.k - 1) * ((ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card) =
          (ctx.k - 1) * (ctx.uComps S).card + (ctx.k - 1) * (ctx.uNonCliqueComps S).card := by
        rw [← mul_add]; congr 1; omega
      omega
    have hk4 := ctx.hk4
    have ⟨hs4, hsk1⟩ := ctx.s_bounds
    by_contra hgt; push Not at hgt
    have h1 : (ctx.k - 1) * (ctx.s + 1) ≤ ctx.k * (ctx.s - 1) :=
      le_trans (Nat.mul_le_mul_left _ hgt) hlb
    have hk_sub : (ctx.k - 1) + 1 = ctx.k := by omega
    have hs_sub : (ctx.s - 1) + 1 = ctx.s := by omega
    nlinarith
  have hpart2 : (ctx.uCliqueComps S).card + 2 * (ctx.uNonCliqueComps S).card = ctx.s →
      ctx.k ≤ ((ctx.uComps S).filter (fun c => ∃ x ∈ ctx.X_G, ¬ adjComp ctx.G S x c)).card ∧
      ctx.k ≤ ((ctx.uComps S).filter (fun c => adjComp ctx.G S z c)).card := by
    intro heq
    have ⟨hs4, _⟩ := ctx.s_bounds
    have hmiss_all : ∀ x ∈ ctx.X_G, ∃ c ∈ ctx.uComps S, ¬ adjComp ctx.G S x c := by
      intro x hx; by_contra hall; push Not at hall
      have := hpart3 ⟨x, hx, hall⟩; omega
    let M := (ctx.uComps S).filter (fun c => ∃ x ∈ ctx.X_G, ¬ adjComp ctx.G S x c)
    have hsubX : ctx.X_G ⊆ M.biUnion (fun c => ctx.X_G.filter (fun x => ¬ adjComp ctx.G S x c)) := by
      intro x hx; obtain ⟨c, hcU, hnc⟩ := hmiss_all x hx
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcU, x, hx, hnc⟩,
        Finset.mem_filter.mpr ⟨hx, hnc⟩⟩
    have hcard_le : ctx.k ≤ M.card := by
      calc ctx.k = ctx.X_G.card := ctx.hXcard.symm
        _ ≤ (M.biUnion (fun c => ctx.X_G.filter (fun x => ¬ adjComp ctx.G S x c))).card :=
            Finset.card_le_card hsubX
        _ ≤ ∑ c ∈ M, (ctx.X_G.filter (fun x => ¬ adjComp ctx.G S x c)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ M, 1 :=
            Finset.sum_le_sum (fun c hc => (ctx.uComp_misses_le_one_X (Finset.mem_filter.mp hc).1).1)
        _ = M.card := by simp
    have hMsubZ : M ⊆ (ctx.uComps S).filter (fun c => adjComp ctx.G S z c) := by
      intro c hc
      have ⟨hcU, x, hx, hnx⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨hcU, ?_⟩
      by_contra hnz
      exact hnx ((ctx.uComp_misses_le_one_X hcU).2 hnz x hx)
    exact ⟨hcard_le, hcard_le.trans (Finset.card_le_card hMsubZ)⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end B2Setup

end WOW199
