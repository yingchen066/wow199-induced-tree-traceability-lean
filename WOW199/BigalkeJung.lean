/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.BigalkeJungContraction
public import WOW199.K3Structure
public import WOW199.UniversalToughness

/-!
# Universal-Vertex Bigalke–Jung Theorem & General-κ WOWII #199 Corollary

Completes Modules 3–4 of the Universal-Vertex Bigalke–Jung proof on top of
`WOW199.BigalkeJungContraction`:

1. **`bigalke_jung_universal_hamiltonian`**: Every `1`-tough finite simple graph `H` with
   `3 ≤ κ(H)`, `α(H) ≤ κ(H) + 1`, and a universal vertex `w₀` is Hamiltonian.
2. **`traceable_of_scattering_le_one_alpha_le_kappa_add_two`**: Every `2`-connected finite
   simple graph `G` with scattering number `≤ 1` and `α(G) ≤ κ(G) + 2` has a Hamiltonian path.
3. **`wow199_traceable_of_alpha_le_kappa_add_two`**: For **every** `κ(G) ≥ 2`, if
   `largestInducedTreeSize G - 2 ≤ κ(G)` and `α(G) ≤ κ(G) + 2`, then `G` has a Hamiltonian path
   (in particular closing the entire `α(G) ≤ 5` range at `κ(G) = 3`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Generic `interleave` / `splitByX` & Chain Helpers -/

private lemma isChain_cons_head_tail {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (h : (a :: L).IsChain R) :
    R a (L.head hL) ∧ L.IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mp h

private lemma isChain_cons_of_head {β : Type*} {R : β → β → Prop}
    {a : β} {L : List β} (hL : L ≠ []) (ha : R a (L.head hL)) (hch : L.IsChain R) :
    (a :: L).IsChain R := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons _ _ => exact List.isChain_cons_cons.mpr ⟨ha, hch⟩

private lemma nodup_three {β : Type*} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([a, b, c] : List β).Nodup := by
  simp [hab, hac, hbc]

private lemma nodup_four {β : Type*} {a b c d : β}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a, b, c, d] : List β).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private lemma head_ne_getLast_of_nodup_len2 {β : Type*} {L : List β} (hL : L ≠ [])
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

private lemma isChain_bridge {β : Type*} {G : SimpleGraph β}
    {A Q B : List β} (hA : A ≠ []) (hB : B ≠ [])
    (hAch : A.IsChain G.Adj) (hBch : B.IsChain G.Adj)
    (hbridge : (A.getLast hA :: (Q ++ [B.head hB])).IsChain G.Adj) :
    (A ++ Q ++ B).IsChain G.Adj := by
  have hQne_case : (Q ++ B).IsChain G.Adj ∧ G.Adj (A.getLast hA) ((Q ++ B).head (List.append_ne_nil_of_right_ne_nil Q hB)) := by
    cases Q with
    | nil =>
      simp only [List.nil_append] at hbridge ⊢
      exact ⟨hBch, (List.isChain_cons_cons.mp hbridge).1⟩
    | cons q qs =>
      simp only [List.cons_append] at hbridge ⊢
      have ⟨hAq, hqrest⟩ := List.isChain_cons_cons.mp hbridge
      have hqs_ne : q :: qs ≠ [] := List.cons_ne_nil _ _
      have hqch : (q :: qs).IsChain G.Adj := isChain_of_append_l_bj (L₁ := q :: qs) (L₂ := [B.head hB]) hqrest
      have hqB : G.Adj ((q :: qs).getLast hqs_ne) (B.head hB) :=
        adj_across_append_bj (L₁ := q :: qs) (L₂ := [B.head hB]) hqrest hqs_ne (List.cons_ne_nil _ _)
      have hQB : ((q :: qs) ++ B).IsChain G.Adj :=
        isChain_append_adj_of hqch hBch (fun _ _ => hqB)
      exact ⟨hQB, hAq⟩
  rw [List.append_assoc]
  exact isChain_append_adj_of hAch hQne_case.1 (fun _ _ => hQne_case.2)

private lemma interleave_ne_nil_head_last {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ []) :
    ∃ hI : interleave Ts xs ≠ [],
      (interleave Ts xs).head hI = (Ts[0]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      (interleave Ts xs).getLast hI = (Ts[xs.length]'(by omega)).getLast (hne _ (List.getElem_mem _)) := by
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil =>
        have hT : T ≠ [] := hne T List.mem_cons_self
        exact ⟨hT, rfl, rfl⟩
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

private lemma interleave_nodup_props {β : Type*} {Ts : List (List β)} {xs : List β}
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
          · intro hyT; exact hdisj y hyT y (List.mem_cons_of_mem x ((mem_interleave hlen y).mpr (Or.inr hyt))) rfl
        · rcases List.mem_cons.mp hy with rfl | hyt
          · intro hxS; exact hx_notrest ((mem_interleave hlen y).mpr (Or.inl ⟨S, hSt, hxS⟩))
          · exact hTt_x S hSt y hyt

private lemma interleave_isChain_props {β : Type*} {R : β → β → Prop}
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
      obtain ⟨hIr, hIhead, _⟩ := interleave_ne_nil_head_last hlen (fun S hS => hne S (List.mem_cons_of_mem T hS))
      have hrest_ch : (interleave Tt xt).IsChain R := by
        cases h' : interleave Tt xt with
        | nil => exact (hIr h').elim
        | cons _ _ => rw [h'] at hxrest_ch; exact (List.isChain_cons_cons.mp hxrest_ch).2
      have ⟨hTt_ch, hTt_adj⟩ := ih hlen (fun S hS => hne S (List.mem_cons_of_mem T hS)) hrest_ch
      have hTx : R (T.getLast hT) x := adj_across_append_bj hch hT (List.cons_ne_nil _ _)
      have hxT1 : R x (Tt[0].head (hne _ (List.mem_cons_of_mem T (List.getElem_mem _)))) := by
        rw [← hIhead]
        have haux : ∀ (L : List β) (hL : L ≠ []), (x :: L).IsChain R → R x (L.head hL) := by
          intro L hL hLch; cases L with
          | nil => exact (hL rfl).elim
          | cons _ _ => exact (List.isChain_cons_cons.mp hLch).1
        exact haux (interleave Tt xt) hIr hxrest_ch
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hTch
        | succ m => simpa using hTt_ch m (by simp at hi; omega)
      · cases i with
        | zero => exact ⟨hTx, hxT1⟩
        | succ m => exact hTt_adj m (by simp at hi; omega)

private lemma split_one {β : Type*} {Ts : List (List β)} {xs : List β}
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
      | cons T _ => simp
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

private lemma split_two {β : Type*} {Ts : List (List β)} {xs : List β}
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
      (b + 1 = xs.length → R = Ts[xs.length]'(by omega)) ∧
      (∀ j (hj : j < Ts.length), a < j → j ≤ b → ∀ w ∈ Ts[j], w ∈ M) := by
  obtain ⟨hL, _, hP1, hLh, hLl, _, _, hL0, _⟩ := split_one hlen hne (by omega : a < xs.length)
  let L := interleave (Ts.take (a + 1)) (xs.take a)
  let Ts1 := Ts.drop (a + 1)
  let xs1 := xs.drop (a + 1)
  have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have hb' : b - (a + 1) < xs1.length := by simp [xs1]; omega
  obtain ⟨hM, hR, hR1, hMh, hMl, hRh, hRl, _, hRlast⟩ := split_one h1len h1ne hb'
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
  have hMlen : (Ts1.take (b - (a + 1) + 1)).length = (xs1.take (b - (a + 1))).length + 1 := by simp; omega
  refine ⟨L, M, R, hL, hM, hR, ?_, hLh, hLl, ?_, ?_, ?_, ?_, hL0, ?_, ?_⟩
  · rw [hP1, hR1, hxsb]
  · simpa only [hTs1_0] using hMh
  · simpa only [hTs1_b] using hMl
  · simpa only [hTs1_b1] using hRh
  · simpa only [hTs1_last] using hRl
  · intro hbl; have := hRlast (by simp [xs1]; omega); simpa only [hTs1_last] using this
  · intro j hj haj hjb w hw
    have hj1 : j - (a + 1) < (Ts1.take (b - (a + 1) + 1)).length := by simp [Ts1]; omega
    have hTj : (Ts1.take (b - (a + 1) + 1))[j - (a + 1)]'hj1 = Ts[j]'hj := by
      simp only [Ts1, List.getElem_take, List.getElem_drop]; congr 1; omega
    exact (mem_interleave hMlen w).mpr (Or.inl ⟨Ts[j]'hj, hTj ▸ List.getElem_mem hj1, hw⟩)

private lemma split_three_seg {β : Type*} {Ts : List (List β)} {xs : List β}
    (hlen : Ts.length = xs.length + 1) (hne : ∀ T ∈ Ts, T ≠ [])
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j < xs.length) :
    ∃ (M R : List β) (hM : M ≠ []) (hR : R ≠ []),
      interleave Ts xs = (Ts[0]'(by omega)) ++ xs[0] :: (M ++ xs[j - 1] :: ((Ts[j]'(by omega)) ++ xs[j] :: R)) ∧
      M.head hM = (Ts[1]'(by omega)).head (hne _ (List.getElem_mem _)) ∧
      M.getLast hM = (Ts[j - 1]'(by omega)).getLast (hne _ (List.getElem_mem _)) ∧
      R.head hR = (Ts[j + 1]'(by omega)).head (hne _ (List.getElem_mem _)) := by
  obtain ⟨L, M, R1, _, hM, _, hP, _, _, hMh, hMl, _, _, hL0, _, _⟩ :=
    split_two hlen hne (a := 0) (b := j - 1) (by omega) (by omega)
  have hL_eq : L = Ts[0]'(by omega) := hL0 rfl
  -- Split `R1 = interleave (Ts.drop j) (xs.drop j)` at index `0`.
  let Ts2 := Ts.drop j
  let xs2 := xs.drop j
  have h2len : Ts2.length = xs2.length + 1 := by simp [Ts2, xs2]; omega
  have h2ne : ∀ T ∈ Ts2, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have h0lt : 0 < xs2.length := by simp [xs2]; omega
  obtain ⟨_, hR, hR1split, _, _, hRh, _, hL2_0, _⟩ := split_one h2len h2ne h0lt
  -- Match `R1` with `interleave Ts2 xs2` by length/unique split or direct construction:
  let Ts1 := Ts.drop 1
  let xs1 := xs.drop 1
  have h1len : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1]; omega
  have h1ne : ∀ T ∈ Ts1, T ≠ [] := fun T hT => hne T (List.mem_of_mem_drop hT)
  have hb' : j - 2 < xs1.length := by simp [xs1]; omega
  obtain ⟨_, _, hP1, _, _, _, _, hL0', _⟩ := split_one hlen hne (by omega : 0 < xs.length)
  obtain ⟨hM', _, hR1', hMh', hMl', _, _, _, _⟩ := split_one h1len h1ne hb'
  let M' := interleave (Ts1.take (j - 2 + 1)) (xs1.take (j - 2))
  let R' := interleave (Ts2.drop 1) (xs2.drop 1)
  have hdrop_Ts : Ts1.drop (j - 2 + 1) = Ts2 := by
    dsimp only [Ts1, Ts2]; rw [List.drop_drop]; congr 1; omega
  have hdrop_xs : xs1.drop (j - 2 + 1) = xs2 := by
    dsimp only [xs1, xs2]; rw [List.drop_drop]; congr 1; omega
  have hxsj1 : xs1[j - 2]'hb' = xs[j - 1]'(by omega) := by simp [xs1]; congr 1; omega
  have hxsj : xs2[0]'h0lt = xs[j]'hjk := by simp [xs2]
  have hTs2_0 : Ts2[0]'(by omega) = Ts[j]'(by omega) := by simp [Ts2]
  have hTs2_1 : Ts2[1]'(by omega) = Ts[j + 1]'(by omega) := by simp [Ts2]
  have hTs1_0 : Ts1[0]'(by omega) = Ts[1]'(by omega) := by simp [Ts1]
  have hTs1_b : Ts1[j - 2]'(by omega) = Ts[j - 1]'(by omega) := by simp [Ts1]; congr 1; omega
  refine ⟨M', R', hM', hR, ?_, ?_, ?_, ?_⟩
  · rw [hP1, hL0' rfl]; change _ = Ts[0] ++ xs[0] :: _
    congr 2; rw [hR1', hxsj1, hdrop_Ts, hdrop_xs, hR1split, hL2_0 rfl, hTs2_0, hxsj]
  · simpa only [hTs1_0] using hMh'
  · simpa only [hTs1_b] using hMl'
  · simpa only [hTs2_1] using hRh

private lemma list_nodup_append_four {β : Type*} {L1 L2 L3 L4 : List β}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (h3 : L3.Nodup) (h4 : L4.Nodup)
    (d12 : ∀ x ∈ L1, x ∉ L2) (d13 : ∀ x ∈ L1, x ∉ L3) (d14 : ∀ x ∈ L1, x ∉ L4)
    (d23 : ∀ x ∈ L2, x ∉ L3) (d24 : ∀ x ∈ L2, x ∉ L4) (d34 : ∀ x ∈ L3, x ∉ L4) :
    (L1 ++ L2 ++ L3 ++ L4).Nodup := by
  have h12 : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨h1, h2, fun a ha b hb h => d12 a ha (h ▸ hb)⟩
  have h34 : (L3 ++ L4).Nodup := List.nodup_append.mpr ⟨h3, h4, fun a ha b hb h => d34 a ha (h ▸ hb)⟩
  rw [List.append_assoc (L1 ++ L2)]
  refine List.nodup_append.mpr ⟨h12, h34, fun a ha b hb h => ?_⟩
  subst h
  rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb3 | hb4
  · exact d13 a ha1 hb3
  · exact d14 a ha1 hb4
  · exact d23 a ha2 hb3
  · exact d24 a ha2 hb4

/-! ### Section 2: Linear Setup Structure & Basic Properties (Lemmas 2.3 & 3.1) -/

private structure BJSetup (β : Type*) [Fintype β] [DecidableEq β] where
  G : SimpleGraph β
  v : β
  X_G : Finset β
  P₀ : List β
  k : ℕ
  hk2 : 2 ≤ k
  hXG_card : X_G.card = k
  hv_adj : ∀ u, G.Adj v u ↔ u ∈ X_G
  hv_notP₀ : v ∉ P₀
  hP₀_nd : P₀.Nodup
  hP₀_ch : P₀.IsChain G.Adj
  hP₀_len2 : 2 ≤ P₀.length
  hXG_sub : X_G ⊆ P₀.toFinset
  hnoLong : ∀ Q : List β, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length
  hα : ∀ I : Finset β, G.IsIndepSet (I : Set β) → I.card ≤ k + 2
  hscat_conn : ∀ S : Finset β, v ∉ S →
    Nat.card (G.induce ((S : Set β)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
    (S.card < k → (G.induce ((S : Set β)ᶜ)).Connected)
  hwoodall : ∀ P' : List β, P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
    let Ts := splitByX X_G P'
    let xs := P'.filter (fun u => decide (u ∈ X_G))
    xs.length = k ∧
    Ts.length = k + 1 ∧
    (∀ T ∈ Ts, T ≠ []) ∧
    (∀ T ∈ Ts, ∀ u, T = [u] → ∀ w, G.Adj u w → w ∈ X_G) ∧
    (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.head hT) →
            (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.head hT) → ¬G.Adj a b) ∧
    (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.getLast hT) →
            (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.getLast hT) → ¬G.Adj a b)

namespace BJSetup

variable {β : Type*} [Fintype β] [DecidableEq β]

private def IsHam (S : BJSetup β) (P' : List β) : Prop :=
  P'.Nodup ∧ P'.IsChain S.G.Adj ∧ P'.toFinset = S.P₀.toFinset

private lemma isHam_P₀ (S : BJSetup β) : S.IsHam S.P₀ := ⟨S.hP₀_nd, S.hP₀_ch, rfl⟩

private lemma ham_len (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') : P'.length = S.P₀.length := by
  rw [← List.toFinset_card_of_nodup hP'.1, hP'.2.2, List.toFinset_card_of_nodup S.hP₀_nd]

private lemma ham_mem_iff (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') (u : β) : u ∈ P' ↔ u ∈ S.P₀ := by
  rw [← List.mem_toFinset, hP'.2.2, List.mem_toFinset]

private lemma ham_v_not_mem (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') : S.v ∉ P' := fun h =>
  S.hv_notP₀ ((S.ham_mem_iff hP' S.v).mp h)

private lemma ham_reverse (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') : S.IsHam P'.reverse :=
  ⟨List.nodup_reverse.mpr hP'.1, isChain_reverse_of hP'.2.1, by simp [hP'.2.2]⟩

private lemma woodall (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') :
    (P'.filter (fun u => decide (u ∈ S.X_G))).length = S.k ∧
    (splitByX S.X_G P').length = S.k + 1 ∧
    (∀ T ∈ splitByX S.X_G P', T ≠ []) ∧
    (∀ T ∈ splitByX S.X_G P', ∀ u, T = [u] → ∀ w, S.G.Adj u w → w ∈ S.X_G) ∧
    (∀ a b, (a = S.v ∨ ∃ T ∈ splitByX S.X_G P', ∃ hT : T ≠ [], a = T.head hT) →
            (b = S.v ∨ ∃ T ∈ splitByX S.X_G P', ∃ hT : T ≠ [], b = T.head hT) → ¬S.G.Adj a b) ∧
    (∀ a b, (a = S.v ∨ ∃ T ∈ splitByX S.X_G P', ∃ hT : T ≠ [], a = T.getLast hT) →
            (b = S.v ∨ ∃ T ∈ splitByX S.X_G P', ∃ hT : T ≠ [], b = T.getLast hT) → ¬S.G.Adj a b) :=
  S.hwoodall P' hP'.1 hP'.2.1 hP'.2.2

private lemma ham_xs_mem (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') (u : β) :
    u ∈ P'.filter (fun z => decide (z ∈ S.X_G)) ↔ u ∈ S.X_G := by
  simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hu; exact (S.ham_mem_iff hP' u).mpr (List.mem_toFinset.mp (S.hXG_sub hu))

private lemma splitByX_reverse (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') :
    splitByX S.X_G P'.reverse = (splitByX S.X_G P').reverse.map List.reverse ∧
    P'.reverse.filter (fun z => decide (z ∈ S.X_G)) = (P'.filter (fun z => decide (z ∈ S.X_G))).reverse := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have hrev : P'.reverse = interleave (Ts.reverse.map List.reverse) xs.reverse := by
    conv_lhs => rw [hPeq]; exact interleave_reverse hlen
  rw [hrev]
  refine splitByX_interleave S.X_G (by simp [hlen])
    (fun x hx => (S.ham_xs_mem hP' x).mp (List.mem_reverse.mp hx)) ?_
  intro T hT u hu
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
  exact splitByX_disjoint_X S.X_G P' T₀ (List.mem_reverse.mp hT₀) u (List.mem_reverse.mp hu)

private lemma no_long_contradiction (S : BJSetup β) {Q : List β}
    (hQnd : Q.Nodup) (hQch : Q.IsChain S.G.Adj) (hQgt : S.P₀.length < Q.length) : False :=
  Nat.not_lt_of_ge (S.hnoLong Q hQnd hQch) hQgt

/-- **Lemma 3.1**: No Hamiltonian path `P'` of `G[V₀]` closes to a cycle (`p'_1 ≁ p'_L`). -/
private lemma no_closing_edge (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hP'ne : P' ≠ []) : ¬S.G.Adj (P'.head hP'ne) (P'.getLast hP'ne) := by
  intro hcl
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have h0lt : 0 < xs.length := by omega
  have hx0_mem : xs[0]'h0lt ∈ P' := (List.mem_filter.mp (List.getElem_mem h0lt)).1
  have hx0_adj_v : S.G.Adj (xs[0]'h0lt) S.v :=
    (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem h0lt)) |>.symm
  have hPcyc : IsSimpleCycle S.G P' := ⟨by
    have hPe := (interleave_splitByX S.X_G P').symm
    have hIl := interleave_length (Ts := Ts) (xs := xs) (by omega)
    have hflat : Ts.length ≤ Ts.flatten.length := by
      have haux : ∀ L : List (List β), (∀ T ∈ L, T ≠ []) → L.length ≤ L.flatten.length := by
        intro L; induction L with
        | nil => intro _; simp
        | cons T Tt ih =>
          intro hne
          have hT : 1 ≤ T.length := List.length_pos_of_ne_nil (hne T List.mem_cons_self)
          have ht := ih (fun U hU => hne U (List.mem_cons_of_mem T hU))
          simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
      exact haux Ts hW.2.2.1
    rw [hPe, hIl]; omega, hP'.1, hP'.2.1, fun _ => hcl.symm⟩
  obtain ⟨M, hMcyc, hMmem, hMlen⟩ := rotate_cycle_at_mem hPcyc hx0_mem
  let Q := M.reverse ++ [xs[0]'h0lt, S.v]
  have hMne : M ≠ [] := by intro h0; have := hMcyc.1; rw [h0] at this; simp at this
  have hMnd : M.Nodup := (List.nodup_cons.mp hMcyc.2.1).2
  have hx0_notM : xs[0]'h0lt ∉ M := (List.nodup_cons.mp hMcyc.2.1).1
  have hv_notM : S.v ∉ M := fun h => S.ham_v_not_mem hP' ((hMmem S.v).mp (List.mem_cons_of_mem _ h))
  have hv_nex0 : S.v ≠ xs[0]'h0lt := fun h => S.ham_v_not_mem hP' (h ▸ hx0_mem)
  have hQnd : Q.Nodup := List.nodup_append.mpr ⟨List.nodup_reverse.mpr hMnd,
    List.nodup_cons.mpr ⟨by simp [hv_nex0.symm], List.nodup_singleton _⟩, fun a ha b hb h => by
      subst h; rw [List.mem_reverse] at ha
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hx0_notM ha
      · exact hv_notM (List.mem_singleton.mp hb2 ▸ ha)⟩
  have ⟨hx0_Mhead, hMch⟩ := isChain_cons_head_tail hMne hMcyc.2.2.1
  have hQch : Q.IsChain S.G.Adj := by
    refine isChain_append_adj_of (isChain_reverse_of hMch)
      (List.isChain_cons_cons.mpr ⟨hx0_adj_v, List.isChain_singleton _⟩) ?_
    intro h1 _; rw [List.getLast_reverse, List.head_cons]; exact hx0_Mhead.symm
  have hQlen : Q.length = S.P₀.length + 1 := by
    have hP0 := S.ham_len hP'
    simp only [Q, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    simp only [List.length_cons] at hMlen; omega
  exact S.no_long_contradiction hQnd hQch (by omega)

/-- **Lemma 2.3(3)**: Every external vertex `u ∉ V₀ ∪ {v}` is adjacent to some `(x'_j)^+` (`1 ≤ j ≤ k`). -/
private lemma ext_adj_segment_head (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {u : β} (huP : u ∉ P') (huv : u ≠ S.v) :
    let Ts := splitByX S.X_G P'
    ∃ (j : ℕ) (hj : j < Ts.length), 1 ≤ j ∧ S.G.Adj u (Ts[j].head ((S.woodall hP').2.2.1 _ (List.getElem_mem hj))) := by
  intro Ts
  have hW := S.woodall hP'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, _, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  have hP'ne : P' ≠ [] := by
    obtain ⟨hI, _, _⟩ := interleave_ne_nil_head_last hlen hW.2.2.1; exact hPeq ▸ hI
  have hu_not_v : ¬S.G.Adj u S.v := fun h =>
    huP ((S.ham_mem_iff hP' u).mpr (List.mem_toFinset.mp (S.hXG_sub ((S.hv_adj u).mp h.symm))))
  have hu_not_head0 : ¬S.G.Adj u ((Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _))) := by
    intro hadj
    obtain ⟨hI, hIh, _⟩ := interleave_ne_nil_head_last hlen hW.2.2.1
    have hPhead : P'.head hP'ne = (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
      simpa only [← hPeq] using hIh
    have hQch : (u :: P').IsChain S.G.Adj := isChain_cons_of_head hP'ne (hPhead ▸ hadj) hP'.2.1
    exact S.no_long_contradiction (List.nodup_cons.mpr ⟨huP, hP'.1⟩) hQch (by rw [List.length_cons, S.ham_len hP']; omega)
  by_contra hnone; push Not at hnone
  let f : Fin (S.k + 1) → β := fun i => (Ts[i.1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _))
  have hf_mem : ∀ i : Fin (S.k + 1), f i ∈ Ts[i.1]'(by omega) := fun i => List.head_mem _
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hi_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    exact hTs_disj i.1 (by omega) j.1 (by omega) hi_ne (f i) (hf_mem i) (hij ▸ hf_mem j)
  let Hset : Finset β := Finset.univ.image f
  have hH_card : Hset.card = S.k + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hv_notH : S.v ∉ Hset := fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr
      (Or.inl ⟨Ts[i.1]'(by omega), List.getElem_mem _, hi ▸ hf_mem i⟩))
  have hu_notH : u ∉ Hset := fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact huP (hPeq ▸ (mem_interleave hlen u).mpr
      (Or.inl ⟨Ts[i.1]'(by omega), List.getElem_mem _, hi ▸ hf_mem i⟩))
  let I : Finset β := insert u (insert S.v Hset)
  have hI_card : I.card = S.k + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hu_notH]),
      Finset.card_insert_of_notMem hv_notH, hH_card]
  have hI_ind : S.G.IsIndepSet (I : Set β) := by
    intro a ha b hb hab hadj
    have hmem_Iplus : ∀ z ∈ insert S.v Hset, z = S.v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], z = T.head hT := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzH
      · exact Or.inl rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzH
        exact Or.inr ⟨Ts[i.1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
    have hu_not_ip : ∀ z ∈ insert S.v Hset, ¬S.G.Adj u z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzH
      · exact hu_not_v
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzH
        by_cases hi0 : i.1 = 0
        · have : f i = (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by simp [f, hi0]
          exact this ▸ hu_not_head0
        · exact hnone i.1 (by omega) (by omega)
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact hab rfl
    · exact hu_not_ip b hb' hadj
    · exact hu_not_ip a ha' hadj.symm
    · exact hW.2.2.2.2.1 a b (hmem_Iplus a ha') (hmem_Iplus b hb') hadj
  have := S.hα I hI_ind; omega

/-! ### Section 3: Master Lemma 1 (Lemmas 3.2–3.4, Formulas F1–F5) -/

/-- **Formula F1**: For any `1 ≤ i ≤ k`, `Ts[0].head` is NOT adjacent to `Ts[i].getLast`. -/
private lemma not_adj_head0_last_pos (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) :
    let Ts := splitByX S.X_G P'
    ¬S.G.Adj ((Ts[0]'(by have : Ts.length = S.k + 1 := (S.woodall hP').2.1; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))
             ((Ts[i]'(by have : Ts.length = S.k + 1 := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _))) := by
  intro Ts hadj
  have hW := S.woodall hP'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  by_cases hik_eq : i = S.k
  · subst hik_eq
    obtain ⟨hI, hIh, hIl⟩ := interleave_ne_nil_head_last hlen hW.2.2.1
    have hP'ne : P' ≠ [] := hPeq ▸ hI
    have hh : P'.head hP'ne = (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
      simpa only [← hPeq] using hIh
    have hl : P'.getLast hP'ne = (Ts[S.k]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by
      have heq : Ts[xs.length]'(by omega) = Ts[S.k]'(by omega) := by congr 1
      simpa only [← hPeq, heq] using hIl
    exact S.no_closing_edge hP' hP'ne (hh ▸ hl ▸ hadj)
  · have hilt : i < xs.length := by omega
    obtain ⟨L, M, D, hL, hM, hD, hPsplit, hLh, _, hMh, hMl, hDh, _, hL0, _, _⟩ :=
      split_two hlen hW.2.2.1 (a := 0) (b := i) (by omega) hilt
    have hP_eq : P' = L ++ xs[0] :: (M ++ xs[i] :: D) := hPeq.trans hPsplit
    have hPnd : (L ++ xs[0] :: (M ++ xs[i] :: D)).Nodup := hP_eq ▸ hP'.1
    have hPch : (L ++ xs[0] :: (M ++ xs[i] :: D)).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
    have ⟨hLnd, hx0R, hdisjL⟩ := List.nodup_append.mp hPnd
    have ⟨hx0_notR, hR1nd⟩ := List.nodup_cons.mp hx0R
    have ⟨hMnd, hxiD, hdisjM⟩ := List.nodup_append.mp hR1nd
    have ⟨hxi_notD, hDnd⟩ := List.nodup_cons.mp hxiD
    have hx0_ne_xi : xs[0] ≠ xs[i] := fun h => hx0_notR (List.mem_append_right M (h ▸ List.mem_cons_self))
    have hv_notP : S.v ∉ L ++ xs[0] :: (M ++ xs[i] :: D) := hP_eq ▸ S.ham_v_not_mem hP'
    have hxi_nev : xs[i] ≠ S.v := fun h => hv_notP (List.mem_append_right L (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
    have hv_nex0 : S.v ≠ xs[0] := fun h => hv_notP (List.mem_append_right L (h ▸ List.mem_cons_self))
    -- Formula F1: `Q1 := D.reverse ++ [xs[i], v, xs[0]] ++ M ++ L`
    let Q1 := D.reverse ++ [xs[i], S.v, xs[0]] ++ M ++ L
    have hQ1nd : Q1.Nodup := by
      refine list_nodup_append_four (List.nodup_reverse.mpr hDnd) (nodup_three hxi_nev hx0_ne_xi.symm hv_nex0) hMnd hLnd ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx h2; rw [List.mem_reverse] at hx
        rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hxi_notD hx
        · rcases List.mem_cons.mp h2' with rfl | h2''
          · exact hv_notP (List.mem_append_right L (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hx))))
          · rw [List.mem_singleton.mp h2''] at hx; exact hx0_notR (List.mem_append_right M (List.mem_cons_of_mem _ hx))
      · intro x hx hxM; rw [List.mem_reverse] at hx; exact hdisjM x hxM x (List.mem_cons_of_mem _ hx) rfl
      · intro x hx hxL; rw [List.mem_reverse] at hx
        exact hdisjL x hxL x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hx))) rfl
      · intro x hx hxM
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hdisjM (xs[i]) hxM (xs[i]) List.mem_cons_self rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right L (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
          · rw [List.mem_singleton.mp hx''] at hxM; exact hx0_notR (List.mem_append_left _ hxM)
      · intro x hx hxL
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hdisjL (xs[i]) hxL (xs[i]) (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)) rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hxL)
          · rw [List.mem_singleton.mp hx''] at hxL; exact hdisjL (xs[0]) hxL (xs[0]) List.mem_cons_self rfl
      · intro x hxM hxL; exact hdisjL x hxL x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
    have hLch : L.IsChain S.G.Adj := isChain_of_append_l_bj hPch
    have hM_ne : M ++ xs[i] :: D ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
    have ⟨hx0_R1h, hR1ch⟩ := isChain_cons_head_tail hM_ne (isChain_of_append_r_bj hPch)
    have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
    have ⟨hxi_Dhead, hDch⟩ := isChain_cons_head_tail hD (isChain_of_append_r_bj hR1ch)
    have hx0_Mhead : S.G.Adj xs[0] (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hx0_R1h
    have hxi_v : S.G.Adj xs[i] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem hilt))).symm
    have hv_x0 : S.G.Adj S.v xs[0] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem (by omega)))
    have hMl_Lh : S.G.Adj (M.getLast hM) (L.head hL) := by rw [hMl, hLh]; exact hadj.symm
    have hmid_ch : ([xs[i], S.v, xs[0]] : List β).IsChain S.G.Adj :=
      List.isChain_cons_cons.mpr ⟨hxi_v, List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_singleton _⟩⟩
    have hQ1ch : Q1.IsChain S.G.Adj := by
      have h12 : (D.reverse ++ [xs[i], S.v, xs[0]]).IsChain S.G.Adj :=
        isChain_append_adj_of (isChain_reverse_of hDch) hmid_ch (fun _ _ => by
          rw [List.getLast_reverse, List.head_cons]; exact hxi_Dhead.symm)
      have h123 : (D.reverse ++ [xs[i], S.v, xs[0]] ++ M).IsChain S.G.Adj :=
        isChain_append_adj_of h12 hMch (fun _ _ => by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simpa using hx0_Mhead)
      exact isChain_append_adj_of h123 hLch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hM]; exact hMl_Lh)
    have hQ1len : Q1.length = S.P₀.length + 1 := by
      have hPlen : P'.length = L.length + 1 + (M.length + 1 + D.length) := by
        rw [hP_eq]; simp; omega
      have hP0 := S.ham_len hP'
      simp only [Q1, List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega
    exact S.no_long_contradiction hQ1nd hQ1ch (by omega)

/-- **Lemma 3.2 (End-Chord)**: If `2 ≤ Ts[0].length`, then `Ts[0].head ~ Ts[0].getLast`. -/
private lemma end_chord_front (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') :
    let Ts := splitByX S.X_G P'
    have h0 : 0 < Ts.length := by have : Ts.length = S.k + 1 := (S.woodall hP').2.1; omega
    2 ≤ Ts[0].length →
    S.G.Adj (Ts[0].head ((S.woodall hP').2.2.1 _ (List.getElem_mem h0)))
            (Ts[0].getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem h0))) := by
  intro Ts h0 hlen2
  have hW := S.woodall hP'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, hTs_nd, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  let p1 := Ts[0].head (hW.2.2.1 _ (List.getElem_mem h0))
  have hp1_ne_last0 : p1 ≠ Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0)) :=
    head_ne_getLast_of_nodup_len2 (hW.2.2.1 _ (List.getElem_mem h0)) (hTs_nd 0 h0) hlen2
  by_contra hnotadj
  let f : Fin (S.k + 1) → β := fun i => (Ts[i.1]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))
  have hf_mem : ∀ i : Fin (S.k + 1), f i ∈ Ts[i.1]'(by omega) := fun i => List.getLast_mem _
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact hTs_disj i.1 (by omega) j.1 (by omega) (fun h => hne (Fin.ext h)) (f i)
      (hf_mem i) (hij ▸ hf_mem j)
  let Lset : Finset β := Finset.univ.image f
  have hL_card : Lset.card = S.k + 1 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hv_notL : S.v ∉ Lset := fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr
      (Or.inl ⟨Ts[i.1]'(by omega), List.getElem_mem _, hi ▸ hf_mem i⟩))
  have hp1_notL : p1 ∉ Lset := fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    by_cases hi0 : i.1 = 0
    · have : f i = Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0)) := by simp [f, hi0]
      exact hp1_ne_last0 (hi.symm.trans this)
    · exact hTs_disj 0 h0 i.1 (by omega) (by omega) p1 (List.head_mem _) (hi ▸ hf_mem i)
  have hp1_nev : p1 ≠ S.v := fun h => by
    have hp1m : p1 ∈ Ts[0] := List.head_mem _
    exact S.ham_v_not_mem hP'
      (hPeq ▸ (mem_interleave hlen S.v).mpr (Or.inl ⟨Ts[0], List.getElem_mem h0, h ▸ hp1m⟩))
  let I : Finset β := insert p1 (insert S.v Lset)
  have hI_card : I.card = S.k + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp1_nev, hp1_notL]),
      Finset.card_insert_of_notMem hv_notL, hL_card]
  have hI_ind : S.G.IsIndepSet (I : Set β) := by
    intro a ha b hb hab hadj
    have hmem_Im : ∀ z ∈ insert S.v Lset, z = S.v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], z = T.getLast hT := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzL
      · exact Or.inl rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzL
        exact Or.inr ⟨Ts[i.1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
    have hp1_not : ∀ z ∈ insert S.v Lset, ¬S.G.Adj p1 z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzL
      · intro h; exact splitByX_disjoint_X S.X_G P' Ts[0] (List.getElem_mem h0) p1 (List.head_mem _)
          ((S.hv_adj p1).mp h.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzL
        by_cases hi0 : i.1 = 0
        · have : f i = Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0)) := by simp [f, hi0]
          exact this ▸ hnotadj
        · exact S.not_adj_head0_last_pos hP' (by omega) (by omega)
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
    · exact hab rfl
    · exact hp1_not b hb' hadj
    · exact hp1_not a ha' hadj.symm
    · exact hW.2.2.2.2.2 a b (hmem_Im a ha') (hmem_Im b hb') hadj
  have := S.hα I hI_ind; omega

/-- Helper for Lemma 3.3 (Formulas F2 & F3): When `2 ≤ Ts[0].length`, no `z ∈ Ts[0] \ {Ts[0].getLast}`
is adjacent to `Ts[i].getLast` for any `1 ≤ i ≤ k`. -/
private lemma front_nonlast_not_adj_last_pos (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {z : β} (hz : z ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega))
    (hz_ne : z ≠ ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast
      ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) :
    ¬S.G.Adj z (((splitByX S.X_G P')[i]'(by have := (S.woodall hP').2.1; omega)).getLast
      ((S.woodall hP').2.2.1 _ (List.getElem_mem _))) := by
  intro hadj
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, hTs_nd, _, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  have ⟨hTs_ch, _⟩ := interleave_isChain_props hlen hW.2.2.1 (hPeq ▸ hP'.2.1)
  -- Split `Ts[0] = A1 ++ z :: A2` with `A2 ≠ []`.
  have hz' : z ∈ Ts[0] := hz
  obtain ⟨A1, A2, hT0eq⟩ := List.append_of_mem hz'
  have hT0ne : Ts[0] ≠ [] := hW.2.2.1 _ (List.getElem_mem h0)
  have hA2ne : A2 ≠ [] := by
    intro h0'; subst h0'
    apply hz_ne; change z = Ts[0].getLast hT0ne
    simp only [hT0eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  have hT0len2 : 2 ≤ Ts[0].length := by
    have := List.length_pos_of_ne_nil hA2ne; rw [hT0eq]; simp; omega
  have hchord := S.end_chord_front hP' hT0len2
  -- Build `H0 := A2 ++ A1 ++ [z]` covering `Ts[0]` and ending at `z`.
  let H0 : List β := A2 ++ (A1 ++ [z])
  have hA1z_ne : A1 ++ [z] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hH0_nd : H0.Nodup := by
    have hnd0 : (A1 ++ z :: A2).Nodup := hT0eq ▸ hTs_nd 0 h0
    have ⟨hA1nd, hzA2, hdisj⟩ := List.nodup_append.mp hnd0
    have ⟨hz_notA2, hA2nd⟩ := List.nodup_cons.mp hzA2
    refine List.nodup_append.mpr ⟨hA2nd,
      List.nodup_append.mpr ⟨hA1nd, List.nodup_singleton z, fun a ha b hb h => by
        subst h; rw [List.mem_singleton.mp hb] at ha; exact hdisj z ha z List.mem_cons_self rfl⟩,
      fun a ha b hb h => by
        subst h; rcases List.mem_append.mp hb with hb1 | hb2
        · exact hdisj a hb1 a (List.mem_cons_of_mem z ha) rfl
        · exact hz_notA2 (List.mem_singleton.mp hb2 ▸ ha)⟩
  have hH0_mem : ∀ u, u ∈ H0 ↔ u ∈ Ts[0] := fun u => by
    rw [hT0eq]; simp only [H0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hH0_len : H0.length = Ts[0].length := by rw [hT0eq]; simp [H0]; omega
  have hH0_ne : H0 ≠ [] := List.append_ne_nil_of_left_ne_nil hA2ne _
  have hH0_last : H0.getLast hH0_ne = z := by
    simp only [H0, List.getLast_append_of_ne_nil _ hA1z_ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_singleton]
  have hH0_ch : H0.IsChain S.G.Adj := by
    have hch0 : (A1 ++ z :: A2).IsChain S.G.Adj := hT0eq ▸ hTs_ch 0 h0
    have hA1z_ch : (A1 ++ [z]).IsChain S.G.Adj := by
      have h1 : A1 ++ z :: A2 = (A1 ++ [z]) ++ A2 := by simp
      exact isChain_of_append_l_bj (h1 ▸ hch0)
    have hA2_ch : A2.IsChain S.G.Adj := (isChain_cons_head_tail hA2ne (isChain_of_append_r_bj hch0)).2
    have hA2_last : A2.getLast hA2ne = Ts[0].getLast hT0ne := by
      simp only [hT0eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hA2ne]
    have hA1z_head : (A1 ++ [z]).head hA1z_ne = Ts[0].head hT0ne := by
      cases A1 with
      | nil => simp [hT0eq]
      | cons a s => simp [hT0eq]
    refine isChain_append_adj_of hA2_ch hA1z_ch (fun _ _ => ?_)
    rw [hA2_last, hA1z_head]; exact hchord.symm
  -- Now branch on `i = S.k` (Formula F2) vs `1 ≤ i < S.k` (Formula F3).
  by_cases hik_eq : i = S.k
  · subst hik_eq
    obtain ⟨hL, hR, hPsplit, _, _, _, hRl, hL0, _⟩ := split_one hlen hW.2.2.1 (by omega : 0 < xs.length)
    let R := interleave (Ts.drop 1) (xs.drop 1)
    have hP_eq : P' = Ts[0] ++ xs[0] :: R := hPeq.trans (by simpa only [hL0 rfl] using hPsplit)
    have hPnd : (Ts[0] ++ xs[0] :: R).Nodup := hP_eq ▸ hP'.1
    have hPch : (Ts[0] ++ xs[0] :: R).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
    have ⟨_, hx0R, hdisj0⟩ := List.nodup_append.mp hPnd
    have ⟨hx0_notR, hRnd⟩ := List.nodup_cons.mp hx0R
    have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: R := hP_eq ▸ S.ham_v_not_mem hP'
    -- Formula F2: `Q2 := H0 ++ R.reverse ++ [xs[0], v]`
    let Q2 := H0 ++ R.reverse ++ [xs[0], S.v]
    have hQ2nd : Q2.Nodup := by
      dsimp only [Q2]
      rw [List.append_assoc]
      refine List.nodup_append.mpr ⟨hH0_nd,
        List.nodup_append.mpr ⟨List.nodup_reverse.mpr hRnd,
          List.nodup_cons.mpr ⟨by simp [show xs[0] ≠ S.v from fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))],
            List.nodup_singleton _⟩,
          fun a ha b hb h => by
            subst h; rw [List.mem_reverse] at ha
            rcases List.mem_cons.mp hb with rfl | hb2
            · exact hx0_notR ha
            · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mp hb2 ▸ ha)))⟩,
        fun a ha b hb h => by
          subst h; have ha0 := (hH0_mem a).mp ha
          rcases List.mem_append.mp hb with hbR | hb2
          · exact hdisj0 a ha0 a (List.mem_cons_of_mem _ (List.mem_reverse.mp hbR)) rfl
          · rcases List.mem_cons.mp hb2 with rfl | hb3
            · exact hdisj0 _ ha0 _ List.mem_cons_self rfl
            · exact hv_notP (List.mem_append_left _ (List.mem_singleton.mp hb3 ▸ ha0))⟩
    have ⟨hx0_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj hPch)
    have hx0_v : S.G.Adj xs[0] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
    have hRl_eq : R.getLast hR = (Ts[S.k]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by
      have heq : Ts[xs.length]'(by omega) = Ts[S.k]'(by omega) := by congr 1
      simpa only [heq] using hRl
    have hQ2ch : Q2.IsChain S.G.Adj := by
      have h12 : (H0 ++ R.reverse).IsChain S.G.Adj :=
        isChain_append_adj_of hH0_ch (isChain_reverse_of hRch) (fun _ _ => by
          rw [hH0_last, List.head_reverse, hRl_eq]; exact hadj)
      exact isChain_append_adj_of h12 (List.isChain_cons_cons.mpr ⟨hx0_v, List.isChain_singleton _⟩) (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hR), List.getLast_reverse, List.head_cons]
        exact hx0_Rh.symm)
    have hQ2len : Q2.length = S.P₀.length + 1 := by
      have hPlen : P'.length = Ts[0].length + 1 + R.length := by rw [hP_eq]; simp; omega
      have hP0 := S.ham_len hP'
      simp only [Q2, List.length_append, List.length_reverse, List.length_cons, List.length_nil, hH0_len]; omega
    exact S.no_long_contradiction hQ2nd hQ2ch (by omega)
  · have hilt : i < xs.length := by omega
    obtain ⟨L, M, D, _, hM, hD, hPsplit, _, _, _, hMl, _, _, hL0, _, _⟩ :=
      split_two hlen hW.2.2.1 (a := 0) (b := i) (by omega) hilt
    have hP_eq : P' = Ts[0] ++ xs[0] :: (M ++ xs[i] :: D) := hPeq.trans (by simpa only [hL0 rfl] using hPsplit)
    have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[i] :: D)).Nodup := hP_eq ▸ hP'.1
    have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[i] :: D)).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
    have ⟨_, hx0R, hdisj0⟩ := List.nodup_append.mp hPnd
    have ⟨hx0_notR, hR1nd⟩ := List.nodup_cons.mp hx0R
    have ⟨hMnd, hxiD, hdisjM⟩ := List.nodup_append.mp hR1nd
    have ⟨hxi_notD, hDnd⟩ := List.nodup_cons.mp hxiD
    have hx0_ne_xi : xs[0] ≠ xs[i] := fun h => hx0_notR (List.mem_append_right M (h ▸ List.mem_cons_self))
    have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[i] :: D) := hP_eq ▸ S.ham_v_not_mem hP'
    have hx0_nev : xs[0] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
    have hv_nexi : S.v ≠ xs[i] := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
    -- Formula F3: `Q3 := H0 ++ M.reverse ++ [xs[0], v, xs[i]] ++ D`
    let Q3 := H0 ++ M.reverse ++ [xs[0], S.v, xs[i]] ++ D
    have hQ3nd : Q3.Nodup := by
      refine list_nodup_append_four hH0_nd (List.nodup_reverse.mpr hMnd) (nodup_three hx0_nev hx0_ne_xi hv_nexi) hDnd ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx hxM; rw [List.mem_reverse] at hxM
        exact hdisj0 x ((hH0_mem x).mp hx) x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
      · intro x hx hx3; have hx0 := (hH0_mem x).mp hx
        rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hdisj0 _ hx0 _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hx0)
          · exact hdisj0 _ hx0 _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))) rfl
      · intro x hx hxD
        exact hdisj0 x ((hH0_mem x).mp hx) x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxD))) rfl
      · intro x hxM hx3; rw [List.mem_reverse] at hxM
        rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hx0_notR (List.mem_append_left _ hxM)
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
          · exact hdisjM x hxM x (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
      · intro x hxM hxD; rw [List.mem_reverse] at hxM
        exact hdisjM x hxM x (List.mem_cons_of_mem _ hxD) rfl
      · intro x hx3 hxD
        rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hx0_notR (List.mem_append_right M (List.mem_cons_of_mem _ hxD))
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxD))))
          · exact hxi_notD (List.mem_singleton.mp hx'' ▸ hxD)
    have hM_ne : M ++ xs[i] :: D ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
    have ⟨hx0_R1h, hR1ch⟩ := isChain_cons_head_tail hM_ne (isChain_of_append_r_bj hPch)
    have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
    have ⟨hxi_Dh, hDch⟩ := isChain_cons_head_tail hD (isChain_of_append_r_bj hR1ch)
    have hx0_Mh : S.G.Adj xs[0] (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hx0_R1h
    have hx0_v : S.G.Adj xs[0] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
    have hv_xi : S.G.Adj S.v xs[i] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem hilt))
    have hQ3ch : Q3.IsChain S.G.Adj := by
      have h12 : (H0 ++ M.reverse).IsChain S.G.Adj :=
        isChain_append_adj_of hH0_ch (isChain_reverse_of hMch) (fun _ _ => by
          rw [hH0_last, List.head_reverse, hMl]; exact hadj)
      have h123 : (H0 ++ M.reverse ++ [xs[0], S.v, xs[i]]).IsChain S.G.Adj :=
        isChain_append_adj_of h12 (List.isChain_cons_cons.mpr ⟨hx0_v, List.isChain_cons_cons.mpr ⟨hv_xi, List.isChain_singleton _⟩⟩)
          (fun _ _ => by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM), List.getLast_reverse, List.head_cons]; exact hx0_Mh.symm)
      exact isChain_append_adj_of h123 hDch (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simpa using hxi_Dh)
    have hQ3len : Q3.length = S.P₀.length + 1 := by
      have hPlen : P'.length = Ts[0].length + 1 + (M.length + 1 + D.length) := by rw [hP_eq]; simp; omega
      have hP0 := S.ham_len hP'
      simp only [Q3, List.length_append, List.length_reverse, List.length_cons, List.length_nil, hH0_len]; omega
    exact S.no_long_contradiction hQ3nd hQ3ch (by omega)

/-- **Lemma 3.3**: The front segment `Ts[0]` of every `P' ∈ 𝒫` is a clique in `G`. -/
private lemma front_clique (S : BJSetup β) {P' : List β} (hP' : S.IsHam P') :
    let Ts := splitByX S.X_G P'
    have h0 : 0 < Ts.length := by have : Ts.length = S.k + 1 := (S.woodall hP').2.1; omega
    ∀ u ∈ Ts[0], ∀ w ∈ Ts[0], u ≠ w → S.G.Adj u w := by
  intro Ts h0 u hu w hw huw
  have hW := S.woodall hP'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, _, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  let a0 := Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0))
  have hnot_v : ∀ z ∈ Ts[0], ¬S.G.Adj z S.v := fun z hz h =>
    splitByX_disjoint_X S.X_G P' Ts[0] (List.getElem_mem h0) z hz ((S.hv_adj z).mp h.symm)
  have hmem_T0_not_v : ∀ z ∈ Ts[0], z ≠ S.v := fun z hz h =>
    S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr (Or.inl ⟨Ts[0], List.getElem_mem h0, h ▸ hz⟩))
  -- Helper: any `z ∈ Ts[0] \ {a0}` is adjacent to `a0`.
  have hadj_a0 : ∀ z ∈ Ts[0], z ≠ a0 → S.G.Adj z a0 := by
    intro z hz hza0
    by_contra hnot
    let f : Fin (S.k + 1) → β := fun i => (Ts[i.1]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))
    have hf_mem : ∀ i : Fin (S.k + 1), f i ∈ Ts[i.1]'(by omega) := fun i => List.getLast_mem _
    have hf_inj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact hTs_disj i.1 (by omega) j.1 (by omega) (fun h => hne (Fin.ext h)) (f i)
        (hf_mem i) (hij ▸ hf_mem j)
    let Lset : Finset β := Finset.univ.image f
    have hL_card : Lset.card = S.k + 1 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hv_notL : S.v ∉ Lset := fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr
        (Or.inl ⟨Ts[i.1]'(by omega), List.getElem_mem _, hi ▸ hf_mem i⟩))
    have hz_notL : z ∉ Lset := fun hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      by_cases hi0 : i.1 = 0
      · exact hza0 (hi.symm.trans (by simp [f, a0, hi0]))
      · exact hTs_disj 0 h0 i.1 (by omega) (by omega) z hz (hi ▸ hf_mem i)
    let I : Finset β := insert z (insert S.v Lset)
    have hI_card : I.card = S.k + 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hmem_T0_not_v z hz, hz_notL]),
        Finset.card_insert_of_notMem hv_notL, hL_card]
    have hI_ind : S.G.IsIndepSet (I : Set β) := by
      intro x hx y hy hxy hadj
      have hmem_Im : ∀ q ∈ insert S.v Lset, q = S.v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], q = T.getLast hT := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqL
        · exact Or.inl rfl
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqL
          exact Or.inr ⟨Ts[i.1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
      have hz_not : ∀ q ∈ insert S.v Lset, ¬S.G.Adj z q := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqL
        · exact hnot_v z hz
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqL
          by_cases hi0 : i.1 = 0
          · exact (show f i = a0 by simp [f, a0, hi0]) ▸ hnot
          · exact S.front_nonlast_not_adj_last_pos hP' hz hza0 (by omega) (by omega)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · exact hxy rfl
      · exact hz_not y hy' hadj
      · exact hz_not x hx' hadj.symm
      · exact hW.2.2.2.2.2 x y (hmem_Im x hx') (hmem_Im y hy') hadj
    have := S.hα I hI_ind; omega
  by_cases hua : u = a0
  · subst hua; exact (hadj_a0 w hw huw.symm).symm
  · by_cases hwa : w = a0
    · subst hwa; exact hadj_a0 u hu hua
    · by_contra hnot
      -- `{u, w, v} ∪ {Ts[1].getLast, ..., Ts[k].getLast}` has size `k + 3`!
      let f : Fin S.k → β := fun i => (Ts[i.1 + 1]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))
      have hf_mem : ∀ i : Fin S.k, f i ∈ Ts[i.1 + 1]'(by omega) := fun i => List.getLast_mem _
      have hf_inj : Function.Injective f := fun i j hij => by
        by_contra hne
        exact hTs_disj (i.1 + 1) (by omega) (j.1 + 1) (by omega) (fun h => hne (Fin.ext (by omega)))
          (f i) (hf_mem i) (hij ▸ hf_mem j)
      let Lset : Finset β := Finset.univ.image f
      have hL_card : Lset.card = S.k := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hv_notL : S.v ∉ Lset := fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr
          (Or.inl ⟨Ts[i.1 + 1]'(by omega), List.getElem_mem _, hi ▸ hf_mem i⟩))
      have hu_notL : u ∉ Lset := fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        exact hTs_disj 0 h0 (i.1 + 1) (by omega) (by omega) u hu (hi ▸ hf_mem i)
      have hw_notL : w ∉ Lset := fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        exact hTs_disj 0 h0 (i.1 + 1) (by omega) (by omega) w hw (hi ▸ hf_mem i)
      let I : Finset β := insert u (insert w (insert S.v Lset))
      have hI_card : I.card = S.k + 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huw, hmem_T0_not_v u hu, hu_notL]),
          Finset.card_insert_of_notMem (by simp [hmem_T0_not_v w hw, hw_notL]),
          Finset.card_insert_of_notMem hv_notL, hL_card]
      have hI_ind : S.G.IsIndepSet (I : Set β) := by
        intro x hx y hy hxy hadj
        have hmem_Im : ∀ q ∈ insert S.v Lset, q = S.v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], q = T.getLast hT := by
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqL
          · exact Or.inl rfl
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqL
            exact Or.inr ⟨Ts[i.1 + 1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
        have hz_not : ∀ z ∈ Ts[0], z ≠ a0 → ∀ q ∈ insert S.v Lset, ¬S.G.Adj z q := by
          intro z hz hza q hq; rcases Finset.mem_insert.mp hq with rfl | hqL
          · exact hnot_v z hz
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hqL
            exact S.front_nonlast_not_adj_last_pos hP' hz hza (by omega) (by omega)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx1
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
          · exact hxy rfl
          · rcases Finset.mem_insert.mp hy1 with rfl | hy2
            · exact hnot hadj
            · exact hz_not _ hu hua y hy2 hadj
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
            · exact hnot hadj.symm
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · exact hxy rfl
              · exact hz_not _ hw hwa y hy2 hadj
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy1
            · exact hz_not _ hu hua x hx2 hadj.symm
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · exact hz_not _ hw hwa x hx2 hadj.symm
              · exact hW.2.2.2.2.2 x y (hmem_Im x hx2) (hmem_Im y hy2) hadj
      have := S.hα I hI_ind; omega

/-- **Lemma 4.1(2) (Front Clique Reordering)**: For any `z ∈ Ts[0] \ {Ts[0].getLast}`, we can reorder
the clique `Ts[0]` to start at `z` and still end at `Ts[0].getLast`, preserving all other segments and `xs`. -/
private lemma reorder_front (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {z : β} (hz : z ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega))
    (hz_ne : z ≠ ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast
      ((S.woodall hP').2.2.1 _ (List.getElem_mem _))) :
    ∃ P'' : List β, S.IsHam P'' ∧
      ∃ T0' : List β, ∃ hT0' : T0' ≠ [],
        splitByX S.X_G P'' = T0' :: (splitByX S.X_G P').tail ∧
        P''.filter (fun u => decide (u ∈ S.X_G)) = P'.filter (fun u => decide (u ∈ S.X_G)) ∧
        T0'.toFinset = ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).toFinset ∧
        T0'.head hT0' = z ∧
        T0'.getLast hT0' = ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast
          ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have hclq := S.front_clique hP'
  let a0 := Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0))
  obtain ⟨T0', hT0'ne, hT0'nd, hT0'ch, hT0'mem, hT0'h, hT0'l⟩ :=
    clique_chain_between_bj (S := Ts[0].toFinset)
      (fun u hu w hw hne => hclq u (List.mem_toFinset.mp hu) w (List.mem_toFinset.mp hw) hne)
      (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (List.getLast_mem _)) hz_ne
  obtain ⟨_, hR, hPsplit, _, _, _, _, hL0, _⟩ := split_one hlen hW.2.2.1 (by omega : 0 < xs.length)
  let R := interleave (Ts.drop 1) (xs.drop 1)
  have hP_eq : P' = Ts[0] ++ xs[0] :: R := hPeq.trans (by simpa only [hL0 rfl] using hPsplit)
  let P'' := T0' ++ xs[0] :: R
  have hT0'set : T0'.toFinset = Ts[0].toFinset := by
    ext u; simp only [List.mem_toFinset, hT0'mem]
  have hP''nd : P''.Nodup := by
    have ⟨_, hx0R, hdisj0⟩ := List.nodup_append.mp (hP_eq ▸ hP'.1)
    exact List.nodup_append.mpr ⟨hT0'nd, hx0R, fun a ha b hb h =>
      hdisj0 a (List.mem_toFinset.mp (hT0'mem a |>.mp ha)) b hb h⟩
  have hP''ch : P''.IsChain S.G.Adj := by
    have hPch : (Ts[0] ++ xs[0] :: R).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
    have hx0Rch : (xs[0] :: R).IsChain S.G.Adj := isChain_of_append_r_bj hPch
    have ha0_x0 : S.G.Adj a0 xs[0] := adj_across_append_bj hPch (hW.2.2.1 _ (List.getElem_mem h0)) (List.cons_ne_nil _ _)
    exact isChain_append_adj_of hT0'ch hx0Rch (fun _ _ => by rw [hT0'l, List.head_cons]; exact ha0_x0)
  have hP''set : P''.toFinset = S.P₀.toFinset := by
    rw [← hP'.2.2, hP_eq]
    ext u; simp only [P'', List.mem_toFinset, List.mem_append, hT0'mem]
  have hxs_eq : xs = xs[0] :: xs.tail := by
    have := List.drop_eq_getElem_cons (by omega : 0 < xs.length)
    simpa only [List.drop_zero, zero_add, List.drop_one] using this
  have hP''_inter : P'' = interleave (T0' :: Ts.tail) xs := by
    have hdrop1_Ts : Ts.drop 1 = Ts.tail := List.drop_one
    have hdrop1_xs : xs.drop 1 = xs.tail := List.drop_one
    conv_rhs => rw [hxs_eq]
    simp only [interleave, P'', R, hdrop1_Ts, hdrop1_xs]
  have ⟨hsp1, hsp2⟩ := splitByX_interleave S.X_G (Ts := T0' :: Ts.tail) (xs := xs)
    (by simp; omega)
    (fun x hx => (S.ham_xs_mem hP' x).mp hx)
    (fun T hT u hu => by
      rcases List.mem_cons.mp hT with rfl | hTt
      · exact splitByX_disjoint_X S.X_G P' Ts[0] (List.getElem_mem h0) u (List.mem_toFinset.mp ((hT0'mem u).mp hu))
      · exact splitByX_disjoint_X S.X_G P' T (List.mem_of_mem_tail hTt) u hu)
  exact ⟨P'', ⟨hP''nd, hP''ch, hP''set⟩, T0', hT0'ne, hP''_inter ▸ hsp1, hP''_inter ▸ hsp2, hT0'set, hT0'h, hT0'l⟩

/-- Helper (Formula F4): If `Ts[0].head ~ w ∈ Ts[k]` with `w ≠ Ts[k].head, Ts[k].getLast`, contradiction. -/
private lemma front_interior_isolated_last (S : BJSetup β) {P'' : List β} (hP'' : S.IsHam P'')
    {w : β}
    (hwTj : w ∈ (splitByX S.X_G P'')[S.k]'(by have := (S.woodall hP'').2.1; omega))
    (hw_ne_head : w ≠ ((splitByX S.X_G P'')[S.k]'(by have := (S.woodall hP'').2.1; omega)).head
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _)))
    (hw_ne_last : w ≠ ((splitByX S.X_G P'')[S.k]'(by have := (S.woodall hP'').2.1; omega)).getLast
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _)))
    (hzw : S.G.Adj (((splitByX S.X_G P'')[0]'(by have := (S.woodall hP'').2.1; omega)).head
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _))) w) :
    False := by
  have hW := S.woodall hP''
  let Ts := splitByX S.X_G P''
  let xs := P''.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hj : S.k < Ts.length := by omega
  have hPeq : P'' = interleave Ts xs := (interleave_splitByX S.X_G P'').symm
  have ⟨hTs_ch, _⟩ := interleave_isChain_props hlen hW.2.2.1 (hPeq ▸ hP''.2.1)
  obtain ⟨B1, B2, hTkeq⟩ := List.append_of_mem (show w ∈ Ts[S.k]'hj from hwTj)
  have hB1ne : B1 ≠ [] := by
    intro h0'; subst h0'; apply hw_ne_head; simp [Ts, hTkeq]
  have hB2ne : B2 ≠ [] := by
    intro h0'; subst h0'; apply hw_ne_last
    change w = (Ts[S.k]'hj).getLast _
    simp only [hTkeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
  have hTk_chord : S.G.Adj ((Ts[S.k]'hj).head (hW.2.2.1 _ (List.getElem_mem hj)))
                           ((Ts[S.k]'hj).getLast (hW.2.2.1 _ (List.getElem_mem hj))) := by
    have ⟨hrev_Ts, _⟩ := S.splitByX_reverse hP''
    have hWr := S.woodall (S.ham_reverse hP'')
    have hTr_len : (splitByX S.X_G P''.reverse).length = S.k + 1 := hWr.2.1
    have hT0rev : (splitByX S.X_G P''.reverse)[0]'(by omega) = (Ts[S.k]'hj).reverse := by
      simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
    have hlen2 : 2 ≤ ((splitByX S.X_G P''.reverse)[0]'(by omega)).length := by
      rw [hT0rev, List.length_reverse, hTkeq]
      have := List.length_pos_of_ne_nil hB1ne; simp; omega
    have hc := S.end_chord_front (S.ham_reverse hP'') hlen2
    have h1 : ((splitByX S.X_G P''.reverse)[0]'(by omega)).head (hWr.2.2.1 _ (List.getElem_mem _)) =
        (Ts[S.k]'hj).getLast (hW.2.2.1 _ (List.getElem_mem hj)) := by
      simp only [hT0rev, List.head_reverse]
    have h2 : ((splitByX S.X_G P''.reverse)[0]'(by omega)).getLast (hWr.2.2.1 _ (List.getElem_mem _)) =
        (Ts[S.k]'hj).head (hW.2.2.1 _ (List.getElem_mem hj)) := by
      simp only [hT0rev, List.getLast_reverse]
    rw [h1, h2] at hc; exact hc.symm
  obtain ⟨hL1_raw, _, hPsplit, hL1h, _, _, _, _, hRlast⟩ := split_one hlen hW.2.2.1 (by omega : S.k - 1 < xs.length)
  let L1 := interleave (Ts.take S.k) (xs.take (S.k - 1))
  have hL1 : L1 ≠ [] := by simpa only [L1, show S.k - 1 + 1 = S.k by omega] using hL1_raw
  have hP_eq : P'' = L1 ++ xs[S.k - 1] :: (B1 ++ w :: B2) := by
    have hR_eq : interleave (Ts.drop S.k) (xs.drop S.k) = Ts[S.k]'hj := by
      have h1 := hRlast (by omega)
      have hidx : Ts[xs.length]'(by omega) = Ts[S.k]'hj := by congr 1
      simpa only [show S.k - 1 + 1 = S.k by omega, hidx] using h1
    have hsp' : interleave Ts xs = L1 ++ xs[S.k - 1] :: Ts[S.k]'hj := by
      simpa only [L1, show S.k - 1 + 1 = S.k by omega, hR_eq] using hPsplit
    exact hPeq.trans (hsp'.trans (by rw [hTkeq]))
  have hPnd : (L1 ++ xs[S.k - 1] :: (B1 ++ w :: B2)).Nodup := hP_eq ▸ hP''.1
  have hPch : (L1 ++ xs[S.k - 1] :: (B1 ++ w :: B2)).IsChain S.G.Adj := hP_eq ▸ hP''.2.1
  have ⟨hL1nd, hxkR, hdisjL1⟩ := List.nodup_append.mp hPnd
  have ⟨hxk_notR, hBnd⟩ := List.nodup_cons.mp hxkR
  have ⟨hB1nd, hwB2, hdisjB1⟩ := List.nodup_append.mp hBnd
  have ⟨hw_notB2, hB2nd⟩ := List.nodup_cons.mp hwB2
  have hv_notP : S.v ∉ L1 ++ xs[S.k - 1] :: (B1 ++ w :: B2) := hP_eq ▸ S.ham_v_not_mem hP''
  let Q4 := B1.reverse ++ B2.reverse ++ (w :: L1) ++ [xs[S.k - 1], S.v]
  have hQ4nd : Q4.Nodup := by
    refine list_nodup_append_four (List.nodup_reverse.mpr hB1nd) (List.nodup_reverse.mpr hB2nd)
      (List.nodup_cons.mpr ⟨fun hwL1 => hdisjL1 w hwL1 w (List.mem_cons_of_mem _ (List.mem_append_right B1 List.mem_cons_self)) rfl, hL1nd⟩)
      (List.nodup_cons.mpr ⟨by simp [show xs[S.k - 1] ≠ S.v from fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))], List.nodup_singleton _⟩)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hx2; rw [List.mem_reverse] at hx1 hx2; exact hdisjB1 x hx1 x (List.mem_cons_of_mem _ hx2) rfl
    · intro x hx1 hxwL; rw [List.mem_reverse] at hx1
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · exact hdisjB1 _ hx1 _ List.mem_cons_self rfl
      · exact hdisjL1 x hxL1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)) rfl
    · intro x hx1 hxxv; rw [List.mem_reverse] at hx1
      rcases List.mem_cons.mp hxxv with rfl | hxv
      · exact hxk_notR (List.mem_append_left _ hx1)
      · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_singleton.mp hxv ▸ hx1))))
    · intro x hx2 hxwL; rw [List.mem_reverse] at hx2
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · exact hw_notB2 hx2
      · exact hdisjL1 x hxL1 x (List.mem_cons_of_mem _ (List.mem_append_right B1 (List.mem_cons_of_mem _ hx2))) rfl
    · intro x hx2 hxxv; rw [List.mem_reverse] at hx2
      rcases List.mem_cons.mp hxxv with rfl | hxv
      · exact hxk_notR (List.mem_append_right B1 (List.mem_cons_of_mem _ hx2))
      · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right B1 (List.mem_cons_of_mem _ (List.mem_singleton.mp hxv ▸ hx2)))))
    · intro x hxwL hxxv
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · rcases List.mem_cons.mp hxxv with h | h
        · exact hxk_notR (List.mem_append_right B1 (h ▸ List.mem_cons_self))
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right B1 (List.mem_singleton.mp h ▸ List.mem_cons_self))))
      · rcases List.mem_cons.mp hxxv with rfl | hxv
        · exact hdisjL1 _ hxL1 _ List.mem_cons_self rfl
        · exact hv_notP (List.mem_append_left _ (List.mem_singleton.mp hxv ▸ hxL1))
  have hL1ch : L1.IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hBch : (B1 ++ w :: B2).IsChain S.G.Adj := hTkeq ▸ hTs_ch S.k hj
  have hB1ch : B1.IsChain S.G.Adj := isChain_of_append_l_bj hBch
  have ⟨hw_B2h, hB2ch⟩ := isChain_cons_head_tail hB2ne (isChain_of_append_r_bj hBch)
  have hB1h_B2l : S.G.Adj (B1.head hB1ne) (B2.getLast hB2ne) := by
    have h1 : B1.head hB1ne = (Ts[S.k]'hj).head (hW.2.2.1 _ (List.getElem_mem hj)) := by
      simp only [hTkeq, List.head_append_of_ne_nil hB1ne]
    have h2 : B2.getLast hB2ne = (Ts[S.k]'hj).getLast (hW.2.2.1 _ (List.getElem_mem hj)) := by
      simp only [hTkeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hB2ne]
    rw [h1, h2]; exact hTk_chord
  have hL1h_eq : L1.head hL1 = (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
    simpa only [L1, show S.k - 1 + 1 = S.k by omega] using hL1h
  have hL1l_xk : S.G.Adj (L1.getLast hL1) xs[S.k - 1] := adj_across_append_bj hPch hL1 (List.cons_ne_nil _ _)
  have hxk_v : S.G.Adj xs[S.k - 1] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP'' _).mp (List.getElem_mem _))).symm
  have hQ4ch : Q4.IsChain S.G.Adj := by
    have h12 : (B1.reverse ++ B2.reverse).IsChain S.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hB1ch) (isChain_reverse_of hB2ch) (fun _ _ => by
        rw [List.getLast_reverse, List.head_reverse]; exact hB1h_B2l)
    have h3 : (w :: L1).IsChain S.G.Adj := isChain_cons_of_head hL1 (hL1h_eq ▸ hzw.symm) hL1ch
    have h123 : (B1.reverse ++ B2.reverse ++ (w :: L1)).IsChain S.G.Adj :=
      isChain_append_adj_of h12 h3 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hB2ne), List.getLast_reverse, List.head_cons]
        exact hw_B2h.symm)
    exact isChain_append_adj_of h123 (List.isChain_cons_cons.mpr ⟨hxk_v, List.isChain_singleton _⟩) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hL1, List.head_cons]
      exact hL1l_xk)
  have hQ4len : Q4.length = S.P₀.length + 1 := by
    have hPlen : P''.length = L1.length + 1 + (B1.length + 1 + B2.length) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP''
    simp only [Q4, List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega
  exact S.no_long_contradiction hQ4nd hQ4ch (by omega)

/-- Helper (Formula F5): If `Ts[0].head ~ w ∈ Ts[j]` (`1 ≤ j < k`, `w ≠ Ts[j].head, Ts[j].getLast`),
then for all `1 ≤ i1 ≤ j ≤ i2 < k`, `¬S.G.Adj Ts[i1].head Ts[i2].getLast`. -/
private lemma front_interior_isolated_mid_F5 (S : BJSetup β) {P'' : List β} (hP'' : S.IsHam P'')
    {j : ℕ} (_hj1 : 1 ≤ j) (hj_lt_k : j < S.k)
    {w : β}
    (hwTj : w ∈ (splitByX S.X_G P'')[j]'(by have := (S.woodall hP'').2.1; omega))
    (hw_ne_head : w ≠ ((splitByX S.X_G P'')[j]'(by have := (S.woodall hP'').2.1; omega)).head
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _)))
    (hw_ne_last : w ≠ ((splitByX S.X_G P'')[j]'(by have := (S.woodall hP'').2.1; omega)).getLast
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _)))
    (hzw : S.G.Adj (((splitByX S.X_G P'')[0]'(by have := (S.woodall hP'').2.1; omega)).head
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _))) w)
    {i1 i2 : ℕ} (hi1_pos : 1 ≤ i1) (hi1 : i1 ≤ j) (hi2_ge : j ≤ i2) (hi2 : i2 < S.k) :
    ¬S.G.Adj (((splitByX S.X_G P'')[i1]'(by have := (S.woodall hP'').2.1; omega)).head
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _)))
      (((splitByX S.X_G P'')[i2]'(by have := (S.woodall hP'').2.1; omega)).getLast
      ((S.woodall hP'').2.2.1 _ (List.getElem_mem _))) := by
  intro hadj_ab
  have hW := S.woodall hP''
  let Ts := splitByX S.X_G P''
  let xs := P''.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P'' = interleave Ts xs := (interleave_splitByX S.X_G P'').symm
  have ⟨_, _, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP''.1)
  let a := i1 - 1
  obtain ⟨L1, M, R2, hL1, hM, hR2, hPsplit, hL1h, _, hMh, hMl, _, _, _, _, hM_mem⟩ :=
    split_two hlen hW.2.2.1 (a := a) (b := i2) (by omega) (by omega)
  have hP_eq : P'' = L1 ++ xs[a] :: (M ++ xs[i2] :: R2) := hPeq.trans hPsplit
  have hwM : w ∈ M := hM_mem j hj (by omega) hi2_ge w hwTj
  obtain ⟨M1, M2, hMeq⟩ := List.append_of_mem hwM
  have hM1ne : M1 ≠ [] := fun h0' => by
    subst h0'
    have heq : M.head hM = w := by simp [hMeq]
    have hMh' : M.head hM = (Ts[i1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
      simpa only [show a + 1 = i1 by omega] using hMh
    by_cases hji1 : j = i1
    · subst hji1; exact hw_ne_head (heq.symm.trans hMh')
    · exact hTs_disj j hj i1 (by omega) hji1 w hwTj (heq.symm.trans hMh' ▸ List.head_mem _)
  have hM2ne : M2 ≠ [] := fun h0' => by
    subst h0'
    have heq : M.getLast hM = w := by
      simp only [hMeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    by_cases hji2 : j = i2
    · subst hji2; exact hw_ne_last (heq.symm.trans hMl)
    · exact hTs_disj j hj i2 (by omega) hji2 w hwTj (heq.symm.trans hMl ▸ List.getLast_mem _)
  have hP_eq2 : P'' = L1 ++ xs[a] :: (M1 ++ w :: M2 ++ xs[i2] :: R2) := hP_eq.trans (by rw [hMeq])
  have hPnd : (L1 ++ xs[a] :: (M1 ++ w :: M2 ++ xs[i2] :: R2)).Nodup := hP_eq2 ▸ hP''.1
  have hPch : (L1 ++ xs[a] :: (M1 ++ w :: M2 ++ xs[i2] :: R2)).IsChain S.G.Adj := hP_eq2 ▸ hP''.2.1
  have ⟨hL1nd, hxaR, hdisjL1⟩ := List.nodup_append.mp hPnd
  have ⟨hxa_notR, hR1nd⟩ := List.nodup_cons.mp hxaR
  have ⟨hMnd, hxbR2, hdisjM⟩ := List.nodup_append.mp hR1nd
  have ⟨hxb_notR2, hR2nd⟩ := List.nodup_cons.mp hxbR2
  have ⟨hM1nd, hwM2, hdisjM1⟩ := List.nodup_append.mp hMnd
  have ⟨hw_notM2, hM2nd⟩ := List.nodup_cons.mp hwM2
  have hv_notP : S.v ∉ L1 ++ xs[a] :: (M1 ++ w :: M2 ++ xs[i2] :: R2) := hP_eq2 ▸ S.ham_v_not_mem hP''
  have hxa_ne_xb : xs[a] ≠ xs[i2] := fun h => hxa_notR (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hxa_nev : xs[a] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hv_nexb : S.v ≠ xs[i2] := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ List.mem_cons_self))))
  let Q5 := M1.reverse ++ M2.reverse ++ (w :: L1) ++ ([xs[a], S.v, xs[i2]] ++ R2)
  have htail_nd : ([xs[a], S.v, xs[i2]] ++ R2).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_three hxa_nev hxa_ne_xb hv_nexb, hR2nd, fun x hx y hy h => ?_⟩
    subst h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hxa_notR (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hy))))
      · exact hxb_notR2 (List.mem_singleton.mp hx'' ▸ hy)
  have hQ5nd : Q5.Nodup := by
    refine list_nodup_append_four (List.nodup_reverse.mpr hM1nd) (List.nodup_reverse.mpr hM2nd)
      (List.nodup_cons.mpr ⟨fun hwL1 => hdisjL1 w hwL1 w (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right M1 List.mem_cons_self))) rfl, hL1nd⟩)
      htail_nd ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hx2; rw [List.mem_reverse] at hx1 hx2; exact hdisjM1 x hx1 x (List.mem_cons_of_mem _ hx2) rfl
    · intro x hx1 hxwL; rw [List.mem_reverse] at hx1
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · exact hdisjM1 _ hx1 _ List.mem_cons_self rfl
      · exact hdisjL1 x hxL1 x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx1))) rfl
    · intro x hx1 hxt; rw [List.mem_reverse] at hx1
      rcases List.mem_append.mp hxt with hx3 | hxR2
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hxa_notR (List.mem_append_left _ (List.mem_append_left _ hx1))
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx1))))
          · exact hdisjM _ (List.mem_append_left _ hx1) _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
      · exact hdisjM x (List.mem_append_left _ hx1) x (List.mem_cons_of_mem _ hxR2) rfl
    · intro x hx2 hxwL; rw [List.mem_reverse] at hx2
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · exact hw_notM2 hx2
      · exact hdisjL1 x hxL1 x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right M1 (List.mem_cons_of_mem _ hx2)))) rfl
    · intro x hx2 hxt; rw [List.mem_reverse] at hx2
      rcases List.mem_append.mp hxt with hx3 | hxR2
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hxa_notR (List.mem_append_left _ (List.mem_append_right M1 (List.mem_cons_of_mem _ hx2)))
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right M1 (List.mem_cons_of_mem _ hx2)))))
          · exact hdisjM _ (List.mem_append_right M1 (List.mem_cons_of_mem _ hx2)) _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
      · exact hdisjM x (List.mem_append_right M1 (List.mem_cons_of_mem _ hx2)) x (List.mem_cons_of_mem _ hxR2) rfl
    · intro x hxwL hxt
      rcases List.mem_cons.mp hxwL with rfl | hxL1
      · rcases List.mem_append.mp hxt with hx3 | hxR2
        · rcases List.mem_cons.mp hx3 with h | hx'
          · exact hxa_notR (List.mem_append_left _ (List.mem_append_right M1 (h ▸ List.mem_cons_self)))
          · rcases List.mem_cons.mp hx' with h | hx''
            · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right M1 (h ▸ List.mem_cons_self)))))
            · exact hdisjM _ (List.mem_append_right M1 List.mem_cons_self) _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
        · exact hdisjM _ (List.mem_append_right M1 List.mem_cons_self) _ (List.mem_cons_of_mem _ hxR2) rfl
      · rcases List.mem_append.mp hxt with hx3 | hxR2
        · rcases List.mem_cons.mp hx3 with rfl | hx'
          · exact hdisjL1 _ hxL1 _ List.mem_cons_self rfl
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact hv_notP (List.mem_append_left _ hxL1)
            · exact hdisjL1 _ hxL1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))) rfl
        · exact hdisjL1 x hxL1 x (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hxR2))) rfl
  have hL1ch : L1.IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hR1ch : (M1 ++ w :: M2 ++ xs[i2] :: R2).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hM1ne _) _) (isChain_of_append_r_bj hPch)).2
  have hMch : (M1 ++ w :: M2).IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
  have hM1ch : M1.IsChain S.G.Adj := isChain_of_append_l_bj hMch
  have ⟨hw_M2h, hM2ch⟩ := isChain_cons_head_tail hM2ne (isChain_of_append_r_bj hMch)
  have ⟨hxb_R2h, hR2ch⟩ := isChain_cons_head_tail hR2 (isChain_of_append_r_bj hR1ch)
  have hM1h_M2l : S.G.Adj (M1.head hM1ne) (M2.getLast hM2ne) := by
    have h1 : M1.head hM1ne = (Ts[i1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
      have : M1.head hM1ne = M.head hM := by simp only [hMeq, List.head_append_of_ne_nil hM1ne]
      rw [this]; simpa only [show a + 1 = i1 by omega] using hMh
    have h2 : M2.getLast hM2ne = (Ts[i2]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by
      have : M2.getLast hM2ne = M.getLast hM := by
        simp only [hMeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hM2ne]
      rw [this, hMl]
    rw [h1, h2]; exact hadj_ab
  have hL1l_xa : S.G.Adj (L1.getLast hL1) xs[a] := adj_across_append_bj hPch hL1 (List.cons_ne_nil _ _)
  have hxa_v : S.G.Adj xs[a] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP'' _).mp (List.getElem_mem _))).symm
  have hv_xb : S.G.Adj S.v xs[i2] := (S.hv_adj _).mpr ((S.ham_xs_mem hP'' _).mp (List.getElem_mem _))
  have hQ5ch : Q5.IsChain S.G.Adj := by
    have h12 : (M1.reverse ++ M2.reverse).IsChain S.G.Adj :=
      isChain_append_adj_of (isChain_reverse_of hM1ch) (isChain_reverse_of hM2ch) (fun _ _ => by
        rw [List.getLast_reverse, List.head_reverse]; exact hM1h_M2l)
    have h3 : (w :: L1).IsChain S.G.Adj := isChain_cons_of_head hL1 (hL1h ▸ hzw.symm) hL1ch
    have h123 : (M1.reverse ++ M2.reverse ++ (w :: L1)).IsChain S.G.Adj :=
      isChain_append_adj_of h12 h3 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM2ne), List.getLast_reverse, List.head_cons]
        exact hw_M2h.symm)
    have h4 : ([xs[a], S.v, xs[i2]] ++ R2).IsChain S.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hxa_v, List.isChain_cons_cons.mpr ⟨hv_xb, List.isChain_singleton _⟩⟩)
        hR2ch (fun _ _ => by simpa using hxb_R2h)
    exact isChain_append_adj_of h123 h4 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hL1, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hL1l_xa)
  have hQ5len : Q5.length = S.P₀.length + 1 := by
    have hPlen : P''.length = L1.length + 1 + (M1.length + 1 + M2.length + 1 + R2.length) := by
      rw [hP_eq2]; simp; omega
    have hP0 := S.ham_len hP''
    simp only [Q5, List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega
  exact S.no_long_contradiction hQ5nd hQ5ch (by omega)

/-- **Lemma 3.4 (Master Lemma 1 — Formulas F4 & F5)**: For every `P' ∈ 𝒫` and every
`z ∈ Ts[0] \ {Ts[0].getLast}`, `N_G(z) ⊆ Ts[0] ∪ X_G`. -/
private lemma front_interior_isolated (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {z : β} (hz : z ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega))
    (hz_ne : z ≠ ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast
      ((S.woodall hP').2.2.1 _ (List.getElem_mem _))) :
    ∀ w, S.G.Adj z w → w ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) ∨ w ∈ S.X_G := by
  obtain ⟨P'', hP'', T0', hT0'ne, hTs''eq, _, hT0'set, hT0'h, _⟩ := S.reorder_front hP' hz hz_ne
  intro w hzw
  have hmem_iff : w ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) ↔ w ∈ T0' := by
    rw [← List.mem_toFinset, ← hT0'set, List.mem_toFinset]
  rw [hmem_iff]
  by_contra hnot; push Not at hnot; obtain ⟨hwT0, hwX⟩ := hnot
  have hW := S.woodall hP''
  let Ts := splitByX S.X_G P''
  let xs := P''.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P'' = interleave Ts xs := (interleave_splitByX S.X_G P'').symm
  have hT0_eq : Ts[0]'(by omega) = T0' := by simp [Ts, hTs''eq]
  have hz_eq_head : (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) = z := by
    have : (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) = T0'.head hT0'ne := by
      simp only [hT0_eq]
    exact this.trans hT0'h
  have ⟨_, hTs_nd, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP''.1)
  have hwP : w ∈ P'' := by
    by_contra hw_notP
    obtain ⟨hI, hIh, _⟩ := interleave_ne_nil_head_last hlen hW.2.2.1
    have hPne : P'' ≠ [] := hPeq ▸ hI
    have hPh : P''.head hPne = z := by rw [← hz_eq_head]; simpa only [← hPeq] using hIh
    have hch : (w :: P'').IsChain S.G.Adj := isChain_cons_of_head hPne (hPh ▸ hzw.symm) hP''.2.1
    exact S.no_long_contradiction (List.nodup_cons.mpr ⟨hw_notP, hP''.1⟩) hch
      (by rw [List.length_cons, S.ham_len hP'']; omega)
  have hw_in_Ts : ∃ (j : ℕ) (hj : j < Ts.length), 1 ≤ j ∧ w ∈ Ts[j] := by
    rcases (mem_interleave hlen w).mp (hPeq ▸ hwP) with ⟨T, hT, hwT⟩ | hwxs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
      by_cases hj0 : j = 0
      · subst hj0; exact (hwT0 (hT0_eq ▸ hwT)).elim
      · exact ⟨j, hj, by omega, hwT⟩
    · exact (hwX ((S.ham_xs_mem hP'' w).mp hwxs)).elim
  obtain ⟨j, hj, hj1, hwTj⟩ := hw_in_Ts
  have hw_ne_head : w ≠ Ts[j].head (hW.2.2.1 _ (List.getElem_mem hj)) := fun heq =>
    hW.2.2.2.2.1 z w
      (Or.inr ⟨Ts[0]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), hz_eq_head.symm⟩)
      (Or.inr ⟨Ts[j], List.getElem_mem hj, hW.2.2.1 _ (List.getElem_mem hj), heq⟩) hzw
  have hw_ne_last : w ≠ Ts[j].getLast (hW.2.2.1 _ (List.getElem_mem hj)) := fun heq =>
    S.not_adj_head0_last_pos hP'' hj1 (by omega) (hz_eq_head.symm ▸ heq ▸ hzw)
  by_cases hjk : j = S.k
  · subst hjk
    exact S.front_interior_isolated_last hP'' hwTj hw_ne_head hw_ne_last (hz_eq_head.symm ▸ hzw)
  · have hj_lt_k : j < S.k := by omega
    have hTj_h_ne_l : Ts[j].head (hW.2.2.1 _ (List.getElem_mem hj)) ≠ Ts[j].getLast (hW.2.2.1 _ (List.getElem_mem hj)) := by
      obtain ⟨B1, B2, hTjeq⟩ := List.append_of_mem hwTj
      have hB1ne : B1 ≠ [] := fun h => by subst h; apply hw_ne_head; simp [hTjeq]
      have hB2ne : B2 ≠ [] := fun h => by
        subst h; apply hw_ne_last; simp only [hTjeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
      have hndj := hTs_nd j hj
      rw [hTjeq] at hndj
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hndj
      intro heq
      have h1 : Ts[j].head (hW.2.2.1 _ (List.getElem_mem hj)) ∈ B1 := by
        simp only [hTjeq, List.head_append_of_ne_nil hB1ne]; exact List.head_mem hB1ne
      have h2 : Ts[j].getLast (hW.2.2.1 _ (List.getElem_mem hj)) ∈ B2 := by
        simp only [hTjeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hB2ne]; exact List.getLast_mem hB2ne
      exact hdisj _ h1 _ (List.mem_cons_of_mem w (heq ▸ h2)) rfl
    have hRevF1 : ∀ i1 (hi1 : i1 ≤ j), 1 ≤ i1 →
        ¬S.G.Adj ((Ts[i1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)))
                 ((Ts[S.k]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))) := by
      intro i1 hi1 hi1_pos hadj_hk
      have ⟨hrev_Ts, _⟩ := S.splitByX_reverse hP''
      have hrW := S.woodall (S.ham_reverse hP'')
      have hrTs_len : (splitByX S.X_G P''.reverse).length = S.k + 1 := hrW.2.1
      have h0r : (splitByX S.X_G P''.reverse)[0]'(by omega) = (Ts[S.k]'(by omega)).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      have hir : (splitByX S.X_G P''.reverse)[S.k - i1]'(by omega) = (Ts[i1]'(by omega)).reverse := by
        simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
      have h1 : ((splitByX S.X_G P''.reverse)[0]'(by omega)).head (hrW.2.2.1 _ (List.getElem_mem _)) = (Ts[S.k]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by
        simp only [h0r, List.head_reverse]
      have h2 : ((splitByX S.X_G P''.reverse)[S.k - i1]'(by omega)).getLast (hrW.2.2.1 _ (List.getElem_mem _)) = (Ts[i1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by
        simp only [hir, List.getLast_reverse]
      exact S.not_adj_head0_last_pos (S.ham_reverse hP'') (i := S.k - i1) (by omega) (by omega) (h1 ▸ h2 ▸ hadj_hk.symm)
    let fH : Fin (j + 1) → β := fun i => (Ts[i.1]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _))
    let fL : Fin (S.k - j + 1) → β := fun i => (Ts[j + i.1]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))
    have hfH_mem : ∀ i : Fin (j + 1), fH i ∈ Ts[i.1]'(by omega) := fun i => List.head_mem _
    have hfL_mem : ∀ i : Fin (S.k - j + 1), fL i ∈ Ts[j + i.1]'(by omega) := fun i => List.getLast_mem _
    have hfH_inj : Function.Injective fH := fun a b hab => by
      by_contra hne
      exact hTs_disj a.1 (by omega) b.1 (by omega) (fun h => hne (Fin.ext h)) (fH a) (hfH_mem a) (hab ▸ hfH_mem b)
    have hfL_inj : Function.Injective fL := fun a b hab => by
      by_contra hne
      exact hTs_disj (j + a.1) (by omega) (j + b.1) (by omega) (fun h => hne (Fin.ext (by omega)))
        (fL a) (hfL_mem a) (hab ▸ hfL_mem b)
    let SH : Finset β := Finset.univ.image fH
    let SL : Finset β := Finset.univ.image fL
    have hSH_SL_disj : Disjoint SH SL := Finset.disjoint_left.mpr fun x hxH hxL => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxH
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hxL
      by_cases hjb : a.1 = j + b.1
      · have ha : a.1 = j := by omega
        have hb0 : b.1 = 0 := by omega
        have h1 : fH a = Ts[j].head (hW.2.2.1 _ (List.getElem_mem hj)) := by simp [fH, ha]
        have h2 : fL b = Ts[j].getLast (hW.2.2.1 _ (List.getElem_mem hj)) := by simp [fL, hb0]
        exact hTj_h_ne_l (h1.symm.trans (hab.symm.trans h2))
      · exact hTs_disj a.1 (by omega) (j + b.1) (by omega) hjb (fH a) (hfH_mem a) (hab ▸ hfL_mem b)
    have hv_notU : S.v ∉ SH ∪ SL := fun hm => by
      rcases Finset.mem_union.mp hm with hH | hL
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hH
        exact S.ham_v_not_mem hP'' (hPeq ▸ (mem_interleave hlen S.v).mpr
          (Or.inl ⟨Ts[a.1]'(by omega), List.getElem_mem _, ha ▸ hfH_mem a⟩))
      · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hL
        exact S.ham_v_not_mem hP'' (hPeq ▸ (mem_interleave hlen S.v).mpr
          (Or.inl ⟨Ts[j + b.1]'(by omega), List.getElem_mem _, hb ▸ hfL_mem b⟩))
    let I : Finset β := insert S.v (SH ∪ SL)
    have hI_card : I.card = S.k + 3 := by
      rw [Finset.card_insert_of_notMem hv_notU, Finset.card_union_of_disjoint hSH_SL_disj,
        Finset.card_image_of_injective _ hfH_inj, Finset.card_image_of_injective _ hfL_inj,
        Finset.card_fin, Finset.card_fin]; omega
    have hI_ind : S.G.IsIndepSet (I : Set β) := by
      intro x hx y hy hxy hadj
      have hH_ip : ∀ q ∈ SH, ∃ T ∈ Ts, ∃ hT : T ≠ [], q = T.head hT := fun q hq => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨Ts[a.1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
      have hL_im : ∀ q ∈ SL, ∃ T ∈ Ts, ∃ hT : T ≠ [], q = T.getLast hT := fun q hq => by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨Ts[j + b.1]'(by omega), List.getElem_mem _, hW.2.2.1 _ (List.getElem_mem _), rfl⟩
      have hHL : ∀ p ∈ SH, ∀ q ∈ SL, ¬S.G.Adj p q := fun p hp q hq => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
        by_cases ha0 : a.1 = 0
        · have h1 : fH a = (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) := by simp [fH, ha0]
          rw [h1]; exact S.not_adj_head0_last_pos hP'' (by omega) (by omega)
        · by_cases hbk : j + b.1 = S.k
          · have h2 : fL b = (Ts[S.k]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by simp [fL, hbk]
            rw [h2]; exact hRevF1 a.1 (by omega) (by omega)
          · exact S.front_interior_isolated_mid_F5 hP'' hj1 hj_lt_k hwTj hw_ne_head hw_ne_last
              (hz_eq_head.symm ▸ hzw) (by omega) (by omega) (by omega) (by omega)
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxU
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyU
        · exact hxy rfl
        · rcases Finset.mem_union.mp hyU with hyH | hyL
          · exact hW.2.2.2.2.1 S.v y (Or.inl rfl) (Or.inr (hH_ip y hyH)) hadj
          · exact hW.2.2.2.2.2 S.v y (Or.inl rfl) (Or.inr (hL_im y hyL)) hadj
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyU
        · rcases Finset.mem_union.mp hxU with hxH | hxL
          · exact hW.2.2.2.2.1 x S.v (Or.inr (hH_ip x hxH)) (Or.inl rfl) hadj
          · exact hW.2.2.2.2.2 x S.v (Or.inr (hL_im x hxL)) (Or.inl rfl) hadj
        · rcases Finset.mem_union.mp hxU with hxH | hxL <;> rcases Finset.mem_union.mp hyU with hyH | hyL
          · exact hW.2.2.2.2.1 x y (Or.inr (hH_ip x hxH)) (Or.inr (hH_ip y hyH)) hadj
          · exact hHL x hxH y hyL hadj
          · exact hHL y hyH x hxL hadj.symm
          · exact hW.2.2.2.2.2 x y (Or.inr (hL_im x hxL)) (Or.inr (hL_im y hyL)) hadj
    have := S.hα I hI_ind; omega

/-! ### Section 4: Rotation Reachability (`ℱ = 𝒮`) & Final Checkmate (Lemmas 4.1–4.7) -/

/-- **Lemma 4.1(3–4) (Rotation at `xs[i]`)**: If `Ts[0].head ~ xs[i]` (`0 ≤ i < k`), then
reversing the prefix up to `xs[i]` gives `P'' ∈ 𝒫` whose segments are
`(Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1)` and separators are
`(xs.take i).reverse ++ xs[i] :: xs.drop (i + 1)`. -/
private lemma rotate_at_x (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {i : ℕ} (hi : i < S.k)
    (hadj : S.G.Adj (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).head
                      ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))
                    ((P'.filter (fun u => decide (u ∈ S.X_G)))[i]'(by have := (S.woodall hP').1; omega))) :
    let Ts := splitByX S.X_G P'
    let xs := P'.filter (fun u => decide (u ∈ S.X_G))
    ∃ P'' : List β, S.IsHam P'' ∧
      splitByX S.X_G P'' = (Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1) ∧
      P''.filter (fun u => decide (u ∈ S.X_G)) = (xs.take i).reverse ++ xs[i]'(by have : xs.length = S.k := (S.woodall hP').1; omega) :: xs.drop (i + 1) := by
  intro Ts xs
  have hW := S.woodall hP'
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hlen : Ts.length = xs.length + 1 := by omega
  have hilt : i < xs.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  obtain ⟨hL, hR, hPsplit, hLh, _, _, _, _, _⟩ := split_one hlen hW.2.2.1 hilt
  let L := interleave (Ts.take (i + 1)) (xs.take i)
  let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
  have hP_eq : P' = L ++ xs[i] :: R := hPeq.trans hPsplit
  let P'' := L.reverse ++ xs[i] :: R
  have hP''nd : P''.Nodup := by
    have ⟨hLnd, hxiR, hdisj⟩ := List.nodup_append.mp (hP_eq ▸ hP'.1)
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hLnd, hxiR, fun a ha b hb h => hdisj a (List.mem_reverse.mp ha) b hb h⟩
  have hP''ch : P''.IsChain S.G.Adj := by
    have hPch : (L ++ xs[i] :: R).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
    exact isChain_append_adj_of (isChain_reverse_of (isChain_of_append_l_bj hPch)) (isChain_of_append_r_bj hPch)
      (fun _ _ => by rw [List.getLast_reverse, List.head_cons, hLh]; exact hadj)
  have hP''set : P''.toFinset = S.P₀.toFinset := by
    rw [← hP'.2.2, hP_eq]; ext u; simp [P'']
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp; omega
  have hP''_inter : P'' = interleave ((Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1))
      ((xs.take i).reverse ++ xs[i] :: xs.drop (i + 1)) := by
    simp only [P'', L, R]
    rw [interleave_reverse hLlen, interleave_concat (xs[i]) (by simp only [List.length_map, List.length_reverse, hLlen])]
  have ⟨hsp1, hsp2⟩ := splitByX_interleave S.X_G
    (Ts := (Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1))
    (xs := (xs.take i).reverse ++ xs[i] :: xs.drop (i + 1))
    (by simp; omega)
    (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact (S.ham_xs_mem hP' x).mp (List.mem_of_mem_take (List.mem_reverse.mp h1))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact (S.ham_xs_mem hP' _).mp (List.getElem_mem hilt)
        · exact (S.ham_xs_mem hP' x).mp (List.mem_of_mem_drop h3))
    (fun T hT u hu => by
      rcases List.mem_append.mp hT with h1 | h2
      · obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp h1
        exact splitByX_disjoint_X S.X_G P' T₀ (List.mem_of_mem_take (List.mem_reverse.mp hT₀)) u (List.mem_reverse.mp hu)
      · exact splitByX_disjoint_X S.X_G P' T (List.mem_of_mem_drop h2) u hu)
  exact ⟨P'', ⟨hP''nd, hP''ch, hP''set⟩, hP''_inter ▸ hsp1, hP''_inter ▸ hsp2⟩

/-- Helper: Any `P''` obtained from `P'` by `rotate_at_x` preserves the `Finset` collection of segments. -/
private lemma seg_sets_preserved_of_rotate {β : Type*} [DecidableEq β]
    {Ts : List (List β)} {i : ℕ} (_hi : i < Ts.length) :
    ∀ T' ∈ (Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1),
      ∃ T ∈ Ts, T'.toFinset = T.toFinset := by
  intro T' hT'
  rcases List.mem_append.mp hT' with h1 | h2
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h1
    exact ⟨T, List.mem_of_mem_take (List.mem_reverse.mp hT), by simp⟩
  · exact ⟨T', List.mem_of_mem_drop h2, rfl⟩

/-- Helper: Index `0` of rotated segments `((Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1))`
equals `Ts[i].reverse`. -/
private lemma getElem_zero_rotate_segs {β : Type*} {Ts : List (List β)} {i : ℕ}
    (hi : i < Ts.length)
    (h0 : 0 < ((Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1)).length) :
    ((Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1))[0]'h0 = (Ts[i]'hi).reverse := by
  have htake : (Ts.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hpre : 0 < ((Ts.take (i + 1)).reverse.map List.reverse).length := by
    rw [List.length_map, List.length_reverse, htake]; omega
  rw [List.getElem_append_left hpre, List.getElem_map, List.getElem_reverse, List.getElem_take]
  congr 2; rw [htake]; omega

/-- Helper: Index `0` of segments rotated at `i = 0` when `Ts = T0' :: R` equals `T0'.reverse`. -/
private lemma getElem_zero_rotate0_segs {β : Type*} {T0' : List β} {R : List (List β)}
    (h0 : 0 < (((T0' :: R).take 1).reverse.map List.reverse ++ (T0' :: R).drop 1).length) :
    (((T0' :: R).take 1).reverse.map List.reverse ++ (T0' :: R).drop 1)[0]'h0 = T0'.reverse := by
  simp

/-- Helper: Rotating `xs` at `i = 0` preserves `xs`. -/
private lemma rotate0_xs {β : Type*} {xs : List β} (h : 0 < xs.length) :
    (xs.take 0).reverse ++ xs[0]'h :: xs.drop (0 + 1) = xs := by
  simp only [List.take_zero, List.reverse_nil, List.nil_append]
  have := (List.drop_eq_getElem_cons h).symm
  simpa only [List.drop_zero] using this

/-- **Lemma 4.2**: Every `x ∈ X_G` has a neighbor in every connected component of `G - X_G`. -/
private lemma x_sees_every_comp (S : BJSetup β) {x : β} (hx : x ∈ S.X_G)
    {u : β} (hu : u ∉ S.X_G) :
    ∃ w : β, ∃ hw : w ∉ S.X_G,
      (S.G.induce ((S.X_G : Set β)ᶜ)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ ∧ S.G.Adj x w := by
  by_cases huv : u = S.v
  · subst huv; exact ⟨S.v, hu, SimpleGraph.Reachable.refl _, ((S.hv_adj x).mpr hx).symm⟩
  · by_contra hnone; push Not at hnone
    let S' := S.X_G.erase x
    have hv_notX : S.v ∉ S.X_G := fun h => S.G.loopless.irrefl S.v ((S.hv_adj S.v).mpr h)
    have hv_notS' : S.v ∉ S' := fun h => hv_notX (Finset.mem_of_mem_erase h)
    have hS'card : S'.card < S.k := by rw [Finset.card_erase_of_mem hx, S.hXG_card]; have := S.hk2; omega
    have hconn := (S.hscat_conn S' hv_notS').2 hS'card
    have hu_notS' : u ∉ S' := fun h => hu (Finset.mem_of_mem_erase h)
    obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ :=
      exists_nodup_chain_in_set_bj (hconn ⟨u, hu_notS'⟩ ⟨S.v, hv_notS'⟩)
    -- Walk along `Q` from `u` to `v`; since `u ≠ v` and `N(v) = X_G`, the first hit of `x` (or `v`!) cannot happen!
    have hstay : ∀ (L : List β) (hL : L ≠ []), L.IsChain S.G.Adj →
        (∀ y ∈ L, y ∉ S') →
        (∃ h0 : L.head hL ∉ S.X_G, (S.G.induce ((S.X_G : Set β)ᶜ)).Reachable ⟨u, hu⟩ ⟨L.head hL, h0⟩) →
        ∃ hlast : L.getLast hL ∉ S.X_G, (S.G.induce ((S.X_G : Set β)ᶜ)).Reachable ⟨u, hu⟩ ⟨L.getLast hL, hlast⟩ := by
      intro L; induction L with
      | nil => intro hL; exact (hL rfl).elim
      | cons a t ih =>
        intro _ hLch hLnotS' ⟨haX, hareach⟩
        cases t with
        | nil => exact ⟨haX, hareach⟩
        | cons b s =>
          have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
          have hb_notS' : b ∉ S' := hLnotS' b (List.mem_cons_of_mem a List.mem_cons_self)
          have hb_notX : b ∉ S.X_G := fun hbX => by
            by_cases hbx : b = x
            · subst hbx; exact hnone a haX hareach hab.symm
            · exact hb_notS' (Finset.mem_erase.mpr ⟨hbx, hbX⟩)
          have hbreach : (S.G.induce ((S.X_G : Set β)ᶜ)).Reachable ⟨u, hu⟩ ⟨b, hb_notX⟩ :=
            hareach.trans (SimpleGraph.Adj.reachable (G := S.G.induce ((S.X_G : Set β)ᶜ)) hab)
          have := ih (List.cons_ne_nil b s) hrest (fun y hy => hLnotS' y (List.mem_cons_of_mem a hy)) ⟨hb_notX, hbreach⟩
          simpa only [List.getLast_cons (List.cons_ne_nil b s)] using this
    have hreach_v := hstay Q hQne hQch (fun y hy => by simpa using hQsub y hy)
      ⟨hQh ▸ hu, by
        have heq : (⟨Q.head hQne, hQh ▸ hu⟩ : ↥((S.X_G : Set β)ᶜ)) = ⟨u, hu⟩ := Subtype.ext hQh
        exact heq ▸ SimpleGraph.Reachable.refl _⟩
    obtain ⟨hvX, hrv⟩ := hreach_v
    have heq : (⟨Q.getLast hQne, hvX⟩ : ↥((S.X_G : Set β)ᶜ)) = ⟨S.v, hv_notX⟩ := Subtype.ext hQl
    exact hnone S.v hv_notX (heq ▸ hrv) ((S.hv_adj x).mpr hx).symm

/-- **Helper (Separating `Ts[0] \ {a0}` from `v`)**: If `2 ≤ Ts[0].length` (`a0 = Ts[0].getLast`), then
any `Finset` `Xin` characterizing `{x ∈ X_G | ∃ z ∈ Ts[0] \ {a0}, G.Adj z x}` has cardinality `≥ k - 1`! -/
private lemma front_interior_X_nbhd_ge (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hlen2 : 2 ≤ ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).length)
    (Xin : Finset β)
    (hXin : ∀ x, x ∈ Xin ↔ x ∈ S.X_G ∧
      ∃ z ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega),
        z ≠ ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast
          ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ∧ S.G.Adj z x) :
    S.k - 1 ≤ Xin.card := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have h0 : 0 < Ts.length := by omega
  let a0 := Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0))
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, hTs_nd, _, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  let p1 := Ts[0].head (hW.2.2.1 _ (List.getElem_mem h0))
  have hp1_ne_a0 : p1 ≠ a0 :=
    head_ne_getLast_of_nodup_len2 (hW.2.2.1 _ (List.getElem_mem h0)) (hTs_nd 0 h0) hlen2
  by_contra hlt; push Not at hlt
  let Sep : Finset β := insert a0 Xin
  have hv_notSep : S.v ∉ Sep := fun h => by
    rcases Finset.mem_insert.mp h with h1 | h2
    · have ha0m : a0 ∈ Ts[0] := List.getLast_mem _
      exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr
        (Or.inl ⟨Ts[0], List.getElem_mem h0, h1.symm ▸ ha0m⟩))
    · exact S.G.loopless.irrefl S.v ((S.hv_adj S.v).mpr ((hXin S.v).mp h2).1)
  have hSep_card : Sep.card < S.k := by
    have : Sep.card ≤ Xin.card + 1 := Finset.card_insert_le a0 Xin
    omega
  have hconn := (S.hscat_conn Sep hv_notSep).2 hSep_card
  have hp1_notSep : p1 ∉ Sep := fun h => by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hp1_ne_a0 h1
    · exact splitByX_disjoint_X S.X_G P' Ts[0] (List.getElem_mem h0) p1 (List.head_mem _) ((hXin p1).mp h2).1
  obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ :=
    exists_nodup_chain_in_set_bj (hconn ⟨p1, hp1_notSep⟩ ⟨S.v, hv_notSep⟩)
  -- Every vertex along `Q` must stay inside `Ts[0] \ {a0}` by Master Lemma 1 (`front_interior_isolated`)!
  have hstay : ∀ (L : List β) (hL : L ≠ []), L.IsChain S.G.Adj → (∀ y ∈ L, y ∉ Sep) →
      (L.head hL ∈ Ts[0] ∧ L.head hL ≠ a0) → (L.getLast hL ∈ Ts[0] ∧ L.getLast hL ≠ a0) := by
    intro L; induction L with
    | nil => intro hL; exact (hL rfl).elim
    | cons a t ih =>
      intro _ hLch hLnotSep ⟨haT0, ha_ne⟩
      cases t with
      | nil => exact ⟨haT0, ha_ne⟩
      | cons b s =>
        have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
        have hb_notSep : b ∉ Sep := hLnotSep b (List.mem_cons_of_mem a List.mem_cons_self)
        have hb_ne_a0 : b ≠ a0 := fun h => hb_notSep (h ▸ Finset.mem_insert_self a0 Xin)
        have hb_T0 : b ∈ Ts[0] := by
          rcases S.front_interior_isolated hP' haT0 ha_ne b hab with h1 | h2
          · exact h1
          · exact (hb_notSep (Finset.mem_insert_of_mem ((hXin b).mpr ⟨h2, a, haT0, ha_ne, hab⟩))).elim
        simpa only [List.getLast_cons (List.cons_ne_nil b s)] using
          ih (List.cons_ne_nil b s) hrest (fun y hy => hLnotSep y (List.mem_cons_of_mem a hy)) ⟨hb_T0, hb_ne_a0⟩
  have hv_T0 := (hstay Q hQne hQch (fun y hy => by simpa using hQsub y hy) ⟨hQh ▸ List.head_mem _, hQh ▸ hp1_ne_a0⟩).1
  exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr (Or.inl ⟨Ts[0], List.getElem_mem h0, hQl ▸ hv_T0⟩))

/-- **Lemma 4.3 (Full Reachability `ℱ = 𝒮`)**: Every segment `T_i` of `P₀` is front-reachable via
a path `P' ∈ 𝒫` with the exact same segment `Finset`s as `P₀`. -/
private lemma all_segments_front_reachable (S : BJSetup β) :
    ∀ i (hi : i < (splitByX S.X_G S.P₀).length),
      ∃ (P' : List β) (hP' : S.IsHam P'),
        (∀ T' ∈ splitByX S.X_G P', ∃ T ∈ splitByX S.X_G S.P₀, T'.toFinset = T.toFinset) ∧
        ((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).toFinset =
          (splitByX S.X_G S.P₀)[i].toFinset := by
  classical
  have hW0 := S.woodall S.isHam_P₀
  let Ts0 := splitByX S.X_G S.P₀
  let xs0 := S.P₀.filter (fun u => decide (u ∈ S.X_G))
  have hxs0_len : xs0.length = S.k := hW0.1
  have hTs0_len : Ts0.length = S.k + 1 := hW0.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have h0 : 0 < Ts0.length := by omega
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; exact ⟨S.P₀, S.isHam_P₀, fun T' hT' => ⟨T', hT', rfl⟩, rfl⟩
  · by_cases hik : i = S.k
    · subst hik
      have hPrev := S.ham_reverse S.isHam_P₀
      have ⟨hrev_Ts, _⟩ := S.splitByX_reverse S.isHam_P₀
      have hWr_len : (splitByX S.X_G S.P₀.reverse).length = S.k + 1 := (S.woodall hPrev).2.1
      refine ⟨S.P₀.reverse, hPrev, fun T' hT' => ?_, ?_⟩
      · rw [hrev_Ts] at hT'; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hT'
        exact ⟨T, List.mem_reverse.mp hT, by simp⟩
      · have h0r : (splitByX S.X_G S.P₀.reverse)[0]'(by omega) = Ts0[S.k].reverse := by
          simp only [hrev_Ts, List.getElem_map, List.getElem_reverse]; congr 2; omega
        simpa [Ts0] using congrArg List.toFinset h0r
    · have hilt : i < S.k := by omega
      have hT0ne : Ts0[0] ≠ [] := hW0.2.2.1 _ (List.getElem_mem h0)
      by_cases hlen1 : Ts0[0].length = 1
      · -- Subcase `|Ts0[0]| = 1`: `Ts0[0] = [y]` is isolated in `G - X_G`, so `xs0[i] ~ y`.
        let y := Ts0[0].head hT0ne
        have hT0eq : Ts0[0] = [y] := by
          rcases List.exists_cons_of_ne_nil hT0ne with ⟨a, t, hat⟩
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [hat, List.length_cons] at hlen1; omega)
          subst ht
          have hay : y = a := by simp [y, hat]
          rw [hay, hat]
        have hy_notX : y ∉ S.X_G := splitByX_disjoint_X S.X_G S.P₀ Ts0[0] (List.getElem_mem h0) y (List.head_mem hT0ne)
        have hxi_X : xs0[i]'(by omega) ∈ S.X_G := (S.ham_xs_mem S.isHam_P₀ _).mp (List.getElem_mem _)
        obtain ⟨w, hwX, hreach, hxi_w⟩ := S.x_sees_every_comp hxi_X hy_notX
        have hwy : w = y := by
          obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hreach
          rcases List.exists_cons_of_ne_nil hQne with ⟨a, s, hQ⟩
          have ha : a = y := by simpa [hQ] using hQh
          rcases s with _ | ⟨b, r⟩
          · have : a = w := by simpa [hQ] using hQl
            exact this.symm.trans ha
          · have hch' : (a :: b :: r).IsChain S.G.Adj := hQ ▸ hQch
            have hab : S.G.Adj y b := ha ▸ (List.isChain_cons_cons.mp hch').1
            have hbX : b ∈ S.X_G := hW0.2.2.2.1 Ts0[0] (List.getElem_mem h0) y hT0eq b hab
            have hbnotX : b ∉ S.X_G := by
              simpa using hQsub b (hQ ▸ List.mem_cons_of_mem a List.mem_cons_self)
            exact (hbnotX hbX).elim
        have hadj : S.G.Adj (Ts0[0].head hT0ne) (xs0[i]'(by omega)) := by
          change S.G.Adj y _; rw [← hwy]; exact hxi_w.symm
        obtain ⟨P'', hP'', hTs'', _⟩ := S.rotate_at_x S.isHam_P₀ hilt hadj
        have hW''_len : (splitByX S.X_G P'').length = S.k + 1 := (S.woodall hP'').2.1
        refine ⟨P'', hP'', fun T' hT' => seg_sets_preserved_of_rotate (by omega) T' (hTs'' ▸ hT'), ?_⟩
        have h0'' : (splitByX S.X_G P'')[0]'(by omega) = Ts0[i].reverse := by
          simpa only [← hTs''] using getElem_zero_rotate_segs (Ts := splitByX S.X_G S.P₀) (i := i) hi (by rw [← hTs'']; omega)
        simpa [Ts0] using congrArg List.toFinset h0''
      · -- Subcase `2 ≤ |Ts0[0]|`: check whether `xs0[i] ∈ X_in`!
        have hlen2 : 2 ≤ Ts0[0].length := by have := List.length_pos_of_ne_nil hT0ne; omega
        let a0 := Ts0[0].getLast hT0ne
        let Xin := S.X_G.filter (fun x => ∃ z ∈ Ts0[0], z ≠ a0 ∧ S.G.Adj z x)
        have hXin_ge : S.k - 1 ≤ Xin.card :=
          S.front_interior_X_nbhd_ge S.isHam_P₀ hlen2 Xin (fun x => by simp [Xin, Ts0, a0])
        have hxi_X : xs0[i]'(by omega) ∈ S.X_G := (S.ham_xs_mem S.isHam_P₀ _).mp (List.getElem_mem _)
        by_cases hxi_in : xs0[i]'(by omega) ∈ Xin
        · obtain ⟨z, hzT0, hza0, hz_xi⟩ := (Finset.mem_filter.mp hxi_in).2
          obtain ⟨P1, hP1, T0', hT0'ne, hTs1, hxs1, hT0'set, hT0'h, _⟩ := S.reorder_front S.isHam_P₀ hzT0 hza0
          have hW1 := S.woodall hP1
          have hTs1_len : (splitByX S.X_G P1).length = S.k + 1 := hW1.2.1
          have hxs1_len : (P1.filter (fun u => decide (u ∈ S.X_G))).length = S.k := hW1.1
          have h1head : ((splitByX S.X_G P1)[0]'(by omega)).head (hW1.2.2.1 _ (List.getElem_mem _)) = z := by
            have heq : (splitByX S.X_G P1)[0]'(by omega) = T0' := by simp [hTs1]
            simpa only [heq] using hT0'h
          have h1xi : (P1.filter (fun u => decide (u ∈ S.X_G)))[i]'(by omega) = xs0[i]'(by omega) := by
            simp only [xs0, hxs1]
          have hadj1 : S.G.Adj (((splitByX S.X_G P1)[0]'(by omega)).head (hW1.2.2.1 _ (List.getElem_mem _)))
              ((P1.filter (fun u => decide (u ∈ S.X_G)))[i]'(by omega)) := by
            rw [h1head, h1xi]; exact hz_xi
          obtain ⟨P2, hP2, hTs2, _⟩ := S.rotate_at_x hP1 hilt hadj1
          have hTs2_len : (splitByX S.X_G P2).length = S.k + 1 := (S.woodall hP2).2.1
          have hP1_segs : ∀ T' ∈ splitByX S.X_G P1, ∃ T ∈ Ts0, T'.toFinset = T.toFinset := by
            intro T' hT'; rw [hTs1] at hT'
            rcases List.mem_cons.mp hT' with rfl | hTt
            · exact ⟨Ts0[0], List.getElem_mem h0, hT0'set⟩
            · exact ⟨T', List.mem_of_mem_tail hTt, rfl⟩
          refine ⟨P2, hP2, fun T' hT' => ?_, ?_⟩
          · obtain ⟨T1, hT1, hset1⟩ := seg_sets_preserved_of_rotate (by omega) T' (hTs2 ▸ hT')
            obtain ⟨T0, hT0, hset0⟩ := hP1_segs T1 hT1
            exact ⟨T0, hT0, hset1.trans hset0⟩
          · have h0_2 : (splitByX S.X_G P2)[0]'(by omega) = ((splitByX S.X_G P1)[i]'(by omega)).reverse := by
              simpa only [← hTs2] using getElem_zero_rotate_segs (Ts := splitByX S.X_G P1) (i := i) (by omega) (by rw [← hTs2]; omega)
            have hTs1_i : (splitByX S.X_G P1)[i]'(by omega) = Ts0[i] := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
              simp only [Ts0, hTs1, List.getElem_cons_succ, List.getElem_tail]
            simpa [Ts0, hTs1_i] using congrArg List.toFinset h0_2
        · -- `xs0[i] ∉ Xin`, so since `|Xin| ≥ k - 1`, `xs0[0] ∈ Xin`!
          have hx0_X : xs0[0]'(by omega) ∈ S.X_G := (S.ham_xs_mem S.isHam_P₀ _).mp (List.getElem_mem _)
          have hx0_ne_xi : xs0[0]'(by omega) ≠ xs0[i]'(by omega) := by
            have hxs_nd := (interleave_nodup_props (Ts := Ts0) (xs := xs0) (by omega)
              ((interleave_splitByX S.X_G S.P₀).symm ▸ S.hP₀_nd)).1
            intro heq; have := (List.Nodup.getElem_inj_iff hxs_nd).mp heq; omega
          have hx0_in : xs0[0]'(by omega) ∈ Xin := by
            by_contra hx0_not
            have hsub : Xin ⊆ (S.X_G.erase (xs0[i]'(by omega))).erase (xs0[0]'(by omega)) := by
              intro x hx
              have hxX := (Finset.mem_filter.mp hx).1
              exact Finset.mem_erase.mpr ⟨fun h => hx0_not (h ▸ hx),
                Finset.mem_erase.mpr ⟨fun h => hxi_in (h ▸ hx), hxX⟩⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0_ne_xi, hx0_X⟩),
              Finset.card_erase_of_mem hxi_X, S.hXG_card] at hcard
            omega
          obtain ⟨z0, hz0T0, hz0a0, hz0_x0⟩ := (Finset.mem_filter.mp hx0_in).2
          obtain ⟨P1, hP1, T0', hT0'ne, hTs1, hxs1, hT0'set, hT0'h, hT0'l⟩ := S.reorder_front S.isHam_P₀ hz0T0 hz0a0
          have hW1 := S.woodall hP1
          have hTs1_len : (splitByX S.X_G P1).length = S.k + 1 := hW1.2.1
          have hxs1_len : (P1.filter (fun u => decide (u ∈ S.X_G))).length = S.k := hW1.1
          have h1head : ((splitByX S.X_G P1)[0]'(by omega)).head (hW1.2.2.1 _ (List.getElem_mem _)) = z0 := by
            have heq : (splitByX S.X_G P1)[0]'(by omega) = T0' := by simp [hTs1]
            simpa only [heq] using hT0'h
          have h1x0 : (P1.filter (fun u => decide (u ∈ S.X_G)))[0]'(by omega) = xs0[0]'(by omega) := by
            simp only [xs0, hxs1]
          -- Rotate `P1` at `0`: puts `a0` at head and `z0` (`≠ a0`) at getLast of `Ts2[0] = T0'.reverse`!
          obtain ⟨P2, hP2, hTs2, hxs2⟩ := S.rotate_at_x hP1 (i := 0) (by omega)
            (by rw [h1head, h1x0]; exact hz0_x0)
          have hW2 := S.woodall hP2
          have hTs2_len : (splitByX S.X_G P2).length = S.k + 1 := hW2.2.1
          have hxs2_len : (P2.filter (fun u => decide (u ∈ S.X_G))).length = S.k := hW2.1
          have hTs2_0 : (splitByX S.X_G P2)[0]'(by omega) = T0'.reverse := by
            have h := getElem_zero_rotate0_segs (T0' := T0') (R := (splitByX S.X_G S.P₀).tail) (by simp)
            simpa only [← hTs1, ← hTs2] using h
          have hTs2_0_ne : (splitByX S.X_G P2)[0]'(by omega) ≠ [] := hW2.2.2.1 _ (List.getElem_mem _)
          have ha0_eq_h2 : ((splitByX S.X_G P2)[0]'(by omega)).head hTs2_0_ne = a0 := by
            simp only [hTs2_0, List.head_reverse]; exact hT0'l
          have hz0_eq_l2 : ((splitByX S.X_G P2)[0]'(by omega)).getLast hTs2_0_ne = z0 := by
            simp only [hTs2_0, List.getLast_reverse]; exact hT0'h
          have ha0_isolated : ∀ w, S.G.Adj a0 w → w ∈ Ts0[0] ∨ w ∈ S.X_G := by
            intro w haw
            have h := S.front_interior_isolated hP2 (ha0_eq_h2 ▸ List.head_mem hTs2_0_ne)
              (by rw [hz0_eq_l2]; exact hz0a0.symm) w haw
            rcases h with h1 | h2
            · left; rw [hTs2_0, List.mem_reverse] at h1
              exact List.mem_toFinset.mp (hT0'set ▸ List.mem_toFinset.mpr h1)
            · exact Or.inr h2
          -- Therefore `Ts0[0]` is a closed component of `G - X_G`, so `xs0[i]` sees `a0`!
          have ha0_notX : a0 ∉ S.X_G := splitByX_disjoint_X S.X_G S.P₀ Ts0[0] (List.getElem_mem h0) a0 (List.getLast_mem hT0ne)
          obtain ⟨w, hwX, hreach, hxi_w⟩ := S.x_sees_every_comp hxi_X ha0_notX
          have hw_in_T0 : w ∈ Ts0[0] := by
            obtain ⟨Q, hQne, _, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hreach
            have hstay : ∀ (L : List β) (hL : L ≠ []), L.IsChain S.G.Adj → (∀ y ∈ L, y ∉ S.X_G) →
                L.head hL ∈ Ts0[0] → L.getLast hL ∈ Ts0[0] := by
              intro L; induction L with
              | nil => intro hL; exact (hL rfl).elim
              | cons a t ih =>
                intro _ hLch hnotX haT0
                cases t with
                | nil => exact haT0
                | cons b s =>
                  have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hLch
                  have hbnotX : b ∉ S.X_G := hnotX b (List.mem_cons_of_mem a List.mem_cons_self)
                  have hbT0 : b ∈ Ts0[0] := by
                    by_cases haa0 : a = a0
                    · exact (ha0_isolated b (haa0 ▸ hab)).resolve_right hbnotX
                    · exact (S.front_interior_isolated S.isHam_P₀ haT0 haa0 b hab).resolve_right hbnotX
                  simpa only [List.getLast_cons (List.cons_ne_nil b s)] using
                    ih (List.cons_ne_nil b s) hrest (fun y hy => hnotX y (List.mem_cons_of_mem a hy)) hbT0
            have hmemQ : Q.getLast hQne ∈ Ts0[0] :=
              hstay Q hQne hQch (fun y hy => by simpa using hQsub y hy) (hQh ▸ List.getLast_mem hT0ne)
            rwa [hQl] at hmemQ
          have hwa0 : w = a0 := by
            by_contra hne
            exact hxi_in (Finset.mem_filter.mpr ⟨hxi_X, w, hw_in_T0, hne, hxi_w.symm⟩)
          have hxs2_eq : P2.filter (fun u => decide (u ∈ S.X_G)) = xs0 :=
            hxs2.trans ((rotate0_xs (by omega)).trans hxs1)
          have h2xi : (P2.filter (fun u => decide (u ∈ S.X_G)))[i]'(by omega) = xs0[i]'(by omega) := by
            simp only [hxs2_eq]
          have hadj2 : S.G.Adj (((splitByX S.X_G P2)[0]'(by omega)).head hTs2_0_ne)
              ((P2.filter (fun u => decide (u ∈ S.X_G)))[i]'(by omega)) := by
            rw [ha0_eq_h2, h2xi, ← hwa0]; exact hxi_w.symm
          obtain ⟨P3, hP3, hTs3, _⟩ := S.rotate_at_x hP2 hilt hadj2
          have hTs3_len : (splitByX S.X_G P3).length = S.k + 1 := (S.woodall hP3).2.1
          have hP2_segs : ∀ T' ∈ splitByX S.X_G P2, ∃ T ∈ Ts0, T'.toFinset = T.toFinset := by
            intro T' hT'
            obtain ⟨T1, hT1, hset1⟩ := seg_sets_preserved_of_rotate (by omega) T' (hTs2 ▸ hT')
            rw [hTs1] at hT1
            rcases List.mem_cons.mp hT1 with rfl | hTt
            · exact ⟨Ts0[0], List.getElem_mem h0, hset1.trans hT0'set⟩
            · exact ⟨T1, List.mem_of_mem_tail hTt, hset1⟩
          refine ⟨P3, hP3, fun T' hT' => ?_, ?_⟩
          · obtain ⟨T2, hT2, hset2⟩ := seg_sets_preserved_of_rotate (by omega) T' (hTs3 ▸ hT')
            obtain ⟨T0, hT0, hset0⟩ := hP2_segs T2 hT2
            exact ⟨T0, hT0, hset2.trans hset0⟩
          · have h0_3 : (splitByX S.X_G P3)[0]'(by omega) = ((splitByX S.X_G P2)[i]'(by omega)).reverse := by
              simpa only [← hTs3] using getElem_zero_rotate_segs (Ts := splitByX S.X_G P2) (i := i) (by omega) (by rw [← hTs3]; omega)
            have hTs2_i : (splitByX S.X_G P2)[i]'(by omega) = Ts0[i] := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
              have h1drop : (splitByX S.X_G P1).drop 1 = Ts0.tail := by rw [hTs1]; simp [Ts0]
              have htake1 : ((splitByX S.X_G P1).take 1).length = 1 := List.length_take_of_le (by omega)
              have hlen_pre : (((splitByX S.X_G P1).take 1).reverse.map List.reverse).length = 1 := by
                rw [List.length_map, List.length_reverse, htake1]
              simp only [hTs2, List.getElem_append_right (by omega : (((splitByX S.X_G P1).take 1).reverse.map List.reverse).length ≤ m + 1),
                hlen_pre, Nat.add_sub_cancel, h1drop, List.getElem_tail]
            simpa [Ts0, hTs2_i] using congrArg List.toFinset h0_3

/-- **Corollary of Lemma 4.3**: Every segment of `P₀` is a clique in `G`. -/
private lemma all_P₀_segments_clique (S : BJSetup β) :
    ∀ T ∈ splitByX S.X_G S.P₀, ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w := by
  intro T hT u hu w hw huw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
  obtain ⟨P', hP', _, hset⟩ := S.all_segments_front_reachable i hi
  have hu' : u ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) :=
    List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr hu)
  have hw' : w ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) :=
    List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr hw)
  exact S.front_clique hP' u hu' w hw' huw

/-- **Lemma 4.4 + 4.3**: There exists `P' ∈ 𝒫` such that every segment of `P'` is a clique AND
the front segment `Ts[0]` is coupled (has a neighbor outside `Ts[0] ∪ X_G`). -/
private lemma exists_coupled_front (S : BJSetup β) :
    ∃ (P' : List β) (hP' : S.IsHam P'),
      (∀ T ∈ splitByX S.X_G P', ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w) ∧
      ∃ u ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega),
      ∃ w : β, w ∉ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) ∧
        w ∉ S.X_G ∧ S.G.Adj u w := by
  have hW0 := S.woodall S.isHam_P₀
  let Ts0 := splitByX S.X_G S.P₀
  let xs0 := S.P₀.filter (fun u => decide (u ∈ S.X_G))
  have hxs0_len : xs0.length = S.k := hW0.1
  have hTs0_len : Ts0.length = S.k + 1 := hW0.2.1
  have hlen : Ts0.length = xs0.length + 1 := by omega
  have hPeq : S.P₀ = interleave Ts0 xs0 := (interleave_splitByX S.X_G S.P₀).symm
  have ⟨_, _, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ S.hP₀_nd)
  -- Show at least one segment of `P₀` is coupled (else `c(G - X_G) ≥ k + 2 > |X_G| + 1`, contradicting scattering!).
  have hex_coupled : ∃ (i : ℕ) (hi : i < Ts0.length), ∃ u ∈ Ts0[i], ∃ w : β, w ∉ Ts0[i] ∧ w ∉ S.X_G ∧ S.G.Adj u w := by
    by_contra hall; push Not at hall
    let GX := S.G.induce ((S.X_G : Set β)ᶜ)
    have hv_notX : S.v ∉ S.X_G := fun h => S.G.loopless.irrefl S.v ((S.hv_adj S.v).mpr h)
    let ι : Option (Fin (S.k + 1)) → GX.ConnectedComponent
      | none => GX.connectedComponentMk ⟨S.v, hv_notX⟩
      | some i => GX.connectedComponentMk ⟨(Ts0[i.1]'(by omega)).head (hW0.2.2.1 _ (List.getElem_mem _)),
          splitByX_disjoint_X S.X_G S.P₀ _ (List.getElem_mem _) _ (List.head_mem _)⟩
    have hstay_v : ∀ {x y : ↥((S.X_G : Set β)ᶜ)}, GX.Reachable x y → x.1 = S.v → y.1 = S.v := by
      intro x y ⟨p⟩; induction p with
      | nil => intro h; exact h
      | @cons a b _ hab _ _ =>
        intro ha; exact (b.2 ((S.hv_adj b.1).mp (ha ▸ hab))).elim
    have hstay_Ti : ∀ i (hi : i < Ts0.length) {x y : ↥((S.X_G : Set β)ᶜ)}, GX.Reachable x y →
        x.1 ∈ Ts0[i] → y.1 ∈ Ts0[i] := by
      intro i hi x y ⟨p⟩; induction p with
      | nil => intro h; exact h
      | @cons a b _ hab _ ih =>
        intro ha; apply ih
        by_contra hb; exact hall i hi a.1 ha b.1 hb b.2 hab
    have hι_inj : Function.Injective ι := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          have hrv := ConnectedComponent.eq.mp hab
          have hv_eq := hstay_v hrv rfl
          dsimp only at hv_eq
          have hhm : (Ts0[j.1]'(by omega)).head (hW0.2.2.1 _ (List.getElem_mem _)) ∈ Ts0[j.1]'(by omega) := List.head_mem _
          rw [hv_eq] at hhm
          exact (S.hv_notP₀ (hPeq ▸ (mem_interleave hlen S.v).mpr
            (Or.inl ⟨Ts0[j.1]'(by omega), List.getElem_mem _, hhm⟩))).elim
      | some i =>
        cases b with
        | none =>
          have hrv := ConnectedComponent.eq.mp hab.symm
          have hv_eq := hstay_v hrv rfl
          dsimp only at hv_eq
          have hhm : (Ts0[i.1]'(by omega)).head (hW0.2.2.1 _ (List.getElem_mem _)) ∈ Ts0[i.1]'(by omega) := List.head_mem _
          rw [hv_eq] at hhm
          exact (S.hv_notP₀ (hPeq ▸ (mem_interleave hlen S.v).mpr
            (Or.inl ⟨Ts0[i.1]'(by omega), List.getElem_mem _, hhm⟩))).elim
        | some j =>
          by_contra hne
          have hri := ConnectedComponent.eq.mp hab
          have hmem := hstay_Ti i.1 (by omega) hri (List.head_mem _)
          exact hTs_disj j.1 (by omega) i.1 (by omega) (fun h => hne (congrArg some (Fin.ext h.symm)))
            _ (List.head_mem _) hmem
    have : Finite GX.ConnectedComponent := Finite.of_surjective GX.connectedComponentMk Quot.exists_rep
    have hcard_ge := Nat.card_le_card_of_injective ι hι_inj
    have hcard_opt : Nat.card (Option (Fin (S.k + 1))) = S.k + 2 := by simp
    have hscat := (S.hscat_conn S.X_G hv_notX).1
    change Nat.card GX.ConnectedComponent ≤ S.X_G.card + 1 at hscat
    rw [S.hXG_card] at hscat; omega
  obtain ⟨i, hi, u, hu, w, hwT, hwX, huw⟩ := hex_coupled
  obtain ⟨P', hP', hsegs, hset0⟩ := S.all_segments_front_reachable i hi
  refine ⟨P', hP', fun T hT x hx y hy hxy => ?_,
    u, List.mem_toFinset.mp (hset0.symm ▸ List.mem_toFinset.mpr hu),
    w, fun h => hwT (List.mem_toFinset.mp (hset0 ▸ List.mem_toFinset.mpr h)), hwX, huw⟩
  obtain ⟨T0, hT0, hTset⟩ := hsegs T hT
  exact S.all_P₀_segments_clique T0 hT0 x (List.mem_toFinset.mp (hTset ▸ List.mem_toFinset.mpr hx))
    y (List.mem_toFinset.mp (hTset ▸ List.mem_toFinset.mpr hy)) hxy

/-- **Coupled Front Segment Property**: If `Ts[0]` is coupled, then `2 ≤ Ts[0].length`, `a0 = Ts[0].getLast`
is the unique vertex with a neighbor outside `Ts[0] ∪ X_G`, and EVERY `xs[i]` (`1 ≤ i < k`) has a
neighbor in `Ts[0] \ {a0}`! -/
private lemma coupled_front_Xin_full (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hcoupled : ∃ u ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega),
      ∃ w : β, w ∉ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) ∧ w ∉ S.X_G ∧ S.G.Adj u w) :
    let Ts := splitByX S.X_G P'
    let xs := P'.filter (fun z => decide (z ∈ S.X_G))
    have h0 : 0 < Ts.length := by have : Ts.length = S.k + 1 := (S.woodall hP').2.1; omega
    let a0 := Ts[0].getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem h0))
    2 ≤ Ts[0].length ∧
    (∃ w : β, w ∉ Ts[0] ∧ w ∉ S.X_G ∧ S.G.Adj a0 w) ∧
    (∀ i (hi : i < S.k), 1 ≤ i → ∃ z ∈ Ts[0], z ≠ a0 ∧ S.G.Adj z (xs[i]'(by have : xs.length = S.k := (S.woodall hP').1; omega))) := by
  classical
  intro Ts xs h0 a0
  have hW := S.woodall hP'
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hT0ne : Ts[0] ≠ [] := hW.2.2.1 _ (List.getElem_mem h0)
  obtain ⟨u, huT0, w, hwT0, hwX, huw⟩ := hcoupled
  have hlen2 : 2 ≤ Ts[0].length := by
    by_contra hlt
    have h1 : Ts[0].length = 1 := by have := List.length_pos_of_ne_nil hT0ne; omega
    rcases List.exists_cons_of_ne_nil hT0ne with ⟨y, t, hT0eq⟩
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [hT0eq, List.length_cons] at h1; omega)
    subst ht
    have huy : u = y := by simpa [Ts, hT0eq] using huT0
    exact hwX (hW.2.2.2.1 Ts[0] (List.getElem_mem h0) y hT0eq w (huy ▸ huw))
  have hua0 : u = a0 := by
    by_contra hne
    rcases S.front_interior_isolated hP' huT0 hne w huw with h1 | h2
    · exact hwT0 h1
    · exact hwX h2
  have ha0_ext : ∃ w : β, w ∉ Ts[0] ∧ w ∉ S.X_G ∧ S.G.Adj a0 w := ⟨w, hwT0, hwX, hua0 ▸ huw⟩
  let Xin := S.X_G.filter (fun x => ∃ z ∈ Ts[0], z ≠ a0 ∧ S.G.Adj z x)
  have hXin_ge : S.k - 1 ≤ Xin.card :=
    S.front_interior_X_nbhd_ge hP' hlen2 Xin (fun x => by simp [Xin, Ts, a0])
  have hx0_not_Xin : xs[0]'(by omega) ∉ Xin := by
    intro hx0_in
    obtain ⟨z0, hz0T0, hz0a0, hz0_x0⟩ := (Finset.mem_filter.mp hx0_in).2
    obtain ⟨P1, hP1, T0', hT0'ne, hTs1, hxs1, hT0'set, hT0'h, hT0'l⟩ := S.reorder_front hP' hz0T0 hz0a0
    have hW1 := S.woodall hP1
    have hTs1_len : (splitByX S.X_G P1).length = S.k + 1 := hW1.2.1
    have hxs1_len : (P1.filter (fun q => decide (q ∈ S.X_G))).length = S.k := hW1.1
    have h1head : ((splitByX S.X_G P1)[0]'(by omega)).head (hW1.2.2.1 _ (List.getElem_mem _)) = z0 := by
      have heq : (splitByX S.X_G P1)[0]'(by omega) = T0' := by simp [hTs1]
      simpa only [heq] using hT0'h
    have h1x0 : (P1.filter (fun q => decide (q ∈ S.X_G)))[0]'(by omega) = xs[0]'(by omega) := by
      simp only [xs, hxs1]
    obtain ⟨P2, hP2, hTs2, _⟩ := S.rotate_at_x hP1 (i := 0) (by omega)
      (by rw [h1head, h1x0]; exact hz0_x0)
    have hW2 := S.woodall hP2
    have hTs2_len : (splitByX S.X_G P2).length = S.k + 1 := hW2.2.1
    have hTs2_0 : (splitByX S.X_G P2)[0]'(by omega) = T0'.reverse := by
      have h := getElem_zero_rotate0_segs (T0' := T0') (R := (splitByX S.X_G P').tail) (by simp)
      simpa only [← hTs1, ← hTs2] using h
    have hTs2_0_ne : (splitByX S.X_G P2)[0]'(by omega) ≠ [] := hW2.2.2.1 _ (List.getElem_mem _)
    have ha0_h2 : ((splitByX S.X_G P2)[0]'(by omega)).head hTs2_0_ne = a0 := by
      simp only [hTs2_0, List.head_reverse]; exact hT0'l
    have hz0_l2 : ((splitByX S.X_G P2)[0]'(by omega)).getLast hTs2_0_ne = z0 := by
      simp only [hTs2_0, List.getLast_reverse]; exact hT0'h
    rcases S.front_interior_isolated hP2 (ha0_h2 ▸ List.head_mem hTs2_0_ne)
      (by rw [hz0_l2]; exact hz0a0.symm) w (hua0 ▸ huw) with h1 | h2
    · rw [hTs2_0, List.mem_reverse] at h1
      exact hwT0 (List.mem_toFinset.mp (hT0'set ▸ List.mem_toFinset.mpr h1))
    · exact hwX h2
  have hXin_eq : Xin = S.X_G.erase (xs[0]'(by omega)) := by
    have hsub : Xin ⊆ S.X_G.erase (xs[0]'(by omega)) := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hx0_not_Xin (h ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hx0X : xs[0]'(by omega) ∈ S.X_G := (S.ham_xs_mem hP' _).mp (List.getElem_mem _)
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx0X, S.hXG_card]; exact hXin_ge)
  refine ⟨hlen2, ha0_ext, fun i hi hi1 => ?_⟩
  have hlen : Ts.length = xs.length + 1 := by omega
  have hxs_nd := (interleave_nodup_props hlen ((interleave_splitByX S.X_G P').symm ▸ hP'.1)).1
  have hxi_ne_x0 : xs[i]'(by omega) ≠ xs[0]'(by omega) := by
    intro heq; have := (List.Nodup.getElem_inj_iff hxs_nd).mp heq; omega
  have hxi_in : xs[i]'(by omega) ∈ Xin := by
    rw [hXin_eq]; exact Finset.mem_erase.mpr ⟨hxi_ne_x0, (S.ham_xs_mem hP' _).mp (List.getElem_mem _)⟩
  exact (Finset.mem_filter.mp hxi_in).2

/-- **Lemma 4.5 (Formula F6)**: No external bridge `Q_int` connects `Ts[a].getLast` to `Ts[b].getLast` (`0 ≤ a < b < k`). -/
private lemma no_pred_bridge (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {a b : ℕ} (hab : a < b) (hbk : b < S.k)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[a]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [((splitByX S.X_G P')[b]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _))])).IsChain S.G.Adj) :
    False := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  obtain ⟨L1, M, R2, hL1, hM, hR2, hPsplit, _, hL1l, _, hMl, _, _, _, _, _⟩ :=
    split_two hlen hW.2.2.1 hab (by omega : b < xs.length)
  have hP_eq : P' = L1 ++ xs[a] :: (M ++ xs[b] :: R2) := hPeq.trans hPsplit
  have hPnd : (L1 ++ xs[a] :: (M ++ xs[b] :: R2)).Nodup := hP_eq ▸ hP'.1
  have hPch : (L1 ++ xs[a] :: (M ++ xs[b] :: R2)).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
  have ⟨hL1nd, hxaR, hdisjL1⟩ := List.nodup_append.mp hPnd
  have ⟨hxa_notR, hR1nd⟩ := List.nodup_cons.mp hxaR
  have ⟨hMnd, hxbR2, hdisjM⟩ := List.nodup_append.mp hR1nd
  have ⟨hxb_notR2, hR2nd⟩ := List.nodup_cons.mp hxbR2
  have hv_notP : S.v ∉ L1 ++ xs[a] :: (M ++ xs[b] :: R2) := hP_eq ▸ S.ham_v_not_mem hP'
  have hxa_ne_xb : xs[a] ≠ xs[b] := fun h => hxa_notR (List.mem_append_right M (h ▸ List.mem_cons_self))
  have hxa_nev : xs[a] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hv_nexb : S.v ≠ xs[b] := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
  -- Formula F6: `Q6 := L1 ++ Qint ++ M.reverse ++ ([xs[a], v, xs[b]] ++ R2)`
  let Q6 := L1 ++ Qint ++ M.reverse ++ ([xs[a], S.v, xs[b]] ++ R2)
  have hQext' : ∀ q ∈ Qint, q ∉ L1 ++ xs[a] :: (M ++ xs[b] :: R2) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext q hq
  have htail_nd : ([xs[a], S.v, xs[b]] ++ R2).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_three hxa_nev hxa_ne_xb hv_nexb, hR2nd, fun x hx y hy h => ?_⟩
    subst h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hxa_notR (List.mem_append_right M (List.mem_cons_of_mem _ hy))
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hy))))
      · exact hxb_notR2 (List.mem_singleton.mp hx'' ▸ hy)
  have hQ6nd : Q6.Nodup := by
    refine list_nodup_append_four hL1nd hQnd (List.nodup_reverse.mpr hMnd) htail_nd ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hxL hxQ; exact (hQext' x hxQ).1 (List.mem_append_left _ hxL)
    · intro x hxL hxM; rw [List.mem_reverse] at hxM; exact hdisjL1 x hxL x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
    · intro x hxL hxt
      rcases List.mem_append.mp hxt with hx3 | hxR2
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hdisjL1 _ hxL _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hxL)
          · exact hdisjL1 _ hxL _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))) rfl
      · exact hdisjL1 x hxL x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR2))) rfl
    · intro x hxQ hxM; rw [List.mem_reverse] at hxM
      exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
    · intro x hxQ hxt
      rcases List.mem_append.mp hxt with hx3 | hxR2
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact (hQext' _ hxQ).1 (List.mem_append_right _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact (hQext' _ hxQ).2 rfl
          · exact (hQext' _ hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))))
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR2))))
    · intro x hxM hxt; rw [List.mem_reverse] at hxM
      rcases List.mem_append.mp hxt with hx3 | hxR2
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hxa_notR (List.mem_append_left _ hxM)
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
          · exact hdisjM _ hxM _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
      · exact hdisjM x hxM x (List.mem_cons_of_mem _ hxR2) rfl
  have hL1ch : L1.IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hne' : M ++ xs[b] :: R2 ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
  have ⟨hxa_R1h, hR1ch⟩ := isChain_cons_head_tail hne' (isChain_of_append_r_bj hPch)
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
  have ⟨hxb_R2h, hR2ch⟩ := isChain_cons_head_tail hR2 (isChain_of_append_r_bj hR1ch)
  have hxa_Mh : S.G.Adj xs[a] (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hxa_R1h
  have hxa_v : S.G.Adj xs[a] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
  have hv_xb : S.G.Adj S.v xs[b] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))
  have h123 : (L1 ++ Qint ++ M.reverse).IsChain S.G.Adj :=
    isChain_bridge hL1 (List.reverse_ne_nil_iff.mpr hM) hL1ch (isChain_reverse_of hMch)
      (by rw [hL1l, List.head_reverse, hMl]; exact hbr)
  have htail_ch : ([xs[a], S.v, xs[b]] ++ R2).IsChain S.G.Adj :=
    isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hxa_v, List.isChain_cons_cons.mpr ⟨hv_xb, List.isChain_singleton _⟩⟩)
      hR2ch (fun _ _ => by simpa using hxb_R2h)
  have hQ6ch : Q6.IsChain S.G.Adj := isChain_append_adj_of h123 htail_ch (fun _ _ => by
    rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hM), List.getLast_reverse,
      List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
    exact hxa_Mh.symm)
  have hQ6len : S.P₀.length < Q6.length := by
    have hPlen : P'.length = L1.length + 1 + (M.length + 1 + R2.length) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP'
    simp only [Q6, List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega
  exact S.no_long_contradiction hQ6nd hQ6ch hQ6len

/-- Pure-list permutation helper for `Q7b.Nodup` and `Q10.Nodup` (instant `List.Perm.nodup`!). -/
private lemma nodup_F7b_F10_pieces {β : Type*}
    {T0 M Tj R Qint Hj : List β} {x0 xj1 xj v : β}
    (hPnd : (T0 ++ x0 :: (M ++ xj1 :: (Tj ++ xj :: R))).Nodup)
    (hv : v ∉ T0 ++ x0 :: (M ++ xj1 :: (Tj ++ xj :: R)))
    (hQnd : Qint.Nodup)
    (hQext : ∀ q ∈ Qint, q ∉ T0 ++ x0 :: (M ++ xj1 :: (Tj ++ xj :: R)) ∧ q ≠ v)
    (hHjnd : Hj.Nodup) (hHjmem : ∀ u, u ∈ Hj ↔ u ∈ Tj) :
    (([v, x0] ++ M ++ [xj1]) ++ T0 ++ Qint ++ (Hj ++ xj :: R)).Nodup ∧
    ((T0 ++ Qint) ++ M ++ [xj1, v, x0] ++ (Hj ++ xj :: R)).Nodup := by
  have hbase_nd : (v :: (Qint ++ (T0 ++ x0 :: (M ++ xj1 :: (Hj ++ xj :: R))))).Nodup := by
    have hPHj_nd : (T0 ++ x0 :: (M ++ xj1 :: (Hj ++ xj :: R))).Nodup := by
      have ⟨hT0nd, hx0R, hdisj0⟩ := List.nodup_append.mp hPnd
      have ⟨hx0n, hRest1⟩ := List.nodup_cons.mp hx0R
      have ⟨hMnd, hxj1R, hdisjM⟩ := List.nodup_append.mp hRest1
      have ⟨hxj1n, hRest2⟩ := List.nodup_cons.mp hxj1R
      have ⟨_, hxjR, hdisjTj⟩ := List.nodup_append.mp hRest2
      have hmem2 : ∀ u, u ∈ Hj ++ xj :: R ↔ u ∈ Tj ++ xj :: R := fun u => by
        simp only [List.mem_append, hHjmem]
      have h2nd : (Hj ++ xj :: R).Nodup := List.nodup_append.mpr ⟨hHjnd, hxjR, fun a ha b hb h =>
        hdisjTj a ((hHjmem a).mp ha) b hb h⟩
      have h1nd : (M ++ xj1 :: (Hj ++ xj :: R)).Nodup := List.nodup_append.mpr ⟨hMnd,
        List.nodup_cons.mpr ⟨fun h => hxj1n ((hmem2 _).mp h), h2nd⟩,
        fun a ha b hb h => hdisjM a ha b (by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hmem2 _).mp hb')) h⟩
      refine List.nodup_append.mpr ⟨hT0nd,
        List.nodup_cons.mpr ⟨fun h => hx0n (by
          rcases List.mem_append.mp h with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact List.mem_append_right M (h3 ▸ List.mem_cons_self)
            · exact List.mem_append_right M (List.mem_cons_of_mem _ ((hmem2 _).mp h4))), h1nd⟩,
        fun a ha b hb h => hdisj0 a ha b (by
          rcases List.mem_cons.mp hb with rfl | hb1
          · exact List.mem_cons_self
          · rcases List.mem_append.mp hb1 with hb2 | hb3
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hb2)
            · rcases List.mem_cons.mp hb3 with hb4 | hb5
              · exact List.mem_cons_of_mem _ (List.mem_append_right M (hb4 ▸ List.mem_cons_self))
              · exact List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ ((hmem2 _).mp hb5)))) h⟩
    have hmemP : ∀ u, u ∈ T0 ++ x0 :: (M ++ xj1 :: (Hj ++ xj :: R)) ↔
        u ∈ T0 ++ x0 :: (M ++ xj1 :: (Tj ++ xj :: R)) := fun u => by
      simp only [List.mem_append, List.mem_cons, hHjmem]
    refine List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_append.mpr ⟨hQnd, hPHj_nd, fun a ha b hb hab => by
        subst hab; exact (hQext a ha).1 ((hmemP a).mp hb)⟩⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact (hQext v h1).2 rfl
    · exact hv ((hmemP v).mp h2)
  let B := Hj ++ xj :: R
  have perm_swap_front : ∀ (L₁ L₂ L₃ : List β), List.Perm (L₁ ++ (L₂ ++ L₃)) (L₂ ++ (L₁ ++ L₃)) :=
    fun L₁ L₂ L₃ => by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right L₃
  have hperm_base : List.Perm (v :: (Qint ++ (T0 ++ x0 :: (M ++ xj1 :: B))))
      ([v, x0, xj1] ++ Qint ++ T0 ++ M ++ B) := by
    have h1 : List.Perm (x0 :: (M ++ xj1 :: B)) ([x0, xj1] ++ (M ++ B)) :=
      List.perm_middle.cons x0
    have h2 : List.Perm (T0 ++ x0 :: (M ++ xj1 :: B)) ([x0, xj1] ++ (T0 ++ (M ++ B))) :=
      (h1.append_left T0).trans (perm_swap_front T0 [x0, xj1] (M ++ B))
    have h3 : List.Perm (Qint ++ (T0 ++ x0 :: (M ++ xj1 :: B))) ([x0, xj1] ++ (Qint ++ (T0 ++ (M ++ B)))) :=
      (h2.append_left Qint).trans (perm_swap_front Qint [x0, xj1] (T0 ++ (M ++ B)))
    have h4 : List.Perm (v :: (Qint ++ (T0 ++ x0 :: (M ++ xj1 :: B)))) ([v, x0, xj1] ++ (Qint ++ (T0 ++ (M ++ B)))) :=
      h3.cons v
    simpa only [List.append_assoc] using h4
  have hcanon_nd : ([v, x0, xj1] ++ Qint ++ T0 ++ M ++ B).Nodup := hperm_base.nodup hbase_nd
  have hperm_7b : List.Perm ([v, x0, xj1] ++ Qint ++ T0 ++ M ++ B)
      (([v, x0] ++ M ++ [xj1]) ++ T0 ++ Qint ++ B) := by
    have p1 : List.Perm ([v, x0, xj1] ++ Qint ++ T0 ++ M) ([v, x0] ++ M ++ [xj1] ++ T0 ++ Qint) := by
      have s1 : List.Perm ([v, x0, xj1] ++ (Qint ++ T0 ++ M)) ([v, x0] ++ (xj1 :: (Qint ++ T0 ++ M))) := by
        simp only [List.cons_append, List.nil_append]
        exact List.Perm.refl _
      have s2 : List.Perm (xj1 :: (Qint ++ T0 ++ M)) (M ++ xj1 :: (T0 ++ Qint)) := by
        have a1 : List.Perm (Qint ++ T0) (T0 ++ Qint) := List.perm_append_comm
        have a2 : List.Perm (Qint ++ T0 ++ M) (M ++ (T0 ++ Qint)) := (a1.append_right M).trans List.perm_append_comm
        exact (a2.cons xj1).trans List.perm_middle.symm
      have s3 := s1.trans (List.Perm.append_left [v, x0] s2)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using s3
    simpa only [List.append_assoc] using p1.append_right B
  have hperm_10 : List.Perm ([v, x0, xj1] ++ Qint ++ T0 ++ M ++ B)
      ((T0 ++ Qint) ++ M ++ [xj1, v, x0] ++ B) := by
    have p1 : List.Perm ([v, x0, xj1] ++ Qint ++ T0 ++ M) ((T0 ++ Qint) ++ M ++ [xj1, v, x0]) := by
      have c1 : List.Perm [v, x0, xj1] [xj1, v, x0] := by
        have := List.perm_append_comm (l₁ := [v, x0]) (l₂ := [xj1])
        simpa only [List.cons_append, List.nil_append] using this
      have c2 : List.Perm (Qint ++ T0) (T0 ++ Qint) := List.perm_append_comm
      have c3 : List.Perm ([v, x0, xj1] ++ ((Qint ++ T0) ++ M)) (((T0 ++ Qint) ++ M) ++ [xj1, v, x0]) :=
        (c1.append (c2.append_right M)).trans List.perm_append_comm
      simpa only [List.append_assoc] using c3
    simpa only [List.append_assoc] using p1.append_right B
  exact ⟨hperm_7b.nodup hcanon_nd, hperm_10.nodup hcanon_nd⟩

/-- Helper (Formula F7a): Case `j = k` of `coupled_no_far_bridge`. -/
private lemma coupled_no_far_bridge_last (S : BJSetup β) {P1 : List β} (hP1 : S.IsHam P1)
    {aj : β} (haj1 : aj ∈ (splitByX S.X_G P1)[S.k]'(by have := (S.woodall hP1).2.1; omega))
    (hTk_clq : ∀ u ∈ ((splitByX S.X_G P1)[S.k]'(by have := (S.woodall hP1).2.1; omega)).toFinset,
      ∀ w ∈ ((splitByX S.X_G P1)[S.k]'(by have := (S.woodall hP1).2.1; omega)).toFinset, u ≠ w → S.G.Adj u w)
    (hT0h_xj : S.G.Adj (((splitByX S.X_G P1)[0]'(by have := (S.woodall hP1).2.1; omega)).head ((S.woodall hP1).2.2.1 _ (List.getElem_mem _)))
      ((P1.filter (fun u => decide (u ∈ S.X_G)))[S.k - 1]'(by have := (S.woodall hP1).1; have := S.hk2; omega)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext1 : ∀ q ∈ Qint, q ∉ P1 ∧ q ≠ S.v)
    (hbr1 : (((splitByX S.X_G P1)[0]'(by have := (S.woodall hP1).2.1; omega)).getLast ((S.woodall hP1).2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [aj])).IsChain S.G.Adj) :
    False := by
  have hW := S.woodall hP1
  let Ts := splitByX S.X_G P1
  let xs := P1.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P1 = interleave Ts xs := (interleave_splitByX S.X_G P1).symm
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh⟩ := clique_chain_from_bj hTk_clq (List.mem_toFinset.mpr haj1)
  have hHklen : Hk.length = (Ts[S.k]'(by omega)).length := by
    have hTknd := (interleave_nodup_props hlen (hPeq ▸ hP1.1)).2.1 S.k (by omega)
    have hset : Hk.toFinset = (Ts[S.k]'(by omega)).toFinset := by ext u; simp [Ts, hHkmem]
    rw [← List.toFinset_card_of_nodup hHknd, hset, List.toFinset_card_of_nodup hTknd]
  obtain ⟨_, M, _, _, hM, _, hPsplit, _, _, _, _, _, _, hL0, hRlast, _⟩ :=
    split_two hlen hW.2.2.1 (a := 0) (b := S.k - 1) (by omega) (by omega)
  have h0 : 0 < Ts.length := by omega
  have hk : S.k < Ts.length := by omega
  have hx0 : 0 < xs.length := by omega
  have hxk : S.k - 1 < xs.length := by omega
  have hT0ne : Ts[0]'h0 ≠ [] := hW.2.2.1 _ (List.getElem_mem h0)
  have hP_eq : P1 = Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk) := by
    have hidx : Ts[xs.length]'(by omega) = Ts[S.k]'hk := by congr 1
    have hsp : interleave Ts xs = Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk) := by
      rw [hPsplit, hL0 rfl, hRlast (by omega), hidx]
    exact hPeq.trans hsp
  have hPnd : (Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk)).Nodup := hP_eq ▸ hP1.1
  have hPch : (Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk)).IsChain S.G.Adj := hP_eq ▸ hP1.2.1
  have hv_notP : S.v ∉ Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk) := hP_eq ▸ S.ham_v_not_mem hP1
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0]'h0 ++ xs[0]'hx0 :: (M ++ xs[S.k - 1]'hxk :: Ts[S.k]'hk) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext1 q hq
  let T0 := Ts[0]'h0
  let Tk := Ts[S.k]'hk
  let x0 := xs[0]'hx0
  let xk1 := xs[S.k - 1]'hxk
  let Q7a := ([S.v, x0] ++ M) ++ [xk1] ++ T0 ++ (Qint ++ Hk)
  have hQ7nd : Q7a.Nodup := by
    have hPHk_nd : (T0 ++ x0 :: (M ++ xk1 :: Hk)).Nodup := by
      have ⟨hT0nd, hx0R, hdisj0⟩ := List.nodup_append.mp hPnd
      have ⟨hx0_notR, hR1nd⟩ := List.nodup_cons.mp hx0R
      have ⟨hMnd, hxkTk, hdisjM⟩ := List.nodup_append.mp hR1nd
      have ⟨hxk_notTk, _⟩ := List.nodup_cons.mp hxkTk
      have hxk_notHk : xk1 ∉ Hk := fun h => hxk_notTk (List.mem_toFinset.mp ((hHkmem xk1).mp h))
      have hM_Hk : ∀ a ∈ M, ∀ b ∈ xk1 :: Hk, a ≠ b := fun a ha b hb hab => by
        subst hab
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hdisjM _ ha _ List.mem_cons_self rfl
        · exact hdisjM _ ha _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp ((hHkmem _).mp hb'))) rfl
      have hx0_notR' : x0 ∉ M ++ xk1 :: Hk := fun h => by
        rcases List.mem_append.mp h with h1 | h2
        · exact hx0_notR (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with heq | h3
          · exact hx0_notR (List.mem_append_right M (by change x0 ∈ xk1 :: Tk; rw [heq]; exact List.mem_cons_self))
          · exact hx0_notR (List.mem_append_right M (List.mem_cons_of_mem _ (List.mem_toFinset.mp ((hHkmem _).mp h3))))
      refine List.nodup_append.mpr ⟨hT0nd, List.nodup_cons.mpr ⟨hx0_notR', List.nodup_append.mpr ⟨hMnd, List.nodup_cons.mpr ⟨hxk_notHk, hHknd⟩, hM_Hk⟩⟩, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_cons.mp hb with rfl | h1
      · exact hdisj0 _ ha _ List.mem_cons_self rfl
      · rcases List.mem_append.mp h1 with h2 | h3
        · exact hdisj0 _ ha _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2)) rfl
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact hdisj0 _ ha _ (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)) rfl
          · exact hdisj0 _ ha _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ (List.mem_toFinset.mp ((hHkmem _).mp h4))))) rfl
    have hmemP : ∀ u, u ∈ T0 ++ x0 :: (M ++ xk1 :: Hk) ↔ u ∈ T0 ++ x0 :: (M ++ xk1 :: Tk) := fun u => by
      simp only [List.mem_append, List.mem_cons, hHkmem, List.mem_toFinset]; rfl
    have hbase_nd : (S.v :: (Qint ++ (T0 ++ x0 :: (M ++ xk1 :: Hk)))).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_,
        List.nodup_append.mpr ⟨hQnd, hPHk_nd, fun a ha b hb hab => by
          subst hab; exact (hQext' a ha).1 ((hmemP a).mp hb)⟩⟩
      rcases List.mem_append.mp h with h1 | h2
      · exact (hQext' S.v h1).2 rfl
      · exact hv_notP ((hmemP S.v).mp h2)
    have perm_swap : ∀ (L₁ L₂ L₃ : List β), List.Perm (L₁ ++ (L₂ ++ L₃)) (L₂ ++ (L₁ ++ L₃)) :=
      fun L₁ L₂ L₃ => by rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right L₃
    have hperm : List.Perm (S.v :: (Qint ++ (T0 ++ x0 :: (M ++ xk1 :: Hk)))) Q7a := by
      have p1 : List.Perm (x0 :: (M ++ xk1 :: Hk)) (([x0] ++ M ++ [xk1]) ++ Hk) := by
        simp only [List.cons_append, List.nil_append, List.append_assoc]; exact List.Perm.refl _
      have p2 : List.Perm (T0 ++ x0 :: (M ++ xk1 :: Hk)) (([x0] ++ M ++ [xk1]) ++ (T0 ++ Hk)) :=
        (p1.append_left T0).trans (perm_swap T0 ([x0] ++ M ++ [xk1]) Hk)
      have p3 : List.Perm (Qint ++ (T0 ++ x0 :: (M ++ xk1 :: Hk))) (([x0] ++ M ++ [xk1]) ++ (Qint ++ (T0 ++ Hk))) :=
        (p2.append_left Qint).trans (perm_swap Qint ([x0] ++ M ++ [xk1]) (T0 ++ Hk))
      have p4 : List.Perm (Qint ++ (T0 ++ Hk)) (T0 ++ (Qint ++ Hk)) := perm_swap Qint T0 Hk
      have p5 : List.Perm (S.v :: (Qint ++ (T0 ++ x0 :: (M ++ xk1 :: Hk))))
          (S.v :: (([x0] ++ M ++ [xk1]) ++ (T0 ++ (Qint ++ Hk)))) :=
        (p3.trans (p4.append_left _)).cons S.v
      simpa only [Q7a, List.cons_append, List.nil_append, List.append_assoc] using p5
    exact hperm.nodup hbase_nd
  have hT0ch : T0.IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hne' : M ++ xk1 :: Tk ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
  have ⟨hx0_R1h, hR1ch⟩ := isChain_cons_head_tail hne' (isChain_of_append_r_bj hPch)
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
  have hx0_Mh : S.G.Adj x0 (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hx0_R1h
  have hMl_xk : S.G.Adj (M.getLast hM) xk1 := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hv_x0 : S.G.Adj S.v x0 := (S.hv_adj _).mpr ((S.ham_xs_mem hP1 _).mp (List.getElem_mem hx0))
  have hQ7ch : Q7a.IsChain S.G.Adj := by
    have h1 : ([S.v, x0] ++ M).IsChain S.G.Adj :=
      isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_singleton _⟩) hMch (fun _ _ => by simpa using hx0_Mh)
    have h12 : ([S.v, x0] ++ M ++ [xk1]).IsChain S.G.Adj :=
      isChain_append_adj_of h1 (List.isChain_singleton _) (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ hM, List.head_singleton]; exact hMl_xk)
    have h34 : (T0 ++ Qint ++ Hk).IsChain S.G.Adj :=
      isChain_bridge hT0ne hHkne hT0ch hHkch (by rw [hHkh]; exact hbr1)
    have h123 : ([S.v, x0] ++ M ++ [xk1] ++ (T0 ++ Qint ++ Hk)).IsChain S.G.Adj :=
      isChain_append_adj_of h12 h34 (fun _ _ => by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hT0ne _),
          List.head_append_of_ne_nil hT0ne]
        exact hT0h_xj.symm)
    simpa only [Q7a, List.append_assoc] using h123
  have hQ7len : S.P₀.length < Q7a.length := by
    have hPlen := congrArg List.length hP_eq
    simp only [List.length_append, List.length_cons] at hPlen
    have hP0 := S.ham_len hP1
    simp only [Q7a, T0, List.length_append, List.length_cons, List.length_nil, hHklen]; omega
  exact S.no_long_contradiction hQ7nd hQ7ch hQ7len

/-- Helper (Formula F7b): Case `2 ≤ j < k` of `coupled_no_far_bridge`. -/
private lemma coupled_no_far_bridge_mid (S : BJSetup β) {P1 : List β} (hP1 : S.IsHam P1)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < S.k)
    {aj : β} (haj1 : aj ∈ (splitByX S.X_G P1)[j]'(by have := (S.woodall hP1).2.1; omega))
    (haj_ne_last : aj ≠ ((splitByX S.X_G P1)[j]'(by have := (S.woodall hP1).2.1; omega)).getLast ((S.woodall hP1).2.2.1 _ (List.getElem_mem _)))
    (hTj_clq : ∀ u ∈ ((splitByX S.X_G P1)[j]'(by have := (S.woodall hP1).2.1; omega)).toFinset,
      ∀ w ∈ ((splitByX S.X_G P1)[j]'(by have := (S.woodall hP1).2.1; omega)).toFinset, u ≠ w → S.G.Adj u w)
    (hT0h_xj : S.G.Adj (((splitByX S.X_G P1)[0]'(by have := (S.woodall hP1).2.1; omega)).head ((S.woodall hP1).2.2.1 _ (List.getElem_mem _)))
      ((P1.filter (fun u => decide (u ∈ S.X_G)))[j - 1]'(by have := (S.woodall hP1).1; omega)))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext1 : ∀ q ∈ Qint, q ∉ P1 ∧ q ≠ S.v)
    (hbr1 : (((splitByX S.X_G P1)[0]'(by have := (S.woodall hP1).2.1; omega)).getLast ((S.woodall hP1).2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [aj])).IsChain S.G.Adj) :
    False := by
  have hW := S.woodall hP1
  let Ts := splitByX S.X_G P1
  let xs := P1.filter (fun u => decide (u ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have hPeq : P1 = interleave Ts xs := (interleave_splitByX S.X_G P1).symm
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hTj_clq (List.mem_toFinset.mpr haj1) (List.mem_toFinset.mpr (List.getLast_mem _)) haj_ne_last
  have hHjlen : Hj.length = (Ts[j]'(by omega)).length := by
    have hTjnd := (interleave_nodup_props hlen (hPeq ▸ hP1.1)).2.1 j (by omega)
    have hset : Hj.toFinset = (Ts[j]'(by omega)).toFinset := by ext u; simp [Ts, hHjmem]
    rw [← List.toFinset_card_of_nodup hHjnd, hset, List.toFinset_card_of_nodup hTjnd]
  obtain ⟨M, R, hM, hR, hPsplit, _, _, _⟩ := split_three_seg hlen hW.2.2.1 hj2 (by omega : j < xs.length)
  have hP_eq : P1 = Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) := hPeq.trans hPsplit
  have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R))).Nodup := hP_eq ▸ hP1.1
  have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R))).IsChain S.G.Adj := hP_eq ▸ hP1.2.1
  have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) := hP_eq ▸ S.ham_v_not_mem hP1
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext1 q hq
  let Q7b := ([S.v, xs[0]] ++ M ++ [xs[j - 1]]) ++ Ts[0] ++ Qint ++ (Hj ++ xs[j] :: R)
  have hQ7nd : Q7b.Nodup :=
    (nodup_F7b_F10_pieces hPnd hv_notP hQnd hQext' hHjnd (fun u => by simpa using hHjmem u)).1
  have hT0ch : Ts[0].IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hne' : M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R) ≠ [] := List.append_ne_nil_of_left_ne_nil hM _
  have ⟨hx0_R1h, hRest1ch⟩ := isChain_cons_head_tail hne' (isChain_of_append_r_bj hPch)
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hRest1ch
  have hRest2ch : (Ts[j] ++ xs[j] :: R).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil (hW.2.2.1 _ (List.getElem_mem _)) _) (isChain_of_append_r_bj hRest1ch)).2
  have hxjRch : (xs[j] :: R).IsChain S.G.Adj := isChain_of_append_r_bj hRest2ch
  have hTjl_xj : S.G.Adj ((Ts[j]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _))) xs[j] :=
    adj_across_append_bj hRest2ch (hW.2.2.1 _ (List.getElem_mem _)) (List.cons_ne_nil _ _)
  have hx0_Mh : S.G.Adj xs[0] (M.head hM) := by rwa [List.head_append_of_ne_nil hM] at hx0_R1h
  have hMl_xj1 : S.G.Adj (M.getLast hM) xs[j - 1] := adj_across_append_bj hRest1ch hM (List.cons_ne_nil _ _)
  have hv_x0 : S.G.Adj S.v xs[0] := (S.hv_adj _).mpr ((S.ham_xs_mem hP1 _).mp (List.getElem_mem _))
  have hQ7ch : Q7b.IsChain S.G.Adj := by
    have h1 : ([S.v, xs[0]] ++ M ++ [xs[j - 1]]).IsChain S.G.Adj :=
      isChain_append_adj_of
        (isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_singleton _⟩) hMch
          (fun _ _ => by simpa using hx0_Mh))
        (List.isChain_singleton _)
        (fun _ _ => by rw [List.getLast_append_of_ne_nil _ hM, List.head_singleton]; exact hMl_xj1)
    have h4 : (Hj ++ xs[j] :: R).IsChain S.G.Adj :=
      isChain_append_adj_of hHjch hxjRch (fun _ _ => by rw [hHjl, List.head_cons]; exact hTjl_xj)
    have h0 : 0 < Ts.length := by omega
    have hT0ne : Ts[0]'h0 ≠ [] := hW.2.2.1 _ (List.getElem_mem h0)
    have h234 : (Ts[0] ++ Qint ++ (Hj ++ xs[j] :: R)).IsChain S.G.Adj :=
      isChain_bridge hT0ne (List.append_ne_nil_of_left_ne_nil hHjne _) hT0ch h4
        (by rw [List.head_append_of_ne_nil hHjne, hHjh]; exact hbr1)
    have hall := isChain_append_adj_of h1 h234 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
        List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hT0ne _),
        List.head_append_of_ne_nil hT0ne]
      exact hT0h_xj.symm)
    simpa only [Q7b, List.append_assoc] using hall
  have hQ7len : S.P₀.length < Q7b.length := by
    have hPlen := congrArg List.length hP_eq
    simp only [List.length_append, List.length_cons] at hPlen
    have hP0 := S.ham_len hP1
    simp only [Q7b, List.length_append, List.length_cons, List.length_nil, hHjlen]; omega
  exact S.no_long_contradiction hQ7nd hQ7ch hQ7len

/-- **Claim 4.6a (Formulas F7a & F7b)**: If `Ts[0]` is coupled and every segment of `P'` is a clique,
there is NO external bridge `Q_int` from `Ts[0].getLast` to ANY `a_j ∈ Ts[j]` (`2 ≤ j ≤ k`). -/
private lemma coupled_no_far_bridge (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hclq_all : ∀ T ∈ splitByX S.X_G P', ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w)
    (hcoupled : ∃ u ∈ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega),
      ∃ w : β, w ∉ (splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega) ∧ w ∉ S.X_G ∧ S.G.Adj u w)
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ S.k)
    {aj : β} (haj : aj ∈ (splitByX S.X_G P')[j]'(by have := (S.woodall hP').2.1; omega))
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [aj])).IsChain S.G.Adj) :
    False := by
  have hW0 := S.woodall hP'
  have hTs0_len : (splitByX S.X_G P').length = S.k + 1 := hW0.2.1
  have hxs0_len : (P'.filter (fun z => decide (z ∈ S.X_G))).length = S.k := hW0.1
  have hk2_0 : 2 ≤ S.k := S.hk2
  have ⟨_, _, hXin_full⟩ := S.coupled_front_Xin_full hP' hcoupled
  by_cases hpred : ∃ hjk' : j < S.k, aj = ((splitByX S.X_G P')[j]'(by omega)).getLast (hW0.2.2.1 _ (List.getElem_mem _))
  · obtain ⟨hjk', heq⟩ := hpred
    exact S.no_pred_bridge hP' (a := 0) (b := j) (by omega) hjk' hQnd hQext (heq ▸ hbr)
  · obtain ⟨z, hzT0, hza0, hz_xj⟩ := hXin_full (j - 1) (by omega) (by omega)
    obtain ⟨P1, hP1, T0', hT0'ne, hTs1eq, hxs1eq, _, hT0'h, hT0'l⟩ := S.reorder_front hP' hzT0 hza0
    have hW := S.woodall hP1
    let Ts := splitByX S.X_G P1
    let xs := P1.filter (fun u => decide (u ∈ S.X_G))
    have hxs_len : xs.length = S.k := hW.1
    have hTs_len : Ts.length = S.k + 1 := hW.2.1
    have hT0_eq : Ts[0]'(by omega) = T0' := by simp [Ts, hTs1eq]
    have hTj_eq : Ts[j]'(by omega) = (splitByX S.X_G P')[j]'(by omega) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Ts, hTs1eq, hm, List.getElem_cons_succ, List.getElem_tail]
    have hxs_j1 : xs[j - 1]'(by omega) = (P'.filter (fun u => decide (u ∈ S.X_G)))[j - 1]'(by omega) := by
      simp only [xs, hxs1eq]
    have hT0h_xj : S.G.Adj ((Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _))) (xs[j - 1]'(by omega)) := by
      have : (Ts[0]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) = z := by simpa only [hT0_eq] using hT0'h
      rw [this, hxs_j1]; exact hz_xj
    have hT0l_eq : (Ts[0]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) =
        ((splitByX S.X_G P')[0]'(by omega)).getLast (hW0.2.2.1 _ (List.getElem_mem _)) := by
      simpa only [hT0_eq] using hT0'l
    have hQext1 : ∀ q ∈ Qint, q ∉ P1 ∧ q ≠ S.v := fun q hq =>
      ⟨fun hm => (hQext q hq).1 ((S.ham_mem_iff hP' q).mpr ((S.ham_mem_iff hP1 q).mp hm)), (hQext q hq).2⟩
    have haj1 : aj ∈ Ts[j]'(by omega) := hTj_eq.symm ▸ haj
    have hTj_clq : ∀ u ∈ (Ts[j]'(by omega)).toFinset, ∀ w ∈ (Ts[j]'(by omega)).toFinset, u ≠ w → S.G.Adj u w := by
      intro u hu w hw hne
      exact hclq_all ((splitByX S.X_G P')[j]'(by omega)) (List.getElem_mem _) u
        (List.mem_toFinset.mp (hTj_eq ▸ hu)) w (List.mem_toFinset.mp (hTj_eq ▸ hw)) hne
    have hbr1 : ((Ts[0]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) :: (Qint ++ [aj])).IsChain S.G.Adj :=
      hT0l_eq.symm ▸ hbr
    by_cases hjk_eq : j = S.k
    · subst hjk_eq
      exact S.coupled_no_far_bridge_last hP1 haj1 hTj_clq hT0h_xj hQnd hQext1 hbr1
    · have hjlt : j < S.k := by omega
      have haj_ne_last : aj ≠ (Ts[j]'(by omega)).getLast (hW.2.2.1 _ (List.getElem_mem _)) := by
        intro heq; apply hpred; refine ⟨hjlt, ?_⟩; simpa only [hTj_eq] using heq
      exact S.coupled_no_far_bridge_mid hP1 hj2 hjlt haj1 haj_ne_last hTj_clq hT0h_xj hQnd hQext1 hbr1

/-- Helper (Formula F8): External bridge `a0 - Qint - Ts[1].head` and `xs[0] ~ w ∈ Ts[k]` give contradiction. -/
private lemma contradiction_F8 (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hclq_all : ∀ T ∈ splitByX S.X_G P', ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [((splitByX S.X_G P')[1]'(by have := (S.woodall hP').2.1; have := S.hk2; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _))])).IsChain S.G.Adj)
    {w : β} (hwTk : w ∈ (splitByX S.X_G P')[S.k]'(by have := (S.woodall hP').2.1; omega))
    (hx0_w : S.G.Adj ((P'.filter (fun z => decide (z ∈ S.X_G)))[0]'(by have := (S.woodall hP').1; have := S.hk2; omega)) w) :
    False := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hj : S.k < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, hTs_nd, _, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  have hTk_clq : ∀ u ∈ (Ts[S.k]'hj).toFinset, ∀ q ∈ (Ts[S.k]'hj).toFinset, u ≠ q → S.G.Adj u q := fun u hu q hq hne =>
    hclq_all (Ts[S.k]'hj) (List.getElem_mem hj) u (List.mem_toFinset.mp hu) q (List.mem_toFinset.mp hq) hne
  obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh⟩ := clique_chain_from_bj hTk_clq (List.mem_toFinset.mpr hwTk)
  have hHklen : Hk.length = (Ts[S.k]'hj).length := by
    have hset : Hk.toFinset = (Ts[S.k]'hj).toFinset := by ext u; simp [hHkmem]
    rw [← List.toFinset_card_of_nodup hHknd, hset, List.toFinset_card_of_nodup (hTs_nd S.k hj)]
  obtain ⟨_, M, _, _, hM, _, hPsplit, _, _, hMh, _, _, _, hL0, hRlast, _⟩ :=
    split_two hlen hW.2.2.1 (a := 0) (b := S.k - 1) (by omega) (by omega)
  have hP_eq : P' = Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k]) := by
    have hidx : Ts[xs.length]'(by omega) = Ts[S.k]'hj := by congr 1
    have hsp : interleave Ts xs = Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k]) := by
      rw [hPsplit, hL0 rfl, hRlast (by omega), hidx]
    exact hPeq.trans hsp
  have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k])).Nodup := hP_eq ▸ hP'.1
  have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k])).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
  have ⟨hT0nd, hx0R, hdisj0⟩ := List.nodup_append.mp hPnd
  have ⟨hx0_notR, hR1nd⟩ := List.nodup_cons.mp hx0R
  have ⟨hMnd, hxkTk, hdisjM⟩ := List.nodup_append.mp hR1nd
  have ⟨hxk_notTk, _⟩ := List.nodup_cons.mp hxkTk
  have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k]) := hP_eq ▸ S.ham_v_not_mem hP'
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0] ++ xs[0] :: (M ++ xs[S.k - 1] :: Ts[S.k]) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext q hq
  have hxk_ne_x0 : xs[S.k - 1] ≠ xs[0] := fun h => hx0_notR (List.mem_append_right M (h.symm ▸ List.mem_cons_self))
  have hxk_nev : xs[S.k - 1] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
  have hv_nex0 : S.v ≠ xs[0] := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
  let Q8 := (Ts[0] ++ Qint) ++ M ++ [xs[S.k - 1], S.v, xs[0]] ++ Hk
  have h1nd : (Ts[0] ++ Qint).Nodup := List.nodup_append.mpr ⟨hT0nd, hQnd, fun a ha b hb h =>
    (hQext' b hb).1 (List.mem_append_left _ (h ▸ ha))⟩
  have h3nd : ([xs[S.k - 1], S.v, xs[0]] : List β).Nodup := nodup_three hxk_nev hxk_ne_x0 hv_nex0
  have hQ8nd : Q8.Nodup := by
    refine list_nodup_append_four h1nd hMnd h3nd hHknd ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hxM
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
    · intro x hx1 hx3
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hdisj0 _ hx0 _ (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)) rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hx0)
          · exact hdisj0 _ hx0 _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact (hQext' _ hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)))
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact (hQext' S.v hxQ).2 rfl
          · exact (hQext' _ hxQ).1 (List.mem_append_right _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))
    · intro x hx1 hxH
      have hxTk := List.mem_toFinset.mp ((hHkmem x).mp hxH)
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxTk))) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxTk))))
    · intro x hxM hx3
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hdisjM _ hxM _ List.mem_cons_self rfl
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
        · exact hx0_notR (List.mem_append_left _ (List.mem_singleton.mp hx'' ▸ hxM))
    · intro x hxM hxH; exact hdisjM x hxM x (List.mem_cons_of_mem _ (List.mem_toFinset.mp ((hHkmem x).mp hxH))) rfl
    · intro x hx3 hxH
      have hxTk := List.mem_toFinset.mp ((hHkmem x).mp hxH)
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hxk_notTk hxTk
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxTk))))
        · exact hx0_notR (List.mem_append_right M (List.mem_cons_of_mem _ (List.mem_singleton.mp hx'' ▸ hxTk)))
  have hT0ch : Ts[0].IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hR1ch : (M ++ xs[S.k - 1] :: Ts[S.k]).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hPch)).2
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hR1ch
  have hMl_xk : S.G.Adj (M.getLast hM) xs[S.k - 1] := adj_across_append_bj hR1ch hM (List.cons_ne_nil _ _)
  have hxk_v : S.G.Adj xs[S.k - 1] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
  have hv_x0 : S.G.Adj S.v xs[0] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))
  have h12 : (Ts[0] ++ Qint ++ M).IsChain S.G.Adj :=
    isChain_bridge (hW.2.2.1 _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
  have h34 : ([xs[S.k - 1], S.v, xs[0]] ++ Hk).IsChain S.G.Adj :=
    isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hxk_v, List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_singleton _⟩⟩)
      hHkch (fun _ _ => by simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hHkh]; exact hx0_w)
  have hQ8ch : Q8.IsChain S.G.Adj := by
    have := isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hMl_xk)
    simpa only [Q8, List.append_assoc] using this
  have hQ8len : S.P₀.length < Q8.length := by
    have hPlen : P'.length = Ts[0].length + 1 + (M.length + 1 + (Ts[S.k]'hj).length) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP'
    simp only [Q8, List.length_append, List.length_cons, List.length_nil, hHklen]; omega
  exact S.no_long_contradiction hQ8nd hQ8ch hQ8len

/-- Helper (Formula F9): External bridge `a0 - Qint - Ts[1].head` and `xs[0] ~ Ts[j].getLast` (`2 ≤ j < k`). -/
private lemma contradiction_F9 (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [((splitByX S.X_G P')[1]'(by have := (S.woodall hP').2.1; have := S.hk2; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _))])).IsChain S.G.Adj)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < S.k)
    (hx0_last : S.G.Adj ((P'.filter (fun z => decide (z ∈ S.X_G)))[0]'(by have := (S.woodall hP').1; have := S.hk2; omega))
      (((splitByX S.X_G P')[j]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))) :
    False := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  obtain ⟨_, M, R, _, hM, hR, hPsplit, _, _, hMh, hMl, _, _, hL0, _, _⟩ :=
    split_two hlen hW.2.2.1 (a := 0) (b := j) (by omega) (by omega)
  have hP_eq : P' = Ts[0] ++ xs[0] :: (M ++ xs[j] :: R) := hPeq.trans (by simpa only [hL0 rfl] using hPsplit)
  have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[j] :: R)).Nodup := hP_eq ▸ hP'.1
  have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[j] :: R)).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
  have ⟨hT0nd, hx0Rest, hdisj0⟩ := List.nodup_append.mp hPnd
  have ⟨hx0_notRest, hRest1⟩ := List.nodup_cons.mp hx0Rest
  have ⟨hMnd, hxjR, hdisjM⟩ := List.nodup_append.mp hRest1
  have ⟨hxj_notR, hRnd⟩ := List.nodup_cons.mp hxjR
  have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[j] :: R) := hP_eq ▸ S.ham_v_not_mem hP'
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0] ++ xs[0] :: (M ++ xs[j] :: R) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext q hq
  have hx0_ne_xj : xs[0] ≠ xs[j] := fun h => hx0_notRest (List.mem_append_right M (h ▸ List.mem_cons_self))
  have hx0_nev : xs[0] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hv_nexj : S.v ≠ xs[j] := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
  let Q9 := (Ts[0] ++ Qint) ++ M ++ [xs[0], S.v, xs[j]] ++ R
  have h1nd : (Ts[0] ++ Qint).Nodup := List.nodup_append.mpr ⟨hT0nd, hQnd, fun a ha b hb h =>
    (hQext' b hb).1 (List.mem_append_left _ (h ▸ ha))⟩
  have h3nd : ([xs[0], S.v, xs[j]] : List β).Nodup := nodup_three hx0_nev hx0_ne_xj hv_nexj
  have hQ9nd : Q9.Nodup := by
    refine list_nodup_append_four h1nd hMnd h3nd hRnd ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hxM
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
    · intro x hx1 hx3
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hdisj0 _ hx0 _ List.mem_cons_self rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hx0)
          · exact hdisj0 _ hx0 _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))) rfl
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact (hQext' _ hxQ).1 (List.mem_append_right _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact (hQext' S.v hxQ).2 rfl
          · exact (hQext' _ hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_singleton.mp hx'' ▸ List.mem_cons_self))))
    · intro x hx1 hxR
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))))
    · intro x hxM hx3
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hx0_notRest (List.mem_append_left _ hxM)
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
        · exact hdisjM _ hxM _ (List.mem_singleton.mp hx'' ▸ List.mem_cons_self) rfl
    · intro x hxM hxR; exact hdisjM x hxM x (List.mem_cons_of_mem _ hxR) rfl
    · intro x hx3 hxR
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hx0_notRest (List.mem_append_right M (List.mem_cons_of_mem _ hxR))
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))))
        · exact hxj_notR (List.mem_singleton.mp hx'' ▸ hxR)
  have hT0ch : Ts[0].IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hRest1ch : (M ++ xs[j] :: R).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hPch)).2
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hRest1ch
  have ⟨hxj_Rh, hRch⟩ := isChain_cons_head_tail hR (isChain_of_append_r_bj hRest1ch)
  have hx0_v : S.G.Adj xs[0] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
  have hv_xj : S.G.Adj S.v xs[j] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))
  have h12 : (Ts[0] ++ Qint ++ M).IsChain S.G.Adj :=
    isChain_bridge (hW.2.2.1 _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
  have h34 : ([xs[0], S.v, xs[j]] ++ R).IsChain S.G.Adj :=
    isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hx0_v, List.isChain_cons_cons.mpr ⟨hv_xj, List.isChain_singleton _⟩⟩)
      hRch (fun _ _ => by simpa using hxj_Rh)
  have hQ9ch : Q9.IsChain S.G.Adj := by
    have := isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, hMl,
        List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hx0_last.symm)
    simpa only [Q9, List.append_assoc] using this
  have hQ9len : S.P₀.length < Q9.length := by
    have hPlen : P'.length = Ts[0].length + 1 + (M.length + 1 + R.length) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP'
    simp only [Q9, List.length_append, List.length_cons, List.length_nil]; omega
  exact S.no_long_contradiction hQ9nd hQ9ch hQ9len

/-- Helper (Formula F10): External bridge `a0 - Qint - Ts[1].head` and `xs[0] ~ w ∈ Ts[j] \ {Ts[j].getLast}` (`2 ≤ j < k`). -/
private lemma contradiction_F10 (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    (hclq_all : ∀ T ∈ splitByX S.X_G P', ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w)
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [((splitByX S.X_G P')[1]'(by have := (S.woodall hP').2.1; have := S.hk2; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _))])).IsChain S.G.Adj)
    {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j < S.k)
    {w : β} (hwTj : w ∈ (splitByX S.X_G P')[j]'(by have := (S.woodall hP').2.1; omega))
    (hwlast : w ≠ ((splitByX S.X_G P')[j]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))
    (hx0_w : S.G.Adj ((P'.filter (fun z => decide (z ∈ S.X_G)))[0]'(by have := (S.woodall hP').1; have := S.hk2; omega)) w) :
    False := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, hTs_nd, _, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  have hTj_clq : ∀ u ∈ (Ts[j]'hj).toFinset, ∀ q ∈ (Ts[j]'hj).toFinset, u ≠ q → S.G.Adj u q := fun u hu q hq hne =>
    hclq_all (Ts[j]'hj) (List.getElem_mem hj) u (List.mem_toFinset.mp hu) q (List.mem_toFinset.mp hq) hne
  obtain ⟨Hj, hHjne, hHjnd, hHjch, hHjmem, hHjh, hHjl⟩ :=
    clique_chain_between_bj hTj_clq (List.mem_toFinset.mpr hwTj) (List.mem_toFinset.mpr (List.getLast_mem _)) hwlast
  have hHjlen : Hj.length = (Ts[j]'hj).length := by
    have hset : Hj.toFinset = (Ts[j]'hj).toFinset := by ext u; simp [hHjmem]
    rw [← List.toFinset_card_of_nodup hHjnd, hset, List.toFinset_card_of_nodup (hTs_nd j hj)]
  obtain ⟨M, R, hM, hR, hPsplit, hMh, _, _⟩ := split_three_seg hlen hW.2.2.1 hj2 (by omega : j < xs.length)
  have hP_eq : P' = Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) := hPeq.trans hPsplit
  have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R))).Nodup := hP_eq ▸ hP'.1
  have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R))).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
  have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) := hP_eq ▸ S.ham_v_not_mem hP'
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext q hq
  let Q10 := (Ts[0] ++ Qint) ++ M ++ [xs[j - 1], S.v, xs[0]] ++ (Hj ++ xs[j] :: R)
  have hQ10nd : Q10.Nodup :=
    (nodup_F7b_F10_pieces hPnd hv_notP hQnd hQext' hHjnd (fun u => by simpa using hHjmem u)).2
  have hT0ch : Ts[0].IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hRest1ch : (M ++ xs[j - 1] :: (Ts[j] ++ xs[j] :: R)).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hPch)).2
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hRest1ch
  have hRest2ch : (Ts[j] ++ xs[j] :: R).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil (hW.2.2.1 _ (List.getElem_mem hj)) _) (isChain_of_append_r_bj hRest1ch)).2
  have hxjRch : (xs[j] :: R).IsChain S.G.Adj := isChain_of_append_r_bj hRest2ch
  have hTjl_xj : S.G.Adj ((Ts[j]'hj).getLast (hW.2.2.1 _ (List.getElem_mem hj))) xs[j] :=
    adj_across_append_bj hRest2ch (hW.2.2.1 _ (List.getElem_mem hj)) (List.cons_ne_nil _ _)
  have hMl_xj1 : S.G.Adj (M.getLast hM) xs[j - 1] := adj_across_append_bj hRest1ch hM (List.cons_ne_nil _ _)
  have hxj1_v : S.G.Adj xs[j - 1] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
  have hv_x0 : S.G.Adj S.v xs[0] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))
  have h12 : (Ts[0] ++ Qint ++ M).IsChain S.G.Adj :=
    isChain_bridge (hW.2.2.1 _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
  have h4ch : (Hj ++ xs[j] :: R).IsChain S.G.Adj :=
    isChain_append_adj_of hHjch hxjRch (fun _ _ => by rw [hHjl, List.head_cons]; exact hTjl_xj)
  have h34 : ([xs[j - 1], S.v, xs[0]] ++ (Hj ++ xs[j] :: R)).IsChain S.G.Adj :=
    isChain_append_adj_of (List.isChain_cons_cons.mpr ⟨hxj1_v, List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_singleton _⟩⟩)
      h4ch (fun _ _ => by
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_append_of_ne_nil hHjne, hHjh]; exact hx0_w)
  have hQ10ch : Q10.IsChain S.G.Adj := by
    have := isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hMl_xj1)
    simpa only [Q10, List.append_assoc] using this
  have hQ10len : S.P₀.length < Q10.length := by
    have hPlen : P'.length = Ts[0].length + 1 + (M.length + 1 + ((Ts[j]'hj).length + 1 + R.length)) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP'
    simp only [Q10, List.length_append, List.length_cons, List.length_nil, hHjlen]; omega
  exact S.no_long_contradiction hQ10nd hQ10ch hQ10len

/-- Helper (Formula F11): External bridge `a0 - Qint - Ts[1].head` and external `w ∉ P' ∪ Qint ∪ {v}` with
`xs[0] ~ w ~ Ts[j].head` (`2 ≤ j ≤ k`). -/
private lemma contradiction_F11 (S : BJSetup β) {P' : List β} (hP' : S.IsHam P')
    {Qint : List β} (hQnd : Qint.Nodup) (hQext : ∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v)
    (hbr : (((splitByX S.X_G P')[0]'(by have := (S.woodall hP').2.1; omega)).getLast ((S.woodall hP').2.2.1 _ (List.getElem_mem _)) ::
            (Qint ++ [((splitByX S.X_G P')[1]'(by have := (S.woodall hP').2.1; have := S.hk2; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _))])).IsChain S.G.Adj)
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ S.k)
    {w : β} (hwP : w ∉ P') (hw_not_v : w ≠ S.v) (hw_not_Qint : w ∉ Qint)
    (hx0_w : S.G.Adj ((P'.filter (fun z => decide (z ∈ S.X_G)))[0]'(by have := (S.woodall hP').1; have := S.hk2; omega)) w)
    (hw_Tjh : S.G.Adj w (((splitByX S.X_G P')[j]'(by have := (S.woodall hP').2.1; omega)).head ((S.woodall hP').2.2.1 _ (List.getElem_mem _)))) :
    False := by
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have hj : j < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  obtain ⟨_, M, R, _, hM, hR, hPsplit, _, _, hMh, _, hRh, _, hL0, _, _⟩ :=
    split_two hlen hW.2.2.1 (a := 0) (b := j - 1) (by omega) (by omega)
  have hP_eq : P' = Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R) := hPeq.trans (by simpa only [hL0 rfl] using hPsplit)
  have hPnd : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R)).Nodup := hP_eq ▸ hP'.1
  have hPch : (Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R)).IsChain S.G.Adj := hP_eq ▸ hP'.2.1
  have ⟨hT0nd, hx0Rest, hdisj0⟩ := List.nodup_append.mp hPnd
  have ⟨hx0_notRest, hRest1⟩ := List.nodup_cons.mp hx0Rest
  have ⟨hMnd, hxj1R, hdisjM⟩ := List.nodup_append.mp hRest1
  have ⟨hxj1_notR, hRnd⟩ := List.nodup_cons.mp hxj1R
  have hv_notP : S.v ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R) := hP_eq ▸ S.ham_v_not_mem hP'
  have hw_notP' : w ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R) := hP_eq ▸ hwP
  have hQext' : ∀ q ∈ Qint, q ∉ Ts[0] ++ xs[0] :: (M ++ xs[j - 1] :: R) ∧ q ≠ S.v := fun q hq => hP_eq ▸ hQext q hq
  have hxj1_ne_x0 : xs[j - 1] ≠ xs[0] := fun h => hx0_notRest (List.mem_append_right M (h.symm ▸ List.mem_cons_self))
  have hxj1_nev : xs[j - 1] ≠ S.v := fun h => hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
  have hxj1_new : xs[j - 1] ≠ w := fun h => hw_notP' (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (h ▸ List.mem_cons_self))))
  have hv_nex0 : S.v ≠ xs[0] := fun h => hv_notP (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hx0_new : xs[0] ≠ w := fun h => hw_notP' (List.mem_append_right _ (h ▸ List.mem_cons_self))
  let Q11 := (Ts[0] ++ Qint) ++ M ++ [xs[j - 1], S.v, xs[0], w] ++ R
  have h1nd : (Ts[0] ++ Qint).Nodup := List.nodup_append.mpr ⟨hT0nd, hQnd, fun a ha b hb h =>
    (hQext' b hb).1 (List.mem_append_left _ (h ▸ ha))⟩
  have h3nd : ([xs[j - 1], S.v, xs[0], w] : List β).Nodup :=
    nodup_four hxj1_nev hxj1_ne_x0 hxj1_new hv_nex0 hw_not_v.symm hx0_new
  have hQ11nd : Q11.Nodup := by
    refine list_nodup_append_four h1nd hMnd h3nd hRnd ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx1 hxM
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
    · intro x hx1 hx3
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact hdisj0 _ hx0 _ (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)) rfl
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact hv_notP (List.mem_append_left _ hx0)
          · rcases List.mem_cons.mp hx'' with rfl | hx'''
            · exact hdisj0 _ hx0 _ List.mem_cons_self rfl
            · exact hw_notP' (List.mem_append_left _ (List.mem_singleton.mp hx''' ▸ hx0))
      · rcases List.mem_cons.mp hx3 with rfl | hx'
        · exact (hQext' _ hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M List.mem_cons_self)))
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact (hQext' S.v hxQ).2 rfl
          · rcases List.mem_cons.mp hx'' with rfl | hx'''
            · exact (hQext' _ hxQ).1 (List.mem_append_right _ List.mem_cons_self)
            · exact hw_not_Qint (List.mem_singleton.mp hx''' ▸ hxQ)
    · intro x hx1 hxR
      rcases List.mem_append.mp hx1 with hx0 | hxQ
      · exact hdisj0 x hx0 x (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))) rfl
      · exact (hQext' x hxQ).1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))))
    · intro x hxM hx3
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hdisjM _ hxM _ List.mem_cons_self rfl
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hxM)))
        · rcases List.mem_cons.mp hx'' with rfl | hx'''
          · exact hx0_notRest (List.mem_append_left _ hxM)
          · exact hw_notP' (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_singleton.mp hx''' ▸ hxM))))
    · intro x hxM hxR; exact hdisjM x hxM x (List.mem_cons_of_mem _ hxR) rfl
    · intro x hx3 hxR
      rcases List.mem_cons.mp hx3 with rfl | hx'
      · exact hxj1_notR hxR
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact hv_notP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ hxR))))
        · rcases List.mem_cons.mp hx'' with rfl | hx'''
          · exact hx0_notRest (List.mem_append_right M (List.mem_cons_of_mem _ hxR))
          · exact hw_notP' (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right M (List.mem_cons_of_mem _ (List.mem_singleton.mp hx''' ▸ hxR)))))
  have hT0ch : Ts[0].IsChain S.G.Adj := isChain_of_append_l_bj hPch
  have hRest1ch : (M ++ xs[j - 1] :: R).IsChain S.G.Adj :=
    (isChain_cons_head_tail (List.append_ne_nil_of_left_ne_nil hM _) (isChain_of_append_r_bj hPch)).2
  have hMch : M.IsChain S.G.Adj := isChain_of_append_l_bj hRest1ch
  have hRch : R.IsChain S.G.Adj := (isChain_cons_head_tail hR (isChain_of_append_r_bj hRest1ch)).2
  have hMl_xj1 : S.G.Adj (M.getLast hM) xs[j - 1] := adj_across_append_bj hRest1ch hM (List.cons_ne_nil _ _)
  have hxj1_v : S.G.Adj xs[j - 1] S.v := ((S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))).symm
  have hv_x0 : S.G.Adj S.v xs[0] := (S.hv_adj _).mpr ((S.ham_xs_mem hP' _).mp (List.getElem_mem _))
  have hRh_eq : R.head hR = (Ts[j]'hj).head (hW.2.2.1 _ (List.getElem_mem hj)) := by
    simpa only [show j - 1 + 1 = j by omega] using hRh
  have h12 : (Ts[0] ++ Qint ++ M).IsChain S.G.Adj :=
    isChain_bridge (hW.2.2.1 _ (List.getElem_mem h0)) hM hT0ch hMch (by rw [hMh]; exact hbr)
  have h34 : ([xs[j - 1], S.v, xs[0], w] ++ R).IsChain S.G.Adj :=
    isChain_append_adj_of
      (List.isChain_cons_cons.mpr ⟨hxj1_v, List.isChain_cons_cons.mpr ⟨hv_x0, List.isChain_cons_cons.mpr ⟨hx0_w, List.isChain_singleton _⟩⟩⟩)
      hRch (fun _ _ => by
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hRh_eq]; exact hw_Tjh)
  have hQ11ch : Q11.IsChain S.G.Adj := by
    have := isChain_append_adj_of h12 h34 (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hM, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
      exact hMl_xj1)
    simpa only [Q11, List.append_assoc] using this
  have hQ11len : S.P₀.length < Q11.length := by
    have hPlen : P'.length = Ts[0].length + 1 + (M.length + 1 + R.length) := by rw [hP_eq]; simp; omega
    have hP0 := S.ham_len hP'
    simp only [Q11, List.length_append, List.length_cons, List.length_nil]; omega
  exact S.no_long_contradiction hQ11nd hQ11ch hQ11len

/-- **Theorem 4.7 (Final Checkmate — Formulas F8, F9, F10, F11)**: Every `BJSetup` leads to `False`. -/
private theorem contradiction (S : BJSetup β) : False := by
  obtain ⟨P', hP', hclq_all, hcoupled⟩ := S.exists_coupled_front
  have hW := S.woodall hP'
  let Ts := splitByX S.X_G P'
  let xs := P'.filter (fun z => decide (z ∈ S.X_G))
  have hxs_len : xs.length = S.k := hW.1
  have hTs_len : Ts.length = S.k + 1 := hW.2.1
  have hk2 : 2 ≤ S.k := S.hk2
  have hlen : Ts.length = xs.length + 1 := by omega
  have h0 : 0 < Ts.length := by omega
  have h1 : 1 < Ts.length := by omega
  have hPeq : P' = interleave Ts xs := (interleave_splitByX S.X_G P').symm
  have ⟨_, _, hTs_disj, _⟩ := interleave_nodup_props hlen (hPeq ▸ hP'.1)
  have ⟨_, ha0_ext, hXin_full⟩ := S.coupled_front_Xin_full hP' hcoupled
  let a0 := Ts[0].getLast (hW.2.2.1 _ (List.getElem_mem h0))
  have ha0_notX : a0 ∉ S.X_G := splitByX_disjoint_X S.X_G P' Ts[0] (List.getElem_mem h0) a0 (List.getLast_mem _)
  let GX := S.G.induce ((S.X_G : Set β)ᶜ)
  -- Step A: Build explicit bridge `Qint` (either `[]` or `[u0]`) from `a0` to some `y ∈ Ts[1]`.
  obtain ⟨u0, hu0T0, hu0X, ha0_u0⟩ := ha0_ext
  have hstepA : ∃ (Qint : List β) (y : β), y ∈ Ts[1] ∧
      Qint.Nodup ∧ (∀ q ∈ Qint, q ∉ P' ∧ q ≠ S.v) ∧
      (∀ q ∈ Qint, ∃ hq : q ∉ S.X_G, GX.Reachable ⟨a0, ha0_notX⟩ ⟨q, hq⟩) ∧
      (a0 :: (Qint ++ [y])).IsChain S.G.Adj ∧
      (∃ w, w ∉ Ts[1] ∧ w ∉ S.X_G ∧ S.G.Adj y w) := by
    by_cases hu0P : u0 ∈ P'
    · rcases (mem_interleave hlen u0).mp (hPeq ▸ hu0P) with ⟨T, hT, hu0T⟩ | hu0xs
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
        have hj1 : 1 ≤ j := by
          by_contra hlt; have : j = 0 := by omega
          subst this; exact hu0T0 hu0T
        have hj_eq1 : j = 1 := by
          by_contra hne
          exact S.coupled_no_far_bridge hP' hclq_all hcoupled (j := j) (by omega) (by omega) hu0T
            List.nodup_nil (fun _ h => (List.not_mem_nil h).elim)
            (List.isChain_cons_cons.mpr ⟨ha0_u0, List.isChain_singleton _⟩)
        subst hj_eq1
        refine ⟨[], u0, hu0T, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim,
          fun _ h => (List.not_mem_nil h).elim,
          List.isChain_cons_cons.mpr ⟨ha0_u0, List.isChain_singleton _⟩,
          a0, fun h => hTs_disj 0 h0 1 h1 (by omega) a0 (List.getLast_mem _) h, ha0_notX, ha0_u0.symm⟩
      · exact (hu0X ((S.ham_xs_mem hP' u0).mp hu0xs)).elim
    · have hu0v : u0 ≠ S.v := fun h => ha0_notX ((S.hv_adj a0).mp (h ▸ ha0_u0.symm))
      obtain ⟨j, hj, hj1, hu0_hj⟩ := S.ext_adj_segment_head hP' hu0P hu0v
      have hj_eq1 : j = 1 := by
        by_contra hne
        exact S.coupled_no_far_bridge hP' hclq_all hcoupled (j := j) (by omega) (by omega) (List.head_mem _)
          (List.nodup_singleton u0)
          (fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hu0P, hu0v⟩)
          (List.isChain_cons_cons.mpr ⟨ha0_u0, List.isChain_cons_cons.mpr ⟨hu0_hj, List.isChain_singleton _⟩⟩)
      subst hj_eq1
      refine ⟨[u0], Ts[1].head (hW.2.2.1 _ (List.getElem_mem h1)), List.head_mem _,
        List.nodup_singleton u0,
        fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hu0P, hu0v⟩,
        fun q hq => by
          rw [List.mem_singleton.mp hq]
          exact ⟨hu0X, SimpleGraph.Adj.reachable (G := GX) ha0_u0⟩,
        List.isChain_cons_cons.mpr ⟨ha0_u0, List.isChain_cons_cons.mpr ⟨hu0_hj, List.isChain_singleton _⟩⟩,
        u0, fun h => hu0P (hPeq ▸ (mem_interleave hlen u0).mpr (Or.inl ⟨Ts[1], List.getElem_mem h1, h⟩)),
        hu0X, hu0_hj.symm⟩
  obtain ⟨Qint, y, hyT1, hQnd, hQext, hQreach, hbr_y, hy_ext⟩ := hstepA
  -- Step B: Reorder `Ts[0]` so `head ~ xs[1]` and rotate at `xs[1]` to get `P1` with `Ts1[0] = Ts[1].reverse`!
  obtain ⟨z2, hz2T0, hz2a0, hz2_x1⟩ := hXin_full 1 (by omega) (by omega)
  obtain ⟨P0r, hP0r, T0', hT0'ne, hTs0r, hxs0r, hT0'set, hT0'h, _⟩ := S.reorder_front hP' hz2T0 hz2a0
  have hW0r := S.woodall hP0r
  have hTs0r_len : (splitByX S.X_G P0r).length = S.k + 1 := hW0r.2.1
  have hxs0r_len : (P0r.filter (fun q => decide (q ∈ S.X_G))).length = S.k := hW0r.1
  have h0r_h : ((splitByX S.X_G P0r)[0]'(by omega)).head (hW0r.2.2.1 _ (List.getElem_mem _)) = z2 := by
    have heq : (splitByX S.X_G P0r)[0]'(by omega) = T0' := by simp [hTs0r]
    simpa only [heq] using hT0'h
  have h0r_x1 : (P0r.filter (fun q => decide (q ∈ S.X_G)))[1]'(by omega) = xs[1]'(by omega) := by
    simp only [xs, hxs0r]
  obtain ⟨P1, hP1, hTs1eq, _⟩ := S.rotate_at_x hP0r (i := 1) (by omega)
    (by rw [h0r_h, h0r_x1]; exact hz2_x1)
  have hW1 := S.woodall hP1
  let Ts1 := splitByX S.X_G P1
  have hTs1_len : Ts1.length = S.k + 1 := hW1.2.1
  have htake2 : (splitByX S.X_G P0r).take 2 = [T0', Ts[1]] := by
    have htail : (splitByX S.X_G P').tail = Ts[1] :: Ts.drop 2 := by
      have := List.drop_eq_getElem_cons h1
      simpa only [Ts, List.drop_one] using this
    rw [hTs0r, htail]; simp only [List.take_succ_cons, List.take_zero]
  have hTs1_0 : Ts1[0]'(by omega) = Ts[1].reverse := by
    simp only [Ts1, hTs1eq, htake2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, List.getElem_cons_zero]
  have hTs1_ge2 : ∀ s (hs : s < Ts1.length), 2 ≤ s → Ts1[s] = Ts[s]'(by omega) := by
    intro s hs hs2
    have hdrop2 : (splitByX S.X_G P0r).drop 2 = Ts.drop 2 := by
      rw [hTs0r]; simp only [List.drop_succ_cons]
      change (Ts.tail).drop 1 = Ts.drop 2
      rw [← List.drop_one, List.drop_drop]
    have hlen_pre : (((splitByX S.X_G P0r).take 2).reverse.map List.reverse).length = 2 := by simp [htake2]
    simp only [Ts1, hTs1eq, List.getElem_append_right (by omega : (((splitByX S.X_G P0r).take 2).reverse.map List.reverse).length ≤ s),
      hlen_pre, hdrop2, List.getElem_drop]
    congr 1; omega
  have hclq_P1 : ∀ T ∈ Ts1, ∀ u ∈ T, ∀ w ∈ T, u ≠ w → S.G.Adj u w := by
    intro T hT u hu w hw hne
    have hT' : T ∈ ((splitByX S.X_G P0r).take 2).reverse.map List.reverse ++ (splitByX S.X_G P0r).drop 2 := by
      simpa only [Ts1, hTs1eq] using hT
    obtain ⟨T0r, hT0r, hset1⟩ := seg_sets_preserved_of_rotate (by omega) T hT'
    rw [hTs0r] at hT0r
    rcases List.mem_cons.mp hT0r with rfl | hTt
    · exact hclq_all Ts[0] (List.getElem_mem h0) u (List.mem_toFinset.mp (hT0'set ▸ hset1 ▸ List.mem_toFinset.mpr hu))
        w (List.mem_toFinset.mp (hT0'set ▸ hset1 ▸ List.mem_toFinset.mpr hw)) hne
    · exact hclq_all T0r (List.mem_of_mem_tail hTt) u (List.mem_toFinset.mp (hset1 ▸ List.mem_toFinset.mpr hu))
        w (List.mem_toFinset.mp (hset1 ▸ List.mem_toFinset.mpr hw)) hne
  have hP1_coupled : ∃ u ∈ Ts1[0]'(by omega), ∃ w : β, w ∉ Ts1[0]'(by omega) ∧ w ∉ S.X_G ∧ S.G.Adj u w := by
    obtain ⟨w, hwT1, hwX, hyw⟩ := hy_ext
    exact ⟨y, by rw [hTs1_0, List.mem_reverse]; exact hyT1, w, by rw [hTs1_0, List.mem_reverse]; exact hwT1, hwX, hyw⟩
  have hy_eq_T1h : y = Ts[1].head (hW.2.2.1 _ (List.getElem_mem h1)) := by
    obtain ⟨w, hwT1, hwX, hyw⟩ := hy_ext
    by_contra hne
    have hTs1_0_last : (Ts1[0]'(by omega)).getLast (hW1.2.2.1 _ (List.getElem_mem _)) =
        Ts[1].head (hW.2.2.1 _ (List.getElem_mem h1)) := by
      simp only [hTs1_0, List.getLast_reverse]
    rcases S.front_interior_isolated hP1 (by rw [hTs1_0, List.mem_reverse]; exact hyT1)
      (by rw [hTs1_0_last]; exact hne) w hyw with h1' | h2'
    · rw [hTs1_0, List.mem_reverse] at h1'; exact hwT1 h1'
    · exact hwX h2'
  have hbr : (a0 :: (Qint ++ [Ts[1].head (hW.2.2.1 _ (List.getElem_mem h1))])).IsChain S.G.Adj :=
    hy_eq_T1h ▸ hbr_y
  -- Step C: Isolation of `K01` from `⋃_{s≥2} Ts[s]` in `G - X_G`!
  have hno_cross_chain : ∀ n : ℕ, ∀ (W : List β) (hWne : W ≠ []), W.length = n → W.Nodup → W.IsChain S.G.Adj →
      (∀ q ∈ W, q ∉ S.X_G) →
      (W.head hWne ∈ Ts[0] ∨ W.head hWne ∈ Ts[1]) →
      (∃ (s : ℕ) (hs : s < Ts.length), 2 ≤ s ∧ W.getLast hWne ∈ Ts[s]) → False := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hWne hWlen hWnd hWch hWnotX hWh ⟨s, hs, hs2, hWl⟩
      have hne_hl : W.head hWne ≠ W.getLast hWne := by
        intro heq; rcases hWh with h0' | h1'
        · exact hTs_disj 0 h0 s hs (by omega) _ h0' (heq ▸ hWl)
        · exact hTs_disj 1 h1 s hs (by omega) _ h1' (heq ▸ hWl)
      rcases List.exists_cons_of_ne_nil hWne with ⟨z, t, hW_cons⟩
      have htne : t ≠ [] := by
        intro h0'; subst h0'; exact hne_hl (by simp [hW_cons])
      let b := t.getLast htne
      let Q := t.dropLast
      have ht_eq : t = Q ++ [b] := (List.dropLast_append_getLast htne).symm
      have hW_eq : W = z :: (Q ++ [b]) := by rw [hW_cons, ht_eq]
      have hz_in : z ∈ Ts[0] ∨ z ∈ Ts[1] := by simpa [hW_cons] using hWh
      have hb_in : b ∈ Ts[s] := by simpa [hW_cons, List.getLast_cons htne] using hWl
      by_cases hQ_01 : ∃ q ∈ Q, q ∈ Ts[0] ∨ q ∈ Ts[1]
      · obtain ⟨q, hqQ, hq01⟩ := hQ_01
        obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
        let W' := q :: (Q2 ++ [b])
        have hW_eq' : W = (z :: Q1) ++ W' := by simp [hW_eq, hQeq, W']
        have hW'len : W'.length < n := by rw [← hWlen, hW_eq']; simp
        exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
          (List.nodup_append.mp (hW_eq' ▸ hWnd)).2.1
          (isChain_of_append_r_bj (hW_eq' ▸ hWch))
          (fun u hu => hWnotX u (hW_eq' ▸ List.mem_append_right _ hu))
          hq01 ⟨s, hs, hs2, by simp [W', hb_in]⟩
      · by_cases hQ_ge2 : ∃ q ∈ Q, ∃ (s' : ℕ) (hs' : s' < Ts.length), 2 ≤ s' ∧ q ∈ Ts[s']
        · obtain ⟨q, hqQ, s', hs', hs'2, hqs'⟩ := hQ_ge2
          obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hqQ
          let W' := z :: (Q1 ++ [q])
          have hW_eq' : W = W' ++ (Q2 ++ [b]) := by simp [hW_eq, hQeq, W']
          have hW'len : W'.length < n := by rw [← hWlen, hW_eq']; simp
          exact ih W'.length hW'len W' (List.cons_ne_nil _ _) rfl
            (List.nodup_append.mp (hW_eq' ▸ hWnd)).1
            (isChain_of_append_l_bj (hW_eq' ▸ hWch))
            (fun u hu => hWnotX u (hW_eq' ▸ List.mem_append_left _ hu))
            hz_in ⟨s', hs', hs'2, by simp [W', hqs']⟩
        · push Not at hQ_01 hQ_ge2
          have hQext_W : ∀ q ∈ Q, q ∉ P' ∧ q ≠ S.v := fun q hq => by
            have hq_notX : q ∉ S.X_G := hWnotX q (hW_eq ▸ List.mem_cons_of_mem z (List.mem_append_left _ hq))
            refine ⟨fun hqP => ?_, fun hqv => ?_⟩
            · rcases (mem_interleave hlen q).mp (hPeq ▸ hqP) with ⟨T, hT, hqT⟩ | hqxs
              · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hT
                by_cases hr0 : r = 0
                · subst hr0; exact (hQ_01 q hq).1 hqT
                · by_cases hr1 : r = 1
                  · subst hr1; exact (hQ_01 q hq).2 hqT
                  · exact hQ_ge2 q hq r hr (by omega) hqT
              · exact hq_notX ((S.ham_xs_mem hP' q).mp hqxs)
            · obtain ⟨Q1, Q2, hQeq⟩ := List.append_of_mem hq
              have hW_eq' : W = (z :: Q1) ++ S.v :: (Q2 ++ [b]) := by simp [hW_eq, hQeq, hqv]
              have hadj_v := adj_across_append_bj (hW_eq' ▸ hWch) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              have hprev_mem : (z :: Q1).getLast (List.cons_ne_nil _ _) ∈ W :=
                hW_eq' ▸ List.mem_append_left _ (List.getLast_mem _)
              exact hWnotX _ hprev_mem ((S.hv_adj _).mp hadj_v.symm)
          have hQ_nd : Q.Nodup := (List.nodup_append.mp (List.nodup_cons.mp (hW_eq ▸ hWnd)).2).1
          have hnext_not01 : ∃ w, S.G.Adj z w ∧ w ∉ Ts[0] ∧ w ∉ Ts[1] ∧ w ∉ S.X_G := by
            have hQb_ne : Q ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            have hw_adj : S.G.Adj z ((Q ++ [b]).head hQb_ne) :=
              (isChain_cons_head_tail hQb_ne (hW_eq ▸ hWch)).1
            by_cases hQnil : Q = []
            · refine ⟨b, by simpa [hQnil] using hw_adj,
                fun h => hTs_disj 0 h0 s hs (by omega) b h hb_in,
                fun h => hTs_disj 1 h1 s hs (by omega) b h hb_in,
                hWnotX b (hW_eq ▸ List.mem_cons_of_mem z (List.mem_append_right Q (List.mem_singleton_self b)))⟩
            · rcases List.exists_cons_of_ne_nil hQnil with ⟨q0, qs, hQ'⟩
              have hq0Q : q0 ∈ Q := hQ' ▸ List.mem_cons_self
              refine ⟨q0, by simpa [hQ'] using hw_adj, (hQ_01 q0 hq0Q).1, (hQ_01 q0 hq0Q).2,
                hWnotX q0 (hW_eq ▸ List.mem_cons_of_mem z (List.mem_append_left _ hq0Q))⟩
          obtain ⟨wnext, hzw_n, hwn0, hwn1, hwnX⟩ := hnext_not01
          rcases hz_in with hz0 | hz1
          · have hza0 : z = a0 := by
              by_contra hne
              rcases S.front_interior_isolated hP' hz0 hne wnext hzw_n with h | h
              · exact hwn0 h
              · exact hwnX h
            exact S.coupled_no_far_bridge hP' hclq_all hcoupled hs2 (by omega) hb_in hQ_nd hQext_W
              (by change (a0 :: (Q ++ [b])).IsChain S.G.Adj; rw [← hza0]; exact hW_eq ▸ hWch)
          · have hTs1_0_last : (Ts1[0]'(by omega)).getLast (hW1.2.2.1 _ (List.getElem_mem _)) =
                Ts[1].head (hW.2.2.1 _ (List.getElem_mem h1)) := by simp only [hTs1_0, List.getLast_reverse]
            have hz_T1h : z = (Ts1[0]'(by omega)).getLast (hW1.2.2.1 _ (List.getElem_mem _)) := by
              by_contra hne
              rcases S.front_interior_isolated hP1 (by rw [hTs1_0, List.mem_reverse]; exact hz1) hne wnext hzw_n with h | h
              · rw [hTs1_0, List.mem_reverse] at h; exact hwn1 h
              · exact hwnX h
            have hQext_P1 : ∀ q ∈ Q, q ∉ P1 ∧ q ≠ S.v := fun q hq =>
              ⟨fun hm => (hQext_W q hq).1 ((S.ham_mem_iff hP' q).mpr ((S.ham_mem_iff hP1 q).mp hm)), (hQext_W q hq).2⟩
            exact S.coupled_no_far_bridge hP1 hclq_P1 hP1_coupled hs2 (by omega)
              (by rw [hTs1_ge2 s (by omega) hs2]; exact hb_in) hQ_nd hQext_P1 (hz_T1h ▸ hW_eq ▸ hWch)
  have hno_reach_ge2 : ∀ s (hs : s < Ts.length), 2 ≤ s → ∀ b ∈ Ts[s], ∀ hbX : b ∉ S.X_G,
      ¬GX.Reachable ⟨a0, ha0_notX⟩ ⟨b, hbX⟩ := by
    intro s hs hs2 b hb hbX hreach
    obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach
    exact hno_cross_chain W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq)
      (Or.inl (hWh ▸ List.getLast_mem _)) ⟨s, hs, hs2, hWl ▸ hb⟩
  -- Step D: Final Checkmate! By Lemma 4.2, `xs[0]` sees `w` in the component `K'` of `Ts[k].head`!
  have hTk_h_notX : (Ts[S.k]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) ∉ S.X_G :=
    splitByX_disjoint_X S.X_G P' (Ts[S.k]'(by omega)) (List.getElem_mem _) _ (List.head_mem _)
  have hx0_X : xs[0]'(by omega) ∈ S.X_G := (S.ham_xs_mem hP' _).mp (List.getElem_mem _)
  obtain ⟨w, hwX, hreach_Tk_w, hx0_w⟩ := S.x_sees_every_comp hx0_X hTk_h_notX
  have hw_not_v : w ≠ S.v := by
    intro h; subst h
    obtain ⟨W, hWne, _, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach_Tk_w.symm
    rcases List.exists_cons_of_ne_nil hWne with ⟨a, t, hW'⟩
    have ha : a = S.v := by simpa [hW'] using hWh
    rcases t with _ | ⟨b, r⟩
    · have heq : S.v = (Ts[S.k]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) :=
        ha.symm.trans (by simpa [hW'] using hWl)
      have hhm : (Ts[S.k]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)) ∈ Ts[S.k]'(by omega) := List.head_mem _
      exact S.ham_v_not_mem hP' (hPeq ▸ (mem_interleave hlen S.v).mpr (Or.inl ⟨Ts[S.k]'(by omega), List.getElem_mem _, heq.symm ▸ hhm⟩))
    · have hch' : (a :: b :: r).IsChain S.G.Adj := hW' ▸ hWch
      have hvb : S.G.Adj S.v b := ha ▸ (List.isChain_cons_cons.mp hch').1
      have hbnotX : b ∉ S.X_G := by simpa using hWsub b (hW' ▸ List.mem_cons_of_mem a List.mem_cons_self)
      exact hbnotX ((S.hv_adj b).mp hvb)
  have hw_not_Qint : w ∉ Qint := fun hwQ => by
    obtain ⟨hwX', hreach_a0_w⟩ := hQreach w hwQ
    have heq : (⟨w, hwX'⟩ : ↥((S.X_G : Set β)ᶜ)) = ⟨w, hwX⟩ := rfl
    exact hno_reach_ge2 S.k (by omega) S.hk2 _ (List.head_mem _) hTk_h_notX ((heq ▸ hreach_a0_w).trans hreach_Tk_w.symm)
  by_cases hwP : w ∈ P'
  · have hw_Ts : ∃ (j : ℕ) (hj : j < Ts.length), 2 ≤ j ∧ w ∈ Ts[j] := by
      rcases (mem_interleave hlen w).mp (hPeq ▸ hwP) with ⟨T, hT, hwT⟩ | hwxs
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
        by_cases hj2 : 2 ≤ j
        · exact ⟨j, hj, hj2, hwT⟩
        · obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach_Tk_w.symm
          have hWhead : W.head hWne ∈ Ts[0] ∨ W.head hWne ∈ Ts[1] := by
            by_cases hj0 : j = 0
            · subst hj0; exact Or.inl (hWh ▸ hwT)
            · have hj1' : j = 1 := by omega
              subst hj1'; exact Or.inr (hWh ▸ hwT)
          have hWlast : W.getLast hWne ∈ Ts[S.k]'(by omega) := by
            rw [hWl]; exact List.head_mem _
          exact (hno_cross_chain W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq)
            hWhead ⟨S.k, by omega, S.hk2, hWlast⟩).elim
      · exact (hwX ((S.ham_xs_mem hP' w).mp hwxs)).elim
    obtain ⟨j, hj, hj2, hwTj⟩ := hw_Ts
    by_cases hjk : j = S.k
    · subst hjk; exact S.contradiction_F8 hP' hclq_all hQnd hQext hbr hwTj hx0_w
    · have hjlt : j < S.k := by omega
      by_cases hwlast : w = Ts[j].getLast (hW.2.2.1 _ (List.getElem_mem hj))
      · exact S.contradiction_F9 hP' hQnd hQext hbr hj2 hjlt (hwlast ▸ hx0_w)
      · exact S.contradiction_F10 hP' hclq_all hQnd hQext hbr hj2 hjlt hwTj hwlast hx0_w
  · obtain ⟨j, hj, hj1, hw_Tjh⟩ := S.ext_adj_segment_head hP' hwP hw_not_v
    have hj2 : 2 ≤ j := by
      by_contra hlt; have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      have hT1h_notX : Ts[1].head (hW.2.2.1 _ (List.getElem_mem hj)) ∉ S.X_G :=
        splitByX_disjoint_X S.X_G P' Ts[1] (List.getElem_mem hj) _ (List.head_mem _)
      have hreach_T1_Tk : GX.Reachable ⟨Ts[1].head (hW.2.2.1 _ (List.getElem_mem hj)), hT1h_notX⟩
          ⟨(Ts[S.k]'(by omega)).head (hW.2.2.1 _ (List.getElem_mem _)), hTk_h_notX⟩ :=
        (SimpleGraph.Adj.reachable (show GX.Adj ⟨Ts[1].head (hW.2.2.1 _ (List.getElem_mem hj)), hT1h_notX⟩
          ⟨w, hwX⟩ from hw_Tjh.symm)).trans hreach_Tk_w.symm
      obtain ⟨W, hWne, hWnd, hWch, hWh, hWl, hWsub⟩ := exists_nodup_chain_in_set_bj hreach_T1_Tk
      have hWh1 : W.head hWne ∈ Ts[1] := by
        rw [hWh]; exact List.head_mem _
      have hWlk : W.getLast hWne ∈ Ts[S.k]'(by omega) := by
        rw [hWl]; exact List.head_mem _
      exact hno_cross_chain W.length W hWne rfl hWnd hWch (fun q hq => by simpa using hWsub q hq)
        (Or.inr hWh1) ⟨S.k, by omega, S.hk2, hWlk⟩
    exact S.contradiction_F11 hP' hQnd hQext hbr hj2 (by omega) hwP hw_not_v hw_not_Qint hx0_w hw_Tjh

end BJSetup

/-! ### Section 5: Headline Theorems — Universal-Vertex Bigalke–Jung & General-κ Corollaries -/

/-- **Universal-Vertex Bigalke–Jung Theorem (Target B)**:
Every `1`-tough finite simple graph `H` with `3 ≤ κ(H)`, `α(H) ≤ κ(H) + 1`, and a universal vertex
`w₀` is Hamiltonian. -/
theorem bigalke_jung_universal_hamiltonian
    {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    (hκ : 3 ≤ vertexConnectivity H)
    (htough : ∀ S : Finset α, S.Nonempty →
      Nat.card (H.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card)
    (hα : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity H + 1)
    (huniv : ∃ w₀ : α, ∀ u : α, u ≠ w₀ → H.Adj w₀ u) :
    H.IsHamiltonian := by
  by_contra hnotHam
  obtain ⟨w₀, hw₀⟩ := huniv
  obtain ⟨V_G, G, v, X_G, P₀, k, hk2, hXG_card, hv_adj, hv_notP₀, hP₀_nd, hP₀_ch, hP₀_len2,
      hXG_sub, hnoLong, hαG, hscat_conn, hwoodall⟩ :=
    exists_reduced_linear_setup H hκ htough hα hw₀ hnotHam
  exact ({
    G := G, v := v, X_G := X_G, P₀ := P₀, k := k,
    hk2 := hk2, hXG_card := hXG_card, hv_adj := hv_adj, hv_notP₀ := hv_notP₀,
    hP₀_nd := hP₀_nd, hP₀_ch := hP₀_ch, hP₀_len2 := hP₀_len2, hXG_sub := hXG_sub,
    hnoLong := hnoLong, hα := hαG, hscat_conn := hscat_conn, hwoodall := hwoodall
  } : BJSetup ↥(V_G : Set α)).contradiction

/-- **Corollary 1 (Traceability under Scattering `≤ 1` and `α ≤ κ + 2`)**:
Every `2`-connected finite simple graph `G` with scattering number `≤ 1` (`c(G - S) ≤ |S| + 1` for
all `S`) and `α(G) ≤ κ(G) + 2` has a Hamiltonian path. -/
theorem traceable_of_scattering_le_one_alpha_le_kappa_add_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hκ : 2 ≤ vertexConnectivity G)
    (hsc : ∀ S : Finset α,
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 2) :
    HasHamiltonianPath G := by
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) hκ
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let H := joinK1 G
  have hκH : vertexConnectivity H = vertexConnectivity G + 1 := joinK1_vertexConnectivity G
  have htoughH : ∀ T : Finset (Option α), T.Nonempty →
      Nat.card (H.induce ((T : Set (Option α))ᶜ)).ConnectedComponent ≤ T.card := by
    intro T hTne
    by_cases hnone : none ∈ T
    · let S : Finset α := Finset.univ.filter (fun v => some v ∈ T)
      have hS : ∀ v : α, v ∈ S ↔ some v ∈ T := fun v => by simp [S]
      have hT_eq : T = insert none (S.image some) := by
        ext x; cases x <;> simp [S, hnone]
      have hT_card : T.card = S.card + 1 := by
        rw [hT_eq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective S (Option.some_injective α)]
      let iso : (H.induce ((T : Set (Option α))ᶜ)) ≃g (G.induce ((S : Set α)ᶜ)) := {
        toFun := fun x => match hx : x.1 with
          | none => (x.2 (hx ▸ hnone)).elim
          | some v => ⟨v, fun hv => x.2 (hx ▸ (hS v).mp hv)⟩
        invFun := fun y => ⟨some y.1, fun hy => y.2 ((hS y.1).mpr hy)⟩
        left_inv := fun x => by
          rcases x with ⟨v | v, hv⟩
          · exact (hv hnone).elim
          · rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨x | x, hx⟩
          · exact (hx hnone).elim
          · rcases y with ⟨y | y, hy⟩
            · exact (hy hnone).elim
            · exact Iff.rfl
      }
      rw [Nat.card_congr iso.connectedComponentEquiv, hT_card]
      exact hsc S
    · have hconn : (H.induce ((T : Set (Option α))ᶜ)).Connected := by
        have : Nonempty ↥((T : Set (Option α))ᶜ) := ⟨⟨none, hnone⟩⟩
        refine ⟨fun x y => ?_⟩
        have hr : ∀ z : ↥((T : Set (Option α))ᶜ), (H.induce ((T : Set (Option α))ᶜ)).Reachable ⟨none, hnone⟩ z := by
          rintro ⟨z | z, _⟩
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (joinK1_adj_none_some G z)
        exact (hr x).symm.trans (hr y)
      have hsub : Subsingleton (H.induce ((T : Set (Option α))ᶜ)).ConnectedComponent :=
        ⟨fun c₁ c₂ => by
          rcases Quot.exists_rep c₁ with ⟨x, rfl⟩
          rcases Quot.exists_rep c₂ with ⟨y, rfl⟩
          exact ConnectedComponent.eq.mpr (hconn x y)⟩
      have h1 : Nat.card (H.induce ((T : Set (Option α))ᶜ)).ConnectedComponent ≤ 1 := by
        simpa using Nat.card_le_card_of_injective
          (fun (_ : (H.induce ((T : Set (Option α))ᶜ)).ConnectedComponent) => ())
          (fun a b _ => Subsingleton.elim a b)
      have hT1 : 1 ≤ T.card := Finset.Nonempty.card_pos hTne
      omega
  have hαH : ∀ J : Finset (Option α), H.IsIndepSet (J : Set (Option α)) → J.card ≤ vertexConnectivity H + 1 := by
    intro J hJind
    by_cases hJ2 : 2 ≤ J.card
    · obtain ⟨_, I, hIcard, hIind⟩ := joinK1_indepSet_proj hJind hJ2
      have := hα I hIind; omega
    · omega
  have huniv : ∃ w₀ : Option α, ∀ u : Option α, u ≠ w₀ → H.Adj w₀ u :=
    ⟨none, fun u hu => by cases u with | none => exact (hu rfl).elim | some v => exact joinK1_adj_none_some G v⟩
  exact (joinK1_isHamiltonian_iff_hasHamiltonianPath G).mp
    (bigalke_jung_universal_hamiltonian H (by omega) htoughH hαH huniv)

/-- **Corollary 2 (WOWII #199 for ALL `κ(G) ≥ 2` when `α(G) ≤ κ(G) + 2`)**:
Every `2`-connected finite simple graph `G` satisfying `largestInducedTreeSize G - 2 ≤ κ(G)`
and `α(G) ≤ κ(G) + 2` has a Hamiltonian path! -/
theorem wow199_traceable_of_alpha_le_kappa_add_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hκ : 2 ≤ vertexConnectivity G)
    (htree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 2) :
    HasHamiltonianPath G := by
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) hκ
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  exact traceable_of_scattering_le_one_alpha_le_kappa_add_two G hκ
    (fun S => (universal_toughness G hconn htree S).1) hα

end WOW199

