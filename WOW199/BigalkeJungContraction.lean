/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.WoodallHopping
public import WOW199.K3FanCover

/-!
# Universal-Vertex Bigalke–Jung: Clique Contraction & Linear Woodall Setup

Implements Modules 0–2 of the Universal-Vertex Bigalke–Jung proof:

1. **List / Segment Infrastructure (`splitByX`, `interleave`, `rotate_cycle_at_mem`, clique chains)**
   for clean algebraic manipulation of linear path decompositions `P = T₀ ++ [x₁] ++ T₁ ++ ... ++ Tₖ`.
2. **Clique Contraction (`H* = H / R`)**: Given a non-Hamiltonian `1`-tough graph `H` with
   `3 ≤ κ(H)`, `α(H) ≤ κ(H) + 1`, and a universal vertex `w₀`, chooses a lexicographically extremal
   cycle `C`, proves the smallest component `R` of `H - V(C)` is a clique with `|N_C(R)| = κ(H)`
   and `w₀ ∈ N_C(R)`, and contracts `R` to a single isolated vertex `r₀`.
3. **Linear Path Reduction (`G* = H* - {w₀}`) & Woodall Black-Box**: Packages the contracted
   graph minus `w₀` together with away-from-`v` scattering/`k`-connectivity and the full
   `woodall_hopping_lemma` package for EVERY Hamiltonian path `P'` of `G*[V₀]`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Cycle Rotation, Segment Splitting (`splitByX` / `interleave`), & Clique Chains -/

/-- Rotate a simple cycle `C` so that a given member `u ∈ C` becomes the head. -/
lemma rotate_cycle_at_mem {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {C : List α} (hC : IsSimpleCycle G C) {u : α} (hu : u ∈ C) :
    ∃ M : List α,
      IsSimpleCycle G (u :: M) ∧
      (∀ z, z ∈ u :: M ↔ z ∈ C) ∧
      (u :: M).length = C.length := by
  obtain ⟨L₁, L₂, hCeq⟩ := List.append_of_mem hu
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  have hCch : C.IsChain G.Adj := hC.2.2.1
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCcl : G.Adj (C.getLast hCne) (C.head hCne) := hC.2.2.2 hCne
  let M : List α := L₂ ++ L₁
  have hlen : (u :: M).length = C.length := by
    rw [hCeq]; simp only [M, List.length_cons, List.length_append]; omega
  have hmem : ∀ z, z ∈ u :: M ↔ z ∈ C := fun z => by
    rw [hCeq]; simp only [M, List.mem_cons, List.mem_append]; tauto
  have hnd : (u :: M).Nodup := by
    rw [hCeq] at hCnd
    have ⟨hL1nd, huL2nd, hdisj⟩ := List.nodup_append.mp hCnd
    have ⟨hu_notL2, hL2nd⟩ := List.nodup_cons.mp huL2nd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨hL2nd, hL1nd, fun a ha b hb hab => ?_⟩⟩
    · rcases List.mem_append.mp hm with h2 | h1
      · exact hu_notL2 h2
      · exact hdisj u h1 u List.mem_cons_self rfl
    · subst hab; exact hdisj a hb a (List.mem_cons_of_mem u ha) rfl
  have hL1ch : L₁.IsChain G.Adj := by
    rw [hCeq] at hCch
    clear hCeq hCnd hCne hCcl hlen hmem hnd
    induction L₁ with
    | nil => exact List.isChain_nil
    | cons a t ih =>
      cases t with
      | nil => exact List.isChain_singleton a
      | cons b s =>
        rw [List.cons_append, List.cons_append] at hCch
        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hCch).1, ih (List.isChain_cons_cons.mp hCch).2⟩
  have huL2ch : (u :: L₂).IsChain G.Adj := by
    rw [hCeq] at hCch
    clear hCeq hCnd hCne hCcl hlen hmem hnd hL1ch
    induction L₁ with
    | nil => simpa using hCch
    | cons a t ih =>
      rw [List.cons_append] at hCch
      have hne : t ++ u :: L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      cases h' : t ++ u :: L₂ with
      | nil => exact (hne h').elim
      | cons b s =>
        rw [h'] at hCch; have hr := (List.isChain_cons_cons.mp hCch).2; rw [← h'] at hr; exact ih hr
  have hch : (u :: M).IsChain G.Adj := by
    have heq : u :: M = (u :: L₂) ++ L₁ := rfl
    rw [heq]
    refine isChain_append_adj_of huL2ch hL1ch ?_
    intro h1 h2
    have hlast : C.getLast hCne = (u :: L₂).getLast h1 := by
      have : C = L₁ ++ (u :: L₂) := hCeq
      simp only [this, List.getLast_append_of_ne_nil _ h1]
    have hhead : C.head hCne = L₁.head h2 := by
      have : C = L₁ ++ (u :: L₂) := hCeq
      simp only [this, List.head_append_of_ne_nil h2]
    rw [← hlast, ← hhead]; exact hCcl
  have hcl : ∀ h : u :: M ≠ [], G.Adj ((u :: M).getLast h) ((u :: M).head h) := by
    intro _
    cases hL1 : L₁ with
    | nil =>
      have hCeq' : C = u :: L₂ := by simpa [hL1] using hCeq
      have hMeq : u :: M = C := by simp [M, hL1, hCeq']
      simp only [hMeq]; exact hCcl
    | cons a t =>
      have hL1ne : L₁ ≠ [] := by simp [hL1]
      have hMlast : (u :: M).getLast (List.cons_ne_nil _ _) = L₁.getLast hL1ne := by
        have heq : u :: M = (u :: L₂) ++ L₁ := rfl
        simp only [heq, List.getLast_append_of_ne_nil _ hL1ne]
      rw [hMlast, List.head_cons]
      have haux : ∀ (K : List α) (hK : K ≠ []), (K ++ u :: L₂).IsChain G.Adj → G.Adj (K.getLast hK) u := by
        intro K
        induction K with
        | nil => intro hK _; exact (hK rfl).elim
        | cons x s ih =>
          intro _ hKch
          cases s with
          | nil => simpa using (List.isChain_cons_cons.mp hKch).1
          | cons y r =>
            rw [List.cons_append, List.cons_append] at hKch
            rw [List.getLast_cons (List.cons_ne_nil _ _)]
            exact ih (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hKch).2
      exact haux L₁ hL1ne (hCeq ▸ hCch)
  exact ⟨M, ⟨by omega, hnd, hch, hcl⟩, hmem, hlen⟩

/-- Split a list `P` at all elements belonging to `X : Finset α`, producing the `|P ∩ X| + 1`
segments between consecutive elements of `X`. -/
def splitByX {α : Type*} [DecidableEq α] (X : Finset α) : List α → List (List α)
  | [] => [[]]
  | a :: t =>
    if a ∈ X then [] :: splitByX X t
    else match splitByX X t with
      | [] => [[a]]
      | s :: ss => (a :: s) :: ss

/-- Interleave `k + 1` segments `Ts` with `k` separator vertices `xs`. -/
def interleave {α : Type*} : List (List α) → List α → List α
  | [T], [] => T
  | T :: Ts, x :: xs => T ++ x :: interleave Ts xs
  | _, _ => []

lemma splitByX_ne_nil {α : Type*} [DecidableEq α] (X : Finset α) (P : List α) :
    splitByX X P ≠ [] := by
  induction P with
  | nil => simp [splitByX]
  | cons a t _ =>
    simp only [splitByX]
    split_ifs
    · exact List.cons_ne_nil _ _
    · cases splitByX X t with
      | nil => exact List.cons_ne_nil _ _
      | cons _ _ => exact List.cons_ne_nil _ _

lemma splitByX_length {α : Type*} [DecidableEq α] (X : Finset α) (P : List α) :
    (splitByX X P).length = (P.filter (fun u => decide (u ∈ X))).length + 1 := by
  induction P with
  | nil => simp [splitByX]
  | cons a t ih =>
    by_cases ha : a ∈ X
    · simp [splitByX, ha, ih]
    · simp only [splitByX, ha, ↓reduceIte, List.filter_cons, decide_eq_true_eq]
      cases hst : splitByX X t with
      | nil => exact (splitByX_ne_nil X t hst).elim
      | cons s ss => simp [hst] at ih; simp [ih]

lemma interleave_splitByX {α : Type*} [DecidableEq α] (X : Finset α) (P : List α) :
    interleave (splitByX X P) (P.filter (fun u => decide (u ∈ X))) = P := by
  induction P with
  | nil => simp [splitByX, interleave]
  | cons a t ih =>
    by_cases ha : a ∈ X
    · simp only [splitByX, ha, ↓reduceIte, List.filter_cons, decide_eq_true_eq, interleave, List.nil_append]
      congr 1
    · simp only [splitByX, ha, ↓reduceIte, List.filter_cons, decide_eq_true_eq]
      cases hst : splitByX X t with
      | nil => exact (splitByX_ne_nil X t hst).elim
      | cons s ss =>
        rw [hst] at ih
        cases hft : t.filter (fun u => decide (u ∈ X)) with
        | nil =>
          rw [hft] at ih
          have hlen := splitByX_length X t; rw [hst, hft] at hlen
          cases ss with
          | nil => simp only [interleave] at ih ⊢; rw [ih]
          | cons _ _ => simp at hlen
        | cons x xs =>
          rw [hft] at ih
          simp only [interleave, List.cons_append] at ih ⊢
          rw [ih]

lemma splitByX_disjoint_X {α : Type*} [DecidableEq α] (X : Finset α) (P : List α) :
    ∀ T ∈ splitByX X P, ∀ u ∈ T, u ∉ X := by
  induction P with
  | nil => intro T hT u hu; simp [splitByX] at hT; subst hT; exact (List.not_mem_nil hu).elim
  | cons a t ih =>
    by_cases ha : a ∈ X
    · intro T hT u hu
      simp only [splitByX, ha, ↓reduceIte, List.mem_cons] at hT
      rcases hT with rfl | hT'
      · exact (List.not_mem_nil hu).elim
      · exact ih T hT' u hu
    · intro T hT u hu
      simp only [splitByX, ha, ↓reduceIte] at hT
      cases hst : splitByX X t with
      | nil => exact (splitByX_ne_nil X t hst).elim
      | cons s ss =>
        rw [hst] at hT ih
        rcases List.mem_cons.mp hT with rfl | hT'
        · rcases List.mem_cons.mp hu with rfl | hus
          · exact ha
          · exact ih s List.mem_cons_self u hus
        · exact ih T (List.mem_cons_of_mem s hT') u hu

lemma interleave_concat {α : Type*} {As Bs : List (List α)} {as bs : List α} (x : α)
    (hA : As.length = as.length + 1) :
    interleave As as ++ x :: interleave Bs bs = interleave (As ++ Bs) (as ++ x :: bs) := by
  induction As generalizing as with
  | nil => simp at hA
  | cons A At ih =>
    cases as with
    | nil =>
      cases At with
      | nil => simp [interleave]
      | cons _ _ => simp at hA
    | cons a at' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hA
      simp only [interleave, List.cons_append, List.append_assoc]
      congr 1; congr 1
      exact ih hA

lemma interleave_reverse {α : Type*} {Ts : List (List α)} {xs : List α}
    (hlen : Ts.length = xs.length + 1) :
    (interleave Ts xs).reverse = interleave (Ts.reverse.map List.reverse) xs.reverse := by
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
      simp only [interleave, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.map_append, List.map_cons, List.map_nil]
      rw [ih hlen]
      have hlen' : (Tt.reverse.map List.reverse).length = xt.reverse.length + 1 := by simp [hlen]
      have hc := interleave_concat (As := Tt.reverse.map List.reverse) (Bs := [T.reverse])
        (as := xt.reverse) (bs := []) x hlen'
      simpa [interleave] using hc

lemma interleave_split_at {α : Type*} {Ts : List (List α)} {xs : List α}
    (hlen : Ts.length = xs.length + 1) {j : ℕ} (hj : j < xs.length) :
    interleave Ts xs =
      interleave (Ts.take (j + 1)) (xs.take j) ++ xs[j] :: interleave (Ts.drop (j + 1)) (xs.drop (j + 1)) := by
  have htake : (Ts.take (j + 1)).length = (xs.take j).length + 1 := by simp; omega
  have h1 := interleave_concat (As := Ts.take (j + 1)) (Bs := Ts.drop (j + 1))
    (as := xs.take j) (bs := xs.drop (j + 1)) xs[j] htake
  rw [h1, List.take_append_drop]
  have hxs : xs.take j ++ xs[j] :: xs.drop (j + 1) = xs := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  rw [hxs]

lemma splitByX_interleave {α : Type*} [DecidableEq α] (X : Finset α)
    {Ts : List (List α)} {xs : List α} (hlen : Ts.length = xs.length + 1)
    (hxs : ∀ x ∈ xs, x ∈ X) (hTs : ∀ T ∈ Ts, ∀ u ∈ T, u ∉ X) :
    splitByX X (interleave Ts xs) = Ts ∧
    (interleave Ts xs).filter (fun u => decide (u ∈ X)) = xs := by
  have hpre : ∀ (T L : List α), (∀ u ∈ T, u ∉ X) →
      (match splitByX X L with
        | [] => [T]
        | s :: ss => (T ++ s) :: ss) = splitByX X (T ++ L) ∧
      (T ++ L).filter (fun u => decide (u ∈ X)) = L.filter (fun u => decide (u ∈ X)) := by
    intro T L hT
    induction T with
    | nil =>
      cases hL : splitByX X L with
      | nil => exact (splitByX_ne_nil X L hL).elim
      | cons s ss => simp [hL]
    | cons a t ih =>
      have ha : a ∉ X := hT a List.mem_cons_self
      have ⟨ih1, ih2⟩ := ih (fun u hu => hT u (List.mem_cons_of_mem a hu))
      constructor
      · simp only [List.cons_append, splitByX, ha, ↓reduceIte]
        rw [← ih1]
        cases hL : splitByX X L with
        | nil => exact (splitByX_ne_nil X L hL).elim
        | cons s ss => simp
      · simp [ha, ih2]
  induction Ts generalizing xs with
  | nil => simp at hlen
  | cons T Tt ih =>
    cases xs with
    | nil =>
      cases Tt with
      | nil =>
        have ⟨h1, h2⟩ := hpre T [] (hTs T List.mem_cons_self)
        simp only [interleave]
        simp only [splitByX, List.append_nil, List.filter_nil] at h1 h2
        exact ⟨h1.symm, h2⟩
      | cons _ _ => simp at hlen
    | cons x xt =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxX : x ∈ X := hxs x List.mem_cons_self
      have ⟨ih1, ih2⟩ := ih hlen (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        (fun S hS => hTs S (List.mem_cons_of_mem T hS))
      have ⟨hp1, hp2⟩ := hpre T (x :: interleave Tt xt) (hTs T List.mem_cons_self)
      simp only [interleave]
      simp only [splitByX, hxX, ↓reduceIte, ih1, List.append_nil] at hp1
      simp only [List.filter_cons, hxX, decide_true, ih2] at hp2
      exact ⟨hp1.symm, hp2⟩

lemma mem_interleave {α : Type*} {Ts : List (List α)} {xs : List α}
    (hlen : Ts.length = xs.length + 1) (z : α) :
    z ∈ interleave Ts xs ↔ (∃ T ∈ Ts, z ∈ T) ∨ z ∈ xs := by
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
      rw [interleave, List.mem_append, List.mem_cons, ih hlen]
      constructor
      · rintro (hzT | rfl | ⟨S, hS, hzS⟩ | hzxt)
        · exact Or.inl ⟨T, List.mem_cons_self, hzT⟩
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ⟨S, List.mem_cons_of_mem T hS, hzS⟩
        · exact Or.inr (List.mem_cons_of_mem x hzxt)
      · rintro (⟨S, hS, hzS⟩ | hz)
        · rcases List.mem_cons.mp hS with rfl | hSt
          · exact Or.inl hzS
          · exact Or.inr (Or.inr (Or.inl ⟨S, hSt, hzS⟩))
        · rcases List.mem_cons.mp hz with rfl | hzxt
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hzxt))

lemma interleave_length {α : Type*} {Ts : List (List α)} {xs : List α}
    (hlen : Ts.length = xs.length + 1) :
    (interleave Ts xs).length = Ts.flatten.length + xs.length := by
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
      simp only [interleave, List.length_append, List.length_cons, List.flatten_cons, ih hlen]
      omega

lemma isChain_take_bj {α : Type*} {R : α → α → Prop}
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

lemma isChain_drop_bj {α : Type*} {R : α → α → Prop}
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

lemma isChain_of_append_l_bj {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₁.IsChain R := by
  have h1 := isChain_take_bj h L₁.length
  simpa using h1

lemma isChain_of_append_r_bj {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) : L₂.IsChain R := by
  have h1 := isChain_drop_bj h L₁.length
  simpa using h1

lemma adj_across_append_bj {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : (L₁ ++ L₂).IsChain R) (h1 : L₁ ≠ []) (h2 : L₂ ≠ []) :
    R (L₁.getLast h1) (L₂.head h2) := by
  induction L₁ with
  | nil => exact (h1 rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact (h2 rfl).elim
      | cons b s => simpa using (List.isChain_cons_cons.mp h).1
    | cons b s =>
      rw [List.cons_append, List.cons_append] at h
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact ih (List.isChain_cons_cons.mp h).2 (List.cons_ne_nil _ _)

/-- Any clique `S` with `a ∈ S` admits a Hamiltonian chain starting at `a`. -/
lemma clique_chain_from_bj {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    {a : α} (ha : a ∈ S) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ S) ∧ L.head hL = a := by
  let M : List α := (S.erase a).toList
  let L : List α := a :: M
  have hLnd : L.Nodup := List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl,
    Finset.nodup_toList _⟩
  have hLmem : ∀ z, z ∈ L ↔ z ∈ S := fun z => by
    simp only [L, M, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hz⟩) <;> assumption
    · intro hz
      by_cases hza : z = a
      · exact Or.inl hza
      · exact Or.inr ⟨hza, hz⟩
  have hLch : L.IsChain G.Adj := isChain_of_clique_list hclique hLnd (fun z hz => (hLmem z).mp hz)
  exact ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl⟩

/-- Any clique `S` with `a ≠ b ∈ S` admits a Hamiltonian chain from `a` to `b`. -/
lemma clique_chain_between_bj {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ (L : List α) (hL : L ≠ []),
      L.Nodup ∧ L.IsChain G.Adj ∧ (∀ z, z ∈ L ↔ z ∈ S) ∧ L.head hL = a ∧ L.getLast hL = b := by
  let M : List α := (S \ {a, b}).toList
  let L : List α := a :: (M ++ [b])
  have hMnd : M.Nodup := Finset.nodup_toList _
  have haM : a ∉ M := fun h => (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2 (Finset.mem_insert_self a _)
  have hbM : b ∉ M := fun h => (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hLnd : L.Nodup := List.nodup_cons.mpr ⟨fun h => by
    rcases List.mem_append.mp h with h1 | h2
    · exact haM h1
    · exact hab (List.mem_singleton.mp h2),
    List.nodup_append.mpr ⟨hMnd, List.nodup_singleton b, fun x hx y hy hxy => by
      subst hxy; exact hbM ((List.mem_singleton.mp hy) ▸ hx)⟩⟩
  have hLmem : ∀ z, z ∈ L ↔ z ∈ S := fun z => by
    simp only [L, M, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro (rfl | ⟨hz, _⟩ | rfl) <;> assumption
    · intro hz
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr (Or.inr hzb)
        · exact Or.inr (Or.inl ⟨hz, hza, hzb⟩)
  have hLch : L.IsChain G.Adj := isChain_of_clique_list hclique hLnd (fun z hz => (hLmem z).mp hz)
  exact ⟨L, List.cons_ne_nil _ _, hLnd, hLch, hLmem, rfl, by simp [L]⟩

/-- Extract a `Nodup` adjacency chain inside a set `S` from an induced reachability proof. -/
lemma exists_nodup_chain_in_set_bj {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {S : Set α} {u v : ↥S} (hr : (G.induce S).Reachable u v) :
    ∃ (Q : List α) (hQ : Q ≠ []),
      Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head hQ = u.1 ∧ Q.getLast hQ = v.1 ∧
      ∀ x ∈ Q, x ∈ S := by
  obtain ⟨p0⟩ := hr
  let p := p0.toPath
  let Q := p.1.support.map Subtype.val
  have hQ : Q ≠ [] := fun h => Walk.support_ne_nil p.1 (List.map_eq_nil_iff.mp h)
  have hch : Q.IsChain G.Adj := by
    have haux : ∀ {a b : ↥S} (q : (G.induce S).Walk a b),
        (q.support.map Subtype.val).IsChain G.Adj := by
      intro a b q
      induction q with
      | nil => exact List.isChain_singleton _
      | @cons x y z hxy q' ih =>
        have hqne := Walk.support_ne_nil q'
        cases hs : q'.support with
        | nil => exact (hqne hs).elim
        | cons r rs =>
          have hry : r = y := by have := Walk.head_support q'; simp [hs] at this; exact this
          subst hry; rw [Walk.support_cons, hs, List.map_cons, List.map_cons]
          rw [hs, List.map_cons] at ih
          exact List.isChain_cons_cons.mpr ⟨hxy, ih⟩
    exact haux p.1
  refine ⟨Q, hQ, p.2.support_nodup.map Subtype.val_injective, hch, ?_, ?_, fun x hx => ?_⟩
  · rw [show Q.head hQ = (p.1.support.head (Walk.support_ne_nil p.1)).1 from List.head_map .., Walk.head_support]
  · rw [show Q.getLast hQ = (p.1.support.getLast (Walk.support_ne_nil p.1)).1 from List.getLast_map .., Walk.getLast_support]
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2

private lemma cycSucc_cons_mem_split {α : Type*} [DecidableEq α] {w x : α} {A B : List α}
    (hnd : (w :: (A ++ x :: B)).Nodup) :
    (∀ hB : B ≠ [], cycSucc (w :: (A ++ x :: B)) x = B.head hB) ∧
    (∀ hA : A ≠ [], cycPred (w :: (A ++ x :: B)) x = A.getLast hA) := by
  let C := w :: (A ++ x :: B)
  have hndC : C.Nodup := hnd
  have hCpos : 0 < C.length := by simp [C]
  have hlt_x : A.length + 1 < C.length := by simp only [C, List.length_cons, List.length_append]; omega
  have hget_x : C[A.length + 1]'hlt_x = x := by
    have h1 : C = (w :: A) ++ x :: B := rfl
    simp only [h1, List.getElem_append_right (by simp : (w :: A).length ≤ A.length + 1),
      List.length_cons, Nat.sub_self, List.getElem_cons_zero]
  constructor
  · intro hB
    have hlt : A.length + 2 < C.length := by
      have := List.length_pos_of_ne_nil hB
      simp only [C, List.length_cons, List.length_append]; omega
    have hs := cycSucc_idx hndC hCpos hlt_x
    have hmod : (A.length + 1 + 1) % C.length = A.length + 2 := Nat.mod_eq_of_lt (by omega)
    simp only [hget_x, hmod] at hs
    have hget : C[A.length + 2]'hlt = B.head hB := by
      have h1 : C = (w :: A ++ [x]) ++ B := by simp [C]
      have hlen1 : (w :: A ++ [x]).length = A.length + 2 := by simp
      have h2 : C[A.length + 2]'hlt = B[0]'(List.length_pos_of_ne_nil hB) := by
        simp only [h1, List.getElem_append_right (by omega : (w :: A ++ [x]).length ≤ A.length + 2), hlen1, Nat.sub_self]
      rw [h2, List.head_eq_getElem_zero]
    rw [hs, hget]
  · intro hA
    have hlt : A.length < C.length := by simp only [C, List.length_cons, List.length_append]; omega
    have hp := cycPred_idx hndC hCpos hlt_x
    have hmod : (A.length + 1 + C.length - 1) % C.length = A.length := by
      rw [show A.length + 1 + C.length - 1 = A.length + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp only [hget_x, hmod] at hp
    have hget : C[A.length]'hlt = A.getLast hA := by
      have hAlen : 1 ≤ A.length := List.length_pos_of_ne_nil hA
      have h1 : C = w :: (A ++ x :: B) := rfl
      have h2 : C[A.length]'hlt = A[A.length - 1]'(by omega) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.length ≠ 0)
        have hltm : m + 1 < C.length := by omega
        have h3 : C[m + 1]'hltm = A[m]'(by omega) := by
          simp only [h1, List.getElem_cons_succ, List.getElem_append_left (by omega : m < A.length)]
        have h4 : C[A.length]'hlt = C[m + 1]'hltm := by congr 1
        have h5 : A[m]'(by omega) = A[A.length - 1]'(by omega) := by congr 1; omega
        exact h4.trans (h3.trans h5)
      rw [h2, List.getLast_eq_getElem]
    rw [hp, hget]

private lemma cycSucc_pred_head_cons {α : Type*} [DecidableEq α] {w : α} {P : List α}
    (hnd : (w :: P).Nodup) (hP : P ≠ []) :
    cycSucc (w :: P) w = P.head hP ∧ cycPred (w :: P) w = P.getLast hP := by
  have hpos : 0 < (w :: P).length := by simp
  have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP
  have hlt1 : 1 < (w :: P).length := by simp; omega
  have hs := cycSucc_idx hnd hpos hpos
  simp only [List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt hlt1] at hs
  have hp := cycPred_idx hnd hpos hpos
  simp only [List.getElem_cons_zero, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega : (w :: P).length - 1 < (w :: P).length)] at hp
  constructor
  · rw [hs, List.head_eq_getElem_zero]; simp
  · rw [hp, List.getLast_eq_getElem]
    simp only [List.length_cons, Nat.add_sub_cancel]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length ≠ 0)
    simp [hm]

/-! ### Section 1: Lexicographically Extremal Cycle & Clique Component `R` (Lemmas 1.1–1.2) -/

private lemma exists_simpleCycle_of_three_conn {α : Type*} [Fintype α] [DecidableEq α]
    {H : SimpleGraph α} (hκ : 3 ≤ vertexConnectivity H)
    {w₀ : α} (hw₀ : ∀ u : α, u ≠ w₀ → H.Adj w₀ u) :
    ∃ C : List α, IsSimpleCycle H C := by
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := H) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard4 : 4 ≤ Fintype.card α := by
    have := vertexConnectivity_le_card_sub_one H; omega
  have herase : 3 ≤ (Finset.univ.erase w₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase w₀).card)
  have hu_ne : u ≠ w₀ := (Finset.mem_erase.mp hu).1
  have hv_ne : v ≠ w₀ := (Finset.mem_erase.mp hv).1
  have hconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := H) (S := {w₀}) (by simp; omega)
  have hr := hconn ⟨u, by simp [hu_ne]⟩ ⟨v, by simp [hv_ne]⟩
  obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hr
  have hQlen2 : 2 ≤ Q.length := by
    by_contra hlt
    have h1 : Q.length = 1 := by have := List.length_pos_of_ne_nil hQne; omega
    cases Q with
    | nil => exact hQne rfl
    | cons a t =>
      cases t with
      | nil => simp at hQh hQl; exact huv (hQh.symm.trans hQl)
      | cons _ _ => simp at h1
  have hw₀_notQ : w₀ ∉ Q := fun h => by
    have := hQsub w₀ h; simp at this
  refine ⟨w₀ :: Q, by simp; omega, List.nodup_cons.mpr ⟨hw₀_notQ, hQnd⟩, ?_, ?_⟩
  · refine isChain_append_adj_of (List.isChain_singleton w₀) hQch ?_
    intro _ _; rw [List.getLast_singleton, hQh]; exact hw₀ u hu_ne
  · intro _
    rw [List.getLast_cons hQne, List.head_cons, hQl]
    exact (hw₀ v hv_ne).symm

/-- Component of `r` in `H - V(C)` (empty if `r ∈ C`). -/
private noncomputable def compOut {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (C : List α) (r : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun w => ∃ hr : r ∉ C, ∃ hw : w ∉ C,
    (H.induce ((C.toFinset : Set α)ᶜ)).Reachable ⟨r, by simpa using hr⟩ ⟨w, by simpa using hw⟩)

/-- **Lemmas 1.1–1.2**: Lex-extremal cycle `C` and smallest component `R = compOut H C r₀` of
`H - V(C)`: `w₀ ∈ C`, `R` is a clique, `A = N_C(R)` has `|A| = κ(H)` and `w₀ ∈ A`. -/
private lemma exists_extremal_clique_comp {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    (hκ : 3 ≤ vertexConnectivity H)
    (hα : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity H + 1)
    {w₀ : α} (hw₀ : ∀ u : α, u ≠ w₀ → H.Adj w₀ u)
    (hnotHam : ¬H.IsHamiltonian) :
    ∃ (C : List α) (r₀ : α),
      IsSimpleCycle H C ∧ r₀ ∉ C ∧ w₀ ∈ C ∧
      let R := compOut H C r₀
      open scoped Classical in
      let A := C.toFinset.filter (fun u => ∃ r ∈ R, H.Adj u r)
      r₀ ∈ R ∧
      (∀ w ∈ R, w ∉ C) ∧
      (∀ r ∈ R, ∀ u : α, H.Adj r u → u ∉ C → u ∈ R) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → H.Adj r₁ r₂) ∧
      A.card = vertexConnectivity H ∧
      w₀ ∈ A ∧
      (∀ C' : List α, IsSimpleCycle H C' → C'.length ≤ C.length) ∧
      (∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
        Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
          Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent) ∧
      (∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
        Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent =
          Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent →
        ∀ r' : α, r' ∉ C' → R.card ≤ (compOut H C' r').card) := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := H) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard4 : 4 ≤ Fintype.card α := by have := vertexConnectivity_le_card_sub_one H; omega
  have hcomp_le_card : ∀ S : Finset α,
      Nat.card (H.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ Fintype.card α := by
    intro S
    have h1 := Nat.card_le_card_of_surjective
      (H.induce ((S : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
    have h2 : Nat.card ↥((S : Set α)ᶜ) ≤ Fintype.card α := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
    exact h1.trans h2
  obtain ⟨C₀, hC₀⟩ := exists_simpleCycle_of_three_conn hκ hw₀
  let lens := (Finset.range (Fintype.card α + 1)).filter (fun m => ∃ C, IsSimpleCycle H C ∧ C.length = m)
  have hC0_le : C₀.length ≤ Fintype.card α := by
    calc C₀.length = C₀.toFinset.card := (List.toFinset_card_of_nodup hC₀.2.1).symm
      _ ≤ Fintype.card α := Finset.card_le_univ _
  have hlens_ne : lens.Nonempty := ⟨C₀.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C₀, hC₀, rfl⟩⟩
  let mMax := lens.max' hlens_ne
  obtain ⟨C₁, hC₁, hC₁len⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens hlens_ne)).2
  let comps := (Finset.range (Fintype.card α + 1)).filter (fun c =>
    ∃ C, IsSimpleCycle H C ∧ C.length = mMax ∧
      Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent = c)
  have hcomps_ne : comps.Nonempty := ⟨Nat.card (H.induce ((C₁.toFinset : Set α)ᶜ)).ConnectedComponent,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcomp_le_card C₁.toFinset; omega), C₁, hC₁, hC₁len, rfl⟩⟩
  let cMin := comps.min' hcomps_ne
  obtain ⟨C₂, hC₂, hC₂len, hC₂comp⟩ := (Finset.mem_filter.mp (Finset.min'_mem comps hcomps_ne)).2
  have hex_out : ∀ C' : List α, IsSimpleCycle H C' → ∃ r : α, r ∉ C' := by
    intro C' hC'
    by_contra hcov; push Not at hcov
    have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by have := hC'.1; omega)
    exact hnotHam (isHamiltonian_of_cycleList (by omega) C' hC'ne hC'.2.1 hC'.2.2.1 hcov (hC'.2.2.2 hC'ne))
  let sizes := (Finset.range (Fintype.card α + 1)).filter (fun s =>
    ∃ C, IsSimpleCycle H C ∧ C.length = mMax ∧
      Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent = cMin ∧
      ∃ r : α, r ∉ C ∧ (compOut H C r).card = s)
  have hsizes_ne : sizes.Nonempty := by
    obtain ⟨r₂, hr₂⟩ := hex_out C₂ hC₂
    exact ⟨(compOut H C₂ r₂).card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.card_le_univ (compOut H C₂ r₂); omega),
       C₂, hC₂, hC₂len, hC₂comp, r₂, hr₂, rfl⟩⟩
  let sMin := sizes.min' hsizes_ne
  obtain ⟨C, hC, hClen, hCcomp, r₀, hr₀C, hRcard⟩ := (Finset.mem_filter.mp (Finset.min'_mem sizes hsizes_ne)).2
  let R : Finset α := compOut H C r₀
  have hmax : ∀ C' : List α, IsSimpleCycle H C' → C'.length ≤ C.length := by
    intro C' hC'
    have hle : C'.length ≤ Fintype.card α := by
      calc C'.length = C'.toFinset.card := (List.toFinset_card_of_nodup hC'.2.1).symm
        _ ≤ Fintype.card α := Finset.card_le_univ _
    rw [hClen]; exact Finset.le_max' lens C'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C', hC', rfl⟩)
  have hminComp : ∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent := by
    intro C' hC' hlen'
    rw [hCcomp]; exact Finset.min'_le comps _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hcomp_le_card C'.toFinset; omega), C', hC', hlen'.trans hClen, rfl⟩)
  have hminSize : ∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent =
        Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent →
      ∀ r' : α, r' ∉ C' → R.card ≤ (compOut H C' r').card := by
    intro C' hC' hlen' hcomp' r' hr'
    rw [show R.card = sMin from hRcard]
    exact Finset.min'_le sizes _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.card_le_univ (compOut H C' r'); omega),
       C', hC', hlen'.trans hClen, hcomp'.trans hCcomp, r', hr', rfl⟩)
  have hC3 : 3 ≤ C.length := hC.1
  have hCnd : C.Nodup := hC.2.1
  have hCch : C.IsChain H.Adj := hC.2.2.1
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hr₀R : r₀ ∈ R := by
    unfold R compOut; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀C, hr₀C, SimpleGraph.Reachable.refl _⟩
  have hR_notC : ∀ w ∈ R, w ∉ C := fun w hw => by
    unfold R compOut at hw; exact (Finset.mem_filter.mp hw).2.2.1
  have hR_reach : ∀ w₁ ∈ R, ∀ w₂ ∈ R,
      ∃ (h1 : w₁ ∉ C) (h2 : w₂ ∉ C),
        (H.induce ((C.toFinset : Set α)ᶜ)).Reachable ⟨w₁, by simpa using h1⟩ ⟨w₂, by simpa using h2⟩ := by
    intro w₁ hw₁ w₂ hw₂
    unfold R compOut at hw₁ hw₂
    obtain ⟨_, h1, hr1⟩ := (Finset.mem_filter.mp hw₁).2
    obtain ⟨_, h2, hr2⟩ := (Finset.mem_filter.mp hw₂).2
    exact ⟨h1, h2, hr1.symm.trans hr2⟩
  have hR_closed : ∀ r ∈ R, ∀ u : α, H.Adj r u → u ∉ C → u ∈ R := by
    intro r hr u hru huC
    unfold R compOut at hr ⊢
    obtain ⟨h0, hrC, hrr⟩ := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, huC, ?_⟩
    have hstep : (H.induce ((C.toFinset : Set α)ᶜ)).Adj ⟨r, by simpa using hrC⟩ ⟨u, by simpa using huC⟩ := hru
    exact hrr.trans hstep.reachable
  have hw₀C : w₀ ∈ C := by
    by_contra hnot
    have hC' : IsSimpleCycle H (w₀ :: C) := by
      refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hnot, hCnd⟩, ?_, ?_⟩
      · refine isChain_append_adj_of (List.isChain_singleton w₀) hCch ?_
        intro _ _; rw [List.getLast_singleton]
        exact hw₀ (C.head hCne) (fun h => hnot (h ▸ List.head_mem hCne))
      · intro _
        rw [List.getLast_cons hCne, List.head_cons]
        exact (hw₀ (C.getLast hCne) (fun h => hnot (h ▸ List.getLast_mem hCne))).symm
    have hle := hmax (w₀ :: C) hC'; simp at hle
  let A : Finset α := C.toFinset.filter (fun u => ∃ r ∈ R, H.Adj u r)
  have hAsub : A ⊆ C.toFinset := Finset.filter_subset _ _
  have hR_chain : ∀ w₁ ∈ R, ∀ w₂ ∈ R,
      ∃ (Q : List α) (hQ : Q ≠ []), Q.Nodup ∧ Q.IsChain H.Adj ∧
        Q.head hQ = w₁ ∧ Q.getLast hQ = w₂ ∧ ∀ x ∈ Q, x ∉ C := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨_, _, hr12⟩ := hR_reach w₁ hw₁ w₂ hw₂
    obtain ⟨Q, hQ, hQnd, hQch, hQh, hQl, hQsub⟩ := exists_nodup_chain_in_set_bj hr12
    exact ⟨Q, hQ, hQnd, hQch, hQh, hQl, fun x hx => by have := hQsub x hx; simpa using this⟩
  have hnoConsec : ∀ u ∈ A, cycSucc C u ∉ A := by
    intro u hu hus
    have huC : u ∈ C := List.mem_toFinset.mp (hAsub hu)
    obtain ⟨w₁, hw₁, huw₁⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨w₂, hw₂, husw₂⟩ := (Finset.mem_filter.mp hus).2
    obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQnotC⟩ := hR_chain w₁ hw₁ w₂ hw₂
    obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPh, hPl, _⟩ := path_of_cycle_open hC huC
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let C' := P ++ Q
    have hC'cyc : IsSimpleCycle H C' :=
      ⟨by have := List.length_pos_of_ne_nil hQne; simp [C']; omega,
       List.nodup_append.mpr ⟨hPnd, hQnd, fun x hx y hy hxy => by subst hxy; exact hQnotC x hy ((hPmem x).mp hx)⟩,
       isChain_append_adj_of hPch hQch (fun _ _ => by rw [hPl, hQh]; exact huw₁),
       fun _ => by
         rw [show C'.getLast _ = Q.getLast hQne from List.getLast_append_of_ne_nil _ hQne,
           show C'.head _ = P.head hPne from List.head_append_of_ne_nil hPne, hQl, hPh]
         exact husw₂.symm⟩
    have hle := hmax C' hC'cyc
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
    simp only [C', List.length_append, hPlen] at hle; omega
  have hCA_ne : ∃ z ∈ C, z ∉ A := by
    by_cases hAe : A = ∅
    · exact ⟨C.head hCne, List.head_mem hCne, by simp [hAe]⟩
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
      exact ⟨cycSucc C u, cycSucc_mem (by omega) u, hnoConsec u hu⟩
  obtain ⟨z₀, hz₀C, hz₀A⟩ := hCA_ne
  have hA_sep : ¬(H.induce ((A : Set α)ᶜ)).Connected := by
    intro hconnA
    have hr₀A : r₀ ∉ A := fun h => hr₀C (List.mem_toFinset.mp (hAsub h))
    obtain ⟨p⟩ := hconnA ⟨r₀, by simpa using hr₀A⟩ ⟨z₀, by simpa using hz₀A⟩
    have haux : ∀ {a b : ↥((A : Set α)ᶜ)} (q : (H.induce ((A : Set α)ᶜ)).Walk a b),
        a.1 ∈ R → b.1 ∈ C → False := by
      intro a b q
      induction q with
      | @nil x => intro hxR hxC; exact hR_notC x.1 hxR hxC
      | @cons x y z hxy _ ih =>
        intro hxR hzC
        by_cases hyC : y.1 ∈ C
        · exact y.2 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyC, x.1, hxR, hxy.symm⟩)
        · exact ih (hR_closed x.1 hxR y.1 hxy hyC) hzC
    exact haux p hr₀R hz₀C
  have hκ_le_A : vertexConnectivity H ≤ A.card := vertexConnectivity_le_of_not_connected_compl hA_sep
  let Aplus : Finset α := A.image (cycSucc C)
  have hAplus_card : Aplus.card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have h1 := congrArg (cycPred C) hab
    rwa [cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hAsub ha)),
      cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hAsub hb))] at h1
  have hAplus_subC : ∀ x ∈ Aplus, x ∈ C := fun x hx => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact cycSucc_mem (by omega) a
  have hAplus_noR : ∀ x ∈ Aplus, ∀ r ∈ R, ¬H.Adj x r := fun x hx r hr hadj => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hnoConsec a ha (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (cycSucc_mem (by omega) a), r, hr, hadj⟩)
  have hAplus_ind : H.IsIndepSet (Aplus : Set α) := by
    intro x hx y hy hne hxy
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have ha1C : a₁ ∈ C := List.mem_toFinset.mp (hAsub ha₁)
    have ha2C : a₂ ∈ C := List.mem_toFinset.mp (hAsub ha₂)
    have ha12_ne : a₁ ≠ a₂ := fun h => hne (congrArg (cycSucc C) h)
    have ha2_ns : a₂ ≠ cycSucc C a₁ := fun h => hnoConsec a₁ ha₁ (h ▸ ha₂)
    have ha2_np : a₂ ≠ cycPred C a₁ := fun h => by
      have : cycSucc C a₂ = a₁ := by rw [h, cycSucc_cycPred hCnd (by omega) ha1C]
      exact hnoConsec a₂ ha₂ (this ▸ ha₁)
    obtain ⟨P, hP2, hPlen, hPnd, hPch, hPmem, hPh, hPl, _⟩ :=
      path_of_cycle_succ_adj hC ha1C ha2C ha12_ne ha2_ns ha2_np hxy
    obtain ⟨w₁, hw₁, ha₁w₁⟩ := (Finset.mem_filter.mp ha₁).2
    obtain ⟨w₂, hw₂, ha₂w₂⟩ := (Finset.mem_filter.mp ha₂).2
    obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQnotC⟩ := hR_chain w₂ hw₂ w₁ hw₁
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let C' := P ++ Q
    have hC'cyc : IsSimpleCycle H C' :=
      ⟨by have := List.length_pos_of_ne_nil hQne; simp [C']; omega,
       List.nodup_append.mpr ⟨hPnd, hQnd, fun u hu w hw huw => by subst huw; exact hQnotC u hw ((hPmem u).mp hu)⟩,
       isChain_append_adj_of hPch hQch (fun _ _ => by rw [hPl, hQh]; exact ha₂w₂),
       fun _ => by
         rw [show C'.getLast _ = Q.getLast hQne from List.getLast_append_of_ne_nil _ hQne,
           show C'.head _ = P.head hPne from List.head_append_of_ne_nil hPne, hQl, hPh]
         exact ha₁w₁.symm⟩
    have hle := hmax C' hC'cyc
    have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
    simp only [C', List.length_append, hPlen] at hle; omega
  have hR_clique : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → H.Adj r₁ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne
    by_contra hnadj
    have hr1_notA : r₁ ∉ Aplus := fun h => hR_notC r₁ hr₁ (hAplus_subC r₁ h)
    have hr2_notA : r₂ ∉ Aplus := fun h => hR_notC r₂ hr₂ (hAplus_subC r₂ h)
    have hind : H.IsIndepSet ((insert r₁ (insert r₂ Aplus) : Finset α) : Set α) := by
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | rfl | hxA <;> rcases hy with rfl | rfl | hyA
      · exact hxy rfl
      · exact hnadj hadj
      · exact hAplus_noR y hyA x hr₁ hadj.symm
      · exact hnadj hadj.symm
      · exact hxy rfl
      · exact hAplus_noR y hyA x hr₂ hadj.symm
      · exact hAplus_noR x hxA y hr₁ hadj
      · exact hAplus_noR x hxA y hr₂ hadj
      · exact hAplus_ind hxA hyA hxy hadj
    have hle := hα (insert r₁ (insert r₂ Aplus)) hind
    rw [Finset.card_insert_of_notMem (by simp [hne, hr1_notA]),
      Finset.card_insert_of_notMem hr2_notA, hAplus_card] at hle; omega
  have hA_card : A.card = vertexConnectivity H := by
    have hr0_notA : r₀ ∉ Aplus := fun h => hr₀C (hAplus_subC r₀ h)
    have hind : H.IsIndepSet ((insert r₀ Aplus : Finset α) : Set α) := by
      intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
      · exact hxy rfl
      · exact hAplus_noR y hyA x hr₀R hadj.symm
      · exact hAplus_noR x hxA y hr₀R hadj
      · exact hAplus_ind hxA hyA hxy hadj
    have hle := hα (insert r₀ Aplus) hind
    rw [Finset.card_insert_of_notMem hr0_notA, hAplus_card] at hle; omega
  have hw₀A : w₀ ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw₀C, r₀, hr₀R,
    hw₀ r₀ (fun h => hr₀C (h ▸ hw₀C))⟩
  exact ⟨C, r₀, hC, hr₀C, hw₀C, hr₀R, hR_notC, hR_closed, hR_clique, hA_card, hw₀A, hmax, hminComp, hminSize⟩

/-! ### Section 2: Clique Contraction `H* = H / R` and its 5 Invariants (Lemma 1.3) -/

/-- **Lemma 1.3**: Contracts the clique component `R` to a single vertex `r₀S` in
`Vstar = insert r₀ (univ \ R)`, proving all 5 contraction invariants. -/
private lemma clique_contraction_invariants {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    (hα : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity H + 1)
    {w₀ : α} (hw₀ : ∀ u : α, u ≠ w₀ → H.Adj w₀ u)
    {C : List α} {r₀ : α} (hC : IsSimpleCycle H C) (hr₀C : r₀ ∉ C) (hw₀C : w₀ ∈ C)
    (hr₀R : r₀ ∈ compOut H C r₀)
    (hR_notC : ∀ w ∈ compOut H C r₀, w ∉ C)
    (hR_closed : ∀ r ∈ compOut H C r₀, ∀ u : α, H.Adj r u → u ∉ C → u ∈ compOut H C r₀)
    (hR_clique : ∀ r₁ ∈ compOut H C r₀, ∀ r₂ ∈ compOut H C r₀, r₁ ≠ r₂ → H.Adj r₁ r₂)
    (hw₀A : open scoped Classical in w₀ ∈ C.toFinset.filter (fun u => ∃ r ∈ compOut H C r₀, H.Adj u r))
    (hmax : ∀ C' : List α, IsSimpleCycle H C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent ≤
        Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent)
    (hminSize : ∀ C' : List α, IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C'.toFinset : Set α)ᶜ)).ConnectedComponent =
        Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent →
      ∀ r' : α, r' ∉ C' → (compOut H C r₀).card ≤ (compOut H C' r').card) :
    let R := compOut H C r₀
    open scoped Classical in
    let A := C.toFinset.filter (fun u => ∃ r ∈ R, H.Adj u r)
    let Vstar : Finset α := insert r₀ (Finset.univ \ R)
    ∃ (Hstar : SimpleGraph ↥(Vstar : Set α)) (Cstar : List ↥(Vstar : Set α))
      (r₀S w₀S : ↥(Vstar : Set α)),
      r₀S.1 = r₀ ∧ w₀S.1 = w₀ ∧
      IsSimpleCycle Hstar Cstar ∧ Cstar.length = C.length ∧
      (∀ u : ↥(Vstar : Set α), u ∈ Cstar ↔ u.1 ∈ C) ∧
      r₀S ∉ Cstar ∧
      (∀ u : ↥(Vstar : Set α), u ≠ w₀S → Hstar.Adj w₀S u) ∧
      (∀ u : ↥(Vstar : Set α), Hstar.Adj r₀S u ↔ u.1 ∈ A) ∧
      (∀ I : Finset ↥(Vstar : Set α), Hstar.IsIndepSet (I : Set ↥(Vstar : Set α)) →
        I.card ≤ vertexConnectivity H + 1) ∧
      (∀ S : Finset ↥(Vstar : Set α), r₀S ∉ S →
        Nat.card (Hstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent =
          Nat.card (H.induce (((S.image Subtype.val : Finset α) : Set α)ᶜ)).ConnectedComponent) ∧
      (∀ C' : List ↥(Vstar : Set α), IsSimpleCycle Hstar C' →
        C'.length ≤ Cstar.length ∧
        (C'.length = Cstar.length →
          Nat.card (Hstar.induce ((Cstar.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent ≤
            Nat.card (Hstar.induce ((C'.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent)) := by
  classical
  intro R A Vstar
  have hAsub : A ⊆ C.toFinset := Finset.filter_subset _ _
  have hr₀_notA : r₀ ∉ A := fun h => hr₀C (List.mem_toFinset.mp (hAsub h))
  have hC_sub_Vstar : ∀ u ∈ C, u ∈ Vstar := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => hR_notC u h hu⟩)
  let r₀S : ↥(Vstar : Set α) := ⟨r₀, Finset.mem_insert_self r₀ _⟩
  let w₀S : ↥(Vstar : Set α) := ⟨w₀, hC_sub_Vstar w₀ hw₀C⟩
  have hr₀_notR_of_ne : ∀ u : ↥(Vstar : Set α), u ≠ r₀S → u.1 ∉ R := fun u hne => by
    rcases Finset.mem_insert.mp u.2 with h1 | h2
    · exact (hne (Subtype.ext h1)).elim
    · exact (Finset.mem_sdiff.mp h2).2
  let Hstar : SimpleGraph ↥(Vstar : Set α) := {
    Adj := fun u w =>
      if u.1 = r₀ then w.1 ∈ A
      else if w.1 = r₀ then u.1 ∈ A
      else H.Adj u.1 w.1
    symm := ⟨fun u w h => by
      by_cases hu : u.1 = r₀
      · by_cases hw : w.1 = r₀
        · simp only [hu, ↓reduceIte] at h; rw [hw] at h; exact (hr₀_notA h).elim
        · simp only [hu, ↓reduceIte] at h; simp only [hw, hu, ↓reduceIte]; exact h
      · by_cases hw : w.1 = r₀
        · simp only [hu, hw, ↓reduceIte] at h ⊢; exact h
        · simp only [hu, hw, ↓reduceIte] at h ⊢; exact h.symm⟩
    loopless := ⟨fun u h => by
      by_cases hu : u.1 = r₀
      · simp only [hu, ↓reduceIte] at h; exact hr₀_notA (hu ▸ h)
      · simp only [hu, ↓reduceIte] at h; exact H.ne_of_adj h rfl⟩
  }
  have hw₀_univ_star : ∀ u : ↥(Vstar : Set α), u ≠ w₀S → Hstar.Adj w₀S u := by
    intro u hne
    have hw_ner : w₀ ≠ r₀ := fun h => hr₀C (h ▸ hw₀C)
    have hne' : u.1 ≠ w₀ := fun h => hne (Subtype.ext h)
    show (if w₀ = r₀ then u.1 ∈ A else if u.1 = r₀ then w₀ ∈ A else H.Adj w₀ u.1)
    by_cases hur : u.1 = r₀
    · simp only [hw_ner, hur, ↓reduceIte]; exact hw₀A
    · simp only [hw_ner, hur, ↓reduceIte]; exact hw₀ u.1 hne'
  have hr₀_adj_star : ∀ u : ↥(Vstar : Set α), Hstar.Adj r₀S u ↔ u.1 ∈ A := fun u => by
    show (if r₀ = r₀ then u.1 ∈ A else _) ↔ u.1 ∈ A; simp
  -- Lift `C` to `Cstar` in `Hstar`.
  let Cstar : List ↥(Vstar : Set α) := C.pmap (fun u hu => ⟨u, hC_sub_Vstar u hu⟩) (fun _ h => h)
  have hCstar_map : Cstar.map Subtype.val = C := by simp [Cstar]
  have hCstar_len : Cstar.length = C.length := by rw [← hCstar_map, List.length_map]
  have hCstar_mem : ∀ u : ↥(Vstar : Set α), u ∈ Cstar ↔ u.1 ∈ C := fun u => by
    constructor
    · intro hm; rw [← hCstar_map]; exact List.mem_map.mpr ⟨u, hm, rfl⟩
    · intro huC; rw [← hCstar_map] at huC; obtain ⟨w, hw, hwu⟩ := List.mem_map.mp huC
      exact Subtype.ext hwu ▸ hw
  have hr₀_not_Cstar : r₀S ∉ Cstar := fun h => hr₀C ((hCstar_mem r₀S).mp h)
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by have := hC.1; omega)
  have hCstar_cyc : IsSimpleCycle Hstar Cstar := by
    have hnd : Cstar.Nodup := List.Nodup.of_map Subtype.val (hCstar_map.symm ▸ hC.2.1)
    have hch : Cstar.IsChain Hstar.Adj := by
      have haux : ∀ (L : List ↥(Vstar : Set α)), (∀ u ∈ L, u.1 ∉ R) →
          (L.map Subtype.val).IsChain H.Adj → L.IsChain Hstar.Adj := by
        intro L; induction L with
        | nil => intro _ _; exact List.isChain_nil
        | cons a t ih =>
          intro hnotR hL
          cases t with
          | nil => exact List.isChain_singleton a
          | cons b s =>
            have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hL
            have har : a.1 ≠ r₀ := fun h => hnotR a List.mem_cons_self (h ▸ hr₀R)
            have hbr : b.1 ≠ r₀ := fun h => hnotR b (List.mem_cons_of_mem _ List.mem_cons_self) (h ▸ hr₀R)
            have hab' : Hstar.Adj a b := by
              show (if a.1 = r₀ then _ else if b.1 = r₀ then _ else H.Adj a.1 b.1)
              simp only [har, hbr, ↓reduceIte]; exact hab
            exact List.isChain_cons_cons.mpr ⟨hab', ih (fun u hu => hnotR u (List.mem_cons_of_mem _ hu)) hrest⟩
      exact haux Cstar (fun u hu hR => hR_notC u.1 hR ((hCstar_mem u).mp hu)) (hCstar_map.symm ▸ hC.2.2.1)
    refine ⟨by have := hC.1; omega, hnd, hch, fun hne => ?_⟩
    have hneM : Cstar.map Subtype.val ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
    have hl : (Cstar.getLast hne).1 = C.getLast hCne := by
      rw [← List.getLast_map (f := Subtype.val) (h := hneM)]; simp [hCstar_map]
    have hh : (Cstar.head hne).1 = C.head hCne := by
      rw [← List.head_map (f := Subtype.val) (w := hneM)]; simp [hCstar_map]
    have hlr : C.getLast hCne ≠ r₀ := fun h => hr₀C (h ▸ List.getLast_mem hCne)
    have hhr : C.head hCne ≠ r₀ := fun h => hr₀C (h ▸ List.head_mem hCne)
    show (if (Cstar.getLast hne).1 = r₀ then _ else if (Cstar.head hne).1 = r₀ then _ else H.Adj _ _)
    rw [hl, hh]; simp only [hlr, hhr, ↓reduceIte]; exact hC.2.2.2 hCne
  -- Invariant 3: `α(Hstar) ≤ κ + 1`.
  have hα_star : ∀ I : Finset ↥(Vstar : Set α), Hstar.IsIndepSet (I : Set ↥(Vstar : Set α)) →
      I.card ≤ vertexConnectivity H + 1 := by
    intro I hIind
    have himg : H.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
      intro x hx y hy hne hxy
      obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨w, hwI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huw : u ≠ w := fun h => hne (congrArg Subtype.val h)
      apply hIind huI hwI huw
      by_cases hur : u.1 = r₀
      · have hwr : w.1 ≠ r₀ := fun h => hne (hur.trans h.symm)
        have hw_notR : w.1 ∉ R := hr₀_notR_of_ne w (fun h => hwr (congrArg Subtype.val h))
        have hwC : w.1 ∈ C := by by_contra h; exact hw_notR (hR_closed r₀ hr₀R w.1 (hur ▸ hxy) h)
        have hwA : w.1 ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwC, r₀, hr₀R, (hur ▸ hxy).symm⟩
        show (if u.1 = r₀ then w.1 ∈ A else _); simp only [hur, ↓reduceIte]; exact hwA
      · by_cases hwr : w.1 = r₀
        · have hu_notR : u.1 ∉ R := hr₀_notR_of_ne u (fun h => hur (congrArg Subtype.val h))
          have huC : u.1 ∈ C := by by_contra h; exact hu_notR (hR_closed r₀ hr₀R u.1 (hwr ▸ hxy.symm) h)
          have huA : u.1 ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huC, r₀, hr₀R, hwr ▸ hxy⟩
          show (if u.1 = r₀ then _ else if w.1 = r₀ then u.1 ∈ A else _); simp only [hur, hwr, ↓reduceIte]; exact huA
        · show (if u.1 = r₀ then _ else if w.1 = r₀ then _ else H.Adj u.1 w.1)
          simp only [hur, hwr, ↓reduceIte]; exact hxy
    have hle := hα (I.image Subtype.val) himg
    rwa [Finset.card_image_of_injective I Subtype.val_injective] at hle
  -- Invariant 4: Away-from-`r₀S` component count equality!
  have hcomp_eq : ∀ (S : Finset ↥(Vstar : Set α)), r₀S ∉ S →
      Nat.card (Hstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent =
        Nat.card (H.induce (((S.image Subtype.val : Finset α) : Set α)ᶜ)).ConnectedComponent := by
    intro S hr₀_notS
    let SH : Finset α := S.image Subtype.val
    let GH := H.induce ((SH : Set α)ᶜ)
    let GS := Hstar.induce ((S : Set ↥(Vstar : Set α))ᶜ)
    have hR_disj_SH : ∀ r ∈ R, r ∉ SH := fun r hr hm => by
      obtain ⟨u, huS, hur⟩ := Finset.mem_image.mp hm
      exact hr₀_notR_of_ne u (fun h => hr₀_notS (h ▸ huS)) (hur ▸ hr)
    let Φ : ↥((SH : Set α)ᶜ) → ↥((S : Set ↥(Vstar : Set α))ᶜ) := fun x =>
      if hxR : x.1 ∈ R then ⟨r₀S, by simpa using hr₀_notS⟩
      else ⟨⟨x.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxR⟩)⟩,
        fun hm => x.2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩
    let Ψ : ↥((S : Set ↥(Vstar : Set α))ᶜ) → ↥((SH : Set α)ᶜ) := fun y =>
      ⟨y.1.1, fun hm => by
        obtain ⟨u, huS, huy⟩ := Finset.mem_image.mp hm
        exact y.2 (Subtype.ext huy ▸ huS)⟩
    have hΦ_reach : ∀ a b, GH.Adj a b → GS.Reachable (Φ a) (Φ b) := by
      intro a b hab
      by_cases haR : a.1 ∈ R
      · by_cases hbR : b.1 ∈ R
        · simp only [Φ, haR, hbR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
        · have hbC : b.1 ∈ C := by by_contra h; exact hbR (hR_closed a.1 haR b.1 hab h)
          have hbA : b.1 ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbC, a.1, haR, hab.symm⟩
          have hstep : GS.Adj (Φ a) (Φ b) := by
            simp only [Φ, haR, hbR, ↓reduceDIte]; exact (hr₀_adj_star _).mpr hbA
          exact hstep.reachable
      · by_cases hbR : b.1 ∈ R
        · have haC : a.1 ∈ C := by by_contra h; exact haR (hR_closed b.1 hbR a.1 hab.symm h)
          have haA : a.1 ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haC, b.1, hbR, hab⟩
          have hstep : GS.Adj (Φ a) (Φ b) := by
            simp only [Φ, haR, hbR, ↓reduceDIte]; exact ((hr₀_adj_star _).mpr haA).symm
          exact hstep.reachable
        · have har : a.1 ≠ r₀ := fun h => haR (h ▸ hr₀R)
          have hbr : b.1 ≠ r₀ := fun h => hbR (h ▸ hr₀R)
          have hstep : GS.Adj (Φ a) (Φ b) := by
            simp only [Φ, haR, hbR, ↓reduceDIte]
            show (if a.1 = r₀ then _ else if b.1 = r₀ then _ else H.Adj a.1 b.1)
            simp only [har, hbr, ↓reduceIte]; exact hab
          exact hstep.reachable
    have hΨ_reach : ∀ a b, GS.Adj a b → GH.Reachable (Ψ a) (Ψ b) := by
      intro a b hab
      have hab' : Hstar.Adj a.1 b.1 := hab
      by_cases har : a.1.1 = r₀
      · have hbA : b.1.1 ∈ A := (hr₀_adj_star b.1).mp ((Subtype.ext har : a.1 = r₀S) ▸ hab')
        obtain ⟨r_b, hrbR, hbrb⟩ := (Finset.mem_filter.mp hbA).2
        have hrb_notSH : r_b ∉ SH := hR_disj_SH r_b hrbR
        have hstep2 : GH.Adj ⟨r_b, by simpa using hrb_notSH⟩ (Ψ b) := hbrb.symm
        by_cases hreq : r₀ = r_b
        · have heq : Ψ a = ⟨r_b, by simpa using hrb_notSH⟩ := Subtype.ext (har.trans hreq)
          exact heq ▸ hstep2.reachable
        · have hstep1 : GH.Adj (Ψ a) ⟨r_b, by simpa using hrb_notSH⟩ := by
            show H.Adj a.1.1 r_b; rw [har]; exact hR_clique r₀ hr₀R r_b hrbR hreq
          exact hstep1.reachable.trans hstep2.reachable
      · by_cases hbr : b.1.1 = r₀
        · have haA : a.1.1 ∈ A := (hr₀_adj_star a.1).mp ((Subtype.ext hbr : b.1 = r₀S) ▸ hab'.symm)
          obtain ⟨r_a, hraR, hara⟩ := (Finset.mem_filter.mp haA).2
          have hra_notSH : r_a ∉ SH := hR_disj_SH r_a hraR
          have hstep1 : GH.Adj (Ψ a) ⟨r_a, by simpa using hra_notSH⟩ := hara
          by_cases hreq : r_a = r₀
          · have heq : (⟨r_a, by simpa using hra_notSH⟩ : ↥((SH : Set α)ᶜ)) = Ψ b := Subtype.ext (hreq.trans hbr.symm)
            exact heq ▸ hstep1.reachable
          · have hstep2 : GH.Adj ⟨r_a, by simpa using hra_notSH⟩ (Ψ b) := by
              show H.Adj r_a b.1.1; rw [hbr]; exact hR_clique r_a hraR r₀ hr₀R hreq
            exact hstep1.reachable.trans hstep2.reachable
        · have hH : H.Adj a.1.1 b.1.1 := by
            change (if a.1.1 = r₀ then _ else if b.1.1 = r₀ then _ else H.Adj a.1.1 b.1.1) at hab'
            simpa only [har, hbr, ↓reduceIte] using hab'
          exact SimpleGraph.Adj.reachable (G := GH) hH
    have hΦ_walk : ∀ {x y}, GH.Reachable x y → GS.Reachable (Φ x) (Φ y) := by
      intro x y ⟨w⟩; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q _ hpq _ ih => exact (hΦ_reach p q hpq).trans ih
    have hΨ_walk : ∀ {x y}, GS.Reachable x y → GH.Reachable (Ψ x) (Ψ y) := by
      intro x y ⟨w⟩; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q _ hpq _ ih => exact (hΨ_reach p q hpq).trans ih
    let e : GH.ConnectedComponent ≃ GS.ConnectedComponent := {
      toFun := Quot.lift (fun x => GS.connectedComponentMk (Φ x))
        (fun _ _ hr => ConnectedComponent.eq.mpr (hΦ_walk hr))
      invFun := Quot.lift (fun y => GH.connectedComponentMk (Ψ y))
        (fun _ _ hr => ConnectedComponent.eq.mpr (hΨ_walk hr))
      left_inv := fun c => by
        rcases Quot.exists_rep c with ⟨x, rfl⟩
        change GH.connectedComponentMk (Ψ (Φ x)) = GH.connectedComponentMk x
        apply ConnectedComponent.eq.mpr
        by_cases hxR : x.1 ∈ R
        · simp only [Φ, hxR, ↓reduceDIte]
          by_cases hxr : r₀ = x.1
          · exact (Subtype.ext hxr : Ψ ⟨r₀S, by simpa using hr₀_notS⟩ = x) ▸ SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (G := GH) (hR_clique r₀ hr₀R x.1 hxR hxr)
        · simp only [Φ, hxR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      right_inv := fun c => by
        rcases Quot.exists_rep c with ⟨y, rfl⟩
        change GS.connectedComponentMk (Φ (Ψ y)) = GS.connectedComponentMk y
        apply ConnectedComponent.eq.mpr
        by_cases hyR : y.1.1 ∈ R
        · have hyr : y.1 = r₀S := by by_contra hne; exact hr₀_notR_of_ne y.1 hne hyR
          simp only [Ψ, Φ, hyR, ↓reduceDIte]
          exact (Subtype.ext hyr.symm : (⟨r₀S, by simpa using hr₀_notS⟩ : ↥((S : Set ↥(Vstar : Set α))ᶜ)) = y) ▸
            SimpleGraph.Reachable.refl _
        · simp only [Ψ, Φ, hyR, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
    }
    exact (Nat.card_congr e).symm
  have hCstar_img : Cstar.toFinset.image Subtype.val = C.toFinset := by
    ext u; simp only [Finset.mem_image, List.mem_toFinset, hCstar_mem]
    exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ hx, fun hu => ⟨⟨u, hC_sub_Vstar u hu⟩, hu, rfl⟩⟩
  have hCstar_comp_eq :
      Nat.card (Hstar.induce ((Cstar.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent =
        Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent := by
    rw [hcomp_eq Cstar.toFinset (by simpa using hr₀_not_Cstar), hCstar_img]
  -- Invariant 5: `Cstar` satisfies `hmax` and `hminComp` in `Hstar`!
  have hstar_ext : ∀ C' : List ↥(Vstar : Set α), IsSimpleCycle Hstar C' →
      C'.length ≤ Cstar.length ∧
      (C'.length = Cstar.length →
        Nat.card (Hstar.induce ((Cstar.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent ≤
          Nat.card (Hstar.induce ((C'.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent) := by
    intro C' hC'
    have hchain_lift : ∀ (L : List ↥(Vstar : Set α)), (∀ u ∈ L, u ≠ r₀S) →
        L.IsChain Hstar.Adj → (L.map Subtype.val).IsChain H.Adj := by
      intro L; induction L with
      | nil => intro _ _; exact List.isChain_nil
      | cons a t ih =>
        intro hner hL
        cases t with
        | nil => exact List.isChain_singleton _
        | cons b s =>
          have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hL
          have har : a.1 ≠ r₀ := fun h => hner a List.mem_cons_self (Subtype.ext h)
          have hbr : b.1 ≠ r₀ := fun h => hner b (List.mem_cons_of_mem _ List.mem_cons_self) (Subtype.ext h)
          have habH : H.Adj a.1 b.1 := by
            change (if a.1 = r₀ then _ else if b.1 = r₀ then _ else H.Adj a.1 b.1) at hab
            simpa only [har, hbr, ↓reduceIte] using hab
          exact List.isChain_cons_cons.mpr ⟨habH, ih (fun u hu => hner u (List.mem_cons_of_mem _ hu)) hrest⟩
    by_cases hr₀_in : r₀S ∈ C'
    · obtain ⟨M, hMcyc, hMmem, hMlen⟩ := rotate_cycle_at_mem hC' hr₀_in
      have hMne : M ≠ [] := by intro h0; have := hMcyc.1; rw [h0] at this; simp at this
      have hMlen2 : 2 ≤ M.length := by have := hMcyc.1; simp at this; omega
      have hMnd : M.Nodup := (List.nodup_cons.mp hMcyc.2.1).2
      have hr₀_notM : r₀S ∉ M := (List.nodup_cons.mp hMcyc.2.1).1
      have hM_notR : ∀ u ∈ M, u.1 ∉ R := fun u hu => hr₀_notR_of_ne u (fun h => hr₀_notM (h ▸ hu))
      have hMch_H : (M.map Subtype.val).IsChain H.Adj :=
        hchain_lift M (fun u hu h => hr₀_notM (h ▸ hu)) (by
          cases M with
          | nil => exact (hMne rfl).elim
          | cons _ _ => exact (List.isChain_cons_cons.mp hMcyc.2.2.1).2)
      let a := (M.head hMne).1
      let b := (M.getLast hMne).1
      have haA : a ∈ A := by
        have hadj : Hstar.Adj r₀S (M.head hMne) := by
          have haux : ∀ (L : List ↥(Vstar : Set α)) (hL : L ≠ []), (r₀S :: L).IsChain Hstar.Adj → Hstar.Adj r₀S (L.head hL) := by
            intro L hL hch; cases L with
            | nil => exact (hL rfl).elim
            | cons _ _ => exact (List.isChain_cons_cons.mp hch).1
          exact haux M hMne hMcyc.2.2.1
        exact (hr₀_adj_star _).mp hadj
      have hbA : b ∈ A := by
        have hadj : Hstar.Adj (M.getLast hMne) r₀S := by
          have := hMcyc.2.2.2 (List.cons_ne_nil r₀S M)
          rwa [List.getLast_cons hMne, List.head_cons] at this
        exact (hr₀_adj_star _).mp hadj.symm
      have hMval_ne : M.map Subtype.val ≠ [] := fun h => hMne (List.map_eq_nil_iff.mp h)
      have hMval_h : (M.map Subtype.val).head hMval_ne = a := List.head_map ..
      have hMval_l : (M.map Subtype.val).getLast hMval_ne = b := List.getLast_map ..
      have hMval_nd : (M.map Subtype.val).Nodup := hMnd.map Subtype.val_injective
      have hR_notMval : ∀ r ∈ R, r ∉ M.map Subtype.val := fun r hr hm => by
        obtain ⟨u, huM, hur⟩ := List.mem_map.mp hm; exact hM_notR u huM (hur ▸ hr)
      by_cases hdiff : ∃ ra ∈ R, ∃ rb ∈ R, ra ≠ rb ∧ H.Adj a ra ∧ H.Adj b rb
      · obtain ⟨ra, hraR, rb, hrbR, hrab, hara, hbrb⟩ := hdiff
        let Cbig := rb :: ra :: M.map Subtype.val
        have hCbig : IsSimpleCycle H Cbig := by
          refine ⟨by simp [Cbig]; omega,
            List.nodup_cons.mpr ⟨fun hm => by
              rcases List.mem_cons.mp hm with h1 | h2
              · exact hrab h1.symm
              · exact hR_notMval rb hrbR h2,
              List.nodup_cons.mpr ⟨hR_notMval ra hraR, hMval_nd⟩⟩, ?_, ?_⟩
          · refine List.isChain_cons_cons.mpr ⟨hR_clique rb hrbR ra hraR hrab.symm,
              isChain_append_adj_of (List.isChain_singleton ra) hMch_H ?_⟩
            intro _ _; rw [List.getLast_singleton, hMval_h]; exact hara.symm
          · intro _
            rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hMval_ne, List.head_cons, hMval_l]
            exact hbrb
        have hle := hmax Cbig hCbig
        simp only [Cbig, List.length_cons, List.length_map] at hle
        have hlt : C'.length < Cstar.length := by
          rw [hCstar_len]; simp only [List.length_cons] at hMlen; omega
        exact ⟨by omega, fun _ => by omega⟩
      · push Not at hdiff
        obtain ⟨r₁, hr₁R, har₁⟩ := (Finset.mem_filter.mp haA).2
        obtain ⟨r₂, hr₂R, hbr₂⟩ := (Finset.mem_filter.mp hbA).2
        have hr12 : r₁ = r₂ := by by_contra hne; exact hdiff r₁ hr₁R r₂ hr₂R hne har₁ hbr₂
        have hbr₁ : H.Adj b r₁ := hr12 ▸ hbr₂
        let Ctilde := r₁ :: M.map Subtype.val
        have hCtilde : IsSimpleCycle H Ctilde := by
          refine ⟨by simp [Ctilde]; omega, List.nodup_cons.mpr ⟨hR_notMval r₁ hr₁R, hMval_nd⟩, ?_, ?_⟩
          · refine isChain_append_adj_of (List.isChain_singleton r₁) hMch_H ?_
            intro _ _; rw [List.getLast_singleton, hMval_h]; exact har₁.symm
          · intro _
            rw [List.getLast_cons hMval_ne, List.head_cons, hMval_l]; exact hbr₁
        have hCt_len : Ctilde.length = C'.length := by
          simp only [Ctilde, List.length_cons, List.length_map]
          simp only [List.length_cons] at hMlen; omega
        have hle : C'.length ≤ Cstar.length := by rw [hCstar_len, ← hCt_len]; exact hmax Ctilde hCtilde
        refine ⟨hle, fun hlen_eq => ?_⟩
        rw [hCstar_comp_eq]
        by_contra hlt_comp; push Not at hlt_comp
        let GC' := Hstar.induce ((C'.toFinset : Set ↥(Vstar : Set α))ᶜ)
        let GCt := H.induce ((Ctilde.toFinset : Set α)ᶜ)
        have : Finite GC'.ConnectedComponent := Finite.of_surjective GC'.connectedComponentMk Quot.exists_rep
        have : Finite GCt.ConnectedComponent := Finite.of_surjective GCt.connectedComponentMk Quot.exists_rep
        have hC'mem_eq : ∀ u : ↥(Vstar : Set α), u ∈ C' ↔ u = r₀S ∨ u ∈ M := fun u => by
          rw [← hMmem u, List.mem_cons]
        have hnotC'_notR : ∀ u : ↥((C'.toFinset : Set ↥(Vstar : Set α))ᶜ), u.1.1 ∉ R := fun u =>
          hr₀_notR_of_ne u.1 (fun h => u.2 (List.mem_toFinset.mpr ((hC'mem_eq u.1).mpr (Or.inl h))))
        have hnotC'_notCt : ∀ u : ↥((C'.toFinset : Set ↥(Vstar : Set α))ᶜ), u.1.1 ∉ Ctilde := fun u hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hnotC'_notR u (h1 ▸ hr₁R)
          · obtain ⟨w, hwM, hwu⟩ := List.mem_map.mp h2
            exact u.2 (List.mem_toFinset.mpr ((hC'mem_eq u.1).mpr (Or.inr (Subtype.ext hwu ▸ hwM))))
        have hnotCt_cases : ∀ x : ↥((Ctilde.toFinset : Set α)ᶜ),
            x.1 ∈ R.erase r₁ ∨ ∃ u : ↥((C'.toFinset : Set ↥(Vstar : Set α))ᶜ), u.1.1 = x.1 := by
          intro x
          by_cases hxR : x.1 ∈ R
          · left; exact Finset.mem_erase.mpr ⟨fun h => x.2 (List.mem_toFinset.mpr (h ▸ List.mem_cons_self)), hxR⟩
          · right
            let xu : ↥(Vstar : Set α) := ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxR⟩)⟩
            have hxu_notC' : xu ∉ C'.toFinset := by
              rw [List.mem_toFinset, hC'mem_eq]
              rintro (h1 | h2)
              · exact hxR ((congrArg Subtype.val h1) ▸ hr₀R)
              · exact x.2 (List.mem_toFinset.mpr (List.mem_cons_of_mem r₁ (List.mem_map.mpr ⟨xu, h2, rfl⟩)))
            exact ⟨⟨xu, by simpa using hxu_notC'⟩, rfl⟩
        let ιV : ↥((C'.toFinset : Set ↥(Vstar : Set α))ᶜ) → ↥((Ctilde.toFinset : Set α)ᶜ) :=
          fun u => ⟨u.1.1, by simpa using hnotC'_notCt u⟩
        have hι_adj : ∀ u w, GC'.Adj u w → GCt.Adj (ιV u) (ιV w) := by
          intro u w huw
          have hur : u.1.1 ≠ r₀ := fun h => hnotC'_notR u (h ▸ hr₀R)
          have hwr : w.1.1 ≠ r₀ := fun h => hnotC'_notR w (h ▸ hr₀R)
          change (if u.1.1 = r₀ then _ else if w.1.1 = r₀ then _ else H.Adj u.1.1 w.1.1) at huw
          exact show H.Adj u.1.1 w.1.1 by simpa only [hur, hwr, ↓reduceIte] using huw
        have hι_reach : ∀ {u w}, GC'.Reachable u w → GCt.Reachable (ιV u) (ιV w) := by
          intro u w ⟨p⟩; induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y _ hxy _ ih => exact (hι_adj x y hxy).reachable.trans ih
        let ιC : GC'.ConnectedComponent → GCt.ConnectedComponent :=
          Quot.lift (fun u => GCt.connectedComponentMk (ιV u))
            (fun _ _ hr => ConnectedComponent.eq.mpr (hι_reach hr))
        have hCt_lenC : Ctilde.length = C.length := by rw [hCt_len, hlen_eq, hCstar_len]
        have hCt_min := hminComp Ctilde hCtilde hCt_lenC
        by_cases hR1 : (R.erase r₁).Nonempty
        · obtain ⟨r₂', hr₂'⟩ := hR1
          have hr₂'R : r₂' ∈ R := (Finset.mem_erase.mp hr₂').2
          have hr₂'ne : r₂' ≠ r₁ := (Finset.mem_erase.mp hr₂').1
          have hr₂'_notCt : r₂' ∉ Ctilde := fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hr₂'ne h1
            · exact hR_notMval r₂' hr₂'R h2
          by_cases hedge : ∃ r ∈ R.erase r₁, ∃ u : ↥((C'.toFinset : Set ↥(Vstar : Set α))ᶜ), H.Adj r u.1.1
          · obtain ⟨r_b, hrb, u_b, hrub⟩ := hedge
            have hrbR : r_b ∈ R := (Finset.mem_erase.mp hrb).2
            have hrb_notCt : r_b ∉ Ctilde := fun hm => by
              rcases List.mem_cons.mp hm with h1 | h2
              · exact (Finset.mem_erase.mp hrb).1 h1
              · exact hR_notMval r_b hrbR h2
            have hsurj : Function.Surjective ιC := fun c => by
              rcases Quot.exists_rep c with ⟨x, rfl⟩
              rcases hnotCt_cases x with hxR' | ⟨u, hu_eq⟩
              · refine ⟨GC'.connectedComponentMk u_b, ?_⟩
                change GCt.connectedComponentMk (ιV u_b) = GCt.connectedComponentMk x
                apply ConnectedComponent.eq.mpr
                have hstep1 : GCt.Adj (ιV u_b) ⟨r_b, by simpa using hrb_notCt⟩ := hrub.symm
                by_cases hxr : r_b = x.1
                · exact (Subtype.ext hxr : (⟨r_b, by simpa using hrb_notCt⟩ : ↥((Ctilde.toFinset : Set α)ᶜ)) = x) ▸ hstep1.reachable
                · have hstep2 : GCt.Adj ⟨r_b, by simpa using hrb_notCt⟩ x :=
                    hR_clique r_b hrbR x.1 (Finset.mem_erase.mp hxR').2 hxr
                  exact hstep1.reachable.trans hstep2.reachable
              · exact ⟨GC'.connectedComponentMk u, congrArg GCt.connectedComponentMk (Subtype.ext hu_eq : ιV u = x)⟩
            have hle_c := Nat.card_le_card_of_surjective ιC hsurj
            change Nat.card GC'.ConnectedComponent < _ at hlt_comp
            change _ ≤ Nat.card GCt.ConnectedComponent at hCt_min
            omega
          · push Not at hedge
            let fOpt : Option GC'.ConnectedComponent → GCt.ConnectedComponent
              | none => GCt.connectedComponentMk ⟨r₂', by simpa using hr₂'_notCt⟩
              | some c => ιC c
            have hsurj : Function.Surjective fOpt := fun c => by
              rcases Quot.exists_rep c with ⟨x, rfl⟩
              rcases hnotCt_cases x with hxR' | ⟨u, hu_eq⟩
              · refine ⟨none, ?_⟩
                change GCt.connectedComponentMk ⟨r₂', by simpa using hr₂'_notCt⟩ = GCt.connectedComponentMk x
                apply ConnectedComponent.eq.mpr
                by_cases hxr : r₂' = x.1
                · exact (Subtype.ext hxr : (⟨r₂', by simpa using hr₂'_notCt⟩ : ↥((Ctilde.toFinset : Set α)ᶜ)) = x) ▸
                    SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (G := GCt)
                    (hR_clique r₂' hr₂'R x.1 (Finset.mem_erase.mp hxR').2 hxr)
              · exact ⟨some (GC'.connectedComponentMk u), congrArg GCt.connectedComponentMk (Subtype.ext hu_eq : ιV u = x)⟩
            have hle_opt : Nat.card GCt.ConnectedComponent ≤ Nat.card GC'.ConnectedComponent + 1 := by
              have h1 := Nat.card_le_card_of_surjective fOpt hsurj
              let := Fintype.ofFinite GC'.ConnectedComponent
              let := Fintype.ofFinite GCt.ConnectedComponent
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at h1
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact h1
            have hcomp_eq' : Nat.card GCt.ConnectedComponent =
                Nat.card (H.induce ((C.toFinset : Set α)ᶜ)).ConnectedComponent := by
              change Nat.card GC'.ConnectedComponent < _ at hlt_comp
              change _ ≤ Nat.card GCt.ConnectedComponent at hCt_min
              omega
            have hsub_R' : compOut H Ctilde r₂' ⊆ R.erase r₁ := by
              intro w hw
              unfold compOut at hw
              obtain ⟨_, hwCt, ⟨p⟩⟩ := (Finset.mem_filter.mp hw).2
              have hstay : ∀ {x y : ↥((Ctilde.toFinset : Set α)ᶜ)} (q : GCt.Walk x y),
                  x.1 ∈ R.erase r₁ → y.1 ∈ R.erase r₁ := by
                intro x y q; induction q with
                | nil => intro hx; exact hx
                | @cons x₁ y₁ _ hxy _ ih =>
                  intro hx₁
                  rcases hnotCt_cases y₁ with hyR' | ⟨u, hu_eq⟩
                  · exact ih hyR'
                  · exact (hedge x₁.1 hx₁ u (hu_eq.symm ▸ hxy)).elim
              exact hstay p hr₂'
            have hle_sz := hminSize Ctilde hCtilde hCt_lenC hcomp_eq' r₂' hr₂'_notCt
            have hcard_R' : (R.erase r₁).card = R.card - 1 := Finset.card_erase_of_mem hr₁R
            have hpos_R : 1 ≤ R.card := Finset.card_pos.mpr ⟨r₁, hr₁R⟩
            have hsub_le := Finset.card_le_card hsub_R'
            dsimp only [R] at hcard_R' hpos_R hsub_le
            omega
        · have hsurj : Function.Surjective ιC := fun c => by
            rcases Quot.exists_rep c with ⟨x, rfl⟩
            rcases hnotCt_cases x with hxR' | ⟨u, hu_eq⟩
            · exact (hR1 ⟨x.1, hxR'⟩).elim
            · exact ⟨GC'.connectedComponentMk u, congrArg GCt.connectedComponentMk (Subtype.ext hu_eq : ιV u = x)⟩
          have hle_c := Nat.card_le_card_of_surjective ιC hsurj
          change Nat.card GC'.ConnectedComponent < _ at hlt_comp
          change _ ≤ Nat.card GCt.ConnectedComponent at hCt_min
          omega
    · have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by have := hC'.1; omega)
      have hC'val_cyc : IsSimpleCycle H (C'.map Subtype.val) := by
        refine ⟨by simp [hC'.1], hC'.2.1.map Subtype.val_injective,
          hchain_lift C' (fun u hu h => hr₀_in (h ▸ hu)) hC'.2.2.1, fun _ => ?_⟩
        have hcl' := hC'.2.2.2 hC'ne
        have hlr : (C'.getLast hC'ne).1 ≠ r₀ := fun h => hr₀_in ((Subtype.ext h : C'.getLast hC'ne = r₀S) ▸ List.getLast_mem hC'ne)
        have hhr : (C'.head hC'ne).1 ≠ r₀ := fun h => hr₀_in ((Subtype.ext h : C'.head hC'ne = r₀S) ▸ List.head_mem hC'ne)
        rw [List.getLast_map, List.head_map]
        change (if (C'.getLast hC'ne).1 = r₀ then _ else if (C'.head hC'ne).1 = r₀ then _ else H.Adj _ _) at hcl'
        simpa only [hlr, hhr, ↓reduceIte] using hcl'
      have hle : C'.length ≤ Cstar.length := by
        have h1 := hmax (C'.map Subtype.val) hC'val_cyc
        rw [List.length_map] at h1; rw [hCstar_len]; exact h1
      refine ⟨hle, fun hlen_eq => ?_⟩
      rw [hCstar_comp_eq, hcomp_eq C'.toFinset (by simpa using hr₀_in)]
      have himg : C'.toFinset.image Subtype.val = (C'.map Subtype.val).toFinset := by ext x; simp
      rw [himg]
      exact hminComp (C'.map Subtype.val) hC'val_cyc (by simp [hlen_eq, hCstar_len])
  exact ⟨Hstar, Cstar, r₀S, w₀S, rfl, rfl, hCstar_cyc, hCstar_len, hCstar_mem, hr₀_not_Cstar,
    hw₀_univ_star, hr₀_adj_star, hα_star, hcomp_eq, hstar_ext⟩

/-! ### Section 3: Linear Path Graph `G* = H* - {w₀}` & Woodall Black-Box Package -/

/-- Helper: given a `Woodall` cycle `C' = w₀S :: P'.map emb` with `X = Astar`, extract the exact
segment properties of `splitByX X_G P'`. -/
private lemma woodall_segments_of_cycle
    {α : Type*} [Fintype α] [DecidableEq α]
    {Vstar V_G : Finset α}
    {Hstar : SimpleGraph ↥(Vstar : Set α)}
    {emb : ↥(V_G : Set α) → ↥(Vstar : Set α)} (hemb_inj : Function.Injective emb)
    {w₀S r₀S : ↥(Vstar : Set α)} (hemb_ne_w₀ : ∀ u, emb u ≠ w₀S)
    {v : ↥(V_G : Set α)} (hv_emb : emb v = r₀S)
    {X_G : Finset ↥(V_G : Set α)} {k : ℕ} (hk2 : 2 ≤ k) (hXG_card : X_G.card = k)
    {P' : List ↥(V_G : Set α)} (hP'nd : P'.Nodup) (hP'2 : 2 ≤ P'.length)
    (hXG_sub : X_G ⊆ P'.toFinset)
    (hC'cyc : IsSimpleCycle Hstar (w₀S :: P'.map emb))
    (hW_closed : ∀ u ∈ insert r₀S (hopY Hstar (w₀S :: P'.map emb) r₀S (w₀S :: P'.map emb).length),
      ∀ w, Hstar.Adj u w → w ∈ insert w₀S (X_G.image emb))
    (hW_noConsec : ∀ u ∈ insert w₀S (X_G.image emb), cycSucc (w₀S :: P'.map emb) u ∉ insert w₀S (X_G.image emb))
    (hXK_eq : hopX Hstar (w₀S :: P'.map emb) r₀S (w₀S :: P'.map emb).length = insert w₀S (X_G.image emb))
    (hW_succ : Hstar.IsIndepSet (↑(insert r₀S ((insert w₀S (X_G.image emb)).image (cycSucc (w₀S :: P'.map emb)))) : Set ↥(Vstar : Set α)))
    (hW_pred : Hstar.IsIndepSet (↑(insert r₀S ((insert w₀S (X_G.image emb)).image (cycPred (w₀S :: P'.map emb)))) : Set ↥(Vstar : Set α))) :
    let G := Hstar.comap emb
    let Ts := splitByX X_G P'
    let xs := P'.filter (fun u => decide (u ∈ X_G))
    xs.length = k ∧
    Ts.length = k + 1 ∧
    (∀ T ∈ Ts, T ≠ []) ∧
    (∀ T ∈ Ts, ∀ u, T = [u] → ∀ w, G.Adj u w → w ∈ X_G) ∧
    (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.head hT) →
            (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.head hT) → ¬G.Adj a b) ∧
    (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.getLast hT) →
            (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.getLast hT) → ¬G.Adj a b) := by
  classical
  intro G Ts xs
  let C' := w₀S :: P'.map emb
  let Astar : Finset ↥(Vstar : Set α) := insert w₀S (X_G.image emb)
  have hP'ne : P' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP'mne : P'.map emb ≠ [] := fun h => hP'ne (List.map_eq_nil_iff.mp h)
  have hxs_nd : xs.Nodup := hP'nd.filter _
  have hxs_set : xs.toFinset = X_G := by
    ext u; simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hu => ⟨List.mem_toFinset.mp (hXG_sub hu), hu⟩⟩
  have hxs_len : xs.length = k := by
    rw [← List.toFinset_card_of_nodup hxs_nd, hxs_set, hXG_card]
  have hTs_len : Ts.length = k + 1 := by rw [splitByX_length, hxs_len]
  have hP'eq : interleave Ts xs = P' := interleave_splitByX X_G P'
  have hxs_in : ∀ x ∈ xs, x ∈ X_G := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have htake1 : ∀ (L : List (List ↥(V_G : Set α))) (h0 : 0 < L.length), L.take 1 = [L[0]] := by
    intro L h0; cases L with | nil => simp at h0 | cons _ _ => simp
  -- Every segment `T ∈ Ts` is nonempty!
  have hTs_ne : ∀ T ∈ Ts, T ≠ [] := by
    intro T hT hTnil
    obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.mp hT
    have hTi_nil : Ts[i] = [] := hTi.trans hTnil
    by_cases hi0 : i = 0
    · have hxs_pos : 0 < xs.length := by omega
      have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) hxs_pos
      rw [hP'eq, htake1 Ts (by omega)] at hsplit
      have hT0nil : Ts[0]'(by omega) = [] := by subst hi0; exact hTi_nil
      have hP'head : P'.head hP'ne = xs[0] := by
        have : P' = xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
          simpa [hT0nil, interleave] using hsplit
        simp [this]
      have hsucc_eq : cycSucc C' w₀S = emb xs[0] := by
        rw [(cycSucc_pred_head_cons hC'cyc.2.1 hP'mne).1, List.head_map, hP'head]
      exact hW_noConsec w₀S (Finset.mem_insert_self w₀S _)
        (hsucc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨xs[0], hxs_in _ (List.getElem_mem hxs_pos), rfl⟩))
    · by_cases hik : i = xs.length
      · have hkm1 : xs.length - 1 < xs.length := by omega
        have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) hkm1
        rw [hP'eq, show xs.length - 1 + 1 = xs.length by omega] at hsplit
        have hdrop_k : Ts.drop xs.length = [Ts[xs.length]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega : xs.length < Ts.length), List.drop_eq_nil_of_le (by omega)]
        have hdrop_xs : xs.drop xs.length = [] := List.drop_eq_nil_of_le le_rfl
        have hTknil : Ts[xs.length]'(by omega) = [] := by subst hik; exact hTi_nil
        have hP'eq2 : P' = interleave (Ts.take xs.length) (xs.take (xs.length - 1)) ++ [xs[xs.length - 1]] := by
          rw [hdrop_k, hdrop_xs, hTknil] at hsplit; simpa [interleave] using hsplit
        have hP'last : P'.getLast hP'ne = xs[xs.length - 1] := by simp [hP'eq2]
        have hpred_eq : cycPred C' w₀S = emb xs[xs.length - 1] := by
          rw [(cycSucc_pred_head_cons hC'cyc.2.1 hP'mne).2, List.getLast_map, hP'last]
        have hsucc_eq : cycSucc C' (emb xs[xs.length - 1]) = w₀S := by
          rw [← hpred_eq, cycSucc_cycPred hC'cyc.2.1 (by have := hC'cyc.1; omega) List.mem_cons_self]
        exact hW_noConsec (emb xs[xs.length - 1])
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨xs[xs.length - 1], hxs_in _ (List.getElem_mem hkm1), rfl⟩))
          (by rw [show cycSucc (w₀S :: P'.map emb) (emb xs[xs.length - 1]) = w₀S from hsucc_eq]; exact Finset.mem_insert_self w₀S _)
      · have him1 : i - 1 < xs.length := by omega
        have hi_xs : i < xs.length := by omega
        have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) him1
        rw [hP'eq, show i - 1 + 1 = i by omega, List.drop_eq_getElem_cons hi, hTi_nil,
          List.drop_eq_getElem_cons hi_xs] at hsplit
        simp only [interleave, List.nil_append] at hsplit
        have hC'eq : C' = w₀S :: ((interleave (Ts.take i) (xs.take (i - 1))).map emb ++
            emb xs[i - 1] :: (emb xs[i] :: (interleave (Ts.drop (i + 1)) (xs.drop (i + 1))).map emb)) := by
          simp only [C']; rw [hsplit]; simp
        have hnd' : (w₀S :: ((interleave (Ts.take i) (xs.take (i - 1))).map emb ++
            emb xs[i - 1] :: (emb xs[i] :: (interleave (Ts.drop (i + 1)) (xs.drop (i + 1))).map emb))).Nodup := by
          rw [← hC'eq]; exact hC'cyc.2.1
        have hsucc_eq := (cycSucc_cons_mem_split hnd').1 (List.cons_ne_nil _ _)
        rw [← hC'eq, List.head_cons] at hsucc_eq
        exact hW_noConsec (emb xs[i - 1])
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨xs[i - 1], hxs_in _ (List.getElem_mem him1), rfl⟩))
          (by rw [show cycSucc (w₀S :: P'.map emb) (emb xs[i - 1]) = emb xs[i] from hsucc_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨xs[i], hxs_in _ (List.getElem_mem hi_xs), rfl⟩))
  -- Identify `cycSucc C'` of separator before `Ts[i]` as `emb (Ts[i].head)`, and `cycPred C'` of separator after `Ts[i]` as `emb (Ts[i].getLast)`.
  have hhead_is_succ : ∀ (i : ℕ) (hi : i < Ts.length) (hTi : Ts[i] ≠ []),
      ∃ a ∈ Astar, cycSucc C' a = emb (Ts[i].head hTi) := by
    intro i hi hTi
    by_cases hi0 : i = 0
    · subst hi0
      have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) (by omega : 0 < xs.length)
      rw [hP'eq, htake1 Ts (by omega)] at hsplit
      have hP'eq2 : P' = Ts[0] ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1) := by
        simpa [interleave] using hsplit
      have hP'h : P'.head hP'ne = Ts[0].head hTi := by
        have h1 : (Ts[0] ++ xs[0] :: interleave (Ts.drop 1) (xs.drop 1)).head
            (List.append_ne_nil_of_left_ne_nil hTi _) = Ts[0].head hTi := List.head_append_of_ne_nil hTi
        simpa only [← hP'eq2] using h1
      refine ⟨w₀S, Finset.mem_insert_self w₀S _, ?_⟩
      rw [(cycSucc_pred_head_cons hC'cyc.2.1 hP'mne).1, List.head_map, hP'h]
    · have him1 : i - 1 < xs.length := by omega
      have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) him1
      rw [hP'eq, show i - 1 + 1 = i by omega] at hsplit
      let L := interleave (Ts.take i) (xs.take (i - 1))
      let R := interleave (Ts.drop i) (xs.drop i)
      have hRhead : ∃ hR : R ≠ [], R.head hR = Ts[i].head hTi := by
        have hdropT : Ts.drop i = Ts[i] :: Ts.drop (i + 1) := List.drop_eq_getElem_cons hi
        by_cases hik : i < xs.length
        · have hdropX : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hik
          have hReq : R = Ts[i] ++ xs[i] :: interleave (Ts.drop (i + 1)) (xs.drop (i + 1)) := by
            simp only [R, hdropT, hdropX, interleave]
          exact ⟨by rw [hReq]; exact List.append_ne_nil_of_left_ne_nil hTi _,
            by simp only [hReq, List.head_append_of_ne_nil hTi]⟩
        · have hReq : R = Ts[i] := by
            simp only [R, hdropT, List.drop_eq_nil_of_le (by omega : Ts.length ≤ i + 1),
              List.drop_eq_nil_of_le (by omega : xs.length ≤ i), interleave]
          exact ⟨hReq.symm ▸ hTi, by simp [hReq]⟩
      obtain ⟨hRne, hRh⟩ := hRhead
      have hC'eq : C' = w₀S :: (L.map emb ++ emb xs[i - 1] :: R.map emb) := by
        simp only [C']; rw [hsplit]; simp [L, R]
      have hRmne : R.map emb ≠ [] := fun h => hRne (List.map_eq_nil_iff.mp h)
      have hnd' : (w₀S :: (L.map emb ++ emb xs[i - 1] :: R.map emb)).Nodup := by
        rw [← hC'eq]; exact hC'cyc.2.1
      have hsucc := (cycSucc_cons_mem_split hnd').1 hRmne
      rw [← hC'eq, List.head_map, hRh] at hsucc
      exact ⟨emb xs[i - 1], Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨xs[i - 1], hxs_in _ (List.getElem_mem him1), rfl⟩), hsucc⟩
  have hlast_is_pred : ∀ (i : ℕ) (hi : i < Ts.length) (hTi : Ts[i] ≠ []),
      ∃ a ∈ Astar, cycPred C' a = emb (Ts[i].getLast hTi) := by
    intro i hi hTi
    by_cases hik : i = xs.length
    · have hkm1 : xs.length - 1 < xs.length := by omega
      have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) hkm1
      rw [hP'eq, show xs.length - 1 + 1 = xs.length by omega] at hsplit
      have hdropT : Ts.drop xs.length = [Ts[xs.length]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega : xs.length < Ts.length), List.drop_eq_nil_of_le (by omega)]
      have hP'eq2 : P' = (interleave (Ts.take xs.length) (xs.take (xs.length - 1)) ++ [xs[xs.length - 1]]) ++ Ts[i] := by
        rw [hdropT, List.drop_eq_nil_of_le le_rfl] at hsplit
        simp only [interleave, List.append_assoc, List.singleton_append] at hsplit ⊢
        subst hik; exact hsplit
      have hP'l : P'.getLast hP'ne = Ts[i].getLast hTi := by
        simp only [hP'eq2, List.getLast_append_of_ne_nil _ hTi]
      refine ⟨w₀S, Finset.mem_insert_self w₀S _, ?_⟩
      rw [(cycSucc_pred_head_cons hC'cyc.2.1 hP'mne).2, List.getLast_map, hP'l]
    · have hi_xs : i < xs.length := by omega
      have hsplit := interleave_split_at (Ts := Ts) (xs := xs) (by omega) hi_xs
      rw [hP'eq] at hsplit
      let L := interleave (Ts.take (i + 1)) (xs.take i)
      let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
      have hLlast : ∃ hL : L ≠ [], L.getLast hL = Ts[i].getLast hTi := by
        by_cases hi0 : i = 0
        · subst hi0
          have hLeq : L = Ts[0] := by simp [L, htake1 Ts (by omega), interleave]
          exact ⟨hLeq.symm ▸ hTi, by simp [hLeq]⟩
        · have him1 : i - 1 < (xs.take i).length := by simp; omega
          have hspL := interleave_split_at (Ts := Ts.take (i + 1)) (xs := xs.take i) (by simp; omega) him1
          have htk_drop : (Ts.take (i + 1)).drop i = [Ts[i]] := by
            have hlt : i < (Ts.take (i + 1)).length := by simp; omega
            rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by simp), List.getElem_take]
          have hLeq : L = (interleave ((Ts.take (i + 1)).take i) ((xs.take i).take (i - 1)) ++ [(xs.take i)[i - 1]]) ++ Ts[i] := by
            dsimp only [L]; rw [hspL, show i - 1 + 1 = i by omega, htk_drop, List.drop_eq_nil_of_le (by simp)]
            simp [interleave]
          exact ⟨by rw [hLeq]; exact List.append_ne_nil_of_right_ne_nil _ hTi,
            by simp only [hLeq, List.getLast_append_of_ne_nil _ hTi]⟩
      obtain ⟨hLne, hLl⟩ := hLlast
      have hC'eq : C' = w₀S :: (L.map emb ++ emb xs[i] :: R.map emb) := by
        simp only [C']; rw [hsplit]; simp [L, R]
      have hLmne : L.map emb ≠ [] := fun h => hLne (List.map_eq_nil_iff.mp h)
      have hnd' : (w₀S :: (L.map emb ++ emb xs[i] :: R.map emb)).Nodup := by
        rw [← hC'eq]; exact hC'cyc.2.1
      have hpred := (cycSucc_cons_mem_split hnd').2 hLmne
      rw [← hC'eq, List.getLast_map, hLl] at hpred
      exact ⟨emb xs[i], Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨xs[i], hxs_in _ (List.getElem_mem hi_xs), rfl⟩), hpred⟩
  have hsing : ∀ T ∈ Ts, ∀ u, T = [u] → ∀ w, G.Adj u w → w ∈ X_G := by
    intro T hT u hTu w huw
    obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.mp hT
    have hTi_u : Ts[i] = [u] := hTi.trans hTu
    have hTine : Ts[i] ≠ [] := by rw [hTi_u]; exact List.cons_ne_nil _ _
    obtain ⟨a₁, ha₁A, ha₁succ⟩ := hhead_is_succ i hi hTine
    obtain ⟨a₂, ha₂A, ha₂pred⟩ := hlast_is_pred i hi hTine
    rw [show Ts[i].head hTine = u by simp [hTi_u]] at ha₁succ
    rw [show Ts[i].getLast hTine = u by simp [hTi_u]] at ha₂pred
    have huC' : emb u ∈ C' := List.mem_cons_of_mem w₀S (List.mem_map.mpr
      ⟨u, hP'eq ▸ (mem_interleave (by omega) u).mpr (Or.inl ⟨T, hT, hTu.symm ▸ List.mem_cons_self⟩), rfl⟩)
    have hAsubC' : ∀ a ∈ Astar, a ∈ C' := fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | h2
      · exact List.mem_cons_self
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
        exact List.mem_cons_of_mem w₀S (List.mem_map.mpr ⟨x, List.mem_toFinset.mp (hXG_sub hx), rfl⟩)
    have hpred_u : cycPred C' (emb u) = a₁ := by
      rw [← ha₁succ, cycPred_cycSucc hC'cyc.2.1 (by have := hC'cyc.1; omega) (hAsubC' a₁ ha₁A)]
    have hsucc_u : cycSucc C' (emb u) = a₂ := by
      rw [← ha₂pred, cycSucc_cycPred hC'cyc.2.1 (by have := hC'cyc.1; omega) (hAsubC' a₂ ha₂A)]
    have huY : emb u ∈ hopY Hstar C' r₀S C'.length := by
      have hC'3 : 3 ≤ C'.length := hC'cyc.1
      have hK1 : C'.length = (C'.length - 1) + 1 := by omega
      rw [show hopY Hstar C' r₀S C'.length = hopY Hstar C' r₀S ((C'.length - 1) + 1) by rw [← hK1],
        mem_hopY_succ, ← hK1, hXK_eq, hpred_u, hsucc_u]
      exact ⟨huC', ha₁A, ha₂A⟩
    have hwA : emb w ∈ Astar := hW_closed (emb u) (Finset.mem_insert_of_mem huY) (emb w) huw
    rcases Finset.mem_insert.mp hwA with h1 | h2
    · exact (hemb_ne_w₀ w h1).elim
    · obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp h2
      exact hemb_inj hxw ▸ hx
  have hIplus : ∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.head hT) →
      (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.head hT) → ¬G.Adj a b := by
    intro a b ha hb hab
    have hmem : ∀ z, (z = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], z = T.head hT) →
        emb z ∈ insert r₀S (Astar.image (cycSucc C')) := by
      intro z hz
      rcases hz with rfl | ⟨T, hT, hTne, rfl⟩
      · rw [hv_emb]; exact Finset.mem_insert_self r₀S _
      · obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.mp hT
        obtain ⟨x, hxA, hxsucc⟩ := hhead_is_succ i hi (hTi ▸ hTne)
        have heq : T.head hTne = Ts[i].head (hTi ▸ hTne) := by subst hTi; rfl
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hxA, hxsucc.trans (congrArg emb heq.symm)⟩)
    exact hW_succ (hmem a ha) (hmem b hb) (fun h => hab.ne (hemb_inj h)) hab
  have hIminus : ∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.getLast hT) →
      (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.getLast hT) → ¬G.Adj a b := by
    intro a b ha hb hab
    have hmem : ∀ z, (z = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], z = T.getLast hT) →
        emb z ∈ insert r₀S (Astar.image (cycPred C')) := by
      intro z hz
      rcases hz with rfl | ⟨T, hT, hTne, rfl⟩
      · rw [hv_emb]; exact Finset.mem_insert_self r₀S _
      · obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.mp hT
        obtain ⟨x, hxA, hxpred⟩ := hlast_is_pred i hi (hTi ▸ hTne)
        have heq : T.getLast hTne = Ts[i].getLast (hTi ▸ hTne) := by subst hTi; rfl
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hxA, hxpred.trans (congrArg emb heq.symm)⟩)
    exact hW_pred (hmem a ha) (hmem b hb) (fun h => hab.ne (hemb_inj h)) hab
  exact ⟨hxs_len, hTs_len, hTs_ne, hsing, hIplus, hIminus⟩

/-- **Contracted Linear Woodall Setup (Modules 1 & 2 of Target B)**:
From a non-Hamiltonian `1`-tough finite graph `H` with `3 ≤ κ(H)`, `α(H) ≤ κ(H) + 1`, and a
universal vertex `w₀`, produces a contracted linear graph `G` on `↥(V_G : Set α)`, an isolated
external vertex `v`, its neighborhood `X_G` (`|X_G| = k ≥ 2`), and a longest chain `P₀` (`v ∉ P₀`)
satisfying all invariants of Modules 1–2 and the full Woodall Black-Box package for EVERY
Hamiltonian path `P'` of `G[P₀.toFinset]`. -/
theorem exists_reduced_linear_setup
    {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α)
    (hκ : 3 ≤ vertexConnectivity H)
    (htough : ∀ S : Finset α, S.Nonempty →
      Nat.card (H.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card)
    (hα : ∀ I : Finset α, H.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity H + 1)
    {w₀ : α} (hw₀ : ∀ u : α, u ≠ w₀ → H.Adj w₀ u)
    (hnotHam : ¬H.IsHamiltonian) :
    ∃ (V_G : Finset α) (G : SimpleGraph ↥(V_G : Set α)) (v : ↥(V_G : Set α))
      (X_G : Finset ↥(V_G : Set α)) (P₀ : List ↥(V_G : Set α)) (k : ℕ),
      2 ≤ k ∧
      X_G.card = k ∧
      (∀ u, G.Adj v u ↔ u ∈ X_G) ∧
      v ∉ P₀ ∧
      P₀.Nodup ∧ P₀.IsChain G.Adj ∧ 2 ≤ P₀.length ∧
      X_G ⊆ P₀.toFinset ∧
      (∀ Q : List ↥(V_G : Set α), Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length) ∧
      (∀ I : Finset ↥(V_G : Set α), G.IsIndepSet (I : Set ↥(V_G : Set α)) → I.card ≤ k + 2) ∧
      (∀ S : Finset ↥(V_G : Set α), v ∉ S →
        Nat.card (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
        (S.card < k → (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).Connected)) ∧
      (∀ (P' : List ↥(V_G : Set α)),
        P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
        let Ts := splitByX X_G P'
        let xs := P'.filter (fun u => decide (u ∈ X_G))
        xs.length = k ∧
        Ts.length = k + 1 ∧
        (∀ T ∈ Ts, T ≠ []) ∧
        (∀ T ∈ Ts, ∀ u, T = [u] → ∀ w, G.Adj u w → w ∈ X_G) ∧
        (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.head hT) →
                (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.head hT) → ¬G.Adj a b) ∧
        (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.getLast hT) →
                (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.getLast hT) → ¬G.Adj a b)) := by
  classical
  obtain ⟨C, r₀, hC, hr₀C, hw₀C, hr₀R, hR_notC, hR_closed, hR_clique, hA_card, hw₀A, hmax, hminComp, hminSize⟩ :=
    exists_extremal_clique_comp H hκ hα hw₀ hnotHam
  let R := compOut H C r₀
  let A := C.toFinset.filter (fun u => ∃ r ∈ R, H.Adj u r)
  let Vstar : Finset α := insert r₀ (Finset.univ \ R)
  have hAsub : A ⊆ C.toFinset := Finset.filter_subset _ _
  obtain ⟨Hstar, Cstar, r₀S, w₀S, hr₀S_val, hw₀S_val, hCstar_cyc, hCstar_len, hCstar_mem, hr₀_not_Cstar,
      hw₀_univ_star, hr₀_adj_star, hα_star, hcomp_eq, hstar_ext⟩ :=
    clique_contraction_invariants H hα hw₀ hC hr₀C hw₀C hr₀R hR_notC hR_closed hR_clique hw₀A hmax hminComp hminSize
  let V_G : Finset α := Vstar.erase w₀
  have hr₀_in_VG : r₀ ∈ V_G := Finset.mem_erase.mpr ⟨fun h => hr₀C (h ▸ hw₀C), Finset.mem_insert_self r₀ _⟩
  let v : ↥(V_G : Set α) := ⟨r₀, hr₀_in_VG⟩
  let emb : ↥(V_G : Set α) → ↥(Vstar : Set α) := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).2⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (show a.1 = b.1 from congrArg (fun x : ↥(Vstar : Set α) => x.1) h)
  have hemb_ne_w₀ : ∀ u : ↥(V_G : Set α), emb u ≠ w₀S := fun u h =>
    (Finset.mem_erase.mp u.2).1 ((congrArg Subtype.val h).trans hw₀S_val)
  have hv_emb : emb v = r₀S := Subtype.ext hr₀S_val.symm
  let G : SimpleGraph ↥(V_G : Set α) := Hstar.comap emb
  let X_G : Finset ↥(V_G : Set α) := Finset.univ.filter (fun u => u.1 ∈ A)
  let k : ℕ := vertexConnectivity H - 1
  have hk2 : 2 ≤ k := by omega
  have hG_adj_v : ∀ u : ↥(V_G : Set α), G.Adj v u ↔ u ∈ X_G := fun u => by
    change Hstar.Adj (emb v) (emb u) ↔ u ∈ X_G
    rw [hv_emb, hr₀_adj_star (emb u)]; simp only [X_G, A, R, Finset.mem_filter, Finset.mem_univ, true_and, emb]
  have hXG_card : X_G.card = k := by
    have himg : X_G.image Subtype.val = A.erase w₀ := by
      ext x; simp only [X_G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨u, huA, rfl⟩; exact ⟨(Finset.mem_erase.mp u.2).1, huA⟩
      · rintro ⟨hxw, hxA⟩
        have hxV : x ∈ Vstar := Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => hR_notC x h (List.mem_toFinset.mp (hAsub hxA))⟩)
        exact ⟨⟨x, Finset.mem_erase.mpr ⟨hxw, hxV⟩⟩, hxA, rfl⟩
    rw [← Finset.card_image_of_injective X_G Subtype.val_injective, himg, Finset.card_erase_of_mem hw₀A, hA_card]
  -- Rotate `Cstar` at `w₀S` to get `w₀S :: P₀star`, pull back to `P₀`!
  obtain ⟨P₀star, hP₀cyc, hP₀mem, hP₀len⟩ := rotate_cycle_at_mem hCstar_cyc ((hCstar_mem w₀S).mpr (hw₀S_val ▸ hw₀C))
  have hw₀_not_P₀star : w₀S ∉ P₀star := (List.nodup_cons.mp hP₀cyc.2.1).1
  let P₀ : List ↥(V_G : Set α) := P₀star.pmap (fun (u : ↥(Vstar : Set α)) hu =>
    ⟨u.1, Finset.mem_erase.mpr ⟨fun (h : u.1 = w₀) => hw₀_not_P₀star ((Subtype.ext (h.trans hw₀S_val.symm) : u = w₀S) ▸ hu), u.2⟩⟩) (fun _ h => h)
  have hP₀_map : P₀.map emb = P₀star :=
    List.ext_getElem (by simp [P₀]) fun i h1 h2 => Subtype.ext (by simp [P₀, emb])
  have hP₀_len2 : 2 ≤ P₀.length := by
    have h1 : 3 ≤ (w₀S :: P₀star).length := hP₀cyc.1
    rw [List.length_cons, ← hP₀_map, List.length_map] at h1; omega
  have hP₀_nd : P₀.Nodup := List.Nodup.of_map emb (hP₀_map.symm ▸ (List.nodup_cons.mp hP₀cyc.2.1).2)
  have hP₀_ch : P₀.IsChain G.Adj := by
    have hch_s : P₀star.IsChain Hstar.Adj := by
      cases h : P₀star with
      | nil => rw [h] at hP₀_map; have := congrArg List.length hP₀_map; simp only [List.length_map, List.length_nil] at this; omega
      | cons _ _ => exact (List.isChain_cons_cons.mp (h ▸ hP₀cyc.2.2.1)).2
    have haux : ∀ (L : List ↥(V_G : Set α)), (L.map emb).IsChain Hstar.Adj → L.IsChain G.Adj := by
      intro L; induction L with
      | nil => intro _; exact List.isChain_nil
      | cons a t ih =>
        intro hL; cases t with
        | nil => exact List.isChain_singleton a
        | cons b s => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hL).1, ih (List.isChain_cons_cons.mp hL).2⟩
    exact haux P₀ (hP₀_map.symm ▸ hch_s)
  have hv_not_P₀ : v ∉ P₀ := fun hvP => by
    have : r₀S ∈ P₀star := hP₀_map ▸ List.mem_map.mpr ⟨v, hvP, hv_emb⟩
    exact hr₀_not_Cstar ((hP₀mem r₀S).mp (List.mem_cons_of_mem w₀S this))
  have hXG_sub_P₀ : X_G ⊆ P₀.toFinset := fun u hu => by
    have huA : u.1 ∈ A := (Finset.mem_filter.mp hu).2
    have huC : emb u ∈ Cstar := (hCstar_mem (emb u)).mpr (List.mem_toFinset.mp (hAsub huA))
    have hu_inP : emb u ∈ P₀star := (List.mem_cons.mp ((hP₀mem (emb u)).mpr huC)).resolve_left (hemb_ne_w₀ u)
    rw [← hP₀_map] at hu_inP
    obtain ⟨w, hwP, hwu⟩ := List.mem_map.mp hu_inP
    exact List.mem_toFinset.mpr (hemb_inj hwu ▸ hwP)
  have hlift_cyc : ∀ Q : List ↥(V_G : Set α), 2 ≤ Q.length → Q.Nodup → Q.IsChain G.Adj →
      IsSimpleCycle Hstar (w₀S :: Q.map emb) := by
    intro Q hQ2 hQnd hQch
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hQmne : Q.map emb ≠ [] := fun h => hQne (List.map_eq_nil_iff.mp h)
    have hQmch : (Q.map emb).IsChain Hstar.Adj := by
      have haux : ∀ (L : List ↥(V_G : Set α)), L.IsChain G.Adj → (L.map emb).IsChain Hstar.Adj := by
        intro L; induction L with
        | nil => intro _; exact List.isChain_nil
        | cons a t ih =>
          intro hL; cases t with
          | nil => exact List.isChain_singleton _
          | cons b s => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hL).1, ih (List.isChain_cons_cons.mp hL).2⟩
      exact haux Q hQch
    refine ⟨by simp; omega, List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨u, _, huw⟩ := List.mem_map.mp hm; exact hemb_ne_w₀ u huw, hQnd.map hemb_inj⟩, ?_, ?_⟩
    · refine isChain_append_adj_of (List.isChain_singleton w₀S) hQmch ?_
      intro _ _; rw [List.getLast_singleton, List.head_map]; exact hw₀_univ_star _ (hemb_ne_w₀ _)
    · intro _
      rw [List.getLast_cons hQmne, List.head_cons, List.getLast_map]
      exact (hw₀_univ_star _ (hemb_ne_w₀ _)).symm
  have hnoLong : ∀ Q : List ↥(V_G : Set α), Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length := by
    intro Q hQnd hQch
    by_cases hQ2 : 2 ≤ Q.length
    · have hle := (hstar_ext (w₀S :: Q.map emb) (hlift_cyc Q hQ2 hQnd hQch)).1
      have hP0eq : P₀.length + 1 = Cstar.length := by
        rw [← hP₀len, List.length_cons, ← hP₀_map, List.length_map]
      simp only [List.length_cons, List.length_map] at hle; omega
    · omega
  have hαG : ∀ I : Finset ↥(V_G : Set α), G.IsIndepSet (I : Set ↥(V_G : Set α)) → I.card ≤ k + 2 := by
    intro I hIind
    have himg : Hstar.IsIndepSet ((I.image emb : Finset ↥(Vstar : Set α)) : Set ↥(Vstar : Set α)) := by
      intro x hx y hy hne hadj
      obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨w, hwI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hIind huI hwI (fun h => hne (congrArg emb h)) hadj
    have hle := hα_star (I.image emb) himg
    rw [Finset.card_image_of_injective I hemb_inj] at hle; omega
  have hscat_conn : ∀ S : Finset ↥(V_G : Set α), v ∉ S →
      Nat.card (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      (S.card < k → (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).Connected) := by
    intro S hvS
    let Sstar : Finset ↥(Vstar : Set α) := insert w₀S (S.image emb)
    have hr₀_not_Sstar : r₀S ∉ Sstar := by
      intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hr₀C ((hr₀S_val.symm.trans (congrArg Subtype.val h1) |>.trans hw₀S_val) ▸ hw₀C)
      · obtain ⟨u, huS, hur⟩ := Finset.mem_image.mp h2
        exact hvS (hemb_inj (hur.trans hv_emb.symm) ▸ huS)
    have hSstar_card : Sstar.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (fun hm => by
        obtain ⟨u, _, huw⟩ := Finset.mem_image.mp hm; exact hemb_ne_w₀ u huw),
        Finset.card_image_of_injective S hemb_inj]
    let iso : (G.induce ((S : Set ↥(V_G : Set α))ᶜ)) ≃g
              (Hstar.induce ((Sstar : Set ↥(Vstar : Set α))ᶜ)) := {
      toFun := fun x => ⟨emb x.1, fun hm => by
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hemb_ne_w₀ x.1 h1
        · obtain ⟨u, huS, hux⟩ := Finset.mem_image.mp h2
          exact x.2 (hemb_inj hux ▸ huS)⟩
      invFun := fun y =>
        have hne : y.1 ≠ w₀S := fun h => y.2 (h ▸ Finset.mem_insert_self w₀S _)
        have hyVG : y.1.1 ∈ V_G := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext (h.trans hw₀S_val.symm)), y.1.2⟩
        ⟨⟨y.1.1, hyVG⟩, fun hm => y.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y.1.1, hyVG⟩, hm, rfl⟩))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl
    }
    have hcomp_iso : Nat.card (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).ConnectedComponent =
        Nat.card (Hstar.induce ((Sstar : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent :=
      Nat.card_congr iso.connectedComponentEquiv
    let SH : Finset α := Sstar.image Subtype.val
    have hSH_ne : SH.Nonempty := ⟨w₀S.1, Finset.mem_image.mpr ⟨w₀S, Finset.mem_insert_self _ _, rfl⟩⟩
    have hSH_card : SH.card = S.card + 1 := by
      rw [Finset.card_image_of_injective Sstar Subtype.val_injective, hSstar_card]
    constructor
    · rw [hcomp_iso, hcomp_eq Sstar hr₀_not_Sstar]
      exact (htough SH hSH_ne).trans (by omega)
    · intro hSlt
      have hconnH : (H.induce ((SH : Set α)ᶜ)).Connected :=
        connected_induce_compl_of_card_lt_vertexConnectivity (G := H) (S := SH) (by omega)
      have hcomp1 : Nat.card (H.induce ((SH : Set α)ᶜ)).ConnectedComponent = 1 := by
        have : Nonempty ↥((SH : Set α)ᶜ) := hconnH.nonempty
        have : Subsingleton (H.induce ((SH : Set α)ᶜ)).ConnectedComponent :=
          ⟨fun a b => by
            rcases Quot.exists_rep a with ⟨x, rfl⟩
            rcases Quot.exists_rep b with ⟨y, rfl⟩
            exact ConnectedComponent.eq.mpr (hconnH x y)⟩
        exact Nat.card_unique
      have hG1 : Nat.card (G.induce ((S : Set ↥(V_G : Set α))ᶜ)).ConnectedComponent = 1 := by
        rw [hcomp_iso, hcomp_eq Sstar hr₀_not_Sstar, hcomp1]
      let GS := G.induce ((S : Set ↥(V_G : Set α))ᶜ)
      change Nat.card GS.ConnectedComponent = 1 at hG1
      have : Nonempty ↥((S : Set ↥(V_G : Set α))ᶜ) := ⟨⟨v, by simpa using hvS⟩⟩
      have : Finite GS.ConnectedComponent := Finite.of_surjective GS.connectedComponentMk Quot.exists_rep
      have hsub : Subsingleton GS.ConnectedComponent := by
        let := Fintype.ofFinite GS.ConnectedComponent
        exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      exact ⟨fun x y => ConnectedComponent.eq.mp (hsub.elim (GS.connectedComponentMk x) (GS.connectedComponentMk y))⟩
  have hwoodall : ∀ (P' : List ↥(V_G : Set α)),
      P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
      let Ts := splitByX X_G P'
      let xs := P'.filter (fun u => decide (u ∈ X_G))
      xs.length = k ∧
      Ts.length = k + 1 ∧
      (∀ T ∈ Ts, T ≠ []) ∧
      (∀ T ∈ Ts, ∀ u, T = [u] → ∀ w, G.Adj u w → w ∈ X_G) ∧
      (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.head hT) →
              (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.head hT) → ¬G.Adj a b) ∧
      (∀ a b, (a = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], a = T.getLast hT) →
              (b = v ∨ ∃ T ∈ Ts, ∃ hT : T ≠ [], b = T.getLast hT) → ¬G.Adj a b) := by
    intro P' hP'nd hP'ch hP'set
    have hP'len : P'.length = P₀.length := by
      rw [← List.toFinset_card_of_nodup hP'nd, hP'set, List.toFinset_card_of_nodup hP₀_nd]
    let C' := w₀S :: P'.map emb
    have hC'cyc : IsSimpleCycle Hstar C' := hlift_cyc P' (by omega) hP'nd hP'ch
    have hC'set : C'.toFinset = Cstar.toFinset := by
      ext u; simp only [C', List.mem_toFinset, List.mem_cons, List.mem_map]
      rw [← hP₀mem u, List.mem_cons, ← hP₀_map, List.mem_map]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩); · exact Or.inl rfl
        · exact Or.inr ⟨x, List.mem_toFinset.mp (hP'set ▸ List.mem_toFinset.mpr hx), rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩); · exact Or.inl rfl
        · exact Or.inr ⟨x, List.mem_toFinset.mp (hP'set.symm ▸ List.mem_toFinset.mpr hx), rfl⟩
    have hC'len : C'.length = Cstar.length := by
      rw [← List.toFinset_card_of_nodup hC'cyc.2.1, hC'set, List.toFinset_card_of_nodup hCstar_cyc.2.1]
    have hC'max : ∀ D, IsSimpleCycle Hstar D → D.length ≤ C'.length := fun D hD => hC'len.symm ▸ (hstar_ext D hD).1
    have hC'min : ∀ D, IsSimpleCycle Hstar D → D.length = C'.length →
        Nat.card (Hstar.induce ((C'.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent ≤
          Nat.card (Hstar.induce ((D.toFinset : Set ↥(Vstar : Set α))ᶜ)).ConnectedComponent := by
      intro D hD hDlen; rw [hC'set]; exact (hstar_ext D hD).2 (hDlen.trans hC'len)
    have hr₀_notC' : r₀S ∉ C' := fun h => hr₀_not_Cstar (List.mem_toFinset.mp (hC'set ▸ List.mem_toFinset.mpr h))
    have hr₀_isol : ∀ w, Hstar.Adj r₀S w → w ∈ C' := fun w hw => by
      have hwA : w.1 ∈ A := (hr₀_adj_star w).mp hw
      exact List.mem_toFinset.mp (hC'set.symm ▸ List.mem_toFinset.mpr ((hCstar_mem w).mpr (List.mem_toFinset.mp (hAsub hwA))))
    have hW := woodall_hopping_lemma Hstar hC'cyc hC'max hC'min hr₀_notC' hr₀_isol
    let Astar : Finset ↥(Vstar : Set α) := insert w₀S (X_G.image emb)
    have hAstar_mem : ∀ u : ↥(Vstar : Set α), u ∈ Astar ↔ u.1 ∈ A := fun u => by
      simp only [Astar, X_G, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨x, hxA, rfl⟩)
        · exact hw₀S_val.symm ▸ hw₀A
        · exact hxA
      · intro huA
        by_cases huw : u.1 = w₀
        · exact Or.inl (Subtype.ext (huw.trans hw₀S_val.symm))
        · exact Or.inr ⟨⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩, huA, rfl⟩
    have hAstar_sub_X1 : Astar ⊆ hopX Hstar C' r₀S 1 := fun u hu =>
      mem_hopX_succ.mpr ⟨r₀S, Finset.mem_insert_self r₀S _, (hr₀_adj_star u).mpr ((hAstar_mem u).mp hu)⟩
    have hAstar_sub_X : Astar ⊆ hopX Hstar C' r₀S (C'.length + 1) :=
      hAstar_sub_X1.trans (hopX_mono Hstar C' r₀S (by omega))
    have hAstar_card : Astar.card = vertexConnectivity H := by
      rw [Finset.card_insert_of_notMem (fun hm => by
        obtain ⟨u, _, huw⟩ := Finset.mem_image.mp hm; exact hemb_ne_w₀ u huw),
        Finset.card_image_of_injective X_G hemb_inj, hXG_card]; omega
    have hX_le : (hopX Hstar C' r₀S (C'.length + 1)).card ≤ vertexConnectivity H := by
      have h1 := hα_star _ hW.2.2.2.2.2.2.1.1
      rw [hW.2.2.2.2.2.2.1.2] at h1; omega
    have hX_eq_Astar : hopX Hstar C' r₀S (C'.length + 1) = Astar :=
      (Finset.eq_of_subset_of_card_le hAstar_sub_X (by omega)).symm
    have hXK_eq_Astar : hopX Hstar C' r₀S C'.length = Astar := Finset.Subset.antisymm
      (hX_eq_Astar ▸ hopX_mono Hstar C' r₀S (by omega))
      (hAstar_sub_X1.trans (hopX_mono Hstar C' r₀S (by have := hC'cyc.1; omega)))
    exact woodall_segments_of_cycle hemb_inj hemb_ne_w₀ hv_emb hk2 hXG_card hP'nd (by omega)
      (hP'set.symm ▸ hXG_sub_P₀) hC'cyc
      (by simpa only [C', Astar, hX_eq_Astar] using hW.2.2.1)
      (by simpa only [C', Astar, hX_eq_Astar] using hW.2.2.2.1)
      hXK_eq_Astar
      (by simpa only [C', Astar, hX_eq_Astar] using hW.2.2.2.2.2.2.1.1)
      (by simpa only [C', Astar, hX_eq_Astar] using hW.2.2.2.2.2.2.2.1)
  exact ⟨V_G, G, v, X_G, P₀, k, hk2, hXG_card, hG_adj_v, hv_not_P₀, hP₀_nd, hP₀_ch, hP₀_len2,
    hXG_sub_P₀, hnoLong, hαG, hscat_conn, hwoodall⟩

end WOW199
