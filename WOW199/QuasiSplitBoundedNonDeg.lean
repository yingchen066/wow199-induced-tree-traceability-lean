/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.SplitTraceable
public import WOW199.SplitComplete
public import WOW199.UniversalPlotkinAndBlowup

/-!
# All-`κ` Bounded-Non-Degree Quasi-Split Resolution & Exact `P₃` Clique-Completion Sharpness

This module establishes the general bounded-non-degree quasi-split theorem for Written on the
Wall II Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) across **all**
vertex connectivities `κ(G) ≥ 1`, together with an infinite counterexample family proving that
Stage 5's matching-deleted clique threshold (`Δ(compl(G[S])) ≤ 1`) is exact-sharp for unrestricted
clique-completion lifting:

1. **`digraph_hamCycle_of_nonDeg_le`** (*Elementary Pigeonhole Directed Hamiltonian Cycle*):
   Every irreflexive digraph `D` on a nontrivial finite vertex set of size `N ≥ 4 * d + 1` with
   non-out-degree `≤ d` and non-in-degree `≤ d` at every vertex has a spanning directed Hamiltonian
   cycle.

2. **`quasiSplit_boundedNonDeg_wow199`** (*All-`κ` Arbitrary-`G[S]` Quasi-Split Resolution*):
   For **every** `κ(G) ≥ 1`, every finite connected nontrivial graph `G` satisfying
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` with a partition `V(G) = S ⊔ I` where:
   - `I` is an independent set,
   - `disjNonAdjPairs G S = 0`,
   - every `x ∈ S` has at most `d` non-neighbors in `S \ {x}`, and
   - `I.card + 4 * d + 1 ≤ S.card`,
   has **`HasHamiltonianPath G`**.

3. **`quasiSplit_boundedNonDeg_largeS_wow199`**:
   Corollary replacing `I.card + 4 * d + 1 ≤ S.card` by `2 * vertexConnectivity G + 8 * d + 3 ≤ S.card`
   via `generalSeparator_plotkin_bound`.

4. **`not_cliqueCompletion_lifting_P3`** (*Exact `Δ = 2` (`P₃`) Lifting Sharpness*):
   The infinite family `jungNetGraph k = K_k ∨ (Net ⊔ I_k)` (`k ≥ 2`, on `Fin (2 * k + 6)`)
   admits a partition `V = S' ⊔ I'` with `I'` independent, `disjNonAdjPairs = 0`, and
   `G_k[S'] = K_{k+3} - P_3` (max missing degree `= 2`), such that
   `cliqueCompletion (jungNetGraph k) S'` **has a Hamiltonian path**, yet `jungNetGraph k`
   **does not** (`¬ HasHamiltonianPath (jungNetGraph k)`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Part 1: Elementary Pigeonhole Directed Hamiltonian Cycle Lemma -/

section DirectedHamCycle

private lemma qs_isChain_take {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [_], _ + 1, _ => by simp
  | _ :: b :: t, n + 1, h => by
    cases n with
    | zero => simp
    | succ n' =>
      simp only [List.take_succ_cons]
      rw [List.isChain_cons_cons]
      exact ⟨(List.isChain_cons_cons.mp h).1,
        qs_isChain_take (n' + 1) (List.isChain_cons_cons.mp h).2⟩

private lemma qs_isChain_drop {β : Type*} {R : β → β → Prop} :
    ∀ {L : List β} (n : ℕ), L.IsChain R → (L.drop n).IsChain R
  | [], _, _ => by simp
  | L, 0, h => by simpa using h
  | [_], _ + 1, _ => by simp
  | _ :: b :: t, n + 1, h => by
    simp only [List.drop_succ_cons]
    exact qs_isChain_drop n (List.isChain_cons_cons.mp h).2

private lemma qs_isChain_append {β : Type*} {R : β → β → Prop} {L₁ L₂ : List β}
    (h1 : L₁.IsChain R) (h2 : L₂.IsChain R)
    (hlink : ∀ (h1ne : L₁ ≠ []) (h2ne : L₂ ≠ []), R (L₁.getLast h1ne) (L₂.head h2ne)) :
    (L₁ ++ L₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun a ha b hb => ?_⟩
  have h1ne : L₁ ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? ha)
  have h2ne : L₂ ≠ [] := by
    cases L₂ with
    | nil => simp at hb
    | cons _ _ => exact List.cons_ne_nil _ _
  rw [Option.mem_def, List.getLast?_eq_some_getLast h1ne] at ha
  rw [Option.mem_def, List.head?_eq_some_head h2ne] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]
  exact hlink h1ne h2ne

/-- Rotate a directed cycle `Q` so that any specified member `x ∈ Q` appears at its head,
preserving `Nodup`, `length`, membership, `IsChain D`, and the closing edge. -/
private lemma rotate_cycle_to_head {β : Type*} {D : β → β → Prop}
    {Q : List β} (hQne : Q ≠ []) (hQnd : Q.Nodup) (hQch : Q.IsChain D)
    (hQclose : D (Q.getLast hQne) (Q.head hQne)) {x : β} (hx : x ∈ Q) :
    ∃ (Q' : List β) (hQ'ne : Q' ≠ []),
      Q'.Nodup ∧ Q'.length = Q.length ∧ (∀ y, y ∈ Q' ↔ y ∈ Q) ∧
      Q'.head hQ'ne = x ∧ Q'.IsChain D ∧ D (Q'.getLast hQ'ne) (Q'.head hQ'ne) := by
  obtain ⟨Q₁, Q₂, hQeq⟩ := List.append_of_mem hx
  cases hQ1 : Q₁ with
  | nil =>
    have hQeq' : Q = x :: Q₂ := by simpa [hQ1] using hQeq
    refine ⟨Q, hQne, hQnd, rfl, fun _ => Iff.rfl, ?_, hQch, hQclose⟩
    simp [hQeq']
  | cons a t =>
    have hQ1ne : Q₁ ≠ [] := by rw [hQ1]; exact List.cons_ne_nil a t
    have hQnd_app := List.nodup_append.mp (hQeq ▸ hQnd)
    have hQch_app := List.isChain_append.mp (hQeq ▸ hQch)
    let Q' : List β := (x :: Q₂) ++ Q₁
    have hQ'ne : Q' ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil x Q₂) Q₁
    have hQ'nd : Q'.Nodup := List.nodup_append.mpr
      ⟨hQnd_app.2.1, hQnd_app.1, fun u hu v hv => (hQnd_app.2.2 v hv u hu).symm⟩
    have hQ'len : Q'.length = Q.length := by
      simp only [Q', hQeq, List.length_append, List.length_cons]; omega
    have hQ'mem : ∀ y, y ∈ Q' ↔ y ∈ Q := fun y => by
      simp only [Q', hQeq, List.mem_append]; tauto
    have hQ'head : Q'.head hQ'ne = x := rfl
    have hQ_head_eq : Q.head hQne = Q₁.head hQ1ne := by
      have : (Q₁ ++ x :: Q₂).head (by rw [← hQeq]; exact hQne) = Q₁.head hQ1ne :=
        List.head_append_of_ne_nil hQ1ne
      simpa [hQeq] using this
    have hQ_last_eq : Q.getLast hQne = (x :: Q₂).getLast (List.cons_ne_nil x Q₂) := by
      have : (Q₁ ++ x :: Q₂).getLast (by rw [← hQeq]; exact hQne) =
          (x :: Q₂).getLast (List.cons_ne_nil x Q₂) :=
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil x Q₂)
      simp [hQeq]
    have hQ'ch : Q'.IsChain D := by
      refine qs_isChain_append hQch_app.2.1 hQch_app.1 (fun _ _ => ?_)
      rw [← hQ_last_eq, ← hQ_head_eq]
      exact hQclose
    have hQ'close : D (Q'.getLast hQ'ne) (Q'.head hQ'ne) := by
      have hlast : Q'.getLast hQ'ne = Q₁.getLast hQ1ne :=
        List.getLast_append_of_ne_nil _ hQ1ne
      rw [hlast, hQ'head]
      exact hQch_app.2.2 (Q₁.getLast hQ1ne)
        (by rw [Option.mem_def, List.getLast?_eq_some_getLast hQ1ne])
        x (by simp)
    exact ⟨Q', hQ'ne, hQ'nd, hQ'len, hQ'mem, hQ'head, hQ'ch, hQ'close⟩

/-- **Elementary Pigeonhole Directed Hamiltonian Cycle Lemma (`digraph_hamCycle_of_nonDeg_le`)**:
Let `D : α → α → Prop` be an irreflexive relation on a finite nontrivial type `α` with
`4 * d + 1 ≤ Fintype.card α`. If every vertex misses at most `d` outgoing edges and at most `d`
incoming edges to other vertices, then `D` admits a spanning directed Hamiltonian cycle `Q`. -/
theorem digraph_hamCycle_of_nonDeg_le
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (D : α → α → Prop) [DecidableRel D]
    (_hirr : ∀ v : α, ¬ D v v)
    {d : ℕ}
    (hcard : 4 * d + 1 ≤ Fintype.card α)
    (hout : ∀ v : α, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ D v w)).card ≤ d)
    (hin : ∀ v : α, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ D w v)).card ≤ d) :
    ∃ (Q : List α) (hQne : Q ≠ []),
      Q.Nodup ∧ Q.length = Fintype.card α ∧ Q.IsChain D ∧
      D (Q.getLast hQne) (Q.head hQne) := by
  set N := Fintype.card α
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  -- Step 1: Take a longest simple directed path `P` in `D`.
  let _ : DecidablePred (fun m : ℕ =>
      ∃ P : List α, P ≠ [] ∧ P.Nodup ∧ P.IsChain D ∧ P.length = m) := Classical.decPred _
  let PathLens : Finset ℕ :=
    (Finset.range (N + 1)).filter (fun m =>
      ∃ P : List α, P ≠ [] ∧ P.Nodup ∧ P.IsChain D ∧ P.length = m)
  have hPathLens_ne : PathLens.Nonempty := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      [v₀], List.cons_ne_nil v₀ [], List.nodup_singleton v₀, List.isChain_singleton v₀, rfl⟩⟩
  let M := PathLens.max' hPathLens_ne
  obtain ⟨P, hPne, hPnd, hPch, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem PathLens hPathLens_ne)).2
  change P.length = M at hPlen
  have hPmax : ∀ P' : List α, P' ≠ [] → P'.Nodup → P'.IsChain D → P'.length ≤ M := by
    intro P' hne' hnd' hch'
    have hleN : P'.length ≤ N := by
      simpa [List.toFinset_card_of_nodup hnd'] using Finset.card_le_univ P'.toFinset
    exact Finset.le_max' PathLens P'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), P', hne', hnd', hch', rfl⟩)
  -- Maximality of `P` forces every vertex outside `P` to be a non-out-neighbor of `P.getLast`.
  let uLast := P.getLast hPne
  have hM_ge : N ≤ M + d := by
    have hsub : Finset.univ \ P.toFinset ⊆
        Finset.univ.filter (fun w => w ≠ uLast ∧ ¬ D uLast w) := by
      intro w hw
      have hwNP : w ∉ P := fun h => (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
      have hne : w ≠ uLast := fun h => hwNP (h ▸ List.getLast_mem hPne)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne, fun hadj => ?_⟩
      let P' := P ++ [w]
      have hP'ne : P' ≠ [] := List.append_ne_nil_of_left_ne_nil hPne [w]
      have hP'nd : P'.Nodup := List.nodup_append.mpr
        ⟨hPnd, List.nodup_singleton w, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hwNP (h ▸ ha)⟩
      have hP'ch : P'.IsChain D :=
        qs_isChain_append hPch (List.isChain_singleton w) (fun _ _ => by simpa [uLast] using hadj)
      have hle := hPmax P' hP'ne hP'nd hP'ch
      simp only [P', List.length_append, List.length_singleton, hPlen] at hle
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := hout uLast
    have h3 : (Finset.univ \ P.toFinset).card = N - M := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hPnd, hPlen]
    omega
  -- Step 2: Close `P` into a directed cycle `C₀` of length `≥ max 2 (2 * d + 1)`.
  have hM_gt : d + 1 < M := by omega
  have hex_j : ∃ j : ℕ, ∃ hj : j < d + 1, D uLast (P[j]'(by omega)) := by
    by_contra hno
    push Not at hno
    have hle_d : (Finset.range (d + 1)).card ≤
        (Finset.univ.filter (fun w => w ≠ uLast ∧ ¬ D uLast w)).card := by
      refine Finset.card_le_card_of_injOn
        (fun j => if hj : j < P.length then P[j]'hj else uLast) ?_ ?_
      · intro j hj
        have hjd : j < d + 1 := Finset.mem_range.mp hj
        have hjP : j < P.length := by omega
        simp only [hjP, ↓reduceDIte]
        have hne : P[j]'hjP ≠ uLast := by
          rw [show uLast = P[P.length - 1]'(by omega) from List.getLast_eq_getElem hPne]
          intro heq
          have := (List.Nodup.getElem_inj_iff hPnd).mp heq
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hno j hjd⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁P : j₁ < P.length := by have := Finset.mem_range.mp hj₁; omega
        have hj₂P : j₂ < P.length := by have := Finset.mem_range.mp hj₂; omega
        simp only [hj₁P, hj₂P, ↓reduceDIte] at heq
        exact (List.Nodup.getElem_inj_iff hPnd).mp heq
    rw [Finset.card_range] at hle_d
    have := hout uLast
    omega
  obtain ⟨j₀, hj₀d, hDj₀⟩ := hex_j
  let C₀ := P.drop j₀
  have hC₀len : C₀.length = M - j₀ := by simp [C₀, hPlen]
  have hC₀ge2 : 2 ≤ C₀.length := by omega
  have hC₀ge2d1 : 2 * d + 1 ≤ C₀.length := by omega
  have hC₀ne : C₀ ≠ [] := by intro h; simp [h] at hC₀ge2
  have hC₀nd : C₀.Nodup := hPnd.drop
  have hC₀ch : C₀.IsChain D := qs_isChain_drop j₀ hPch
  have hC₀close : D (C₀.getLast hC₀ne) (C₀.head hC₀ne) := by
    have hlast : C₀.getLast hC₀ne = uLast := by
      dsimp only [uLast]
      rw [List.getLast_eq_getElem hC₀ne, List.getLast_eq_getElem hPne]
      simp only [C₀, List.getElem_drop, List.length_drop]
      congr 1; omega
    have hhead : C₀.head hC₀ne = P[j₀]'(by omega) := by
      rw [List.head_eq_getElem_zero hC₀ne]
      simp [C₀]
    rw [hlast, hhead]
    exact hDj₀
  -- Step 3: Take a longest directed cycle `Q` in `D`.
  let _ : DecidablePred (fun L : ℕ =>
      ∃ (Q : List α) (hQne : Q ≠ []),
        Q.Nodup ∧ Q.IsChain D ∧ D (Q.getLast hQne) (Q.head hQne) ∧ Q.length = L) :=
    Classical.decPred _
  let CycLens : Finset ℕ :=
    (Finset.range (N + 1)).filter (fun L =>
      ∃ (Q : List α) (hQne : Q ≠ []),
        Q.Nodup ∧ Q.IsChain D ∧ D (Q.getLast hQne) (Q.head hQne) ∧ Q.length = L)
  have hC₀_mem : C₀.length ∈ CycLens := by
    have hleN : C₀.length ≤ N := by
      simpa [List.toFinset_card_of_nodup hC₀nd] using Finset.card_le_univ C₀.toFinset
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), C₀, hC₀ne, hC₀nd, hC₀ch, hC₀close, rfl⟩
  have hCycLens_ne : CycLens.Nonempty := ⟨C₀.length, hC₀_mem⟩
  let L := CycLens.max' hCycLens_ne
  obtain ⟨Q, hQne, hQnd, hQch, hQclose, hQlen⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem CycLens hCycLens_ne)).2
  change Q.length = L at hQlen
  have hL_ge_C0 : C₀.length ≤ L := Finset.le_max' CycLens C₀.length hC₀_mem
  have hL_ge2 : 2 ≤ L := by omega
  have hL_ge2d1 : 2 * d + 1 ≤ L := by omega
  have hQmax : ∀ (Q' : List α) (hQ'ne : Q' ≠ []),
      Q'.Nodup → Q'.IsChain D → D (Q'.getLast hQ'ne) (Q'.head hQ'ne) → Q'.length ≤ L := by
    intro Q' hne' hnd' hch' hcl'
    have hleN : Q'.length ≤ N := by
      simpa [List.toFinset_card_of_nodup hnd'] using Finset.card_le_univ Q'.toFinset
    exact Finset.le_max' CycLens Q'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Q', hne', hnd', hch', hcl', rfl⟩)
  -- Step 4: If `L < N`, insert any outside vertex `z ∉ Q` by pigeonhole on `Fin L`.
  have hL_eq_N : L = N := by
    have hL_le_N : L ≤ N := by
      rw [← hQlen]
      simpa [List.toFinset_card_of_nodup hQnd] using Finset.card_le_univ Q.toFinset
    by_contra hne_N
    have hL_lt_N : L < N := by omega
    have hne_out : (Finset.univ \ Q.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hQnd, hQlen]
      omega
    obtain ⟨z, hz_sdiff⟩ := hne_out
    have hzNQ : z ∉ Q := fun h => (Finset.mem_sdiff.mp hz_sdiff).2 (List.mem_toFinset.mpr h)
    let A : Finset (Fin L) := Finset.univ.filter (fun i => D (Q[i.1]'(by omega)) z)
    let B : Finset (Fin L) :=
      Finset.univ.filter (fun i => D z (Q[(i.1 + 1) % L]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega)))
    have hA_compl : (Finset.univ \ A).card ≤ d := by
      calc (Finset.univ \ A).card
          ≤ (Finset.univ.filter (fun w => w ≠ z ∧ ¬ D w z)).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin L => Q[i.1]'(by omega)) ?_ ?_
            · intro i hi
              have hnotD : ¬ D (Q[i.1]'(by omega)) z := by
                intro hD
                exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hD⟩)
              have hne_z : Q[i.1]'(by omega) ≠ z := fun h => hzNQ (h ▸ List.getElem_mem _)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_z, hnotD⟩
            · intro i₁ _ i₂ _ heq
              exact Fin.ext ((List.Nodup.getElem_inj_iff hQnd).mp heq)
        _ ≤ d := hin z
    have hB_compl : (Finset.univ \ B).card ≤ d := by
      calc (Finset.univ \ B).card
          ≤ (Finset.univ.filter (fun w => w ≠ z ∧ ¬ D z w)).card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin L => Q[(i.1 + 1) % L]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega))
              ?_ ?_
            · intro i hi
              have hnotD : ¬ D z (Q[(i.1 + 1) % L]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega)) := by
                intro hD
                exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hD⟩)
              have hne_z : Q[(i.1 + 1) % L]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega) ≠ z :=
                fun h => hzNQ (h ▸ List.getElem_mem _)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_z, hnotD⟩
            · intro i₁ _ i₂ _ heq
              have hmod := (List.Nodup.getElem_inj_iff hQnd).mp heq
              apply Fin.ext
              by_cases h1 : i₁.1 + 1 < L <;> by_cases h2 : i₂.1 + 1 < L
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
              · have h2eq : i₂.1 + 1 = L := by omega
                rw [Nat.mod_eq_of_lt h1, h2eq, Nat.mod_self] at hmod; omega
              · have h1eq : i₁.1 + 1 = L := by omega
                rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
              · omega
        _ ≤ d := hout z
    have hA_card : L ≤ A.card + d := by
      have h1 : (Finset.univ \ A).card = L - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hB_card : L ≤ B.card + d := by
      have h1 : (Finset.univ \ B).card = L - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hinter_ne : (A ∩ B).Nonempty := by
      have hunion_le : (A ∪ B).card ≤ L := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
      have hui := Finset.card_union_add_card_inter A B
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i, hiAB⟩ := hinter_ne
    have hD_in : D (Q[i.1]'(by omega)) z := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).1).2
    have hD_out : D z (Q[(i.1 + 1) % L]'(by have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L); omega)) :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).2).2
    let Q1 := Q.take (i.1 + 1)
    let Q2 := Q.drop (i.1 + 1)
    have hQ12 : Q1 ++ Q2 = Q := List.take_append_drop (i.1 + 1) Q
    have hQ1len : Q1.length = i.1 + 1 := by simp [Q1, hQlen]
    have hQ1ne : Q1 ≠ [] := by intro h; simp [h] at hQ1len
    have hQ1last : Q1.getLast hQ1ne = Q[i.1]'(by omega) := by
      rw [List.getLast_eq_getElem hQ1ne]; simp [Q1, hQ1len]
    let Q' := (Q1 ++ [z]) ++ Q2
    have hQ'ne : Q' ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hQ1ne [z]) Q2
    have hQ'len : Q'.length = L + 1 := by
      have : Q1.length + Q2.length = L := by rw [← List.length_append, hQ12, hQlen]
      simp only [Q', List.length_append, List.length_singleton]; omega
    have hQ'nd : Q'.Nodup := by
      have h12nd : (Q1 ++ Q2).Nodup := hQ12.symm ▸ hQnd
      have h1nd : Q1.Nodup := (List.nodup_append.mp h12nd).1
      have h2nd : Q2.Nodup := (List.nodup_append.mp h12nd).2.1
      have hdisj12 : ∀ a ∈ Q1, ∀ b ∈ Q2, a ≠ b := (List.nodup_append.mp h12nd).2.2
      have hzN1 : z ∉ Q1 := fun h => hzNQ (hQ12 ▸ List.mem_append_left Q2 h)
      have hzN2 : z ∉ Q2 := fun h => hzNQ (hQ12 ▸ List.mem_append_right Q1 h)
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨h1nd, List.nodup_singleton z, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact fun h => hzN1 (h ▸ ha)⟩, h2nd, fun a ha b hb => ?_⟩
      rcases List.mem_append.mp ha with ha1 | haz
      · exact hdisj12 a ha1 b hb
      · rw [List.mem_singleton.mp haz]; exact fun h => hzN2 (h ▸ hb)
    have hQ1z_ch : (Q1 ++ [z]).IsChain D :=
      qs_isChain_append (qs_isChain_take (i.1 + 1) hQch) (List.isChain_singleton z)
        (fun _ _ => by rw [hQ1last, List.head_singleton]; exact hD_in)
    have hQ'head : Q'.head hQ'ne = Q.head hQne := by
      have h1 : Q'.head hQ'ne = Q1.head hQ1ne := by
        rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hQ1ne [z]),
          List.head_append_of_ne_nil hQ1ne]
      rw [h1, List.head_eq_getElem_zero hQ1ne, List.head_eq_getElem_zero hQne]
      simp [Q1]
    by_cases hilt : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hilt
      have hQ2len : Q2.length = L - (i.1 + 1) := by simp [Q2, hQlen]
      have hQ2ne : Q2 ≠ [] := by intro h; simp [h] at hQ2len; omega
      have hQ2head : Q2.head hQ2ne = Q[i.1 + 1]'(by omega) := by
        rw [List.head_eq_getElem_zero hQ2ne]; simp [Q2]
      have hQ'ch : Q'.IsChain D := by
        refine qs_isChain_append hQ1z_ch (qs_isChain_drop (i.1 + 1) hQch) (fun _ _ => ?_)
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z []), List.getLast_singleton,
          hQ2head]
        simpa [hmod] using hD_out
      have hQ'close : D (Q'.getLast hQ'ne) (Q'.head hQ'ne) := by
        have hlast : Q'.getLast hQ'ne = Q.getLast hQne := by
          rw [List.getLast_append_of_ne_nil _ hQ2ne, List.getLast_eq_getElem hQ2ne,
            List.getLast_eq_getElem hQne]
          simp only [Q2, List.getElem_drop, hQ2len, hQlen]
          congr 1; omega
        rw [hlast, hQ'head]
        exact hQclose
      have hle := hQmax Q' hQ'ne hQ'nd hQ'ch hQ'close
      omega
    · have hieq : i.1 + 1 = L := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [hieq, Nat.mod_self]
      have hQ2nil : Q2 = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hQ'eq : Q' = Q1 ++ [z] := by simp [Q', hQ2nil]
      have hQ'ch : Q'.IsChain D := hQ'eq.symm ▸ hQ1z_ch
      have hQ'close : D (Q'.getLast hQ'ne) (Q'.head hQ'ne) := by
        have hlast : Q'.getLast hQ'ne = z := by
          have hne1 : Q1 ++ [z] ≠ [] := List.append_ne_nil_of_left_ne_nil hQ1ne [z]
          have : (Q1 ++ [z]).getLast hne1 = z := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z []), List.getLast_singleton]
          simp [hQ'eq]
        rw [hlast, hQ'head, List.head_eq_getElem_zero hQne]
        simpa [hmod] using hD_out
      have hle := hQmax Q' hQ'ne hQ'nd hQ'ch hQ'close
      omega
  exact ⟨Q, hQne, hQnd, hQlen.trans hL_eq_N, hQch, hQclose⟩

end DirectedHamCycle

/-! ### Part 2: Clique Completion, Part-Splitting, and Bounded-Non-Degree Quasi-Split Theorem -/

section QuasiSplitBoundedNonDeg

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Turning `S` into a clique produces the split clique-completion `cliqueCompletion G S` of `G`. -/
def cliqueCompletion (G : SimpleGraph α) (S : Finset α) : SimpleGraph α where
  Adj a b := G.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun ⟨h1, h2, hne⟩ => Or.inr ⟨h2, h1, hne.symm⟩)⟩
  loopless := ⟨fun a h => h.elim (G.loopless.irrefl a) (fun ⟨_, _, hne⟩ => hne rfl)⟩

omit [Fintype α] [DecidableEq α] in
lemma le_cliqueCompletion (G : SimpleGraph α) (S : Finset α) :
    G ≤ cliqueCompletion G S := fun _ _ h => Or.inl h

private lemma qs_cliqueCompletion_isSplit {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α)) :
    IsSplitGraph (cliqueCompletion G S) S I where
  disjoint := hdisj
  union_eq := hcov
  clique := fun _ ha _ hb hab => Or.inr ⟨ha, hb, hab⟩
  indep := fun a ha b hb hab hadj => by
    rcases hadj with hG | ⟨haS, _, _⟩
    · exact hIind ha hb hab hG
    · exact Finset.disjoint_left.mp hdisj haS ha

private lemma qs_common_nb_of_disjNonAdjPairs_zero
    {G : SimpleGraph α} {S I : Finset α}
    (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hdisj0 : disjNonAdjPairs G S = 0)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnadj : ¬G.Adj x y) :
    ∃ w ∈ I, G.Adj x w ∧ G.Adj y w := by
  classical
  have hnot_disj : ¬Disjoint (compNbhd G S x) (compNbhd G S y) := by
    intro hD
    have hmem : (x, y) ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 ∧
        Disjoint (compNbhd G S p.1) (compNbhd G S p.2)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, hnadj, hD⟩
    have hpos : 0 < disjNonAdjPairs G S := Finset.card_pos.mpr ⟨(x, y), hmem⟩
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨c, hcx, hcy⟩ := hnot_disj
  obtain ⟨v₁, hv₁c, hxv₁⟩ := mem_compNbhd.mp hcx
  obtain ⟨v₂, hv₂c, hyv₂⟩ := mem_compNbhd.mp hcy
  have hv₁I : v₁.1 ∈ I :=
    (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v₁.1)).resolve_left v₁.2
  have hv_eq : v₁ = v₂ := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hv₁c.trans hv₂c.symm)
    cases w with
    | nil => rfl
    | @cons _ z _ hvz _ =>
      have hzI : z.1 ∈ I :=
        (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ z.1)).resolve_left z.2
      exact (hIind hv₁I hzI (G.ne_of_adj hvz) hvz).elim
  exact ⟨v₁.1, hv₁I, hxv₁, hv_eq ▸ hyv₂⟩

omit [Fintype α] [DecidableEq α] in
private lemma qs_not_isTree_of_triangle {H : SimpleGraph α} {T : Finset α}
    (hT : (H.induce (T : Set α)).IsTree)
    {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  let va : ↥(T : Set α) := ⟨a, ha⟩
  let vb : ↥(T : Set α) := ⟨b, hb⟩
  let vc : ↥(T : Set α) := ⟨c, hc⟩
  let cyc : (H.induce (T : Set α)).Walk va va :=
    Walk.cons (show (H.induce (T : Set α)).Adj va vb from hab)
      (Walk.cons (show (H.induce (T : Set α)).Adj vb vc from hbc)
        (Walk.cons (show (H.induce (T : Set α)).Adj vc va from hca) Walk.nil))
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hne_bc : b ≠ c := H.ne_of_adj hbc
  have hne_ca : c ≠ a := H.ne_of_adj hca
  have hcyc : cyc.IsCycle := by
    refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
    · rw [Walk.isTrail_def]
      simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, va, vb, vc,
        Subtype.mk.injEq]
      have h1 := hne_ab.symm; have h2 := hne_bc.symm; have h3 := hne_ca.symm
      tauto
    · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, va, vb, vc,
        Subtype.mk.injEq]
      have h1 := hne_ab.symm; have h2 := hne_bc.symm; have h3 := hne_ca.symm
      tauto
  exact hT.isAcyclic cyc hcyc

/-- Tree-size non-increase under clique completion when every non-adjacent pair in `S` shares a
common neighbor in `I`. -/
private lemma qs_cliqueCompletion_tree_le [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w) :
    largestInducedTreeSize (cliqueCompletion G S) ≤ largestInducedTreeSize G := by
  classical
  let Gc := cliqueCompletion G S
  have hne : ({n : ℕ | ∃ T : Finset α, T.card = n ∧ (Gc.induce (T : Set α)).IsTree}).Nonempty := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    exact ⟨1, {v₀}, Finset.card_singleton v₀, isTree_induce_singleton Gc v₀⟩
  unfold largestInducedTreeSize
  refine csSup_le hne ?_
  rintro n ⟨T, rfl, hT⟩
  change T.card ≤ largestInducedTreeSize G
  set TS := T ∩ S
  set TI := T ∩ I
  have hTS_le2 : TS.card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < TS.card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]; omega : 0 < ((TS.erase a).erase b).card)
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hc' : c ∈ TS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    exact qs_not_isTree_of_triangle hT (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
      (Finset.mem_inter.mp hc').1
      (Or.inr ⟨(Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2, hab⟩)
      (Or.inr ⟨(Finset.mem_inter.mp hb).2, (Finset.mem_inter.mp hc').2, hcb.symm⟩)
      (Or.inr ⟨(Finset.mem_inter.mp hc').2, (Finset.mem_inter.mp ha).2, hca⟩)
  by_cases hTS0 : TS.card = 0
  · have hT_le1 : T.card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      obtain ⟨p⟩ := hT.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      cases p with
      | nil => exact hab rfl
      | @cons _ z _ haz _ =>
        have haNS : a ∉ S := fun h => by
          have : 0 < TS.card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, h⟩⟩; omega
        have hzNS : z.1 ∉ S := fun h => by
          have : 0 < TS.card := Finset.card_pos.mpr ⟨z.1, Finset.mem_inter.mpr ⟨z.2, h⟩⟩; omega
        have haI : a ∈ I := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ a)).resolve_left haNS
        have hzI : z.1 ∈ I := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ z.1)).resolve_left hzNS
        rcases haz with hG | ⟨hS', _, _⟩
        · exact hIind haI hzI (G.ne_of_adj hG) hG
        · exact haNS hS'
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    have h1 := card_le_largestInducedTreeSize (isTree_induce_singleton G v₀)
    rw [Finset.card_singleton] at h1
    omega
  · by_cases hTS1 : TS.card = 1
    · have heq : Gc.induce (T : Set α) = G.induce (T : Set α) := by
        ext a b
        change (G.Adj a.1 b.1 ∨ (a.1 ∈ S ∧ b.1 ∈ S ∧ a.1 ≠ b.1)) ↔ G.Adj a.1 b.1
        refine ⟨fun h => h.resolve_right (fun ⟨haS, hbS, hab⟩ => ?_), Or.inl⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTS1
        have ha_eq : a.1 = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨a.2, haS⟩)
        have hb_eq : b.1 = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨b.2, hbS⟩)
        exact hab (ha_eq.trans hb_eq.symm)
      rw [heq] at hT
      exact card_le_largestInducedTreeSize hT
    · have hTS2 : TS.card = 2 := by omega
      obtain ⟨x, hxTS, y, hyTS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < TS.card)
      have hxT : x ∈ T := (Finset.mem_inter.mp hxTS).1
      have hxS : x ∈ S := (Finset.mem_inter.mp hxTS).2
      have hyT : y ∈ T := (Finset.mem_inter.mp hyTS).1
      have hyS : y ∈ S := (Finset.mem_inter.mp hyTS).2
      have hTSeq : TS = {x, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hxy, hTS2])).symm
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      by_cases hGxy : G.Adj x y
      · have heq : Gc.induce (T : Set α) = G.induce (T : Set α) := by
          ext a b
          change (G.Adj a.1 b.1 ∨ (a.1 ∈ S ∧ b.1 ∈ S ∧ a.1 ≠ b.1)) ↔ G.Adj a.1 b.1
          refine ⟨fun h => h.elim id (fun ⟨haS, hbS, hab⟩ => ?_), Or.inl⟩
          have ha2 : a.1 ∈ ({x, y} : Finset α) := hTSeq ▸ Finset.mem_inter.mpr ⟨a.2, haS⟩
          have hb2 : b.1 ∈ ({x, y} : Finset α) := hTSeq ▸ Finset.mem_inter.mpr ⟨b.2, hbS⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
          rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha, hb]; exact hGxy
          · rw [ha, hb]; exact hGxy.symm
          · exact (hab (ha.trans hb.symm)).elim
        rw [heq] at hT
        exact card_le_largestInducedTreeSize hT
      · obtain ⟨w, hwI, hxw, hyw⟩ := hcommon x hxS y hyS hxy hGxy
        have hno_both : ∀ u ∈ TI, ¬(G.Adj x u ∧ G.Adj y u) := by
          intro u hu ⟨hxu, hyu⟩
          exact qs_not_isTree_of_triangle hT hxT hyT (Finset.mem_inter.mp hu).1
            (Or.inr ⟨hxS, hyS, hxy⟩) (Or.inl hyu) (Or.inl hxu.symm)
        have hall_touch : ∀ u ∈ TI, G.Adj x u ∨ G.Adj y u := by
          intro u hu
          have huT : u ∈ T := (Finset.mem_inter.mp hu).1
          have huI : u ∈ I := (Finset.mem_inter.mp hu).2
          obtain ⟨p⟩ := hT.1.preconnected ⟨u, huT⟩ ⟨x, hxT⟩
          cases p with
          | nil => exact (Finset.disjoint_left.mp hdisj hxS huI).elim
          | @cons _ z _ huz _ =>
            have hzS : z.1 ∈ S := by
              have hzUI : z.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ z.1
              refine (Finset.mem_union.mp hzUI).resolve_right (fun hzI => ?_)
              rcases huz with hG | ⟨huS, _, _⟩
              · exact hIind huI hzI (G.ne_of_adj hG) hG
              · exact Finset.disjoint_left.mp hdisj huS huI
            have hz2 : z.1 ∈ ({x, y} : Finset α) := hTSeq ▸ Finset.mem_inter.mpr ⟨z.2, hzS⟩
            have hGuz : G.Adj u z.1 := huz.resolve_right (fun ⟨huS, _, _⟩ =>
              Finset.disjoint_left.mp hdisj huS huI)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with hzEq | hzEq
            · exact Or.inl (hzEq ▸ hGuz.symm)
            · exact Or.inr (hzEq ▸ hGuz.symm)
        have hwNT : w ∉ T := fun hwT =>
          hno_both w (Finset.mem_inter.mpr ⟨hwT, hwI⟩) ⟨hxw, hyw⟩
        set A := TI.filter (G.Adj x)
        set B := TI.filter (G.Adj y)
        have hAI : A ⊆ I := Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_right
        have hBI : B ⊆ I := Finset.Subset.trans (Finset.filter_subset _ _) Finset.inter_subset_right
        have hP3_nd : ([x, w, y] : List α).Nodup := by
          have h1 : x ≠ w := fun h => Finset.disjoint_left.mp hdisj hxS (h ▸ hwI)
          have h2 : w ≠ y := fun h => Finset.disjoint_left.mp hdisj hyS (h ▸ hwI)
          simp [h1, hxy, h2]
        have hP3_tree : (G.induce (({x, w, y} : Finset α) : Set α)).IsTree := by
          have h1 := isTree_induce_of_chordless_chain (G := G) [x, w, y] (List.cons_ne_nil _ _)
            hP3_nd (by simp [hxw, hyw.symm]) (by
              intro i j hi hj hij
              simp only [List.length_cons, List.length_nil] at hi hj
              have hi0 : i = 0 := by omega
              have hj2 : j = 2 := by omega
              subst hi0; subst hj2; exact hGxy)
          have hEq : ([x, w, y].toFinset : Finset α) = {x, w, y} := by ext z; simp
          rwa [hEq] at h1
        have hdisj_A : Disjoint A ({x, w, y} : Finset α) := by
          rw [Finset.disjoint_left]; intro a ha h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisj hxS (hAI ha)
          · exact hwNT (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).1
          · exact Finset.disjoint_left.mp hdisj hyS (hAI ha)
        have hT1 : (G.induce (({x, w, y} ∪ A : Finset α) : Set α)).IsTree :=
          isTree_induce_union_leaves hP3_tree (by simp) hdisj_A
            (fun a ha => (Finset.mem_filter.mp ha).2)
            (fun a ha z hz haz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · rfl
              · exact (hIind (hAI ha) hwI haz.ne haz).elim
              · exact (hno_both a (Finset.mem_filter.mp ha).1 ⟨(Finset.mem_filter.mp ha).2, haz.symm⟩).elim)
            (hIind.mono (Finset.coe_subset.mpr hAI))
        have hdisj_B : Disjoint B ({x, w, y} ∪ A : Finset α) := by
          rw [Finset.disjoint_left]; intro b hb hU
          rcases Finset.mem_union.mp hU with h3 | hA
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp hdisj hxS (hBI hb)
            · exact hwNT (Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).1
            · exact Finset.disjoint_left.mp hdisj hyS (hBI hb)
          · exact hno_both b (Finset.mem_filter.mp hb).1
              ⟨(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hb).2⟩
        have hT2 : (G.induce (((({x, w, y} ∪ A) ∪ B) : Finset α) : Set α)).IsTree :=
          isTree_induce_union_leaves hT1 (by simp) hdisj_B
            (fun b hb => (Finset.mem_filter.mp hb).2)
            (fun b hb z hz hbz => by
              rcases Finset.mem_union.mp hz with h3 | hA
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
                rcases h3 with rfl | rfl | rfl
                · exact (hno_both b (Finset.mem_filter.mp hb).1 ⟨hbz.symm, (Finset.mem_filter.mp hb).2⟩).elim
                · exact (hIind (hBI hb) hwI hbz.ne hbz).elim
                · rfl
              · exact (hIind (hBI hb) (hAI hA) hbz.ne hbz).elim)
            (hIind.mono (Finset.coe_subset.mpr hBI))
        have hTeq : ({x, w, y} ∪ A) ∪ B = insert w T := by
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, A, B,
            Finset.mem_filter, TI, Finset.mem_inter]
          constructor
          · rintro (((rfl | rfl | rfl) | ⟨⟨hzT, _⟩, _⟩) | ⟨⟨hzT, _⟩, _⟩)
            · exact Or.inr hxT
            · exact Or.inl rfl
            · exact Or.inr hyT
            · exact Or.inr hzT
            · exact Or.inr hzT
          · rintro (rfl | hzT)
            · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
            · rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ z) with hzS | hzI
              · have hz2 : z ∈ ({x, y} : Finset α) := hTSeq ▸ Finset.mem_inter.mpr ⟨hzT, hzS⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
                rcases hz2 with rfl | rfl
                · exact Or.inl (Or.inl (Or.inl rfl))
                · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
              · rcases hall_touch z (Finset.mem_inter.mpr ⟨hzT, hzI⟩) with hxz | hyz
                · exact Or.inl (Or.inr ⟨⟨hzT, hzI⟩, hxz⟩)
                · exact Or.inr ⟨⟨hzT, hzI⟩, hyz⟩
        rw [hTeq] at hT2
        have hle := card_le_largestInducedTreeSize hT2
        rw [Finset.card_insert_of_notMem hwNT] at hle
        omega

/-- Split a list `L` at every consecutive pair of vertices in `S`. -/
private def qs_splitParts (S : Finset α) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
    match qs_splitParts S (b :: rest) with
    | [] => [[a]]
    | c :: cs => if a ∈ S ∧ b ∈ S then [a] :: c :: cs else (a :: c) :: cs

omit [Fintype α] in
private lemma qs_splitParts_cons (S : Finset α) (a : α) :
    ∀ t : List α, ∃ ct cs, qs_splitParts S (a :: t) = (a :: ct) :: cs
  | [] => ⟨[], [], rfl⟩
  | b :: rest => by
    obtain ⟨ct', cs', hrec⟩ := qs_splitParts_cons S b rest
    simp only [qs_splitParts, hrec]
    split_ifs
    · exact ⟨[], (b :: ct') :: cs', rfl⟩
    · exact ⟨b :: ct', cs', rfl⟩

omit [Fintype α] in
private lemma qs_splitParts_spec (G : SimpleGraph α) (S : Finset α) :
    ∀ L : List α, L.IsChain (cliqueCompletion G S).Adj →
      (qs_splitParts S L).flatten = L ∧
      (∀ p ∈ qs_splitParts S L, p ≠ []) ∧
      (∀ p ∈ qs_splitParts S L, p.IsChain G.Adj) ∧
      (qs_splitParts S L).IsChain
        (fun p q => ∀ (hp : p ≠ []) (hq : q ≠ []), p.getLast hp ∈ S ∧ q.head hq ∈ S)
  | [], _ => ⟨rfl, fun _ h => by simp [qs_splitParts] at h,
      fun _ h => by simp [qs_splitParts] at h, List.isChain_nil⟩
  | [a], _ => ⟨by simp [qs_splitParts], fun p hp => by simp [qs_splitParts] at hp; subst hp; simp,
      fun p hp => by simp [qs_splitParts] at hp; subst hp; exact List.isChain_singleton a,
      List.isChain_singleton [a]⟩
  | a :: b :: rest, hLch => by
    obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hLch
    obtain ⟨ct, cs, hrec⟩ := qs_splitParts_cons S b rest
    obtain ⟨hflat, hne, hch, hparts⟩ := qs_splitParts_spec G S (b :: rest) hbr
    rw [hrec] at hflat hne hch hparts
    simp only [qs_splitParts, hrec]
    split_ifs with hSS
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.flatten_cons] using hflat
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil a []
        · exact hne p hp'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.isChain_singleton a
        · exact hch p hp'
      · refine List.isChain_cons_cons.mpr ⟨fun _ _ => ?_, hparts⟩
        exact ⟨by simpa using hSS.1, by simpa using hSS.2⟩
    · have hGab : G.Adj a b := hab.resolve_right (fun ⟨haS, hbS, _⟩ => hSS ⟨haS, hbS⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.flatten_cons] using hflat
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil a (b :: ct)
        · exact hne p (List.mem_cons_of_mem _ hp')
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.isChain_cons_cons.mpr ⟨hGab, hch (b :: ct) List.mem_cons_self⟩
        · exact hch p (List.mem_cons_of_mem _ hp')
      · cases cs with
        | nil => exact List.isChain_singleton (a :: b :: ct)
        | cons d ds =>
          obtain ⟨hhead, htail⟩ := List.isChain_cons_cons.mp hparts
          refine List.isChain_cons_cons.mpr ⟨fun _ hd => ?_, htail⟩
          have hlast_eq : (a :: b :: ct).getLast (List.cons_ne_nil a (b :: ct)) =
              (b :: ct).getLast (List.cons_ne_nil b ct) :=
            List.getLast_cons (List.cons_ne_nil b ct)
          rw [hlast_eq]
          exact hhead (List.cons_ne_nil b ct) hd

/-- Exact part-count identity: for any nonempty chain `L` of `cliqueCompletion G S` with `I`
independent and `S ⊔ I = univ`,
`q + |L ∩ I| = |L ∩ S| + 1_{head ∈ I} + 1_{last ∈ I}`. -/
private lemma qs_splitParts_length_eq {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α)) :
    ∀ (L : List α) (hL : L ≠ []), L.IsChain (cliqueCompletion G S).Adj →
      (qs_splitParts S L).length + (L.filter (fun x => decide (x ∈ I))).length =
        (L.filter (fun x => decide (x ∈ S))).length +
          (if L.head hL ∈ I then 1 else 0) +
          (if L.getLast hL ∈ I then 1 else 0)
  | [], hL, _ => (hL rfl).elim
  | [a], _, _ => by
    simp only [qs_splitParts, List.length_singleton, List.filter_cons, List.filter_nil,
      List.head_cons, List.getLast_singleton]
    rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ a) with haS | haI
    · have haNI : a ∉ I := Finset.disjoint_left.mp hdisj haS
      simp [haS, haNI]
    · have haNS : a ∉ S := Finset.disjoint_right.mp hdisj haI
      simp [haI, haNS]
  | a :: b :: rest, _, hLch => by
    obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hLch
    have hbr_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := qs_splitParts_length_eq hdisj hcov hIind (b :: rest) hbr_ne hbr
    obtain ⟨ct, cs, hrec⟩ := qs_splitParts_cons S b rest
    rw [hrec] at ih
    simp only [qs_splitParts, hrec, List.head_cons, List.getLast_cons hbr_ne] at ih ⊢
    rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ a) with haS | haI <;>
    rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ b) with hbS | hbI
    · have haNI : a ∉ I := Finset.disjoint_left.mp hdisj haS
      have hbNI : b ∉ I := Finset.disjoint_left.mp hdisj hbS
      simp only [haS, hbS, and_self, ↓reduceIte, List.length_cons, List.filter_cons,
        decide_true, decide_false, haNI, hbNI, Bool.false_eq_true] at ih ⊢
      omega
    · have haNI : a ∉ I := Finset.disjoint_left.mp hdisj haS
      have hbNS : b ∉ S := Finset.disjoint_right.mp hdisj hbI
      simp only [haS, hbNS, and_false, ↓reduceIte, List.length_cons, List.filter_cons,
        decide_true, decide_false, haNI, hbI, Bool.false_eq_true] at ih ⊢
      omega
    · have haNS : a ∉ S := Finset.disjoint_right.mp hdisj haI
      have hbNI : b ∉ I := Finset.disjoint_left.mp hdisj hbS
      simp only [haNS, false_and, ↓reduceIte, List.length_cons, List.filter_cons,
        decide_true, decide_false, haI, hbNI, Bool.false_eq_true] at ih ⊢
      omega
    · exfalso
      rcases hab with hG | ⟨haS, _, _⟩
      · exact hIind haI hbI (G.ne_of_adj hG) hG
      · exact Finset.disjoint_left.mp hdisj haS haI

omit [Fintype α] [DecidableEq α] in
private lemma qs_flatten_isChain {G : SimpleGraph α} :
    ∀ (parts : List (List α)),
      (∀ p ∈ parts, p ≠ []) →
      (∀ p ∈ parts, p.IsChain G.Adj) →
      parts.IsChain (fun p q => ∀ (hp : p ≠ []) (hq : q ≠ []), G.Adj (p.getLast hp) (q.head hq)) →
      parts.flatten.IsChain G.Adj
  | [], _, _, _ => List.isChain_nil
  | [p], _, hch, _ => by
    simpa using hch p List.mem_cons_self
  | p :: q :: rs, hne, hch, hlink => by
    obtain ⟨hpq, hqrs⟩ := List.isChain_cons_cons.mp hlink
    have hrest : (q :: rs).flatten.IsChain G.Adj :=
      qs_flatten_isChain (q :: rs)
        (fun r hr => hne r (List.mem_cons_of_mem p hr))
        (fun r hr => hch r (List.mem_cons_of_mem p hr))
        hqrs
    rw [List.flatten_cons]
    refine qs_isChain_append (hch p List.mem_cons_self) hrest (fun hp hrest_ne => ?_)
    have hqne : q ≠ [] := hne q (List.mem_cons_of_mem p List.mem_cons_self)
    have hhead_eq : (q :: rs).flatten.head hrest_ne = q.head hqne := by
      have : (q ++ rs.flatten).head (by simpa [List.flatten_cons] using hrest_ne) = q.head hqne :=
        List.head_append_of_ne_nil hqne
      simpa [List.flatten_cons] using this
    rw [hhead_eq]
    exact hpq hp hqne

omit [Fintype α] [DecidableEq α] in
private lemma qs_mem_parts_disjoint {ps : List (List α)} (hnd : ps.flatten.Nodup)
    {i j : Fin ps.length} (hij : i ≠ j) {x : α} (hxi : x ∈ ps[i.1]'i.2) (hxj : x ∈ ps[j.1]'j.2) :
    False := by
  have haux : ∀ (L : List (List α)), L.flatten.Nodup →
      ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
        ∀ x, x ∈ L[a]'ha → x ∈ L[b]'hb → False := by
    intro L
    induction L with
    | nil => intro _ _ _ ha; simp at ha
    | cons p rs ih =>
      intro hflat a b ha hb hab x hxa hxb
      rw [List.flatten_cons, List.nodup_append] at hflat
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hxb_rs : x ∈ rs.flatten :=
            List.mem_flatten.mpr ⟨rs[b']'(Nat.lt_of_succ_lt_succ hb), List.getElem_mem _, hxb⟩
          exact hflat.2.2 x hxa x hxb_rs rfl
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          exact ih hflat.2.1 a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
            (by omega) x hxa hxb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact haux ps hnd i.1 j.1 i.2 j.2 hlt x hxi hxj
  · exact haux ps hnd j.1 i.1 j.2 i.2 hgt x hxj hxi

omit [Fintype α] [DecidableEq α] in
private lemma qs_nodup_part {ps : List (List α)} (hnd : ps.flatten.Nodup)
    (i : Fin ps.length) : (ps[i.1]'i.2).Nodup := by
  have haux : ∀ (L : List (List α)), L.flatten.Nodup → ∀ p ∈ L, p.Nodup := by
    intro L
    induction L with
    | nil => intro _ _ hp; simp at hp
    | cons p rs ih =>
      intro hflat r hr
      rw [List.flatten_cons, List.nodup_append] at hflat
      rcases List.mem_cons.mp hr with rfl | hrs
      · exact hflat.1
      · exact ih hflat.2.1 r hrs
  exact haux ps hnd _ (List.getElem_mem i.2)

omit [Fintype α] [DecidableEq α] in
private lemma qs_reordered_flatten_nodup {ps : List (List α)} (hnd : ps.flatten.Nodup) :
    ∀ (ord : List (Fin ps.length)), ord.Nodup →
      (ord.map (fun i => ps[i.1]'i.2)).flatten.Nodup
  | [], _ => List.nodup_nil
  | i :: rest, hord => by
    rw [List.map_cons, List.flatten_cons, List.nodup_append]
    have hi_not : i ∉ rest := (List.nodup_cons.mp hord).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hord).2
    refine ⟨qs_nodup_part hnd i, qs_reordered_flatten_nodup hnd rest hrest_nd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨p, hp_map, hap⟩ := List.mem_flatten.mp hb
    obtain ⟨j, hj_rest, rfl⟩ := List.mem_map.mp hp_map
    have hij : i ≠ j := fun h => hi_not (h ▸ hj_rest)
    exact qs_mem_parts_disjoint hnd hij ha hap

omit [Fintype α] [DecidableEq α] in
private lemma qs_reordered_flatten_cov {ps : List (List α)} {ord : List (Fin ps.length)}
    (hcov_ord : ∀ i : Fin ps.length, i ∈ ord) {x : α} (hx : x ∈ ps.flatten) :
    x ∈ (ord.map (fun i => ps[i.1]'i.2)).flatten := by
  obtain ⟨p, hp_ps, hxp⟩ := List.mem_flatten.mp hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp_ps
  exact List.mem_flatten.mpr ⟨ps[k]'hk, List.mem_map.mpr ⟨⟨k, hk⟩, hcov_ord ⟨k, hk⟩, rfl⟩, hxp⟩

/-- Core re-chaining engine: converts any Hamiltonian path `P` of `cliqueCompletion G S` into a
Hamiltonian path of `G` whenever `I.card + 4 * d + 1 ≤ S.card` and every vertex of `S` has at most
`d` non-neighbors in `S \ {x}`. -/
private lemma qs_rechain_from_cliqueCompletion [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α} {d : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hnondeg : open scoped Classical in
      ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card ≤ d)
    (hcard : I.card + 4 * d + 1 ≤ S.card) :
    ∀ (P : List α), P.Nodup → P.IsChain (cliqueCompletion G S).Adj → (∀ x : α, x ∈ P) →
      HasHamiltonianPath G := by
  classical
  -- Helper that handles all cases EXCEPT `(head ∈ S, last ∈ I)` (which reduces by reversing `P`).
  have hmain : ∀ (P : List α) (hPne : P ≠ []),
      P.Nodup → P.IsChain (cliqueCompletion G S).Adj → (∀ x : α, x ∈ P) →
      (P.head hPne ∈ S ∧ P.getLast hPne ∈ S) ∨
      (P.head hPne ∈ I ∧ P.getLast hPne ∈ S) ∨
      (P.head hPne ∈ I ∧ P.getLast hPne ∈ I) →
      HasHamiltonianPath G := by
    intro P hPne hPnd hPch hPcov hends
    set ps := qs_splitParts S P with hps_def
    obtain ⟨hps_flat, hps_ne, hps_ch, hps_parts⟩ := qs_splitParts_spec G S P hPch
    rw [← hps_def] at hps_flat hps_ne hps_ch hps_parts
    have hps_nd : ps.flatten.Nodup := hps_flat.symm ▸ hPnd
    have hps_cov : ∀ x : α, x ∈ ps.flatten := fun x => hps_flat.symm ▸ hPcov x
    set q := ps.length
    -- Filter counts on `P` equal `S.card` and `I.card`.
    have hcntS : (P.filter (fun x => decide (x ∈ S))).length = S.card := by
      have hndF : (P.filter (fun x => decide (x ∈ S))).Nodup := hPnd.filter _
      rw [← List.toFinset_card_of_nodup hndF]
      congr 1; ext x; simp [hPcov x]
    have hcntI : (P.filter (fun x => decide (x ∈ I))).length = I.card := by
      have hndF : (P.filter (fun x => decide (x ∈ I))).Nodup := hPnd.filter _
      rw [← List.toFinset_card_of_nodup hndF]
      congr 1; ext x; simp [hPcov x]
    have hq_eq : q + I.card = S.card +
        (if P.head hPne ∈ I then 1 else 0) + (if P.getLast hPne ∈ I then 1 else 0) := by
      have := qs_splitParts_length_eq hdisj hcov hIind P hPne hPch
      rwa [← hps_def, hcntS, hcntI] at this
    by_cases hq1 : q ≤ 1
    · cases hps_eq : ps with
      | nil =>
        obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
        have := hps_cov v₀; simp [hps_eq] at this
      | cons p₁ rest =>
        have hrest_nil : rest = [] := by
          have : q = rest.length + 1 := by simp [q, hps_eq]
          have : rest.length = 0 := by omega
          exact List.eq_nil_of_length_eq_zero this
        have hp₁eq : p₁ = P := by simpa [hps_eq, hrest_nil] using hps_flat
        exact hasHamiltonianPath_of_chain p₁ (hp₁eq ▸ hPnd)
          (hps_ch p₁ (by rw [hps_eq]; exact List.mem_cons_self)) (fun x => hp₁eq ▸ hPcov x)
    have hq2 : 2 ≤ q := by omega
    have hne_i : ∀ i : Fin q, ps[i.1]'i.2 ≠ [] := fun i => hps_ne _ (List.getElem_mem i.2)
    let pHead (i : Fin q) : α := (ps[i.1]'i.2).head (hne_i i)
    let pLast (i : Fin q) : α := (ps[i.1]'i.2).getLast (hne_i i)
    -- Endpoint memberships in `S` from `hps_parts`.
    have hpLast_S : ∀ i : Fin q, i.1 + 1 < q → pLast i ∈ S := by
      intro i hi
      exact (List.isChain_iff_getElem.mp hps_parts i.1 hi (hne_i i) (hne_i ⟨i.1 + 1, hi⟩)).1
    have hpHead_S : ∀ i : Fin q, 0 < i.1 → pHead i ∈ S := by
      intro i hi
      have hprev : i.1 - 1 + 1 < q := by omega
      have h := (List.isChain_iff_getElem.mp hps_parts (i.1 - 1) hprev
        (hne_i ⟨i.1 - 1, by omega⟩) (hne_i ⟨i.1 - 1 + 1, hprev⟩)).2
      have heq : (⟨i.1 - 1 + 1, hprev⟩ : Fin q) = i := Fin.ext (by dsimp; omega)
      rwa [← heq]
    have hpHead0 : pHead ⟨0, by omega⟩ = P.head hPne := by
      cases hps_eq : ps with
      | nil => simp [q, hps_eq] at hq2
      | cons p₀ rs =>
        have hp₀ne : p₀ ≠ [] := hps_ne p₀ (by rw [hps_eq]; exact List.mem_cons_self)
        have hP_eq : P = p₀ ++ rs.flatten := by rw [← hps_flat, hps_eq, List.flatten_cons]
        have h1 : P.head hPne = p₀.head hp₀ne := by
          have : (p₀ ++ rs.flatten).head (hP_eq ▸ hPne) = p₀.head hp₀ne :=
            List.head_append_of_ne_nil hp₀ne
          simpa [hP_eq] using this
        rw [h1]; simp [pHead, hps_eq]
    have hpLast_end : pLast ⟨q - 1, by omega⟩ = P.getLast hPne := by
      have hps_ne_list : ps ≠ [] := by intro h; simp [q, h] at hq2
      have hsplit : ps = ps.dropLast ++ [ps.getLast hps_ne_list] :=
        (List.dropLast_append_getLast hps_ne_list).symm
      have hlast_eq : ps[q - 1]'(by omega) = ps.getLast hps_ne_list :=
        (List.getLast_eq_getElem hps_ne_list).symm
      have hl_ne : ps.getLast hps_ne_list ≠ [] := hps_ne _ (List.getLast_mem hps_ne_list)
      have hP_eq : P = ps.dropLast.flatten ++ ps.getLast hps_ne_list := by
        conv_lhs => rw [← hps_flat, hsplit]
        simp [List.flatten_append]
      have h1 : P.getLast hPne = (ps.getLast hps_ne_list).getLast hl_ne := by
        have : (ps.dropLast.flatten ++ ps.getLast hps_ne_list).getLast (hP_eq ▸ hPne) =
            (ps.getLast hps_ne_list).getLast hl_ne :=
          List.getLast_append_of_ne_nil (hP_eq ▸ hPne) hl_ne
        simpa [hP_eq] using this
      rw [h1]; simp [pLast, hlast_eq]
    -- Helper: turning a `Nodup` spanning `ord : List (Fin q)` with valid adjacent transitions
    -- into `HasHamiltonianPath G`.
    have hfinish_ord : ∀ (ord : List (Fin q)),
        ord.Nodup → (∀ i : Fin q, i ∈ ord) →
        ord.IsChain (fun i j => G.Adj (pLast i) (pHead j)) → HasHamiltonianPath G := by
      intro ord hord_nd hord_cov hord_ch
      let parts := ord.map (fun i => ps[i.1]'i.2)
      have hparts_ne : ∀ p ∈ parts, p ≠ [] := by
        intro p hp; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hne_i i
      have hparts_ch : ∀ p ∈ parts, p.IsChain G.Adj := by
        intro p hp; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hps_ch _ (List.getElem_mem i.2)
      have hparts_link : parts.IsChain
          (fun p r => ∀ (hp : p ≠ []) (hr : r ≠ []), G.Adj (p.getLast hp) (r.head hr)) := by
        have haux : ∀ L : List (Fin q), L.IsChain (fun i j => G.Adj (pLast i) (pHead j)) →
            (L.map (fun i => ps[i.1]'i.2)).IsChain
              (fun p r => ∀ (hp : p ≠ []) (hr : r ≠ []), G.Adj (p.getLast hp) (r.head hr)) := by
          intro L
          induction L with
          | nil => intro _; exact List.isChain_nil
          | cons a t ih =>
            cases t with
            | nil => intro _; exact List.isChain_singleton _
            | cons b rs =>
              intro h
              obtain ⟨hab, hbr⟩ := List.isChain_cons_cons.mp h
              exact List.isChain_cons_cons.mpr ⟨fun _ _ => hab, ih hbr⟩
        exact haux ord hord_ch
      exact hasHamiltonianPath_of_chain parts.flatten
        (qs_reordered_flatten_nodup hps_nd ord hord_nd)
        (qs_flatten_isChain parts hparts_ne hparts_ch hparts_link)
        (fun x => qs_reordered_flatten_cov hord_cov (hps_cov x))
    -- Disjointness helpers between `pHead` and `pLast`.
    have hHead_inj : Function.Injective pHead := fun i j heq => by
      by_contra hij
      have hm1 : pHead i ∈ ps[i.1]'i.2 := List.head_mem (hne_i i)
      have hm2 : pHead i ∈ ps[j.1]'j.2 := heq ▸ List.head_mem (hne_i j)
      exact qs_mem_parts_disjoint hps_nd hij hm1 hm2
    have hLast_inj : Function.Injective pLast := fun i j heq => by
      by_contra hij
      have hm1 : pLast i ∈ ps[i.1]'i.2 := List.getLast_mem (hne_i i)
      have hm2 : pLast i ∈ ps[j.1]'j.2 := heq ▸ List.getLast_mem (hne_i j)
      exact qs_mem_parts_disjoint hps_nd hij hm1 hm2
    have hLast_ne_Head : ∀ i j : Fin q, i ≠ j → pLast i ≠ pHead j := fun i j hij heq => by
      have hm1 : pLast i ∈ ps[i.1]'i.2 := List.getLast_mem (hne_i i)
      have hm2 : pLast i ∈ ps[j.1]'j.2 := heq ▸ List.head_mem (hne_i j)
      exact qs_mem_parts_disjoint hps_nd hij hm1 hm2
    -- Split into the 3 cases of `hends`.
    rcases hends with ⟨hHS, hLS⟩ | ⟨hHI, hLS⟩ | ⟨hHI, hLI⟩
    · -- Case 1 (`e_I = 0`): every part starts and ends in `S`.
      have hHNI : P.head hPne ∉ I := Finset.disjoint_left.mp hdisj hHS
      have hLNI : P.getLast hPne ∉ I := Finset.disjoint_left.mp hdisj hLS
      simp only [hHNI, hLNI, ↓reduceIte, add_zero] at hq_eq
      have hq_ge : 4 * d + 1 ≤ q := by omega
      have hallH : ∀ i : Fin q, pHead i ∈ S := fun i => by
        by_cases h0 : i.1 = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hpHead0]; exact hHS
        · exact hpHead_S i (by omega)
      have hallL : ∀ i : Fin q, pLast i ∈ S := fun i => by
        by_cases hl : i.1 + 1 < q
        · exact hpLast_S i hl
        · have : i = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hpLast_end]; exact hLS
      have : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      let D : Fin q → Fin q → Prop := fun i j => i ≠ j ∧ G.Adj (pLast i) (pHead j)
      obtain ⟨Q, hQne, hQnd, hQlen, hQch, _⟩ := digraph_hamCycle_of_nonDeg_le D
        (fun i h => h.1 rfl) (by rw [Fintype.card_fin]; exact hq_ge)
        (fun i => by
          refine le_trans ?_ (hnondeg (pLast i) (hallL i))
          refine Finset.card_le_card_of_injOn pHead ?_ (fun a _ b _ h => hHead_inj h)
          intro j hj
          obtain ⟨_, hji, hnD⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hallH j, (hLast_ne_Head i j hji.symm).symm,
            fun hadj => hnD ⟨hji.symm, hadj⟩⟩)
        (fun j => by
          refine le_trans ?_ (hnondeg (pHead j) (hallH j))
          refine Finset.card_le_card_of_injOn pLast ?_ (fun a _ b _ h => hLast_inj h)
          intro i hi
          obtain ⟨_, hij, hnD⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hallL i, hLast_ne_Head i j hij,
            fun hadj => hnD ⟨hij, hadj.symm⟩⟩)
      have hQcov : ∀ i : Fin q, i ∈ Q := fun i => by
        have hsub : Q.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hQnd, hQlen])
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ i)
      exact hfinish_ord Q hQnd hQcov (hQch.imp (fun _ _ h => h.2))
    · -- Case 2 (`e_I = 1`, `P.head ∈ I, P.getLast ∈ S`): `ps[0]` gets all incoming edges.
      have hLNI : P.getLast hPne ∉ I := Finset.disjoint_left.mp hdisj hLS
      simp only [hHI, hLNI, ↓reduceIte, add_zero] at hq_eq
      have hq_ge : 4 * d + 1 ≤ q := by omega
      have hallL : ∀ i : Fin q, pLast i ∈ S := fun i => by
        by_cases hl : i.1 + 1 < q
        · exact hpLast_S i hl
        · have : i = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hpLast_end]; exact hLS
      have : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      let D : Fin q → Fin q → Prop := fun i j => i ≠ j ∧ (j.1 = 0 ∨ G.Adj (pLast i) (pHead j))
      obtain ⟨Q, hQne, hQnd, hQlen, hQch, hQclose⟩ := digraph_hamCycle_of_nonDeg_le D
        (fun i h => h.1 rfl) (by rw [Fintype.card_fin]; exact hq_ge)
        (fun i => by
          refine le_trans ?_ (hnondeg (pLast i) (hallL i))
          refine Finset.card_le_card_of_injOn pHead ?_ (fun a _ b _ h => hHead_inj h)
          intro j hj
          obtain ⟨_, hji, hnD⟩ := Finset.mem_filter.mp hj
          have hj0 : 0 < j.1 := by
            by_contra h0; exact hnD ⟨hji.symm, Or.inl (by omega)⟩
          exact Finset.mem_filter.mpr ⟨hpHead_S j hj0, (hLast_ne_Head i j hji.symm).symm,
            fun hadj => hnD ⟨hji.symm, Or.inr hadj⟩⟩)
        (fun j => by
          by_cases hj0 : j.1 = 0
          · have h0 : (Finset.univ.filter (fun w : Fin q => w ≠ j ∧ ¬ D w j)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ ⟨hij, hnD⟩; exact hnD ⟨hij, Or.inl hj0⟩
            rw [h0]; exact Nat.zero_le d
          · refine le_trans ?_ (hnondeg (pHead j) (hpHead_S j (by omega)))
            refine Finset.card_le_card_of_injOn pLast ?_ (fun a _ b _ h => hLast_inj h)
            intro i hi
            obtain ⟨_, hij, hnD⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hallL i, hLast_ne_Head i j hij,
              fun hadj => hnD ⟨hij, Or.inr hadj.symm⟩⟩)
      have hQcov : ∀ i : Fin q, i ∈ Q := fun i => by
        have hsub : Q.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hQnd, hQlen])
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ i)
      let i0 : Fin q := ⟨0, by omega⟩
      obtain ⟨Q', hQ'ne, hQ'nd, _, hQ'mem, hQ'head, hQ'ch, _⟩ :=
        rotate_cycle_to_head hQne hQnd hQch hQclose (hQcov i0)
      -- Every step `u → v` in `Q'` has `v ≠ i0` (since `i0` is at the head of `Q'` and `Q'.Nodup`).
      have hQ'adj : Q'.IsChain (fun i j => G.Adj (pLast i) (pHead j)) := by
        cases hQ'eq : Q' with
        | nil => exact (hQ'ne hQ'eq).elim
        | cons a rest =>
          have ha_eq : a = i0 := by simpa [hQ'eq] using hQ'head
          have hi0_not : i0 ∉ rest := by
            have := (List.nodup_cons.mp (hQ'eq ▸ hQ'nd)).1
            rwa [← ha_eq]
          have haux : ∀ (L : List (Fin q)), L.IsChain D → (∀ v ∈ L.tail, v ≠ i0) →
              L.IsChain (fun i j => G.Adj (pLast i) (pHead j)) := by
            intro L
            induction L with
            | nil => intro _ _; exact List.isChain_nil
            | cons x t ih =>
              cases t with
              | nil => intro _ _; exact List.isChain_singleton x
              | cons y rs =>
                intro hch hnot0
                obtain ⟨hxy, hyrs⟩ := List.isChain_cons_cons.mp hch
                have hy_ne : y ≠ i0 := hnot0 y List.mem_cons_self
                have hy0 : y.1 ≠ 0 := fun h => hy_ne (Fin.ext h)
                exact List.isChain_cons_cons.mpr
                  ⟨hxy.2.resolve_left hy0,
                    ih hyrs (fun v hv => hnot0 v (List.mem_cons_of_mem y hv))⟩
          exact haux (a :: rest) (hQ'eq ▸ hQ'ch) (fun v hv hvi0 => hi0_not (hvi0 ▸ hv))
      exact hfinish_ord Q' hQ'nd (fun i => (hQ'mem i).mpr (hQcov i)) hQ'adj
    · -- Case 3 (`e_I = 2`, `P.head ∈ I, P.getLast ∈ I`): merge `(ps[q-1], ps[0])` into vertex `0` of `Fin (q-1)`.
      simp only [hHI, hLI, ↓reduceIte] at hq_eq
      set N := q - 1
      have hN_ge : 4 * d + 1 ≤ N := by omega
      have hN2 : 2 ≤ N := by omega
      have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      let idxExit (i : Fin N) : Fin q := ⟨i.1, by omega⟩
      let idxEntry (i : Fin N) : Fin q := if i.1 = 0 then ⟨q - 1, by omega⟩ else ⟨i.1, by omega⟩
      have hExit_inj : Function.Injective idxExit := fun a b h => Fin.ext (by simpa [idxExit] using h)
      have hEntry_inj : Function.Injective idxEntry := by
        intro a b h
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [idxEntry, ha, hb, ↓reduceIte, Fin.mk.injEq] at h; omega
        · simp only [idxEntry, ha, hb, ↓reduceIte, Fin.mk.injEq] at h; omega
        · simp only [idxEntry, ha, hb, ↓reduceIte, Fin.mk.injEq] at h; exact Fin.ext h
      have hExit_ne_Entry : ∀ i j : Fin N, i ≠ j → idxExit i ≠ idxEntry j := by
        intro i j hij heq
        by_cases hj : j.1 = 0
        · simp only [idxExit, idxEntry, hj, ↓reduceIte, Fin.mk.injEq] at heq; omega
        · simp only [idxExit, idxEntry, hj, ↓reduceIte, Fin.mk.injEq] at heq
          exact hij (Fin.ext heq)
      have hExit_S : ∀ i : Fin N, pLast (idxExit i) ∈ S := fun i => hpLast_S (idxExit i) (by dsimp [idxExit]; omega)
      have hEntry_S : ∀ j : Fin N, pHead (idxEntry j) ∈ S := fun j => by
        by_cases hj : j.1 = 0
        · simp only [idxEntry, hj, ↓reduceIte]; exact hpHead_S ⟨q - 1, by omega⟩ (by dsimp; omega)
        · simp only [idxEntry, hj, ↓reduceIte]; exact hpHead_S ⟨j.1, by omega⟩ (by dsimp; omega)
      let D : Fin N → Fin N → Prop := fun i j => i ≠ j ∧ G.Adj (pLast (idxExit i)) (pHead (idxEntry j))
      obtain ⟨Q, hQne, hQnd, hQlen, hQch, hQclose⟩ := digraph_hamCycle_of_nonDeg_le D
        (fun i h => h.1 rfl) (by rw [Fintype.card_fin]; exact hN_ge)
        (fun i => by
          refine le_trans ?_ (hnondeg _ (hExit_S i))
          refine Finset.card_le_card_of_injOn (fun j => pHead (idxEntry j)) ?_
            (fun a _ b _ h => hEntry_inj (hHead_inj h))
          intro j hj
          obtain ⟨_, hji, hnD⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hEntry_S j,
            (hLast_ne_Head _ _ (hExit_ne_Entry i j hji.symm)).symm,
            fun hadj => hnD ⟨hji.symm, hadj⟩⟩)
        (fun j => by
          refine le_trans ?_ (hnondeg _ (hEntry_S j))
          refine Finset.card_le_card_of_injOn (fun i => pLast (idxExit i)) ?_
            (fun a _ b _ h => hExit_inj (hLast_inj h))
          intro i hi
          obtain ⟨_, hij, hnD⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨hExit_S i,
            hLast_ne_Head _ _ (hExit_ne_Entry i j hij),
            fun hadj => hnD ⟨hij, hadj.symm⟩⟩)
      have hQcov : ∀ i : Fin N, i ∈ Q := fun i => by
        have hsub : Q.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
          rw [List.toFinset_card_of_nodup hQnd, hQlen])
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ i)
      let i0 : Fin N := ⟨0, by omega⟩
      obtain ⟨Q', hQ'ne, hQ'nd, _, hQ'mem, hQ'head, hQ'ch, hQ'close⟩ :=
        rotate_cycle_to_head hQne hQnd hQch hQclose (hQcov i0)
      let ord : List (Fin q) := Q'.map idxExit ++ [⟨q - 1, by omega⟩]
      have hord_nd : ord.Nodup := by
        rw [List.nodup_append]
        refine ⟨hQ'nd.map hExit_inj, List.nodup_singleton _, fun a ha b hb => ?_⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        intro heq
        have : i.1 = q - 1 := congrArg Fin.val heq
        omega
      have hord_cov : ∀ k : Fin q, k ∈ ord := fun k => by
        by_cases hk : k.1 < N
        · exact List.mem_append_left _ (List.mem_map.mpr
            ⟨⟨k.1, hk⟩, (hQ'mem ⟨k.1, hk⟩).mpr (hQcov ⟨k.1, hk⟩), Fin.ext rfl⟩)
        · have hkeq : k = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          exact List.mem_append_right _ (by simp [hkeq])
      have hQ'ch_mapped : (Q'.map idxExit).IsChain (fun a b => G.Adj (pLast a) (pHead b)) := by
        cases hQ'eq : Q' with
        | nil => exact (hQ'ne hQ'eq).elim
        | cons a rest =>
          have ha_eq : a = i0 := by simpa [hQ'eq] using hQ'head
          have hi0_not : i0 ∉ rest := by
            have := (List.nodup_cons.mp (hQ'eq ▸ hQ'nd)).1
            rwa [← ha_eq]
          have haux : ∀ (L : List (Fin N)), L.IsChain D → (∀ v ∈ L.tail, v ≠ i0) →
              (L.map idxExit).IsChain (fun u v => G.Adj (pLast u) (pHead v)) := by
            intro L
            induction L with
            | nil => intro _ _; exact List.isChain_nil
            | cons x t ih =>
              cases t with
              | nil => intro _ _; exact List.isChain_singleton _
              | cons y rs =>
                intro hch hnot0
                obtain ⟨hxy, hyrs⟩ := List.isChain_cons_cons.mp hch
                have hy0 : y.1 ≠ 0 := fun h => hnot0 y List.mem_cons_self (Fin.ext h)
                have hy_eq : idxEntry y = idxExit y := by simp [idxEntry, idxExit, hy0]
                rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
                exact ⟨hy_eq ▸ hxy.2, ih hyrs (fun v hv => hnot0 v (List.mem_cons_of_mem y hv))⟩
          exact haux (a :: rest) (hQ'eq ▸ hQ'ch) (fun v hv hvi0 => hi0_not (hvi0 ▸ hv))
      have hord_ch : ord.IsChain (fun a b => G.Adj (pLast a) (pHead b)) := by
        refine qs_isChain_append hQ'ch_mapped (List.isChain_singleton _) (fun hne1 _ => ?_)
        have hlast_eq : (Q'.map idxExit).getLast hne1 = idxExit (Q'.getLast hQ'ne) := by
          rw [List.getLast_map]
        rw [hlast_eq, List.head_singleton]
        have hcl := hQ'close.2
        rw [hQ'head] at hcl
        simpa [idxEntry, i0] using hcl
      exact hfinish_ord ord hord_nd hord_cov hord_ch
  intro P hPnd hPch hPcov
  have hPne : P ≠ [] := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty α)
    intro h; have := hPcov v₀; simp [h] at this
  rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ (P.head hPne)) with hHS | hHI <;>
  rcases Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ (P.getLast hPne)) with hLS | hLI
  · exact hmain P hPne hPnd hPch hPcov (Or.inl ⟨hHS, hLS⟩)
  · -- Reverse `P` to move the `I`-endpoint to the head!
    have hRne : P.reverse ≠ [] := by simpa using hPne
    have hRnd : P.reverse.Nodup := List.nodup_reverse.mpr hPnd
    have hRch : P.reverse.IsChain (cliqueCompletion G S).Adj :=
      List.isChain_reverse.mpr (hPch.imp (fun _ _ h => h.symm))
    have hRcov : ∀ x : α, x ∈ P.reverse := fun x => List.mem_reverse.mpr (hPcov x)
    exact hmain P.reverse hRne hRnd hRch hRcov
      (Or.inr (Or.inl ⟨by simpa using hLI, by simpa using hHS⟩))
  · exact hmain P hPne hPnd hPch hPcov (Or.inr (Or.inl ⟨hHI, hLS⟩))
  · exact hmain P hPne hPnd hPch hPcov (Or.inr (Or.inr ⟨hHI, hLI⟩))

/-- **ALL-`κ` BOUNDED-NON-DEGREE QUASI-SPLIT RESOLUTION (`quasiSplit_boundedNonDeg_wow199`)**:
For **every** `κ(G) ≥ 1` and **arbitrary** `G[S]` with maximum missing degree `≤ d`, every finite
connected nontrivial graph `G` satisfying `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`
with a partition `V(G) = S ⊔ I` where:
- `I` is an independent set,
- `disjNonAdjPairs G S = 0`,
- every `x ∈ S` has at most `d` non-neighbors in `S \ {x}`, and
- `I.card + 4 * d + 1 ≤ S.card`,
has a **Hamiltonian path**! -/
theorem quasiSplit_boundedNonDeg_wow199 [Nontrivial α]
    (G : SimpleGraph α) {S I : Finset α} {d : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hdisj0 : disjNonAdjPairs G S = 0)
    (hnondeg : open scoped Classical in
      ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card ≤ d)
    (hcard : I.card + 4 * d + 1 ≤ S.card)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  have hcommon : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → ∃ w ∈ I, G.Adj x w ∧ G.Adj y w :=
    fun _ hx _ hy hxy hnadj =>
      qs_common_nb_of_disjNonAdjPairs_zero hcov hIind hdisj0 hx hy hxy hnadj
  have hle : G ≤ cliqueCompletion G S := le_cliqueCompletion G S
  have hconn_cl : (cliqueCompletion G S).Connected := hconn.mono hle
  have hκ_mono : vertexConnectivity G ≤ vertexConnectivity (cliqueCompletion G S) :=
    vertexConnectivity_mono hle
  have htree_le : largestInducedTreeSize (cliqueCompletion G S) ≤ largestInducedTreeSize G :=
    qs_cliqueCompletion_tree_le hdisj hcov hIind hcommon
  have hκ_cl : largestInducedTreeSize (cliqueCompletion G S) - 2 ≤
      vertexConnectivity (cliqueCompletion G S) := by omega
  obtain ⟨u, v, p, hp⟩ := split_wow199_complete (cliqueCompletion G S)
    (qs_cliqueCompletion_isSplit hdisj hcov hIind) hconn_cl hκ_cl
  have hPcov : ∀ x : α, x ∈ p.support := fun x => List.count_pos_iff.mp (by rw [hp x]; omega)
  have hPnd : p.support.Nodup := List.nodup_iff_count_le_one.mpr (fun x => by rw [hp x])
  exact qs_rechain_from_cliqueCompletion hdisj hcov hIind hnondeg hcard
    p.support hPnd p.isChain_adj_support hPcov

/-- **Large-`S` Corollary (`quasiSplit_boundedNonDeg_largeS_wow199`)**:
Replaces `I.card + 4 * d + 1 ≤ S.card` by `2 * vertexConnectivity G + 8 * d + 3 ≤ S.card`,
using `generalSeparator_plotkin_bound` to deduce `2 * I.card ≤ S.card + 2 * κ(G) + 1`. -/
theorem quasiSplit_boundedNonDeg_largeS_wow199 [Nontrivial α]
    (G : SimpleGraph α) {S I : Finset α} {d : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hIind : G.IsIndepSet (I : Set α))
    (hdisj0 : disjNonAdjPairs G S = 0)
    (hnondeg : open scoped Classical in
      ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card ≤ d)
    (hS : 2 * vertexConnectivity G + 8 * d + 3 ≤ S.card)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  have hplot := generalSeparator_plotkin_bound G hconn hκ S
  rw [hdisj0, add_zero] at hplot
  have hSpos : 0 < S.card := by omega
  have hcomp_le : 2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      S.card + 2 * vertexConnectivity G + 1 := Nat.le_of_mul_le_mul_left hplot hSpos
  -- Since `I = Sᶜ` is independent, `G.induce Sᶜ` is edgeless, so `c(G - S) = I.card`.
  have hI_eq_comp : I.card = Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
    let H := G.induce ((S : Set α)ᶜ)
    have hwalk_eq : ∀ {x y : ↥((S : Set α)ᶜ)}, H.Walk x y → x = y := by
      intro x y w
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        have hxI : x.1 ∈ I := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x.1)).resolve_left x.2
        have hzI : z.1 ∈ I := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ z.1)).resolve_left z.2
        exact (hIind hxI hzI (G.ne_of_adj hadj) hadj).elim
    have hbij : Function.Bijective (fun v : ↥I =>
        H.connectedComponentMk ⟨v.1, fun hS' => Finset.disjoint_left.mp hdisj hS' v.2⟩) := by
      constructor
      · intro a b hab
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hab
        exact Subtype.ext (congrArg (fun x : ↥((S : Set α)ᶜ) => x.1) (hwalk_eq w))
      · intro C
        obtain ⟨v, rfl⟩ := Quot.exists_rep C
        have hvI : v.1 ∈ I := (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v.1)).resolve_left v.2
        exact ⟨⟨v.1, hvI⟩, rfl⟩
    rw [← Fintype.card_coe I, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective _ hbij)
  have hcard : I.card + 4 * d + 1 ≤ S.card := by omega
  exact quasiSplit_boundedNonDeg_wow199 G hdisj hcov hIind hdisj0 hnondeg hcard hconn hκ

end QuasiSplitBoundedNonDeg

/-! ### Part 3: Exact `P₃` (`Δ = 2`) Sharpness Counterexample Family `jungNetGraph k` -/

section JungNetSharpness

/-- The Jung–Net family `jungNetGraph k = K_k ∨ (Net ⊔ I_k)` on `Fin (2 * k + 6)`:
- `0 .. k - 1`: universal clique `K_k`,
- `k, k + 1, k + 2`: Net triangle `{c₁, c₂, c₃}`,
- `k + 3, k + 4, k + 5`: Net leaves `{ℓ₁, ℓ₂, ℓ₃}` with `ℓᵢ ~ cᵢ`,
- `k + 6 .. 2 * k + 5`: independent set `I_k`. -/
def jungNetGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 6)) where
  Adj a b := a ≠ b ∧ (
    a.1 < k ∨ b.1 < k ∨
    ((a.1 = k ∨ a.1 = k + 1 ∨ a.1 = k + 2) ∧ (b.1 = k ∨ b.1 = k + 1 ∨ b.1 = k + 2)) ∨
    (a.1 = k ∧ b.1 = k + 3) ∨ (a.1 = k + 3 ∧ b.1 = k) ∨
    (a.1 = k + 1 ∧ b.1 = k + 4) ∨ (a.1 = k + 4 ∧ b.1 = k + 1) ∨
    (a.1 = k + 2 ∧ b.1 = k + 5) ∨ (a.1 = k + 5 ∧ b.1 = k + 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Explicit re-partition `S' = K_k ∪ {c₂, c₃, ℓ₁}` of `jungNetGraph k` (missing only the `P₃`
centered at `ℓ₁` with leaves `c₂, c₃`). -/
def jungNetS (k : ℕ) : Finset (Fin (2 * k + 6)) :=
  Finset.univ.filter (fun v => v.1 < k ∨ v.1 = k + 1 ∨ v.1 = k + 2 ∨ v.1 = k + 3)

/-- Complementary independent set `I' = {c₁, ℓ₂, ℓ₃} ∪ I_k` of `jungNetGraph k`. -/
def jungNetI (k : ℕ) : Finset (Fin (2 * k + 6)) :=
  Finset.univ.filter (fun v => v.1 = k ∨ v.1 = k + 4 ∨ v.1 = k + 5 ∨ k + 6 ≤ v.1)

private lemma jungNet_not_hasHamiltonianPath (k : ℕ) :
    ¬ HasHamiltonianPath (jungNetGraph k) := by
  classical
  rintro ⟨_, _, p, hp⟩
  let P := p.support
  have hPcov : ∀ v : Fin (2 * k + 6), v ∈ P := fun v => List.count_pos_iff.mp (by rw [hp v]; omega)
  have hPnd : P.Nodup := List.nodup_iff_count_le_one.mpr (fun v => by rw [hp v])
  have hPch : P.IsChain (jungNetGraph k).Adj := p.isChain_adj_support
  have hPlen : P.length = 2 * k + 6 := by
    have hsub : P.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (hPcov v))
    rw [← List.toFinset_card_of_nodup hPnd, hsub, Finset.card_univ, Fintype.card_fin]
  let K : Finset (Fin (2 * k + 6)) := Finset.univ.filter (fun v => v.1 < k)
  have hKcard : K.card = k := by
    have heq : K = (Finset.range k).attach.image (fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
      ext v
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hv; exact ⟨v.1, hv, Fin.ext rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  -- Count starts and ends of maximal non-`K` runs in `P`.
  let Starts : Finset (Fin P.length) :=
    Finset.univ.filter (fun i => P[i.1]'i.2 ∉ K ∧ (i.1 = 0 ∨ P[i.1 - 1]'(by omega) ∈ K))
  let Ends : Finset (Fin P.length) :=
    Finset.univ.filter (fun i => P[i.1]'i.2 ∉ K ∧
      ∀ h : i.1 + 1 < P.length, P[i.1 + 1]'h ∈ K)
  have hStarts_le : Starts.card ≤ k + 1 := by
    let f : Fin P.length → Option (Fin (2 * k + 6)) := fun i =>
      if i.1 = 0 then none else some (P[i.1 - 1]'(by omega))
    have hsub : Starts.image f ⊆ insert none (K.image some) := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨_, _, h0K⟩ := Finset.mem_filter.mp hi
      by_cases h0 : i.1 = 0
      · simp [f, h0]
      · simp only [f, h0, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h0K.resolve_left h0, rfl⟩)
    have hinj : Set.InjOn f (Starts : Set (Fin P.length)) := by
      intro i _ j _ heq
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · simp [f, hi0, hj0] at heq
      · simp [f, hi0, hj0] at heq
      · simp only [f, hi0, hj0, ↓reduceIte, Option.some.injEq] at heq
        have := (List.Nodup.getElem_inj_iff hPnd).mp heq
        exact Fin.ext (by omega)
    calc Starts.card = (Starts.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (insert none (K.image some)).card := Finset.card_le_card hsub
      _ ≤ 1 + (K.image some).card := by
          have := Finset.card_insert_le (none : Option (Fin (2 * k + 6))) (K.image some); omega
      _ = k + 1 := by rw [Finset.card_image_of_injective K (Option.some_injective _), hKcard]; omega
  have hEnds_le : Ends.card ≤ k + 1 := by
    let g : Fin P.length → Option (Fin (2 * k + 6)) := fun i =>
      if h : i.1 + 1 < P.length then some (P[i.1 + 1]'h) else none
    have hsub : Ends.image g ⊆ insert none (K.image some) := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨_, _, h1K⟩ := Finset.mem_filter.mp hi
      by_cases h1 : i.1 + 1 < P.length
      · simp only [g, h1, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h1K h1, rfl⟩)
      · simp [g, h1]
    have hinj : Set.InjOn g (Ends : Set (Fin P.length)) := by
      intro i _ j _ heq
      by_cases hi1 : i.1 + 1 < P.length <;> by_cases hj1 : j.1 + 1 < P.length
      · simp only [g, hi1, hj1, ↓reduceDIte, Option.some.injEq] at heq
        have := (List.Nodup.getElem_inj_iff hPnd).mp heq
        exact Fin.ext (by omega)
      · simp [g, hi1, hj1] at heq
      · simp [g, hi1, hj1] at heq
      · exact Fin.ext (by omega)
    calc Ends.card = (Ends.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (insert none (K.image some)).card := Finset.card_le_card hsub
      _ ≤ 1 + (K.image some).card := by
          have := Finset.card_insert_le (none : Option (Fin (2 * k + 6))) (K.image some); omega
      _ = k + 1 := by rw [Finset.card_image_of_injective K (Option.some_injective _), hKcard]; omega
  -- Every vertex `u ∈ I_k` (`k + 6 ≤ u.1`) has ALL neighbors in `K`, so its index is in BOTH `Starts` and `Ends`!
  let IkIdx : Finset (Fin P.length) := Finset.univ.filter (fun i => k + 6 ≤ (P[i.1]'i.2).1)
  have hIk_card : IkIdx.card = k := by
    have hsub : IkIdx.image (fun i : Fin P.length => P[i.1]'i.2) =
        Finset.univ.filter (fun v : Fin (2 * k + 6) => k + 6 ≤ v.1) := by
      ext v
      simp only [Finset.mem_image, IkIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, heq⟩; rwa [← heq]
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hPcov v)
        exact ⟨⟨j, hj⟩, hv, rfl⟩
    have hinj : Set.InjOn (fun i : Fin P.length => P[i.1]'i.2) (IkIdx : Set (Fin P.length)) :=
      fun a _ b _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp heq)
    rw [← Finset.card_image_of_injOn hinj, hsub]
    have heq : Finset.univ.filter (fun v : Fin (2 * k + 6) => k + 6 ≤ v.1) =
        (Finset.range k).attach.image
          (fun j => ⟨k + 6 + j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hv; exact ⟨v.1 - (k + 6), by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, _, rfl⟩; dsimp; omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_attach, Finset.card_range]
  have hIk_sub_Starts : IkIdx ⊆ Starts := by
    intro i hi
    have hge : k + 6 ≤ (P[i.1]'i.2).1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [K]; omega, ?_⟩
    by_cases h0 : i.1 = 0
    · exact Or.inl h0
    · right
      have hadj : (jungNetGraph k).Adj (P[i.1 - 1]'(by omega)) (P[i.1]'i.2) := by
        have h1 := List.isChain_iff_getElem.mp hPch (i.1 - 1) (by omega)
        have heq : i.1 - 1 + 1 = i.1 := by omega
        simpa [heq] using h1
      simp only [jungNetGraph] at hadj
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hadj.2 with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hIk_sub_Ends : IkIdx ⊆ Ends := by
    intro i hi
    have hge : k + 6 ≤ (P[i.1]'i.2).1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [K]; omega, fun h1 => ?_⟩
    have hadj : (jungNetGraph k).Adj (P[i.1]'i.2) (P[i.1 + 1]'h1) :=
      List.isChain_iff_getElem.mp hPch i.1 h1
    simp only [jungNetGraph] at hadj
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj.2 with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hStarts_net : (Starts \ IkIdx).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hIk_sub_Starts, hIk_card]; omega
  have hEnds_net : (Ends \ IkIdx).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hIk_sub_Ends, hIk_card]; omega
  -- The 3 Net leaves `{k + 3, k + 4, k + 5}` each have ONLY ONE neighbor outside `K`, so each must lie in `(Starts \ IkIdx) ∪ (Ends \ IkIdx)`!
  let LeafIdx : Finset (Fin P.length) :=
    Finset.univ.filter (fun i =>
      (P[i.1]'i.2).1 = k + 3 ∨ (P[i.1]'i.2).1 = k + 4 ∨ (P[i.1]'i.2).1 = k + 5)
  have hLeaf_card : LeafIdx.card = 3 := by
    have hsub : LeafIdx.image (fun i : Fin P.length => P[i.1]'i.2) =
        {⟨k + 3, by omega⟩, ⟨k + 4, by omega⟩, ⟨k + 5, by omega⟩} := by
      ext v
      simp only [Finset.mem_image, LeafIdx, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨i, hi, heq⟩; rwa [← heq]
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hPcov v)
        exact ⟨⟨j, hj⟩, hv, rfl⟩
    have hinj : Set.InjOn (fun i : Fin P.length => P[i.1]'i.2) (LeafIdx : Set (Fin P.length)) :=
      fun a _ b _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hPnd).mp heq)
    rw [← Finset.card_image_of_injOn hinj, hsub]
    have h1 : (⟨k + 3, by omega⟩ : Fin (2 * k + 6)) ≠ ⟨k + 4, by omega⟩ := by simp [Fin.ext_iff]
    have h2 : (⟨k + 3, by omega⟩ : Fin (2 * k + 6)) ≠ ⟨k + 5, by omega⟩ := by simp [Fin.ext_iff]
    have h3 : (⟨k + 4, by omega⟩ : Fin (2 * k + 6)) ≠ ⟨k + 5, by omega⟩ := by simp [Fin.ext_iff]
    simp [h1, h2, h3]
  have hLeaf_sub : LeafIdx ⊆ (Starts \ IkIdx) ∪ (Ends \ IkIdx) := by
    intro i hi
    have hleaf := (Finset.mem_filter.mp hi).2
    have hi_not_Ik : i ∉ IkIdx := by
      intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
    have hi_not_K : P[i.1]'i.2 ∉ K := by simp [K]; omega
    by_cases hS : i ∈ Starts
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS, hi_not_Ik⟩)
    · by_cases hE : i ∈ Ends
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE, hi_not_Ik⟩)
      · exfalso
        have hi0 : 0 < i.1 := by
          by_contra h0; exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_K, Or.inl (by omega)⟩)
        have hprev_notK : P[i.1 - 1]'(by omega) ∉ K := fun h =>
          hS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_K, Or.inr h⟩)
        have hi1 : i.1 + 1 < P.length := by
          by_contra h1; exact hE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_K, fun h => (h1 h).elim⟩)
        have hnext_notK : P[i.1 + 1]'hi1 ∉ K := fun h =>
          hE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_K, fun _ => h⟩)
        have hadj_prev : (jungNetGraph k).Adj (P[i.1 - 1]'(by omega)) (P[i.1]'i.2) := by
          have h1 := List.isChain_iff_getElem.mp hPch (i.1 - 1) (by omega)
          have heq : i.1 - 1 + 1 = i.1 := by omega
          simpa [heq] using h1
        have hadj_next : (jungNetGraph k).Adj (P[i.1]'i.2) (P[i.1 + 1]'hi1) :=
          List.isChain_iff_getElem.mp hPch i.1 hi1
        have hp_ge : k ≤ (P[i.1 - 1]'(by omega)).1 := by simp [K] at hprev_notK; exact hprev_notK
        have hn_ge : k ≤ (P[i.1 + 1]'hi1).1 := by simp [K] at hnext_notK; exact hnext_notK
        have hne_pn : P[i.1 - 1]'(by omega) ≠ P[i.1 + 1]'hi1 := fun heq => by
          have := (List.Nodup.getElem_inj_iff hPnd).mp heq; omega
        have hval_ne : (P[i.1 - 1]'(by omega)).1 ≠ (P[i.1 + 1]'hi1).1 := fun h => hne_pn (Fin.ext h)
        simp only [jungNetGraph] at hadj_prev hadj_next
        rcases hleaf with h3 | h4 | h5
        · have hp_eq : (P[i.1 - 1]'(by omega)).1 = k := by
            rcases hadj_prev.2 with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hn_eq : (P[i.1 + 1]'hi1).1 = k := by
            rcases hadj_next.2 with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          omega
        · have hp_eq : (P[i.1 - 1]'(by omega)).1 = k + 1 := by
            rcases hadj_prev.2 with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hn_eq : (P[i.1 + 1]'hi1).1 = k + 1 := by
            rcases hadj_next.2 with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          omega
        · have hp_eq : (P[i.1 - 1]'(by omega)).1 = k + 2 := by
            rcases hadj_prev.2 with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hn_eq : (P[i.1 + 1]'hi1).1 = k + 2 := by
            rcases hadj_next.2 with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          omega
  have hle3 : LeafIdx.card ≤ (Starts \ IkIdx).card + (Ends \ IkIdx).card :=
    (Finset.card_le_card hLeaf_sub).trans (Finset.card_union_le _ _)
  omega

private lemma jungNet_cliqueCompletion_hasHamiltonianPath (k : ℕ) (hk : 2 ≤ k) :
    HasHamiltonianPath (cliqueCompletion (jungNetGraph k) (jungNetS k)) := by
  let Gc := cliqueCompletion (jungNetGraph k) (jungNetS k)
  -- Prefix alternating `I_k` and `K_k`: `[k + 6, 0, k + 7, 1, ..., 2k + 5, k - 1]`
  let altPair (j : Fin k) : List (Fin (2 * k + 6)) := [⟨k + 6 + j.1, by omega⟩, ⟨j.1, by omega⟩]
  let pref : List (Fin (2 * k + 6)) := (List.finRange k).flatMap altPair
  let suff : List (Fin (2 * k + 6)) :=
    [⟨k + 4, by omega⟩, ⟨k + 1, by omega⟩, ⟨k, by omega⟩,
     ⟨k + 3, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 5, by omega⟩]
  let L : List (Fin (2 * k + 6)) := pref ++ suff
  have hpref_mem : ∀ v : Fin (2 * k + 6), v ∈ pref ↔ v.1 < k ∨ k + 6 ≤ v.1 := by
    intro v
    simp only [pref, List.mem_flatMap, List.mem_finRange, true_and, altPair, List.mem_cons,
      List.not_mem_nil, or_false, Fin.ext_iff]
    constructor
    · rintro ⟨j, h | h⟩ <;> omega
    · rintro (h | h)
      · exact ⟨⟨v.1, h⟩, Or.inr rfl⟩
      · exact ⟨⟨v.1 - (k + 6), by omega⟩, Or.inl (by dsimp; omega)⟩
  have hLcov : ∀ v : Fin (2 * k + 6), v ∈ L := fun v => by
    simp only [L, List.mem_append, hpref_mem, suff, List.mem_cons, List.not_mem_nil, or_false,
      Fin.ext_iff]
    omega
  have hpref_len : pref.length = 2 * k := by
    simp [pref, List.length_flatMap, altPair, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.mul_comm]
  have hLlen : L.length = Fintype.card (Fin (2 * k + 6)) := by
    simp [L, hpref_len, suff]
  have hLnd : L.Nodup := by
    have hnodup_of_card : ∀ (xs : List (Fin (2 * k + 6))), xs.length ≤ xs.toFinset.card → xs.Nodup := by
      intro xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hle
        by_cases hat : a ∈ t
        · have hsub : (a :: t).toFinset = t.toFinset := by
            ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
            exact ⟨fun h => h.elim (fun heq => heq ▸ hat) id, Or.inr⟩
          have htcard : t.toFinset.card ≤ t.length := List.toFinset_card_le t
          rw [hsub, List.length_cons] at hle; omega
        · refine List.nodup_cons.mpr ⟨hat, ih ?_⟩
          rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hat),
            List.length_cons] at hle
          omega
    have h1 : L.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (hLcov v))
    exact hnodup_of_card L (by rw [h1, Finset.card_univ, hLlen])
  -- Prove `pref` is a `Gc.Adj`-chain ending in `K_k`.
  have hpref_ch : ∀ (t : ℕ) (ht : t ≤ k),
      let P_t := ((List.finRange k).take t).flatMap altPair
      P_t.IsChain Gc.Adj ∧ ∀ hne : P_t ≠ [], (P_t.getLast hne).1 < k := by
    intro t
    induction t with
    | zero => intro _; exact ⟨by simp, fun h => (h rfl).elim⟩
    | succ t ih =>
      intro ht
      have htake : (List.finRange k).take (t + 1) = (List.finRange k).take t ++ [⟨t, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      obtain ⟨hch_t, hlast_t⟩ := ih (by omega)
      have hflat : ((List.finRange k).take (t + 1)).flatMap altPair =
          ((List.finRange k).take t).flatMap altPair ++ altPair ⟨t, by omega⟩ := by
        rw [htake, List.flatMap_append, List.flatMap_singleton]
      rw [hflat]
      have halt_ch : (altPair ⟨t, by omega⟩).IsChain Gc.Adj := by
        refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨by simp [Fin.ext_iff], Or.inr (Or.inl (by dsimp; omega))⟩,
          List.isChain_singleton _⟩
      refine ⟨qs_isChain_append hch_t halt_ch (fun h1ne _ => ?_), fun hne => ?_⟩
      · have hlt := hlast_t h1ne
        have hhd : ((altPair ⟨t, by omega⟩).head (List.cons_ne_nil _ _)).1 = k + 6 + t := rfl
        exact Or.inl ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl hlt⟩
      · have halt_ne : altPair ⟨t, by omega⟩ ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast_append_of_ne_nil _ halt_ne]
        simp [altPair]; omega
  obtain ⟨hpref_isCh, hpref_last⟩ := hpref_ch k le_rfl
  have hpref_eq_take : ((List.finRange k).take k).flatMap altPair = pref := by
    rw [List.take_of_length_le (by simp)]
  rw [hpref_eq_take] at hpref_isCh hpref_last
  have hsuff_ch : suff.IsChain Gc.Adj := by
    refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨by simp [Fin.ext_iff], by right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩⟩, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨by simp [Fin.ext_iff], by right; right; left; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩⟩, ?_⟩
    refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨by simp [Fin.ext_iff], by right; right; right; left; exact ⟨rfl, rfl⟩⟩, ?_⟩
    -- The single clique-completion edge `ℓ₁ (k + 3) ~ c₃ (k + 2)` inside `S'`!
    refine List.isChain_cons_cons.mpr ⟨Or.inr ⟨?_, ?_, by simp [Fin.ext_iff]⟩, ?_⟩
    · simp [jungNetS]
    · simp [jungNetS]
    refine List.isChain_cons_cons.mpr ⟨Or.inl ⟨by simp [Fin.ext_iff], by right; right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩⟩,
      List.isChain_singleton _⟩
  have hLch : L.IsChain Gc.Adj := by
    refine qs_isChain_append hpref_isCh hsuff_ch (fun h1ne _ => ?_)
    have hlt := hpref_last h1ne
    exact Or.inl ⟨fun heq => by have := congrArg Fin.val heq; dsimp [suff] at this; omega,
      Or.inl hlt⟩
  have : Nonempty (Fin (2 * k + 6)) := ⟨⟨0, by omega⟩⟩
  exact hasHamiltonianPath_of_chain L hLnd hLch hLcov

/-- **EXACT `P₃` (`Δ = 2`) CLIQUE-COMPLETION LIFTING SHARPNESS (`not_cliqueCompletion_lifting_P3`)**:
For **every** `k ≥ 2`, the graph `jungNetGraph k` (`K_k ∨ (Net ⊔ I_k)`) with partition
`(jungNetS k, jungNetI k)` satisfies:
1. `(jungNetGraph k).Connected`,
2. `Disjoint (jungNetS k) (jungNetI k)` and `jungNetS k ∪ jungNetI k = Finset.univ`,
3. `(jungNetGraph k).IsIndepSet (jungNetI k : Set _)`,
4. `disjNonAdjPairs (jungNetGraph k) (jungNetS k) = 0`,
5. maximum missing degree in `jungNetS k` is **exactly `2`** (a single missing `P₃`),
6. `HasHamiltonianPath (cliqueCompletion (jungNetGraph k) (jungNetS k))`, yet
7. `¬ HasHamiltonianPath (jungNetGraph k)`.

This proves Stage 5's matching-deleted clique threshold (`Δ(compl(G[S])) ≤ 1`) in
`quasiSplit_matching_wow199_complete` is exact-sharp for unrestricted clique-completion lifting. -/
theorem not_cliqueCompletion_lifting_P3 (k : ℕ) (hk : 2 ≤ k) :
    open scoped Classical in
    let G := jungNetGraph k
    let S' := jungNetS k
    let I' := jungNetI k
    G.Connected ∧
    Disjoint S' I' ∧
    S' ∪ I' = Finset.univ ∧
    G.IsIndepSet (I' : Set (Fin (2 * k + 6))) ∧
    disjNonAdjPairs G S' = 0 ∧
    ((∀ x ∈ S', (S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 2) ∧
      (∃ x ∈ S', (S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card = 2)) ∧
    HasHamiltonianPath (cliqueCompletion G S') ∧
    ¬ HasHamiltonianPath G := by
  classical
  let G := jungNetGraph k
  let S' := jungNetS k
  let I' := jungNetI k
  have hconn : G.Connected := by
    have : Nonempty (Fin (2 * k + 6)) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b => ?_⟩
    let v0 : Fin (2 * k + 6) := ⟨0, by omega⟩
    have hreach0 : ∀ v : Fin (2 * k + 6), G.Reachable v0 v := fun v => by
      by_cases hv : v = v0
      · rw [hv]
      · exact (show G.Adj v0 v from ⟨Ne.symm hv, Or.inl (by dsimp [v0]; omega)⟩).reachable
    exact (hreach0 a).symm.trans (hreach0 b)
  have hdisj : Disjoint S' I' := by
    rw [Finset.disjoint_left]
    intro v hvS hvI
    simp only [S', I', jungNetS, jungNetI, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvI
    omega
  have hcov : S' ∪ I' = Finset.univ := by
    ext v
    simp only [S', I', jungNetS, jungNetI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hIind : G.IsIndepSet (I' : Set (Fin (2 * k + 6))) := by
    intro a ha b hb _ hadj
    simp only [I', jungNetI, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    simp only [G, jungNetGraph] at hadj
    rcases hadj.2 with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hdisj0 : disjNonAdjPairs G S' = 0 := by
    unfold disjNonAdjPairs
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hne, hnadj, hD⟩
    obtain ⟨hxS, hyS⟩ := Finset.mem_product.mp hp
    simp only [S', jungNetS, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hyS
    -- Any non-adjacent distinct pair in `S'` must lie in `{k+1, k+2, k+3}`, and `c₁ = k ∈ I'` is adjacent to all three!
    have hx3 : p.1.1 = k + 1 ∨ p.1.1 = k + 2 ∨ p.1.1 = k + 3 := by
      rcases hxS with hlt | h
      · exact (hnadj ⟨hne, Or.inl hlt⟩).elim
      · exact h
    have hy3 : p.2.1 = k + 1 ∨ p.2.1 = k + 2 ∨ p.2.1 = k + 3 := by
      rcases hyS with hlt | h
      · exact (hnadj ⟨hne, Or.inr (Or.inl hlt)⟩).elim
      · exact h
    let c1 : Fin (2 * k + 6) := ⟨k, by omega⟩
    have hc1NS : c1 ∉ S' := by simp [S', jungNetS, c1]
    have hx_c1 : G.Adj p.1 c1 := by
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega, ?_⟩
      rcases hx3 with h | h | h
      · right; right; left; exact ⟨Or.inr (Or.inl h), Or.inl rfl⟩
      · right; right; left; exact ⟨Or.inr (Or.inr h), Or.inl rfl⟩
      · right; right; right; right; left; exact ⟨h, rfl⟩
    have hy_c1 : G.Adj p.2 c1 := by
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp [c1] at this; omega, ?_⟩
      rcases hy3 with h | h | h
      · right; right; left; exact ⟨Or.inr (Or.inl h), Or.inl rfl⟩
      · right; right; left; exact ⟨Or.inr (Or.inr h), Or.inl rfl⟩
      · right; right; right; right; left; exact ⟨h, rfl⟩
    let C := (G.induce ((S' : Set (Fin (2 * k + 6)))ᶜ)).connectedComponentMk ⟨c1, hc1NS⟩
    exact Finset.disjoint_left.mp hD
      (mem_compNbhd.mpr ⟨⟨c1, hc1NS⟩, rfl, hx_c1⟩)
      (mem_compNbhd.mpr ⟨⟨c1, hc1NS⟩, rfl, hy_c1⟩)
  have hnondeg_le2 : ∀ x ∈ S', (S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card ≤ 2 := by
    intro x hx
    have hsub : S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y) ⊆
        ({⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩} : Finset (Fin (2 * k + 6))).erase x := by
      intro y hy
      obtain ⟨hyS, hyx, hnadj⟩ := Finset.mem_filter.mp hy
      simp only [S', jungNetS, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
      refine Finset.mem_erase.mpr ⟨hyx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      rcases hyS with hlt | h
      · exact (hnadj ⟨hyx.symm, Or.inr (Or.inl hlt)⟩).elim
      · exact h
    by_cases hx3 : x ∈ ({⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩} : Finset (Fin (2 * k + 6)))
    · calc (S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card
          ≤ (({⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩} : Finset (Fin (2 * k + 6))).erase x).card :=
            Finset.card_le_card hsub
        _ ≤ 3 - 1 := by
            rw [Finset.card_erase_of_mem hx3]
            have := Finset.card_le_three (a := (⟨k + 1, by omega⟩ : Fin (2 * k + 6)))
              (b := ⟨k + 2, by omega⟩) (c := ⟨k + 3, by omega⟩)
            omega
        _ = 2 := rfl
    · -- `x.1 < k`, so `x` is universal and misses 0 vertices!
      have hxlt : x.1 < k := by
        simp only [S', jungNetS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx3
        omega
      have hemp : S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ ⟨hyx, hnadj⟩
        exact hnadj ⟨hyx.symm, Or.inl hxlt⟩
      rw [hemp, Finset.card_empty]; omega
  have hnondeg_eq2 : ∃ x ∈ S', (S'.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card = 2 := by
    let l1 : Fin (2 * k + 6) := ⟨k + 3, by omega⟩
    refine ⟨l1, by simp [S', jungNetS, l1], ?_⟩
    have heq : S'.filter (fun y => y ≠ l1 ∧ ¬ G.Adj l1 y) =
        {⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} := by
      ext y
      simp only [S', jungNetS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, l1, G, jungNetGraph]
      constructor
      · rintro ⟨hyS, hyl, hnadj⟩
        rcases hyS with hlt | h1 | h2 | h3
        · exact (hnadj ⟨Ne.symm hyl, Or.inr (Or.inl hlt)⟩).elim
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hyl (Fin.ext h3)).elim
      · rintro (h1 | h2)
        · refine ⟨Or.inr (Or.inl h1), fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩
          rintro ⟨_, h⟩
          omega
        · refine ⟨Or.inr (Or.inr (Or.inl h2)), fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, ?_⟩
          rintro ⟨_, h⟩
          omega
    rw [heq, Finset.card_pair (by simp [Fin.ext_iff])]
  exact ⟨hconn, hdisj, hcov, hIind, hdisj0, ⟨hnondeg_le2, hnondeg_eq2⟩,
    jungNet_cliqueCompletion_hasHamiltonianPath k hk, jungNet_not_hasHamiltonianPath k⟩

end JungNetSharpness

end WOW199
