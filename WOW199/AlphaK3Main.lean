/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import WOW199.AlphaK3Context
public import WOW199.AlphaK3Base
public import WOW199.AlphaK3Subcases
public import WOW199.AlphaK3CaseB
public import WOW199.AlphaK3CaseACore
public import WOW199.AlphaK3CaseA
public import WOW199.BalancedIndepUpgrades

/-!
# Full `α(G) ≤ κ(G) + 3` Traceability Closure & All-`κ` Order Upgrades (`|V| ≤ 2κ + 7`, `|V| ≤ 2κ + 8`)

This module completes the unconditional Stage 6 closure of WOWII Conjecture 199 for:
1. **`wow199_traceable_of_alpha_le_kappa_add_three`**: Every finite connected nontrivial graph `G`
   satisfying `tree(G) - 2 ≤ κ(G)` and `α(G) ≤ κ(G) + 3` has a Hamiltonian path (`HasHamiltonianPath G`).
2. **`wow199_traceable_of_card_le_two_kappa_add_seven`**: Every finite connected nontrivial graph `G`
   satisfying `tree(G) - 2 ≤ κ(G)` and `|V(G)| ≤ 2κ(G) + 7` has a Hamiltonian path.
3. **`wow199_traceable_of_card_le_two_kappa_add_eight`**: Every finite connected nontrivial graph `G`
   satisfying `tree(G) - 2 ≤ κ(G)` and `|V(G)| ≤ 2κ(G) + 8` has a Hamiltonian path.

## Proof Architecture
- **Section 1**: `TwoCompCore` path-and-separator engine (`rng`/`rng_split`, permutation-based
  path contradictions, `ham_cycle_tail_clique`, `m_cap_boundary`, front/tail/interior rewirings).
- **Section 2**: Unconditional `TwoCompCore.false` (eliminating two distinct components off a
  lex-extremal cycle `C` in Subcase B2 when `X₁ ≠ X₂`, across Cases 1, 2, 3B, and 3A).
- **Section 3**: `ak3_c_eq_one_subcaseB2` (`c(H - V(C)) = 1` in Subcase B2, handling `X₁ = X₂`
  via `PathCore.tight_alpha_false` and `X₁ ≠ X₂` via double contraction to `TwoCompCore`).
- **Section 4**: Subcase B2 closure (`hno_sing_U`, `hs_ge4` eliminating `s ∈ {1, 2, 3}` via
  `ak3_b_le_two_path_cover` + `Y^*` teleporter, `B2Setup` construction, and `b2_not_caseA ctx (b2_exists_caseA ctx)`)
  and the three headline theorems.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

local infixl:50 " ~ " => List.Perm

/-! ### Section 1: Generic List/Chain Helpers & `TwoCompCore` Path Engine -/

private lemma m_chain_app {β : Type*} {G : SimpleGraph β} {A B : List β}
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj) (hAne : A ≠ []) (hBne : B ≠ [])
    (hadj : G.Adj (A.getLast hAne) (B.head hBne)) : (A ++ B).IsChain G.Adj :=
  isChain_append_adj_of hA hB (fun _ _ => hadj)

private lemma m_chain_app_cons {β : Type*} {G : SimpleGraph β} {A B : List β} {x : β}
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj) (hAne : A ≠ []) (hBne : B ≠ [])
    (h1 : G.Adj (A.getLast hAne) x) (h2 : G.Adj x (B.head hBne)) :
    (A ++ x :: B).IsChain G.Adj :=
  m_chain_app hA (isChain_cons_of_head hBne h2 hB) hAne (List.cons_ne_nil x B)
    (by simpa only [List.head_cons] using h1)

private lemma m_nodup_consec_right {β : Type*} {P A₁ B₁ A₂ B₂ : List β} {u v₁ v₂ : β}
    (hnd : P.Nodup) (h1 : P = A₁ ++ u :: v₁ :: B₁) (h2 : P = A₂ ++ u :: v₂ :: B₂) :
    v₁ = v₂ := by
  have h1' : (A₁ ++ u :: v₁ :: B₁).Nodup := h1 ▸ hnd
  have heq : A₁ ++ u :: v₁ :: B₁ = A₂ ++ u :: v₂ :: B₂ := h1.symm.trans h2
  have hlen : A₁.length = A₂.length := by
    have hidx1 : (A₁ ++ u :: v₁ :: B₁)[A₁.length]'(by simp) = u := by simp
    have hidx2 : (A₂ ++ u :: v₂ :: B₂)[A₂.length]'(by simp) = u := by simp
    have hidx2' : (A₁ ++ u :: v₁ :: B₁)[A₂.length]'(by rw [heq]; simp) = u := by
      simp only [heq]; exact hidx2
    exact (List.Nodup.getElem_inj_iff h1').mp (hidx1.trans hidx2'.symm)
  have hget1 : (A₁ ++ u :: v₁ :: B₁)[A₁.length + 1]'(by simp) = v₁ := by
    rw [List.getElem_append_right (by omega)]; simp
  have hget2 : (A₂ ++ u :: v₂ :: B₂)[A₂.length + 1]'(by simp) = v₂ := by
    rw [List.getElem_append_right (by omega)]; simp
  rw [← hget1, ← hget2]
  simp only [heq, hlen]

private lemma m_nodup_consec_left {β : Type*} {P A₁ B₁ A₂ B₂ : List β} {u₁ u₂ v : β}
    (hnd : P.Nodup) (h1 : P = A₁ ++ u₁ :: v :: B₁) (h2 : P = A₂ ++ u₂ :: v :: B₂) :
    u₁ = u₂ := by
  have hr1 : P.reverse = B₁.reverse ++ v :: u₁ :: A₁.reverse := by
    rw [h1]; simp [List.append_assoc]
  have hr2 : P.reverse = B₂.reverse ++ v :: u₂ :: A₂.reverse := by
    rw [h2]; simp [List.append_assoc]
  exact m_nodup_consec_right (List.nodup_reverse.mpr hnd) hr1 hr2

private lemma m_idxOf_lt_of_append {β : Type*} [DecidableEq β] {P A B : List β} {u v : β}
    (hnd : P.Nodup) (hP : P = A ++ B) (hu : u ∈ A) (hv : v ∈ B) :
    P.idxOf u < P.idxOf v := by
  subst hP
  have hnd' := List.nodup_append.mp hnd
  have hvA : v ∉ A := fun h => hnd'.2.2 v h v hv rfl
  have h1 : (A ++ B).idxOf u = A.idxOf u := List.idxOf_append_of_mem hu
  have h2 : (A ++ B).idxOf v = A.length + B.idxOf v := List.idxOf_append_of_notMem hvA
  have h3 : A.idxOf u < A.length := List.idxOf_lt_length_iff.mpr hu
  omega

private lemma m_list_split_int {β : Type*} {G : SimpleGraph β} {L : List β} (hLne : L ≠ [])
    (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    {w : β} (hw : w ∈ L) (hwh : w ≠ L.head hLne) (hwl : w ≠ L.getLast hLne) :
    ∃ L1 L2 : List β, ∃ (hL1ne : L1 ≠ []) (hL2ne : L2 ≠ []),
      L = L1 ++ w :: L2 ∧
      L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧
      G.Adj (L1.getLast hL1ne) w ∧ G.Adj w (L2.head hL2ne) ∧
      L1.head hL1ne = L.head hLne ∧ L2.getLast hL2ne = L.getLast hLne := by
  obtain ⟨L1, L2, hLeq⟩ := List.append_of_mem hw
  have hL1ne : L1 ≠ [] := by
    intro h0; subst h0; apply hwh
    have hL' : L = w :: L2 := by simpa using hLeq
    simp [hL']
  have hL2ne : L2 ≠ [] := by
    intro h0; subst h0; apply hwl
    have hL' : L = L1 ++ [w] := hLeq
    simp [hL', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  have hch := hLeq ▸ hLch
  have hL1ch : L1.IsChain G.Adj := isChain_of_append_l_bj hch
  have ⟨hwL2, hL2ch⟩ := isChain_cons_head_tail hL2ne (isChain_of_append_r_bj hch)
  have hL1w : G.Adj (L1.getLast hL1ne) w := adj_across_append_bj hch hL1ne (List.cons_ne_nil _ _)
  have hL1h : L1.head hL1ne = L.head hLne := by
    simp only [hLeq, List.head_append_of_ne_nil hL1ne]
  have hL2l : L2.getLast hL2ne = L.getLast hLne := by
    simp only [hLeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hL2ne]
  have _ := hLnd
  exact ⟨L1, L2, hL1ne, hL2ne, hLeq, hL1ch, hL2ch, hL1w, hwL2, hL1h, hL2l⟩

private lemma m_list_first_adj_split {β : Type*} {G : SimpleGraph β} {L : List β} {a : β}
    (hLne : L ≠ []) (hLch : L.IsChain G.Adj)
    (hha : ¬ G.Adj a (L.head hLne)) (hla : ¬ G.Adj a (L.getLast hLne))
    (hex : ∃ w ∈ L, G.Adj a w) :
    ∃ L1 L2 : List β, ∃ (z : β) (hL1ne : L1 ≠ []) (hL2ne : L2 ≠ []),
      L = L1 ++ z :: L2 ∧ G.Adj a z ∧ (∀ y ∈ L1, ¬ G.Adj a y) ∧
      L1.IsChain G.Adj ∧ L2.IsChain G.Adj ∧
      G.Adj (L1.getLast hL1ne) z ∧ G.Adj z (L2.head hL2ne) ∧
      L1.head hL1ne = L.head hLne ∧ L2.getLast hL2ne = L.getLast hLne := by
  classical
  have hex_i : ∃ i : ℕ, ∃ hi : i < L.length, G.Adj a (L[i]'hi) := by
    obtain ⟨w, hwL, haw⟩ := hex
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwL
    exact ⟨i, hi, haw⟩
  let m := Nat.find hex_i
  have hm_spec : ∃ hi : m < L.length, G.Adj a (L[m]'hi) := Nat.find_spec hex_i
  obtain ⟨hm_lt, hm_adj⟩ := hm_spec
  have hm_min : ∀ i < m, ∀ hi : i < L.length, ¬ G.Adj a (L[i]'hi) := fun i hi hlt hadj =>
    Nat.find_min hex_i hi ⟨hlt, hadj⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    apply hha
    rw [List.head_eq_getElem_zero]
    convert hm_adj using 2; omega
  have hm_lt_last : m + 1 < L.length := by
    by_contra hge
    have hml : m = L.length - 1 := by omega
    apply hla
    rw [List.getLast_eq_getElem]
    convert hm_adj using 2; omega
  let L1 := L.take m
  let z := L[m]'hm_lt
  let L2 := L.drop (m + 1)
  have hLeq : L = L1 ++ z :: L2 := by
    have h1 := (List.take_append_drop m L).symm
    have h2 : L.drop m = z :: L2 := List.drop_eq_getElem_cons hm_lt
    simpa only [L1, h2] using h1
  have hL1ne : L1 ≠ [] := List.ne_nil_of_length_pos (by simp [L1]; omega)
  have hL2ne : L2 ≠ [] := List.ne_nil_of_length_pos (by simp [L2]; omega)
  have hch := hLeq ▸ hLch
  have hL1ch : L1.IsChain G.Adj := isChain_of_append_l_bj hch
  have ⟨hzL2, hL2ch⟩ := isChain_cons_head_tail hL2ne (isChain_of_append_r_bj hch)
  have hL1z : G.Adj (L1.getLast hL1ne) z := adj_across_append_bj hch hL1ne (List.cons_ne_nil _ _)
  have hL1h : L1.head hL1ne = L.head hLne := by simp only [hLeq, List.head_append_of_ne_nil hL1ne]
  have hL2l : L2.getLast hL2ne = L.getLast hLne := by
    simp only [hLeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hL2ne]
  have hL1_no : ∀ y ∈ L1, ¬ G.Adj a y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hilt : i < m := by simp [L1] at hi; omega
    have hiL : i < L.length := by omega
    have hget : L1[i]'hi = L[i]'hiL := List.getElem_take
    rw [hget]
    exact hm_min i hilt hiL
  exact ⟨L1, L2, z, hL1ne, hL2ne, hLeq, hm_adj, hL1_no, hL1ch, hL2ch, hL1z, hzL2, hL1h, hL2l⟩

/-- **HAM-CYCLE-TAIL-CLIQUE** (zero `hα`): for a `Nodup` `G`-chain `L` with `L.head ~ L.getLast`,
if `InA := {u | ∃ Ham chain of L from u to L.getLast}` is a clique, then `InA = L \ {L.getLast}`. -/
private lemma m_ham_cycle_tail_clique {β : Type*} [DecidableEq β] {G : SimpleGraph β}
    {L : List β} (hLne : L ≠ []) (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    (hchord : G.Adj (L.head hLne) (L.getLast hLne))
    (hAclq : ∀ u v : β, u ≠ v →
      (∃ (Hu : List β) (hHune : Hu ≠ []), Hu.Nodup ∧ Hu.IsChain G.Adj ∧
        (∀ x, x ∈ Hu ↔ x ∈ L) ∧ Hu.head hHune = u ∧ Hu.getLast hHune = L.getLast hLne) →
      (∃ (Hv : List β) (hHvne : Hv ≠ []), Hv.Nodup ∧ Hv.IsChain G.Adj ∧
        (∀ x, x ∈ Hv ↔ x ∈ L) ∧ Hv.head hHvne = v ∧ Hv.getLast hHvne = L.getLast hLne) →
      G.Adj u v) :
    ∀ u ∈ L, u ≠ L.getLast hLne →
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = u ∧ H.getLast hHne = L.getLast hLne := by
  let b := L.getLast hLne
  let pref := L.dropLast
  have hLeq : L = pref ++ [b] := (List.dropLast_append_getLast hLne).symm
  by_cases hplen : pref.length = 0
  · intro u hu hne
    have hL1 : L = [b] := by rw [hLeq, List.eq_nil_of_length_eq_zero hplen]; rfl
    exact (hne (List.mem_singleton.mp (hL1 ▸ hu))).elim
  have hpref_ne : pref ≠ [] := by intro h; simp [h] at hplen
  have hndP := List.nodup_append.mp (hLeq ▸ hLnd)
  have hpref_ch : pref.IsChain G.Adj := isChain_of_append_l_bj (hLeq ▸ hLch)
  have hpref_head : pref.head hpref_ne = L.head hLne := by
    simp only [hLeq, List.head_append_of_ne_nil hpref_ne]
  have hlast_in_A : ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
      (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = pref.getLast hpref_ne ∧ H.getLast hHne = b := by
    refine ⟨pref.reverse ++ [b], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hndP.1, List.nodup_singleton b,
        fun x hx y hy h => by subst h; exact hndP.2.2 x (List.mem_reverse.mp hx) x hy rfl⟩
    · exact isChain_append_adj_of (isChain_reverse_of hpref_ch) (List.isChain_singleton b)
        (fun _ _ => by rw [List.getLast_reverse, hpref_head, List.head_singleton]; exact hchord)
    · intro x; rw [hLeq]; simp
    · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hpref_ne), List.head_reverse]
    · simp
  have hind : ∀ i : ℕ, (hi : i < pref.length) →
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = pref[i]'hi ∧ H.getLast hHne = b := by
    intro i; induction i with
    | zero =>
      intro hi
      refine ⟨L, hLne, hLnd, hLch, fun _ => Iff.rfl, ?_, rfl⟩
      rw [← hpref_head, List.head_eq_getElem_zero]
    | succ j ih =>
      intro hj
      have hj0 : j < pref.length := by omega
      by_cases hlast : j + 1 = pref.length - 1
      · obtain ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := hlast_in_A
        refine ⟨H, hHne, hHnd, hHch, hHmem, hHh.trans ?_, hHl⟩
        rw [List.getLast_eq_getElem]; congr 1; omega
      · have hjA := ih hj0
        have hne_last : pref[j]'hj0 ≠ pref.getLast hpref_ne := by
          rw [List.getLast_eq_getElem]
          intro heq
          have := (List.Nodup.getElem_inj_iff hndP.1).mp heq
          omega
        have hadj_j_last : G.Adj (pref[j]'hj0) (pref.getLast hpref_ne) :=
          hAclq _ _ hne_last hjA hlast_in_A
        let A := pref.take (j + 1)
        let B := pref.drop (j + 1)
        have hAB : pref = A ++ B := (List.take_append_drop (j + 1) pref).symm
        have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
        have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
        have hchAB := hAB ▸ hpref_ch
        have hndAB := List.nodup_append.mp (hAB ▸ hndP.1)
        have hAlast : A.getLast hAne = pref[j]'hj0 := by
          rw [List.getLast_eq_getElem]; simp [A, Nat.min_eq_left (by omega : j + 1 ≤ pref.length)]
        have hBhead : B.head hBne = pref[j + 1]'hj := by
          rw [List.head_eq_getElem_zero]; simp [B]
        have hBlast : B.getLast hBne = pref.getLast hpref_ne := by
          simp only [hAB, List.getLast_append_of_ne_nil _ hBne]
        have hAhead : A.head hAne = L.head hLne := by
          rw [← hpref_head]; simp only [hAB, List.head_append_of_ne_nil hAne]
        let H := B ++ A.reverse ++ [b]
        have hHne : H ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        refine ⟨H, hHne, ?_, ?_, ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndAB.2.1, List.nodup_reverse.mpr hndAB.1,
              fun x hx y hy h => by subst h; exact hndAB.2.2 x (List.mem_reverse.mp hy) x hx rfl⟩,
            List.nodup_singleton b, fun x hx y hy h => by
              subst h; rcases List.mem_append.mp hx with hB | hA
              · exact hndP.2.2 x (hAB ▸ List.mem_append_right _ hB) x hy rfl
              · exact hndP.2.2 x (hAB ▸ List.mem_append_left _ (List.mem_reverse.mp hA)) x hy rfl⟩
        · have hBA : (B ++ A.reverse).IsChain G.Adj :=
            m_chain_app (isChain_of_append_r_bj hchAB) (isChain_reverse_of (isChain_of_append_l_bj hchAB))
              hBne (List.reverse_ne_nil_iff.mpr hAne)
              (by rw [hBlast, List.head_reverse, hAlast]; exact hadj_j_last.symm)
          exact m_chain_app hBA (List.isChain_singleton b) (List.append_ne_nil_of_left_ne_nil hBne _)
            (List.cons_ne_nil _ _)
            (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hAne),
                  List.getLast_reverse, hAhead, List.head_singleton]; exact hchord)
        · intro x; rw [hLeq, hAB]
          simp only [H, List.mem_append, List.mem_reverse]; tauto
        · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hBne _),
            List.head_append_of_ne_nil hBne, hBhead]
        · simp [H]
  intro u hu hne
  have hupref : u ∈ pref := by
    rw [hLeq, List.mem_append] at hu
    exact hu.resolve_right (fun h => hne (List.mem_singleton.mp h))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hupref
  exact hind i hi

/-- **Cap-Boundary Lemma** (zero `hα`): Given a `Nodup` `G`-chain `L` (`2 ≤ L.length`) with
`b := L.getLast`, let `InA u` mean `∃` Ham chain of `L` from `u` to `b`. If `InA` is a clique,
then `∃ z_star ∈ L, ¬ InA z_star ∧ ∀ u, InA u → ∀ w ∈ L, G.Adj u w → InA w ∨ w = z_star`. -/
private lemma m_cap_boundary {β : Type*} [DecidableEq β] {G : SimpleGraph β}
    {L : List β} (hLne : L ≠ []) (hLnd : L.Nodup) (hLch : L.IsChain G.Adj) (hL2 : 2 ≤ L.length)
    (hAclq : ∀ u v : β, u ≠ v →
      (∃ (Hu : List β) (hHune : Hu ≠ []), Hu.Nodup ∧ Hu.IsChain G.Adj ∧
        (∀ x, x ∈ Hu ↔ x ∈ L) ∧ Hu.head hHune = u ∧ Hu.getLast hHune = L.getLast hLne) →
      (∃ (Hv : List β) (hHvne : Hv ≠ []), Hv.Nodup ∧ Hv.IsChain G.Adj ∧
        (∀ x, x ∈ Hv ↔ x ∈ L) ∧ Hv.head hHvne = v ∧ Hv.getLast hHvne = L.getLast hLne) →
      G.Adj u v) :
    let b := L.getLast hLne
    let InA : β → Prop := fun u =>
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ L) ∧ H.head hHne = u ∧ H.getLast hHne = b
    ∃ z_star ∈ L, ¬ InA z_star ∧ ∀ u, InA u → ∀ w ∈ L, G.Adj u w → InA w ∨ w = z_star := by
  classical
  intro b InA
  have hnotA_b : ¬ InA b := by
    rintro ⟨H, hHne, hHnd, _, hHmem, hHh, hHl⟩
    have hHlen : H.length = L.length := by
      have h1 := List.toFinset_card_of_nodup hHnd
      have h2 := List.toFinset_card_of_nodup hLnd
      have heq : H.toFinset = L.toFinset := by ext x; simp [hHmem]
      rw [heq] at h1; omega
    exact ak3_head_ne_getLast hHne hHnd (by omega) (hHh.trans hHl.symm)
  by_cases hchord : ∃ u, InA u ∧ G.Adj u b
  · obtain ⟨u, ⟨Hu, hHune, hHund, hHuch, hHumem, hHuh, hHul⟩, hub⟩ := hchord
    refine ⟨b, List.getLast_mem hLne, hnotA_b, fun _ _ w hw _ => ?_⟩
    by_cases hwb : w = b
    · exact Or.inr hwb
    · left
      have hch' := m_ham_cycle_tail_clique hHune hHund hHuch (by rw [hHuh, hHul]; exact hub)
        (fun x y hxy hx hy => by
          obtain ⟨Hx, hHxne, hHxnd, hHxch, hHxmem, hHxh, hHxl⟩ := hx
          obtain ⟨Hy, hHyne, hHynd, hHych, hHymem, hHyh, hHyl⟩ := hy
          exact hAclq x y hxy
            ⟨Hx, hHxne, hHxnd, hHxch, fun z => (hHxmem z).trans (hHumem z), hHxh, hHxl.trans hHul⟩
            ⟨Hy, hHyne, hHynd, hHych, fun z => (hHymem z).trans (hHumem z), hHyh, hHyl.trans hHul⟩)
        w ((hHumem w).mpr hw) (hHul.symm ▸ hwb)
      obtain ⟨Hw, hHwne, hHwnd, hHwch, hHwmem, hHwh, hHwl⟩ := hch'
      exact ⟨Hw, hHwne, hHwnd, hHwch, fun z => (hHwmem z).trans (hHumem z), hHwh, hHwl.trans hHul⟩
  · push Not at hchord
    -- Helper: prefix reversal on any Ham chain `H` of `L` ending at `b`.
    have hrev_pref : ∀ {H : List β} (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain G.Adj)
        (hHmem : ∀ x, x ∈ H ↔ x ∈ L) (hHl : H.getLast hHne = b)
        {t : ℕ} (ht1 : 1 ≤ t) (ht : t < H.length) (hadj : G.Adj (H.head hHne) (H[t]'ht)),
        InA (H[t - 1]'(by omega)) := by
      intro H hHne hHnd hHch hHmem hHl t ht1 ht hadj
      let P1 := H.take t
      let P2 := H.drop t
      have hHeq : H = P1 ++ P2 := (List.take_append_drop t H).symm
      have hP1ne : P1 ≠ [] := List.ne_nil_of_length_pos (by simp [P1]; omega)
      have hP2ne : P2 ≠ [] := List.ne_nil_of_length_pos (by simp [P2]; omega)
      have hnd := List.nodup_append.mp (hHeq ▸ hHnd)
      have hch := hHeq ▸ hHch
      have hP1h : P1.head hP1ne = H.head hHne := by simp only [hHeq, List.head_append_of_ne_nil hP1ne]
      have hP1l : P1.getLast hP1ne = H[t - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; simp [P1, Nat.min_eq_left (by omega : t ≤ H.length)]
      have hP2h : P2.head hP2ne = H[t]'ht := by rw [List.head_eq_getElem_zero]; simp [P2]
      have hP2l : P2.getLast hP2ne = b := by rw [← hHl]; simp only [hHeq, List.getLast_append_of_ne_nil _ hP2ne]
      refine ⟨P1.reverse ++ P2, List.append_ne_nil_of_right_ne_nil _ hP2ne, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1,
          fun x hx y hy h => hnd.2.2 x (List.mem_reverse.mp hx) y hy h⟩
      · exact m_chain_app (isChain_reverse_of (isChain_of_append_l_bj hch))
          (isChain_of_append_r_bj hch) (List.reverse_ne_nil_iff.mpr hP1ne) hP2ne
          (by rw [List.getLast_reverse, hP1h, hP2h]; exact hadj)
      · intro x; rw [← hHmem x, hHeq]; simp
      · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hP1ne), List.head_reverse, hP1l]
      · rw [List.getLast_append_of_ne_nil _ hP2ne, hP2l]
    -- On ANY Ham chain `H` of `L` ending at `b`, `InA` is a prefix `{0, ..., a - 1}` where `a = |InA ∩ L|`.
    let Afs : Finset β := L.toFinset.filter (fun u => InA u)
    let a := Afs.card
    have hA_prefix : ∀ {H : List β} (hHne : H ≠ []) (hHnd : H.Nodup) (hHch : H.IsChain G.Adj)
        (hHmem : ∀ x, x ∈ H ↔ x ∈ L) (hHl : H.getLast hHne = b),
        H.length = L.length ∧ a < L.length ∧
        (∀ i (hi : i < H.length), InA (H[i]'hi) ↔ i < a) ∧
        (∀ w ∈ L, G.Adj (H.head hHne) w → InA w ∨ w = H[a]'(by
          have h1 := List.toFinset_card_of_nodup hHnd; have h2 := List.toFinset_card_of_nodup hLnd
          have heq : H.toFinset = L.toFinset := by ext x; simp [hHmem]
          rw [heq] at h1
          have hsub : Afs ⊂ L.toFinset := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun he => hnotA_b (Finset.mem_filter.mp
              (he.symm ▸ List.mem_toFinset.mpr (List.getLast_mem hLne))).2⟩
          have hlt := Finset.card_lt_card hsub; omega)) := by
      intro H hHne hHnd hHch hHmem hHl
      have hHlen : H.length = L.length := by
        have h1 := List.toFinset_card_of_nodup hHnd; have h2 := List.toFinset_card_of_nodup hLnd
        have heq : H.toFinset = L.toFinset := by ext x; simp [hHmem]
        rw [heq] at h1; omega
      have ha_lt : a < L.length := by
        have hsub : Afs ⊂ L.toFinset := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun he => hnotA_b (Finset.mem_filter.mp
            (he.symm ▸ List.mem_toFinset.mpr (List.getLast_mem hLne))).2⟩
        have hlt := Finset.card_lt_card hsub
        rwa [List.toFinset_card_of_nodup hLnd] at hlt
      have hdown : ∀ p (hp : p < H.length), InA (H[p]'hp) → ∀ q (hq : q ≤ p), InA (H[q]'(by omega)) := by
        intro p hp hpA
        have hstep : ∀ d, ∀ q (hq : q + d = p), InA (H[q]'(by omega)) := by
          intro d; induction d with
          | zero => intro q hq; convert hpA using 2
          | succ d ih =>
            intro q hq
            have hq1 : InA (H[q + 1]'(by omega)) := ih (q + 1) (by omega)
            have h0A : InA (H.head hHne) := ⟨H, hHne, hHnd, hHch, hHmem, rfl, hHl⟩
            have hne0 : H.head hHne ≠ H[q + 1]'(by omega) := by
              rw [List.head_eq_getElem_zero]
              intro heq
              have := (List.Nodup.getElem_inj_iff hHnd).mp heq
              omega
            have hadj := hAclq _ _ hne0 h0A hq1
            exact hrev_pref hHne hHnd hHch hHmem hHl (by omega) (by omega) hadj
        intro q hq; exact hstep (p - q) q (by omega)
      -- Let `S_idx := {i : Fin H.length | InA H[i]}`. Its card equals `a`, and it's downward-closed!
      let S_idx : Finset (Fin H.length) := Finset.univ.filter (fun i => InA (H[i.1]'i.2))
      have hScard : S_idx.card = a := by
        refine Finset.card_bij (fun i _ => H[i.1]'i.2) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hHmem _).mp (List.getElem_mem i.2)),
            (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hHnd).mp heq)
        · intro u hu
          have ⟨huL, huA⟩ := Finset.mem_filter.mp hu
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hHmem u).mpr (List.mem_toFinset.mp huL))
          exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, rfl⟩
      have hiff : ∀ i (hi : i < H.length), InA (H[i]'hi) ↔ i < a := by
        intro i hi
        constructor
        · intro hiA
          have hsub : Finset.univ.filter (fun j : Fin H.length => j.1 ≤ i) ⊆ S_idx := fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown i hi hiA j.1 (Finset.mem_filter.mp hj).2⟩
          have hcard_le := Finset.card_le_card hsub
          rw [hScard] at hcard_le
          have hcard_pref : (Finset.univ.filter (fun j : Fin H.length => j.1 ≤ i)).card = i + 1 := by
            have heq : (Finset.univ.filter (fun j : Fin H.length => j.1 ≤ i)).card = (Finset.range (i + 1)).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
                (fun _ _ _ _ h => Fin.ext h)
                (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
            rw [heq, Finset.card_range]
          omega
        · intro hia
          by_contra hnot
          have hsub : S_idx ⊆ Finset.univ.filter (fun j : Fin H.length => j.1 < i) := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            exact hnot (hdown j.1 j.2 (Finset.mem_filter.mp hj).2 i (by omega))
          have hcard_le := Finset.card_le_card hsub
          rw [hScard] at hcard_le
          have hcard_lt : (Finset.univ.filter (fun j : Fin H.length => j.1 < i)).card = i := by
            have heq : (Finset.univ.filter (fun j : Fin H.length => j.1 < i)).card = (Finset.range i).card := by
              refine Finset.card_bij (fun j _ => j.1)
                (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            rw [heq, Finset.card_range]
          omega
      refine ⟨hHlen, ha_lt, hiff, fun w hwL hadj => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ((hHmem w).mpr hwL)
      by_cases hta : t < a
      · exact Or.inl ((hiff t ht).mpr hta)
      · by_cases hteq : t = a
        · exact Or.inr (by congr 1)
        · exfalso
          have ht1 : 1 ≤ t := by
            have ha1 : 1 ≤ a := Finset.card_pos.mpr ⟨L.head hLne,
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hLne),
                ⟨L, hLne, hLnd, hLch, fun _ => Iff.rfl, rfl, rfl⟩⟩⟩
            omega
          have hA_prev := hrev_pref hHne hHnd hHch hHmem hHl ht1 ht hadj
          have hlt := (hiff (t - 1) (by omega)).mp hA_prev
          omega
    have ⟨_, ha_lt, hL_iff, _⟩ := hA_prefix hLne hLnd hLch (fun _ => Iff.rfl) rfl
    have ha_pos : 1 ≤ a := Finset.card_pos.mpr ⟨L.head hLne,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hLne),
        ⟨L, hLne, hLnd, hLch, fun _ => Iff.rfl, rfl, rfl⟩⟩⟩
    refine ⟨L[a]'ha_lt, List.getElem_mem ha_lt, fun h => by have := (hL_iff a ha_lt).mp h; omega, ?_⟩
    intro u huA w hwL huw
    by_cases hwA : InA w
    · exact Or.inl hwA
    · right
      obtain ⟨Hu, hHune, hHund, hHuch, hHumem, hHuh, hHul⟩ := huA
      have ⟨hHulen, _, _, hHu_uniq⟩ := hA_prefix hHune hHund hHuch hHumem hHul
      by_cases hu_last : u = L[a - 1]'(by omega)
      · have hadj_La : G.Adj u (L[a]'ha_lt) := by
          rw [hu_last]
          have := (List.isChain_iff_getElem.mp hLch) (a - 1) (by omega)
          convert this using 2; omega
        have h1 := (hHu_uniq (L[a]'ha_lt) (List.getElem_mem ha_lt) (hHuh.symm ▸ hadj_La)).resolve_left
          (fun h => by have := (hL_iff a ha_lt).mp h; omega)
        have h2 := (hHu_uniq w hwL (hHuh.symm ▸ huw)).resolve_left hwA
        exact h2.trans h1.symm
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hwL
        have hta : a ≤ t := by
          by_contra hlt; exact hwA ((hL_iff t ht).mpr (by omega))
        by_cases hteq : t = a
        · congr 1
        · exfalso
          -- `u ∈ Afs`, `L[a-1] ∈ Afs`, `u ≠ L[a-1]`, `Afs` is a clique: build Ham chain from `L[t-1]` to `b`!
          have huAfs : u ∈ Afs := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hHumem u).mp (hHuh ▸ List.head_mem hHune)),
            ⟨Hu, hHune, hHund, hHuch, hHumem, hHuh, hHul⟩⟩
          have hLa1Afs : L[a - 1]'(by omega) ∈ Afs := Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.getElem_mem _), (hL_iff (a - 1) (by omega)).mpr (by omega)⟩
          have hAclq_fs : ∀ x ∈ Afs, ∀ y ∈ Afs, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
            hAclq x y hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          obtain ⟨PA, hPAne, hPAnd, hPAch, hPAmem, hPAh, hPAl⟩ :=
            clique_chain_between_bj hAclq_fs hLa1Afs huAfs (Ne.symm hu_last)
          let Mid := (L.drop a).take (t - a)
          let Suf := L.drop t
          have hMidne : Mid ≠ [] := List.ne_nil_of_length_pos (by simp [Mid]; omega)
          have hSufne : Suf ≠ [] := List.ne_nil_of_length_pos (by simp [Suf]; omega)
          have hLeq1 : L = L.take a ++ (Mid ++ Suf) := by
            have h1 := (List.take_append_drop a L).symm
            have h2 : L.drop a = Mid ++ Suf := by
              have hdrop_eq : Suf = (L.drop a).drop (t - a) := by
                rw [List.drop_drop]; simp only [Suf]; congr 1; omega
              rw [hdrop_eq]
              exact (List.take_append_drop (t - a) (L.drop a)).symm
            rw [← h2]; exact h1
          have htake_mem : ∀ x, x ∈ L.take a ↔ x ∈ Afs := fun x => by
            constructor
            · intro hx
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
              have hia : i < a := by simp at hi; omega
              rw [List.getElem_take]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (hL_iff i (by omega)).mpr hia⟩
            · intro hx
              obtain ⟨hxL, hxA⟩ := Finset.mem_filter.mp hx
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxL)
              have hia := (hL_iff i hi).mp hxA
              have hmem : (L.take a)[i]'(by simp; omega) ∈ L.take a := List.getElem_mem _
              rwa [List.getElem_take] at hmem
          have hnd1 := List.nodup_append.mp (hLeq1 ▸ hLnd)
          have hnd2 := List.nodup_append.mp hnd1.2.1
          have hch1 := hLeq1 ▸ hLch
          have hMidch : Mid.IsChain G.Adj := isChain_of_append_l_bj (isChain_of_append_r_bj hch1)
          have hSufch : Suf.IsChain G.Adj := isChain_of_append_r_bj (isChain_of_append_r_bj hch1)
          have hMidh : Mid.head hMidne = L[a]'ha_lt := by
            rw [List.head_eq_getElem_zero]; simp [Mid]
          have hMidl : Mid.getLast hMidne = L[t - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [Mid, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
            congr 1; omega
          have hSufh : Suf.head hSufne = L[t]'ht := by
            rw [List.head_eq_getElem_zero]; simp [Suf]
          have hSufl : Suf.getLast hSufne = b := by
            have h1 : (Mid ++ Suf).getLast (List.append_ne_nil_of_right_ne_nil Mid hSufne) = Suf.getLast hSufne :=
              List.getLast_append_of_ne_nil _ hSufne
            have h2 : (L.take a ++ (Mid ++ Suf)).getLast
                (List.append_ne_nil_of_right_ne_nil (L.take a) (List.append_ne_nil_of_right_ne_nil Mid hSufne)) =
                (Mid ++ Suf).getLast (List.append_ne_nil_of_right_ne_nil Mid hSufne) :=
              List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil Mid hSufne)
            rw [← h1, ← h2]
            simp only [← hLeq1]; rfl
          have hadj_a : G.Adj (L[a - 1]'(by omega)) (L[a]'ha_lt) := by
            have := (List.isChain_iff_getElem.mp hLch) (a - 1) (by omega)
            convert this using 2; omega
          let Hnew := Mid.reverse ++ PA ++ Suf
          have hHnew_ne : Hnew ≠ [] := List.append_ne_nil_of_right_ne_nil _ hSufne
          have hInA_prev : InA (L[t - 1]'(by omega)) := by
            refine ⟨Hnew, hHnew_ne, ?_, ?_, ?_, ?_, ?_⟩
            · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd2.1, hPAnd,
                  fun x hx y hy h => by
                    subst h
                    exact hnd1.2.2 x ((htake_mem x).mpr ((hPAmem x).mp hy)) x
                      (List.mem_append_left _ (List.mem_reverse.mp hx)) rfl⟩,
                hnd2.2.1, fun x hx y hy h => by
                  subst h; rcases List.mem_append.mp hx with hM | hP
                  · exact hnd2.2.2 x (List.mem_reverse.mp hM) x hy rfl
                  · exact hnd1.2.2 x ((htake_mem x).mpr ((hPAmem x).mp hP)) x (List.mem_append_right _ hy) rfl⟩
            · have h1 : (Mid.reverse ++ PA).IsChain G.Adj :=
                m_chain_app (isChain_reverse_of hMidch) hPAch (List.reverse_ne_nil_iff.mpr hMidne) hPAne
                  (by rw [List.getLast_reverse, hMidh, hPAh]; exact hadj_a.symm)
              exact m_chain_app h1 hSufch (List.append_ne_nil_of_right_ne_nil _ hPAne) hSufne
                (by rw [List.getLast_append_of_ne_nil _ hPAne, hPAl, hSufh]; exact huw)
            · intro x; rw [hLeq1]
              simp only [Hnew, List.mem_append, List.mem_reverse, hPAmem, htake_mem]; tauto
            · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hMidne) _),
                List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hMidne), List.head_reverse, hMidl]
            · rw [List.getLast_append_of_ne_nil _ hSufne, hSufl]
          have := (hL_iff (t - 1) (by omega)).mp hInA_prev
          omega

/-- Symmetric two-component core obtained by contracting two distinct clique components `R₁, R₂`
off a lex-extremal longest cycle `C` in Subcase B2 (`|X₁| = |X₂| = k ≥ 4, X₁ ≠ X₂`). -/
private structure TwoCompCore (β : Type*) [Fintype β] [DecidableEq β] where
  G : SimpleGraph β
  k : ℕ
  hk4 : 4 ≤ k
  r₁ : β
  r₂ : β
  hr_ne : r₁ ≠ r₂
  X₁ : Finset β
  X₂ : Finset β
  hX_ne : X₁ ≠ X₂
  P₀ : List β
  hX₁card : X₁.card = k
  hX₂card : X₂.card = k
  hr₁X₁ : r₁ ∉ X₁
  hr₂X₂ : r₂ ∉ X₂
  hr₁_adj : ∀ u, G.Adj r₁ u ↔ u ∈ X₁
  hr₂_adj : ∀ u, G.Adj r₂ u ↔ u ∈ X₂
  hr₁_notP₀ : r₁ ∉ P₀
  hr₂_notP₀ : r₂ ∉ P₀
  hP₀_nd : P₀.Nodup
  hP₀_ch : P₀.IsChain G.Adj
  hP₀_len2 : 2 ≤ P₀.length
  hX₁sub : X₁ ⊆ P₀.toFinset
  hX₂sub : X₂ ⊆ P₀.toFinset
  hα : ∀ I : Finset β, G.IsIndepSet (I : Set β) → I.card ≤ k + 3
  hnoLong : ∀ Q : List β, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P₀.length
  hconn_away : ∀ S : Finset β, r₁ ∉ S → r₂ ∉ S → S.card < k →
    (G.induce ((S : Set β)ᶜ)).Connected
  hno_noniso_sing₁ : ∀ P', P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
    ∀ T ∈ splitByX X₁ P', T.length = 1 → ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ X₁
  hno_noniso_sing₂ : ∀ P', P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
    ∀ T ∈ splitByX X₂ P', T.length = 1 → ∀ u ∈ T, ∀ w, G.Adj u w → w ∈ X₂
  hno_consec_pair₁₂ : ∀ P', P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
    ∀ (j : ℕ) (hj : j + 1 < (splitByX X₁ P').length),
      ¬ (∃ (hne1 : (splitByX X₁ P')[j]'(by omega) ≠ []) (hne2 : (splitByX X₁ P')[j + 1]'hj ≠ []),
        ((splitByX X₁ P')[j]'(by omega)).getLast hne1 ∈ X₂ ∧ ((splitByX X₁ P')[j + 1]'hj).head hne2 ∈ X₂)
  hno_consec_pair₂₁ : ∀ P', P'.Nodup → P'.IsChain G.Adj → P'.toFinset = P₀.toFinset →
    ∀ (j : ℕ) (hj : j + 1 < (splitByX X₂ P').length),
      ¬ (∃ (hne1 : (splitByX X₂ P')[j]'(by omega) ≠ []) (hne2 : (splitByX X₂ P')[j + 1]'hj ≠ []),
        ((splitByX X₂ P')[j]'(by omega)).getLast hne1 ∈ X₁ ∧ ((splitByX X₂ P')[j + 1]'hj).head hne2 ∈ X₁)

namespace TwoCompCore

variable {β : Type*} [Fintype β] [DecidableEq β]

private def swap (T : TwoCompCore β) : TwoCompCore β where
  G := T.G
  k := T.k
  hk4 := T.hk4
  r₁ := T.r₂
  r₂ := T.r₁
  hr_ne := T.hr_ne.symm
  X₁ := T.X₂
  X₂ := T.X₁
  hX_ne := T.hX_ne.symm
  P₀ := T.P₀
  hX₁card := T.hX₂card
  hX₂card := T.hX₁card
  hr₁X₁ := T.hr₂X₂
  hr₂X₂ := T.hr₁X₁
  hr₁_adj := T.hr₂_adj
  hr₂_adj := T.hr₁_adj
  hr₁_notP₀ := T.hr₂_notP₀
  hr₂_notP₀ := T.hr₁_notP₀
  hP₀_nd := T.hP₀_nd
  hP₀_ch := T.hP₀_ch
  hP₀_len2 := T.hP₀_len2
  hX₁sub := T.hX₂sub
  hX₂sub := T.hX₁sub
  hα := T.hα
  hnoLong := T.hnoLong
  hconn_away := fun S h2 h1 hlt => T.hconn_away S h1 h2 hlt
  hno_noniso_sing₁ := T.hno_noniso_sing₂
  hno_noniso_sing₂ := T.hno_noniso_sing₁
  hno_consec_pair₁₂ := T.hno_consec_pair₂₁
  hno_consec_pair₂₁ := T.hno_consec_pair₁₂

private lemma swap_G (T : TwoCompCore β) : T.swap.G = T.G := rfl
private lemma swap_k (T : TwoCompCore β) : T.swap.k = T.k := rfl
private lemma swap_X₁ (T : TwoCompCore β) : T.swap.X₁ = T.X₂ := rfl
private lemma swap_X₂ (T : TwoCompCore β) : T.swap.X₂ = T.X₁ := rfl
private lemma swap_r₁ (T : TwoCompCore β) : T.swap.r₁ = T.r₂ := rfl
private lemma swap_r₂ (T : TwoCompCore β) : T.swap.r₂ = T.r₁ := rfl

private def IsValid (T : TwoCompCore β) (P : List β) : Prop :=
  P.Nodup ∧ P.IsChain T.G.Adj ∧ P.toFinset = T.P₀.toFinset

private lemma valid_P₀ (T : TwoCompCore β) : T.IsValid T.P₀ := ⟨T.hP₀_nd, T.hP₀_ch, rfl⟩

private lemma valid_swap (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : T.swap.IsValid P := hP

private lemma valid_len (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    P.length = T.P₀.length := by
  have h1 := List.toFinset_card_of_nodup hP.1
  have h2 := List.toFinset_card_of_nodup T.hP₀_nd
  rw [hP.2.2] at h1; omega

private lemma valid_ne_nil (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : P ≠ [] :=
  List.ne_nil_of_length_pos (by have := T.valid_len hP; have := T.hP₀_len2; omega)

private lemma valid_r₁_not_mem (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : T.r₁ ∉ P := fun h =>
  T.hr₁_notP₀ (List.mem_toFinset.mp (hP.2.2 ▸ List.mem_toFinset.mpr h))

private lemma valid_r₂_not_mem (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : T.r₂ ∉ P := fun h =>
  T.hr₂_notP₀ (List.mem_toFinset.mp (hP.2.2 ▸ List.mem_toFinset.mpr h))

private lemma r₁_not_X₂ (T : TwoCompCore β) : T.r₁ ∉ T.X₂ := fun h =>
  T.hr₁_notP₀ (List.mem_toFinset.mp (T.hX₂sub h))

private lemma r₂_not_X₁ (T : TwoCompCore β) : T.r₂ ∉ T.X₁ := fun h =>
  T.hr₂_notP₀ (List.mem_toFinset.mp (T.hX₁sub h))

private lemma not_adj_r₁_r₂ (T : TwoCompCore β) : ¬ T.G.Adj T.r₁ T.r₂ := fun h =>
  T.r₂_not_X₁ ((T.hr₁_adj T.r₂).mp h)

private lemma reverse_valid (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : T.IsValid P.reverse :=
  ⟨List.nodup_reverse.mpr hP.1, isChain_reverse_of hP.2.1, by simpa only [List.toFinset_reverse] using hP.2.2⟩

private lemma contradict_of_perm1 (T : TwoCompCore β) {P Q : List β} (hP : T.IsValid P)
    (hQch : Q.IsChain T.G.Adj) (hperm : Q.Perm (T.r₁ :: P)) : False := by
  have hnd : Q.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨T.valid_r₁_not_mem hP, hP.1⟩)
  have hle := T.hnoLong Q hnd hQch
  have hlen : Q.length = P.length + 1 := by rw [hperm.length_eq, List.length_cons]
  have := T.valid_len hP; omega

private lemma contradict_of_perm2 (T : TwoCompCore β) {P Q : List β} (hP : T.IsValid P)
    (hQch : Q.IsChain T.G.Adj) (hperm : Q.Perm (T.r₂ :: P)) : False :=
  T.swap.contradict_of_perm1 hP hQch hperm

private lemma contradict_of_perm12 (T : TwoCompCore β) {P Q : List β} (hP : T.IsValid P)
    (hQch : Q.IsChain T.G.Adj) (hperm : Q.Perm (T.r₁ :: T.r₂ :: P)) : False := by
  have hnd : Q.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr
    ⟨fun h => (List.mem_cons.mp h).elim T.hr_ne (T.valid_r₁_not_mem hP),
      List.nodup_cons.mpr ⟨T.valid_r₂_not_mem hP, hP.1⟩⟩)
  have hle := T.hnoLong Q hnd hQch
  have hlen : Q.length = P.length + 2 := by rw [hperm.length_eq]; simp
  have := T.valid_len hP; omega

private lemma xs_nodup (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    (P.filter (fun u => decide (u ∈ T.X₁))).Nodup := hP.1.filter _

private lemma xs_mem (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) (u : β) :
    u ∈ P.filter (fun v => decide (v ∈ T.X₁)) ↔ u ∈ T.X₁ := by
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hP.2.2.symm ▸ T.hX₁sub h), h⟩⟩

private lemma xs_len (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    (P.filter (fun u => decide (u ∈ T.X₁))).length = T.k := by
  have h1 := List.toFinset_card_of_nodup (T.xs_nodup hP)
  have heq : (P.filter (fun u => decide (u ∈ T.X₁))).toFinset = T.X₁ := by
    ext u; rw [List.mem_toFinset]; exact T.xs_mem hP u
  rw [heq, T.hX₁card] at h1; exact h1.symm

private lemma Ts_len (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    (splitByX T.X₁ P).length = T.k + 1 := by
  rw [splitByX_length, T.xs_len hP]

private lemma head_not_X₁ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    P.head (T.valid_ne_nil hP) ∉ T.X₁ := by
  intro hx
  exact T.contradict_of_perm1 hP
    (isChain_cons_of_head (T.valid_ne_nil hP) ((T.hr₁_adj _).mpr hx) hP.2.1) (List.Perm.refl _)

private lemma last_not_X₁ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    P.getLast (T.valid_ne_nil hP) ∉ T.X₁ := by
  have := T.head_not_X₁ (T.reverse_valid hP)
  rwa [List.head_reverse] at this

private lemma no_consec_X₁ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {A B : List β} {x y : β} (hPeq : P = A ++ x :: y :: B) (hx : x ∈ T.X₁) (hy : y ∈ T.X₁) :
    False := by
  have hch := hPeq ▸ hP.2.1
  have hBch : (y :: B).IsChain T.G.Adj := (List.isChain_cons_cons.mp (isChain_of_append_r_bj hch)).2
  have hQch : (A ++ x :: T.r₁ :: y :: B).IsChain T.G.Adj := by
    have hrB : (T.r₁ :: y :: B).IsChain T.G.Adj :=
      List.isChain_cons_cons.mpr ⟨(T.hr₁_adj y).mpr hy, hBch⟩
    have hxrB : (x :: T.r₁ :: y :: B).IsChain T.G.Adj :=
      List.isChain_cons_cons.mpr ⟨((T.hr₁_adj x).mpr hx).symm, hrB⟩
    by_cases hA : A = []
    · subst hA; simpa using hxrB
    · exact m_chain_app (isChain_of_append_l_bj hch) hxrB hA (List.cons_ne_nil _ _)
        (by rw [List.head_cons]; exact adj_across_append_bj hch hA (List.cons_ne_nil _ _))
  have hperm : (A ++ x :: T.r₁ :: y :: B).Perm (T.r₁ :: P) := by
    rw [hPeq]
    calc A ++ x :: T.r₁ :: y :: B
        ~ x :: T.r₁ :: y :: B ++ A := List.perm_append_comm
      _ ~ T.r₁ :: x :: y :: B ++ A := by
          simpa [List.cons_append] using (List.Perm.swap T.r₁ x (y :: B ++ A))
      _ ~ T.r₁ :: (A ++ x :: y :: B) :=
          List.Perm.cons T.r₁ (by
            have h := List.perm_append_comm (l₁ := x :: y :: B) (l₂ := A)
            simpa [List.cons_append] using h)
  exact T.contradict_of_perm1 hP hQch hperm

private lemma Ts_ne (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    ∀ S ∈ splitByX T.X₁ P, S ≠ [] := by
  intro S hS hnil; subst hnil
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hPeq : P = interleave Ts xs := (interleave_splitByX T.X₁ P).symm
  have hxs_len : xs.length = T.k := T.xs_len hP
  have hTs_len : Ts.length = T.k + 1 := T.Ts_len hP
  have hk4 := T.hk4
  obtain ⟨i, hi, hTi⟩ := List.mem_iff_getElem.mp hS
  by_cases hi0 : i = 0
  · subst hi0
    have hTs0 : Ts = [] :: Ts.drop 1 := by
      have h := List.drop_eq_getElem_cons (i := 0) (l := Ts) (by omega)
      simp only [List.drop_zero] at h
      exact h.trans (by rw [show Ts[0]'(by omega) = [] from hTi])
    have hxs0 : xs = (xs[0]'(by omega)) :: xs.drop 1 := by
      have h := List.drop_eq_getElem_cons (i := 0) (l := xs) (by omega)
      simpa only [List.drop_zero] using h
    have hP0 : P = (xs[0]'(by omega)) :: interleave (Ts.drop 1) (xs.drop 1) := by
      calc P = interleave Ts xs := hPeq
        _ = interleave ([] :: Ts.drop 1) ((xs[0]'(by omega)) :: xs.drop 1) := by rw [← hTs0, ← hxs0]
        _ = (xs[0]'(by omega)) :: interleave (Ts.drop 1) (xs.drop 1) := by simp [interleave]
    have hxmem : xs[0]'(by omega) ∈ T.X₁ := (T.xs_mem hP _).mp (List.getElem_mem _)
    exact T.head_not_X₁ hP (by simp only [hP0, List.head_cons]; exact hxmem)
  · have hiTs : i < Ts.length := hi
    have htake_len : (Ts.take i).length = (xs.take (i - 1)).length + 1 := by simp [hTs_len, hxs_len]; omega
    have hTsplit : Ts = Ts.take i ++ [] :: Ts.drop (i + 1) := by
      have h2 : Ts.drop i = [] :: Ts.drop (i + 1) := by
        have h := List.drop_eq_getElem_cons hiTs
        exact h.trans (by rw [show Ts[i]'hiTs = [] from hTi])
      exact (List.take_append_drop i Ts).symm.trans (by rw [h2])
    have hxsplit : xs = xs.take (i - 1) ++ (xs[i - 1]'(by omega)) :: xs.drop i := by
      have h2 : xs.drop (i - 1) = (xs[i - 1]'(by omega)) :: xs.drop i := by
        have h := List.drop_eq_getElem_cons (i := i - 1) (l := xs) (by omega)
        simpa only [show i - 1 + 1 = i by omega] using h
      exact (List.take_append_drop (i - 1) xs).symm.trans (by rw [h2])
    have hcat := interleave_concat (As := Ts.take i) (Bs := [] :: Ts.drop (i + 1))
      (as := xs.take (i - 1)) (bs := xs.drop i) (xs[i - 1]'(by omega)) htake_len
    have hPsp : P = interleave (Ts.take i) (xs.take (i - 1)) ++
        (xs[i - 1]'(by omega)) :: interleave ([] :: Ts.drop (i + 1)) (xs.drop i) := by
      calc P = interleave Ts xs := hPeq
        _ = interleave (Ts.take i ++ [] :: Ts.drop (i + 1))
              (xs.take (i - 1) ++ (xs[i - 1]'(by omega)) :: xs.drop i) := by rw [← hTsplit, ← hxsplit]
        _ = _ := hcat.symm
    have hx1 : xs[i - 1]'(by omega) ∈ T.X₁ := (T.xs_mem hP _).mp (List.getElem_mem _)
    by_cases hilt : i < xs.length
    · have hdx : xs.drop i = (xs[i]'hilt) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hilt
      have hP2 : P = interleave (Ts.take i) (xs.take (i - 1)) ++
          (xs[i - 1]'(by omega)) :: (xs[i]'hilt) :: interleave (Ts.drop (i + 1)) (xs.drop (i + 1)) := by
        have hstep : interleave ([] :: Ts.drop (i + 1)) (xs.drop i) =
            (xs[i]'hilt) :: interleave (Ts.drop (i + 1)) (xs.drop (i + 1)) := by
          rw [hdx]; simp only [interleave, List.nil_append]
        exact hPsp.trans (by rw [hstep])
      exact T.no_consec_X₁ hP hP2 hx1 ((T.xs_mem hP _).mp (List.getElem_mem hilt))
    · have hdx : xs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hdt : Ts.drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hP2 : P = interleave (Ts.take i) (xs.take (i - 1)) ++ [xs[i - 1]'(by omega)] := by
        calc P = interleave (Ts.take i) (xs.take (i - 1)) ++
              (xs[i - 1]'(by omega)) :: interleave ([] :: Ts.drop (i + 1)) (xs.drop i) := hPsp
          _ = interleave (Ts.take i) (xs.take (i - 1)) ++
              (xs[i - 1]'(by omega)) :: interleave ([] :: []) [] := by rw [← hdt, ← hdx]
          _ = _ := by simp [interleave]
      exact T.last_not_X₁ hP (by
        simp only [hP2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        exact hx1)

private lemma Ts_nodup (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi : i < (splitByX T.X₁ P).length) : ((splitByX T.X₁ P)[i]'hi).Nodup :=
  (interleave_nodup_props (splitByX_length T.X₁ P) ((interleave_splitByX T.X₁ P).symm ▸ hP.1)).2.1 i hi

private lemma Ts_pair_disj (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i j : ℕ} (hi : i < (splitByX T.X₁ P).length) (hj : j < (splitByX T.X₁ P).length) (hne : i ≠ j)
    {u : β} (hui : u ∈ (splitByX T.X₁ P)[i]'hi) (huj : u ∈ (splitByX T.X₁ P)[j]'hj) : False :=
  (interleave_nodup_props (splitByX_length T.X₁ P) ((interleave_splitByX T.X₁ P).symm ▸ hP.1)).2.2.1
    i hi j hj hne u hui huj

private lemma Ts_chain (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi : i < (splitByX T.X₁ P).length) : ((splitByX T.X₁ P)[i]'hi).IsChain T.G.Adj :=
  (interleave_isChain_props (splitByX_length T.X₁ P) (T.Ts_ne hP)
    ((interleave_splitByX T.X₁ P).symm ▸ hP.2.1)).1 i hi

private lemma Ts_adj_xs (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi : i < (P.filter (fun u => decide (u ∈ T.X₁))).length) :
    T.G.Adj (((splitByX T.X₁ P)[i]'(by rw [splitByX_length]; omega)).getLast
        (T.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'hi) ∧
    T.G.Adj ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'hi)
      (((splitByX T.X₁ P)[i + 1]'(by rw [splitByX_length]; omega)).head
        (T.Ts_ne hP _ (List.getElem_mem _))) :=
  (interleave_isChain_props (splitByX_length T.X₁ P) (T.Ts_ne hP)
    ((interleave_splitByX T.X₁ P).symm ▸ hP.2.1)).2 i hi

private lemma Ts_mem_P (T : TwoCompCore β) {P : List β} {S : List β}
    (hS : S ∈ splitByX T.X₁ P) {u : β} (hu : u ∈ S) : u ∈ P := by
  rw [← interleave_splitByX T.X₁ P]
  exact (mem_interleave (splitByX_length T.X₁ P) u).mpr (Or.inl ⟨S, hS, hu⟩)

private lemma Ts_not_X₁ (T : TwoCompCore β) {P : List β} {S : List β}
    (hS : S ∈ splitByX T.X₁ P) {u : β} (hu : u ∈ S) : u ∉ T.X₁ :=
  splitByX_disjoint_X T.X₁ P S hS u hu

private lemma Ts_not_r₁ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) {S : List β}
    (hS : S ∈ splitByX T.X₁ P) {u : β} (hu : u ∈ S) : u ≠ T.r₁ := fun h =>
  T.valid_r₁_not_mem hP (h ▸ T.Ts_mem_P hS hu)

private lemma Ts_not_r₂ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) {S : List β}
    (hS : S ∈ splitByX T.X₁ P) {u : β} (hu : u ∈ S) : u ≠ T.r₂ := fun h =>
  T.valid_r₂_not_mem hP (h ▸ T.Ts_mem_P hS hu)

private lemma splitByX_rev (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    splitByX T.X₁ P.reverse = (splitByX T.X₁ P).reverse.map List.reverse ∧
    P.reverse.filter (fun u => decide (u ∈ T.X₁)) = (P.filter (fun u => decide (u ∈ T.X₁))).reverse := by
  have hlen := splitByX_length T.X₁ P
  have hrev := interleave_reverse hlen
  rw [interleave_splitByX T.X₁ P] at hrev
  have hlen' : ((splitByX T.X₁ P).reverse.map List.reverse).length =
      (P.filter (fun u => decide (u ∈ T.X₁))).reverse.length + 1 := by simp [hlen]
  have hsp := splitByX_interleave T.X₁ hlen'
    (fun x hx => (T.xs_mem hP x).mp (List.mem_reverse.mp hx))
    (fun S hS u hu => by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hS
      exact splitByX_disjoint_X T.X₁ P R (List.mem_reverse.mp hR) u (List.mem_reverse.mp hu))
  rwa [← hrev] at hsp

/-- Contiguous sub-interleave `rng P lo hi` covering `Ts[lo] - xs[lo] - ... - Ts[hi]`. -/
private def rng (T : TwoCompCore β) (P : List β) (lo hi : ℕ) : List β :=
  interleave (((splitByX T.X₁ P).drop lo).take (hi - lo + 1))
    (((P.filter (fun u => decide (u ∈ T.X₁))).drop lo).take (hi - lo))

private lemma rng_full (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    T.rng P 0 T.k = P := by
  simp only [rng, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (by rw [T.Ts_len hP]), List.take_of_length_le (by rw [T.xs_len hP])]
  exact interleave_splitByX T.X₁ P

private lemma rng_self (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi : i ≤ T.k) :
    T.rng P i i = (splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega) := by
  have hi' : i < (splitByX T.X₁ P).length := by rw [T.Ts_len hP]; omega
  simp only [rng, Nat.sub_self, Nat.zero_add, List.take_zero]
  rw [List.drop_eq_getElem_cons hi', List.take_succ_cons, List.take_zero]
  simp [interleave]

private lemma rng_split (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo m hi : ℕ} (h1 : lo ≤ m) (h2 : m < hi) (h3 : hi ≤ T.k) :
    T.rng P lo hi = T.rng P lo m ++
      ((P.filter (fun u => decide (u ∈ T.X₁)))[m]'(by rw [T.xs_len hP]; omega)) ::
      T.rng P (m + 1) hi := by
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hT_eq : (Ts.drop lo).take (hi - lo + 1) =
      (Ts.drop lo).take (m - lo + 1) ++ (Ts.drop (m + 1)).take (hi - (m + 1) + 1) := by
    have hsp := (List.take_append_drop (m - lo + 1) ((Ts.drop lo).take (hi - lo + 1))).symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop] at hsp
    have hidx1 : lo + (m - lo + 1) = m + 1 := by omega
    have hidx2 : hi - lo + 1 - (m - lo + 1) = hi - (m + 1) + 1 := by omega
    rwa [hidx1, hidx2] at hsp
  have hx_eq : (xs.drop lo).take (hi - lo) =
      (xs.drop lo).take (m - lo) ++ (xs[m]'(by omega)) :: (xs.drop (m + 1)).take (hi - (m + 1)) := by
    have hsp := (List.take_append_drop (m - lo) ((xs.drop lo).take (hi - lo))).symm
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop] at hsp
    have hidx1 : lo + (m - lo) = m := by omega
    have hidx2 : hi - lo - (m - lo) = (hi - (m + 1)) + 1 := by omega
    rw [hidx1, hidx2, List.drop_eq_getElem_cons (by omega : m < xs.length), List.take_succ_cons] at hsp
    exact hsp
  have hlen : ((Ts.drop lo).take (m - lo + 1)).length = ((xs.drop lo).take (m - lo)).length + 1 := by
    simp [hTs, hxs]; omega
  change interleave ((Ts.drop lo).take (hi - lo + 1)) ((xs.drop lo).take (hi - lo)) = _
  rw [hT_eq, hx_eq]
  exact (interleave_concat (xs[m]'(by omega)) hlen).symm

private lemma rng_props (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ T.k) :
    ∃ hne : T.rng P lo hi ≠ [],
      (T.rng P lo hi).IsChain T.G.Adj ∧
      (T.rng P lo hi).head hne =
        ((splitByX T.X₁ P)[lo]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) ∧
      (T.rng P lo hi).getLast hne =
        ((splitByX T.X₁ P)[hi]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)) := by
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hlen : ((Ts.drop lo).take (hi - lo + 1)).length = ((xs.drop lo).take (hi - lo)).length + 1 := by
    simp [hTs, hxs]; omega
  have hneS : ∀ S ∈ (Ts.drop lo).take (hi - lo + 1), S ≠ [] := fun S hS =>
    T.Ts_ne hP S (List.mem_of_mem_drop (List.mem_of_mem_take hS))
  obtain ⟨hne, hhead, hlast⟩ := interleave_ne_nil_head_last hlen hneS
  have hch : (T.rng P lo hi).IsChain T.G.Adj := by
    refine interleave_isChain_mk hlen hneS ?_ ?_
    · intro i hi'
      simp only [List.getElem_take, List.getElem_drop]
      exact T.Ts_chain hP (by simp at hi'; rw [T.Ts_len hP]; omega)
    · intro i hi'
      have hilt : i < hi - lo := by simp at hi'; omega
      have hidx : lo + i < xs.length := by omega
      have hT1 : ((Ts.drop lo).take (hi - lo + 1))[i]'(by simp [hTs]; omega) =
          Ts[lo + i]'(by omega) := by simp
      have hT2 : ((Ts.drop lo).take (hi - lo + 1))[i + 1]'(by simp [hTs]; omega) =
          Ts[lo + i + 1]'(by omega) := by simp [Nat.add_assoc]
      have hx1 : ((xs.drop lo).take (hi - lo))[i]'hi' = xs[lo + i]'hidx := by simp
      have hadj := T.Ts_adj_xs hP hidx
      change T.G.Adj ((((Ts.drop lo).take (hi - lo + 1))[i]'(by simp [hTs]; omega)).getLast _)
          (((xs.drop lo).take (hi - lo))[i]'hi') ∧
        T.G.Adj (((xs.drop lo).take (hi - lo))[i]'hi')
          ((((Ts.drop lo).take (hi - lo + 1))[i + 1]'(by simp [hTs]; omega)).head _)
      simp only [hT1, hT2, hx1]
      exact hadj
  refine ⟨hne, hch, ?_, ?_⟩
  · have hT0 : ((Ts.drop lo).take (hi - lo + 1))[0]'(by simp [hTs]; omega) = Ts[lo]'(by omega) := by simp
    exact hhead.trans (by simp only [hT0]; rfl)
  · have hTl : ((Ts.drop lo).take (hi - lo + 1))[((xs.drop lo).take (hi - lo)).length]'(by omega) =
        Ts[hi]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop, hxs]
      congr 1; omega
    exact hlast.trans (by simp only [hTl]; rfl)

private lemma rng_ne (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ T.k) : T.rng P lo hi ≠ [] :=
  (T.rng_props hP h1 h2).1

private lemma rng_chain (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ T.k) : (T.rng P lo hi).IsChain T.G.Adj :=
  (T.rng_props hP h1 h2).2.1

private lemma rng_head (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ T.k) :
    (T.rng P lo hi).head (T.rng_ne hP h1 h2) =
      ((splitByX T.X₁ P)[lo]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) :=
  (T.rng_props hP h1 h2).2.2.1

private lemma rng_last (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ T.k) :
    (T.rng P lo hi).getLast (T.rng_ne hP h1 h2) =
      ((splitByX T.X₁ P)[hi]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)) :=
  (T.rng_props hP h1 h2).2.2.2

private lemma split_consec_on_P (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi : i < T.k) :
    (∃ A B : List β, P = A ++
      (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ::
      ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) :: B) ∧
    (∃ A B : List β, P = A ++
      ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) ::
      (((splitByX T.X₁ P)[i + 1]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) :: B) := by
  have hPsp : P = T.rng P 0 i ++
      ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) :: T.rng P (i + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le i) hi le_rfl)
  have hLne := T.rng_ne hP (Nat.zero_le i) (by omega)
  have hRne := T.rng_ne hP (by omega : i + 1 ≤ T.k) le_rfl
  constructor
  · refine ⟨(T.rng P 0 i).dropLast, T.rng P (i + 1) T.k, ?_⟩
    calc P = T.rng P 0 i ++ ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) :: T.rng P (i + 1) T.k := hPsp
      _ = ((T.rng P 0 i).dropLast ++ [(T.rng P 0 i).getLast hLne]) ++
            ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) :: T.rng P (i + 1) T.k := by
          rw [List.dropLast_append_getLast hLne]
      _ = _ := by rw [T.rng_last hP (Nat.zero_le i) (by omega)]; simp [List.append_assoc]
  · refine ⟨T.rng P 0 i, (T.rng P (i + 1) T.k).tail, ?_⟩
    calc P = T.rng P 0 i ++ ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) :: T.rng P (i + 1) T.k := hPsp
      _ = T.rng P 0 i ++ ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega)) ::
            ((T.rng P (i + 1) T.k).head hRne :: (T.rng P (i + 1) T.k).tail) := by
          rw [List.cons_head_tail hRne]
      _ = _ := by rw [T.rng_head hP (by omega : i + 1 ≤ T.k) le_rfl]

private lemma not_adj_head0_ext (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {w : β} (hw : w ∉ P) :
    ¬ T.G.Adj (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) w := by
  intro hadj
  have hPh : P.head (T.valid_ne_nil hP) =
      ((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) := by
    have := T.rng_head hP (Nat.zero_le T.k) le_rfl
    simpa only [T.rng_full hP] using this
  have hle := T.hnoLong (w :: P) (List.nodup_cons.mpr ⟨hw, hP.1⟩)
    (isChain_cons_of_head (T.valid_ne_nil hP) (hPh.symm ▸ hadj.symm) hP.2.1)
  have := T.valid_len hP; simp at hle; omega

/-- Formula F1 (tails): any two distinct tails `b_i, b_j` (`0 ≤ i < j ≤ k`) are non-adjacent. -/
private lemma tails_nonadj (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i j : ℕ} (hij : i < j) (hj : j ≤ T.k) :
    ¬ T.G.Adj
      (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hxs : xs.length = T.k := T.xs_len hP
  have hP1 : P = T.rng P 0 i ++ (xs[i]'(by omega)) :: T.rng P (i + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le i) (by omega) le_rfl)
  by_cases hjk : j < T.k
  · have hP2 : T.rng P (i + 1) T.k = T.rng P (i + 1) j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
      T.rng_split hP (by omega) hjk le_rfl
    let L := T.rng P 0 i
    let M := T.rng P (i + 1) j
    let R := T.rng P (j + 1) T.k
    have hLne := T.rng_ne hP (Nat.zero_le i) (by omega)
    have hMne := T.rng_ne hP (by omega : i + 1 ≤ j) hj
    have hRne := T.rng_ne hP (by omega : j + 1 ≤ T.k) le_rfl
    let Q := L ++ M.reverse ++ (xs[i]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R
    have hQch : Q.IsChain T.G.Adj := by
      have hLM : (L ++ M.reverse).IsChain T.G.Adj :=
        m_chain_app (T.rng_chain hP (Nat.zero_le i) (by omega))
          (isChain_reverse_of (T.rng_chain hP (by omega) hj)) hLne (List.reverse_ne_nil_iff.mpr hMne)
          (by rw [T.rng_last hP (Nat.zero_le i) (by omega), List.head_reverse, T.rng_last hP (by omega) hj]; exact hadj)
      have htail : (T.r₁ :: (xs[j]'(by omega)) :: R).IsChain T.G.Adj :=
        List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head hRne (by rw [T.rng_head hP (by omega) le_rfl]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2)
            (T.rng_chain hP (by omega) le_rfl)⟩
      exact m_chain_app_cons hLM htail (List.append_ne_nil_of_left_ne_nil hLne _) (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hMne),
              List.getLast_reverse, T.rng_head hP (by omega) hj]
            exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
        (by rw [List.head_cons]; exact ((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm)
    have hperm : Q.Perm (T.r₁ :: P) := by
      rw [hP1, hP2]
      have h1 : (L ++ M.reverse ++ (xs[i]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R).Perm
          (T.r₁ :: (L ++ (xs[i]'(by omega)) :: (M.reverse ++ (xs[j]'(by omega)) :: R))) := by
        calc L ++ M.reverse ++ (xs[i]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R
            = L ++ (M.reverse ++ (xs[i]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R) := List.append_assoc _ _ _
          _ ~ L ++ ((xs[i]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R ++ M.reverse) :=
              List.Perm.append_left L List.perm_append_comm
          _ ~ L ++ (T.r₁ :: (xs[i]'(by omega)) :: ((xs[j]'(by omega)) :: R ++ M.reverse)) :=
              List.Perm.append_left L (by simpa [List.cons_append] using List.Perm.swap T.r₁ (xs[i]'(by omega)) _)
          _ ~ L ++ (T.r₁ :: (xs[i]'(by omega)) :: (M.reverse ++ (xs[j]'(by omega)) :: R)) :=
              List.Perm.append_left L (List.Perm.cons T.r₁ (List.Perm.cons _ List.perm_append_comm))
          _ ~ T.r₁ :: (L ++ (xs[i]'(by omega)) :: (M.reverse ++ (xs[j]'(by omega)) :: R)) :=
              List.perm_middle
      exact h1.trans (List.Perm.cons T.r₁ (List.Perm.append_left L
        (List.Perm.cons _ (List.Perm.append_right _ (List.reverse_perm M)))))
    exact T.contradict_of_perm1 hP hQch hperm
  · have hjeq : j = T.k := by omega
    subst hjeq
    let L := T.rng P 0 i
    let M := T.rng P (i + 1) T.k
    have hLne := T.rng_ne hP (Nat.zero_le i) (by omega)
    have hMne := T.rng_ne hP (by omega : i + 1 ≤ T.k) le_rfl
    let Q := L ++ M.reverse ++ [xs[i]'(by omega), T.r₁]
    have hQch : Q.IsChain T.G.Adj := by
      have hLM : (L ++ M.reverse).IsChain T.G.Adj :=
        m_chain_app (T.rng_chain hP (Nat.zero_le i) (by omega))
          (isChain_reverse_of (T.rng_chain hP (by omega) le_rfl)) hLne (List.reverse_ne_nil_iff.mpr hMne)
          (by rw [T.rng_last hP (Nat.zero_le i) (by omega), List.head_reverse, T.rng_last hP (by omega) le_rfl]; exact hadj)
      exact m_chain_app hLM
        (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm,
          List.isChain_singleton _⟩)
        (List.append_ne_nil_of_left_ne_nil hLne _) (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hMne),
              List.getLast_reverse, T.rng_head hP (by omega) le_rfl, List.head_cons]
            exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
    have hperm : Q.Perm (T.r₁ :: P) := by
      rw [hP1]
      calc L ++ M.reverse ++ [xs[i]'(by omega), T.r₁]
          = L ++ (M.reverse ++ [xs[i]'(by omega), T.r₁]) := List.append_assoc _ _ _
        _ ~ L ++ ([xs[i]'(by omega), T.r₁] ++ M.reverse) := List.Perm.append_left L List.perm_append_comm
        _ ~ L ++ (T.r₁ :: (xs[i]'(by omega)) :: M.reverse) :=
            List.Perm.append_left L (by simpa using List.Perm.swap T.r₁ (xs[i]'(by omega)) M.reverse)
        _ ~ T.r₁ :: (L ++ (xs[i]'(by omega)) :: M.reverse) := List.perm_middle
        _ ~ T.r₁ :: (L ++ (xs[i]'(by omega)) :: M) :=
            List.Perm.cons T.r₁ (List.Perm.append_left L (List.Perm.cons _ (List.reverse_perm M)))
    exact T.contradict_of_perm1 hP hQch hperm

/-- Formula F1 (heads): any two distinct heads `a_i, a_j` (`0 ≤ i < j ≤ k`) are non-adjacent. -/
private lemma heads_nonadj (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i j : ℕ} (hij : i < j) (hj : j ≤ T.k) :
    ¬ T.G.Adj
      (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) := by
  have hrev := T.reverse_valid hP
  have hsp := (T.splitByX_rev hP).1
  have hTs := T.Ts_len hP
  have h1 := T.tails_nonadj hrev (i := T.k - j) (j := T.k - i) (by omega) (by omega)
  have hseg : ∀ r (hr : r ≤ T.k),
      (splitByX T.X₁ P.reverse)[T.k - r]'(by rw [T.Ts_len hrev]; omega) =
        ((splitByX T.X₁ P)[r]'(by rw [hTs]; omega)).reverse := by
    intro r hr
    simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]
    congr 2; omega
  have heq1 : ((splitByX T.X₁ P.reverse)[T.k - j]'(by rw [T.Ts_len hrev]; omega)).getLast
      (T.Ts_ne hrev _ (List.getElem_mem _)) =
      ((splitByX T.X₁ P)[j]'(by rw [hTs]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) := by
    simp only [hseg j hj, List.getLast_reverse]
  have heq2 : ((splitByX T.X₁ P.reverse)[T.k - i]'(by rw [T.Ts_len hrev]; omega)).getLast
      (T.Ts_ne hrev _ (List.getElem_mem _)) =
      ((splitByX T.X₁ P)[i]'(by rw [hTs]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) := by
    simp only [hseg i (by omega), List.getLast_reverse]
  rw [heq1, heq2] at h1
  exact fun h => h1 h.symm

/-- Formula F1 (head-to-tail): `a_0 ≁ b_j` for every `1 ≤ j ≤ k`. -/
private lemma not_adj_head0_last_pos (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.k) :
    ¬ T.G.Adj
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) := by
  intro hadj
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hxs : xs.length = T.k := T.xs_len hP
  by_cases hjk : j < T.k
  · have hPsp : P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
      (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le j) hjk le_rfl)
    have hLne := T.rng_ne hP (Nat.zero_le j) hj
    have hRne := T.rng_ne hP (by omega : j + 1 ≤ T.k) le_rfl
    -- `a_0 ~ b_j`: cycle on `L = rng 0 j`? No, break at `x_0`? Just `r₁ - x_j - (rng (j+1) k)`? No:
    -- `L = T_0 ++ [x_0] ++ rng 1 j`: `Q := (rng 1 j).rev ++ [x_0, r₁, x_j] ++ R` misses `T_0`!
    -- Instead: `Q := (rng 1 j) ++ T_0 ++ [x_0, r₁, x_j] ++ R`!!
    -- Check edges: `rng 1 j` ends at `b_j ~ a_0 = T_0.head`, `T_0.last = b_0 ~ x_0 ~ r₁ ~ x_j ~ R.head`!
    -- WAIT: `x_0` is between `T_0` and `rng 1 j`, so `T_0.last ~ x_0` and `rng 1 j.head ~ x_0`!
    -- Even better: `Q := T.rng P 1 j ++ T.rng P 0 0 ++ [xs[0], r₁, xs[j]] ++ R`!
    have hLsp : T.rng P 0 j = T.rng P 0 0 ++ (xs[0]'(by have := T.hk4; omega)) :: T.rng P 1 j :=
      T.rng_split hP le_rfl hj1 hj
    let A := T.rng P 0 0
    let M := T.rng P 1 j
    let R := T.rng P (j + 1) T.k
    have hAne := T.rng_ne hP le_rfl (Nat.zero_le _)
    have hMne := T.rng_ne hP hj1 hj
    let Q := M ++ A ++ (xs[0]'(by have := T.hk4; omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R
    have hQch : Q.IsChain T.G.Adj := by
      have hMA : (M ++ A).IsChain T.G.Adj :=
        m_chain_app (T.rng_chain hP hj1 hj) (T.rng_chain hP le_rfl (Nat.zero_le _)) hMne hAne
          (by rw [T.rng_last hP hj1 hj, T.rng_head hP le_rfl (Nat.zero_le _)]; exact hadj.symm)
      have htail : (T.r₁ :: (xs[j]'(by omega)) :: R).IsChain T.G.Adj :=
        List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head hRne (by rw [T.rng_head hP (by omega) le_rfl]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2)
            (T.rng_chain hP (by omega) le_rfl)⟩
      exact m_chain_app_cons hMA htail (List.append_ne_nil_of_left_ne_nil hMne _) (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ hAne, T.rng_last hP le_rfl (Nat.zero_le _)]
            exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; have := T.hk4; omega)).1)
        (by rw [List.head_cons]; exact ((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm)
    have hperm : Q.Perm (T.r₁ :: P) := by
      rw [hPsp, hLsp]
      calc M ++ A ++ (xs[0]'(by have := T.hk4; omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R
          ~ A ++ M ++ (xs[0]'(by have := T.hk4; omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R :=
            List.Perm.append_right _ List.perm_append_comm
        _ = A ++ (M ++ (xs[0]'(by have := T.hk4; omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R) := List.append_assoc _ _ _
        _ ~ A ++ ((xs[0]'(by have := T.hk4; omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R ++ M) :=
            List.Perm.append_left A List.perm_append_comm
        _ ~ A ++ (T.r₁ :: (xs[0]'(by have := T.hk4; omega)) :: ((xs[j]'(by omega)) :: R ++ M)) :=
            List.Perm.append_left A (by simpa [List.cons_append] using List.Perm.swap T.r₁ (xs[0]'(by have := T.hk4; omega)) _)
        _ ~ A ++ (T.r₁ :: (xs[0]'(by have := T.hk4; omega)) :: (M ++ (xs[j]'(by omega)) :: R)) :=
            List.Perm.append_left A (List.Perm.cons T.r₁ (List.Perm.cons _ List.perm_append_comm))
        _ ~ T.r₁ :: (A ++ (xs[0]'(by have := T.hk4; omega)) :: (M ++ (xs[j]'(by omega)) :: R)) :=
            List.perm_middle
        _ = T.r₁ :: ((A ++ (xs[0]'(by have := T.hk4; omega)) :: M) ++ (xs[j]'(by omega)) :: R) := by
            simp [List.append_assoc]
    exact T.contradict_of_perm1 hP hQch hperm
  · have hjeq : j = T.k := by omega
    subst hjeq
    -- `a_0 ~ b_k`: `P` is a Hamiltonian cycle! Break at `x_0` and attach `r₁`!
    have hPsp : P = T.rng P 0 0 ++ (xs[0]'(by have := T.hk4; omega)) :: T.rng P 1 T.k :=
      (T.rng_full hP).symm.trans (T.rng_split hP le_rfl (by have := T.hk4; omega) le_rfl)
    let A := T.rng P 0 0
    let M := T.rng P 1 T.k
    have hAne := T.rng_ne hP le_rfl (Nat.zero_le _)
    have hMne := T.rng_ne hP (by have := T.hk4; omega : 1 ≤ T.k) le_rfl
    let Q := M ++ A ++ [xs[0]'(by have := T.hk4; omega), T.r₁]
    have hQch : Q.IsChain T.G.Adj := by
      have hMA : (M ++ A).IsChain T.G.Adj :=
        m_chain_app (T.rng_chain hP (by have := T.hk4; omega) le_rfl)
          (T.rng_chain hP le_rfl (Nat.zero_le _)) hMne hAne
          (by rw [T.rng_last hP (by have := T.hk4; omega) le_rfl, T.rng_head hP le_rfl (Nat.zero_le _)]; exact hadj.symm)
      exact m_chain_app hMA
        (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm,
          List.isChain_singleton _⟩)
        (List.append_ne_nil_of_left_ne_nil hMne _) (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ hAne, T.rng_last hP le_rfl (Nat.zero_le _), List.head_cons]
            exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; have := T.hk4; omega)).1)
    have hperm : Q.Perm (T.r₁ :: P) := by
      rw [hPsp]
      calc M ++ A ++ [xs[0]'(by have := T.hk4; omega), T.r₁]
          ~ A ++ M ++ [xs[0]'(by have := T.hk4; omega), T.r₁] := List.Perm.append_right _ List.perm_append_comm
        _ = A ++ (M ++ [xs[0]'(by have := T.hk4; omega), T.r₁]) := List.append_assoc _ _ _
        _ ~ A ++ ([xs[0]'(by have := T.hk4; omega), T.r₁] ++ M) := List.Perm.append_left A List.perm_append_comm
        _ ~ A ++ (T.r₁ :: (xs[0]'(by have := T.hk4; omega)) :: M) :=
            List.Perm.append_left A (by simpa using List.Perm.swap T.r₁ (xs[0]'(by have := T.hk4; omega)) M)
        _ ~ T.r₁ :: (A ++ (xs[0]'(by have := T.hk4; omega)) :: M) := List.perm_middle
    exact T.contradict_of_perm1 hP hQch hperm

private noncomputable def I_R (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) : Finset β :=
  insert T.r₁ (Finset.univ.image (fun i : Fin (splitByX T.X₁ P).length =>
    ((splitByX T.X₁ P)[i.1]'i.2).getLast (T.Ts_ne hP _ (List.getElem_mem i.2))))

private lemma I_R_spec (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    T.r₁ ∈ T.I_R hP ∧
    Disjoint (T.I_R hP) T.X₁ ∧
    (T.I_R hP).card = T.k + 2 ∧
    T.G.IsIndepSet ((T.I_R hP : Finset β) : Set β) := by
  let Ts := splitByX T.X₁ P
  let f : Fin Ts.length → β := fun i => (Ts[i.1]'i.2).getLast (T.Ts_ne hP _ (List.getElem_mem i.2))
  have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
    by_contra hne
    have hm1 : f i₁ ∈ Ts[i₁.1]'i₁.2 := List.getLast_mem _
    have hm2 : f i₁ ∈ Ts[i₂.1]'i₂.2 := heq ▸ List.getLast_mem _
    exact T.Ts_pair_disj hP i₁.2 i₂.2 (fun h => hne (Fin.ext h)) hm1 hm2
  have hr₁_not : T.r₁ ∉ Finset.univ.image f := by
    intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact T.Ts_not_r₁ hP (List.getElem_mem i.2) (List.getLast_mem _) hi
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · refine Finset.disjoint_insert_left.mpr ⟨T.hr₁X₁, Finset.disjoint_left.mpr fun u hu => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact T.Ts_not_X₁ (List.getElem_mem i.2) (List.getLast_mem _)
  · rw [I_R, Finset.card_insert_of_notMem hr₁_not, Finset.card_image_of_injective _ hf_inj,
      Finset.card_fin, T.Ts_len hP]
  · intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact huv rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'
      exact T.Ts_not_X₁ (List.getElem_mem i.2) (List.getLast_mem _) ((T.hr₁_adj _).mp hadj)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
      exact T.Ts_not_X₁ (List.getElem_mem i.2) (List.getLast_mem _) ((T.hr₁_adj _).mp hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv'
      have hij : i.1 ≠ j.1 := fun h => huv (by
        have h' : i = j := Fin.ext h
        subst h'; rfl)
      have hTs := T.Ts_len hP
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact T.tails_nonadj hP hlt (by omega) hadj
      · exact T.tails_nonadj hP hgt (by omega) hadj.symm

/-- Replace `Ts[0]` with any `Nodup` `G`-chain `H0` covering the same vertices and ending at `b_0`. -/
private lemma replace_front (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {H0 : List β} (hH0ne : H0 ≠ []) (hH0nd : H0.Nodup) (hH0ch : H0.IsChain T.G.Adj)
    (hH0mem : ∀ u, u ∈ H0 ↔ u ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega))
    (hH0last : H0.getLast hH0ne =
      ((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let P1 := interleave (H0 :: Ts.tail) xs
    T.IsValid P1 ∧
    splitByX T.X₁ P1 = H0 :: Ts.tail ∧
    P1.filter (fun u => decide (u ∈ T.X₁)) = xs := by
  intro Ts xs P1
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  have hPeq : P = (Ts[0]'(by omega)) ++ (xs[0]'(by omega)) :: T.rng P 1 T.k :=
    (T.rng_full hP).symm.trans ((T.rng_split hP le_rfl (by omega) le_rfl).trans
      (by rw [T.rng_self hP (Nat.zero_le _)]))
  have hP1eq : P1 = H0 ++ (xs[0]'(by omega)) :: T.rng P 1 T.k := by
    have hdropT : Ts.tail = Ts.drop 1 := by cases Ts <;> simp
    have hxs_eq : xs = (xs[0]'(by omega)) :: xs.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons (i := 0) (l := xs) (by omega)
    have hrng1 : T.rng P 1 T.k = interleave (Ts.drop 1) (xs.drop 1) := by
      change interleave ((Ts.drop 1).take (T.k - 1 + 1)) ((xs.drop 1).take (T.k - 1)) = _
      rw [List.take_of_length_le (by simp [hTs]; omega), List.take_of_length_le (by simp [hxs])]
    calc P1 = interleave (H0 :: Ts.drop 1) ((xs[0]'(by omega)) :: xs.drop 1) := by
          change interleave (H0 :: Ts.tail) xs = _; rw [← hdropT, ← hxs_eq]
      _ = H0 ++ (xs[0]'(by omega)) :: interleave (Ts.drop 1) (xs.drop 1) := by simp only [interleave]
      _ = _ := by rw [← hrng1]
  have hnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨hH0nd, hnd.2.1, fun a ha b hb h => hnd.2.2 a ((hH0mem a).mp ha) b hb h⟩
  have hP1ch : P1.IsChain T.G.Adj := by
    rw [hP1eq]
    exact m_chain_app hH0ch (isChain_of_append_r_bj (hPeq ▸ hP.2.1)) hH0ne (List.cons_ne_nil _ _)
      (by rw [hH0last, List.head_cons]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).1)
  have hP1set : P1.toFinset = T.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    rw [List.mem_toFinset, List.mem_toFinset, hP1eq]
    conv_rhs => rw [hPeq]
    simp only [List.mem_append, hH0mem]; rfl
  have hlen1 : (H0 :: Ts.tail).length = xs.length + 1 := by
    cases h : Ts with
    | nil => rw [h] at hTs; simp at hTs
    | cons _ t => rw [h] at hTs; simp at hTs ⊢; omega
  have hTs1_disj : ∀ S ∈ H0 :: Ts.tail, ∀ u ∈ S, u ∉ T.X₁ := by
    intro S hS u hu
    rcases List.mem_cons.mp hS with rfl | hSt
    · exact T.Ts_not_X₁ (List.getElem_mem _) ((hH0mem u).mp hu)
    · exact T.Ts_not_X₁ (List.mem_of_mem_tail hSt) hu
  have hsp1 := splitByX_interleave T.X₁ hlen1 (fun x hx => (T.xs_mem hP x).mp hx) hTs1_disj
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

private lemma reorder_front_clique (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hclq : ∀ u ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega),
      ∀ v ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega), u ≠ v → T.G.Adj u v)
    {z : β} (hz : z ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega))
    (hz_ne : z ≠ ((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    ∃ (P1 H0 : List β) (hH0ne : H0 ≠ []),
      T.IsValid P1 ∧ splitByX T.X₁ P1 = H0 :: Ts.tail ∧
      P1.filter (fun u => decide (u ∈ T.X₁)) = xs ∧
      (∀ u, u ∈ H0 ↔ u ∈ Ts[0]'(by rw [T.Ts_len hP]; omega)) ∧
      H0.head hH0ne = z ∧
      H0.getLast hH0ne = (Ts[0]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)) := by
  intro Ts xs
  have h0 : 0 < Ts.length := by rw [T.Ts_len hP]; omega
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj
      (fun u hu v hv hne => hclq u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) hne)
      (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr (List.getLast_mem _)) hz_ne
  have hH0mem' : ∀ u, u ∈ H0 ↔ u ∈ Ts[0]'h0 := fun u => by simpa using hH0mem u
  have ⟨hP1, hTs1, hxs1⟩ := T.replace_front hP hH0ne hH0nd hH0ch hH0mem' hH0l
  exact ⟨interleave (H0 :: Ts.tail) xs, H0, hH0ne, hP1, hTs1, hxs1, hH0mem', hH0h, hH0l⟩

/-- Replace `Ts[k]` by any `Nodup` `G`-chain `Hk` covering `Ts[k]` with `xs[k-1] ~ Hk.head`. -/
private lemma replace_last (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {Hk : List β} (hHkne : Hk ≠ []) (hHknd : Hk.Nodup) (hHkch : Hk.IsChain T.G.Adj)
    (hHkmem : ∀ u, u ∈ Hk ↔ u ∈ (splitByX T.X₁ P)[T.k]'(by rw [T.Ts_len hP]; omega))
    (hHx : T.G.Adj ((P.filter (fun u => decide (u ∈ T.X₁)))[T.k - 1]'(by rw [T.xs_len hP]; have := T.hk4; omega))
      (Hk.head hHkne)) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let P1 := interleave (Ts.set T.k Hk) xs
    T.IsValid P1 ∧
    splitByX T.X₁ P1 = Ts.set T.k Hk ∧
    P1.filter (fun u => decide (u ∈ T.X₁)) = xs := by
  intro Ts xs P1
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  have hPeq : P = T.rng P 0 (T.k - 1) ++ (xs[T.k - 1]'(by omega)) :: (Ts[T.k]'(by omega)) := by
    have h1 := (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le _) (by omega : T.k - 1 < T.k) le_rfl)
    have hidx : T.k - 1 + 1 = T.k := by omega
    rw [hidx, T.rng_self hP le_rfl] at h1
    exact h1
  have hset_eq : Ts.set T.k Hk = Ts.take T.k ++ [Hk] := by
    refine List.ext_getElem (by simp [hTs]) fun i hi1 hi2 => ?_
    by_cases hik : i < T.k
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [hTs]; omega), List.getElem_take]
    · have hieq : i = T.k := by simp [hTs] at hi1; omega
      subst hieq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [hTs])]
      simp [hTs]
  have hxs_eq : xs = xs.take (T.k - 1) ++ [xs[T.k - 1]'(by omega)] := by
    have h2 : xs.drop (T.k - 1) = [xs[T.k - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_iff.mpr (by omega)]
    exact (List.take_append_drop (T.k - 1) xs).symm.trans (by rw [h2])
  have hP1eq : P1 = T.rng P 0 (T.k - 1) ++ (xs[T.k - 1]'(by omega)) :: Hk := by
    have hrng : T.rng P 0 (T.k - 1) = interleave (Ts.take T.k) (xs.take (T.k - 1)) := by
      simp only [rng, Ts, xs, List.drop_zero, Nat.sub_zero]
      congr 2; omega
    have hlen : (Ts.take T.k).length = (xs.take (T.k - 1)).length + 1 := by simp [hTs, hxs]; omega
    have hcat := interleave_concat (As := Ts.take T.k) (Bs := [Hk]) (as := xs.take (T.k - 1)) (bs := [])
      (xs[T.k - 1]'(by omega)) hlen
    calc P1 = interleave (Ts.take T.k ++ [Hk]) (xs.take (T.k - 1) ++ [xs[T.k - 1]'(by omega)]) := by
          change interleave (Ts.set T.k Hk) xs = _; rw [← hset_eq, ← hxs_eq]
      _ = interleave (Ts.take T.k) (xs.take (T.k - 1)) ++ (xs[T.k - 1]'(by omega)) :: interleave [Hk] [] := hcat.symm
      _ = _ := by rw [← hrng]; simp [interleave]
  have hnd1 := List.nodup_append.mp (hPeq ▸ hP.1)
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨hnd1.1,
      List.nodup_cons.mpr ⟨fun hm => hnd2.1 ((hHkmem _).mp hm), hHknd⟩,
      fun a ha b hb h => by
        subst h
        rcases List.mem_cons.mp hb with hba | hb'
        · exact hnd1.2.2 a ha (xs[T.k - 1]'(by omega)) List.mem_cons_self hba
        · exact hnd1.2.2 a ha a (List.mem_cons_of_mem _ ((hHkmem a).mp hb')) rfl⟩
  have hP1ch : P1.IsChain T.G.Adj := by
    rw [hP1eq]
    exact m_chain_app_cons (T.rng_chain hP (Nat.zero_le _) (by omega)) hHkch
      (T.rng_ne hP (Nat.zero_le _) (by omega)) hHkne
      (by rw [T.rng_last hP (Nat.zero_le _) (by omega)]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).1) hHx
  have hP1set : P1.toFinset = T.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    rw [List.mem_toFinset, List.mem_toFinset, hP1eq]
    conv_rhs => rw [hPeq]
    simp only [List.mem_append, List.mem_cons, hHkmem]; rfl
  have hlen1 : (Ts.set T.k Hk).length = xs.length + 1 := by simp [hTs, hxs]
  have hTs1_disj : ∀ S ∈ Ts.set T.k Hk, ∀ u ∈ S, u ∉ T.X₁ := by
    intro S hS u hu
    rw [hset_eq, List.mem_append, List.mem_singleton] at hS
    rcases hS with h1 | rfl
    · exact T.Ts_not_X₁ (List.mem_of_mem_take h1) hu
    · exact T.Ts_not_X₁ (List.getElem_mem _) ((hHkmem u).mp hu)
  have hsp1 := splitByX_interleave T.X₁ hlen1 (fun x hx => (T.xs_mem hP x).mp hx) hTs1_disj
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

private lemma front_nonlast_not_adj_last_pos (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hchord : T.G.Adj
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))))
    {u : β} (hu : u ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega))
    (hune : u ≠ ((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)))
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.k) :
    ¬ T.G.Adj u
      (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) := by
  let Ts := splitByX T.X₁ P
  have h0 : 0 < Ts.length := by rw [T.Ts_len hP]; omega
  let T0 := Ts[0]'h0
  have hT0ne := T.Ts_ne hP T0 (List.getElem_mem h0)
  by_cases hua : u = T0.head hT0ne
  · rw [hua]; exact T.not_adj_head0_last_pos hP hj1 hj
  · -- Split `T0 = L1 ++ u :: L2` (`L1 ≠ [], L2 ≠ []`); `H0 := u :: L1.reverse ++ L2`?? No:
    -- `H0 := L2.reverse ++ L1.reverse`? Wait: `u` must be head and `b0 = L2.last` must be last!
    -- Wait: `a0 ~ b0` means `T0` is a cycle `L1 ++ u :: L2`, so `H0 := L1.reverse ++ L2`? No, `L1.head = a0 ~ b0 = L2.last`!
    -- Check `H0 := (u :: L1.reverse)`? No! From `u`, go backwards along `L1`: `u - L1.last - ... - a0 - b0` hits `b0` early!
    -- Instead, go FORWARDS? No: `L2` ends at `b0`, so `T0 \ {b0}` has a Ham path from `u`? Wait: on a cycle `a0 - ... - u - ... - b0 - a0`,
    -- `u` is NOT necessarily able to reach `b0` as a Ham path of `T0`! Wait: how did `PathCore.front_nonlast_not_adj_last_pos` prove it?!
    -- `u` goes to `b_j`, NOT a Ham path of `T0`! Split `T0 = L1 ++ u :: L2`: `L1` is `a0..u^-`, `L2` is `u^+..b0`!
    -- On `P = L1 ++ u :: L2 ++ x_0 :: rng 1 j ++ x_j :: rng (j+1) k`:
    -- `Q := L2.reverse ++ [u] ++ (rng 1 j).rev ++ [x_0, r₁]`? No, `L2.head = u^+ ~ u`!
    -- Check `L2` + `L1`: `b0 = L2.last ~ a0 = L1.head`, so `L2 ++ L1` is a chain from `u^+` to `u^-`!
    -- And `L1.rev ++ L2.rev`? No: `L1` ends at `u^- ~ u`, `L2` starts at `u^+ ~ u`, AND `b0 ~ x_0`!
    -- Path using `a0 ~ b0` AND `u ~ b_j`:
    -- `M := rng 1 j` (`a_1 .. b_j`), `R := rng (j+1) k` (if `j < k`).
    -- Start at `L1.rev` (`u^- ⇝ a_0`) `- b_0` (`L2.rev` ends at `u^+`!) Wait: we need `b_0 ~ x_0`, so:
    -- `M` (`a_1 ⇝ b_j`) `- u -` `L1.rev` (`u^- ⇝ a_0`) `-` `L2.rev` (`b_0 ⇝ u^+`) — misses `x_0`!
    -- Put `x_0` between `b_0` and `a_1`? NO: `L1.rev` (`u^- ⇝ a_0`) `- b_0`? Look:
    -- `L2` (`u^+ ⇝ b_0`) `-` `L1` (`a_0 ⇝ u^-`) `- u -` `M.rev` (`b_j ⇝ a_1`) `- x_0 - r₁` (if `j = k`) OR `- x_0 - r₁ - x_j - R` (if `j < k`)!!
    -- CHECK EVERY EDGE:
    -- `L2` ends at `b_0 ~ a_0 = L1.head`, `L1` ends at `u^- ~ u ~ b_j = M.rev.head`, `M.rev` ends at `a_1 ~ x_0 ~ r₁`!!
    obtain ⟨L1, L2, hL1ne, hL2ne, hT0eq, hL1ch, hL2ch, hL1u, _, hL1h, hL2l⟩ :=
      m_list_split_int hT0ne (T.Ts_nodup hP h0) (T.Ts_chain hP h0) hu hua hune
    intro hadj
    let xs := P.filter (fun v => decide (v ∈ T.X₁))
    have hxs : xs.length = T.k := T.xs_len hP
    have hk4 := T.hk4
    have hL2L1 : (L2 ++ L1).IsChain T.G.Adj :=
      m_chain_app hL2ch hL1ch hL2ne hL1ne (by rw [hL2l, hL1h]; exact hchord.symm)
    have hP0 : P = T0 ++ (xs[0]'(by omega)) :: T.rng P 1 T.k :=
      (T.rng_full hP).symm.trans ((T.rng_split hP le_rfl (by omega) le_rfl).trans
        (by rw [T.rng_self hP (Nat.zero_le _)]))
    by_cases hjk : j < T.k
    · have hP1 : T.rng P 1 T.k = T.rng P 1 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
        T.rng_split hP hj1 hjk le_rfl
      let M := T.rng P 1 j
      let R := T.rng P (j + 1) T.k
      have hMne := T.rng_ne hP hj1 hj
      have hRne := T.rng_ne hP (by omega : j + 1 ≤ T.k) le_rfl
      let Q := (L2 ++ L1) ++ u :: (M.reverse ++ (xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R)
      have hQch : Q.IsChain T.G.Adj := by
        have htail : (T.r₁ :: (xs[j]'(by omega)) :: R).IsChain T.G.Adj :=
          List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _)),
            isChain_cons_of_head hRne (by rw [T.rng_head hP (by omega) le_rfl]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2)
              (T.rng_chain hP (by omega) le_rfl)⟩
        have hMr : (M.reverse ++ (xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R).IsChain T.G.Adj :=
          m_chain_app_cons (isChain_reverse_of (T.rng_chain hP hj1 hj)) htail
            (List.reverse_ne_nil_iff.mpr hMne) (List.cons_ne_nil _ _)
            (by rw [List.getLast_reverse, T.rng_head hP hj1 hj]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
            (by rw [List.head_cons]; exact ((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm)
        exact m_chain_app_cons hL2L1 hMr (List.append_ne_nil_of_left_ne_nil hL2ne _)
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hMne) _)
          (by rw [List.getLast_append_of_ne_nil _ hL1ne]; exact hL1u)
          (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hMne), List.head_reverse,
                T.rng_last hP hj1 hj]; exact hadj)
      have hperm : Q.Perm (T.r₁ :: P) := by
        rw [hP0, hT0eq, hP1]
        have hTperm : ((L2 ++ L1) ++ [u]).Perm (L1 ++ u :: L2) := by
          calc (L2 ++ L1) ++ [u]
              = L2 ++ (L1 ++ [u]) := List.append_assoc _ _ _
            _ ~ (L1 ++ [u]) ++ L2 := List.perm_append_comm
            _ = L1 ++ u :: L2 := by simp [List.append_assoc]
        have hQ_eq : Q = ((L2 ++ L1) ++ [u]) ++ (M.reverse ++ (xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R) := by
          simp [Q, List.append_assoc]
        rw [hQ_eq]
        calc ((L2 ++ L1) ++ [u]) ++ (M.reverse ++ (xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R)
            ~ (L1 ++ u :: L2) ++ (M.reverse ++ (xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R) :=
              List.Perm.append_right _ hTperm
          _ ~ (L1 ++ u :: L2) ++ ((xs[0]'(by omega)) :: T.r₁ :: (xs[j]'(by omega)) :: R ++ M.reverse) :=
              List.Perm.append_left _ List.perm_append_comm
          _ ~ (L1 ++ u :: L2) ++ (T.r₁ :: (xs[0]'(by omega)) :: ((xs[j]'(by omega)) :: R ++ M.reverse)) :=
              List.Perm.append_left _ (by simpa [List.cons_append] using List.Perm.swap T.r₁ (xs[0]'(by omega)) _)
          _ ~ (L1 ++ u :: L2) ++ (T.r₁ :: (xs[0]'(by omega)) :: (M.reverse ++ (xs[j]'(by omega)) :: R)) :=
              List.Perm.append_left _ (List.Perm.cons T.r₁ (List.Perm.cons _ List.perm_append_comm))
          _ ~ T.r₁ :: ((L1 ++ u :: L2) ++ (xs[0]'(by omega)) :: (M.reverse ++ (xs[j]'(by omega)) :: R)) :=
              List.perm_middle
          _ ~ T.r₁ :: ((L1 ++ u :: L2) ++ (xs[0]'(by omega)) :: (M ++ (xs[j]'(by omega)) :: R)) :=
              List.Perm.cons T.r₁ (List.Perm.append_left _ (List.Perm.cons _ (List.Perm.append_right _ (List.reverse_perm M))))
      exact T.contradict_of_perm1 hP hQch hperm
    · have hjeq : j = T.k := by omega
      subst hjeq
      let M := T.rng P 1 T.k
      have hMne := T.rng_ne hP (by omega : 1 ≤ T.k) le_rfl
      let Q := (L2 ++ L1) ++ u :: (M.reverse ++ [xs[0]'(by omega), T.r₁])
      have hQch : Q.IsChain T.G.Adj := by
        have hMr : (M.reverse ++ [xs[0]'(by omega), T.r₁]).IsChain T.G.Adj :=
          m_chain_app (isChain_reverse_of (T.rng_chain hP (by omega) le_rfl))
            (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm,
              List.isChain_singleton _⟩)
            (List.reverse_ne_nil_iff.mpr hMne) (List.cons_ne_nil _ _)
            (by rw [List.getLast_reverse, T.rng_head hP (by omega) le_rfl, List.head_cons]
                exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
        exact m_chain_app_cons hL2L1 hMr (List.append_ne_nil_of_left_ne_nil hL2ne _)
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hMne) _)
          (by rw [List.getLast_append_of_ne_nil _ hL1ne]; exact hL1u)
          (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hMne), List.head_reverse,
                T.rng_last hP (by omega) le_rfl]; exact hadj)
      have hperm : Q.Perm (T.r₁ :: P) := by
        rw [hP0, hT0eq]
        have hTperm : ((L2 ++ L1) ++ [u]).Perm (L1 ++ u :: L2) := by
          calc (L2 ++ L1) ++ [u]
              = L2 ++ (L1 ++ [u]) := List.append_assoc _ _ _
            _ ~ (L1 ++ [u]) ++ L2 := List.perm_append_comm
            _ = L1 ++ u :: L2 := by simp [List.append_assoc]
        have hQ_eq : Q = ((L2 ++ L1) ++ [u]) ++ (M.reverse ++ [xs[0]'(by omega), T.r₁]) := by
          simp [Q, List.append_assoc]
        rw [hQ_eq]
        calc ((L2 ++ L1) ++ [u]) ++ (M.reverse ++ [xs[0]'(by omega), T.r₁])
            ~ (L1 ++ u :: L2) ++ (M.reverse ++ [xs[0]'(by omega), T.r₁]) := List.Perm.append_right _ hTperm
          _ ~ (L1 ++ u :: L2) ++ ([xs[0]'(by omega), T.r₁] ++ M.reverse) := List.Perm.append_left _ List.perm_append_comm
          _ ~ (L1 ++ u :: L2) ++ (T.r₁ :: (xs[0]'(by omega)) :: M.reverse) :=
              List.Perm.append_left _ (by simpa using List.Perm.swap T.r₁ (xs[0]'(by omega)) M.reverse)
          _ ~ T.r₁ :: ((L1 ++ u :: L2) ++ (xs[0]'(by omega)) :: M.reverse) := List.perm_middle
          _ ~ T.r₁ :: ((L1 ++ u :: L2) ++ (xs[0]'(by omega)) :: M) :=
              List.Perm.cons T.r₁ (List.Perm.append_left _ (List.Perm.cons _ (List.reverse_perm M)))
      exact T.contradict_of_perm1 hP hQch hperm

private lemma rotate_at_x0 (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hadj : T.G.Adj
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ T.X₁)))[0]'(by rw [T.xs_len hP]; have := T.hk4; omega))) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let P1 := interleave ((Ts[0]'(by rw [T.Ts_len hP]; omega)).reverse :: Ts.tail) xs
    T.IsValid P1 ∧
    splitByX T.X₁ P1 = (Ts[0]'(by rw [T.Ts_len hP]; omega)).reverse :: Ts.tail ∧
    P1.filter (fun u => decide (u ∈ T.X₁)) = xs := by
  intro Ts xs P1
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  have hPeq : P = (Ts[0]'(by omega)) ++ (xs[0]'(by omega)) :: T.rng P 1 T.k :=
    (T.rng_full hP).symm.trans ((T.rng_split hP le_rfl (by omega) le_rfl).trans
      (by rw [T.rng_self hP (Nat.zero_le _)]))
  have hP1eq : P1 = (Ts[0]'(by omega)).reverse ++ (xs[0]'(by omega)) :: T.rng P 1 T.k := by
    have hdropT : Ts.tail = Ts.drop 1 := by cases Ts <;> simp
    have hxs_eq : xs = (xs[0]'(by omega)) :: xs.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons (i := 0) (l := xs) (by omega)
    have hrng1 : T.rng P 1 T.k = interleave (Ts.drop 1) (xs.drop 1) := by
      change interleave ((Ts.drop 1).take (T.k - 1 + 1)) ((xs.drop 1).take (T.k - 1)) = _
      rw [List.take_of_length_le (by simp [hTs]; omega), List.take_of_length_le (by simp [hxs])]
    calc P1 = interleave ((Ts[0]'(by omega)).reverse :: Ts.drop 1) ((xs[0]'(by omega)) :: xs.drop 1) := by
          change interleave ((Ts[0]'(by omega)).reverse :: Ts.tail) xs = _; rw [← hdropT, ← hxs_eq]
      _ = (Ts[0]'(by omega)).reverse ++ (xs[0]'(by omega)) :: interleave (Ts.drop 1) (xs.drop 1) := by simp only [interleave]
      _ = _ := by rw [← hrng1]
  have hnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1,
      fun a ha b hb h => hnd.2.2 a (List.mem_reverse.mp ha) b hb h⟩
  have hP1ch : P1.IsChain T.G.Adj := by
    rw [hP1eq]
    exact m_chain_app (isChain_reverse_of (T.Ts_chain hP (by rw [T.Ts_len hP]; omega)))
      (isChain_of_append_r_bj (hPeq ▸ hP.2.1)) (List.reverse_ne_nil_iff.mpr (T.Ts_ne hP _ (List.getElem_mem _)))
      (List.cons_ne_nil _ _) (by rw [List.getLast_reverse, List.head_cons]; exact hadj)
  have hP1set : P1.toFinset = T.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    rw [List.mem_toFinset, List.mem_toFinset, hP1eq]
    conv_rhs => rw [hPeq]
    simp only [List.mem_append, List.mem_reverse]
  have hlen1 : ((Ts[0]'(by omega)).reverse :: Ts.tail).length = xs.length + 1 := by
    rw [List.length_cons, List.length_tail, hTs, hxs]; omega
  have hTs1_disj : ∀ S ∈ (Ts[0]'(by omega)).reverse :: Ts.tail, ∀ u ∈ S, u ∉ T.X₁ := by
    intro S hS u hu
    rcases List.mem_cons.mp hS with rfl | hSt
    · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_reverse.mp hu)
    · exact T.Ts_not_X₁ (List.mem_of_mem_tail hSt) hu
  have hsp1 := splitByX_interleave T.X₁ hlen1 (fun x hx => (T.xs_mem hP x).mp hx) hTs1_disj
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

private lemma rotate_at_x (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < T.k)
    (hadj : T.G.Adj
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
      ((P.filter (fun u => decide (u ∈ T.X₁)))[i]'(by rw [T.xs_len hP]; omega))) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let Ts1 := (Ts.take (i + 1)).reverse.map List.reverse ++ Ts.drop (i + 1)
    let xs1 := (xs.take i).reverse ++ (xs[i]'(by rw [T.xs_len hP]; omega)) :: xs.drop (i + 1)
    let P1 := interleave Ts1 xs1
    T.IsValid P1 ∧ splitByX T.X₁ P1 = Ts1 ∧ P1.filter (fun u => decide (u ∈ T.X₁)) = xs1 := by
  intro Ts xs Ts1 xs1 P1
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hPeq : P = T.rng P 0 i ++ (xs[i]'(by omega)) :: T.rng P (i + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le i) hi le_rfl)
  let L := T.rng P 0 i
  let R := T.rng P (i + 1) T.k
  have hL_eq : L = interleave (Ts.take (i + 1)) (xs.take i) := by
    simp only [L, rng, Ts, xs, List.drop_zero, Nat.sub_zero]
  have hR_eq : R = interleave (Ts.drop (i + 1)) (xs.drop (i + 1)) := by
    change interleave ((Ts.drop (i + 1)).take (T.k - (i + 1) + 1)) ((xs.drop (i + 1)).take (T.k - (i + 1))) = _
    rw [List.take_of_length_le (by simp [hTs]; omega), List.take_of_length_le (by simp [hxs])]
  have hLlen : (Ts.take (i + 1)).length = (xs.take i).length + 1 := by simp [hTs, hxs]
  have hLrev : L.reverse = interleave ((Ts.take (i + 1)).reverse.map List.reverse) (xs.take i).reverse := by
    rw [hL_eq]; exact interleave_reverse hLlen
  have hP1eq : P1 = L.reverse ++ (xs[i]'(by omega)) :: R := by
    have htake : ((Ts.take (i + 1)).reverse.map List.reverse).length = (xs.take i).reverse.length + 1 := by
      simp [hTs, hxs]
    change interleave Ts1 xs1 = _
    rw [hLrev, hR_eq]; exact (interleave_concat (xs[i]'(by omega)) htake).symm
  have hnd := List.nodup_append.mp (hPeq ▸ hP.1)
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1,
      fun a ha b hb h => hnd.2.2 a (List.mem_reverse.mp ha) b hb h⟩
  have hP1ch : P1.IsChain T.G.Adj := by
    rw [hP1eq]
    exact m_chain_app (isChain_reverse_of (T.rng_chain hP (Nat.zero_le i) (by omega)))
      (isChain_of_append_r_bj (hPeq ▸ hP.2.1))
      (List.reverse_ne_nil_iff.mpr (T.rng_ne hP (Nat.zero_le i) (by omega))) (List.cons_ne_nil _ _)
      (by rw [List.getLast_reverse, T.rng_head hP (Nat.zero_le i) (by omega), List.head_cons]; exact hadj)
  have hP1set : P1.toFinset = T.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    rw [List.mem_toFinset, List.mem_toFinset, hP1eq]
    conv_rhs => rw [hPeq]
    simp only [List.mem_append, List.mem_reverse]; rfl
  have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1, hTs, hxs]; omega
  have hxs1 : ∀ x ∈ xs1, x ∈ T.X₁ := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact (T.xs_mem hP x).mp (List.mem_of_mem_take (List.mem_reverse.mp h1))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact (T.xs_mem hP _).mp (List.getElem_mem _)
      · exact (T.xs_mem hP x).mp (List.mem_of_mem_drop h3)
  have hTs1 : ∀ S ∈ Ts1, ∀ u ∈ S, u ∉ T.X₁ := by
    intro S hS u hu
    rcases List.mem_append.mp hS with h1 | h2
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h1
      exact T.Ts_not_X₁ (List.mem_of_mem_take (List.mem_reverse.mp hQ)) (List.mem_reverse.mp hu)
    · exact T.Ts_not_X₁ (List.mem_of_mem_drop h2) hu
  have _ := hi1
  have hsp1 := splitByX_interleave T.X₁ hlen1 hxs1 hTs1
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

private lemma rewire_head0_int (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.k)
    {L_j R_j : List β} {z : β} (hLj : L_j ≠ []) (hRj : R_j ≠ [])
    (hTjeq : (splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega) = L_j ++ z :: R_j)
    (hadj : T.G.Adj
      (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) z) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let Ts1 := L_j.reverse ::
      (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
        ((Ts[0]'(by rw [T.Ts_len hP]; omega)).reverse ++ z :: R_j) :: Ts.drop (j + 1))
    let xs1 := (xs.take j).reverse ++ xs.drop j
    let P1 := interleave Ts1 xs1
    T.IsValid P1 ∧ splitByX T.X₁ P1 = Ts1 ∧ P1.filter (fun u => decide (u ∈ T.X₁)) = xs1 := by
  intro Ts xs Ts1 xs1 P1
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  let L_pre := T.rng P 0 (j - 1)
  have hLpre_ne := T.rng_ne hP (Nat.zero_le (j - 1)) (by omega)
  have hPsp1 : P = L_pre ++ (xs[j - 1]'(by omega)) :: T.rng P j T.k := by
    have h1 := (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le (j - 1)) (by omega : j - 1 < T.k) le_rfl)
    simpa only [show j - 1 + 1 = j by omega] using h1
  let R_tail : List β := if hjk : j < T.k then (xs[j]'(by omega)) :: T.rng P (j + 1) T.k else []
  have hRpost : T.rng P j T.k = (Ts[j]'(by omega)) ++ R_tail := by
    by_cases hjk : j < T.k
    · simp only [R_tail, hjk, ↓reduceDIte]
      rw [T.rng_split hP le_rfl hjk le_rfl, T.rng_self hP hj]
    · have hjeq : j = T.k := by omega
      subst hjeq; simp only [R_tail, lt_self_iff_false, ↓reduceDIte, List.append_nil]
      exact T.rng_self hP le_rfl
  have hPfull : P = L_pre ++ (xs[j - 1]'(by omega)) :: (L_j ++ z :: (R_j ++ R_tail)) := by
    calc P = L_pre ++ (xs[j - 1]'(by omega)) :: T.rng P j T.k := hPsp1
      _ = L_pre ++ (xs[j - 1]'(by omega)) :: ((Ts[j]'(by omega)) ++ R_tail) := by rw [hRpost]
      _ = L_pre ++ (xs[j - 1]'(by omega)) :: ((L_j ++ z :: R_j) ++ R_tail) := by
          rw [show Ts[j]'(by omega) = L_j ++ z :: R_j from hTjeq]
      _ = _ := by simp [List.append_assoc]
  have hP1eq : P1 = L_j.reverse ++ (xs[j - 1]'(by omega)) :: (L_pre.reverse ++ z :: (R_j ++ R_tail)) := by
    have hLpre_eq : L_pre = interleave (Ts.take j) (xs.take (j - 1)) := by
      simp only [L_pre, rng, Ts, xs, List.drop_zero, Nat.sub_zero]
      congr 2; omega
    have hLpre_len : (Ts.take j).length = (xs.take (j - 1)).length + 1 := by simp [hTs, hxs]; omega
    have hLpre_rev : L_pre.reverse = interleave ((Ts.take j).reverse.map List.reverse) (xs.take (j - 1)).reverse := by
      rw [hLpre_eq]; exact interleave_reverse hLpre_len
    have htake_j : (Ts.take j).reverse.map List.reverse =
        ((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++ [(Ts[0]'(by omega)).reverse] := by
      have ht1 : Ts.take j = (Ts[0]'(by omega)) :: (Ts.drop 1).take (j - 1) := by
        have hTs_cons : Ts = (Ts[0]'(by omega)) :: Ts.drop 1 := by
          simpa only [List.drop_zero] using List.drop_eq_getElem_cons (i := 0) (l := Ts) (by omega)
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        conv_lhs => rw [hTs_cons, hk']
        simp [hk']
      rw [ht1, List.reverse_cons, List.map_append, List.map_singleton]
    have hxs_rev : (xs.take j).reverse = (xs[j - 1]'(by omega)) :: (xs.take (j - 1)).reverse := by
      have h1 : xs.take j = xs.take (j - 1) ++ [xs[j - 1]'(by omega)] := by
        have h := List.take_succ_eq_append_getElem (i := j - 1) (l := xs) (by omega)
        rw [show j - 1 + 1 = j by omega] at h; exact h
      rw [h1, List.reverse_append]; simp
    have h_app_last : ∀ (As : List (List β)) (Tlast as S : List β),
        (As ++ [Tlast]).length = as.length + 1 →
        interleave (As ++ [Tlast ++ S]) as = interleave (As ++ [Tlast]) as ++ S := by
      intro As; induction As with
      | nil =>
        intro Tlast as S hl
        cases as with
        | nil => simp [interleave]
        | cons _ _ => simp at hl
      | cons A At ih =>
        intro Tlast as S hl
        cases as with
        | nil => simp at hl
        | cons a at' =>
          simp only [List.cons_append, List.length_cons, Nat.add_right_cancel_iff] at hl ⊢
          simp only [interleave, List.append_assoc, List.cons_append]; congr 2; exact ih Tlast at' S hl
    have hA_len : (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++ [(Ts[0]'(by omega)).reverse]).length =
        (xs.take (j - 1)).reverse.length + 1 := by simp [hTs, hxs]
    have hMid_app : interleave (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
        [(Ts[0]'(by omega)).reverse ++ z :: R_j]) (xs.take (j - 1)).reverse = L_pre.reverse ++ z :: R_j := by
      rw [h_app_last _ _ _ _ hA_len, ← htake_j, ← hLpre_rev]
    have hxs1_eq : xs1 = (xs[j - 1]'(by omega)) :: ((xs.take (j - 1)).reverse ++ xs.drop j) := by
      simp only [xs1, hxs_rev, List.cons_append]
    change interleave Ts1 xs1 = _
    rw [hxs1_eq]; simp only [Ts1, interleave]; congr 2
    by_cases hjk : j < T.k
    · have hdxj : xs.drop j = (xs[j]'(by omega)) :: xs.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      have hlenM : (((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++
          [(Ts[0]'(by omega)).reverse ++ z :: R_j]).length = (xs.take (j - 1)).reverse.length + 1 := by
        simp [hTs, hxs]
      have hcat := interleave_concat
        (As := ((Ts.drop 1).take (j - 1)).reverse.map List.reverse ++ [(Ts[0]'(by omega)).reverse ++ z :: R_j])
        (Bs := Ts.drop (j + 1)) (as := (xs.take (j - 1)).reverse) (bs := xs.drop (j + 1)) (xs[j]'(by omega)) hlenM
      simp only [List.append_assoc, List.singleton_append] at hcat
      have hrng_tail : interleave (Ts.drop (j + 1)) (xs.drop (j + 1)) = T.rng P (j + 1) T.k := by
        change _ = interleave ((Ts.drop (j + 1)).take (T.k - (j + 1) + 1)) ((xs.drop (j + 1)).take (T.k - (j + 1)))
        rw [List.take_of_length_le (by simp [hTs]; omega), List.take_of_length_le (by simp [hxs])]
      rw [hdxj, ← hcat, hMid_app, hrng_tail]
      simp [R_tail, hjk, List.append_assoc]
    · have hdT : Ts.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hdx : xs.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [hdT, hdx, List.append_nil, R_tail, hjk, ↓reduceDIte]
      exact hMid_app
  have hnd1 := List.nodup_append.mp (hPfull ▸ hP.1)
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hnd3 := List.nodup_append.mp hnd2.2
  have hP1nd : P1.Nodup := by
    rw [hP1eq]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd3.1,
      List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd1.1, hnd3.2.1,
        fun a ha b hb h => by
          subst h; exact hnd1.2.2 a (List.mem_reverse.mp ha) a
            (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) rfl⟩⟩,
      fun a ha b hb h => by
        subst h; rw [List.mem_reverse] at ha
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact hnd2.1 (List.mem_append_left _ ha)
        · rcases List.mem_append.mp hb1 with hb2 | hb3
          · exact hnd1.2.2 a (List.mem_reverse.mp hb2) a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) rfl
          · exact hnd3.2.2 a ha a hb3 rfl⟩
    rcases List.mem_append.mp h with h1 | h2
    · exact hnd1.2.2 _ (List.mem_reverse.mp h1) _ List.mem_cons_self rfl
    · exact hnd2.1 (List.mem_append_right _ h2)
  have hP1ch : P1.IsChain T.G.Adj := by
    rw [hP1eq]
    have hchP := hPfull ▸ hP.2.1
    have hLpre_x : T.G.Adj (L_pre.getLast hLpre_ne) (xs[j - 1]'(by omega)) :=
      adj_across_append_bj hchP hLpre_ne (List.cons_ne_nil _ _)
    have ⟨hx_Lj, hrest1⟩ := isChain_cons_head_tail
      (List.append_ne_nil_of_left_ne_nil hLj _) (isChain_of_append_r_bj hchP)
    have hLjx : T.G.Adj (L_j.head hLj) (xs[j - 1]'(by omega)) := by
      simpa only [List.head_append_of_ne_nil hLj] using hx_Lj.symm
    have hpart2 : (L_pre.reverse ++ z :: (R_j ++ R_tail)).IsChain T.G.Adj :=
      m_chain_app (isChain_reverse_of (isChain_of_append_l_bj hchP))
        (isChain_of_append_r_bj hrest1) (List.reverse_ne_nil_iff.mpr hLpre_ne) (List.cons_ne_nil _ _)
        (by rw [List.getLast_reverse, T.rng_head hP (Nat.zero_le (j - 1)) (by omega), List.head_cons]; exact hadj)
    exact m_chain_app_cons (isChain_reverse_of (isChain_of_append_l_bj hrest1)) hpart2
      (List.reverse_ne_nil_iff.mpr hLj) (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hLpre_ne) _)
      (by rw [List.getLast_reverse]; exact hLjx)
      (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hLpre_ne), List.head_reverse]; exact hLpre_x.symm)
  have hP1set : P1.toFinset = T.P₀.toFinset := by
    rw [← hP.2.2]; ext u
    rw [List.mem_toFinset, List.mem_toFinset, hP1eq]
    conv_rhs => rw [hPfull]
    simp only [List.mem_append, List.mem_cons, List.mem_reverse]
    tauto
  have hlen1 : Ts1.length = xs1.length + 1 := by simp [Ts1, xs1, hTs, hxs]; omega
  have hxs1 : ∀ x ∈ xs1, x ∈ T.X₁ := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact (T.xs_mem hP x).mp (List.mem_of_mem_take (List.mem_reverse.mp h1))
    · exact (T.xs_mem hP x).mp (List.mem_of_mem_drop h2)
  have hTs1 : ∀ S ∈ Ts1, ∀ u ∈ S, u ∉ T.X₁ := fun S hS u hu => by
    rcases List.mem_cons.mp hS with rfl | h1
    · exact T.Ts_not_X₁ (List.getElem_mem _) (hTjeq ▸ List.mem_append_left _ (List.mem_reverse.mp hu))
    · rcases List.mem_append.mp h1 with h2 | h3
      · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h2
        exact T.Ts_not_X₁ (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hQ))) (List.mem_reverse.mp hu)
      · rcases List.mem_cons.mp h3 with rfl | h4
        · rcases List.mem_append.mp hu with hu0 | huR
          · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_reverse.mp hu0)
          · exact T.Ts_not_X₁ (List.getElem_mem _) (hTjeq ▸ List.mem_append_right _ huR)
        · exact T.Ts_not_X₁ (List.mem_of_mem_drop h4) hu
  have _ := hRj
  have hsp1 := splitByX_interleave T.X₁ hlen1 hxs1 hTs1
  exact ⟨⟨hP1nd, hP1ch, hP1set⟩, hsp1.1, hsp1.2⟩

private lemma cut_ge_k (T : TwoCompCore β) {A S : Finset β} (hAne : A.Nonempty)
    (hr₁A : T.r₁ ∉ A) (hr₁S : T.r₁ ∉ S) (hr₂S : T.r₂ ∉ S)
    (hdisj : Disjoint A S) (hsep : ∀ u ∈ A, ∀ w, T.G.Adj u w → w ∈ A ∨ w ∈ S) :
    T.k ≤ S.card := by
  by_contra hlt
  exact ak3_not_connected_of_sep hAne hdisj hsep hr₁A hr₁S
    (T.hconn_away S hr₁S hr₂S (by omega))

private lemma indep_card_le_of_disj_X₂ (T : TwoCompCore β) {I : Finset β}
    (hr₂ : T.r₂ ∉ I) (hdisj : Disjoint I T.X₂) (hind : T.G.IsIndepSet (I : Set β)) :
    I.card ≤ T.k + 2 := by
  have hJind : T.G.IsIndepSet ((insert T.r₂ I : Finset β) : Set β) := by
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact huv rfl
    · exact Finset.disjoint_left.mp hdisj hv' ((T.hr₂_adj _).mp hadj)
    · exact Finset.disjoint_left.mp hdisj hu' ((T.hr₂_adj _).mp hadj.symm)
    · exact hind hu' hv' huv hadj
  have hle := T.hα (insert T.r₂ I) hJind
  rw [Finset.card_insert_of_notMem hr₂] at hle; omega

/-! ### Section 2: `TwoCompCore.false` — Steps 1–5 -/

/-- **Fact 1a**: `a_0 ∉ X₂` and `b_k ∉ X₂` on every valid path `P`. -/
private lemma head0_not_X₂ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂ := by
  intro hx
  have hPh : P.head (T.valid_ne_nil hP) =
      ((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) := by
    simpa only [T.rng_full hP] using T.rng_head hP (Nat.zero_le T.k) le_rfl
  exact T.contradict_of_perm2 hP
    (isChain_cons_of_head (T.valid_ne_nil hP) ((T.hr₂_adj _).mpr (hPh.symm ▸ hx)) hP.2.1) (List.Perm.refl _)

private lemma lastk_not_X₂ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P) :
    (((splitByX T.X₁ P)[T.k]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂ := by
  have hrev := T.reverse_valid hP
  have hsp := (T.splitByX_rev hP).1
  have hTs := T.Ts_len hP
  have h0 : (splitByX T.X₁ P.reverse)[0]'(by rw [T.Ts_len hrev]; omega) =
      ((splitByX T.X₁ P)[T.k]'(by rw [hTs]; omega)).reverse := by
    simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2
  have h := T.head0_not_X₂ hrev
  simpa only [h0, List.head_reverse] using h

/-- **Fact 1b**: At most ONE tail `b_j` (`0 ≤ j ≤ k`) lies in `X₂`. -/
private lemma X₂_inter_tails_unique (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {j₁ j₂ : ℕ} (h1 : j₁ < j₂) (h2 : j₂ ≤ T.k)
    (hb1 : (((splitByX T.X₁ P)[j₁]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hb2 : (((splitByX T.X₁ P)[j₂]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    False := by
  have hj2k : j₂ < T.k := by
    by_contra hge
    have heq : j₂ = T.k := by omega
    subst heq; exact T.lastk_not_X₂ hP hb2
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hxs : xs.length = T.k := T.xs_len hP
  have hPsp1 : P = T.rng P 0 j₁ ++ (xs[j₁]'(by omega)) :: T.rng P (j₁ + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le _) (by omega) le_rfl)
  have hPsp2 : T.rng P (j₁ + 1) T.k = T.rng P (j₁ + 1) j₂ ++ (xs[j₂]'(by omega)) :: T.rng P (j₂ + 1) T.k :=
    T.rng_split hP (by omega) hj2k le_rfl
  let L := T.rng P 0 j₁
  let M := T.rng P (j₁ + 1) j₂
  let R := T.rng P (j₂ + 1) T.k
  have hLne := T.rng_ne hP (Nat.zero_le j₁) (by omega)
  have hMne := T.rng_ne hP (by omega : j₁ + 1 ≤ j₂) h2
  have hRne := T.rng_ne hP (by omega : j₂ + 1 ≤ T.k) le_rfl
  let Q := L ++ T.r₂ :: M.reverse ++ (xs[j₁]'(by omega)) :: T.r₁ :: (xs[j₂]'(by omega)) :: R
  have hQch : Q.IsChain T.G.Adj := by
    have hLM : (L ++ T.r₂ :: M.reverse).IsChain T.G.Adj :=
      m_chain_app_cons (T.rng_chain hP (Nat.zero_le _) (by omega))
        (isChain_reverse_of (T.rng_chain hP (by omega) h2)) hLne (List.reverse_ne_nil_iff.mpr hMne)
        (by rw [T.rng_last hP (Nat.zero_le _) (by omega)]; exact ((T.hr₂_adj _).mpr hb1).symm)
        (by rw [List.head_reverse, T.rng_last hP (by omega) h2]; exact (T.hr₂_adj _).mpr hb2)
    have htail : (T.r₁ :: (xs[j₂]'(by omega)) :: R).IsChain T.G.Adj :=
      List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _)),
        isChain_cons_of_head hRne (by rw [T.rng_head hP (by omega) le_rfl]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2)
          (T.rng_chain hP (by omega) le_rfl)⟩
    exact m_chain_app_cons hLM htail (List.append_ne_nil_of_left_ne_nil hLne _) (List.cons_ne_nil _ _)
      (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons (List.reverse_ne_nil_iff.mpr hMne), List.getLast_reverse, T.rng_head hP (by omega) h2]
          exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
      (by rw [List.head_cons]; exact ((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm)
  have hperm : Q.Perm (T.r₁ :: T.r₂ :: P) := by
    rw [hPsp1, hPsp2]
    calc L ++ T.r₂ :: M.reverse ++ (xs[j₁]'(by omega)) :: T.r₁ :: (xs[j₂]'(by omega)) :: R
        = L ++ (T.r₂ :: (M.reverse ++ (xs[j₁]'(by omega)) :: T.r₁ :: (xs[j₂]'(by omega)) :: R)) := by
            simp [List.append_assoc]
      _ ~ T.r₂ :: (L ++ (M.reverse ++ (xs[j₁]'(by omega)) :: T.r₁ :: (xs[j₂]'(by omega)) :: R)) := List.perm_middle
      _ ~ T.r₂ :: (L ++ ((xs[j₁]'(by omega)) :: T.r₁ :: (xs[j₂]'(by omega)) :: R ++ M.reverse)) :=
          List.Perm.cons T.r₂ (List.Perm.append_left L List.perm_append_comm)
      _ ~ T.r₂ :: (L ++ (T.r₁ :: (xs[j₁]'(by omega)) :: ((xs[j₂]'(by omega)) :: R ++ M.reverse))) :=
          List.Perm.cons T.r₂ (List.Perm.append_left L
            (by simpa [List.cons_append] using List.Perm.swap T.r₁ (xs[j₁]'(by omega)) _))
      _ ~ T.r₂ :: (T.r₁ :: (L ++ (xs[j₁]'(by omega)) :: ((xs[j₂]'(by omega)) :: R ++ M.reverse))) :=
          List.Perm.cons T.r₂ List.perm_middle
      _ ~ T.r₁ :: T.r₂ :: (L ++ (xs[j₁]'(by omega)) :: ((xs[j₂]'(by omega)) :: R ++ M.reverse)) :=
          List.Perm.swap T.r₁ T.r₂ _
      _ ~ T.r₁ :: T.r₂ :: (L ++ (xs[j₁]'(by omega)) :: (M.reverse ++ (xs[j₂]'(by omega)) :: R)) :=
          List.Perm.cons T.r₁ (List.Perm.cons T.r₂ (List.Perm.append_left L (List.Perm.cons _ List.perm_append_comm)))
      _ ~ T.r₁ :: T.r₂ :: (L ++ (xs[j₁]'(by omega)) :: (M ++ (xs[j₂]'(by omega)) :: R)) :=
          List.Perm.cons T.r₁ (List.Perm.cons T.r₂ (List.Perm.append_left L
            (List.Perm.cons _ (List.Perm.append_right _ (List.reverse_perm M)))))
  exact T.contradict_of_perm12 hP hQch hperm

/-- **Fact 1c**: At most ONE head `a_i` (`0 ≤ i ≤ k`) lies in `X₂`. -/
private lemma X₂_inter_heads_unique (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i₁ i₂ : ℕ} (h1 : i₁ < i₂) (h2 : i₂ ≤ T.k)
    (ha1 : (((splitByX T.X₁ P)[i₁]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (ha2 : (((splitByX T.X₁ P)[i₂]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    False := by
  have hrev := T.reverse_valid hP
  have hsp := (T.splitByX_rev hP).1
  have hTs := T.Ts_len hP
  have hseg : ∀ r (hr : r ≤ T.k),
      (splitByX T.X₁ P.reverse)[T.k - r]'(by rw [T.Ts_len hrev]; omega) =
        ((splitByX T.X₁ P)[r]'(by rw [hTs]; omega)).reverse := fun r hr => by
    simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2; omega
  refine T.X₂_inter_tails_unique hrev (j₁ := T.k - i₂) (j₂ := T.k - i₁) (by omega) (by omega) ?_ ?_
  · simpa only [hseg i₂ h2, List.getLast_reverse] using ha2
  · simpa only [hseg i₁ (by omega), List.getLast_reverse] using ha1

/-- **Core Front Helper**: If EVERY tail `b_0, ..., b_k` avoids `X₂`, then:
(1) `T_0` is a clique in `G`;
(2) `∀ u ∈ T_0, u ∉ X₂`;
(3) `∀ u ∈ T_0 \ {b_0}, ∀ w, G.Adj u w → w ∈ T_0 ∨ w ∈ X₁`. -/
private lemma front_clique_and_iso_of_X₂_disj_tails (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjB : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂) :
    let T0 := (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)
    let b0 := T0.getLast (T.Ts_ne hP _ (List.getElem_mem _))
    (∀ u ∈ T0, ∀ v ∈ T0, u ≠ v → T.G.Adj u v) ∧
    (∀ u ∈ T0, u ∉ T.X₂) ∧
    (∀ u ∈ T0, u ≠ b0 → ∀ w, T.G.Adj u w → w ∈ T0 ∨ w ∈ T.X₁) := by
  intro T0 b0
  have hTs_len : (splitByX T.X₁ P).length = T.k + 1 := T.Ts_len hP
  have h0 : 0 < (splitByX T.X₁ P).length := by omega
  have hT0ne : T0 ≠ [] := T.Ts_ne hP _ (List.getElem_mem h0)
  have hT0nd : T0.Nodup := T.Ts_nodup hP h0
  have hT0ch : T0.IsChain T.G.Adj := T.Ts_chain hP h0
  have ⟨hr₁I, _, hcardI, hindI⟩ := T.I_R_spec hP
  have hr₂_notI : T.r₂ ∉ T.I_R hP := by
    intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
    · exact T.hr_ne h1.symm
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      exact T.Ts_not_r₂ hP (List.getElem_mem i.2) (List.getLast_mem _) hi
  have hI_disjX₂ : Disjoint (T.I_R hP) T.X₂ := by
    refine Finset.disjoint_insert_left.mpr ⟨T.r₁_not_X₂, Finset.disjoint_left.mpr fun u hu => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hdisjB i.1 (by omega)
  have hpart12 : (∀ u ∈ T0, ∀ v ∈ T0, u ≠ v → T.G.Adj u v) ∧ (∀ u ∈ T0, u ∉ T.X₂) := by
    by_cases hlen2 : 2 ≤ T0.length
    · let a0 := T0.head hT0ne
      have ha0_ne_b0 : a0 ≠ b0 := ak3_head_ne_getLast hT0ne hT0nd hlen2
      have ha0_notX₂ : a0 ∉ T.X₂ := T.head0_not_X₂ hP
      have hnot_mem_er : ∀ z ∈ T0, z ≠ b0 → z ∉ (T.I_R hP).erase b0 := by
        intro z hz hzne hm
        have ⟨_, hzI⟩ := Finset.mem_erase.mp hm
        rcases Finset.mem_insert.mp hzI with h1 | hz'
        · exact T.Ts_not_r₁ hP (List.getElem_mem h0) hz h1
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
          by_cases hi0 : i.1 = 0
          · exact hzne (hi.symm.trans (by congr 1; simp [T0, hi0]))
          · exact T.Ts_pair_disj hP h0 i.2 (Ne.symm hi0) hz (hi ▸ List.getLast_mem _)
      have ha0_notI : a0 ∉ T.I_R hP := fun hm =>
        hnot_mem_er a0 (List.head_mem hT0ne) ha0_ne_b0 (Finset.mem_erase.mpr ⟨ha0_ne_b0, hm⟩)
      have hchord : T.G.Adj a0 b0 := by
        by_contra hn
        have hJind : T.G.IsIndepSet ((insert a0 (T.I_R hP) : Finset β) : Set β) := by
          intro u hu v hv huv hadj
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact huv rfl
          · rcases Finset.mem_insert.mp hv' with rfl | hv''
            · exact T.Ts_not_X₁ (List.getElem_mem h0) (List.head_mem hT0ne) ((T.hr₁_adj _).mp hadj.symm)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv''
              by_cases hi0 : i.1 = 0
              · apply hn; convert hadj using 1; simp [b0, T0, hi0]
              · exact T.not_adj_head0_last_pos hP (by omega) (by omega) hadj
          · rcases Finset.mem_insert.mp hu' with rfl | hu''
            · exact T.Ts_not_X₁ (List.getElem_mem h0) (List.head_mem hT0ne) ((T.hr₁_adj _).mp hadj)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu''
              by_cases hi0 : i.1 = 0
              · apply hn; convert hadj.symm using 1; simp [b0, T0, hi0]
              · exact T.not_adj_head0_last_pos hP (by omega) (by omega) hadj.symm
          · exact hindI hu' hv' huv hadj
        have hle := T.indep_card_le_of_disj_X₂
          (fun h => (Finset.mem_insert.mp h).elim (T.Ts_not_r₂ hP (List.getElem_mem h0) (List.head_mem hT0ne) ∘ Eq.symm) hr₂_notI)
          (Finset.disjoint_insert_left.mpr ⟨ha0_notX₂, hI_disjX₂⟩) hJind
        rw [Finset.card_insert_of_notMem ha0_notI, hcardI] at hle; omega
      have hnot_adj_er : ∀ z ∈ T0, z ≠ b0 → ∀ w ∈ (T.I_R hP).erase b0, ¬ T.G.Adj z w := by
        intro z hz hzne w hw
        have ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwI with rfl | hw'
        · exact fun hadj => T.Ts_not_X₁ (List.getElem_mem h0) hz ((T.hr₁_adj _).mp hadj.symm)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
          have hi0 : i.1 ≠ 0 := fun h => hwb0 (by simp only [b0, T0, h])
          exact T.front_nonlast_not_adj_last_pos hP hchord hz hzne (by omega) (by omega)
      have hb0I : b0 ∈ T.I_R hP := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩)
      -- Every `u` in `InA(T0)` avoids `X₂`, so `InA(T0)` is a clique!
      have hInA_notX₂ : ∀ u : β,
          (∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain T.G.Adj ∧
            (∀ x, x ∈ H ↔ x ∈ T0) ∧ H.head hHne = u ∧ H.getLast hHne = b0) → u ∉ T.X₂ := by
        rintro u ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
        have ⟨hPu, hTsu, _⟩ := T.replace_front hP hHne hHnd hHch hHmem hHl
        have h0u : (splitByX T.X₁ (interleave (H :: (splitByX T.X₁ P).tail) (P.filter (fun v => decide (v ∈ T.X₁)))))[0]'(by
            rw [T.Ts_len hPu]; omega) = H := by simp [hTsu]
        have h := T.head0_not_X₂ hPu
        simpa only [h0u, hHh] using h
      have hInA_clq : ∀ u v : β, u ≠ v →
          (∃ (Hu : List β) (hHune : Hu ≠ []), Hu.Nodup ∧ Hu.IsChain T.G.Adj ∧
            (∀ x, x ∈ Hu ↔ x ∈ T0) ∧ Hu.head hHune = u ∧ Hu.getLast hHune = b0) →
          (∃ (Hv : List β) (hHvne : Hv ≠ []), Hv.Nodup ∧ Hv.IsChain T.G.Adj ∧
            (∀ x, x ∈ Hv ↔ x ∈ T0) ∧ Hv.head hHvne = v ∧ Hv.getLast hHvne = b0) →
          T.G.Adj u v := by
        intro u v huv hAu hAv
        by_contra hn
        obtain ⟨Hu, hHune, hHund, _, hHumem, hHuh, hHul⟩ := hAu
        obtain ⟨Hv, hHvne, hHvnd, _, hHvmem, hHvh, hHvl⟩ := hAv
        have huT : u ∈ T0 := (hHumem u).mp (hHuh ▸ List.head_mem hHune)
        have hvT : v ∈ T0 := (hHvmem v).mp (hHvh ▸ List.head_mem hHvne)
        have hulen : Hu.length = T0.length := by
          have h1 := List.toFinset_card_of_nodup hHund; have h2 := List.toFinset_card_of_nodup hT0nd
          have heq : Hu.toFinset = T0.toFinset := by ext x; simp [hHumem]
          rw [heq] at h1; omega
        have hvlen : Hv.length = T0.length := by
          have h1 := List.toFinset_card_of_nodup hHvnd; have h2 := List.toFinset_card_of_nodup hT0nd
          have heq : Hv.toFinset = T0.toFinset := by ext x; simp [hHvmem]
          rw [heq] at h1; omega
        have hub : u ≠ b0 := fun h => ak3_head_ne_getLast hHune hHund (by omega) (hHuh.trans (h.trans hHul.symm))
        have hvb : v ≠ b0 := fun h => ak3_head_ne_getLast hHvne hHvnd (by omega) (hHvh.trans (h.trans hHvl.symm))
        have huX₂ : u ∉ T.X₂ := hInA_notX₂ u ⟨Hu, hHune, hHund, ‹_›, hHumem, hHuh, hHul⟩
        have hvX₂ : v ∉ T.X₂ := hInA_notX₂ v ⟨Hv, hHvne, hHvnd, ‹_›, hHvmem, hHvh, hHvl⟩
        let Base := (T.I_R hP).erase b0
        have hcardB : Base.card = T.k + 1 := by rw [Finset.card_erase_of_mem hb0I, hcardI]; omega
        have hJind : T.G.IsIndepSet ((insert u (insert v Base) : Finset β) : Set β) := by
          intro x hx y hy hxy hadj
          simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with hxu | hxv | hxB <;> rcases hy with hyu | hyv | hyB
          · exact hxy (hxu.trans hyu.symm)
          · exact hn (hxu ▸ hyv ▸ hadj)
          · exact hnot_adj_er u huT hub y hyB (hxu ▸ hadj)
          · exact hn (hxv ▸ hyu ▸ hadj.symm)
          · exact hxy (hxv.trans hyv.symm)
          · exact hnot_adj_er v hvT hvb y hyB (hxv ▸ hadj)
          · exact hnot_adj_er u huT hub x hxB (hyu ▸ hadj.symm)
          · exact hnot_adj_er v hvT hvb x hxB (hyv ▸ hadj.symm)
          · exact hindI (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hxy hadj
        have hle := T.indep_card_le_of_disj_X₂
          (fun hm => by
            simp only [Finset.mem_insert] at hm
            rcases hm with h1 | h2 | h3
            · exact T.Ts_not_r₂ hP (List.getElem_mem h0) huT h1.symm
            · exact T.Ts_not_r₂ hP (List.getElem_mem h0) hvT h2.symm
            · exact hr₂_notI (Finset.mem_of_mem_erase h3))
          (Finset.disjoint_insert_left.mpr ⟨huX₂, Finset.disjoint_insert_left.mpr ⟨hvX₂,
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hI_disjX₂⟩⟩) hJind
        rw [Finset.card_insert_of_notMem (by simp [huv, hnot_mem_er u huT hub]),
          Finset.card_insert_of_notMem (hnot_mem_er v hvT hvb), hcardB] at hle; omega
      have hallA := m_ham_cycle_tail_clique hT0ne hT0nd hT0ch hchord hInA_clq
      have hnotX₂_all : ∀ u ∈ T0, u ∉ T.X₂ := fun u hu => by
        by_cases hub : u = b0
        · subst hub; exact hdisjB 0 (Nat.zero_le _)
        · exact hInA_notX₂ u (hallA u hu hub)
      have hadj_b0 : ∀ u ∈ T0, u ≠ b0 → T.G.Adj u b0 := by
        intro u hu hub; by_contra hn
        have hu_notI : u ∉ T.I_R hP := fun hm => hnot_mem_er u hu hub (Finset.mem_erase.mpr ⟨hub, hm⟩)
        have hJind : T.G.IsIndepSet ((insert u (T.I_R hP) : Finset β) : Set β) := by
          intro x hx y hy hxy hadj
          rcases Finset.mem_insert.mp hx with hxu | hx' <;> rcases Finset.mem_insert.mp hy with hyu | hy'
          · exact hxy (hxu.trans hyu.symm)
          · by_cases hyb : y = b0
            · exact hn (hxu ▸ hyb ▸ hadj)
            · exact hnot_adj_er u hu hub y (Finset.mem_erase.mpr ⟨hyb, hy'⟩) (hxu ▸ hadj)
          · by_cases hxb : x = b0
            · exact hn (hyu ▸ hxb ▸ hadj.symm)
            · exact hnot_adj_er u hu hub x (Finset.mem_erase.mpr ⟨hxb, hx'⟩) (hyu ▸ hadj.symm)
          · exact hindI hx' hy' hxy hadj
        have hle := T.indep_card_le_of_disj_X₂
          (fun h => (Finset.mem_insert.mp h).elim (T.Ts_not_r₂ hP (List.getElem_mem h0) hu ∘ Eq.symm) hr₂_notI)
          (Finset.disjoint_insert_left.mpr ⟨hnotX₂_all u hu, hI_disjX₂⟩) hJind
        rw [Finset.card_insert_of_notMem hu_notI, hcardI] at hle; omega
      refine ⟨fun u hu v hv huv => ?_, hnotX₂_all⟩
      by_cases hub : u = b0
      · rw [hub]; exact (hadj_b0 v hv (hub ▸ huv.symm)).symm
      · by_cases hvb : v = b0
        · rw [hvb]; exact hadj_b0 u hu (hvb ▸ huv)
        · exact hInA_clq u v huv (hallA u hu hub) (hallA v hv hvb)
    · -- Length 1: trivially a clique and `b0 ∉ X₂`.
      have hlen1 : T0.length = 1 := by have := List.length_pos_of_ne_nil hT0ne; omega
      have hmem_eq : ∀ u ∈ T0, u = b0 := by
        cases h : T0 with
        | nil => exact (hT0ne h).elim
        | cons x t =>
          cases t with
          | nil => intro u hu; simp [b0, h] at hu ⊢; exact hu
          | cons _ _ => rw [h] at hlen1; simp at hlen1
      exact ⟨fun u hu v hv huv => (huv ((hmem_eq u hu).trans (hmem_eq v hv).symm)).elim,
        fun u hu => (hmem_eq u hu).symm ▸ hdisjB 0 (Nat.zero_le _)⟩
  refine ⟨hpart12.1, hpart12.2, ?_⟩
  -- Part (3): `front_interior_isolated`!
  intro u hu hub w huw
  by_contra hnot
  push Not at hnot
  obtain ⟨hwT0, hwX₁⟩ := hnot
  obtain ⟨P1, H0, hH0ne, hP1, hTs1, _, hH0mem, hH0h, hH0l⟩ :=
    T.reorder_front_clique hP hpart12.1 hu hub
  have hTs1_len : (splitByX T.X₁ P1).length = T.k + 1 := T.Ts_len hP1
  have h0_1 : (splitByX T.X₁ P1)[0]'(by omega) = H0 := by simp [hTs1]
  have hu_head1 : ((splitByX T.X₁ P1)[0]'(by omega)).head (T.Ts_ne hP1 _ (List.getElem_mem _)) = u := by
    simp only [h0_1, hH0h]
  have hseg1_gt : ∀ r (hr1 : 1 ≤ r) (hr : r ≤ T.k),
      (splitByX T.X₁ P1)[r]'(by omega) = (splitByX T.X₁ P)[r]'(by omega) := by
    intro r hr1 hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [hTs1, List.getElem_cons_succ, List.getElem_tail]
  have hdisjB1 : ∀ r (hr : r ≤ T.k),
      (((splitByX T.X₁ P1)[r]'(by omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _))) ∉ T.X₂ := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp only [h0_1, hH0l]; exact hdisjB 0 (Nat.zero_le _)
    · simp only [hseg1_gt r (by omega) hr]; exact hdisjB r hr
  by_cases hwP1 : w ∈ P1
  · have hP1eq : P1 = interleave (splitByX T.X₁ P1) (P1.filter (fun v => decide (v ∈ T.X₁))) :=
      (interleave_splitByX T.X₁ P1).symm
    rcases (mem_interleave (splitByX_length T.X₁ P1) w).mp (hP1eq ▸ hwP1) with ⟨S, hS, hwS⟩ | hwxs
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hS
      by_cases hr0 : r = 0
      · subst hr0; exact hwT0 ((hH0mem w).mp (h0_1 ▸ hwS))
      · by_cases hwh : w = ((splitByX T.X₁ P1)[r]'hr).head (T.Ts_ne hP1 _ (List.getElem_mem hr))
        · exact T.heads_nonadj hP1 (i := 0) (j := r) (by omega) (by omega) (by rw [hu_head1, ← hwh]; exact huw)
        · by_cases hwl : w = ((splitByX T.X₁ P1)[r]'hr).getLast (T.Ts_ne hP1 _ (List.getElem_mem hr))
          · exact T.not_adj_head0_last_pos hP1 (j := r) (by omega) (by omega) (by rw [hu_head1, ← hwl]; exact huw)
          · obtain ⟨Lr, Rr, hLrne, hRrne, hTreq, _, _, _, _, _, _⟩ :=
              m_list_split_int (T.Ts_ne hP1 _ (List.getElem_mem hr)) (T.Ts_nodup hP1 hr)
                (T.Ts_chain hP1 hr) hwS hwh hwl
            let Ts1 := splitByX T.X₁ P1
            let xs1 := P1.filter (fun v => decide (v ∈ T.X₁))
            have hTs1' : Ts1.length = T.k + 1 := hTs1_len
            let TsW := Lr.reverse :: (((Ts1.drop 1).take (r - 1)).reverse.map List.reverse ++
              ((Ts1[0]'(by omega)).reverse ++ w :: Rr) :: Ts1.drop (r + 1))
            let xsW := (xs1.take r).reverse ++ xs1.drop r
            let Pw := interleave TsW xsW
            have hresW : T.IsValid Pw ∧ splitByX T.X₁ Pw = TsW ∧ Pw.filter (fun v => decide (v ∈ T.X₁)) = xsW :=
              T.rewire_head0_int hP1 (by omega) (by omega) hLrne hRrne hTreq (by rw [hu_head1]; exact huw)
            obtain ⟨hPw, hTsw, _⟩ := hresW
            have hTsw_len : (splitByX T.X₁ Pw).length = T.k + 1 := T.Ts_len hPw
            let ur := Lr.getLast hLrne
            have h0w : (splitByX T.X₁ Pw)[0]'(by omega) = Lr.reverse := by simp [hTsw, TsW]
            have hur_head : ((splitByX T.X₁ Pw)[0]'(by omega)).head (T.Ts_ne hPw _ (List.getElem_mem _)) = ur := by
              simp only [h0w, List.head_reverse]; rfl
            have hur_notX₂ : ur ∉ T.X₂ := by
              have h := T.head0_not_X₂ hPw; rwa [hur_head] at h
            have hur_Tr : ur ∈ (splitByX T.X₁ P1)[r]'hr := hTreq ▸ List.mem_append_left _ (List.getLast_mem hLrne)
            have hur_ne_br : ur ≠ ((splitByX T.X₁ P1)[r]'hr).getLast (T.Ts_ne hP1 _ (List.getElem_mem hr)) := by
              intro h
              have hbr : ((splitByX T.X₁ P1)[r]'hr).getLast (T.Ts_ne hP1 _ (List.getElem_mem hr)) ∈ Rr := by
                have heq : ((splitByX T.X₁ P1)[r]'hr).getLast (T.Ts_ne hP1 _ (List.getElem_mem hr)) = Rr.getLast hRrne := by
                  simp only [hTreq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRrne]
                rw [heq]; exact List.getLast_mem hRrne
              have hnd := List.nodup_append.mp (hTreq ▸ T.Ts_nodup hP1 hr)
              exact hnd.2.2 ur (List.getLast_mem hLrne) ur (List.mem_cons_of_mem _ (h ▸ hbr)) rfl
            have ⟨_, _, hcardI1, hindI1⟩ := T.I_R_spec hP1
            have hr₂_notI1 : T.r₂ ∉ T.I_R hP1 := by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact T.hr_ne h1.symm
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
                exact T.Ts_not_r₂ hP1 (List.getElem_mem i.2) (List.getLast_mem _) hi
            have hI1_disjX₂ : Disjoint (T.I_R hP1) T.X₂ := by
              refine Finset.disjoint_insert_left.mpr ⟨T.r₁_not_X₂, Finset.disjoint_left.mpr fun x hx => ?_⟩
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact hdisjB1 i.1 (by omega)
            have hur_notI1 : ur ∉ T.I_R hP1 := by
              intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
              · exact T.Ts_not_r₁ hP1 (List.getElem_mem hr) hur_Tr h1
              · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
                by_cases hir : i.1 = r
                · exact hur_ne_br (hi.symm.trans (by simp only [hir]))
                · exact T.Ts_pair_disj hP1 hr i.2 (Ne.symm hir) hur_Tr (hi ▸ List.getLast_mem _)
            have hmid_len : ((Ts1.drop 1).take (r - 1)).length = r - 1 := by simp [hTs1']; omega
            have hseg_r : (splitByX T.X₁ Pw)[r]'(by omega) = (Ts1[0]'(by omega)).reverse ++ w :: Rr := by
              have h1 : (splitByX T.X₁ Pw)[r]'(by omega) = TsW[(r - 1) + 1]'(by simp [TsW, hTs1']; omega) := by
                simp only [hTsw]; congr 1; omega
              rw [h1, List.getElem_cons_succ, List.getElem_append_right (by simp)]
              have hidx : r - 1 - (((Ts1.drop 1).take (r - 1)).reverse.map List.reverse).length = 0 := by
                simp [hTs1']; omega
              simp only [hidx, List.getElem_cons_zero]
            have hur_not_adj_b : ∀ s (hs : s ≤ T.k),
                ¬ T.G.Adj ur (((splitByX T.X₁ P1)[s]'(by omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _))) := by
              intro s hs
              by_cases hsr : s < r
              · have hno := T.heads_nonadj hPw (i := 0) (j := r - s) (by omega) (by omega)
                rw [hur_head] at hno
                by_cases hs0 : s = 0
                · subst hs0
                  have hhd : ((splitByX T.X₁ Pw)[r]'(by omega)).head (T.Ts_ne hPw _ (List.getElem_mem _)) =
                      (Ts1[0]'(by omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _)) := by
                    simp only [hseg_r]
                    rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr (T.Ts_ne hP1 _ (List.getElem_mem _))),
                      List.head_reverse]
                  simpa only [Nat.sub_zero, hhd] using hno
                · have hseg : (splitByX T.X₁ Pw)[r - s]'(by omega) = (Ts1[s]'(by omega)).reverse := by
                    have h1 : (splitByX T.X₁ Pw)[r - s]'(by omega) =
                        TsW[(r - s - 1) + 1]'(by simp [TsW, hTs1']; omega) := by
                      simp only [hTsw]; congr 1; omega
                    rw [h1, List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
                    simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, List.getElem_drop, hmid_len]
                    congr 2; omega
                  have hhd : ((splitByX T.X₁ Pw)[r - s]'(by omega)).head (T.Ts_ne hPw _ (List.getElem_mem _)) =
                      (Ts1[s]'(by omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _)) := by
                    simp only [hseg, List.head_reverse]
                  rwa [hhd] at hno
              · have hno := T.not_adj_head0_last_pos hPw (j := s) (by omega) hs
                rw [hur_head] at hno
                by_cases hseq : s = r
                · have htl : ((splitByX T.X₁ Pw)[s]'(by omega)).getLast (T.Ts_ne hPw _ (List.getElem_mem _)) =
                      (Ts1[s]'(by omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _)) := by
                    have h1 : (splitByX T.X₁ Pw)[s]'(by omega) = (Ts1[0]'(by omega)).reverse ++ w :: Rr := by
                      rw [show (splitByX T.X₁ Pw)[s]'(by omega) = (splitByX T.X₁ Pw)[r]'(by omega) by congr 1]
                      exact hseg_r
                    have h2 : Ts1[s]'(by omega) = Lr ++ w :: Rr := by
                      rw [show Ts1[s]'(by omega) = Ts1[r]'(by omega) by congr 1]; exact hTreq
                    simp only [h1, h2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRrne]
                  rwa [htl] at hno
                · have hseg : (splitByX T.X₁ Pw)[s]'(by omega) = Ts1[s]'(by omega) := by
                    have h1 : (splitByX T.X₁ Pw)[s]'(by omega) =
                        TsW[(s - 1) + 1]'(by simp [TsW, hTs1']; omega) := by
                      simp only [hTsw]; congr 1; omega
                    rw [h1, List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
                    let tailW := ((Ts1[0]'(by omega)).reverse ++ w :: Rr) :: Ts1.drop (r + 1)
                    have h2 : tailW[s - 1 - (((Ts1.drop 1).take (r - 1)).reverse.map List.reverse).length]'(by simp [tailW, hTs1']; omega) =
                        tailW[(s - r - 1) + 1]'(by simp [tailW, hTs1']; omega) := by
                      congr 1; simp; omega
                    change tailW[s - 1 - (((Ts1.drop 1).take (r - 1)).reverse.map List.reverse).length]'(by simp [tailW, hTs1']; omega) = _
                    rw [h2]; dsimp only [tailW]; rw [List.getElem_cons_succ, List.getElem_drop]
                    congr 1; omega
                  simpa only [hseg] using hno
            have hJind : T.G.IsIndepSet ((insert ur (T.I_R hP1) : Finset β) : Set β) := by
              intro x hx y hy hxy hadj
              rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hxy rfl
              · rcases Finset.mem_insert.mp hy' with rfl | hy''
                · exact T.Ts_not_X₁ (List.getElem_mem hr) hur_Tr ((T.hr₁_adj _).mp hadj.symm)
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy''
                  exact hur_not_adj_b i.1 (by omega) hadj
              · rcases Finset.mem_insert.mp hx' with rfl | hx''
                · exact T.Ts_not_X₁ (List.getElem_mem hr) hur_Tr ((T.hr₁_adj _).mp hadj)
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx''
                  exact hur_not_adj_b i.1 (by omega) hadj.symm
              · exact hindI1 hx' hy' hxy hadj
            have hle := T.indep_card_le_of_disj_X₂
              (fun h => (Finset.mem_insert.mp h).elim (T.Ts_not_r₂ hP1 (List.getElem_mem hr) hur_Tr ∘ Eq.symm) hr₂_notI1)
              (Finset.disjoint_insert_left.mpr ⟨hur_notX₂, hI1_disjX₂⟩) hJind
            rw [Finset.card_insert_of_notMem hur_notI1, hcardI1] at hle; omega
    · exact hwX₁ ((T.xs_mem hP1 w).mp hwxs)
  · exact T.not_adj_head0_ext hP1 hwP1 (by rw [hu_head1]; exact huw)

/-- **Front Rotation Helper**: If every tail of `P` avoids `X₂`, then for any `1 ≤ q < k`, there is a
valid path `P_rot` whose front segment is `Ts[q].reverse` and whose tails all lie in
`{a_1, ..., a_q} ∪ T_0 ∪ {b_{q+1}, ..., b_k}`. -/
private lemma front_rotate_of_X₂_disj_tails (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjB : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    {q : ℕ} (hq1 : 1 ≤ q) (hqk : q < T.k) :
    let Ts := splitByX T.X₁ P
    ∃ P_rot : List β, ∃ hProt : T.IsValid P_rot,
      (splitByX T.X₁ P_rot)[0]'(by rw [T.Ts_len hProt]; omega) = (Ts[q]'(by rw [T.Ts_len hP]; omega)).reverse ∧
      ∀ (r : ℕ) (hr : r ≤ T.k),
        let b' := ((splitByX T.X₁ P_rot)[r]'(by rw [T.Ts_len hProt]; omega)).getLast (T.Ts_ne hProt _ (List.getElem_mem _))
        b' ∈ Ts[0]'(by rw [T.Ts_len hP]; omega) ∨
        (∃ (s : ℕ) (_hs1 : 1 ≤ s) (_hsq : s ≤ q),
          b' = (Ts[s]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∨
        (∃ (s : ℕ) (_hsq : q < s) (hsk : s ≤ T.k),
          b' = (Ts[s]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) := by
  intro Ts
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hTs_len : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs_len : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  have ⟨hclq, hT0_notX₂, hiso⟩ := T.front_clique_and_iso_of_X₂_disj_tails hP hdisjB
  -- Helper: given `P'` agreeing with `P` on `Ts[1..k]` and `xs`, with `Ts'(0)` same set as `Ts[0]`
  -- and `Ts'(0).head ~ xs[q]`, `rotate_at_x P' q` gives the desired `P_rot`!
  have hdo_rot : ∀ (P' : List β) (hP' : T.IsValid P'),
      (∀ u, u ∈ (splitByX T.X₁ P')[0]'(by rw [T.Ts_len hP']; omega) ↔ u ∈ Ts[0]'(by omega)) →
      (∀ r (hr1 : 1 ≤ r) (hr : r ≤ T.k), (splitByX T.X₁ P')[r]'(by rw [T.Ts_len hP']; omega) = Ts[r]'(by omega)) →
      P'.filter (fun u => decide (u ∈ T.X₁)) = xs →
      T.G.Adj (((splitByX T.X₁ P')[0]'(by rw [T.Ts_len hP']; omega)).head (T.Ts_ne hP' _ (List.getElem_mem _)))
        (xs[q]'(by omega)) →
      ∃ P_rot : List β, ∃ hProt : T.IsValid P_rot,
        (splitByX T.X₁ P_rot)[0]'(by rw [T.Ts_len hProt]; omega) = (Ts[q]'(by omega)).reverse ∧
        ∀ (r : ℕ) (hr : r ≤ T.k),
          let b' := ((splitByX T.X₁ P_rot)[r]'(by rw [T.Ts_len hProt]; omega)).getLast (T.Ts_ne hProt _ (List.getElem_mem _))
          b' ∈ Ts[0]'(by omega) ∨
          (∃ (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
            b' = (Ts[s]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∨
          (∃ (s : ℕ) (hsq : q < s) (hsk : s ≤ T.k),
            b' = (Ts[s]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) := by
    intro P' hP' h0mem hgt hxs' hadj
    let Ts' := splitByX T.X₁ P'
    let xs' := P'.filter (fun u => decide (u ∈ T.X₁))
    have hTs' : Ts'.length = T.k + 1 := T.Ts_len hP'
    let TsR := (Ts'.take (q + 1)).reverse.map List.reverse ++ Ts'.drop (q + 1)
    let xsR := (xs'.take q).reverse ++ (xs'[q]'(by rw [T.xs_len hP']; omega)) :: xs'.drop (q + 1)
    let Prot := interleave TsR xsR
    have hresR : T.IsValid Prot ∧ splitByX T.X₁ Prot = TsR ∧ Prot.filter (fun u => decide (u ∈ T.X₁)) = xsR :=
      T.rotate_at_x hP' hq1 hqk (by simp only [hxs']; exact hadj)
    obtain ⟨hProt, hsp_rot, _⟩ := hresR
    have htake_len : (Ts'.take (q + 1)).length = q + 1 := by simp [hTs']; omega
    refine ⟨Prot, hProt, ?_, fun r hr => ?_⟩
    · have h1 : (splitByX T.X₁ Prot)[0]'(by rw [T.Ts_len hProt]; omega) =
          TsR[0]'(by simp [TsR, hTs']) := by simp only [hsp_rot]
      rw [h1]; dsimp only [TsR]
      rw [List.getElem_append_left (by simp [hTs'])]
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, htake_len]
      have hidx : q + 1 - 1 - 0 = q := by omega
      simp only [hidx]; exact congrArg List.reverse (hgt q hq1 (by omega))
    · by_cases hrq : r < q
      · right; left
        refine ⟨q - r, by omega, by omega, ?_⟩
        have hseg : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) = (Ts[q - r]'(by omega)).reverse := by
          have h1 : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) =
              TsR[r]'(by simp [TsR, hTs']; omega) := by simp only [hsp_rot]
          rw [h1]; dsimp only [TsR]
          rw [List.getElem_append_left (by simp [hTs']; omega)]
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, htake_len]
          have hidx : q + 1 - 1 - r = q - r := by omega
          simp only [hidx]; exact congrArg List.reverse (hgt (q - r) (by omega) (by omega))
        simp only [hseg, List.getLast_reverse]
      · by_cases hreq : r = q
        · subst hreq; left
          have hseg : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) =
              (Ts'[0]'(by omega)).reverse := by
            have h1 : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) =
                TsR[r]'(by simp [TsR, hTs']; omega) := by simp only [hsp_rot]
            rw [h1]; dsimp only [TsR]
            rw [List.getElem_append_left (by simp [hTs']; omega)]
            simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, htake_len]
            have hidx : r + 1 - 1 - r = 0 := by omega
            simp only [hidx]
          have hr_lt : r < (splitByX T.X₁ Prot).length := by rw [T.Ts_len hProt]; omega
          have hm : (((splitByX T.X₁ Prot)[r]'hr_lt).getLast
              (T.Ts_ne hProt _ (List.getElem_mem hr_lt))) ∈ Ts'[0]'(by omega) := by
            have := List.getLast_mem (T.Ts_ne hProt _ (List.getElem_mem hr_lt))
            exact List.mem_reverse.mp (hseg ▸ this)
          exact (h0mem _).mp hm
        · right; right
          refine ⟨r, by omega, hr, ?_⟩
          have hseg : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) = Ts[r]'(by omega) := by
            have h1 : (splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega) =
                TsR[r]'(by simp [TsR, hTs']; omega) := by simp only [hsp_rot]
            rw [h1]; dsimp only [TsR]
            rw [List.getElem_append_right (by simp [hTs']; omega), List.getElem_drop]
            have hidx : q + 1 + (r - ((Ts'.take (q + 1)).reverse.map List.reverse).length) = r := by
              simp [hTs']; omega
            simp only [hidx]; exact hgt r (by omega) hr
          simp only [hseg]
  -- Now find a valid `P'` whose front head is adjacent to `xs[q]`!
  let T0 := Ts[0]'(by omega)
  let b0 := T0.getLast (T.Ts_ne hP _ (List.getElem_mem _))
  by_cases hlen1 : T0.length = 1
  · -- Singleton `T0 = [a0]`: isolated in `G - X₁`, hits all of `X₁` by `cut_ge_k`!
    let a0 := T0.head (T.Ts_ne hP _ (List.getElem_mem _))
    have ha0_adj : T.G.Adj a0 (xs[q]'(by omega)) := by
      by_contra hn
      have hge := T.cut_ge_k (A := {a0}) (S := T.X₁.erase (xs[q]'(by omega)))
        (Finset.singleton_nonempty a0)
        (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem _) (Finset.mem_singleton.mp hm).symm)
        (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase hm))
        (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase hm))
        (Finset.disjoint_singleton_left.mpr fun hm => T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) (Finset.mem_of_mem_erase hm))
        (fun u hu w huw => by
          rw [Finset.mem_singleton.mp hu] at huw
          have hwX := T.hno_noniso_sing₁ P hP.1 hP.2.1 hP.2.2 T0 (List.getElem_mem _) hlen1 a0 (List.head_mem _) w huw
          exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hn (h ▸ huw), hwX⟩))
      rw [Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)), T.hX₁card] at hge
      have := T.hk4; omega
    exact hdo_rot P hP (fun _ => Iff.rfl) (fun _ _ _ => rfl) rfl ha0_adj
  · -- `2 ≤ T0.length`
    have hT0_2 : 2 ≤ T0.length := by
      have := List.length_pos_of_ne_nil (T.Ts_ne hP T0 (List.getElem_mem (by omega : 0 < Ts.length))); omega
    by_cases hex : ∃ u ∈ T0, u ≠ b0 ∧ T.G.Adj u (xs[q]'(by omega))
    · obtain ⟨u, hu, hub, huq⟩ := hex
      obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, _⟩ := T.reorder_front_clique hP hclq hu hub
      have h0_1 : (splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega) = H0 := by simp [hTs1]
      refine hdo_rot P1 hP1 (fun x => by rw [h0_1]; exact hH0mem x) ?_ hxs1 (by simp only [h0_1, hH0h]; exact huq)
      intro r hr1 hr
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp only [hTs1, List.getElem_cons_succ, List.getElem_tail]; rfl
    · push Not at hex
      -- `T0 \ {b0}` misses `xs[q]`, so by `cut_ge_k` it hits `xs[0]` (since `xs[0] ≠ xs[q]`!).
      have hex0 : ∃ u ∈ T0, u ≠ b0 ∧ T.G.Adj u (xs[0]'(by have := T.hk4; omega)) := by
        by_contra hno; push Not at hno
        let A := T0.toFinset.erase b0
        have hAne : A.Nonempty := ⟨T0.head (T.Ts_ne hP _ (List.getElem_mem _)),
          Finset.mem_erase.mpr ⟨ak3_head_ne_getLast _ (T.Ts_nodup hP _) hT0_2,
            List.mem_toFinset.mpr (List.head_mem _)⟩⟩
        let S := insert b0 ((T.X₁.erase (xs[q]'(by omega))).erase (xs[0]'(by have := T.hk4; omega)))
        have hge := T.cut_ge_k (S := S) hAne
          (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.mem_toFinset.mp (Finset.mem_of_mem_erase hm)) rfl)
          (fun hm => (Finset.mem_insert.mp hm).elim
            (T.Ts_not_r₁ hP (List.getElem_mem _) (List.getLast_mem _) ∘ Eq.symm)
            (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (fun hm => (Finset.mem_insert.mp hm).elim
            (T.Ts_not_r₂ hP (List.getElem_mem _) (List.getLast_mem _) ∘ Eq.symm)
            (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (Finset.disjoint_left.mpr fun u hu hS => by
            have ⟨hub, huT⟩ := Finset.mem_erase.mp hu
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hub rfl
            · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp huT)
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
          (fun u hu w huw => by
            have ⟨hub, huT⟩ := Finset.mem_erase.mp hu
            rcases hiso u (List.mem_toFinset.mp huT) hub w huw with hwT | hwX
            · by_cases hwb : w = b0
              · rw [hwb]; exact Or.inr (Finset.mem_insert_self _ _)
              · exact Or.inl (Finset.mem_erase.mpr ⟨hwb, List.mem_toFinset.mpr hwT⟩)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at huw; exact hno u (List.mem_toFinset.mp huT) hub huw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hex u (List.mem_toFinset.mp huT) hub huw, hwX⟩⟩)))
        have hxq_ne_x0 : xs[0]'(by have := T.hk4; omega) ≠ xs[q]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff (T.xs_nodup hP)).mp h; omega
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ ((T.X₁.erase (xs[q]'(by omega))).erase (xs[0]'(by have := T.hk4; omega))).card + 1 :=
            Finset.card_insert_le _ _
          have h2 : (xs[0]'(by have := T.hk4; omega)) ∈ T.X₁.erase (xs[q]'(by omega)) :=
            Finset.mem_erase.mpr ⟨hxq_ne_x0, (T.xs_mem hP _).mp (List.getElem_mem _)⟩
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)),
            T.hX₁card] at h1
          have := T.hk4; omega
        have := T.hk4; omega
      obtain ⟨u0, hu0T, hu0b, hu0x0⟩ := hex0
      obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, hH0l⟩ := T.reorder_front_clique hP hclq hu0T hu0b
      have h0_1 : (splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega) = H0 := by simp [hTs1]
      let Ts1' := splitByX T.X₁ P1
      let xs1' := P1.filter (fun u => decide (u ∈ T.X₁))
      let Ts2 := (Ts1'[0]'(by rw [T.Ts_len hP1]; omega)).reverse :: Ts1'.tail
      let P2 := interleave Ts2 xs1'
      have hres2 : T.IsValid P2 ∧ splitByX T.X₁ P2 = Ts2 ∧ P2.filter (fun u => decide (u ∈ T.X₁)) = xs1' :=
        T.rotate_at_x0 hP1 (by simp only [h0_1, hH0h, hxs1]; exact hu0x0)
      obtain ⟨hP2, hTs2, hxs2⟩ := hres2
      have h0_2 : (splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega) = H0.reverse := by simp [hTs2, Ts2, Ts1', h0_1]
      have hgt2 : ∀ r (hr1 : 1 ≤ r) (hr : r ≤ T.k),
          (splitByX T.X₁ P2)[r]'(by rw [T.Ts_len hP2]; omega) = Ts[r]'(by omega) := by
        intro r hr1 hr
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        simp only [hTs2, Ts2, Ts1', List.getElem_cons_succ, List.getElem_tail, hTs1]; rfl
      have hdisjB2 : ∀ r (hr : r ≤ T.k),
          (((splitByX T.X₁ P2)[r]'(by rw [T.Ts_len hP2]; omega)).getLast (T.Ts_ne hP2 _ (List.getElem_mem _))) ∉ T.X₂ := by
        intro r hr
        by_cases hr0 : r = 0
        · subst hr0; simp only [h0_2, List.getLast_reverse, hH0h]; exact hT0_notX₂ u0 hu0T
        · simp only [hgt2 r (by omega) hr]; exact hdisjB r hr
      have ⟨_, _, hiso2⟩ := T.front_clique_and_iso_of_X₂_disj_tails hP2 hdisjB2
      -- Now `b0` is the head of `H0.reverse`, `b0 ≠ u0`, so `N_G(b0) ⊆ T0 ∪ X₁`, hence `N_G(T0) ⊆ T0 ∪ X₁`,
      -- so `cut_ge_k` on `T0` forces `b0 ~ xs[q]`!
      have hb0_adj_q : T.G.Adj b0 (xs[q]'(by omega)) := by
        by_contra hnb
        have hge := T.cut_ge_k (A := T0.toFinset) (S := T.X₁.erase (xs[q]'(by omega)))
          ⟨b0, List.mem_toFinset.mpr (List.getLast_mem _)⟩
          (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.mem_toFinset.mp hm) rfl)
          (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase hm))
          (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase hm))
          (Finset.disjoint_left.mpr fun u hu hS =>
            T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp hu) (Finset.mem_of_mem_erase hS))
          (fun u hu w huw => by
            have huT : u ∈ T0 := List.mem_toFinset.mp hu
            by_cases hub : u = b0
            · subst hub
              have hb0_mem : b0 ∈ (splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega) := by
                rw [h0_2, List.mem_reverse]; exact (hH0mem b0).mpr (List.getLast_mem _)
              have hb0_ne : b0 ≠ ((splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega)).getLast
                  (T.Ts_ne hP2 _ (List.getElem_mem _)) := by
                simp only [h0_2, List.getLast_reverse, hH0h]; exact hu0b.symm
              rcases hiso2 b0 hb0_mem hb0_ne w huw with hwH | hwX
              · exact Or.inl (List.mem_toFinset.mpr ((hH0mem w).mp (List.mem_reverse.mp (h0_2 ▸ hwH))))
              · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hnb (h ▸ huw), hwX⟩)
            · rcases hiso u huT hub w huw with hwT | hwX
              · exact Or.inl (List.mem_toFinset.mpr hwT)
              · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hex u huT hub (h ▸ huw), hwX⟩))
        rw [Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)), T.hX₁card] at hge
        have := T.hk4; omega
      refine hdo_rot P2 hP2 (fun x => by rw [h0_2, List.mem_reverse]; exact hH0mem x) hgt2 (hxs2.trans hxs1) ?_
      simp only [h0_2, List.head_reverse, hH0l]; exact hb0_adj_q

/-- **Step 2 (Case 1)**: If `X₂` is disjoint from ALL heads `a_r` and ALL tails `b_r` of `P`, `False`. -/
private lemma case1_false (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    (hdisjB : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂) :
    False := by
  have hTs := T.Ts_len hP
  have hT0_notX₂ : ∀ u ∈ (splitByX T.X₁ P)[0]'(by omega), u ∉ T.X₂ :=
    (T.front_clique_and_iso_of_X₂_disj_tails hP hdisjB).2.1
  have hTk_notX₂ : ∀ u ∈ (splitByX T.X₁ P)[T.k]'(by omega), u ∉ T.X₂ := by
    have hrev := T.reverse_valid hP
    have hsp := (T.splitByX_rev hP).1
    have hseg : ∀ r (hr : r ≤ T.k),
        (splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega) =
          ((splitByX T.X₁ P)[T.k - r]'(by omega)).reverse := fun r hr => by
      simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2
    have hdisjB_rev : ∀ r (hr : r ≤ T.k),
        (((splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega)).getLast (T.Ts_ne hrev _ (List.getElem_mem _))) ∉ T.X₂ := by
      intro r hr; simp only [hseg r hr, List.getLast_reverse]; exact hdisjA (T.k - r) (by omega)
    have h0 := (T.front_clique_and_iso_of_X₂_disj_tails hrev hdisjB_rev).2.1
    intro u hu
    have hseg0 := hseg 0 (Nat.zero_le _); simp only [Nat.sub_zero] at hseg0
    exact h0 u (by rw [hseg0, List.mem_reverse]; exact hu)
  have hTq_notX₂ : ∀ (q : ℕ) (hq : q ≤ T.k), ∀ u ∈ (splitByX T.X₁ P)[q]'(by omega), u ∉ T.X₂ := by
    intro q hq
    by_cases hq0 : q = 0
    · subst hq0; exact hT0_notX₂
    · by_cases hqk : q = T.k
      · subst hqk; exact hTk_notX₂
      · obtain ⟨Prot, hProt, h0rot, htails⟩ := T.front_rotate_of_X₂_disj_tails hP hdisjB (q := q) (by omega) (by omega)
        have hdisj_rot : ∀ r (hr : r ≤ T.k),
            (((splitByX T.X₁ Prot)[r]'(by rw [T.Ts_len hProt]; omega)).getLast (T.Ts_ne hProt _ (List.getElem_mem _))) ∉ T.X₂ := by
          intro r hr
          rcases htails r hr with h1 | ⟨s, _, _, h2⟩ | ⟨s, _, hsk, h3⟩
          · exact hT0_notX₂ _ h1
          · rw [h2]; exact hdisjA s (by omega)
          · rw [h3]; exact hdisjB s hsk
        have h0 := (T.front_clique_and_iso_of_X₂_disj_tails hProt hdisj_rot).2.1
        intro u hu; exact h0 u (by rw [h0rot, List.mem_reverse]; exact hu)
  -- Hence `X₂ ⊆ X₁` → `X₂ = X₁`, contradiction!
  have hsub : T.X₂ ⊆ T.X₁ := by
    intro x hx
    have hxP : x ∈ P := List.mem_toFinset.mp (hP.2.2.symm ▸ T.hX₂sub hx)
    have hPeq := (interleave_splitByX T.X₁ P).symm
    rcases (mem_interleave (splitByX_length T.X₁ P) x).mp (hPeq ▸ hxP) with ⟨S, hS, hxS⟩ | hxs
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hS
      exact (hTq_notX₂ q (by omega) x hxS hx).elim
    · exact (T.xs_mem hP x).mp hxs
  have heq : T.X₂ = T.X₁ := Finset.eq_of_subset_of_card_le hsub (by rw [T.hX₁card, T.hX₂card])
  exact T.hX_ne heq.symm

/-- **Step 3 (Subcase 2a)**: If `X₂ ∩ A₁(P) = ∅`, `b_j ∈ X₂`, and `∃ m, j < m < k ∧ xs[m] ∈ X₂`, `False`. -/
private lemma subcase2a_false (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    {j m : ℕ} (hjm : j < m) (hmk : m < T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hxm : ((P.filter (fun u => decide (u ∈ T.X₁)))[m]'(by rw [T.xs_len hP]; omega)) ∈ T.X₂) :
    False := by
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  -- Core path lengthener: ANY Ham chain `Hk` of `Ts[k]` with `Hk.head ~ xs[j]` and (`m = k - 1 ∨ Hk.last ~ xs[k-1]`) kills `P`!
  have hkill : ∀ (Hk : List β) (hHkne : Hk ≠ []), Hk.Perm (Ts[T.k]'(by omega)) → Hk.IsChain T.G.Adj →
      T.G.Adj (xs[j]'(by omega)) (Hk.head hHkne) →
      (m = T.k - 1 ∨ T.G.Adj (Hk.getLast hHkne) (xs[T.k - 1]'(by omega))) → False := by
    intro Hk hHkne hHkperm hHkch hxjH hlastH
    have hP1 : P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
      (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le j) (by omega) le_rfl)
    have hP2 : T.rng P (j + 1) T.k = T.rng P (j + 1) m ++ (xs[m]'(by omega)) :: T.rng P (m + 1) T.k :=
      T.rng_split hP (by omega) hmk le_rfl
    let A := T.rng P 0 j
    let M1 := T.rng P (j + 1) m
    have hAne := T.rng_ne hP (Nat.zero_le j) (by omega)
    have hM1ne := T.rng_ne hP (by omega : j + 1 ≤ m) (by omega)
    have hAM1 : (A ++ T.r₂ :: (xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk).IsChain T.G.Adj := by
      have hmid : (M1.reverse ++ (xs[j]'(by omega)) :: Hk).IsChain T.G.Adj :=
        m_chain_app_cons (isChain_reverse_of (T.rng_chain hP (by omega) (by omega))) hHkch
          (List.reverse_ne_nil_iff.mpr hM1ne) hHkne
          (by rw [List.getLast_reverse, T.rng_head hP (by omega) (by omega)]; exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2.symm)
          hxjH
      have hxm_mid : ((xs[m]'(by omega)) :: (M1.reverse ++ (xs[j]'(by omega)) :: Hk)).IsChain T.G.Adj :=
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hM1ne) _)
          (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hM1ne), List.head_reverse,
                T.rng_last hP (by omega) (by omega)]
              exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).1.symm)
          hmid
      have hrx : (T.r₂ :: (xs[m]'(by omega)) :: (M1.reverse ++ (xs[j]'(by omega)) :: Hk)).IsChain T.G.Adj :=
        List.isChain_cons_cons.mpr ⟨(T.hr₂_adj _).mpr hxm, hxm_mid⟩
      simpa only [List.append_assoc, List.cons_append] using
        m_chain_app (T.rng_chain hP (Nat.zero_le j) (by omega)) hrx hAne (List.cons_ne_nil _ _)
          (by rw [T.rng_last hP (Nat.zero_le j) (by omega), List.head_cons]; exact ((T.hr₂_adj _).mpr hbj).symm)
    by_cases hmeq : m = T.k - 1
    · have hm1k : m + 1 = T.k := by omega
      have hTk : T.rng P (m + 1) T.k = Ts[T.k]'(by omega) := by rw [hm1k]; exact T.rng_self hP le_rfl
      let Q := A ++ T.r₂ :: (xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk
      have hperm : Q.Perm (T.r₂ :: P) := by
        rw [hP1, hP2, hTk]
        calc A ++ T.r₂ :: (xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk
            = A ++ (T.r₂ :: ((xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk)) := by simp [List.append_assoc]
          _ ~ T.r₂ :: (A ++ ((xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk)) := List.perm_middle
          _ ~ T.r₂ :: (A ++ ((xs[j]'(by omega)) :: Hk ++ (xs[m]'(by omega)) :: M1.reverse)) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A List.perm_append_comm)
          _ = T.r₂ :: (A ++ (xs[j]'(by omega)) :: (Hk ++ (xs[m]'(by omega)) :: M1.reverse)) := rfl
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: ((xs[m]'(by omega)) :: M1.reverse ++ Hk)) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _ List.perm_append_comm))
          _ = T.r₂ :: (A ++ (xs[j]'(by omega)) :: ((xs[m]'(by omega)) :: (M1.reverse ++ Hk))) := rfl
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: (M1.reverse ++ (xs[m]'(by omega)) :: Hk)) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _ List.perm_middle.symm))
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: (M1 ++ (xs[m]'(by omega)) :: Ts[T.k]'(by omega))) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _
                (List.Perm.append (List.reverse_perm M1) (List.Perm.cons _ hHkperm))))
      exact T.contradict_of_perm2 hP hAM1 hperm
    · have hmlt : m < T.k - 1 := by omega
      have hHlast : T.G.Adj (Hk.getLast hHkne) (xs[T.k - 1]'(by omega)) := hlastH.resolve_left hmeq
      have hP3 : T.rng P (m + 1) T.k = T.rng P (m + 1) (T.k - 1) ++ (xs[T.k - 1]'(by omega)) :: Ts[T.k]'(by omega) := by
        have h := T.rng_split hP (by omega : m + 1 ≤ T.k - 1) (by omega : T.k - 1 < T.k) le_rfl
        have hidx : T.k - 1 + 1 = T.k := by omega
        rwa [hidx, T.rng_self hP le_rfl] at h
      let M2 := T.rng P (m + 1) (T.k - 1)
      have hM2ne := T.rng_ne hP (by omega : m + 1 ≤ T.k - 1) (by omega)
      let Q := (A ++ T.r₂ :: (xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: Hk) ++
        (xs[T.k - 1]'(by omega)) :: M2.reverse
      have hQch : Q.IsChain T.G.Adj := by
        refine m_chain_app_cons hAM1 (isChain_reverse_of (T.rng_chain hP (by omega) (by omega)))
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (List.reverse_ne_nil_iff.mpr hM2ne) ?_ ?_
        · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHkne]; exact hHlast
        · rw [List.head_reverse, T.rng_last hP (by omega) (by omega)]
          exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).1.symm
      have hperm : Q.Perm (T.r₂ :: P) := by
        rw [hP1, hP2, hP3]
        have htail_p : (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse).Perm (M2 ++ (xs[T.k - 1]'(by omega)) :: Ts[T.k]'(by omega)) := by
          calc Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse
              ~ (xs[T.k - 1]'(by omega)) :: M2.reverse ++ Hk := List.perm_append_comm
            _ = (xs[T.k - 1]'(by omega)) :: (M2.reverse ++ Hk) := rfl
            _ ~ M2.reverse ++ (xs[T.k - 1]'(by omega)) :: Hk := List.perm_middle.symm
            _ ~ M2 ++ (xs[T.k - 1]'(by omega)) :: Ts[T.k]'(by omega) :=
                List.Perm.append (List.reverse_perm M2) (List.Perm.cons _ hHkperm)
        calc Q = A ++ (T.r₂ :: ((xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse))) := by
                simp [Q, List.append_assoc]
          _ ~ T.r₂ :: (A ++ ((xs[m]'(by omega)) :: M1.reverse ++ (xs[j]'(by omega)) :: (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse))) :=
              List.perm_middle
          _ ~ T.r₂ :: (A ++ ((xs[j]'(by omega)) :: (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse) ++ (xs[m]'(by omega)) :: M1.reverse)) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A List.perm_append_comm)
          _ = T.r₂ :: (A ++ (xs[j]'(by omega)) :: ((Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse) ++ (xs[m]'(by omega)) :: M1.reverse)) := rfl
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: ((xs[m]'(by omega)) :: M1.reverse ++ (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse))) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _ List.perm_append_comm))
          _ = T.r₂ :: (A ++ (xs[j]'(by omega)) :: ((xs[m]'(by omega)) :: (M1.reverse ++ (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse)))) := rfl
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: (M1.reverse ++ (xs[m]'(by omega)) :: (Hk ++ (xs[T.k - 1]'(by omega)) :: M2.reverse))) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _ List.perm_middle.symm))
          _ ~ T.r₂ :: (A ++ (xs[j]'(by omega)) :: (M1 ++ (xs[m]'(by omega)) :: (M2 ++ (xs[T.k - 1]'(by omega)) :: Ts[T.k]'(by omega)))) :=
              List.Perm.cons T.r₂ (List.Perm.append_left A (List.Perm.cons _
                (List.Perm.append (List.reverse_perm M1) (List.Perm.cons _ htail_p))))
      exact T.contradict_of_perm2 hP hQch hperm
  -- Now work on `P_rev := P.reverse` (where all tails are `a_r ∉ X₂`) to obtain `Hk`!
  have hrev := T.reverse_valid hP
  have hsp_rev := T.splitByX_rev hP
  have hseg_rev : ∀ r (hr : r ≤ T.k),
      (splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega) = (Ts[T.k - r]'(by omega)).reverse := fun r hr => by
    simp only [hsp_rev.1, List.getElem_map, List.getElem_reverse, T.Ts_len hP]; congr 2
  have hdisjB_rev : ∀ r (hr : r ≤ T.k),
      (((splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega)).getLast (T.Ts_ne hrev _ (List.getElem_mem _))) ∉ T.X₂ := by
    intro r hr; simp only [hseg_rev r hr, List.getLast_reverse]; exact hdisjA (T.k - r) (by omega)
  have ⟨hclq_rev, hTk_notX₂, hiso_rev⟩ := T.front_clique_and_iso_of_X₂_disj_tails hrev hdisjB_rev
  let Tk := Ts[T.k]'(by omega)
  have hTkne : Tk ≠ [] := T.Ts_ne hP _ (List.getElem_mem _)
  let ak := Tk.head hTkne
  have h0rev : (splitByX T.X₁ P.reverse)[0]'(by rw [T.Ts_len hrev]; omega) = Tk.reverse := by
    simpa only [Nat.sub_zero] using hseg_rev 0 (Nat.zero_le _)
  have hTk_clq : ∀ u ∈ Tk, ∀ v ∈ Tk, u ≠ v → T.G.Adj u v := fun u hu v hv huv =>
    hclq_rev u (by rw [h0rev, List.mem_reverse]; exact hu) v (by rw [h0rev, List.mem_reverse]; exact hv) huv
  have hTk_iso : ∀ u ∈ Tk, u ≠ ak → ∀ w, T.G.Adj u w → w ∈ Tk ∨ w ∈ T.X₁ := by
    intro u hu huak w huw
    have hu' : u ∈ (splitByX T.X₁ P.reverse)[0]'(by rw [T.Ts_len hrev]; omega) := by
      rw [h0rev, List.mem_reverse]; exact hu
    have hu_ne : u ≠ ((splitByX T.X₁ P.reverse)[0]'(by rw [T.Ts_len hrev]; omega)).getLast
        (T.Ts_ne hrev _ (List.getElem_mem _)) := by
      simp only [h0rev, List.getLast_reverse]; exact huak
    rcases hiso_rev u hu' hu_ne w huw with h1 | h2
    · exact Or.inl (List.mem_reverse.mp (h0rev ▸ h1))
    · exact Or.inr h2
  have hlast_adj : T.G.Adj ak (xs[T.k - 1]'(by omega)) := by
    have h := (T.Ts_adj_xs hP (i := T.k - 1) (by rw [T.xs_len hP]; omega)).2.symm
    have hidx : T.k - 1 + 1 = T.k := by omega
    simpa only [ak, Tk, Ts, xs, hidx] using h
  by_cases hTk1 : Tk.length = 1
  · have hak_xj : T.G.Adj (xs[j]'(by omega)) ak := by
      by_contra hn
      have hge := T.cut_ge_k (A := {ak}) (S := T.X₁.erase (xs[j]'(by omega)))
        (Finset.singleton_nonempty ak)
        (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem _) (Finset.mem_singleton.mp hm).symm)
        (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase hm))
        (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase hm))
        (Finset.disjoint_singleton_left.mpr fun hm => T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) (Finset.mem_of_mem_erase hm))
        (fun u hu w huw => by
          rw [Finset.mem_singleton.mp hu] at huw
          have hwX := T.hno_noniso_sing₁ P hP.1 hP.2.1 hP.2.2 Tk (List.getElem_mem _) hTk1 ak (List.head_mem _) w huw
          exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hn (h ▸ huw.symm), hwX⟩))
      rw [Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)), T.hX₁card] at hge; omega
    have hTk_last : Tk.getLast hTkne = ak := by
      dsimp only [ak]; rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    exact hkill Tk hTkne (List.Perm.refl _) (T.Ts_chain hP _) hak_xj (Or.inr (hTk_last ▸ hlast_adj))
  · have hTk2 : 2 ≤ Tk.length := by have := List.length_pos_of_ne_nil hTkne; omega
    have hno_u_xj : ∀ u ∈ Tk, u ≠ ak → ¬ T.G.Adj u (xs[j]'(by omega)) := by
      intro u hu huak huxj
      obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl⟩ :=
        clique_chain_between_bj
          (fun x hx y hy hxy => hTk_clq x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy)
          (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (List.head_mem hTkne)) huak
      have hHkperm : Hk.Perm Tk :=
        (List.perm_ext_iff_of_nodup hHknd (T.Ts_nodup hP _)).mpr (fun x => by simpa using hHkmem x)
      exact hkill Hk hHkne hHkperm hHkch (by rw [hHkh]; exact huxj.symm) (Or.inr (hHkl ▸ hlast_adj))
    -- Since `Tk \ {ak}` misses `xs[j]` (`j < m ≤ k - 1`, so `xs[j] ≠ xs[k-1]`), `cut_ge_k` gives `v ∈ Tk \ {ak}` with `v ~ xs[k-1]`.
    have hex_v : ∃ v ∈ Tk, v ≠ ak ∧ T.G.Adj v (xs[T.k - 1]'(by omega)) := by
      by_contra hno; push Not at hno
      let A := Tk.toFinset.erase ak
      have hAne : A.Nonempty := ⟨Tk.getLast hTkne,
        Finset.mem_erase.mpr ⟨(ak3_head_ne_getLast hTkne (T.Ts_nodup hP _) hTk2).symm,
          List.mem_toFinset.mpr (List.getLast_mem hTkne)⟩⟩
      let S := insert ak ((T.X₁.erase (xs[j]'(by omega))).erase (xs[T.k - 1]'(by omega)))
      have hge := T.cut_ge_k (S := S) hAne
        (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.mem_toFinset.mp (Finset.mem_of_mem_erase hm)) rfl)
        (fun hm => (Finset.mem_insert.mp hm).elim
          (T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem hTkne) ∘ Eq.symm)
          (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
        (fun hm => (Finset.mem_insert.mp hm).elim
          (T.Ts_not_r₂ hP (List.getElem_mem _) (List.head_mem hTkne) ∘ Eq.symm)
          (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
        (Finset.disjoint_left.mpr fun u hu hS => by
          have ⟨huak, huT⟩ := Finset.mem_erase.mp hu
          rcases Finset.mem_insert.mp hS with rfl | hS'
          · exact huak rfl
          · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp huT)
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
        (fun u hu w huw => by
          have ⟨huak, huT⟩ := Finset.mem_erase.mp hu
          rcases hTk_iso u (List.mem_toFinset.mp huT) huak w huw with hwT | hwX
          · by_cases hwak : w = ak
            · rw [hwak]; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inl (Finset.mem_erase.mpr ⟨hwak, List.mem_toFinset.mpr hwT⟩)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => by rw [h] at huw; exact hno u (List.mem_toFinset.mp huT) huak huw,
                Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hno_u_xj u (List.mem_toFinset.mp huT) huak huw, hwX⟩⟩)))
      have hne_jx : xs[T.k - 1]'(by omega) ≠ xs[j]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff (T.xs_nodup hP)).mp h; omega
      have hScard : S.card ≤ T.k - 1 := by
        have h1 : S.card ≤ ((T.X₁.erase (xs[j]'(by omega))).erase (xs[T.k - 1]'(by omega))).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (xs[T.k - 1]'(by omega)) ∈ T.X₁.erase (xs[j]'(by omega)) :=
          Finset.mem_erase.mpr ⟨hne_jx, (T.xs_mem hP _).mp (List.getElem_mem _)⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)),
          T.hX₁card] at h1; omega
      omega
    obtain ⟨v, hvT, hvak, hvxk⟩ := hex_v
    -- Flip `Tk.reverse` on `P_rev` via `v ~ xs[k-1]` to isolate `ak` → `cut_ge_k` on `Tk` forces `ak ~ xs[j]`!
    obtain ⟨P1, H0, hH0ne, hP1, hTs1, hxs1, hH0mem, hH0h, hH0l⟩ :=
      T.reorder_front_clique hrev hclq_rev (by rw [h0rev, List.mem_reverse]; exact hvT)
        (by simp only [h0rev, List.getLast_reverse]; exact hvak)
    have h0_1 : (splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega) = H0 := by simp [hTs1]
    have hxrev0 : (P.reverse.filter (fun u => decide (u ∈ T.X₁)))[0]'(by rw [T.xs_len hrev]; omega) = xs[T.k - 1]'(by omega) := by
      simp only [hsp_rev.2, List.getElem_reverse, T.xs_len hP]; congr 1
    let Ts1' := splitByX T.X₁ P1
    let xs1' := P1.filter (fun u => decide (u ∈ T.X₁))
    let Ts2 := (Ts1'[0]'(by rw [T.Ts_len hP1]; omega)).reverse :: Ts1'.tail
    let P2 := interleave Ts2 xs1'
    have hres2 : T.IsValid P2 ∧ splitByX T.X₁ P2 = Ts2 ∧ P2.filter (fun u => decide (u ∈ T.X₁)) = xs1' :=
      T.rotate_at_x0 hP1 (by simp only [h0_1, hH0h, hxs1, hxrev0]; exact hvxk)
    obtain ⟨hP2, hTs2, _⟩ := hres2
    have h0_2 : (splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega) = H0.reverse := by simp [hTs2, Ts2, Ts1', h0_1]
    have hdisjB2 : ∀ r (hr : r ≤ T.k),
        (((splitByX T.X₁ P2)[r]'(by rw [T.Ts_len hP2]; omega)).getLast (T.Ts_ne hP2 _ (List.getElem_mem _))) ∉ T.X₂ := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; simp only [h0_2, List.getLast_reverse, hH0h]
        exact hTk_notX₂ v (by rw [h0rev, List.mem_reverse]; exact hvT)
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hseg : (splitByX T.X₁ P2)[r' + 1]'(by rw [T.Ts_len hP2]; omega) =
            (splitByX T.X₁ P.reverse)[r' + 1]'(by rw [T.Ts_len hrev]; omega) := by
          simp only [hTs2, Ts2, Ts1', List.getElem_cons_succ, List.getElem_tail, hTs1]
        simp only [hseg]; exact hdisjB_rev (r' + 1) hr
    have ⟨_, _, hiso2⟩ := T.front_clique_and_iso_of_X₂_disj_tails hP2 hdisjB2
    have hak_xj : T.G.Adj ak (xs[j]'(by omega)) := by
      by_contra hna
      have hge := T.cut_ge_k (A := Tk.toFinset) (S := T.X₁.erase (xs[j]'(by omega)))
        ⟨ak, List.mem_toFinset.mpr (List.head_mem hTkne)⟩
        (fun hm => T.Ts_not_r₁ hP (List.getElem_mem _) (List.mem_toFinset.mp hm) rfl)
        (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase hm))
        (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase hm))
        (Finset.disjoint_left.mpr fun u hu hS =>
          T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp hu) (Finset.mem_of_mem_erase hS))
        (fun u hu w huw => by
          have huT : u ∈ Tk := List.mem_toFinset.mp hu
          by_cases huak : u = ak
          · subst huak
            have hak_mem : ak ∈ (splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega) := by
              rw [h0_2, List.mem_reverse, hH0mem, h0rev, List.mem_reverse]; exact List.head_mem hTkne
            have hak_ne : ak ≠ ((splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega)).getLast
                (T.Ts_ne hP2 _ (List.getElem_mem _)) := by
              simp only [h0_2, List.getLast_reverse, hH0h]; exact hvak.symm
            rcases hiso2 ak hak_mem hak_ne w huw with hwH | hwX
            · exact Or.inl (List.mem_toFinset.mpr (List.mem_reverse.mp (h0rev ▸ (hH0mem w).mp (List.mem_reverse.mp (h0_2 ▸ hwH)))))
            · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hna (h ▸ huw), hwX⟩)
          · rcases hTk_iso u huT huak w huw with hwT | hwX
            · exact Or.inl (List.mem_toFinset.mpr hwT)
            · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hno_u_xj u huT huak (h ▸ huw), hwX⟩))
      rw [Finset.card_erase_of_mem ((T.xs_mem hP _).mp (List.getElem_mem _)), T.hX₁card] at hge; omega
    obtain ⟨Hk, hHkne, hHknd, hHkch, hHkmem, hHkh, hHkl⟩ :=
      clique_chain_between_bj
        (fun x hx y hy hxy => hTk_clq x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy)
        (List.mem_toFinset.mpr (List.head_mem hTkne)) (List.mem_toFinset.mpr hvT) hvak.symm
    have hHkperm : Hk.Perm Tk :=
      (List.perm_ext_iff_of_nodup hHknd (T.Ts_nodup hP _)).mpr (fun x => by simpa using hHkmem x)
    exact hkill Hk hHkne hHkperm hHkch (by rw [hHkh]; exact hak_xj.symm) (Or.inr (by rw [hHkl]; exact hvxk))

/-- Helper for `case2_false` when `j = 0`: every `Ss[r]` (`r < k`) lies in `Ts[0]`,
giving an independent set `J` of size `2k + 2 > k + 3`. -/
private lemma case2_j0_false (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    (hSr_props : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r < T.k),
      (∀ u ∈ (splitByX T.swap.X₁ P)[r]'(by rw [T.swap.Ts_len (T.valid_swap hP), swap_k]; omega), u ∉ T.X₁) ∧
      (∀ w, T.G.Adj (((splitByX T.swap.X₁ P)[r]'(by rw [T.swap.Ts_len (T.valid_swap hP), swap_k]; omega)).getLast
        (T.swap.Ts_ne (T.valid_swap hP) _ (List.getElem_mem _))) w →
        w ∈ (splitByX T.swap.X₁ P)[r]'(by rw [T.swap.Ts_len (T.valid_swap hP), swap_k]; omega) ∨ w ∈ T.X₂))
    (hSr_sub_T0 : ∀ (r : ℕ) (hr : r < T.k), ∀ u ∈ (splitByX T.swap.X₁ P)[r]'(by rw [T.swap.Ts_len (T.valid_swap hP), swap_k]; omega),
      u ∈ (splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)) : False := by
  have hPsw : T.swap.IsValid P := T.valid_swap hP
  have hswap_k : T.swap.k = T.k := rfl
  let Ts := splitByX T.X₁ P
  let Ss := splitByX T.swap.X₁ P
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hSs : Ss.length = T.k + 1 := T.swap.Ts_len hPsw
  have hTs_unfold : (splitByX T.X₁ P).length = T.k + 1 := hTs
  have hSs_unfold : (splitByX T.swap.X₁ P).length = T.k + 1 := hSs
  have hk4 := T.hk4
  let fS : Fin (T.k - 1) → β := fun i =>
    (Ss[i.1 + 1]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _))
  let fA : Fin T.k → β := fun i =>
    (Ts[i.1 + 1]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _))
  let a0 := (Ts[0]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _))
  have ha0_eq : (Ss[0]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) = a0 := by
    have h1 : P.head (T.valid_ne_nil hP) = (Ss[0]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) := by
      have h := T.swap.rng_head hPsw (Nat.zero_le T.k) le_rfl
      have hf := T.swap.rng_full hPsw
      simp only [swap_k] at h hf
      rw [← h]; congr 1; exact hf.symm
    have h2 : P.head (T.valid_ne_nil hP) = a0 := by
      have h := T.rng_head hP (Nat.zero_le T.k) le_rfl
      have hf := T.rng_full hP
      dsimp only [a0, Ts]; rw [← h]; congr 1; exact hf.symm
    exact h1.symm.trans h2
  let J1 : Finset β := Finset.univ.image fS
  let J2 : Finset β := Finset.univ.image fA
  let J : Finset β := insert T.r₁ (insert T.r₂ (insert a0 (J1 ∪ J2)))
  have hfS_inj : Function.Injective fS := fun i1 i2 heq => by
    by_contra hne
    have hm1 : fS i1 ∈ (splitByX T.swap.X₁ P)[i1.1 + 1]'(by omega) := List.getLast_mem _
    have hm2 : fS i1 ∈ (splitByX T.swap.X₁ P)[i2.1 + 1]'(by omega) := heq ▸ List.getLast_mem _
    exact T.swap.Ts_pair_disj hPsw (by omega) (by omega) (fun h => hne (Fin.ext (by omega))) hm1 hm2
  have hfA_inj : Function.Injective fA := fun i1 i2 heq => by
    by_contra hne
    have hm1 : fA i1 ∈ (splitByX T.X₁ P)[i1.1 + 1]'(by omega) := List.head_mem _
    have hm2 : fA i1 ∈ (splitByX T.X₁ P)[i2.1 + 1]'(by omega) := heq ▸ List.head_mem _
    exact T.Ts_pair_disj hP (by omega) (by omega) (fun h => hne (Fin.ext (by omega))) hm1 hm2
  have hdisj12 : Disjoint J1 J2 := Finset.disjoint_left.mpr fun u hu1 hu2 => by
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp hu2
    have hm2 : fS i1 ∈ (splitByX T.X₁ P)[i2.1 + 1]'(by omega) := hi2 ▸ List.head_mem _
    exact T.Ts_pair_disj hP (by omega) (by omega) (by omega : 0 ≠ i2.1 + 1)
      (hSr_sub_T0 (i1.1 + 1) (by omega) _ (List.getLast_mem _)) hm2
  have ha0_not : a0 ∉ J1 ∪ J2 := by
    intro hm; rcases Finset.mem_union.mp hm with h1 | h2
    · obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp h1
      have hm0 : a0 ∈ (splitByX T.swap.X₁ P)[0]'(by omega) := ha0_eq ▸ List.head_mem _
      have hm1 : a0 ∈ (splitByX T.swap.X₁ P)[i1.1 + 1]'(by omega) := hi1 ▸ List.getLast_mem _
      exact T.swap.Ts_pair_disj hPsw (by omega) (by omega) (by omega : 0 ≠ i1.1 + 1) hm0 hm1
    · obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp h2
      have hm2 : a0 ∈ (splitByX T.X₁ P)[i2.1 + 1]'(by omega) := hi2 ▸ List.head_mem _
      exact T.Ts_pair_disj hP (by omega) (by omega) (by omega : 0 ≠ i2.1 + 1) (List.head_mem _) hm2
  have hr₂_not : T.r₂ ∉ insert a0 (J1 ∪ J2) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact T.Ts_not_r₂ hP (List.getElem_mem _) (List.head_mem _) h1.symm
    · rcases Finset.mem_union.mp h2 with h3 | h4
      · obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp h3
        exact T.Ts_not_r₂ hP (List.getElem_mem _) (hSr_sub_T0 (i1.1 + 1) (by omega) _ (List.getLast_mem _)) hi1
      · obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp h4
        exact T.Ts_not_r₂ hP (List.getElem_mem _) (List.head_mem _) hi2
  have hr₁_not : T.r₁ ∉ insert T.r₂ (insert a0 (J1 ∪ J2)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h0 | hm1
    · exact T.hr_ne h0
    · rcases Finset.mem_insert.mp hm1 with h1 | h2
      · exact T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem _) h1.symm
      · rcases Finset.mem_union.mp h2 with h3 | h4
        · obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp h3
          exact T.Ts_not_r₁ hP (List.getElem_mem _) (hSr_sub_T0 (i1.1 + 1) (by omega) _ (List.getLast_mem _)) hi1
        · obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp h4
          exact T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem _) hi2
  have hJcard : J.card = 2 * T.k + 2 := by
    rw [Finset.card_insert_of_notMem hr₁_not, Finset.card_insert_of_notMem hr₂_not,
      Finset.card_insert_of_notMem ha0_not, Finset.card_union_of_disjoint hdisj12,
      Finset.card_image_of_injective _ hfS_inj, Finset.card_image_of_injective _ hfA_inj,
      Finset.card_fin, Finset.card_fin]; omega
  have hJind : T.G.IsIndepSet (J : Set β) := by
    have hno_S_A : ∀ (i1 : Fin (T.k - 1)) (i2 : Fin T.k), ¬ T.G.Adj (fS i1) (fA i2) := fun i1 i2 hadj => by
      rcases (hSr_props (i1.1 + 1) (by omega) (by omega)).2 (fA i2) hadj with hwS | hwX₂
      · exact T.Ts_pair_disj hP (by omega) (by omega) (by omega : 0 ≠ i2.1 + 1)
          (hSr_sub_T0 (i1.1 + 1) (by omega) _ hwS) (List.head_mem _)
      · exact hdisjA (i2.1 + 1) (by omega) hwX₂
    have hno_a0_S : ∀ i1 : Fin (T.k - 1), ¬ T.G.Adj a0 (fS i1) := fun i1 => by
      rw [← ha0_eq]; exact T.swap.not_adj_head0_last_pos hPsw (by omega) (by simp only [swap_k]; omega)
    have hno_a0_A : ∀ i2 : Fin T.k, ¬ T.G.Adj a0 (fA i2) := fun i2 =>
      T.heads_nonadj hP (by omega : 0 < i2.1 + 1) (by omega)
    have hno_S_S : ∀ i1 i2 : Fin (T.k - 1), i1 ≠ i2 → ¬ T.G.Adj (fS i1) (fS i2) := fun i1 i2 hne => by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact T.swap.tails_nonadj hPsw (by omega) (by simp only [swap_k]; omega)
      · exact fun h => T.swap.tails_nonadj hPsw (by omega) (by simp only [swap_k]; omega) h.symm
    have hno_A_A : ∀ i1 i2 : Fin T.k, i1 ≠ i2 → ¬ T.G.Adj (fA i1) (fA i2) := fun i1 i2 hne => by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact T.heads_nonadj hP (by omega) (by omega)
      · exact fun h => T.heads_nonadj hP (by omega) (by omega) h.symm
    have hno_r1 : ∀ u ∈ insert a0 (J1 ∪ J2), ¬ T.G.Adj T.r₁ u := fun u hu hadj => by
      have huX := (T.hr₁_adj u).mp hadj
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) huX
      · rcases Finset.mem_union.mp hu' with h1 | h2
        · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
          exact T.Ts_not_X₁ (List.getElem_mem _) (hSr_sub_T0 (i1.1 + 1) (by omega) _ (List.getLast_mem _)) huX
        · obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2
          exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) huX
    have hno_r2 : ∀ u ∈ insert a0 (J1 ∪ J2), ¬ T.G.Adj T.r₂ u := fun u hu hadj => by
      have huX := (T.hr₂_adj u).mp hadj
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hdisjA 0 (Nat.zero_le _) huX
      · rcases Finset.mem_union.mp hu' with h1 | h2
        · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
          exact T.swap.Ts_not_X₁ (List.getElem_mem _) (List.getLast_mem _) huX
        · obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2
          exact hdisjA (i2.1 + 1) (by omega) huX
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact huv rfl
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact T.not_adj_r₁_r₂ hadj
      · exact hno_r1 v hv2 hadj
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2
      · exact T.not_adj_r₁_r₂ hadj.symm
      · exact hno_r1 u hu2 hadj.symm
    · rcases Finset.mem_insert.mp hu1 with rfl | hu2 <;> rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact huv rfl
      · exact hno_r2 v hv2 hadj
      · exact hno_r2 u hu2 hadj.symm
      · rcases Finset.mem_insert.mp hu2 with rfl | hu3 <;> rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact huv rfl
        · rcases Finset.mem_union.mp hv3 with h1 | h2
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1; exact hno_a0_S i1 hadj
          · obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2; exact hno_a0_A i2 hadj
        · rcases Finset.mem_union.mp hu3 with h1 | h2
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1; exact hno_a0_S i1 hadj.symm
          · obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2; exact hno_a0_A i2 hadj.symm
        · rcases Finset.mem_union.mp hu3 with h1 | h2 <;> rcases Finset.mem_union.mp hv3 with h3 | h4
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h3
            exact hno_S_S i1 i2 (fun h => huv (congrArg fS h)) hadj
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h4
            exact hno_S_A i1 i2 hadj
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h3
            exact hno_S_A i2 i1 hadj.symm
          · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h4
            exact hno_A_A i1 i2 (fun h => huv (congrArg fA h)) hadj
  have hle := T.hα J hJind
  rw [hJcard] at hle; omega

/-- Helper for `case2_false`: in Subcase 2b, `X₂ ∩ Ts[r] = ∅` for all `j < r ≤ k`. -/
private lemma case2_sub2b_Tr_notX₂ (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    {j : ℕ} (hjk : j < T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    ∀ (r : ℕ) (_hr1 : j < r) (hrk : r ≤ T.k),
      ∀ u ∈ (splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega), u ∉ T.X₂ := by
  let Ts := splitByX T.X₁ P
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hrev := T.reverse_valid hP
  have hsp_rev := T.splitByX_rev hP
  have hseg_rev : ∀ r (hr : r ≤ T.k),
      (splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega) = (Ts[T.k - r]'(by omega)).reverse := fun r hr => by
    simp only [hsp_rev.1, List.getElem_map, List.getElem_reverse, T.Ts_len hP]; congr 2
  have hdisjB_rev : ∀ r (hr : r ≤ T.k),
      (((splitByX T.X₁ P.reverse)[r]'(by rw [T.Ts_len hrev]; omega)).getLast (T.Ts_ne hrev _ (List.getElem_mem _))) ∉ T.X₂ := by
    intro r hr; simp only [hseg_rev r hr, List.getLast_reverse]; exact hdisjA (T.k - r) (by omega)
  have hTk_notX₂ : ∀ u ∈ Ts[T.k]'(by omega), u ∉ T.X₂ := by
    have h0 := (T.front_clique_and_iso_of_X₂_disj_tails hrev hdisjB_rev).2.1
    have h0rev := hseg_rev 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
    intro u hu; exact h0 u (by rw [h0rev, List.mem_reverse]; exact hu)
  intro r hr1 hrk
  by_cases hreq : r = T.k
  · subst hreq; exact hTk_notX₂
  · have hq1 : 1 ≤ T.k - r := by omega
    have hqk : T.k - r < T.k := by omega
    obtain ⟨Prot, hProt, h0rot, htails⟩ := T.front_rotate_of_X₂_disj_tails hrev hdisjB_rev hq1 hqk
    have hdisj_rot : ∀ t (ht : t ≤ T.k),
        (((splitByX T.X₁ Prot)[t]'(by rw [T.Ts_len hProt]; omega)).getLast (T.Ts_ne hProt _ (List.getElem_mem _))) ∉ T.X₂ := by
      intro t ht
      rcases htails t ht with h1 | ⟨s, _hs1, _hsq, h2⟩ | ⟨s, _, hsk, h3⟩
      · have h0rev := hseg_rev 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
        exact hTk_notX₂ _ (List.mem_reverse.mp (h0rev ▸ h1))
      · rw [h2]; simp only [hseg_rev s (by omega), List.head_reverse]
        intro hmem
        have hne : T.k - s ≠ j := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact T.X₂_inter_tails_unique hP hlt (by omega) hmem hbj
        · exact T.X₂_inter_tails_unique hP hgt (by omega) hbj hmem
      · rw [h3]; exact hdisjB_rev s hsk
    have h0 := (T.front_clique_and_iso_of_X₂_disj_tails hProt hdisj_rot).2.1
    intro u hu
    have hu' : u ∈ (splitByX T.X₁ Prot)[0]'(by rw [T.Ts_len hProt]; omega) := by
      have hseg_kr := hseg_rev (T.k - r) (by omega)
      have hidx : T.k - (T.k - r) = r := by omega
      rw [h0rot, hseg_kr, List.reverse_reverse]
      simpa only [hidx] using hu
    exact h0 u hu'

/-- Helper for `case2_false`: in Subcase 2b, establish the `T.swap` (`X₂`) partition facts:
`ys[k - 1] = b_j`, `X₁ ∩ B₂(P) = ∅`, `Ss[k].head = xs[j]`, and `Sr_props`. -/
private lemma case2_sub2b_swap_setup (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    {j : ℕ} (hjk : j < T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hex_m : ∀ (m : ℕ) (_hm : m < T.k), j < m →
      ((P.filter (fun u => decide (u ∈ T.X₁)))[m]'(by rwa [T.xs_len hP])) ∉ T.X₂) :
    let hPsw : T.swap.IsValid P := T.valid_swap hP
    let Ss := splitByX T.swap.X₁ P
    let ys := P.filter (fun u => decide (u ∈ T.swap.X₁))
    (ys[T.k - 1]'(by rw [T.swap.xs_len hPsw, swap_k]; have := T.hk4; omega) =
      ((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∧
    (∀ (r : ℕ) (hr : r ≤ T.k),
      ((Ss[r]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _))) ∉ T.X₁) ∧
    ((Ss[T.k]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) =
      (P.filter (fun u => decide (u ∈ T.X₁)))[j]'(by rw [T.xs_len hP]; omega)) ∧
    (∀ u ∈ Ss[0]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega), u ∉ T.X₁) ∧
    (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r < T.k),
      (∀ u ∈ Ss[r]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega), u ∉ T.X₁) ∧
      (∀ w, T.G.Adj ((Ss[r]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega)).getLast
        (T.swap.Ts_ne hPsw _ (List.getElem_mem _))) w →
        w ∈ Ss[r]'(by rw [T.swap.Ts_len hPsw, swap_k]; omega) ∨ w ∈ T.X₂)) := by
  have hPsw : T.swap.IsValid P := T.valid_swap hP
  have hswap_k : T.swap.k = T.k := rfl
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  let Ss := splitByX T.swap.X₁ P
  let ys := P.filter (fun u => decide (u ∈ T.swap.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hSs : Ss.length = T.k + 1 := T.swap.Ts_len hPsw
  have hys : ys.length = T.k := T.swap.xs_len hPsw
  have hk4 := T.hk4
  have hTr_notX₂ := T.case2_sub2b_Tr_notX₂ hP hdisjA hjk hbj
  have hxj_notX₂ : xs[j]'(by omega) ∉ T.X₂ := by
    intro hxj
    obtain ⟨A, B, hPeq⟩ := (T.split_consec_on_P hP hjk).1
    exact T.swap.no_consec_X₁ hP hPeq hbj hxj
  have hPsp_j : P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le j) hjk le_rfl)
  have hpost_notX₂ : ∀ u ∈ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k, u ∉ T.X₂ := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hxj_notX₂
    · have hrng_len : ((Ts.drop (j + 1)).take (T.k - (j + 1) + 1)).length =
          ((xs.drop (j + 1)).take (T.k - (j + 1))).length + 1 := by simp [hTs, hxs]; omega
      rcases (mem_interleave hrng_len u).mp hu' with ⟨S, hS, huS⟩ | hux
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hS)
        have hidx : j + 1 + t ≤ T.k := by simp [hTs] at ht; omega
        rw [List.getElem_drop] at huS
        exact hTr_notX₂ (j + 1 + t) (by omega) hidx u huS
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hux)
        have hidx : j + 1 + t < T.k := by simp [hxs] at ht; omega
        rw [List.getElem_drop]
        exact hex_m (j + 1 + t) hidx (by omega)
  let bj := (Ts[j]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))
  have hbj_ys : bj ∈ ys := (T.swap.xs_mem hPsw bj).mpr hbj
  have hys_last : ys[T.k - 1]'(by omega) = bj := by
    have hmem : ys[T.k - 1]'(by omega) ∈ T.X₂ := (T.swap.xs_mem hPsw _).mp (List.getElem_mem _)
    by_contra hne
    obtain ⟨idx, hidx, hbj_eq⟩ := List.mem_iff_getElem.mp hbj_ys
    have hlt : idx < T.k - 1 := by
      have : idx ≠ T.k - 1 := fun h => hne (by rw [← hbj_eq]; congr 1; exact h.symm)
      omega
    have hP_idx : P.idxOf bj < P.idxOf (ys[T.k - 1]'(by omega)) := by
      have hsp := (T.swap.rng_full hPsw).symm.trans (T.swap.rng_split hPsw (Nat.zero_le idx) (by omega : idx < T.swap.k) le_rfl)
      have hsp2 := T.swap.rng_split hPsw (by omega : idx + 1 ≤ T.k - 1) (by omega : T.k - 1 < T.swap.k) le_rfl
      have hidx2 : T.k - 1 + 1 = T.k := by omega
      simp only [swap_k] at hsp hsp2
      rw [hidx2] at hsp2
      have hPfull2 : P = (T.swap.rng P 0 idx ++ [ys[idx]'hidx]) ++
          (T.swap.rng P (idx + 1) (T.k - 1) ++ (ys[T.k - 1]'(by omega)) :: T.swap.rng P T.k T.k) := by
        calc P = T.swap.rng P 0 idx ++ (ys[idx]'hidx) :: T.swap.rng P (idx + 1) T.k := hsp
          _ = T.swap.rng P 0 idx ++ (ys[idx]'hidx) :: (T.swap.rng P (idx + 1) (T.k - 1) ++
                (ys[T.k - 1]'(by omega)) :: T.swap.rng P T.k T.k) := by rw [hsp2]
          _ = _ := by simp [List.append_assoc]
      exact m_idxOf_lt_of_append hP.1 hPfull2 (by rw [← hbj_eq]; simp) (by simp)
    have hmem_post : ys[T.k - 1]'(by omega) ∈ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k := by
      have hmemP : ys[T.k - 1]'(by omega) ∈ P := List.mem_toFinset.mp (hP.2.2.symm ▸ T.hX₂sub hmem)
      have hmemP' : ys[T.k - 1]'(by omega) ∈ T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
        hPsp_j ▸ hmemP
      rw [List.mem_append] at hmemP'
      rcases hmemP' with hpre | hpost
      · exfalso
        have hLne := T.rng_ne hP (Nat.zero_le j) (by omega)
        have hbj_last : (T.rng P 0 j).getLast hLne = bj := T.rng_last hP (Nat.zero_le j) (by omega)
        have hpre_eq : T.rng P 0 j = (T.rng P 0 j).dropLast ++ [bj] := by
          rw [← hbj_last]; exact (List.dropLast_append_getLast hLne).symm
        rw [hpre_eq, List.mem_append, List.mem_singleton] at hpre
        rcases hpre with hdl | heq
        · have hPdl : P = (T.rng P 0 j).dropLast ++ (bj :: (xs[j]'(by omega)) :: T.rng P (j + 1) T.k) := by
            calc P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k := hPsp_j
              _ = ((T.rng P 0 j).dropLast ++ [bj]) ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k := by rw [← hpre_eq]
              _ = _ := by simp [List.append_assoc]
          have := m_idxOf_lt_of_append hP.1 hPdl hdl List.mem_cons_self
          omega
        · exact hne heq
      · exact hpost
    exact hpost_notX₂ _ hmem_post hmem
  have hdisjB2 : ∀ r (hr : r ≤ T.k),
      (((Ss[r]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)))) ∉ T.X₁ := by
    intro r hr hm
    by_cases hrk : r = T.k
    · subst hrk
      have hlast : (Ss[T.k]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) =
          P.getLast (T.valid_ne_nil hP) := by
        have h := T.swap.rng_last hPsw (Nat.zero_le T.k) le_rfl
        have hf := T.swap.rng_full hPsw
        simp only [swap_k] at h hf
        rw [← h]; congr 1
      exact T.last_not_X₁ hP (hlast ▸ hm)
    · obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp ((T.xs_mem hP _).mpr hm)
      have ht' : t < T.k := by rw [← hxs]; exact ht
      obtain ⟨A1, B1, h1⟩ := (T.swap.split_consec_on_P hPsw (by omega : r < T.swap.k)).1
      obtain ⟨A2, B2, h2⟩ := (T.split_consec_on_P hP ht').2
      have h2' : P = A2 ++ (Ss[r]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) ::
          (Ts[t + 1]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) :: B2 := by
        dsimp only [Ts, Ss] at hteq ⊢; rw [hteq] at h2; exact h2
      have heq_y : ys[r]'(by omega) = (Ts[t + 1]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _)) :=
        m_nodup_consec_right hP.1 h1 h2'
      exact hdisjA (t + 1) (by omega) (heq_y ▸ (T.swap.xs_mem hPsw _).mp (List.getElem_mem _))
  have hSk_head : (Ss[T.k]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) = xs[j]'(by omega) := by
    obtain ⟨A1, B1, h1⟩ := (T.swap.split_consec_on_P hPsw (by omega : T.k - 1 < T.swap.k)).2
    obtain ⟨A2, B2, h2⟩ := (T.split_consec_on_P hP hjk).1
    have hidx : T.k - 1 + 1 = T.k := by omega
    have h1' : P = A1 ++ bj :: (Ss[T.k]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) :: B1 := by
      have h1a : P = A1 ++ (ys[T.k - 1]'(by omega)) ::
          (Ss[T.k]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) :: B1 := by
        dsimp only [Ss, ys]; simpa only [hidx] using h1
      rwa [hys_last] at h1a
    exact m_nodup_consec_right hP.1 h1' h2
  have hdisjA2_lt : ∀ r (hr : r < T.k),
      ((Ss[r]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _))) ∉ T.X₁ := by
    intro r hr hm
    by_cases hr0 : r = 0
    · subst hr0
      have hhd : (Ss[0]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) =
          P.head (T.valid_ne_nil hP) := by
        have h := T.swap.rng_head hPsw (Nat.zero_le T.k) le_rfl
        have hf := T.swap.rng_full hPsw
        simp only [swap_k] at h hf
        rw [← h]; congr 1
      exact T.head_not_X₁ hP (hhd ▸ hm)
    · obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp ((T.xs_mem hP _).mpr hm)
      have ht' : t < T.k := by rw [← hxs]; exact ht
      obtain ⟨A1, B1, h1⟩ := (T.swap.split_consec_on_P hPsw (by omega : r - 1 < T.swap.k)).2
      obtain ⟨A2, B2, h2⟩ := (T.split_consec_on_P hP ht').1
      have hidx : r - 1 + 1 = r := by omega
      have h1' : P = A1 ++ (ys[r - 1]'(by omega)) :: (xs[t]'ht) :: B1 := by
        have h1a : P = A1 ++ (ys[r - 1]'(by omega)) ::
            (Ss[r]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) :: B1 := by
          dsimp only [Ss, ys]; simpa only [hidx] using h1
        rwa [← hteq] at h1a
      have heq_y : ys[r - 1]'(by omega) = (Ts[t]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)) :=
        m_nodup_consec_left hP.1 h1' h2
      have hbt : (Ts[t]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _)) ∈ T.X₂ :=
        heq_y ▸ (T.swap.xs_mem hPsw _).mp (List.getElem_mem _)
      have htj : t = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact T.X₂_inter_tails_unique hP hlt (by omega) hbt hbj
        · exact T.X₂_inter_tails_unique hP hgt (by omega) hbj hbt
      subst htj
      have heq_idx : ys[r - 1]'(by omega) = ys[T.k - 1]'(by omega) := heq_y.trans hys_last.symm
      have := (List.Nodup.getElem_inj_iff (T.swap.xs_nodup hPsw)).mp heq_idx
      omega
  have ⟨_, hS0_notX₁, _⟩ := T.swap.front_clique_and_iso_of_X₂_disj_tails hPsw hdisjB2
  have hSr_props : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrk : r < T.k),
      (∀ u ∈ Ss[r]'(by omega), u ∉ T.X₁) ∧
      (∀ w, T.G.Adj ((Ss[r]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _))) w →
        w ∈ Ss[r]'(by omega) ∨ w ∈ T.X₂) := by
    intro r hr1 hrk
    obtain ⟨Prot, hProt, h0rot, htails⟩ := T.swap.front_rotate_of_X₂_disj_tails hPsw hdisjB2 hr1 hrk
    have hProt_len : (splitByX T.swap.X₁ Prot).length = T.k + 1 := T.swap.Ts_len hProt
    have hdisj_rot : ∀ t (ht : t ≤ T.swap.k),
        (((splitByX T.swap.X₁ Prot)[t]'(by rw [T.swap.Ts_len hProt]; omega)).getLast
          (T.swap.Ts_ne hProt _ (List.getElem_mem _))) ∉ T.swap.X₂ := by
      intro t ht
      rcases htails t ht with h1 | ⟨s, _, hsr, h2⟩ | ⟨s, _, hsk, h3⟩
      · exact hS0_notX₁ _ h1
      · rw [h2]; exact hdisjA2_lt s (by omega)
      · rw [h3]; exact hdisjB2 s hsk
    have ⟨_, hnotX₁_rot, hiso_rot⟩ := T.swap.front_clique_and_iso_of_X₂_disj_tails hProt hdisj_rot
    refine ⟨fun u hu => hnotX₁_rot u (by rw [h0rot, List.mem_reverse]; exact hu), fun w hadj => ?_⟩
    by_cases hlen1 : (Ss[r]'(by omega)).length = 1
    · exact Or.inr (T.hno_noniso_sing₂ P hP.1 hP.2.1 hP.2.2 _ (List.getElem_mem _) hlen1 _ (List.getLast_mem _) w hadj)
    · have hr_lt : r < Ss.length := by omega
      have hlen2 : 2 ≤ (Ss[r]'hr_lt).length := by
        have := List.length_pos_of_ne_nil (T.swap.Ts_ne hPsw _ (List.getElem_mem hr_lt)); omega
      have hlast_ne : (Ss[r]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) ≠
          ((splitByX T.swap.X₁ Prot)[0]'(by omega)).getLast (T.swap.Ts_ne hProt _ (List.getElem_mem _)) := by
        simp only [h0rot, List.getLast_reverse]
        exact (ak3_head_ne_getLast _ (T.swap.Ts_nodup hPsw _) hlen2).symm
      rcases hiso_rot _ (by rw [h0rot, List.mem_reverse]; exact List.getLast_mem _) hlast_ne w hadj with h1 | h2
      · exact Or.inl (List.mem_reverse.mp (h0rot ▸ h1))
      · exact Or.inr h2
  exact ⟨hys_last, hdisjB2, hSk_head, hS0_notX₁, hSr_props⟩

/-- **Step 3 (Case 2 Full)**: If `X₂ ∩ A₁(P) = ∅` and `b_j ∈ X₂` (`0 ≤ j < k`), `False`. -/
private lemma case2_false (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    (hdisjA : ∀ (r : ℕ) (hr : r ≤ T.k),
      (((splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∉ T.X₂)
    {j : ℕ} (hjk : j < T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    False := by
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hk4 := T.hk4
  -- Subcase 2a: if any `xs[m] ∈ X₂` (`j < m < k`), done!
  by_cases hex_m : ∃ (m : ℕ) (hm : m < T.k), j < m ∧ xs[m]'(by omega) ∈ T.X₂
  · obtain ⟨m, hm, hjm, hxm⟩ := hex_m
    exact T.subcase2a_false hP hdisjA hjm hm hbj hxm
  push Not at hex_m
  -- Subcase 2b: use `case2_sub2b_swap_setup`!
  have hPsw : T.swap.IsValid P := T.valid_swap hP
  have hswap_k : T.swap.k = T.k := rfl
  have hrev := T.reverse_valid hP
  let Ss := splitByX T.swap.X₁ P
  let ys := P.filter (fun u => decide (u ∈ T.swap.X₁))
  have hSs : Ss.length = T.k + 1 := T.swap.Ts_len hPsw
  have hys : ys.length = T.k := T.swap.xs_len hPsw
  have hSs_unfold : (splitByX T.swap.X₁ P).length = T.k + 1 := hSs
  let bj := (Ts[j]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))
  have ⟨hys_last, hdisjB2, hSk_head, hS0_notX₁, hSr_props⟩ :=
    T.case2_sub2b_swap_setup hP hdisjA hjk hbj hex_m
  have hPsp_j : P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le j) hjk le_rfl)
  -- Split on `j = 0` vs `1 ≤ j`!
  by_cases hj0 : j = 0
  · subst hj0
    -- Every `Ss[0..k-1]` and `ys[0..k-1]` lies inside `Ts[0]`!
    have hpre_eq : T.swap.rng P 0 (T.k - 1) ++ [bj] = Ts[0]'(by omega) := by
      have h1 : P = (T.swap.rng P 0 (T.k - 1) ++ [bj]) ++ Ss[T.k]'(by omega) := by
        have h := (T.swap.rng_full hPsw).symm.trans (T.swap.rng_split hPsw (Nat.zero_le _) (by omega : T.k - 1 < T.swap.k) le_rfl)
        have hidx : T.k - 1 + 1 = T.k := by omega
        have hself : T.swap.rng P T.k T.k = Ss[T.k]'(by omega) := T.swap.rng_self hPsw le_rfl
        simp only [swap_k] at h
        rw [hidx, hself] at h
        change P = T.swap.rng P 0 (T.k - 1) ++ (ys[T.k - 1]'(by omega)) :: Ss[T.k]'(by omega) at h
        rw [hys_last] at h; simpa [List.append_assoc] using h
      have h2 : P = Ts[0]'(by omega) ++ (xs[0]'(by omega)) :: T.rng P 1 T.k := by
        simpa only [T.rng_self hP (Nat.zero_le _)] using hPsp_j
      have h1' : P = (T.swap.rng P 0 (T.k - 1) ++ [bj]) ++ (xs[0]'(by omega)) :: (Ss[T.k]'(by omega)).tail := by
        have hcons : Ss[T.k]'(by omega) = (xs[0]'(by omega)) :: (Ss[T.k]'(by omega)).tail := by
          rw [← hSk_head]; exact (List.cons_head_tail (T.swap.Ts_ne hPsw _ (List.getElem_mem _))).symm
        calc P = (T.swap.rng P 0 (T.k - 1) ++ [bj]) ++ Ss[T.k]'(by omega) := h1
          _ = _ := by rw [← hcons]
      -- Both prefixes end strictly before `xs[0]`, and `P.Nodup`!
      have hlen_eq : (T.swap.rng P 0 (T.k - 1) ++ [bj]).length = (Ts[0]'(by omega)).length := by
        have heq := h1'.symm.trans h2
        let L1 := T.swap.rng P 0 (T.k - 1) ++ [bj]
        let P_lhs := L1 ++ (xs[0]'(by omega)) :: (Ss[T.k]'(by omega)).tail
        have hP_lhs_eq : P = P_lhs := h1'
        have hx1 : P_lhs[L1.length]'(by simp [P_lhs]) = xs[0]'(by omega) := by simp [P_lhs]
        have hx2 : (Ts[0]'(by omega) ++ (xs[0]'(by omega)) :: T.rng P 1 T.k)[(Ts[0]'(by omega)).length]'(by simp) =
            xs[0]'(by omega) := by simp
        have hx2' : P_lhs[(Ts[0]'(by omega)).length]'(by dsimp only [P_lhs, L1]; rw [heq]; simp) = xs[0]'(by omega) := by
          dsimp only [P_lhs, L1]; simp only [heq]; exact hx2
        exact (List.Nodup.getElem_inj_iff (hP_lhs_eq ▸ hP.1)).mp (hx1.trans hx2'.symm)
      exact (List.append_inj (h1'.symm.trans h2) hlen_eq).1
    have hSr_sub_T0 : ∀ (r : ℕ) (hr : r < T.k), ∀ u ∈ Ss[r]'(by omega), u ∈ Ts[0]'(by omega) := by
      intro r hr u hu
      rw [← hpre_eq]
      refine List.mem_append_left _ ?_
      change u ∈ interleave ((Ss.drop 0).take (T.k - 1 - 0 + 1)) ((ys.drop 0).take (T.k - 1 - 0))
      have hlen_r : ((Ss.drop 0).take (T.k - 1 - 0 + 1)).length = ((ys.drop 0).take (T.k - 1 - 0)).length + 1 := by
        simp only [List.length_take, List.length_drop, Nat.sub_zero, hSs, hys]; omega
      refine (mem_interleave hlen_r u).mpr (Or.inl ⟨Ss[r]'(by omega), ?_, hu⟩)
      have hr_lt : r < ((Ss.drop 0).take (T.k - 1 - 0 + 1)).length := by
        simp only [List.length_take, List.length_drop, Nat.sub_zero, hSs]; omega
      have hmem : ((Ss.drop 0).take (T.k - 1 - 0 + 1))[r]'hr_lt ∈ (Ss.drop 0).take (T.k - 1 - 0 + 1) :=
        List.getElem_mem hr_lt
      simpa only [List.getElem_take, List.getElem_drop, Nat.zero_add] using hmem
    exact T.case2_j0_false hP hdisjA hSr_props hSr_sub_T0
  · -- `1 ≤ j`: `xs[0]` precedes `bj = ys[k-1]` on `P`, so `xs[0] ∈ ys[0..k-2]` → apply `subcase2a_false` on `(T.swap, P.reverse)`!
    have hx0_in_pre : xs[0]'(by omega) ∈ T.swap.rng P 0 (T.k - 1) := by
      have hP1 : P = T.swap.rng P 0 (T.k - 1) ++ bj :: Ss[T.k]'(by omega) := by
        have h := (T.swap.rng_full hPsw).symm.trans (T.swap.rng_split hPsw (Nat.zero_le _) (by omega : T.k - 1 < T.swap.k) le_rfl)
        have hidx : T.k - 1 + 1 = T.k := by omega
        have hself : T.swap.rng P T.k T.k = Ss[T.k]'(by omega) := T.swap.rng_self hPsw le_rfl
        simp only [swap_k] at h
        rw [hidx, hself] at h
        change P = T.swap.rng P 0 (T.k - 1) ++ (ys[T.k - 1]'(by omega)) :: Ss[T.k]'(by omega) at h
        rwa [hys_last] at h
      have hx0_lt : P.idxOf (xs[0]'(by omega)) < P.idxOf bj := by
        have hP2 : P = (Ts[0]'(by omega) ++ [xs[0]'(by omega)]) ++ (T.rng P 1 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k) := by
          have h1 := T.rng_split hP le_rfl (by omega : 0 < j) (by omega : j ≤ T.k)
          rw [T.rng_self hP (Nat.zero_le _)] at h1
          calc P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k := hPsp_j
            _ = (Ts[0]'(by omega) ++ (xs[0]'(by omega)) :: T.rng P 1 j) ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k := by rw [h1]
            _ = _ := by simp [List.append_assoc]
        have hbj_mem : bj ∈ T.rng P 1 j := by
          have hlast := T.rng_last hP (by omega : 1 ≤ j) (by omega)
          dsimp only [bj, Ts]; rw [← hlast]; exact List.getLast_mem _
        exact m_idxOf_lt_of_append hP.1 hP2 (by simp) (List.mem_append_left _ hbj_mem)
      have hx0P : xs[0]'(by omega) ∈ P := List.mem_toFinset.mp (hP.2.2.symm ▸ T.hX₁sub ((T.xs_mem hP _).mp (List.getElem_mem _)))
      have hx0P' : xs[0]'(by omega) ∈ T.swap.rng P 0 (T.k - 1) ++ bj :: Ss[T.k]'(by omega) := hP1 ▸ hx0P
      rw [List.mem_append] at hx0P'
      rcases hx0P' with hpre | hpost
      · exact hpre
      · exfalso
        rcases List.mem_cons.mp hpost with heq | hSk
        · rw [heq] at hx0_lt; omega
        · have hP1' : P = (T.swap.rng P 0 (T.k - 1) ++ [bj]) ++ Ss[T.k]'(by omega) := by
            calc P = T.swap.rng P 0 (T.k - 1) ++ bj :: Ss[T.k]'(by omega) := hP1
              _ = _ := by simp [List.append_assoc]
          have hbj_L : bj ∈ T.swap.rng P 0 (T.k - 1) ++ [bj] := by simp
          have hlt := m_idxOf_lt_of_append hP.1 hP1' hbj_L hSk
          omega
    have hlen_r : ((Ss.drop 0).take (T.k - 1 - 0 + 1)).length = ((ys.drop 0).take (T.k - 1 - 0)).length + 1 := by
      simp [hSs, hys]
    rcases (mem_interleave hlen_r _).mp hx0_in_pre with ⟨S, hS, hx0S⟩ | hx0y
    · exfalso
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hS
      have hrk : r < T.k := by simp [hSs] at hr; omega
      have hSr_eq : ((Ss.drop 0).take (T.k - 1 - 0 + 1))[r]'hr = Ss[r]'(by omega) := by simp
      rw [hSr_eq] at hx0S
      have hx0X₁ : xs[0]'(by omega) ∈ T.X₁ := (T.xs_mem hP _).mp (List.getElem_mem _)
      by_cases hr0 : r = 0
      · subst hr0; exact hS0_notX₁ _ hx0S hx0X₁
      · exact (hSr_props r (by omega) hrk).1 _ hx0S hx0X₁
    · obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hx0y
      have hmk1 : m < T.k - 1 := by simp [hys] at hm; omega
      have hys_m : ys[m]'(by omega) = xs[0]'(by omega) := by simpa using hmeq
      -- Apply `subcase2a_false` to `(T.swap, P.reverse)` with `j' = 0`, `m' = k - 1 - m`!
      have hrev_sw : T.swap.IsValid P.reverse := T.valid_swap hrev
      have hsp2 := T.swap.splitByX_rev hPsw
      have hseg2 : ∀ r (hr : r ≤ T.swap.k),
          (splitByX T.swap.X₁ P.reverse)[r]'(by rw [T.swap.Ts_len hrev_sw]; omega) =
            (Ss[T.k - r]'(by simp only [swap_k] at hr; omega)).reverse := fun r hr => by
        simp only [swap_k] at hr
        simp only [hsp2.1, List.getElem_map, List.getElem_reverse, hSs_unfold]; congr 2
      refine T.swap.subcase2a_false hrev_sw ?_ (j := 0) (m := T.k - 1 - m) (by omega) (by simp only [swap_k]; omega) ?_ ?_
      · intro r hr; simp only [hseg2 r hr, List.head_reverse]; simp only [swap_k] at hr; exact hdisjB2 (T.k - r) (by omega)
      · have hseg20 := hseg2 0 (Nat.zero_le _); simp only [Nat.sub_zero] at hseg20
        simp only [hseg20, List.getLast_reverse]
        change (Ss[T.k]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) ∈ T.X₁
        rw [hSk_head]
        exact (T.xs_mem hP _).mp (List.getElem_mem _)
      · have hy_rev : (P.reverse.filter (fun u => decide (u ∈ T.swap.X₁)))[T.k - 1 - m]'(by rw [T.swap.xs_len hrev_sw]; simp only [swap_k]; omega) =
            ys[m]'(by omega) := by
          simp only [hsp2.2, List.getElem_reverse, T.swap.xs_len hPsw, swap_k]; congr 1; omega
        rw [hy_rev, hys_m]; exact (T.xs_mem hP _).mp (List.getElem_mem _)

/-- **Case 3A Predicate**: `b_j ∈ X₂` and `a_i ∈ X₂` with `0 ≤ j`, `j + 2 ≤ i ≤ k`. -/
private def IsCase3A (T : TwoCompCore β) (P : List β) : Prop :=
  ∃ hP : T.IsValid P,
    ∃ (j i : ℕ) (_hj : j < T.k) (_hji : j + 2 ≤ i) (_hik : i ≤ T.k),
      (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂ ∧
      (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂

private lemma isCase3A_reverse (T : TwoCompCore β) {P : List β} (h3A : T.IsCase3A P) :
    T.IsCase3A P.reverse := by
  obtain ⟨hP, j, i, hjk, hji, hik, hbj, hai⟩ := h3A
  have hrev := T.reverse_valid hP
  have hsp := (T.splitByX_rev hP).1
  have hTs := T.Ts_len hP
  have hseg : ∀ r (hr : r ≤ T.k),
      (splitByX T.X₁ P.reverse)[T.k - r]'(by rw [T.Ts_len hrev]; omega) =
        ((splitByX T.X₁ P)[r]'(by omega)).reverse := fun r hr => by
    simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2; omega
  have h0 : 0 < i := by omega
  have hi_ne_k : T.k - i < T.k := by omega
  refine ⟨hrev, T.k - i, T.k - j, hi_ne_k, by omega, by omega, ?_, ?_⟩
  · simpa only [hseg i hik, List.getLast_reverse] using hai
  · simpa only [hseg j (by omega), List.head_reverse] using hbj

/-- **Step 4 (Case 3B → Case 3A on `T.swap`)**: If `a_i ∈ X₂` and `b_j ∈ X₂` with `1 ≤ i ≤ j < k`,
then `T.swap.IsCase3A P`! -/
private lemma case3B_to_case3A_swap (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j < T.k)
    (hai : (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    T.swap.IsCase3A P := by
  let Ts := splitByX T.X₁ P
  let xs := P.filter (fun u => decide (u ∈ T.X₁))
  let Ss := splitByX T.swap.X₁ P
  let ys := P.filter (fun u => decide (u ∈ T.swap.X₁))
  have hPsw : T.swap.IsValid P := T.valid_swap hP
  have hswap_k : T.swap.k = T.k := rfl
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hSs : Ss.length = T.k + 1 := T.swap.Ts_len hPsw
  have hys : ys.length = T.k := T.swap.xs_len hPsw
  let ai := (Ts[i]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _))
  let bj := (Ts[j]'(by omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))
  obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp ((T.swap.xs_mem hP ai).mpr hai)
  obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp ((T.swap.xs_mem hP bj).mpr hbj)
  have hp' : p < T.k := by rw [← hys]; exact hp
  have hq' : q < T.k := by rw [← hys]; exact hq
  -- Show `P.idxOf ai < P.idxOf bj`, hence `p < q`!
  have hai_lt_bj : P.idxOf ai < P.idxOf bj := by
    by_cases hij_eq : i = j
    · subst hij_eq
      have hi_lt : i < Ts.length := by omega
      have hlen2 : 2 ≤ (Ts[i]'hi_lt).length := by
        by_contra hlt
        have hlen1 : (Ts[i]'hi_lt).length = 1 := by
          have := List.length_pos_of_ne_nil (T.Ts_ne hP _ (List.getElem_mem hi_lt)); omega
        have hr2_X₁ := T.hno_noniso_sing₁ P hP.1 hP.2.1 hP.2.2 _ (List.getElem_mem hi_lt) hlen1 ai (List.head_mem _)
          T.r₂ ((T.hr₂_adj ai).mpr hai).symm
        exact T.r₂_not_X₁ hr2_X₁
      have hP1 : P = (T.rng P 0 (i - 1) ++ [xs[i - 1]'(by omega)]) ++ (Ts[i]'hi_lt ++
          if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else []) := by
        have h1 := (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le (i - 1)) (by omega : i - 1 < T.k) le_rfl)
        have hidx : i - 1 + 1 = i := by omega
        rw [hidx] at h1
        have h2 : T.rng P i T.k = Ts[i]'hi_lt ++ if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else [] := by
          simp only [hjk, ↓reduceDIte]; rw [T.rng_split hP le_rfl hjk le_rfl, T.rng_self hP (by omega)]
        calc P = T.rng P 0 (i - 1) ++ (xs[i - 1]'(by omega)) :: T.rng P i T.k := h1
          _ = T.rng P 0 (i - 1) ++ (xs[i - 1]'(by omega)) :: (Ts[i]'hi_lt ++
                if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else []) := by rw [h2]
          _ = _ := by simp [List.append_assoc]
      have hTi_sp : Ts[i]'hi_lt = [ai] ++ (Ts[i]'hi_lt).tail :=
        (List.cons_head_tail (T.Ts_ne hP _ (List.getElem_mem hi_lt))).symm
      have hbj_tail : bj ∈ (Ts[i]'hi_lt).tail := by
        have hne : ai ≠ bj := ak3_head_ne_getLast _ (T.Ts_nodup hP _) hlen2
        have hm : bj ∈ [ai] ++ (Ts[i]'hi_lt).tail := hTi_sp ▸ List.getLast_mem _
        rw [List.mem_append, List.mem_singleton] at hm
        exact hm.resolve_left hne.symm
      have hP2 : P = ((T.rng P 0 (i - 1) ++ [xs[i - 1]'(by omega)]) ++ [ai]) ++
          ((Ts[i]'hi_lt).tail ++ if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else []) := by
        calc P = (T.rng P 0 (i - 1) ++ [xs[i - 1]'(by omega)]) ++ (Ts[i]'hi_lt ++
              if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else []) := hP1
          _ = (T.rng P 0 (i - 1) ++ [xs[i - 1]'(by omega)]) ++ (([ai] ++ (Ts[i]'hi_lt).tail) ++
              if hik : i < T.k then (xs[i]'(by omega)) :: T.rng P (i + 1) T.k else []) := by rw [← hTi_sp]
          _ = _ := by simp [List.append_assoc]
      exact m_idxOf_lt_of_append hP.1 hP2 (by simp) (List.mem_append_left _ hbj_tail)
    · have hP1 : P = (T.rng P 0 i) ++ (xs[i]'(by omega)) :: T.rng P (i + 1) T.k :=
        (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le i) (by omega) le_rfl)
      have hai_L : ai ∈ T.rng P 0 i := by
        have h1 := T.rng_split hP (Nat.zero_le (i - 1)) (by omega : i - 1 < i) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        rw [hidx, T.rng_self hP (by omega)] at h1
        rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))
      have hbj_R : bj ∈ T.rng P (i + 1) T.k := by
        have h1 := T.rng_split hP (by omega : i + 1 ≤ j) hjk le_rfl
        rw [h1]; refine List.mem_append_left _ ?_
        dsimp only [bj, Ts]; rw [← T.rng_last hP (by omega : i + 1 ≤ j) (by omega)]; exact List.getLast_mem _
      exact m_idxOf_lt_of_append hP.1 hP1 hai_L (List.mem_cons_of_mem _ hbj_R)
  have hpq : p < q := by
    by_contra hge
    by_cases heq : p = q
    · have : ai = bj := by rw [← hpeq, ← hqeq]; congr 1
      rw [this] at hai_lt_bj; omega
    · have hqp : q < p := by omega
      have hP1 : P = (T.swap.rng P 0 q ++ [ys[q]'hq]) ++ T.swap.rng P (q + 1) T.k := by
        have h := (T.swap.rng_full hPsw).symm.trans (T.swap.rng_split hPsw (Nat.zero_le q) (by omega : q < T.swap.k) le_rfl)
        simp only [swap_k] at h
        simpa [ys, List.append_assoc] using h
      have hai_R : ai ∈ T.swap.rng P (q + 1) T.k := by
        have h := T.swap.rng_split hPsw (by omega : q + 1 ≤ p) (by omega : p < T.swap.k) le_rfl
        simp only [swap_k] at h
        rw [h, hpeq]; simp
      have hbj_L : bj ∈ T.swap.rng P 0 q ++ [ys[q]'hq] := by
        have hqeq' : ys[q]'hq = bj := hqeq
        rw [hqeq']; simp
      have := m_idxOf_lt_of_append hP.1 hP1 hbj_L hai_R
      omega
  -- Now `Ss[p].getLast = xs[i - 1] ∈ X₁` and `Ss[q + 1].head = xs[j] ∈ X₁`!
  have hSp_last : (Ss[p]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) ∈ T.X₁ := by
    obtain ⟨A1, B1, h1⟩ := (T.swap.split_consec_on_P hPsw (by omega : p < T.swap.k)).1
    obtain ⟨A2, B2, h2⟩ := (T.split_consec_on_P hP (by omega : i - 1 < T.k)).2
    have hidx : i - 1 + 1 = i := by omega
    have h2' : P = A2 ++ (xs[i - 1]'(by omega)) :: ai :: B2 := by simpa only [hidx] using h2
    have h1' : P = A1 ++ (Ss[p]'(by omega)).getLast (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) :: ai :: B1 := by
      dsimp only [Ss]; rwa [hpeq] at h1
    have heq := m_nodup_consec_left hP.1 h1' h2'
    rw [heq]; exact (T.xs_mem hP _).mp (List.getElem_mem _)
  have hSq1_head : (Ss[q + 1]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) ∈ T.X₁ := by
    obtain ⟨A1, B1, h1⟩ := (T.swap.split_consec_on_P hPsw (by omega : q < T.swap.k)).2
    obtain ⟨A2, B2, h2⟩ := (T.split_consec_on_P hP hjk).1
    have h1' : P = A1 ++ bj :: (Ss[q + 1]'(by omega)).head (T.swap.Ts_ne hPsw _ (List.getElem_mem _)) :: B1 := by
      dsimp only [Ss]; rwa [hqeq] at h1
    have heq := m_nodup_consec_right hP.1 h1' h2
    rw [heq]; exact (T.xs_mem hP _).mp (List.getElem_mem _)
  exact ⟨hPsw, p, q + 1, by omega, by omega, by omega, hSp_last, hSq1_head⟩

/-- **Universal `C_inner` Avoidance in Case 3A**: if `b_j ∈ X₂` and `a_i ∈ X₂` (`j + 2 ≤ i ≤ k`),
then `a_0` avoids `xs[j]`, `xs[i - 1]`, and EVERY vertex of `Ts[r]` (`j < r < i`)! -/
private lemma case3A_head0_not_adj_inner (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {j i : ℕ} (hjk : j < T.k) (hji : j + 2 ≤ i) (hik : i ≤ T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hai : (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    let Ts := splitByX T.X₁ P
    let xs := P.filter (fun u => decide (u ∈ T.X₁))
    let a0 := (Ts[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))
    ¬ T.G.Adj a0 (xs[j]'(by rw [T.xs_len hP]; omega)) ∧
    ¬ T.G.Adj a0 (xs[i - 1]'(by rw [T.xs_len hP]; omega)) ∧
    ∀ (r : ℕ) (_hr1 : j < r) (_hr2 : r < i), ∀ w ∈ Ts[r]'(by rw [T.Ts_len hP]; omega), ¬ T.G.Adj a0 w := by
  intro Ts xs a0
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hxs : xs.length = T.k := T.xs_len hP
  have hPsp1 : P = T.rng P 0 j ++ (xs[j]'(by omega)) :: T.rng P (j + 1) T.k :=
    (T.rng_full hP).symm.trans (T.rng_split hP (Nat.zero_le j) hjk le_rfl)
  have hPsp2 : T.rng P (j + 1) T.k = T.rng P (j + 1) (i - 1) ++ (xs[i - 1]'(by omega)) :: T.rng P i T.k := by
    have h := T.rng_split hP (by omega : j + 1 ≤ i - 1) (by omega : i - 1 < T.k) le_rfl
    have hidx : i - 1 + 1 = i := by omega
    rwa [hidx] at h
  let A := T.rng P 0 j
  let M := T.rng P (j + 1) (i - 1)
  let B := T.rng P i T.k
  have hAne := T.rng_ne hP (Nat.zero_le j) (by omega)
  have hMne := T.rng_ne hP (by omega : j + 1 ≤ i - 1) (by omega)
  have hBne := T.rng_ne hP hik le_rfl
  let Pouter := A ++ T.r₂ :: B
  have hPouter_ch : Pouter.IsChain T.G.Adj :=
    m_chain_app_cons (T.rng_chain hP (Nat.zero_le j) (by omega)) (T.rng_chain hP hik le_rfl) hAne hBne
      (by rw [T.rng_last hP (Nat.zero_le j) (by omega)]; exact ((T.hr₂_adj _).mpr hbj).symm)
      (by rw [T.rng_head hP hik le_rfl]; exact (T.hr₂_adj _).mpr hai)
  have hPouter_ne : Pouter ≠ [] := List.append_ne_nil_of_left_ne_nil hAne _
  have hPouter_h : Pouter.head hPouter_ne = a0 := by
    rw [List.head_append_of_ne_nil hAne, T.rng_head hP (Nat.zero_le j) (by omega)]
  let Cinn := (xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega), T.r₁])
  have hCinn_ch : Cinn.IsChain T.G.Adj := by
    have hMtail : (M ++ [xs[i - 1]'(by omega), T.r₁]).IsChain T.G.Adj :=
      m_chain_app (T.rng_chain hP (by omega) (by omega))
        (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))).symm,
          List.isChain_singleton _⟩) hMne (List.cons_ne_nil _ _)
        (by rw [T.rng_last hP (by omega) (by omega), List.head_cons]
            exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).1)
    exact isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hMne _)
      (by rw [List.head_append_of_ne_nil hMne, T.rng_head hP (by omega) (by omega)]
          exact (T.Ts_adj_xs hP (by rw [T.xs_len hP]; omega)).2) hMtail
  have hCinn_ne : Cinn ≠ [] := List.cons_ne_nil _ _
  have hCinn_cyc : T.G.Adj (Cinn.getLast hCinn_ne) (Cinn.head hCinn_ne) := by
    rw [List.head_cons, List.getLast_cons (List.append_ne_nil_of_left_ne_nil hMne _),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
    exact (T.hr₁_adj _).mpr ((T.xs_mem hP _).mp (List.getElem_mem _))
  -- Any `w ∈ Cinn` with `a0 ~ w` yields a `(P.length + 2)`-chain!
  have hno_Cinn : ∀ w ∈ Cinn, ¬ T.G.Adj a0 w := by
    intro w hw haw
    obtain ⟨C1, C2, hCeq⟩ := List.append_of_mem hw
    let Crot := w :: (C2 ++ C1)
    have hCrot_ch : Crot.IsChain T.G.Adj := by
      have hch := hCeq ▸ hCinn_ch
      have h1 : (w :: C2).IsChain T.G.Adj := isChain_of_append_r_bj hch
      by_cases hC1 : C1 = []
      · subst hC1; simpa [Crot] using h1
      · have hC1_h : C1.head hC1 = Cinn.head hCinn_ne := by simp only [hCeq, List.head_append_of_ne_nil hC1]
        have hC2_l : (w :: C2).getLast (List.cons_ne_nil _ _) = Cinn.getLast hCinn_ne := by
          simp only [hCeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have happ := m_chain_app h1 (isChain_of_append_l_bj hch) (List.cons_ne_nil _ _) hC1
          (by rw [hC2_l, hC1_h]; exact hCinn_cyc)
        simpa [Crot] using happ
    let Q := Crot.reverse ++ Pouter
    have hQch : Q.IsChain T.G.Adj :=
      m_chain_app (isChain_reverse_of hCrot_ch) hPouter_ch
        (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)) hPouter_ne
        (by rw [List.getLast_reverse, List.head_cons, hPouter_h]; exact haw.symm)
    have hCrot_perm : Crot.reverse.Perm Cinn := by
      have h1 : Crot.Perm Cinn := by
        rw [hCeq]; simpa [Crot, List.cons_append] using List.perm_append_comm (l₁ := w :: C2) (l₂ := C1)
      exact (List.reverse_perm Crot).trans h1
    have hperm : Q.Perm (T.r₁ :: T.r₂ :: P) := by
      rw [hPsp1, hPsp2]
      have hCinn_p : Cinn.Perm (T.r₁ :: (xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) := by
        calc Cinn = (xs[j]'(by omega)) :: ((M ++ [xs[i - 1]'(by omega)]) ++ [T.r₁]) := by simp [Cinn, List.append_assoc]
          _ ~ (xs[j]'(by omega)) :: ([T.r₁] ++ (M ++ [xs[i - 1]'(by omega)])) :=
              List.Perm.cons _ List.perm_append_comm
          _ ~ T.r₁ :: (xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)]) := List.Perm.swap _ _ _
      calc Q ~ Cinn ++ Pouter := List.Perm.append_right Pouter hCrot_perm
        _ ~ (T.r₁ :: (xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ (A ++ T.r₂ :: B) :=
            List.Perm.append_right Pouter hCinn_p
        _ = T.r₁ :: (((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ (A ++ T.r₂ :: B)) := rfl
        _ ~ T.r₁ :: (A ++ (((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ T.r₂ :: B)) := by
            refine List.Perm.cons T.r₁ ?_
            calc ((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ (A ++ T.r₂ :: B)
                ~ (A ++ T.r₂ :: B) ++ ((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) := List.perm_append_comm
              _ = A ++ (T.r₂ :: B ++ ((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)]))) := List.append_assoc _ _ _
              _ ~ A ++ (((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ T.r₂ :: B) :=
                  List.Perm.append_left A List.perm_append_comm
        _ ~ T.r₁ :: (A ++ (T.r₂ :: (((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ B))) :=
            List.Perm.cons T.r₁ (List.Perm.append_left A List.perm_middle)
        _ ~ T.r₁ :: T.r₂ :: (A ++ (((xs[j]'(by omega)) :: (M ++ [xs[i - 1]'(by omega)])) ++ B)) :=
            List.Perm.cons T.r₁ List.perm_middle
        _ = T.r₁ :: T.r₂ :: (A ++ (xs[j]'(by omega)) :: (M ++ (xs[i - 1]'(by omega)) :: B)) := by
            simp [List.append_assoc]
    exact T.contradict_of_perm12 hP hQch hperm
  refine ⟨hno_Cinn _ List.mem_cons_self,
    hno_Cinn _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), fun r hr1 hr2 w hw => ?_⟩
  refine hno_Cinn w (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  have hlen_M : ((Ts.drop (j + 1)).take (i - 1 - (j + 1) + 1)).length =
      ((xs.drop (j + 1)).take (i - 1 - (j + 1))).length + 1 := by simp [hTs, hxs]; omega
  refine (mem_interleave hlen_M w).mpr (Or.inl ⟨Ts[r]'(by omega), ?_, hw⟩)
  have hmem : ((Ts.drop (j + 1)).take (i - 1 - (j + 1) + 1))[r - (j + 1)]'(by simp [hTs]; omega) ∈
      (Ts.drop (j + 1)).take (i - 1 - (j + 1) + 1) := List.getElem_mem _
  have heq : ((Ts.drop (j + 1)).take (i - 1 - (j + 1) + 1))[r - (j + 1)]'(by simp [hTs]; omega) = Ts[r]'(by omega) := by
    simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  rwa [heq] at hmem

/-- **Step 5a (`j = 0` or `i = k` kill)**: In EVERY `IsCase3A` path `P`, `1 ≤ j` and `i < k`! -/
private lemma case3A_no_boundary (T : TwoCompCore β) {P : List β} (hP : T.IsValid P)
    {j i : ℕ} (hjk : j < T.k) (hji : j + 2 ≤ i) (hik : i ≤ T.k)
    (hbj : (((splitByX T.X₁ P)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂)
    (hai : (((splitByX T.X₁ P)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂) :
    1 ≤ j ∧ i < T.k := by
  classical
  have hno_zero : ∀ (Q : List β) (hQ : T.IsValid Q) (i' : ℕ) (hi'2 : 2 ≤ i') (hi'k : i' ≤ T.k),
      (((splitByX T.X₁ Q)[0]'(by rw [T.Ts_len hQ]; omega)).getLast (T.Ts_ne hQ _ (List.getElem_mem _))) ∈ T.X₂ →
      (((splitByX T.X₁ Q)[i']'(by rw [T.Ts_len hQ]; omega)).head (T.Ts_ne hQ _ (List.getElem_mem _))) ∈ T.X₂ →
      False := by
    intro Q hQ i' hi'2 hi'k hb0' hai'
    let Ts := splitByX T.X₁ Q
    let xs := Q.filter (fun u => decide (u ∈ T.X₁))
    have hTs : Ts.length = T.k + 1 := T.Ts_len hQ
    have hxs : xs.length = T.k := T.xs_len hQ
    have hk4 := T.hk4
    let T0 := Ts[0]'(by omega)
    have hT0ne : T0 ≠ [] := T.Ts_ne hQ _ (List.getElem_mem _)
    let b0 := T0.getLast hT0ne
    -- Rule out `|T0| = 1`: `a0` misses both `xs[0]` and `xs[i' - 1]`.
    by_cases hlen1 : T0.length = 1
    · let a0 := T0.head hT0ne
      have ⟨hno0, hnoi, _⟩ := T.case3A_head0_not_adj_inner hQ (by omega) hi'2 hi'k hb0' hai'
      have hge := T.cut_ge_k (A := {a0}) (S := (T.X₁.erase (xs[0]'(by omega))).erase (xs[i' - 1]'(by omega)))
        (Finset.singleton_nonempty a0)
        (fun hm => T.Ts_not_r₁ hQ (List.getElem_mem _) (List.head_mem hT0ne) (Finset.mem_singleton.mp hm).symm)
        (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (Finset.disjoint_singleton_left.mpr fun hm =>
          T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem hT0ne) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (fun u hu w huw => by
          rw [Finset.mem_singleton.mp hu] at huw
          have hwX := T.hno_noniso_sing₁ Q hQ.1 hQ.2.1 hQ.2.2 T0 (List.getElem_mem _) hlen1 a0 (List.head_mem hT0ne) w huw
          exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hnoi (h ▸ huw), Finset.mem_erase.mpr ⟨fun h => hno0 (h ▸ huw), hwX⟩⟩))
      have hne_x : xs[i' - 1]'(by omega) ≠ xs[0]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff (T.xs_nodup hQ)).mp h; omega
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_x, (T.xs_mem hQ _).mp (List.getElem_mem _)⟩),
        Finset.card_erase_of_mem ((T.xs_mem hQ _).mp (List.getElem_mem _)), T.hX₁card] at hge; omega
    have hT02 : 2 ≤ T0.length := by have := List.length_pos_of_ne_nil hT0ne; omega
    -- Base independent set `Base := (I_R Q).erase b0` (size `k + 1`, disjoint from `X₂`!).
    have hTsQ : (splitByX T.X₁ Q).length = T.k + 1 := T.Ts_len hQ
    have ⟨_, _, hcardI, hindI⟩ := T.I_R_spec hQ
    have hb0I : b0 ∈ T.I_R hQ := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    let Base := (T.I_R hQ).erase b0
    have hcardB : Base.card = T.k + 1 := by rw [Finset.card_erase_of_mem hb0I, hcardI]; omega
    have hBase_ind : T.G.IsIndepSet (Base : Set β) := fun x hx y hy =>
      hindI (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
    have hr₂_notB : T.r₂ ∉ Base := by
      intro hm; rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hm) with h1 | h2
      · exact T.hr_ne h1.symm
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
        exact T.Ts_not_r₂ hQ (List.getElem_mem r.2) (List.getLast_mem _) hr
    have hBase_disjX₂ : Disjoint Base T.X₂ := Finset.disjoint_left.mpr fun u hu huX₂ => by
      have ⟨hub0, huI⟩ := Finset.mem_erase.mp hu
      rcases Finset.mem_insert.mp huI with rfl | hu'
      · exact T.r₁_not_X₂ huX₂
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu'
        have hr0 : r.1 ≠ 0 := fun h => hub0 (by simp only [b0, T0, Ts, h])
        exact T.X₂_inter_tails_unique hQ (j₁ := 0) (j₂ := r.1) (by omega) (by omega) hb0' huX₂
    -- Properties of every `u ∈ InA(T0)`:
    let InA : β → Prop := fun u =>
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain T.G.Adj ∧
        (∀ x, x ∈ H ↔ x ∈ T0) ∧ H.head hHne = u ∧ H.getLast hHne = b0
    have hInA_props : ∀ u, InA u → u ∈ T0 ∧ u ≠ b0 ∧ u ∉ T.X₂ ∧ u ∉ Base ∧
        (∀ w ∈ Base, ¬ T.G.Adj u w) ∧
        ¬ T.G.Adj u (xs[0]'(by omega)) ∧ ¬ T.G.Adj u (xs[i' - 1]'(by omega)) := by
      rintro u ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      have huT : u ∈ T0 := (hHmem u).mp (hHh ▸ List.head_mem hHne)
      have hHlen : H.length = T0.length := by
        have h1 := List.toFinset_card_of_nodup hHnd
        have h2 : T0.toFinset.card = T0.length := List.toFinset_card_of_nodup (T.Ts_nodup hQ (i := 0) (by omega))
        have heq : H.toFinset = T0.toFinset := by ext x; simp [hHmem]
        rw [heq] at h1; omega
      have hub : u ≠ b0 := fun h => ak3_head_ne_getLast hHne hHnd (by omega) (hHh.trans (h.trans hHl.symm))
      let Qu := interleave (H :: Ts.tail) xs
      have hresU : T.IsValid Qu ∧ splitByX T.X₁ Qu = H :: Ts.tail ∧ Qu.filter (fun v => decide (v ∈ T.X₁)) = xs :=
        T.replace_front hQ hHne hHnd hHch hHmem hHl
      obtain ⟨hQu, hTsu, hxsu⟩ := hresU
      have h0u : (splitByX T.X₁ Qu)[0]'(by rw [T.Ts_len hQu]; omega) = H := by simp [hTsu]
      have hgtu : ∀ r (hr1 : 1 ≤ r) (hr : r ≤ T.k),
          (splitByX T.X₁ Qu)[r]'(by rw [T.Ts_len hQu]; omega) = Ts[r]'(by omega) := by
        intro r hr1 hr
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        simp only [hTsu, List.getElem_cons_succ, List.getElem_tail]
      have huX₂ : u ∉ T.X₂ := by have h := T.head0_not_X₂ hQu; simpa only [h0u, hHh] using h
      have hu_notB : u ∉ Base := by
        intro hm; have ⟨_, huI⟩ := Finset.mem_erase.mp hm
        rcases Finset.mem_insert.mp huI with h1 | hu'
        · exact T.Ts_not_r₁ hQ (List.getElem_mem _) huT h1
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hu'
          by_cases hr0 : r.1 = 0
          · exact hub (hr.symm.trans (by simp only [b0, T0, Ts, hr0]))
          · exact T.Ts_pair_disj hQ (by omega) r.2 (Ne.symm hr0) huT (hr ▸ List.getLast_mem _)
      have hu_noB : ∀ w ∈ Base, ¬ T.G.Adj u w := by
        intro w hw hadj
        have ⟨hwb0, hwI⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwI with rfl | hw'
        · exact T.Ts_not_X₁ (List.getElem_mem _) huT ((T.hr₁_adj _).mp hadj.symm)
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw'
          have hr0 : r.1 ≠ 0 := fun h => hwb0 (by simp only [b0, T0, Ts, h])
          have hno := T.not_adj_head0_last_pos hQu (j := r.1) (by omega) (by omega)
          simp only [h0u, hHh, hgtu r.1 (by omega) (by omega)] at hno
          exact hno hadj
      have ⟨hno0, hnoi, _⟩ := T.case3A_head0_not_adj_inner hQu (by omega) hi'2 hi'k
        (by simp only [h0u, hHl]; exact hb0')
        (by simp only [hgtu i' (by omega) hi'k]; exact hai')
      simp only [h0u, hHh, hxsu] at hno0 hnoi
      exact ⟨huT, hub, huX₂, hu_notB, hu_noB, hno0, hnoi⟩
    -- (1) `InA` is a clique!
    have hInA_clq : ∀ u v : β, u ≠ v → InA u → InA v → T.G.Adj u v := by
      intro u v huv hAu hAv; by_contra hn
      have ⟨huT, _, huX₂, huB, huNoB, _, _⟩ := hInA_props u hAu
      have ⟨hvT, _, hvX₂, hvB, hvNoB, _, _⟩ := hInA_props v hAv
      have hJind : T.G.IsIndepSet ((insert u (insert v Base) : Finset β) : Set β) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hxv | hxB <;> rcases hy with hyu | hyv | hyB
        · exact hxy (hxu.trans hyu.symm)
        · exact hn (hxu ▸ hyv ▸ hadj)
        · exact huNoB y hyB (hxu ▸ hadj)
        · exact hn (hxv ▸ hyu ▸ hadj.symm)
        · exact hxy (hxv.trans hyv.symm)
        · exact hvNoB y hyB (hxv ▸ hadj)
        · exact huNoB x hxB (hyu ▸ hadj.symm)
        · exact hvNoB x hxB (hyv ▸ hadj.symm)
        · exact hBase_ind hxB hyB hxy hadj
      have hle := T.indep_card_le_of_disj_X₂
        (fun hm => by
          simp only [Finset.mem_insert] at hm
          rcases hm with h1 | h2 | h3
          · exact T.Ts_not_r₂ hQ (List.getElem_mem _) huT h1.symm
          · exact T.Ts_not_r₂ hQ (List.getElem_mem _) hvT h2.symm
          · exact hr₂_notB h3)
        (Finset.disjoint_insert_left.mpr ⟨huX₂, Finset.disjoint_insert_left.mpr ⟨hvX₂, hBase_disjX₂⟩⟩) hJind
      rw [Finset.card_insert_of_notMem (by simp [huv, huB]), Finset.card_insert_of_notMem hvB, hcardB] at hle; omega
    -- (2) Every `u ∈ InA` has ALL neighbors inside `T0 ∪ X₁`!
    have hInA_iso : ∀ u, InA u → ∀ w, T.G.Adj u w → w ∈ T0 ∨ w ∈ T.X₁ := by
      intro u hAu w huw
      by_contra hnot; push Not at hnot; obtain ⟨hwT0, hwX₁⟩ := hnot
      have ⟨huT, _, huX₂, huB, huNoB, _, _⟩ := hInA_props u hAu
      obtain ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩ := hAu
      let Qu := interleave (H :: Ts.tail) xs
      have hresU : T.IsValid Qu ∧ splitByX T.X₁ Qu = H :: Ts.tail ∧ Qu.filter (fun v => decide (v ∈ T.X₁)) = xs :=
        T.replace_front hQ hHne hHnd hHch hHmem hHl
      obtain ⟨hQu, hTsu, _⟩ := hresU
      let Tsu := splitByX T.X₁ Qu
      let xsu := Qu.filter (fun v => decide (v ∈ T.X₁))
      have h0u : Tsu[0]'(by rw [T.Ts_len hQu]; omega) = H := by simp [Tsu, hTsu]
      have hgtu : ∀ r (hr1 : 1 ≤ r) (hr : r ≤ T.k),
          Tsu[r]'(by rw [T.Ts_len hQu]; omega) = Ts[r]'(by omega) := by
        intro r hr1 hr
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        simp only [Tsu, hTsu, List.getElem_cons_succ, List.getElem_tail]
      have hu_head : (Tsu[0]'(by rw [T.Ts_len hQu]; omega)).head (T.Ts_ne hQu _ (List.getElem_mem _)) = u := by
        simp only [h0u, hHh]
      by_cases hwQ : w ∈ Qu
      · have hQeq := (interleave_splitByX T.X₁ Qu).symm
        rcases (mem_interleave (splitByX_length T.X₁ Qu) w).mp (hQeq ▸ hwQ) with ⟨S, hS, hwS⟩ | hwxs
        · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hS
          have hTsu_len : Tsu.length = T.k + 1 := T.Ts_len hQu
          have hTsu_len' : (splitByX T.X₁ Qu).length = T.k + 1 := hTsu_len
          by_cases hr0 : r = 0
          · subst hr0; exact hwT0 ((hHmem w).mp (h0u ▸ hwS))
          · -- Take the FIRST neighbor `z` of `u` along `Ts[r]`!
            have hno_h : ¬ T.G.Adj u ((Tsu[r]'hr).head (T.Ts_ne hQu _ (List.getElem_mem hr))) :=
              hu_head ▸ T.heads_nonadj hQu (i := 0) (j := r) (by omega) (by omega)
            have hno_l : ¬ T.G.Adj u ((Tsu[r]'hr).getLast (T.Ts_ne hQu _ (List.getElem_mem hr))) :=
              hu_head ▸ T.not_adj_head0_last_pos hQu (j := r) (by omega) (by omega)
            obtain ⟨Lr, Rr, z, hLrne, hRrne, hTreq, huz, hLr_no, _, _, _, _, _, _⟩ :=
              m_list_first_adj_split (T.Ts_ne hQu _ (List.getElem_mem hr)) (T.Ts_chain hQu hr) hno_h hno_l ⟨w, hwS, huw⟩
            let TsZ := Lr.reverse :: (((Tsu.drop 1).take (r - 1)).reverse.map List.reverse ++
              ((Tsu[0]'(by omega)).reverse ++ z :: Rr) :: Tsu.drop (r + 1))
            let xsZ := (xsu.take r).reverse ++ xsu.drop r
            let Qz := interleave TsZ xsZ
            have hresZ : T.IsValid Qz ∧ splitByX T.X₁ Qz = TsZ ∧ Qz.filter (fun v => decide (v ∈ T.X₁)) = xsZ :=
              T.rewire_head0_int hQu (by omega) (by omega) hLrne hRrne hTreq (hu_head.symm ▸ huz)
            obtain ⟨hQz, hTsz, _⟩ := hresZ
            let ur := Lr.getLast hLrne
            have h0z : (splitByX T.X₁ Qz)[0]'(by rw [T.Ts_len hQz]; omega) = Lr.reverse := by simp [hTsz, TsZ]
            have hur_head : ((splitByX T.X₁ Qz)[0]'(by rw [T.Ts_len hQz]; omega)).head (T.Ts_ne hQz _ (List.getElem_mem _)) = ur := by
              simp only [h0z, List.head_reverse]; rfl
            have hur_notX₂ : ur ∉ T.X₂ := by have h := T.head0_not_X₂ hQz; rwa [hur_head] at h
            have hur_Tr : ur ∈ Ts[r]'(by omega) := by
              have hm : ur ∈ Tsu[r]'hr := hTreq ▸ List.mem_append_left _ (List.getLast_mem hLrne)
              rwa [hgtu r (by omega) (by omega)] at hm
            have hur_ne_u : ur ≠ u := fun h =>
              T.Ts_pair_disj hQ (by omega) (by omega) (by omega : r ≠ 0) hur_Tr (h ▸ huT)
            have hur_notB : ur ∉ Base := by
              intro hm; have ⟨_, hurI⟩ := Finset.mem_erase.mp hm
              rcases Finset.mem_insert.mp hurI with h1 | hur'
              · exact T.Ts_not_r₁ hQ (List.getElem_mem _) hur_Tr h1
              · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hur'
                by_cases hsr : s.1 = r
                · have hbr : ur = Rr.getLast hRrne := by
                    have h1 : (Ts[r]'(by omega)).getLast (T.Ts_ne hQ _ (List.getElem_mem _)) = Rr.getLast hRrne := by
                      have h2 : Ts[r]'(by omega) = Lr ++ z :: Rr := (hgtu r (by omega) (by omega)).symm.trans hTreq
                      simp only [h2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRrne]
                    rw [← h1, ← hs]; simp only [Ts, hsr]
                  have hnd := List.nodup_append.mp (hTreq ▸ T.Ts_nodup hQu hr)
                  exact hnd.2.2 ur (List.getLast_mem hLrne) ur (List.mem_cons_of_mem _ (hbr ▸ List.getLast_mem hRrne)) rfl
                · exact T.Ts_pair_disj hQ (by omega) s.2 (Ne.symm hsr) hur_Tr (hs ▸ List.getLast_mem _)
            have hmid_len : ((Tsu.drop 1).take (r - 1)).length = r - 1 := by simp [hTsu_len]; omega
            have hseg_r : (splitByX T.X₁ Qz)[r]'(by rw [T.Ts_len hQz]; omega) = H.reverse ++ z :: Rr := by
              have h1 : (splitByX T.X₁ Qz)[r]'(by rw [T.Ts_len hQz]; omega) =
                  TsZ[(r - 1) + 1]'(by simp [TsZ, hTsu_len]; omega) := by
                simp only [hTsz]; congr 1; omega
              rw [h1, List.getElem_cons_succ, List.getElem_append_right (by simp)]
              have hidx : r - 1 - (((Tsu.drop 1).take (r - 1)).reverse.map List.reverse).length = 0 := by
                simp [hTsu_len]; omega
              simp only [hidx, List.getElem_cons_zero, h0u]
            have hur_noB : ∀ y ∈ Base, ¬ T.G.Adj ur y := by
              intro y hy hadj
              have ⟨hyb0, hyI⟩ := Finset.mem_erase.mp hy
              rcases Finset.mem_insert.mp hyI with rfl | hy'
              · exact T.Ts_not_X₁ (List.getElem_mem _) hur_Tr ((T.hr₁_adj _).mp hadj.symm)
              · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy'
                have hs0 : s.1 ≠ 0 := fun h => hyb0 (by simp only [b0, T0, Ts, h])
                by_cases hsr : s.1 < r
                · have hno := T.heads_nonadj hQz (i := 0) (j := r - s.1) (by omega) (by omega)
                  rw [hur_head] at hno
                  have hseg : (splitByX T.X₁ Qz)[r - s.1]'(by rw [T.Ts_len hQz]; omega) =
                      (Ts[s.1]'(by omega)).reverse := by
                    have h1 : (splitByX T.X₁ Qz)[r - s.1]'(by rw [T.Ts_len hQz]; omega) =
                        TsZ[(r - s.1 - 1) + 1]'(by simp [TsZ, hTsu_len]; omega) := by
                      simp only [hTsz]; congr 1; omega
                    rw [h1, List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
                    simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, List.getElem_drop, hmid_len]
                    have hidx : 1 + (r - 1 - 1 - (r - s.1 - 1)) = s.1 := by omega
                    simp only [hidx, hgtu s.1 (by omega) (by omega)]
                  have hhd : ((splitByX T.X₁ Qz)[r - s.1]'(by rw [T.Ts_len hQz]; omega)).head (T.Ts_ne hQz _ (List.getElem_mem _)) =
                      (Ts[s.1]'(by omega)).getLast (T.Ts_ne hQ _ (List.getElem_mem _)) := by
                    simp only [hseg, List.head_reverse]
                  exact hno (by rw [hhd]; exact hadj)
                · have hno := T.not_adj_head0_last_pos hQz (j := s.1) (by omega) (by omega)
                  rw [hur_head] at hno
                  by_cases hseq : s.1 = r
                  · have htl : ((splitByX T.X₁ Qz)[s.1]'(by rw [T.Ts_len hQz]; omega)).getLast (T.Ts_ne hQz _ (List.getElem_mem _)) =
                        (Ts[s.1]'(by omega)).getLast (T.Ts_ne hQ _ (List.getElem_mem _)) := by
                      have h1 : (splitByX T.X₁ Qz)[s.1]'(by rw [T.Ts_len hQz]; omega) = H.reverse ++ z :: Rr := by
                        rw [show (splitByX T.X₁ Qz)[s.1]'(by rw [T.Ts_len hQz]; omega) =
                            (splitByX T.X₁ Qz)[r]'(by rw [T.Ts_len hQz]; omega) by congr 1]
                        exact hseg_r
                      have h2 := hgtu r (by omega) (by omega)
                      have h3 : Ts[s.1]'(by omega) = Lr ++ z :: Rr := by
                        rw [show Ts[s.1]'(by omega) = Ts[r]'(by omega) by congr 1, ← h2]; exact hTreq
                      simp only [h1, h3, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hRrne]
                    exact hno (by rw [htl]; exact hadj)
                  · have hseg : (splitByX T.X₁ Qz)[s.1]'(by rw [T.Ts_len hQz]; omega) = Ts[s.1]'(by omega) := by
                      have h1 : (splitByX T.X₁ Qz)[s.1]'(by rw [T.Ts_len hQz]; omega) =
                          TsZ[(s.1 - 1) + 1]'(by simp [TsZ, hTsu_len]; omega) := by
                        simp only [hTsz]; congr 1; omega
                      rw [h1, List.getElem_cons_succ, List.getElem_append_right (by simp; omega)]
                      let tailZ := ((Tsu[0]'(by omega)).reverse ++ z :: Rr) :: Tsu.drop (r + 1)
                      have h2 : tailZ[s.1 - 1 - (((Tsu.drop 1).take (r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTsu_len]; omega) =
                          tailZ[(s.1 - r - 1) + 1]'(by simp [tailZ, hTsu_len]; omega) := by
                        congr 1; simp; omega
                      change tailZ[s.1 - 1 - (((Tsu.drop 1).take (r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTsu_len]; omega) = _
                      rw [h2]; dsimp only [tailZ]; rw [List.getElem_cons_succ, List.getElem_drop]
                      have hidx : r + 1 + (s.1 - r - 1) = s.1 := by omega
                      simp only [hidx, hgtu s.1 (by omega) (by omega)]
                    exact hno (by simpa only [hseg] using hadj)
            have hJind : T.G.IsIndepSet ((insert u (insert ur Base) : Finset β) : Set β) := by
              intro x hx y hy hxy hadj
              simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
              rcases hx with hxu | hxur | hxB <;> rcases hy with hyu | hyur | hyB
              · exact hxy (hxu.trans hyu.symm)
              · exact hLr_no ur (List.getLast_mem hLrne) (hxu ▸ hyur ▸ hadj)
              · exact huNoB y hyB (hxu ▸ hadj)
              · exact hLr_no ur (List.getLast_mem hLrne) (hxur ▸ hyu ▸ hadj.symm)
              · exact hxy (hxur.trans hyur.symm)
              · exact hur_noB y hyB (hxur ▸ hadj)
              · exact huNoB x hxB (hyu ▸ hadj.symm)
              · exact hur_noB x hxB (hyur ▸ hadj.symm)
              · exact hBase_ind hxB hyB hxy hadj
            have hle := T.indep_card_le_of_disj_X₂
              (fun hm => by
                simp only [Finset.mem_insert] at hm
                rcases hm with h1 | h2 | h3
                · exact T.Ts_not_r₂ hQ (List.getElem_mem _) huT h1.symm
                · exact T.Ts_not_r₂ hQ (List.getElem_mem _) hur_Tr h2.symm
                · exact hr₂_notB h3)
              (Finset.disjoint_insert_left.mpr ⟨huX₂, Finset.disjoint_insert_left.mpr ⟨hur_notX₂, hBase_disjX₂⟩⟩) hJind
            rw [Finset.card_insert_of_notMem (by simp [hur_ne_u.symm, huB]),
              Finset.card_insert_of_notMem hur_notB, hcardB] at hle; omega
        · exact hwX₁ ((T.xs_mem hQu w).mp hwxs)
      · exact T.not_adj_head0_ext hQu hwQ (by rw [hu_head]; exact huw)
    -- (3) `cap_boundary` gives `S = insert z_star ((X₁.erase xs[0]).erase xs[i'-1])` of size `≤ k - 1 < k`!
    obtain ⟨z_star, hzT0, hz_notA, hz_cap⟩ :=
      m_cap_boundary hT0ne (T.Ts_nodup hQ _) (T.Ts_chain hQ _) hT02 hInA_clq
    let Afs := T0.toFinset.filter InA
    have hAne : Afs.Nonempty := ⟨T0.head hT0ne,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hT0ne),
        ⟨T0, hT0ne, T.Ts_nodup hQ _, T.Ts_chain hQ _, fun _ => Iff.rfl, rfl, rfl⟩⟩⟩
    let S := insert z_star ((T.X₁.erase (xs[0]'(by omega))).erase (xs[i' - 1]'(by omega)))
    have hge := T.cut_ge_k (S := S) hAne
      (fun hm => T.Ts_not_r₁ hQ (List.getElem_mem _) (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1) rfl)
      (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ hQ (List.getElem_mem _) hzT0 ∘ Eq.symm)
        (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
      (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ hQ (List.getElem_mem _) hzT0 ∘ Eq.symm)
        (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
      (Finset.disjoint_left.mpr fun u hu hS => by
        have ⟨huT, huA⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact hz_notA huA
        · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp huT)
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
      (fun u hu w huw => by
        have ⟨_, huA⟩ := Finset.mem_filter.mp hu
        rcases hInA_iso u huA w huw with hwT | hwX
        · rcases hz_cap u huA w hwT huw with hwA | hwz
          · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwT, hwA⟩)
          · rw [hwz]; exact Or.inr (Finset.mem_insert_self _ _)
        · have ⟨_, _, _, _, _, hno0, hnoi⟩ := hInA_props u huA
          exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => by rw [h] at huw; exact hnoi huw,
              Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hno0 huw, hwX⟩⟩)))
    have hne_x : xs[i' - 1]'(by omega) ≠ xs[0]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff (T.xs_nodup hQ)).mp h; omega
    have hScard : S.card ≤ T.k - 1 := by
      have h1 : S.card ≤ ((T.X₁.erase (xs[0]'(by omega))).erase (xs[i' - 1]'(by omega))).card + 1 :=
        Finset.card_insert_le _ _
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_x, (T.xs_mem hQ _).mp (List.getElem_mem _)⟩),
        Finset.card_erase_of_mem ((T.xs_mem hQ _).mp (List.getElem_mem _)), T.hX₁card] at h1; omega
    omega
  constructor
  · by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact hno_zero P hP i (by omega) hik hbj hai
  · by_contra hge
    have hik_eq : i = T.k := by omega
    subst hik_eq
    have hrev := T.reverse_valid hP
    have hsp := (T.splitByX_rev hP).1
    have hTs := T.Ts_len hP
    have hseg : ∀ r (hr : r ≤ T.k),
        (splitByX T.X₁ P.reverse)[T.k - r]'(by rw [T.Ts_len hrev]; omega) =
          ((splitByX T.X₁ P)[r]'(by omega)).reverse := fun r hr => by
      simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2; omega
    have hsegk := hseg T.k le_rfl; simp only [Nat.sub_self] at hsegk
    refine hno_zero P.reverse hrev (T.k - j) (by omega) (by omega) ?_ ?_
    · simpa only [hsegk, List.getLast_reverse] using hai
    · simpa only [hseg j (by omega), List.head_reverse] using hbj

/-! #### Step 5b: Case 3A Closure via `Case3ABridge` Minimizer & Checkmate -/

/-- A Case 3A valid path `P` equipped with interior markers `(j₀, i₀)` (`1 ≤ j₀, j₀ + 2 ≤ i₀ < k`)
and a front-to-interior bridge `a₀ ~ z ∈ int(T_r)` (`1 ≤ r ≤ k`). -/
private structure Case3ABridge (T : TwoCompCore β) where
  P : List β
  hP : T.IsValid P
  j₀ : ℕ
  i₀ : ℕ
  hj₀1 : 1 ≤ j₀
  hji : j₀ + 2 ≤ i₀
  hi₀k : i₀ < T.k
  hbj₀ : (((splitByX T.X₁ P)[j₀]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂
  hai₀ : (((splitByX T.X₁ P)[i₀]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂
  r : ℕ
  hr1 : 1 ≤ r
  hrk : r ≤ T.k
  Lr : List β
  Rr : List β
  z : β
  hLrne : Lr ≠ []
  hRrne : Rr ≠ []
  hTreq : (splitByX T.X₁ P)[r]'(by rw [T.Ts_len hP]; omega) = Lr ++ z :: Rr
  ha0_z : T.G.Adj (((splitByX T.X₁ P)[0]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) z

private def Case3ABridge.measure {T : TwoCompCore β} (d : Case3ABridge T) : ℕ :=
  ((splitByX T.X₁ d.P)[0]'(by rw [T.Ts_len d.hP]; omega)).length + d.Lr.length

private def Case3ABridge.Tseg {T : TwoCompCore β} (d : Case3ABridge T) (m : ℕ) (hm : m ≤ T.k) : List β :=
  (splitByX T.X₁ d.P)[m]'(by rw [T.Ts_len d.hP]; omega)

private def Case3ABridge.xseg {T : TwoCompCore β} (d : Case3ABridge T) (m : ℕ) (hm : m < T.k) : β :=
  (d.P.filter (fun u => decide (u ∈ T.X₁)))[m]'(by rw [T.xs_len d.hP]; omega)

private def Case3ABridge.a {T : TwoCompCore β} (d : Case3ABridge T) (m : ℕ) (hm : m ≤ T.k) : β :=
  (d.Tseg m hm).head (T.Ts_ne d.hP _ (List.getElem_mem _))

private def Case3ABridge.b {T : TwoCompCore β} (d : Case3ABridge T) (m : ℕ) (hm : m ≤ T.k) : β :=
  (d.Tseg m hm).getLast (T.Ts_ne d.hP _ (List.getElem_mem _))

private def Case3ABridge.ur {T : TwoCompCore β} (d : Case3ABridge T) : β :=
  d.Lr.getLast d.hLrne

private def Case3ABridge.zp {T : TwoCompCore β} (d : Case3ABridge T) : β :=
  d.Rr.head d.hRrne

private lemma Case3ABridge.Lr_Rr_props {T : TwoCompCore β} (d : Case3ABridge T) :
    d.Lr.Nodup ∧ d.Rr.Nodup ∧ d.Lr.IsChain T.G.Adj ∧ d.Rr.IsChain T.G.Adj ∧
    d.Lr.head d.hLrne = d.a d.r d.hrk ∧ d.Rr.getLast d.hRrne = d.b d.r d.hrk ∧
    T.G.Adj d.ur d.z ∧ T.G.Adj d.z d.zp := by
  have hrk := d.hrk
  have hnd : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (by rw [T.Ts_len d.hP]; omega)
  have hch : (d.Lr ++ d.z :: d.Rr).IsChain T.G.Adj := d.hTreq ▸ T.Ts_chain d.hP (by rw [T.Ts_len d.hP]; omega)
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hLch : d.Lr.IsChain T.G.Adj := isChain_of_append_l_bj hch
  have hzr : (d.z :: d.Rr).IsChain T.G.Adj := isChain_of_append_r_bj hch
  have hRch : d.Rr.IsChain T.G.Adj := hzr.tail
  have huz : T.G.Adj d.ur d.z := by
    have := adj_across_append_bj hch d.hLrne (List.cons_ne_nil _ _)
    simpa only [List.head_cons, Case3ABridge.ur] using this
  have hzzp : T.G.Adj d.z d.zp := by
    have hcons : d.Rr = d.zp :: d.Rr.tail := (List.cons_head_tail d.hRrne).symm
    rw [hcons] at hzr
    exact (List.isChain_cons_cons.mp hzr).1
  have hLh : d.Lr.head d.hLrne = d.a d.r d.hrk := by
    simp only [Case3ABridge.a, Case3ABridge.Tseg, d.hTreq, List.head_append_of_ne_nil d.hLrne]
  have hRl : d.Rr.getLast d.hRrne = d.b d.r d.hrk := by
    simp only [Case3ABridge.b, Case3ABridge.Tseg, d.hTreq,
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRrne]
  exact ⟨hnd1.1, hnd2.2, hLch, hRch, hLh, hRl, huz, hzzp⟩

/-- Segment prefix `T_{lo} - x_{lo} - ... - x_{r-1} - L_r` (`lo ≤ r`). -/
private def Case3ABridge.rngToL {T : TwoCompCore β} (d : Case3ABridge T) (lo : ℕ) : List β :=
  if h : lo < d.r then
    T.rng d.P lo (d.r - 1) ++ (d.xseg (d.r - 1) (by have := d.hrk; omega)) :: d.Lr
  else d.Lr

/-- Segment suffix `R_r - x_r - ... - T_{hi}` (`r ≤ hi ≤ k`). -/
private def Case3ABridge.RtoRng {T : TwoCompCore β} (d : Case3ABridge T) (hi : ℕ) (hhi : hi ≤ T.k) : List β :=
  if h : d.r < hi then
    d.Rr ++ (d.xseg d.r (by omega)) :: T.rng d.P (d.r + 1) hi
  else d.Rr

private lemma Case3ABridge.rng_split_z {T : TwoCompCore β} (d : Case3ABridge T)
    {lo hi : ℕ} (h1 : lo ≤ d.r) (h2 : d.r ≤ hi) (h3 : hi ≤ T.k) :
    T.rng d.P lo hi = d.rngToL lo ++ d.z :: d.RtoRng hi h3 := by
  have hrh : T.rng d.P d.r hi = d.Lr ++ d.z :: d.RtoRng hi h3 := by
    by_cases hlt : d.r < hi
    · simp only [Case3ABridge.RtoRng, hlt, ↓reduceDIte]
      rw [T.rng_split d.hP le_rfl hlt h3, T.rng_self d.hP d.hrk, d.hTreq]
      simp only [Case3ABridge.xseg, List.append_assoc, List.cons_append]
    · have heq : hi = d.r := by omega
      subst heq; simp only [Case3ABridge.RtoRng, lt_self_iff_false, ↓reduceDIte]
      rw [T.rng_self d.hP d.hrk, d.hTreq]
  by_cases hlt : lo < d.r
  · simp only [Case3ABridge.rngToL, hlt, ↓reduceDIte]
    have hsp := T.rng_split d.hP (lo := lo) (m := d.r - 1) (hi := hi) (by omega) (by omega) h3
    have hidx : d.r - 1 + 1 = d.r := by have := d.hr1; omega
    rw [hidx, hrh] at hsp
    simpa only [Case3ABridge.xseg, List.append_assoc, List.cons_append] using hsp
  · have heq : lo = d.r := by omega
    subst heq; simp only [Case3ABridge.rngToL, lt_self_iff_false, ↓reduceDIte]
    exact hrh

private lemma Case3ABridge.rngToL_props {T : TwoCompCore β} (d : Case3ABridge T)
    {lo : ℕ} (hlo : lo ≤ d.r) :
    ∃ hne : d.rngToL lo ≠ [],
      (d.rngToL lo).IsChain T.G.Adj ∧
      (d.rngToL lo).head hne = d.a lo (by have := d.hrk; omega) ∧
      (d.rngToL lo).getLast hne = d.ur := by
  have ⟨_, _, hLch, _, hLh, _, _, _⟩ := d.Lr_Rr_props
  have hrk := d.hrk
  by_cases hlt : lo < d.r
  · have hne : d.rngToL lo ≠ [] := by
      simp only [Case3ABridge.rngToL, hlt, ↓reduceDIte]
      exact List.append_ne_nil_of_left_ne_nil (T.rng_ne d.hP (by omega) (by omega)) _
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [Case3ABridge.rngToL, hlt, ↓reduceDIte]
      refine m_chain_app_cons (T.rng_chain d.hP (by omega) (by omega)) hLch
        (T.rng_ne d.hP (by omega) (by omega)) d.hLrne ?_ ?_
      · rw [T.rng_last d.hP (by omega) (by omega)]
        exact (T.Ts_adj_xs d.hP (by rw [T.xs_len d.hP]; omega)).1
      · rw [hLh]
        have hadj := (T.Ts_adj_xs d.hP (i := d.r - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : d.r - 1 + 1 = d.r := by have := d.hr1; omega
        simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hidx] using hadj
    · simp only [Case3ABridge.rngToL, hlt, ↓reduceDIte]
      rw [List.head_append_of_ne_nil (T.rng_ne d.hP (by omega) (by omega))]
      exact T.rng_head d.hP (lo := lo) (hi := d.r - 1) (by omega) (by omega)
    · simp only [Case3ABridge.rngToL, hlt, ↓reduceDIte,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hLrne]; rfl
  · have heq : lo = d.r := by omega
    subst heq
    have hne : d.rngToL d.r ≠ [] := by simp only [Case3ABridge.rngToL, lt_self_iff_false, ↓reduceDIte]; exact d.hLrne
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [Case3ABridge.rngToL, lt_self_iff_false, ↓reduceDIte]; exact hLch
    · simp only [Case3ABridge.rngToL, lt_self_iff_false, ↓reduceDIte]; exact hLh
    · simp only [Case3ABridge.rngToL, lt_self_iff_false, ↓reduceDIte]; rfl

private lemma Case3ABridge.RtoRng_props {T : TwoCompCore β} (d : Case3ABridge T)
    {hi : ℕ} (h1 : d.r ≤ hi) (h2 : hi ≤ T.k) :
    ∃ hne : d.RtoRng hi h2 ≠ [],
      (d.RtoRng hi h2).IsChain T.G.Adj ∧
      (d.RtoRng hi h2).head hne = d.zp ∧
      (d.RtoRng hi h2).getLast hne = d.b hi h2 := by
  have ⟨_, _, _, hRch, _, hRl, _, _⟩ := d.Lr_Rr_props
  by_cases hlt : d.r < hi
  · have hne : d.RtoRng hi h2 ≠ [] := by
      simp only [Case3ABridge.RtoRng, hlt, ↓reduceDIte]
      exact List.append_ne_nil_of_left_ne_nil d.hRrne _
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [Case3ABridge.RtoRng, hlt, ↓reduceDIte]
      refine m_chain_app_cons hRch (T.rng_chain d.hP (by omega) h2) d.hRrne
        (T.rng_ne d.hP (by omega) h2) ?_ ?_
      · rw [hRl]; exact (T.Ts_adj_xs d.hP (by rw [T.xs_len d.hP]; omega)).1
      · rw [T.rng_head d.hP (by omega) h2]; exact (T.Ts_adj_xs d.hP (by rw [T.xs_len d.hP]; omega)).2
    · simp only [Case3ABridge.RtoRng, hlt, ↓reduceDIte, List.head_append_of_ne_nil d.hRrne]; rfl
    · simp only [Case3ABridge.RtoRng, hlt, ↓reduceDIte,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rw [List.getLast_cons (T.rng_ne d.hP (by omega) h2)]
      exact T.rng_last d.hP (by omega) h2
  · have heq : hi = d.r := by omega
    subst heq
    have hne : d.RtoRng d.r h2 ≠ [] := by simp only [Case3ABridge.RtoRng, lt_self_iff_false, ↓reduceDIte]; exact d.hRrne
    refine ⟨hne, ?_, ?_, ?_⟩
    · simp only [Case3ABridge.RtoRng, lt_self_iff_false, ↓reduceDIte]; exact hRch
    · simp only [Case3ABridge.RtoRng, lt_self_iff_false, ↓reduceDIte]; rfl
    · simp only [Case3ABridge.RtoRng, lt_self_iff_false, ↓reduceDIte]; exact hRl

/-- Existence of a `Case3ABridge` from any `P` satisfying `IsCase3A`. -/
private lemma exists_case3ABridge (T : TwoCompCore β) {P : List β} (h3A : T.IsCase3A P) :
    Nonempty (Case3ABridge T) := by
  classical
  obtain ⟨hP, j₀, i₀, hj₀k, hji, hi₀k, hbj₀, hai₀⟩ := h3A
  have ⟨hj₀1, hi₀lt⟩ := T.case3A_no_boundary hP hj₀k hji hi₀k hbj₀ hai₀
  let Ts := splitByX T.X₁ P
  have hTs : Ts.length = T.k + 1 := T.Ts_len hP
  have hk4 := T.hk4
  -- Step 1: Either `InA(T₀(P))` is a clique OR `InA(T₀(P.reverse))` is a clique!
  let InAOf : ∀ (Q : List β), T.IsValid Q → β → Prop := fun Q hQ u =>
    let T0Q := (splitByX T.X₁ Q)[0]'(by rw [T.Ts_len hQ]; omega)
    ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain T.G.Adj ∧
      (∀ v, v ∈ H ↔ v ∈ T0Q) ∧ H.head hHne = u ∧ H.getLast hHne = T0Q.getLast (T.Ts_ne hQ _ (List.getElem_mem _))
  have hrev := T.reverse_valid hP
  have hsp_rev := T.splitByX_rev hP
  have hseg_rev : ∀ s (hs : s ≤ T.k),
      (splitByX T.X₁ P.reverse)[s]'(by rw [T.Ts_len hrev]; omega) = (Ts[T.k - s]'(by omega)).reverse := fun s hs => by
    simp only [hsp_rev.1, List.getElem_map, List.getElem_reverse, T.Ts_len hP]; congr 2
  have heither_clq :
      (∀ u v, InAOf P hP u → InAOf P hP v → u ≠ v → T.G.Adj u v) ∨
      (∀ u v, InAOf P.reverse hrev u → InAOf P.reverse hrev v → u ≠ v → T.G.Adj u v) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨u, v, huA, hvA, huv, hnuv⟩, ⟨p, q, hpA, hqA, hpq, hnpq⟩⟩ := hboth
    -- Build independent set `J := {r₁, u, v, p, q} ∪ {a₁, …, a_{k-1}}` of size `k + 4`!
    have hfront_no_am : ∀ w, InAOf P hP w →
        w ∈ Ts[0]'(by omega) ∧
        (∀ s (hs1 : 1 ≤ s) (hsk : s < T.k),
          ¬ T.G.Adj w ((Ts[s]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))) := by
      rintro w ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      have hw0 : w ∈ Ts[0]'(by omega) := (hHmem w).mp (hHh ▸ List.head_mem hHne)
      let Pw := interleave (H :: Ts.tail) (P.filter (fun u => decide (u ∈ T.X₁)))
      have hres : T.IsValid Pw ∧ splitByX T.X₁ Pw = H :: Ts.tail ∧
          Pw.filter (fun u => decide (u ∈ T.X₁)) = P.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_front hP hHne hHnd hHch hHmem hHl
      obtain ⟨hPw, hTsw, _⟩ := hres
      refine ⟨hw0, fun s hs1 hsk => ?_⟩
      have hno := T.heads_nonadj hPw (i := 0) (j := s) (by omega) (by omega)
      have h0w : (splitByX T.X₁ Pw)[0]'(by rw [T.Ts_len hPw]; omega) = H := by simp [hTsw]
      have hsw : (splitByX T.X₁ Pw)[s]'(by rw [T.Ts_len hPw]; omega) = Ts[s]'(by omega) := by
        simp only [hTsw]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [List.getElem_cons_succ, List.getElem_tail]
      simpa only [h0w, hsw, hHh] using hno
    have hback_no_am : ∀ w, InAOf P.reverse hrev w →
        w ∈ Ts[T.k]'(by omega) ∧
        (∀ s (hs1 : 1 ≤ s) (hsk : s < T.k),
          ¬ T.G.Adj w ((Ts[s]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))) := by
      rintro w ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      have h0rev := hseg_rev 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
      have hwk : w ∈ Ts[T.k]'(by omega) := List.mem_reverse.mp (h0rev ▸ (hHmem w).mp (hHh ▸ List.head_mem hHne))
      let Pw := interleave (H :: (splitByX T.X₁ P.reverse).tail) (P.reverse.filter (fun u => decide (u ∈ T.X₁)))
      have hres : T.IsValid Pw ∧ splitByX T.X₁ Pw = H :: (splitByX T.X₁ P.reverse).tail ∧
          Pw.filter (fun u => decide (u ∈ T.X₁)) = P.reverse.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_front hrev hHne hHnd hHch hHmem hHl
      obtain ⟨hPw, hTsw, _⟩ := hres
      refine ⟨hwk, fun s hs1 hsk => ?_⟩
      have hno := T.not_adj_head0_last_pos hPw (j := T.k - s) (by omega) (by omega)
      have h0w : (splitByX T.X₁ Pw)[0]'(by rw [T.Ts_len hPw]; omega) = H := by simp [hTsw]
      have hsw : (splitByX T.X₁ Pw)[T.k - s]'(by rw [T.Ts_len hPw]; omega) = (Ts[s]'(by omega)).reverse := by
        have hlen_c : (H :: (splitByX T.X₁ P.reverse).tail).length = T.k + 1 := by rw [← hTsw, T.Ts_len hPw]
        have h1 : (splitByX T.X₁ Pw)[T.k - s]'(by rw [T.Ts_len hPw]; omega) =
            (H :: (splitByX T.X₁ P.reverse).tail)[(T.k - s - 1) + 1]'(by omega) := by
          simp only [hTsw]; congr 1; omega
        rw [h1, List.getElem_cons_succ, List.getElem_tail]
        have h2 : (splitByX T.X₁ P.reverse)[T.k - s - 1 + 1]'(by rw [T.Ts_len hrev]; omega) =
            (splitByX T.X₁ P.reverse)[T.k - s]'(by rw [T.Ts_len hrev]; omega) := by congr 1; omega
        rw [h2, hseg_rev (T.k - s) (by omega)]; congr 2; omega
      simpa only [h0w, hsw, hHh, List.getLast_reverse] using hno
    have hfront_no_back : ∀ w₁ w₂, InAOf P hP w₁ → InAOf P.reverse hrev w₂ → ¬ T.G.Adj w₁ w₂ := by
      rintro w₁ w₂ ⟨H1, hH1ne, hH1nd, hH1ch, hH1mem, hH1h, hH1l⟩ ⟨H2, hH2ne, hH2nd, hH2ch, hH2mem, hH2h, hH2l⟩
      let P1 := interleave (H1 :: Ts.tail) (P.filter (fun u => decide (u ∈ T.X₁)))
      have hres1 : T.IsValid P1 ∧ splitByX T.X₁ P1 = H1 :: Ts.tail ∧
          P1.filter (fun u => decide (u ∈ T.X₁)) = P.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_front hP hH1ne hH1nd hH1ch hH1mem hH1l
      obtain ⟨hP1, hTs1, _⟩ := hres1
      have hP1r := T.reverse_valid hP1
      have hsp1r := (T.splitByX_rev hP1).1
      have h0rev := hseg_rev 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
      have hP1r0 : (splitByX T.X₁ P1.reverse)[0]'(by rw [T.Ts_len hP1r]; omega) =
          (splitByX T.X₁ P.reverse)[0]'(by rw [T.Ts_len hrev]; omega) := by
        have hlen_c : (H1 :: Ts.tail).length = T.k + 1 := by rw [← hTs1, T.Ts_len hP1]
        have hTs1k : (splitByX T.X₁ P1)[T.k]'(by rw [T.Ts_len hP1]; omega) = Ts[T.k]'(by omega) := by
          have h1 : (splitByX T.X₁ P1)[T.k]'(by rw [T.Ts_len hP1]; omega) =
              (H1 :: Ts.tail)[(T.k - 1) + 1]'(by omega) := by simp only [hTs1]; congr 1; omega
          rw [h1, List.getElem_cons_succ, List.getElem_tail]; congr 1; omega
        rw [h0rev, ← hTs1k]
        simp only [hsp1r, List.getElem_map, List.getElem_reverse, T.Ts_len hP1]; congr 2
      have hH2mem' : ∀ x, x ∈ H2 ↔ x ∈ (splitByX T.X₁ P1.reverse)[0]'(by rw [T.Ts_len hP1r]; omega) := fun x => by
        rw [hP1r0]; exact hH2mem x
      have hH2l' : H2.getLast hH2ne = ((splitByX T.X₁ P1.reverse)[0]'(by rw [T.Ts_len hP1r]; omega)).getLast
          (T.Ts_ne hP1r _ (List.getElem_mem _)) := by
        rw [hH2l]; simp only [hP1r0]
      let P2 := interleave (H2 :: (splitByX T.X₁ P1.reverse).tail) (P1.reverse.filter (fun u => decide (u ∈ T.X₁)))
      have hres2 : T.IsValid P2 ∧ splitByX T.X₁ P2 = H2 :: (splitByX T.X₁ P1.reverse).tail ∧
          P2.filter (fun u => decide (u ∈ T.X₁)) = P1.reverse.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_front hP1r hH2ne hH2nd hH2ch hH2mem' hH2l'
      obtain ⟨hP2, hTs2, _⟩ := hres2
      have hno := T.not_adj_head0_last_pos hP2 (j := T.k) (by omega) le_rfl
      have hP2_0 : (splitByX T.X₁ P2)[0]'(by rw [T.Ts_len hP2]; omega) = H2 := by simp [hTs2]
      have hP2_k : (splitByX T.X₁ P2)[T.k]'(by rw [T.Ts_len hP2]; omega) = H1.reverse := by
        have hlen_c : (H2 :: (splitByX T.X₁ P1.reverse).tail).length = T.k + 1 := by rw [← hTs2, T.Ts_len hP2]
        have h1 : (splitByX T.X₁ P2)[T.k]'(by rw [T.Ts_len hP2]; omega) =
            (H2 :: (splitByX T.X₁ P1.reverse).tail)[(T.k - 1) + 1]'(by omega) := by
          simp only [hTs2]; congr 1; omega
        rw [h1, List.getElem_cons_succ, List.getElem_tail]
        have h2 : (splitByX T.X₁ P1.reverse)[T.k - 1 + 1]'(by rw [T.Ts_len hP1r]; omega) =
            (splitByX T.X₁ P1.reverse)[T.k]'(by rw [T.Ts_len hP1r]; omega) := by congr 1; omega
        rw [h2]
        simp only [hsp1r, List.getElem_map, List.getElem_reverse, T.Ts_len hP1]
        have hidx : T.k + 1 - 1 - T.k = 0 := by omega
        simp only [hidx, hTs1, List.getElem_cons_zero]
      intro hadj
      exact hno (by simpa only [hP2_0, hP2_k, hH2h, List.getLast_reverse, hH1h] using hadj.symm)
    have ⟨hu0, huno⟩ := hfront_no_am u huA
    have ⟨hv0, hvno⟩ := hfront_no_am v hvA
    have ⟨hpk, hpno⟩ := hback_no_am p hpA
    have ⟨hqk, hqno⟩ := hback_no_am q hqA
    let Mids : Finset β := Finset.univ.image (fun s : Fin (T.k - 1) =>
      (Ts[s.1 + 1]'(by omega)).head (T.Ts_ne hP _ (List.getElem_mem _)))
    have hMids_card : Mids.card = T.k - 1 := by
      rw [Finset.card_image_of_injective _ (fun s₁ s₂ heq => by
        by_contra hne
        exact T.Ts_pair_disj hP (i := s₁.1 + 1) (j := s₂.1 + 1) (by rw [T.Ts_len hP]; omega)
          (by rw [T.Ts_len hP]; omega) (fun h => hne (Fin.ext (by omega)))
          (List.head_mem _) (heq.symm ▸ List.head_mem _)), Finset.card_fin]
    have hMids_ind : T.G.IsIndepSet (Mids : Set β) := by
      intro x hx y hy hxy hadj
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hy
      have hne : s₁.1 ≠ s₂.1 := fun h => hxy (by have : s₁ = s₂ := Fin.ext h; subst this; rfl)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact T.heads_nonadj hP (i := s₁.1 + 1) (j := s₂.1 + 1) (by omega) (by omega) hadj
      · exact T.heads_nonadj hP (i := s₂.1 + 1) (j := s₁.1 + 1) (by omega) (by omega) hadj.symm
    let J := insert T.r₁ (insert u (insert v (insert p (insert q Mids))))
    have hnotM : ∀ w s (hs : s < Ts.length), w ∈ Ts[s]'hs → (s = 0 ∨ s = T.k) → w ∉ Mids := by
      intro w s hs hw h0k hm
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
      exact T.Ts_pair_disj hP hs (by rw [T.Ts_len hP]; omega) (by omega) hw (ht ▸ List.head_mem _)
    have hdisj0k : ∀ w₁ w₂, w₁ ∈ Ts[0]'(by omega) → w₂ ∈ Ts[T.k]'(by omega) → w₁ ≠ w₂ := fun w₁ w₂ h1 h2 h =>
      T.Ts_pair_disj hP (by rw [T.Ts_len hP]; omega) (by rw [T.Ts_len hP]; omega) (by omega) h1 (h ▸ h2)
    have hJcard : J.card = T.k + 4 := by
      have hqM : q ∉ Mids := hnotM q T.k (by omega) hqk (Or.inr rfl)
      have hpM : p ∉ insert q Mids := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hpq, hnotM p T.k (by omega) hpk (Or.inr rfl)⟩
      have hvM : v ∉ insert p (insert q Mids) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hdisj0k v p hv0 hpk, hdisj0k v q hv0 hqk, hnotM v 0 (by omega) hv0 (Or.inl rfl)⟩
      have huM : u ∉ insert v (insert p (insert q Mids)) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨huv, hdisj0k u p hu0 hpk, hdisj0k u q hu0 hqk, hnotM u 0 (by omega) hu0 (Or.inl rfl)⟩
      have hr₁M : T.r₁ ∉ insert u (insert v (insert p (insert q Mids))) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨(T.Ts_not_r₁ hP (List.getElem_mem _) hu0).symm,
          (T.Ts_not_r₁ hP (List.getElem_mem _) hv0).symm,
          (T.Ts_not_r₁ hP (List.getElem_mem _) hpk).symm,
          (T.Ts_not_r₁ hP (List.getElem_mem _) hqk).symm, fun hm => ?_⟩
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
        exact T.Ts_not_r₁ hP (List.getElem_mem _) (List.head_mem _) ht
      dsimp only [J]
      rw [Finset.card_insert_of_notMem hr₁M, Finset.card_insert_of_notMem huM,
        Finset.card_insert_of_notMem hvM, Finset.card_insert_of_notMem hpM,
        Finset.card_insert_of_notMem hqM, hMids_card]; omega
    have hJind : T.G.IsIndepSet (J : Set β) := by
      intro x hx y hy hxy hadj
      simp only [J, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hx1 | hxu | hxv | hxp | hxq | hxM <;>
        rcases hy with hy1 | hyu | hyv | hyp | hyq | hyM
      all_goals try exact hxy (by rw [hx1, hy1])
      · exact T.Ts_not_X₁ (List.getElem_mem _) hu0 ((T.hr₁_adj _).mp (hx1 ▸ hyu ▸ hadj))
      · exact T.Ts_not_X₁ (List.getElem_mem _) hv0 ((T.hr₁_adj _).mp (hx1 ▸ hyv ▸ hadj))
      · exact T.Ts_not_X₁ (List.getElem_mem _) hpk ((T.hr₁_adj _).mp (hx1 ▸ hyp ▸ hadj))
      · exact T.Ts_not_X₁ (List.getElem_mem _) hqk ((T.hr₁_adj _).mp (hx1 ▸ hyq ▸ hadj))
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyM
        exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) ((T.hr₁_adj _).mp (hx1 ▸ hadj))
      · exact T.Ts_not_X₁ (List.getElem_mem _) hu0 ((T.hr₁_adj _).mp (hxu ▸ hy1 ▸ hadj.symm))
      · exact hxy (hxu.trans hyu.symm)
      · exact hnuv (hxu ▸ hyv ▸ hadj)
      · exact hfront_no_back u p huA hpA (hxu ▸ hyp ▸ hadj)
      · exact hfront_no_back u q huA hqA (hxu ▸ hyq ▸ hadj)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyM; exact huno (t.1 + 1) (by omega) (by omega) (hxu ▸ hadj)
      · exact T.Ts_not_X₁ (List.getElem_mem _) hv0 ((T.hr₁_adj _).mp (hxv ▸ hy1 ▸ hadj.symm))
      · exact hnuv (hxv ▸ hyu ▸ hadj.symm)
      · exact hxy (hxv.trans hyv.symm)
      · exact hfront_no_back v p hvA hpA (hxv ▸ hyp ▸ hadj)
      · exact hfront_no_back v q hvA hqA (hxv ▸ hyq ▸ hadj)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyM; exact hvno (t.1 + 1) (by omega) (by omega) (hxv ▸ hadj)
      · exact T.Ts_not_X₁ (List.getElem_mem _) hpk ((T.hr₁_adj _).mp (hxp ▸ hy1 ▸ hadj.symm))
      · exact hfront_no_back u p huA hpA (hxp ▸ hyu ▸ hadj.symm)
      · exact hfront_no_back v p hvA hpA (hxp ▸ hyv ▸ hadj.symm)
      · exact hxy (hxp.trans hyp.symm)
      · exact hnpq (hxp ▸ hyq ▸ hadj)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyM; exact hpno (t.1 + 1) (by omega) (by omega) (hxp ▸ hadj)
      · exact T.Ts_not_X₁ (List.getElem_mem _) hqk ((T.hr₁_adj _).mp (hxq ▸ hy1 ▸ hadj.symm))
      · exact hfront_no_back u q huA hqA (hxq ▸ hyu ▸ hadj.symm)
      · exact hfront_no_back v q hvA hqA (hxq ▸ hyv ▸ hadj.symm)
      · exact hnpq (hxq ▸ hyp ▸ hadj.symm)
      · exact hxy (hxq.trans hyq.symm)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyM; exact hqno (t.1 + 1) (by omega) (by omega) (hxq ▸ hadj)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxM
        exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) ((T.hr₁_adj _).mp (hy1 ▸ hadj.symm))
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxM; exact huno (t.1 + 1) (by omega) (by omega) (hyu ▸ hadj.symm)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxM; exact hvno (t.1 + 1) (by omega) (by omega) (hyv ▸ hadj.symm)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxM; exact hpno (t.1 + 1) (by omega) (by omega) (hyp ▸ hadj.symm)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxM; exact hqno (t.1 + 1) (by omega) (by omega) (hyq ▸ hadj.symm)
      · exact hMids_ind hxM hyM hxy hadj
    have hle := T.hα J hJind; omega
  -- Step 2: From any `Q` with interior `(j₁, i₁)` and `InA(T₀(Q))` clique, extract a `Case3ABridge`!
  have hbuild : ∀ (Q : List β) (hQ : T.IsValid Q) (j₁ i₁ : ℕ)
      (_hj₁1 : 1 ≤ j₁) (_hji₁ : j₁ + 2 ≤ i₁) (_hi₁k : i₁ < T.k),
      (((splitByX T.X₁ Q)[j₁]'(by rw [T.Ts_len hQ]; omega)).getLast (T.Ts_ne hQ _ (List.getElem_mem _))) ∈ T.X₂ →
      (((splitByX T.X₁ Q)[i₁]'(by rw [T.Ts_len hQ]; omega)).head (T.Ts_ne hQ _ (List.getElem_mem _))) ∈ T.X₂ →
      (∀ u v, InAOf Q hQ u → InAOf Q hQ v → u ≠ v → T.G.Adj u v) →
      Nonempty (Case3ABridge T) := by
    intro Q hQ j₁ i₁ hj₁1 hji₁ hi₁k hbj₁ hai₁ hInA_clq
    let TsQ := splitByX T.X₁ Q
    let xsQ := Q.filter (fun u => decide (u ∈ T.X₁))
    have hTsQ : TsQ.length = T.k + 1 := T.Ts_len hQ
    have hxsQ : xsQ.length = T.k := T.xs_len hQ
    let T0Q := TsQ[0]'(by omega)
    have hT0Qne : T0Q ≠ [] := T.Ts_ne hQ _ (List.getElem_mem _)
    have hInA_no_xs : ∀ u, InAOf Q hQ u →
        ¬ T.G.Adj u (xsQ[j₁]'(by omega)) ∧ ¬ T.G.Adj u (xsQ[i₁ - 1]'(by omega)) := by
      rintro u ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      let Qu := interleave (H :: TsQ.tail) xsQ
      have hres : T.IsValid Qu ∧ splitByX T.X₁ Qu = H :: TsQ.tail ∧
          Qu.filter (fun v => decide (v ∈ T.X₁)) = xsQ :=
        T.replace_front hQ hHne hHnd hHch hHmem hHl
      obtain ⟨hQu, hTsu, hxsu⟩ := hres
      have h0u : (splitByX T.X₁ Qu)[0]'(by rw [T.Ts_len hQu]; omega) = H := by simp [hTsu]
      have hgtu : ∀ s (hs1 : 1 ≤ s) (hsk : s ≤ T.k),
          (splitByX T.X₁ Qu)[s]'(by rw [T.Ts_len hQu]; omega) = TsQ[s]'(by omega) := fun s hs1 hsk => by
        simp only [hTsu]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [List.getElem_cons_succ, List.getElem_tail]
      have hinner := T.case3A_head0_not_adj_inner hQu (by omega) hji₁ (by omega)
        (by simpa only [hgtu j₁ (by omega) (by omega)] using hbj₁)
        (by simpa only [hgtu i₁ (by omega) (by omega)] using hai₁)
      have h1 := hinner.1
      have h2 := hinner.2.1
      simp only [h0u, hHh, hxsu] at h1 h2
      exact ⟨h1, h2⟩
    have hex_out : ∃ u, InAOf Q hQ u ∧ ∃ w, T.G.Adj u w ∧ w ∉ T0Q ∧ w ∉ T.X₁ := by
      by_contra hno
      push Not at hno
      have hne_x : xsQ[i₁ - 1]'(by omega) ≠ xsQ[j₁]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff (T.xs_nodup hQ)).mp h; omega
      by_cases hlen2 : 2 ≤ T0Q.length
      · obtain ⟨z_star, hzT0, hz_notA, hz_cap⟩ :=
          m_cap_boundary hT0Qne (T.Ts_nodup hQ _) (T.Ts_chain hQ _) hlen2 (fun u v huv hu hv => hInA_clq u v hu hv huv)
        let Afs := T0Q.toFinset.filter (InAOf Q hQ)
        have hAne : Afs.Nonempty := ⟨T0Q.head hT0Qne,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hT0Qne),
            ⟨T0Q, hT0Qne, T.Ts_nodup hQ _, T.Ts_chain hQ _, fun _ => Iff.rfl, rfl, rfl⟩⟩⟩
        let S := insert z_star ((T.X₁.erase (xsQ[j₁]'(by omega))).erase (xsQ[i₁ - 1]'(by omega)))
        have hge := T.cut_ge_k (S := S) hAne
          (fun hm => T.Ts_not_r₁ hQ (List.getElem_mem _) (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1) rfl)
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ hQ (List.getElem_mem _) hzT0 ∘ Eq.symm)
            (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ hQ (List.getElem_mem _) hzT0 ∘ Eq.symm)
            (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (Finset.disjoint_left.mpr fun u hu hS => by
            have ⟨huT, huA⟩ := Finset.mem_filter.mp hu
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hz_notA huA
            · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp huT)
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
          (fun u hu w huw => by
            have ⟨_, huA⟩ := Finset.mem_filter.mp hu
            by_cases hwT : w ∈ T0Q
            · rcases hz_cap u huA w hwT huw with hwA | hwz
              · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwT, hwA⟩)
              · rw [hwz]; exact Or.inr (Finset.mem_insert_self _ _)
            · have hwX : w ∈ T.X₁ := hno u huA w huw hwT
              have ⟨hnoj, hnoi⟩ := hInA_no_xs u huA
              exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at huw; exact hnoi huw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hnoj huw, hwX⟩⟩)))
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ ((T.X₁.erase (xsQ[j₁]'(by omega))).erase (xsQ[i₁ - 1]'(by omega))).card + 1 :=
            Finset.card_insert_le _ _
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_x, (T.xs_mem hQ _).mp (List.getElem_mem _)⟩),
            Finset.card_erase_of_mem ((T.xs_mem hQ _).mp (List.getElem_mem _)), T.hX₁card] at h1; omega
        omega
      · have hlen1 : T0Q.length = 1 := by have := List.length_pos_of_ne_nil hT0Qne; omega
        let a0 := T0Q.head hT0Qne
        have ha0A : InAOf Q hQ a0 := ⟨T0Q, hT0Qne, T.Ts_nodup hQ _, T.Ts_chain hQ _, fun _ => Iff.rfl, rfl, rfl⟩
        have ⟨hnoj, hnoi⟩ := hInA_no_xs a0 ha0A
        let S := (T.X₁.erase (xsQ[j₁]'(by omega))).erase (xsQ[i₁ - 1]'(by omega))
        have hge := T.cut_ge_k (S := S) (A := {a0}) (Finset.singleton_nonempty _)
          (fun hm => T.Ts_not_r₁ hQ (List.getElem_mem _) (List.head_mem hT0Qne) (Finset.mem_singleton.mp hm).symm)
          (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
          (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
          (Finset.disjoint_singleton_left.mpr fun hm =>
            T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem hT0Qne) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
          (fun u hu w huw => by
            rw [Finset.mem_singleton.mp hu] at huw
            have hwX : w ∈ T.X₁ := T.hno_noniso_sing₁ Q hQ.1 hQ.2.1 hQ.2.2 T0Q (List.getElem_mem _) hlen1 a0 (List.head_mem hT0Qne) w huw
            exact Or.inr (Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hnoi huw,
              Finset.mem_erase.mpr ⟨fun h => by rw [h] at huw; exact hnoj huw, hwX⟩⟩))
        have hScard : S.card = T.k - 2 := by
          dsimp only [S]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_x, (T.xs_mem hQ _).mp (List.getElem_mem _)⟩),
            Finset.card_erase_of_mem ((T.xs_mem hQ _).mp (List.getElem_mem _)), T.hX₁card]; omega
        omega
    obtain ⟨u, ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩, w, huw, hwT0, hwX₁⟩ := hex_out
    let Qu := interleave (H :: TsQ.tail) xsQ
    have hres : T.IsValid Qu ∧ splitByX T.X₁ Qu = H :: TsQ.tail ∧
        Qu.filter (fun v => decide (v ∈ T.X₁)) = xsQ :=
      T.replace_front hQ hHne hHnd hHch hHmem hHl
    obtain ⟨hQu, hTsu, _⟩ := hres
    have h0u : (splitByX T.X₁ Qu)[0]'(by rw [T.Ts_len hQu]; omega) = H := by simp [hTsu]
    have hgtu : ∀ s (hs1 : 1 ≤ s) (hsk : s ≤ T.k),
        (splitByX T.X₁ Qu)[s]'(by rw [T.Ts_len hQu]; omega) = TsQ[s]'(by omega) := fun s hs1 hsk => by
      simp only [hTsu]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [List.getElem_cons_succ, List.getElem_tail]
    have hwQu : w ∈ Qu := by
      by_contra hnot
      exact T.not_adj_head0_ext hQu hnot (by simpa only [h0u, hHh] using huw)
    have hQu_mem := (mem_interleave (splitByX_length T.X₁ Qu) w).mp ((interleave_splitByX T.X₁ Qu).symm ▸ hwQu)
    rcases hQu_mem with ⟨S, hS, hwS⟩ | hwx
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hS
      have hrk : r ≤ T.k := by rw [T.Ts_len hQu] at hr; omega
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        subst hr0; rw [h0u] at hwS; exact hwT0 ((hHmem w).mp hwS)
      have hw_ne_a : w ≠ ((splitByX T.X₁ Qu)[r]'hr).head (T.Ts_ne hQu _ (List.getElem_mem hr)) := by
        intro h; exact T.heads_nonadj hQu (i := 0) (j := r) (by omega) hrk (by simpa only [h0u, hHh, ← h] using huw)
      have hw_ne_b : w ≠ ((splitByX T.X₁ Qu)[r]'hr).getLast (T.Ts_ne hQu _ (List.getElem_mem hr)) := by
        intro h; exact T.not_adj_head0_last_pos hQu (j := r) hr1 hrk (by simpa only [h0u, hHh, ← h] using huw)
      obtain ⟨Lr, Rr, hLrne, hRrne, hTreq, _, _, _, _, _, _⟩ :=
        m_list_split_int (T.Ts_ne hQu _ (List.getElem_mem hr)) (T.Ts_nodup hQu hr) (T.Ts_chain hQu hr) hwS hw_ne_a hw_ne_b
      exact ⟨{
        P := Qu, hP := hQu, j₀ := j₁, i₀ := i₁, hj₀1 := hj₁1, hji := hji₁, hi₀k := hi₁k
        hbj₀ := by simpa only [hgtu j₁ (by omega) (by omega)] using hbj₁
        hai₀ := by simpa only [hgtu i₁ (by omega) (by omega)] using hai₁
        r := r, hr1 := hr1, hrk := hrk, Lr := Lr, Rr := Rr, z := w
        hLrne := hLrne, hRrne := hRrne, hTreq := hTreq
        ha0_z := by simpa only [h0u, hHh] using huw }⟩
    · exact (hwX₁ ((T.xs_mem hQu w).mp hwx)).elim
  rcases heither_clq with hclq | hclq_rev
  · exact hbuild P hP j₀ i₀ hj₀1 hji hi₀lt hbj₀ hai₀ hclq
  · refine hbuild P.reverse hrev (T.k - i₀) (T.k - j₀) (by omega) (by omega) (by omega) ?_ ?_ hclq_rev
    · simpa only [hseg_rev (T.k - i₀) (by omega), show T.k - (T.k - i₀) = i₀ by omega, List.getLast_reverse] using hai₀
    · simpa only [hseg_rev (T.k - j₀) (by omega), show T.k - (T.k - j₀) = j₀ by omega, List.head_reverse] using hbj₀

/-- A `Case3ABridge` minimizing `measure = |T₀| + |L_r|`. -/
private structure MinCase3ABridge (T : TwoCompCore β) extends Case3ABridge T where
  hmin : ∀ d' : Case3ABridge T, toCase3ABridge.measure ≤ d'.measure

private lemma exists_minCase3ABridge (T : TwoCompCore β) (h : Nonempty (Case3ABridge T)) :
    Nonempty (MinCase3ABridge T) := by
  classical
  have hex : ∃ m, ∃ d : Case3ABridge T, d.measure = m := let ⟨d⟩ := h; ⟨d.measure, d, rfl⟩
  obtain ⟨d, hdm⟩ := Nat.find_spec hex
  exact ⟨{ d with hmin := fun d' => hdm ▸ Nat.find_min' hex ⟨d', rfl⟩ }⟩

private lemma Case3ABridge.r_le_j0_or_i0_lt_r {T : TwoCompCore β} (d : Case3ABridge T) :
    d.r ≤ d.j₀ ∨ d.i₀ < d.r := by
  have hj₀1 := d.hj₀1; have hji := d.hji; have hi₀k := d.hi₀k; have hr1 := d.hr1; have hrk := d.hrk
  have hinner := (T.case3A_head0_not_adj_inner d.hP (by omega) hji (by omega) d.hbj₀ d.hai₀).2.2
  by_contra hnot
  push Not at hnot
  have ⟨hjr, hri⟩ := hnot
  by_cases heq : d.r = d.i₀
  · -- Rewire at `z ∈ T_{i₀}`: puts `a_{i₀} ∈ X₂` at tail of segment `0`, contradicting `case3A_no_boundary`!
    let Ts := splitByX T.X₁ d.P
    let xs := d.P.filter (fun u => decide (u ∈ T.X₁))
    let Ts1 := d.Lr.reverse :: (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse ++
      ((Ts[0]'(by rw [T.Ts_len d.hP]; omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1))
    let P1 := interleave Ts1 ((xs.take d.r).reverse ++ xs.drop d.r)
    have hrew : T.IsValid P1 ∧ splitByX T.X₁ P1 = Ts1 ∧ P1.filter (fun u => decide (u ∈ T.X₁)) = (xs.take d.r).reverse ++ xs.drop d.r :=
      T.rewire_head0_int d.hP d.hr1 d.hrk d.hLrne d.hRrne d.hTreq d.ha0_z
    obtain ⟨hP1, hTs1, _⟩ := hrew
    have hTs_len : Ts.length = T.k + 1 := T.Ts_len d.hP
    have h0seg : (splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega) = d.Lr.reverse := by
      simp only [hTs1, Ts1, List.getElem_cons_zero]
    have hb0' : (((splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega)).getLast (T.Ts_ne hP1 _ (List.getElem_mem _))) ∈ T.X₂ := by
      have hLh := d.Lr_Rr_props.2.2.2.2.1
      simp only [h0seg, List.getLast_reverse, hLh]
      have haeq : d.a d.r d.hrk = d.a d.i₀ (by omega) := by
        simp only [Case3ABridge.a, Case3ABridge.Tseg, heq]
      rw [haeq]; exact d.hai₀
    have htd_len : ((Ts.drop 1).take (d.r - 1)).length = d.r - 1 := by simp [hTs_len]; omega
    have hmid_len : (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length = d.r - 1 := by
      simp only [List.length_map, List.length_reverse, htd_len]
    have hseg_j : (splitByX T.X₁ P1)[d.i₀ - d.j₀]'(by rw [T.Ts_len hP1]; omega) =
        (Ts[d.j₀]'(by omega)).reverse := by
      have h1 : (splitByX T.X₁ P1)[d.i₀ - d.j₀]'(by rw [T.Ts_len hP1]; omega) =
          Ts1[(d.i₀ - d.j₀ - 1) + 1]'(by simp [Ts1, hTs_len]; omega) := by
        simp only [hTs1]; congr 1; omega
      rw [h1]; dsimp only [Ts1]
      rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hmid_len]; omega)]
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, List.getElem_drop, htd_len]
      congr 2; omega
    have hai' : (((splitByX T.X₁ P1)[d.i₀ - d.j₀]'(by rw [T.Ts_len hP1]; omega)).head
        (T.Ts_ne hP1 _ (List.getElem_mem _))) ∈ T.X₂ := by
      simpa only [hseg_j, List.head_reverse] using d.hbj₀
    have hbd := (T.case3A_no_boundary hP1 (j := 0) (i := d.i₀ - d.j₀)
      (by have := T.hk4; omega) (by omega) (by omega) hb0' hai').1
    omega
  · exact hinner d.r hjr (by omega) d.z (by rw [d.hTreq]; simp) d.ha0_z

/-- Dual minimal `Case3ABridge` obtained by rewiring `a₀ ~ z` into `T_r`: preserves `measure`! -/
private def Case3ABridge.dual {T : TwoCompCore β} (d : Case3ABridge T) : Case3ABridge T := by
  have hj₀1 := d.hj₀1; have hji := d.hji; have hi₀k := d.hi₀k; have hr1 := d.hr1; have hrk := d.hrk
  let Ts := splitByX T.X₁ d.P
  let xs := d.P.filter (fun u => decide (u ∈ T.X₁))
  let Ts1 := d.Lr.reverse :: (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse ++
    ((Ts[0]'(by rw [T.Ts_len d.hP]; omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1))
  let xs1 := (xs.take d.r).reverse ++ xs.drop d.r
  let P1 := interleave Ts1 xs1
  have hrew : T.IsValid P1 ∧ splitByX T.X₁ P1 = Ts1 ∧ P1.filter (fun u => decide (u ∈ T.X₁)) = xs1 :=
    T.rewire_head0_int d.hP d.hr1 d.hrk d.hLrne d.hRrne d.hTreq d.ha0_z
  have hP1 := hrew.1
  have hTs1 := hrew.2.1
  have hTs_len : Ts.length = T.k + 1 := T.Ts_len d.hP
  have htd_len : ((Ts.drop 1).take (d.r - 1)).length = d.r - 1 := by simp [hTs_len]; omega
  have hmid_len : (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length = d.r - 1 := by
    simp only [List.length_map, List.length_reverse, htd_len]
  have h0seg : (splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega) = d.Lr.reverse := by
    simp only [hTs1, Ts1, List.getElem_cons_zero]
  have hrseg : (splitByX T.X₁ P1)[d.r]'(by rw [T.Ts_len hP1]; omega) =
      (Ts[0]'(by omega)).reverse ++ d.z :: d.Rr := by
    have h1 : (splitByX T.X₁ P1)[d.r]'(by rw [T.Ts_len hP1]; omega) =
        Ts1[(d.r - 1) + 1]'(by simp [Ts1, hTs_len]; omega) := by
      simp only [hTs1]; congr 1; omega
    rw [h1]; dsimp only [Ts1]
    rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len])]
    simp only [hmid_len, Nat.sub_self, List.getElem_cons_zero]
  have hlt_seg : ∀ s (hs1 : 1 ≤ s) (hsr : s < d.r),
      (splitByX T.X₁ P1)[d.r - s]'(by rw [T.Ts_len hP1]; omega) = (Ts[s]'(by omega)).reverse := by
    intro s hs1 hsr
    have h1 : (splitByX T.X₁ P1)[d.r - s]'(by rw [T.Ts_len hP1]; omega) =
        Ts1[(d.r - s - 1) + 1]'(by simp [Ts1, hTs_len]; omega) := by
      simp only [hTs1]; congr 1; omega
    rw [h1]; dsimp only [Ts1]
    rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hmid_len]; omega)]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, List.getElem_drop, htd_len]
    congr 2; omega
  have hgt_seg : ∀ s (hsr : d.r < s) (hsk : s ≤ T.k),
      (splitByX T.X₁ P1)[s]'(by rw [T.Ts_len hP1]; omega) = Ts[s]'(by omega) := by
    intro s hsr hsk
    have h1 : (splitByX T.X₁ P1)[s]'(by rw [T.Ts_len hP1]; omega) =
        Ts1[(s - 1) + 1]'(by simp [Ts1, hTs_len]; omega) := by
      simp only [hTs1]; congr 1; omega
    rw [h1]; dsimp only [Ts1]
    rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len]; omega)]
    let tailZ := ((Ts[0]'(by omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1)
    have h2 : tailZ[s - 1 - (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) =
        tailZ[(s - d.r - 1) + 1]'(by simp [tailZ, hTs_len]; omega) := by
      congr 1; rw [hmid_len]; omega
    change tailZ[s - 1 - (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) = _
    rw [h2]; dsimp only [tailZ]; rw [List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  have ha0'_z : T.G.Adj (((splitByX T.X₁ P1)[0]'(by rw [T.Ts_len hP1]; omega)).head (T.Ts_ne hP1 _ (List.getElem_mem _))) d.z := by
    simp only [h0seg, List.head_reverse]; exact d.Lr_Rr_props.2.2.2.2.2.2.1
  exact if hle : d.r ≤ d.j₀ then
    { P := P1, hP := hP1, j₀ := d.j₀, i₀ := d.i₀, hj₀1 := d.hj₀1, hji := d.hji, hi₀k := d.hi₀k
      hbj₀ := by
        by_cases hlt : d.r < d.j₀
        · simpa only [hgt_seg d.j₀ hlt (by omega)] using d.hbj₀
        · have heq : d.j₀ = d.r := by omega
          have hseg : (splitByX T.X₁ P1)[d.j₀]'(by rw [T.Ts_len hP1]; omega) =
              (Ts[0]'(by omega)).reverse ++ d.z :: d.Rr := by simpa only [heq] using hrseg
          have hRl := d.Lr_Rr_props.2.2.2.2.2.1
          simp only [hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRrne, hRl]
          have hbeq : d.b d.r d.hrk = d.b d.j₀ (by omega) := by
            simp only [Case3ABridge.b, Case3ABridge.Tseg, heq]
          rw [hbeq]; exact d.hbj₀
      hai₀ := by simpa only [hgt_seg d.i₀ (by omega) (by omega)] using d.hai₀
      r := d.r, hr1 := d.hr1, hrk := d.hrk
      Lr := (Ts[0]'(by omega)).reverse, Rr := d.Rr, z := d.z
      hLrne := List.reverse_ne_nil_iff.mpr (T.Ts_ne d.hP _ (List.getElem_mem _))
      hRrne := d.hRrne, hTreq := hrseg, ha0_z := ha0'_z }
  else
    have hi₀r : d.i₀ < d.r := d.r_le_j0_or_i0_lt_r.resolve_left hle
    { P := P1, hP := hP1, j₀ := d.r - d.i₀, i₀ := d.r - d.j₀
      hj₀1 := by omega, hji := by omega, hi₀k := by omega
      hbj₀ := by simpa only [hlt_seg d.i₀ (by omega) hi₀r, List.getLast_reverse] using d.hai₀
      hai₀ := by simpa only [hlt_seg d.j₀ hj₀1 (by omega), List.head_reverse] using d.hbj₀
      r := d.r, hr1 := d.hr1, hrk := d.hrk
      Lr := (Ts[0]'(by omega)).reverse, Rr := d.Rr, z := d.z
      hLrne := List.reverse_ne_nil_iff.mpr (T.Ts_ne d.hP _ (List.getElem_mem _))
      hRrne := d.hRrne, hTreq := hrseg, ha0_z := ha0'_z }

private lemma Case3ABridge.dual_measure {T : TwoCompCore β} (d : Case3ABridge T) :
    d.dual.measure = d.measure := by
  dsimp only [Case3ABridge.dual, Case3ABridge.measure]
  split_ifs <;>
    (have h0 := (T.rewire_head0_int d.hP d.hr1 d.hrk d.hLrne d.hRrne d.hTreq d.ha0_z).2.1
     simp only [h0, List.getElem_cons_zero, List.length_reverse]; omega)

private def MinCase3ABridge.dual {T : TwoCompCore β} (d : MinCase3ABridge T) : MinCase3ABridge T :=
  { d.toCase3ABridge.dual with hmin := fun d' => by rw [d.toCase3ABridge.dual_measure]; exact d.hmin d' }

private lemma Case3ABridge.dual_Lr {T : TwoCompCore β} (d : Case3ABridge T) :
    d.dual.Lr = (d.Tseg 0 (Nat.zero_le _)).reverse := by
  dsimp only [Case3ABridge.dual, Case3ABridge.Tseg]; split_ifs <;> rfl

private lemma Case3ABridge.dual_T0 {T : TwoCompCore β} (d : Case3ABridge T) :
    d.dual.Tseg 0 (Nat.zero_le _) = d.Lr.reverse := by
  dsimp only [Case3ABridge.dual, Case3ABridge.Tseg]
  split_ifs <;>
    (have h0 := (T.rewire_head0_int d.hP d.hr1 d.hrk d.hLrne d.hRrne d.hTreq d.ha0_z).2.1
     simp only [h0, List.getElem_cons_zero])

private lemma Case3ABridge.dual_a0 {T : TwoCompCore β} (d : Case3ABridge T) :
    d.dual.a 0 (Nat.zero_le _) = d.ur := by
  simp only [Case3ABridge.a, d.dual_T0, List.head_reverse]; rfl

private lemma MinCase3ABridge.dual_Lr {T : TwoCompCore β} (d : MinCase3ABridge T) :
    d.dual.Lr = (d.Tseg 0 (Nat.zero_le _)).reverse := d.toCase3ABridge.dual_Lr

private lemma MinCase3ABridge.dual_T0 {T : TwoCompCore β} (d : MinCase3ABridge T) :
    d.dual.Tseg 0 (Nat.zero_le _) = d.Lr.reverse := d.toCase3ABridge.dual_T0

private lemma MinCase3ABridge.dual_a0 {T : TwoCompCore β} (d : MinCase3ABridge T) :
    d.dual.a 0 (Nat.zero_le _) = d.ur := d.toCase3ABridge.dual_a0

private lemma MinCase3ABridge.dual_splitByX {T : TwoCompCore β} (d : MinCase3ABridge T) :
    splitByX T.X₁ d.dual.P = d.Lr.reverse :: ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse ++
      (((splitByX T.X₁ d.P)[0]'(by rw [T.Ts_len d.hP]; omega)).reverse ++ d.z :: d.Rr) :: (splitByX T.X₁ d.P).drop (d.r + 1)) := by
  dsimp only [MinCase3ABridge.dual, Case3ABridge.dual]
  split_ifs <;> exact (T.rewire_head0_int d.hP d.hr1 d.hrk d.hLrne d.hRrne d.hTreq d.ha0_z).2.1

private lemma MinCase3ABridge.no_adj_a0_Lr {T : TwoCompCore β} (d : MinCase3ABridge T)
    {y : β} (hy : y ∈ d.Lr) : ¬ T.G.Adj (d.a 0 (Nat.zero_le _)) y := by
  intro hadj
  have ⟨_, _, _, _, hLh, _, _, _⟩ := d.Lr_Rr_props
  have hya : y ≠ d.Lr.head d.hLrne := fun h => by
    have hno := T.heads_nonadj d.hP (i := 0) (j := d.r) (by have := d.hr1; omega) d.hrk
    change ¬ T.G.Adj (d.a 0 (Nat.zero_le _)) (d.a d.r d.hrk) at hno
    exact hno (by rw [← hLh, ← h]; exact hadj)
  obtain ⟨L1, L2, hLreq⟩ := List.append_of_mem hy
  have hL1ne : L1 ≠ [] := by intro h; subst h; simp at hLreq; exact hya (by simp [hLreq])
  have hTreq' : (splitByX T.X₁ d.P)[d.r]'(by rw [T.Ts_len d.hP]; have := d.hrk; omega) =
      L1 ++ y :: (L2 ++ d.z :: d.Rr) := by
    rw [d.hTreq, hLreq]; simp [List.append_assoc]
  let d' : Case3ABridge T := {
    d.toCase3ABridge with
    Lr := L1, Rr := L2 ++ d.z :: d.Rr, z := y
    hLrne := hL1ne, hRrne := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    hTreq := hTreq', ha0_z := hadj }
  have hle := d.hmin d'
  have hlen : d.Lr.length = L1.length + 1 + L2.length := by rw [hLreq]; simp; omega
  dsimp only [Case3ABridge.measure, d'] at hle
  omega

private lemma MinCase3ABridge.no_adj_ur_T0 {T : TwoCompCore β} (d : MinCase3ABridge T)
    {x : β} (hx : x ∈ d.Tseg 0 (Nat.zero_le _)) : ¬ T.G.Adj d.ur x := by
  have h := d.dual.no_adj_a0_Lr (y := x) (by rw [d.dual_Lr, List.mem_reverse]; exact hx)
  simpa only [d.dual_a0] using h

private lemma MinCase3ABridge.T0_len_ge2 {T : TwoCompCore β} (d : MinCase3ABridge T) :
    2 ≤ (d.Tseg 0 (Nat.zero_le _)).length := by
  have hpos := List.length_pos_of_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem (by rw [T.Ts_len d.hP]; omega : 0 < _)))
  by_contra hlt
  have h1 : (d.Tseg 0 (Nat.zero_le _)).length = 1 := by dsimp only [Case3ABridge.Tseg] at hlt ⊢; omega
  have hzX : d.z ∈ T.X₁ := T.hno_noniso_sing₁ d.P d.hP.1 d.hP.2.1 d.hP.2.2 _ (List.getElem_mem _) h1
    (d.a 0 (Nat.zero_le _)) (List.head_mem _) d.z d.ha0_z
  exact T.Ts_not_X₁ (List.getElem_mem (by rw [T.Ts_len d.hP]; have := d.hrk; omega : d.r < _))
    (by rw [d.hTreq]; simp) hzX

private lemma MinCase3ABridge.Lr_len_ge2 {T : TwoCompCore β} (d : MinCase3ABridge T) :
    2 ≤ d.Lr.length := by
  have h := d.dual.T0_len_ge2
  simpa only [d.dual_T0, List.length_reverse] using h

private lemma MinCase3ABridge.ur_not_adj_b {T : TwoCompCore β} (d : MinCase3ABridge T)
    {m : ℕ} (hm : m ≤ T.k) : ¬ T.G.Adj d.ur (d.b m hm) := by
  have hr1 := d.hr1; have hrk := d.hrk
  by_cases hm0 : m = 0
  · subst hm0; exact d.no_adj_ur_T0 (List.getLast_mem _)
  · let Ts := splitByX T.X₁ d.P
    have hP1 := d.dual.hP
    have hTs1 := d.dual_splitByX
    have hTs_len : Ts.length = T.k + 1 := T.Ts_len d.hP
    have htd_len : ((Ts.drop 1).take (d.r - 1)).length = d.r - 1 := by simp [hTs_len]; omega
    have hmid_len : (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length = d.r - 1 := by
      simp only [List.length_map, List.length_reverse, htd_len]
    have ha0' : ((splitByX T.X₁ d.dual.P)[0]'(by rw [T.Ts_len hP1]; omega)).head (T.Ts_ne hP1 _ (List.getElem_mem _)) = d.ur := by
      simp only [hTs1, List.getElem_cons_zero, List.head_reverse]; rfl
    by_cases hmr : m < d.r
    · have hseg : (splitByX T.X₁ d.dual.P)[d.r - m]'(by rw [T.Ts_len hP1]; omega) = (Ts[m]'(by omega)).reverse := by
        have h1 : (splitByX T.X₁ d.dual.P)[d.r - m]'(by rw [T.Ts_len hP1]; omega) =
            (d.Lr.reverse :: (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse ++
              ((Ts[0]'(by omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1)))[(d.r - m - 1) + 1]'(by simp [hTs_len]; omega) := by
          simp only [hTs1]; congr 1; omega
        rw [h1, List.getElem_cons_succ, List.getElem_append_left (by rw [hmid_len]; omega)]
        simp only [List.getElem_map, List.getElem_reverse, List.getElem_take, List.getElem_drop, htd_len]
        congr 2; omega
      have hno := T.heads_nonadj hP1 (i := 0) (j := d.r - m) (by omega) (by omega)
      simpa only [ha0', hseg, List.head_reverse, Case3ABridge.b, Case3ABridge.Tseg] using hno
    · by_cases hmeq : m = d.r
      · subst hmeq
        have hseg : (splitByX T.X₁ d.dual.P)[d.r]'(by rw [T.Ts_len hP1]; omega) =
            (Ts[0]'(by omega)).reverse ++ d.z :: d.Rr := by
          have h1 : (splitByX T.X₁ d.dual.P)[d.r]'(by rw [T.Ts_len hP1]; omega) =
              (d.Lr.reverse :: (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse ++
                ((Ts[0]'(by omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1)))[(d.r - 1) + 1]'(by simp [hTs_len]; omega) := by
            simp only [hTs1]; congr 1; omega
          rw [h1, List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len])]
          simp only [hmid_len, Nat.sub_self, List.getElem_cons_zero]
        have hno := T.not_adj_head0_last_pos hP1 d.hr1 d.hrk
        rw [ha0'] at hno
        have hRl := d.Lr_Rr_props.2.2.2.2.2.1
        simpa only [hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRrne, hRl] using hno
      · have hseg : (splitByX T.X₁ d.dual.P)[m]'(by rw [T.Ts_len hP1]; omega) = Ts[m]'(by omega) := by
          have h1 : (splitByX T.X₁ d.dual.P)[m]'(by rw [T.Ts_len hP1]; omega) =
              (d.Lr.reverse :: (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse ++
                ((Ts[0]'(by omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1)))[(m - 1) + 1]'(by simp [hTs_len]; omega) := by
            simp only [hTs1]; congr 1; omega
          rw [h1, List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len]; omega)]
          let tailZ := ((Ts[0]'(by omega)).reverse ++ d.z :: d.Rr) :: Ts.drop (d.r + 1)
          have h2 : tailZ[m - 1 - (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) =
              tailZ[(m - d.r - 1) + 1]'(by simp [tailZ, hTs_len]; omega) := by
            congr 1; rw [hmid_len]; omega
          change tailZ[m - 1 - (((Ts.drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) = _
          rw [h2]; dsimp only [tailZ]; rw [List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
        have hno := T.not_adj_head0_last_pos hP1 (j := m) (by omega) hm
        simpa only [ha0', hseg, Case3ABridge.b, Case3ABridge.Tseg] using hno

/-- `T₀` is a clique for every minimal `Case3ABridge`. -/
private lemma MinCase3ABridge.T0_clique {T : TwoCompCore β} (d : MinCase3ABridge T) :
    ∀ u ∈ d.Tseg 0 (Nat.zero_le _), ∀ v ∈ d.Tseg 0 (Nat.zero_le _), u ≠ v → T.G.Adj u v := by
  have ⟨_, _, hcardI, hindI⟩ := T.I_R_spec d.hP
  have hTs_len : (splitByX T.X₁ d.P).length = T.k + 1 := T.Ts_len d.hP
  have h0 : 0 < (splitByX T.X₁ d.P).length := by omega
  let T0 := d.Tseg 0 (Nat.zero_le _)
  let a0 := d.a 0 (Nat.zero_le _)
  let b0 := d.b 0 (Nat.zero_le _)
  have hur_Tr : d.ur ∈ d.Tseg d.r d.hrk := by rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_left _ (List.getLast_mem d.hLrne)
  have hur_ne_br : d.ur ≠ d.b d.r d.hrk := by
    rw [← d.Lr_Rr_props.2.2.2.2.2.1]
    have hnd : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (by rw [T.Ts_len d.hP]; have := d.hrk; omega)
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj d.ur (List.getLast_mem d.hLrne) (d.Rr.getLast d.hRrne) (List.mem_cons_of_mem _ (List.getLast_mem d.hRrne))
  have hur_notI : d.ur ∉ T.I_R d.hP := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hur_Tr h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      by_cases hir : i.1 = d.r
      · exact hur_ne_br (hi.symm.trans (by simp [Case3ABridge.b, Case3ABridge.Tseg, hir]))
      · exact T.Ts_pair_disj d.hP (by rw [T.Ts_len d.hP]; have := d.hrk; omega) i.2 (Ne.symm hir) hur_Tr (hi ▸ List.getLast_mem _)
  have hur_noI : ∀ w ∈ T.I_R d.hP, ¬ T.G.Adj d.ur w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact fun hadj => T.Ts_not_X₁ (List.getElem_mem _) hur_Tr ((T.hr₁_adj _).mp hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
      exact d.ur_not_adj_b (m := i.1) (by have := i.2; omega)
  let IRp := insert d.ur (T.I_R d.hP)
  have hIRp_card : IRp.card = T.k + 3 := by rw [Finset.card_insert_of_notMem hur_notI, hcardI]
  have hIRp_ind : T.G.IsIndepSet (IRp : Set β) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hxy rfl
    · exact hur_noI y hy' hadj
    · exact hur_noI x hx' hadj.symm
    · exact hindI hx' hy' hxy hadj
  have hnot_mem_er : ∀ u ∈ T0, u ≠ b0 → u ∉ IRp.erase b0 := by
    intro u hu hub hm
    have ⟨_, hu'⟩ := Finset.mem_erase.mp hm
    rcases Finset.mem_insert.mp hu' with rfl | huI
    · exact T.Ts_pair_disj d.hP h0 (by rw [T.Ts_len d.hP]; have := d.hrk; omega) (by have := d.hr1; omega) hu hur_Tr
    · rcases Finset.mem_insert.mp huI with rfl | hu''
      · exact T.Ts_not_r₁ d.hP (List.getElem_mem h0) hu rfl
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu''
        by_cases hi0 : i.1 = 0
        · exact hub (hi.symm.trans (by simp [b0, Case3ABridge.b, Case3ABridge.Tseg, hi0]))
        · exact T.Ts_pair_disj d.hP h0 i.2 (Ne.symm hi0) hu (hi ▸ List.getLast_mem _)
  have ha0_ne_b0 : a0 ≠ b0 := ak3_head_ne_getLast (T.Ts_ne d.hP _ (List.getElem_mem h0)) (T.Ts_nodup d.hP h0) d.T0_len_ge2
  have hchord : T.G.Adj a0 b0 := by
    by_contra hn
    have ha0_not : a0 ∉ IRp := fun hm => hnot_mem_er a0 (List.head_mem _) ha0_ne_b0 (Finset.mem_erase.mpr ⟨ha0_ne_b0, hm⟩)
    have hind : T.G.IsIndepSet ((insert a0 IRp : Finset β) : Set β) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with hxa | hx' <;> rcases Finset.mem_insert.mp hy with hya | hy'
      · exact hxy (hxa.trans hya.symm)
      · rw [hxa] at hadj
        rcases Finset.mem_insert.mp hy' with rfl | hyI
        · exact d.no_adj_a0_Lr (List.getLast_mem d.hLrne) hadj
        · rcases Finset.mem_insert.mp hyI with rfl | hy''
          · exact T.Ts_not_X₁ (List.getElem_mem h0) (List.head_mem _) ((T.hr₁_adj _).mp hadj.symm)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy''
            by_cases hi0 : i.1 = 0
            · exact hn (by convert hadj using 1; simp [b0, Case3ABridge.b, Case3ABridge.Tseg, hi0])
            · exact T.not_adj_head0_last_pos d.hP (by omega) (by have := i.2; omega) hadj
      · rw [hya] at hadj
        rcases Finset.mem_insert.mp hx' with rfl | hxI
        · exact d.no_adj_a0_Lr (List.getLast_mem d.hLrne) hadj.symm
        · rcases Finset.mem_insert.mp hxI with rfl | hx''
          · exact T.Ts_not_X₁ (List.getElem_mem h0) (List.head_mem _) ((T.hr₁_adj _).mp hadj)
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx''
            by_cases hi0 : i.1 = 0
            · exact hn (by convert hadj.symm using 1; simp [b0, Case3ABridge.b, Case3ABridge.Tseg, hi0])
            · exact T.not_adj_head0_last_pos d.hP (by omega) (by have := i.2; omega) hadj.symm
      · exact hIRp_ind hx' hy' hxy hadj
    have hle := T.hα (insert a0 IRp) hind
    rw [Finset.card_insert_of_notMem ha0_not, hIRp_card] at hle; omega
  have hno_er : ∀ u ∈ T0, u ≠ b0 → ∀ w ∈ IRp.erase b0, ¬ T.G.Adj u w := by
    intro u hu hub w hw
    have ⟨hwb0, hw'⟩ := Finset.mem_erase.mp hw
    rcases Finset.mem_insert.mp hw' with rfl | hwI
    · exact fun hadj => d.no_adj_ur_T0 hu hadj.symm
    · rcases Finset.mem_insert.mp hwI with rfl | hw''
      · exact fun hadj => T.Ts_not_X₁ (List.getElem_mem h0) hu ((T.hr₁_adj _).mp hadj.symm)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw''
        have hi0 : i.1 ≠ 0 := fun h => hwb0 (by simp [b0, Case3ABridge.b, Case3ABridge.Tseg, h])
        exact T.front_nonlast_not_adj_last_pos d.hP hchord hu hub (by omega) (by have := i.2; omega)
  have hb0_mem : b0 ∈ IRp := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩))
  have hadj_b0 : ∀ u ∈ T0, u ≠ b0 → T.G.Adj u b0 := by
    intro u hu hub; by_contra hn
    have hu_not : u ∉ IRp := fun hm => hnot_mem_er u hu hub (Finset.mem_erase.mpr ⟨hub, hm⟩)
    have hind : T.G.IsIndepSet ((insert u IRp : Finset β) : Set β) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with hxu | hx' <;> rcases Finset.mem_insert.mp hy with hyu | hy'
      · exact hxy (hxu.trans hyu.symm)
      · by_cases hyb : y = b0
        · exact hn (hxu ▸ hyb ▸ hadj)
        · exact hno_er u hu hub y (Finset.mem_erase.mpr ⟨hyb, hy'⟩) (hxu ▸ hadj)
      · by_cases hxb : x = b0
        · exact hn (hyu ▸ hxb ▸ hadj.symm)
        · exact hno_er u hu hub x (Finset.mem_erase.mpr ⟨hxb, hx'⟩) (hyu ▸ hadj.symm)
      · exact hIRp_ind hx' hy' hxy hadj
    have hle := T.hα (insert u IRp) hind
    rw [Finset.card_insert_of_notMem hu_not, hIRp_card] at hle; omega
  intro u hu v hv huv
  by_cases hub : u = b0
  · exact hub ▸ (hadj_b0 v hv (fun h => huv (hub.trans h.symm))).symm
  · by_cases hvb : v = b0
    · exact hvb ▸ hadj_b0 u hu hub
    · by_contra hn
      have hind : T.G.IsIndepSet ((insert u (insert v (IRp.erase b0)) : Finset β) : Set β) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hxv | hxB <;> rcases hy with hyu | hyv | hyB
        · exact hxy (hxu.trans hyu.symm)
        · exact hn (hxu ▸ hyv ▸ hadj)
        · exact hno_er u hu hub y hyB (hxu ▸ hadj)
        · exact hn (hxv ▸ hyu ▸ hadj.symm)
        · exact hxy (hxv.trans hyv.symm)
        · exact hno_er v hv hvb y hyB (hxv ▸ hadj)
        · exact hno_er u hu hub x hxB (hyu ▸ hadj.symm)
        · exact hno_er v hv hvb x hxB (hyv ▸ hadj.symm)
        · exact hIRp_ind (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hxy hadj
      have hle := T.hα (insert u (insert v (IRp.erase b0))) hind
      rw [Finset.card_insert_of_notMem (by simp [huv, hnot_mem_er u hu hub]),
        Finset.card_insert_of_notMem (hnot_mem_er v hv hvb), Finset.card_erase_of_mem hb0_mem, hIRp_card] at hle
      omega

/-- `L_r` is a clique (by duality with `T₀`). -/
private lemma MinCase3ABridge.Lr_clique {T : TwoCompCore β} (d : MinCase3ABridge T) :
    ∀ u ∈ d.Lr, ∀ v ∈ d.Lr, u ≠ v → T.G.Adj u v := by
  have h := d.dual.T0_clique
  intro u hu v hv huv
  exact h u (by rw [d.dual_T0, List.mem_reverse]; exact hu) v (by rw [d.dual_T0, List.mem_reverse]; exact hv) huv

/-- `W₂ := {r₂, u_r} ∪ (I_R(P) \ {b_{j₀}})` is an independent set of size `k + 3` containing `b_k`. -/
private lemma MinCase3ABridge.W2_spec {T : TwoCompCore β} (d : MinCase3ABridge T) :
    let W2 := insert T.r₂ (insert d.ur ((T.I_R d.hP).erase (d.b d.j₀ (by have := d.hji; have := d.hi₀k; omega))))
    d.b T.k le_rfl ∈ W2 ∧ W2.card = T.k + 3 ∧ T.G.IsIndepSet (W2 : Set β) := by
  intro W2
  have ⟨_, _, hcardI, hindI⟩ := T.I_R_spec d.hP
  have hTs_len : (splitByX T.X₁ d.P).length = T.k + 1 := T.Ts_len d.hP
  have hjk : d.j₀ < T.k := by have := d.hji; have := d.hi₀k; omega
  have hbj₀I : d.b d.j₀ (by omega) ∈ T.I_R d.hP := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨⟨d.j₀, by omega⟩, Finset.mem_univ _, rfl⟩)
  have hbk_ne_bj₀ : d.b T.k le_rfl ≠ d.b d.j₀ (by omega) := fun h => by
    dsimp only [Case3ABridge.b, Case3ABridge.Tseg] at h
    exact T.Ts_pair_disj d.hP (i := T.k) (j := d.j₀) (by omega) (by omega) (by omega)
      (List.getLast_mem _) (h.symm ▸ List.getLast_mem _)
  have hbk_W2 : d.b T.k le_rfl ∈ W2 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨hbk_ne_bj₀, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨T.k, by omega⟩, Finset.mem_univ _, rfl⟩)⟩))
  have hur_Tr : d.ur ∈ d.Tseg d.r d.hrk := by rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_left _ (List.getLast_mem d.hLrne)
  have hur_notX₂ : d.ur ∉ T.X₂ := by
    have h := T.head0_not_X₂ d.dual.hP
    have h0 := d.dual_a0
    dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at h0
    rwa [h0] at h
  have hur_ne_br : d.ur ≠ d.b d.r d.hrk := by
    rw [← d.Lr_Rr_props.2.2.2.2.2.1]
    have hnd : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (by rw [T.Ts_len d.hP]; have := d.hrk; omega)
    exact (List.nodup_append.mp hnd).2.2 d.ur (List.getLast_mem d.hLrne) (d.Rr.getLast d.hRrne)
      (List.mem_cons_of_mem _ (List.getLast_mem d.hRrne))
  have hur_notI : d.ur ∉ (T.I_R d.hP).erase (d.b d.j₀ (by omega)) := by
    intro hm
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hm) with h1 | h2
    · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hur_Tr h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      by_cases hir : i.1 = d.r
      · exact hur_ne_br (hi.symm.trans (by simp [Case3ABridge.b, Case3ABridge.Tseg, hir]))
      · exact T.Ts_pair_disj d.hP (by rw [T.Ts_len d.hP]; have := d.hrk; omega) i.2 (Ne.symm hir) hur_Tr (hi ▸ List.getLast_mem _)
  have hr₂_not : T.r₂ ∉ insert d.ur ((T.I_R d.hP).erase (d.b d.j₀ (by omega))) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact T.Ts_not_r₂ d.hP (List.getElem_mem _) hur_Tr h1.symm
    · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase h2) with h3 | h4
      · exact T.hr_ne h3.symm
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h4
        exact T.Ts_not_r₂ d.hP (List.getElem_mem i.2) (List.getLast_mem _) hi
  have hW2_card : W2.card = T.k + 3 := by
    dsimp only [W2]
    rw [Finset.card_insert_of_notMem hr₂_not, Finset.card_insert_of_notMem hur_notI,
      Finset.card_erase_of_mem hbj₀I, hcardI]; omega
  have hr₂_no : ∀ w ∈ (T.I_R d.hP).erase (d.b d.j₀ (by omega)), ¬ T.G.Adj T.r₂ w := by
    intro w hw hadj
    have ⟨hwne, hwI⟩ := Finset.mem_erase.mp hw
    rcases Finset.mem_insert.mp hwI with rfl | hw'
    · exact T.not_adj_r₁_r₂ hadj.symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
      have hi_ne : i.1 ≠ d.j₀ := fun h => hwne (by simp [Case3ABridge.b, Case3ABridge.Tseg, h])
      have hwX₂ : ((splitByX T.X₁ d.P)[i.1]'i.2).getLast (T.Ts_ne d.hP _ (List.getElem_mem i.2)) ∈ T.X₂ :=
        (T.hr₂_adj _).mp hadj
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact T.X₂_inter_tails_unique d.hP hlt (by omega) hwX₂ d.hbj₀
      · exact T.X₂_inter_tails_unique d.hP hgt (by have := i.2; omega) d.hbj₀ hwX₂
  have hur_no : ∀ w ∈ (T.I_R d.hP).erase (d.b d.j₀ (by omega)), ¬ T.G.Adj d.ur w := by
    intro w hw
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hw) with rfl | hw'
    · exact fun hadj => T.Ts_not_X₁ (List.getElem_mem _) hur_Tr ((T.hr₁_adj _).mp hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw'
      exact d.ur_not_adj_b (m := i.1) (by have := i.2; omega)
  have hW2_ind : T.G.IsIndepSet (W2 : Set β) := by
    intro x hx y hy hxy hadj
    simp only [W2, Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hxB <;> rcases hy with rfl | rfl | hyB
    · exact hxy rfl
    · exact hur_notX₂ ((T.hr₂_adj _).mp hadj)
    · exact hr₂_no y hyB hadj
    · exact hur_notX₂ ((T.hr₂_adj _).mp hadj.symm)
    · exact hxy rfl
    · exact hur_no y hyB hadj
    · exact hr₂_no x hxB hadj.symm
    · exact hur_no x hxB hadj.symm
    · exact hindI (Finset.mem_of_mem_erase hxB) (Finset.mem_of_mem_erase hyB) hxy hadj
  exact ⟨hbk_W2, hW2_card, hW2_ind⟩

/-- `z^+ ≁ a_m` for every `1 ≤ m ≤ k`. -/
private lemma Case3ABridge.zp_not_adj_am {T : TwoCompCore β} (d : Case3ABridge T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ T.k) : ¬ T.G.Adj d.zp (d.a m hmk) := by
  intro hadj
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have ⟨_, _, hLch, _, hLh, _, huz, _⟩ := d.Lr_Rr_props
  obtain ⟨hRne, hRch, hRh, _⟩ := d.RtoRng_props hrk le_rfl
  by_cases hlt : m < d.r
  · have hPsp : d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) ::
        (T.rng d.P m (d.r - 1) ++ (d.xseg (d.r - 1) (by omega)) :: (d.Lr ++ d.z :: d.RtoRng T.k le_rfl)) := by
      have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : m - 1 < T.k) le_rfl)
      have h2 := T.rng_split d.hP (lo := m) (m := d.r - 1) (hi := T.k) (by omega) (by omega) le_rfl
      have h3 := d.rng_split_z (lo := d.r) (hi := T.k) le_rfl hrk le_rfl
      have hLr_eq : d.rngToL d.r = d.Lr := by simp [Case3ABridge.rngToL]
      rw [hLr_eq] at h3
      have hi1 : m - 1 + 1 = m := by omega
      have hi2 : d.r - 1 + 1 = d.r := by omega
      rw [hi1] at h1; rw [hi2, h3] at h2
      calc d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k := h1
        _ = _ := by rw [h2]; rfl
    let P1 := (T.rng d.P 0 (m - 1)).reverse
    let P2 := d.Lr.reverse
    let P3 := (T.rng d.P m (d.r - 1)).reverse
    let P4 := d.RtoRng T.k le_rfl
    let Q := T.r₁ :: (d.xseg (m - 1) (by omega)) :: (P1 ++ d.z :: (P2 ++ (d.xseg (d.r - 1) (by omega)) :: (P3 ++ P4)))
    have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (T.rng_ne d.hP (Nat.zero_le _) (by omega))
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLrne
    have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr (T.rng_ne d.hP (by omega) (by omega))
    have h34 : (P3 ++ P4).IsChain T.G.Adj :=
      m_chain_app (isChain_reverse_of (T.rng_chain d.hP (by omega) (by omega))) hRch hP3ne hRne
        (by rw [List.getLast_reverse, T.rng_head d.hP (by omega) (by omega), hRh]; exact hadj.symm)
    have h234 : (P2 ++ (d.xseg (d.r - 1) (by omega)) :: (P3 ++ P4)).IsChain T.G.Adj := by
      refine m_chain_app_cons (isChain_reverse_of hLch) h34 hP2ne (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ ?_
      · rw [List.getLast_reverse, hLh]
        have hxa := (T.Ts_adj_xs d.hP (i := d.r - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : d.r - 1 + 1 = d.r := by omega
        simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hidx] using hxa.symm
      · rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, T.rng_last d.hP (by omega) (by omega)]
        exact (T.Ts_adj_xs d.hP (i := d.r - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
    have h1234 : (P1 ++ d.z :: (P2 ++ (d.xseg (d.r - 1) (by omega)) :: (P3 ++ P4))).IsChain T.G.Adj :=
      m_chain_app_cons (isChain_reverse_of (T.rng_chain d.hP (Nat.zero_le _) (by omega))) h234 hP1ne
        (List.append_ne_nil_of_left_ne_nil hP2ne _)
        (by rw [List.getLast_reverse, T.rng_head d.hP (Nat.zero_le _) (by omega)]; exact d.ha0_z)
        (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse]; exact huz.symm)
    have hQch : Q.IsChain T.G.Adj :=
      List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
          (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, T.rng_last d.hP (Nat.zero_le _) (by omega)]
              exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm) h1234⟩
    have hperm : Q.Perm (T.r₁ :: d.P) := by
      rw [hPsp, List.perm_iff_count]; intro v
      simp only [Q, P1, P2, P3, P4, List.count_cons, List.count_append, List.count_reverse]; omega
    exact T.contradict_of_perm1 d.hP hQch hperm
  · by_cases hmeq : m = d.r
    · subst hmeq
      have hPsp : d.P = T.rng d.P 0 (d.r - 1) ++ (d.xseg (d.r - 1) (by omega)) :: (d.Lr ++ d.z :: d.RtoRng T.k le_rfl) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : d.r - 1 < T.k) le_rfl)
        have h2 := d.rng_split_z (lo := d.r) (hi := T.k) le_rfl hrk le_rfl
        have hLr_eq : d.rngToL d.r = d.Lr := by simp [Case3ABridge.rngToL]
        have hi1 : d.r - 1 + 1 = d.r := by omega
        rw [hLr_eq] at h2; rw [hi1, h2] at h1; exact h1
      let P1 := (T.rng d.P 0 (d.r - 1)).reverse
      let P2 := d.Lr.reverse
      let P3 := d.RtoRng T.k le_rfl
      let Q := T.r₁ :: (d.xseg (d.r - 1) (by omega)) :: (P1 ++ d.z :: (P2 ++ P3))
      have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (T.rng_ne d.hP (Nat.zero_le _) (by omega))
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr d.hLrne
      have h23 : (P2 ++ P3).IsChain T.G.Adj :=
        m_chain_app (isChain_reverse_of hLch) hRch hP2ne hRne
          (by rw [List.getLast_reverse, hLh, hRh]; exact hadj.symm)
      have h123 : (P1 ++ d.z :: (P2 ++ P3)).IsChain T.G.Adj :=
        m_chain_app_cons (isChain_reverse_of (T.rng_chain d.hP (Nat.zero_le _) (by omega))) h23 hP1ne
          (List.append_ne_nil_of_left_ne_nil hP2ne _)
          (by rw [List.getLast_reverse, T.rng_head d.hP (Nat.zero_le _) (by omega)]; exact d.ha0_z)
          (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse]; exact huz.symm)
      have hQch : Q.IsChain T.G.Adj :=
        List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
            (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, T.rng_last d.hP (Nat.zero_le _) (by omega)]
                exact (T.Ts_adj_xs d.hP (i := d.r - 1) (by rw [T.xs_len d.hP]; omega)).1.symm) h123⟩
      have hperm : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, P1, P2, P3, List.count_cons, List.count_append, List.count_reverse]; omega
      exact T.contradict_of_perm1 d.hP hQch hperm
    · have hrm : d.r < m := by omega
      have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) ::
          (d.rngToL 1 ++ d.z :: (d.RtoRng (m - 1) (by omega) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k)) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
        rw [T.rng_self d.hP (Nat.zero_le _)] at h1
        have h2 := T.rng_split d.hP (lo := 1) (m := m - 1) (hi := T.k) (by omega) (by omega) le_rfl
        have h3 := d.rng_split_z (lo := 1) (hi := m - 1) hr1 (by omega) (by omega)
        have hi : m - 1 + 1 = m := by omega
        rw [hi, h3] at h2
        calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: T.rng d.P 1 T.k := h1
          _ = _ := by rw [h2]; simp only [Case3ABridge.Tseg, Case3ABridge.xseg, List.append_assoc, List.cons_append]
      obtain ⟨hL1ne, hL1ch, _, hL1l⟩ := d.rngToL_props hr1
      obtain ⟨hRmne, hRmch, hRmh, hRml⟩ := d.RtoRng_props (hi := m - 1) (by omega) (by omega)
      let P1 := d.rngToL 1
      let P2 := d.Tseg 0 (Nat.zero_le _)
      let P3 := (d.RtoRng (m - 1) (by omega)).reverse
      let P4 := T.rng d.P m T.k
      let Q := P1 ++ d.z :: (P2 ++ (d.xseg 0 (by omega)) :: T.r₁ :: (d.xseg (m - 1) (by omega)) :: (P3 ++ P4))
      have hP2ne : P2 ≠ [] := T.Ts_ne d.hP _ (List.getElem_mem _)
      have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hRmne
      have hP4ne : P4 ≠ [] := T.rng_ne d.hP hmk le_rfl
      have h34 : (P3 ++ P4).IsChain T.G.Adj :=
        m_chain_app (isChain_reverse_of hRmch) (T.rng_chain d.hP hmk le_rfl) hP3ne hP4ne
          (by rw [List.getLast_reverse, hRmh, T.rng_head d.hP hmk le_rfl]; exact hadj)
      have h234 : (P2 ++ (d.xseg 0 (by omega)) :: T.r₁ :: (d.xseg (m - 1) (by omega)) :: (P3 ++ P4)).IsChain T.G.Adj := by
        refine m_chain_app_cons (T.Ts_chain d.hP _) ?_ hP2ne (List.cons_ne_nil _ _)
          (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).1
          ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
        refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ h34⟩
        rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, hRml]
        exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
      have hQch : Q.IsChain T.G.Adj :=
        m_chain_app_cons hL1ch h234 hL1ne (List.append_ne_nil_of_left_ne_nil hP2ne _)
          (by rw [hL1l]; exact huz) (by rw [List.head_append_of_ne_nil hP2ne]; exact d.ha0_z.symm)
      have hperm : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, P1, P2, P3, P4, List.count_cons, List.count_append, List.count_reverse]; omega
      exact T.contradict_of_perm1 d.hP hQch hperm

/-- `z^+ ≁ b₀`. -/
private lemma Case3ABridge.zp_not_adj_b0 {T : TwoCompCore β} (d : Case3ABridge T) :
    ¬ T.G.Adj d.zp (d.b 0 (Nat.zero_le _)) := by
  intro hadj
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have ⟨_, _, _, _, _, _, huz, _⟩ := d.Lr_Rr_props
  obtain ⟨hL1ne, hL1ch, hL1h, hL1l⟩ := d.rngToL_props hr1
  obtain ⟨hRne, hRch, hRh, _⟩ := d.RtoRng_props hrk le_rfl
  have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: (d.rngToL 1 ++ d.z :: d.RtoRng T.k le_rfl) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
    rw [T.rng_self d.hP (Nat.zero_le _), d.rng_split_z hr1 hrk le_rfl] at h1; exact h1
  let P1 := (d.RtoRng T.k le_rfl).reverse
  let P2 := (d.Tseg 0 (Nat.zero_le _)).reverse
  let P3 := (d.rngToL 1).reverse
  let Q := P1 ++ P2 ++ d.z :: (P3 ++ [d.xseg 0 (by omega), T.r₁])
  have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr hRne
  have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (T.Ts_ne d.hP _ (List.getElem_mem _))
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hL1ne
  have h12 : (P1 ++ P2).IsChain T.G.Adj :=
    m_chain_app (isChain_reverse_of hRch) (isChain_reverse_of (T.Ts_chain d.hP _)) hP1ne hP2ne
      (by rw [List.getLast_reverse, hRh, List.head_reverse]; exact hadj)
  have h3x : (P3 ++ [d.xseg 0 (by omega), T.r₁]).IsChain T.G.Adj :=
    m_chain_app (isChain_reverse_of hL1ch)
      (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm, List.isChain_singleton _⟩)
      hP3ne (List.cons_ne_nil _ _)
      (by rw [List.getLast_reverse, hL1h, List.head_cons]; exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2.symm)
  have hQch : Q.IsChain T.G.Adj :=
    m_chain_app_cons h12 h3x (List.append_ne_nil_of_left_ne_nil hP1ne _) (List.append_ne_nil_of_left_ne_nil hP3ne _)
      (by rw [List.getLast_append_of_ne_nil _ hP2ne, List.getLast_reverse]; exact d.ha0_z)
      (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, hL1l]; exact huz.symm)
  have hperm : Q.Perm (T.r₁ :: d.P) := by
    rw [hPsp, List.perm_iff_count]; intro v
    simp only [Q, P1, P2, P3, List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega
  exact T.contradict_of_perm1 d.hP hQch hperm

/-- `z^+ ≁ b_k` when `r < k`. -/
private lemma Case3ABridge.zp_not_adj_bk {T : TwoCompCore β} (d : Case3ABridge T) (hrk_lt : d.r < T.k) :
    ¬ T.G.Adj d.zp (d.b T.k le_rfl) := by
  intro hadj
  have hr1 := d.hr1; have hk4 := T.hk4
  have ⟨_, _, _, _, _, _, huz, _⟩ := d.Lr_Rr_props
  obtain ⟨hL1ne, hL1ch, _, hL1l⟩ := d.rngToL_props hr1
  obtain ⟨hRmne, hRmch, hRmh, hRml⟩ := d.RtoRng_props (hi := T.k - 1) (by omega) (by omega)
  have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) ::
      (d.rngToL 1 ++ d.z :: (d.RtoRng (T.k - 1) (by omega) ++ (d.xseg (T.k - 1) (by omega)) :: d.Tseg T.k le_rfl)) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
    rw [T.rng_self d.hP (Nat.zero_le _)] at h1
    have h2 := T.rng_split d.hP (lo := 1) (m := T.k - 1) (hi := T.k) (by omega) (by omega) le_rfl
    have h3 := d.rng_split_z (lo := 1) (hi := T.k - 1) hr1 (by omega) (by omega)
    have hi : T.k - 1 + 1 = T.k := by omega
    rw [hi, T.rng_self d.hP le_rfl, h3] at h2
    calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: T.rng d.P 1 T.k := h1
      _ = _ := by rw [h2]; simp only [Case3ABridge.Tseg, Case3ABridge.xseg, List.append_assoc, List.cons_append]
  let P1 := d.rngToL 1
  let P2 := d.Tseg 0 (Nat.zero_le _)
  let P3 := (d.RtoRng (T.k - 1) (by omega)).reverse
  let P4 := (d.Tseg T.k le_rfl).reverse
  let Q := P1 ++ d.z :: (P2 ++ (d.xseg 0 (by omega)) :: T.r₁ :: (d.xseg (T.k - 1) (by omega)) :: (P3 ++ P4))
  have hP2ne : P2 ≠ [] := T.Ts_ne d.hP _ (List.getElem_mem _)
  have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hRmne
  have hP4ne : P4 ≠ [] := List.reverse_ne_nil_iff.mpr (T.Ts_ne d.hP _ (List.getElem_mem _))
  have h34 : (P3 ++ P4).IsChain T.G.Adj :=
    m_chain_app (isChain_reverse_of hRmch) (isChain_reverse_of (T.Ts_chain d.hP _)) hP3ne hP4ne
      (by rw [List.getLast_reverse, hRmh, List.head_reverse]; exact hadj)
  have h234 : (P2 ++ (d.xseg 0 (by omega)) :: T.r₁ :: (d.xseg (T.k - 1) (by omega)) :: (P3 ++ P4)).IsChain T.G.Adj := by
    refine m_chain_app_cons (T.Ts_chain d.hP _) ?_ hP2ne (List.cons_ne_nil _ _)
      (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).1
      ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
    refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
      isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP3ne _) ?_ h34⟩
    rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, hRml]
    exact (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
  have hQch : Q.IsChain T.G.Adj :=
    m_chain_app_cons hL1ch h234 hL1ne (List.append_ne_nil_of_left_ne_nil hP2ne _)
      (by rw [hL1l]; exact huz) (by rw [List.head_append_of_ne_nil hP2ne]; exact d.ha0_z.symm)
  have hperm : Q.Perm (T.r₁ :: d.P) := by
    rw [hPsp, List.perm_iff_count]; intro v
    simp only [Q, P1, P2, P3, P4, List.count_cons, List.count_append, List.count_reverse]; omega
  exact T.contradict_of_perm1 d.hP hQch hperm

/-- `a_k ≁ b_k` when `r = k`. -/
private lemma Case3ABridge.ak_not_adj_bk_of_r_eq_k {T : TwoCompCore β} (d : Case3ABridge T) (hrk_eq : d.r = T.k) :
    ¬ T.G.Adj (d.a T.k le_rfl) (d.b T.k le_rfl) := by
  intro hadj
  have hk4 := T.hk4
  have ⟨_, _, hLch, hRch, hLh, hRl, huz, _⟩ := d.Lr_Rr_props
  have hPsp : d.P = T.rng d.P 0 (T.k - 1) ++ (d.xseg (T.k - 1) (by omega)) :: (d.Lr ++ d.z :: d.Rr) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : T.k - 1 < T.k) le_rfl)
    have hi : T.k - 1 + 1 = T.k := by omega
    rw [hi, T.rng_self d.hP le_rfl] at h1
    have hTk : (splitByX T.X₁ d.P)[T.k]'(by rw [T.Ts_len d.hP]; omega) = d.Lr ++ d.z :: d.Rr := by
      simpa only [hrk_eq] using d.hTreq
    rw [hTk] at h1; exact h1
  have hLh' : d.Lr.head d.hLrne = d.a T.k le_rfl := hLh.trans (by simp only [Case3ABridge.a, Case3ABridge.Tseg, hrk_eq])
  have hRl' : d.Rr.getLast d.hRrne = d.b T.k le_rfl := hRl.trans (by simp only [Case3ABridge.b, Case3ABridge.Tseg, hrk_eq])
  let P1 := T.rng d.P 0 (T.k - 1)
  let Q := d.Rr ++ d.Lr ++ d.z :: (P1 ++ [d.xseg (T.k - 1) (by omega), T.r₁])
  have hP1ne : P1 ≠ [] := T.rng_ne d.hP (Nat.zero_le _) (by omega)
  have hRL : (d.Rr ++ d.Lr).IsChain T.G.Adj :=
    m_chain_app hRch hLch d.hRrne d.hLrne (by rw [hRl', hLh']; exact hadj.symm)
  have hEnd : (P1 ++ [d.xseg (T.k - 1) (by omega), T.r₁]).IsChain T.G.Adj :=
    m_chain_app (T.rng_chain d.hP (Nat.zero_le _) (by omega))
      (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm, List.isChain_singleton _⟩)
      hP1ne (List.cons_ne_nil _ _)
      (by rw [T.rng_last d.hP (Nat.zero_le _) (by omega), List.head_cons]; exact (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).1)
  have hQch : Q.IsChain T.G.Adj :=
    m_chain_app_cons hRL hEnd (List.append_ne_nil_of_left_ne_nil d.hRrne _) (List.append_ne_nil_of_left_ne_nil hP1ne _)
      (by rw [List.getLast_append_of_ne_nil _ d.hLrne]; exact huz)
      (by rw [List.head_append_of_ne_nil hP1ne, T.rng_head d.hP (Nat.zero_le _) (by omega)]; exact d.ha0_z.symm)
  have hperm : Q.Perm (T.r₁ :: d.P) := by
    rw [hPsp, List.perm_iff_count]; intro v
    simp only [Q, P1, List.count_cons, List.count_append, List.count_nil]; omega
  exact T.contradict_of_perm1 d.hP hQch hperm

/-- For any `u ∈ T₀ \ {a₀}` on a minimal `Case3ABridge`, `u ≁ z^+`. -/
private lemma MinCase3ABridge.T0_ne_a0_not_adj_zp {T : TwoCompCore β} (d : MinCase3ABridge T)
    {u : β} (huT0 : u ∈ d.Tseg 0 (Nat.zero_le _)) (hua0 : u ≠ d.a 0 (Nat.zero_le _)) :
    ¬ T.G.Adj u d.zp := by
  intro hadj
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have hclq := d.T0_clique
  obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
    clique_chain_between_bj
      (fun x hx y hy hxy => hclq x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy)
      (List.mem_toFinset.mpr (List.head_mem _)) (List.mem_toFinset.mpr huT0) hua0.symm
  have hH0perm : H0.Perm (d.Tseg 0 (Nat.zero_le _)) :=
    (List.perm_ext_iff_of_nodup hH0nd (T.Ts_nodup d.hP (i := 0) (by rw [T.Ts_len d.hP]; omega))).mpr
      (fun v => by simpa [Case3ABridge.Tseg] using hH0mem v)
  have ⟨_, _, _, _, _, _, huz, _⟩ := d.Lr_Rr_props
  obtain ⟨hL1ne, hL1ch, hL1h, hL1l⟩ := d.rngToL_props hr1
  obtain ⟨hRne, hRch, hRh, _⟩ := d.RtoRng_props hrk le_rfl
  have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: (d.rngToL 1 ++ d.z :: d.RtoRng T.k le_rfl) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
    rw [T.rng_self d.hP (Nat.zero_le _), d.rng_split_z hr1 hrk le_rfl] at h1; exact h1
  let Q := T.r₁ :: (d.xseg 0 (by omega)) :: (d.rngToL 1 ++ d.z :: (H0 ++ d.RtoRng T.k le_rfl))
  have h23 : (H0 ++ d.RtoRng T.k le_rfl).IsChain T.G.Adj :=
    m_chain_app hH0ch hRch hH0ne hRne (by rw [hH0l, hRh]; exact hadj)
  have h123 : (d.rngToL 1 ++ d.z :: (H0 ++ d.RtoRng T.k le_rfl)).IsChain T.G.Adj :=
    m_chain_app_cons hL1ch h23 hL1ne (List.append_ne_nil_of_left_ne_nil hH0ne _)
      (by rw [hL1l]; exact huz) (by rw [List.head_append_of_ne_nil hH0ne, hH0h]; exact d.ha0_z.symm)
  have hQch : Q.IsChain T.G.Adj :=
    List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
      isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hL1ne _)
        (by rw [List.head_append_of_ne_nil hL1ne, hL1h]; exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2) h123⟩
  have hperm : Q.Perm (T.r₁ :: d.P) := by
    rw [hPsp, List.perm_iff_count]; intro v
    simp only [Q, List.count_cons, List.count_append, hH0perm.count_eq]; omega
  exact T.contradict_of_perm1 d.hP hQch hperm

/-- When `|T₀| = 2` and `a₀ ~ z^+`, `b₀ ≁ a_m` for every `1 ≤ m ≤ k`. -/
private lemma Case3ABridge.b0_not_adj_am_of_T0_pair_a0_zp {T : TwoCompCore β} (d : Case3ABridge T)
    (hT02 : (d.Tseg 0 (Nat.zero_le _)).length = 2) (ha0zp : T.G.Adj (d.a 0 (Nat.zero_le _)) d.zp)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ T.k) : ¬ T.G.Adj (d.b 0 (Nat.zero_le _)) (d.a m hmk) := by
  intro hadj
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have hT0eq : d.Tseg 0 (Nat.zero_le _) = [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] := by
    cases h : d.Tseg 0 (Nat.zero_le _) with
    | nil => rw [h] at hT02; simp at hT02
    | cons x t =>
      cases t with
      | nil => rw [h] at hT02; simp at hT02
      | cons y s =>
        cases s with
        | nil =>
          have hx : d.a 0 (Nat.zero_le _) = x := by simp [Case3ABridge.a, h]
          have hy : d.b 0 (Nat.zero_le _) = y := by simp [Case3ABridge.b, h]
          rw [hx, hy]
        | cons _ _ => rw [h] at hT02; simp at hT02
  have ha0b0 : T.G.Adj (d.a 0 (Nat.zero_le _)) (d.b 0 (Nat.zero_le _)) := by
    have h0ch : (d.Tseg 0 (Nat.zero_le _)).IsChain T.G.Adj := T.Ts_chain d.hP (i := 0) (by rw [T.Ts_len d.hP]; omega)
    rw [hT0eq] at h0ch; exact (List.isChain_cons_cons.mp h0ch).1
  have ⟨_, _, _, _, _, _, huz, _⟩ := d.Lr_Rr_props
  by_cases hmr : m ≤ d.r
  · obtain ⟨hLmne, hLmch, hLmh, hLml⟩ := d.rngToL_props hmr
    obtain ⟨hRne, hRch, hRh, _⟩ := d.RtoRng_props hrk le_rfl
    let Post := d.b 0 (Nat.zero_le _) :: (d.rngToL m ++ d.z :: d.a 0 (Nat.zero_le _) :: d.RtoRng T.k le_rfl)
    have hPost_ch : Post.IsChain T.G.Adj := by
      refine isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hLmne _)
        (by rw [List.head_append_of_ne_nil hLmne, hLmh]; exact hadj) ?_
      refine m_chain_app_cons hLmch
        (isChain_cons_of_head hRne (by rw [hRh]; exact ha0zp) hRch)
        hLmne (List.cons_ne_nil _ _) (by rw [hLml]; exact huz) d.ha0_z.symm
    by_cases hm_gt1 : 1 < m
    · have hPsp : d.P = [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] ++ (d.xseg 0 (by omega)) ::
          (T.rng d.P 1 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: (d.rngToL m ++ d.z :: d.RtoRng T.k le_rfl)) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
        rw [T.rng_self d.hP (Nat.zero_le _)] at h1
        have h2 := T.rng_split d.hP (lo := 1) (m := m - 1) (hi := T.k) (by omega) (by omega) le_rfl
        have hi : m - 1 + 1 = m := by omega
        rw [hi, d.rng_split_z hmr hrk le_rfl] at h2
        calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: T.rng d.P 1 T.k := h1
          _ = _ := by rw [hT0eq, h2]; rfl
      let Pref := T.r₁ :: (d.xseg (m - 1) (by omega)) :: ((T.rng d.P 1 (m - 1)).reverse ++ [d.xseg 0 (by omega)])
      let Q := Pref ++ Post
      have hMne := T.rng_ne d.hP (lo := 1) (hi := m - 1) (by omega) (by omega)
      have hPref_ch : Pref.IsChain T.G.Adj := by
        refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hMne) _) ?_ ?_⟩
        · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hMne), List.head_reverse,
            T.rng_last d.hP (by omega) (by omega)]
          exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
        · exact m_chain_app (isChain_reverse_of (T.rng_chain d.hP (by omega) (by omega)))
            (List.isChain_singleton _) (List.reverse_ne_nil_iff.mpr hMne) (List.cons_ne_nil _ _)
            (by rw [List.getLast_reverse, T.rng_head d.hP (by omega) (by omega), List.head_singleton]
                exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2.symm)
      have hQch : Q.IsChain T.G.Adj :=
        m_chain_app hPref_ch hPost_ch (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (by rw [List.getLast_cons (List.cons_ne_nil _ _),
                List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
                List.getLast_append_singleton, List.head_cons]
              exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).1.symm)
      have hperm : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, Pref, Post, List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega
      exact T.contradict_of_perm1 d.hP hQch hperm
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      have hPsp : d.P = [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] ++ (d.xseg 0 (by omega)) ::
          (d.rngToL 1 ++ d.z :: d.RtoRng T.k le_rfl) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
        rw [T.rng_self d.hP (Nat.zero_le _), d.rng_split_z hr1 hrk le_rfl] at h1
        change d.P = d.Tseg 0 (Nat.zero_le _) ++ _ at h1; rwa [hT0eq] at h1
      let Q := T.r₁ :: (d.xseg 0 (by omega)) :: Post
      have hQch : Q.IsChain T.G.Adj :=
        List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
          List.isChain_cons_cons.mpr ⟨(T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).1.symm, hPost_ch⟩⟩
      have hperm : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, Post, List.count_cons, List.count_append, List.count_nil]; omega
      exact T.contradict_of_perm1 d.hP hQch hperm
  · have hrm : d.r < m := by omega
    obtain ⟨hL1ne, hL1ch, hL1h, hL1l⟩ := d.rngToL_props hr1
    obtain ⟨hRmne, hRmch, hRmh, hRml⟩ := d.RtoRng_props (hi := m - 1) (by omega) (by omega)
    have hPsp : d.P = [d.a 0 (Nat.zero_le _), d.b 0 (Nat.zero_le _)] ++ (d.xseg 0 (by omega)) ::
        (d.rngToL 1 ++ d.z :: (d.RtoRng (m - 1) (by omega) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k)) := by
      have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
      rw [T.rng_self d.hP (Nat.zero_le _)] at h1
      have h2 := T.rng_split d.hP (lo := 1) (m := m - 1) (hi := T.k) (by omega) (by omega) le_rfl
      have h3 := d.rng_split_z (lo := 1) (hi := m - 1) hr1 (by omega) (by omega)
      have hi : m - 1 + 1 = m := by omega
      rw [hi, h3] at h2
      calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: T.rng d.P 1 T.k := h1
        _ = _ := by rw [hT0eq, h2]; simp only [Case3ABridge.xseg, List.append_assoc, List.cons_append]
    let P1 := (d.rngToL 1).reverse
    let P2 := (d.RtoRng (m - 1) (by omega)).reverse
    let P3 := T.rng d.P m T.k
    let Q := d.z :: (P1 ++ (d.xseg 0 (by omega)) :: T.r₁ :: (d.xseg (m - 1) (by omega)) ::
      (P2 ++ d.a 0 (Nat.zero_le _) :: d.b 0 (Nat.zero_le _) :: P3))
    have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr hL1ne
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr hRmne
    have hP3ne : P3 ≠ [] := T.rng_ne d.hP hmk le_rfl
    have h23 : (P2 ++ d.a 0 (Nat.zero_le _) :: d.b 0 (Nat.zero_le _) :: P3).IsChain T.G.Adj :=
      m_chain_app_cons (isChain_reverse_of hRmch)
        (isChain_cons_of_head hP3ne (by rw [T.rng_head d.hP hmk le_rfl]; exact hadj) (T.rng_chain d.hP hmk le_rfl))
        hP2ne (List.cons_ne_nil _ _) (by rw [List.getLast_reverse, hRmh]; exact ha0zp.symm) ha0b0
    have hQch : Q.IsChain T.G.Adj := by
      refine isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP1ne _)
        (by rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, hL1l]; exact huz.symm) ?_
      refine m_chain_app_cons (isChain_reverse_of hL1ch) ?_ hP1ne (List.cons_ne_nil _ _)
        (by rw [List.getLast_reverse, hL1h]; exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2.symm)
        ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
      refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ h23⟩
      rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, hRml]
      exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
    have hperm : Q.Perm (T.r₁ :: d.P) := by
      rw [hPsp, List.perm_iff_count]; intro v
      simp only [Q, P1, P2, P3, List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega
    exact T.contradict_of_perm1 d.hP hQch hperm

/-- **Universal Dual MIS `I_L^*`**: on any minimal `Case3ABridge`, there exists `w₀ ∈ T₀` such that
`I_L^* := {r₁, w₀, z^+, a₁, …, a_k}` is an independent set of size `k + 3`. -/
private lemma MinCase3ABridge.universal_dual_MIS {T : TwoCompCore β} (d : MinCase3ABridge T) :
    ∃ w₀ ∈ d.Tseg 0 (Nat.zero_le _),
      let IL := insert T.r₁ (insert w₀ (insert d.zp
        (Finset.univ.image (fun i : Fin T.k => d.a (i.1 + 1) (by omega)))))
      IL.card = T.k + 3 ∧ T.G.IsIndepSet (IL : Set β) := by
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have hT0ge2 := d.T0_len_ge2
  -- First pick `w₀ ∈ T₀` avoiding `z^+` and every `a_m` (`1 ≤ m ≤ k`)!
  have hw₀_ex : ∃ w₀ ∈ d.Tseg 0 (Nat.zero_le _),
      ¬ T.G.Adj w₀ d.zp ∧ ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ T.k), ¬ T.G.Adj w₀ (d.a m hmk) := by
    by_cases ha0zp : T.G.Adj (d.a 0 (Nat.zero_le _)) d.zp
    · by_cases hlen3 : 3 ≤ (d.Tseg 0 (Nat.zero_le _)).length
      · let T0 := d.Tseg 0 (Nat.zero_le _)
        have hT03 : 3 ≤ T0.length := hlen3
        have hT0nd := T.Ts_nodup d.hP (i := 0) (by rw [T.Ts_len d.hP]; omega)
        have h1lt : 1 < T0.length := by omega
        let w₀ := T0[1]'h1lt
        have hw₀T : w₀ ∈ T0 := List.getElem_mem h1lt
        have hw₀a : w₀ ≠ d.a 0 (Nat.zero_le _) := by
          intro h
          have heq : T0[1]'h1lt = T0[0]'(by omega) := h.trans (List.head_eq_getElem _)
          have := (List.Nodup.getElem_inj_iff hT0nd).mp heq; omega
        have hw₀b : w₀ ≠ d.b 0 (Nat.zero_le _) := by
          intro h
          have heq : T0[1]'h1lt = T0[T0.length - 1]'(by omega) := h.trans (List.getLast_eq_getElem _)
          have := (List.Nodup.getElem_inj_iff hT0nd).mp heq; omega
        refine ⟨w₀, hw₀T, d.T0_ne_a0_not_adj_zp hw₀T hw₀a, fun m hm1 hmk => ?_⟩
        obtain ⟨Pw, H0, hH0ne, hPw, hTsw, _, _, hH0h, _⟩ :=
          T.reorder_front_clique d.hP d.T0_clique hw₀T hw₀b
        have hno := T.heads_nonadj hPw (i := 0) (j := m) (by omega) hmk
        have h0w : (splitByX T.X₁ Pw)[0]'(by rw [T.Ts_len hPw]; omega) = H0 := by simp [hTsw]
        have hmw : (splitByX T.X₁ Pw)[m]'(by rw [T.Ts_len hPw]; omega) = d.Tseg m hmk := by
          simp only [hTsw]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [List.getElem_cons_succ, List.getElem_tail]; rfl
        simpa only [h0w, hmw, hH0h, Case3ABridge.a] using hno
      · have hlen2 : (d.Tseg 0 (Nat.zero_le _)).length = 2 := by omega
        have hb0_ne_a0 : d.b 0 (Nat.zero_le _) ≠ d.a 0 (Nat.zero_le _) :=
          (ak3_head_ne_getLast (T.Ts_ne d.hP _ (List.getElem_mem (by rw [T.Ts_len d.hP]; omega : 0 < _)))
            (T.Ts_nodup d.hP (i := 0) (by rw [T.Ts_len d.hP]; omega)) hT0ge2).symm
        exact ⟨d.b 0 (Nat.zero_le _), List.getLast_mem _,
          d.T0_ne_a0_not_adj_zp (List.getLast_mem _) hb0_ne_a0,
          fun m hm1 hmk => d.b0_not_adj_am_of_T0_pair_a0_zp hlen2 ha0zp hm1 hmk⟩
    · exact ⟨d.a 0 (Nat.zero_le _), List.head_mem _, ha0zp,
        fun m hm1 hmk => T.heads_nonadj d.hP (i := 0) (j := m) (by omega) hmk⟩
  obtain ⟨w₀, hw₀T0, hw₀zp, hw₀a⟩ := hw₀_ex
  refine ⟨w₀, hw₀T0, ?_, ?_⟩
  · let As : Finset β := Finset.univ.image (fun i : Fin T.k => d.a (i.1 + 1) (by omega))
    have hAs_card : As.card = T.k := by
      rw [Finset.card_image_of_injective _ (fun i j hij => by
        by_contra hne
        dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at hij
        exact T.Ts_pair_disj d.hP (i := i.1 + 1) (j := j.1 + 1) (by rw [T.Ts_len d.hP]; omega)
          (by rw [T.Ts_len d.hP]; omega) (fun h => hne (Fin.ext (by omega)))
          (List.head_mem _) (hij.symm ▸ List.head_mem _)), Finset.card_fin]
    have hzp_Tr : d.zp ∈ d.Tseg d.r hrk := by
      rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem d.hRrne))
    have hzp_ne_ar : d.zp ≠ d.a d.r hrk := by
      rw [← d.Lr_Rr_props.2.2.2.2.1]
      have hnd : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (by rw [T.Ts_len d.hP]; omega)
      exact ((List.nodup_append.mp hnd).2.2 _ (List.head_mem d.hLrne) d.zp (List.mem_cons_of_mem _ (List.head_mem d.hRrne))).symm
    have hzp_notAs : d.zp ∉ As := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      by_cases hir : i.1 + 1 = d.r
      · exact hzp_ne_ar (hi.symm.trans (by simp only [Case3ABridge.a, Case3ABridge.Tseg, hir]))
      · dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at hi
        exact T.Ts_pair_disj d.hP (i := d.r) (j := i.1 + 1) (by rw [T.Ts_len d.hP]; omega)
          (by rw [T.Ts_len d.hP]; omega) (Ne.symm hir) hzp_Tr (hi ▸ List.head_mem _)
    have hw₀_not : w₀ ∉ insert d.zp As := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => T.Ts_pair_disj d.hP (i := 0) (j := d.r) (by rw [T.Ts_len d.hP]; omega)
        (by rw [T.Ts_len d.hP]; omega) (by omega) hw₀T0 (h ▸ hzp_Tr), fun hm => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at hi
      exact T.Ts_pair_disj d.hP (i := 0) (j := i.1 + 1) (by rw [T.Ts_len d.hP]; omega)
        (by rw [T.Ts_len d.hP]; omega) (by omega) hw₀T0 (hi ▸ List.head_mem _)
    have hr₁_not : T.r₁ ∉ insert w₀ (insert d.zp As) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨(T.Ts_not_r₁ d.hP (List.getElem_mem _) hw₀T0).symm,
        (T.Ts_not_r₁ d.hP (List.getElem_mem _) hzp_Tr).symm, fun hm => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact T.Ts_not_r₁ d.hP (List.getElem_mem _) (List.head_mem _) hi
    change (insert T.r₁ (insert w₀ (insert d.zp As))).card = T.k + 3
    rw [Finset.card_insert_of_notMem hr₁_not, Finset.card_insert_of_notMem hw₀_not,
      Finset.card_insert_of_notMem hzp_notAs, hAs_card]
  · intro x hx y hy hxy hadj
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    have hzp_Tr : d.zp ∈ d.Tseg d.r hrk := by
      rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem d.hRrne))
    rcases hx with hx1 | hxw | hxz | hxA <;> rcases hy with hy1 | hyw | hyz | hyA
    · exact hxy (hx1.trans hy1.symm)
    · exact T.Ts_not_X₁ (List.getElem_mem _) hw₀T0 ((T.hr₁_adj _).mp (hx1 ▸ hyw ▸ hadj))
    · exact T.Ts_not_X₁ (List.getElem_mem _) hzp_Tr ((T.hr₁_adj _).mp (hx1 ▸ hyz ▸ hadj))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyA
      exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) ((T.hr₁_adj _).mp (hx1 ▸ hadj))
    · exact T.Ts_not_X₁ (List.getElem_mem _) hw₀T0 ((T.hr₁_adj _).mp (hxw ▸ hy1 ▸ hadj.symm))
    · exact hxy (hxw.trans hyw.symm)
    · exact hw₀zp (hxw ▸ hyz ▸ hadj)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyA
      exact hw₀a (i.1 + 1) (by omega) (by omega) (hxw ▸ hadj)
    · exact T.Ts_not_X₁ (List.getElem_mem _) hzp_Tr ((T.hr₁_adj _).mp (hxz ▸ hy1 ▸ hadj.symm))
    · exact hw₀zp (hxz ▸ hyw ▸ hadj.symm)
    · exact hxy (hxz.trans hyz.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyA
      exact d.zp_not_adj_am (by omega) (by omega) (hxz ▸ hadj)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      exact T.Ts_not_X₁ (List.getElem_mem _) (List.head_mem _) ((T.hr₁_adj _).mp (hy1 ▸ hadj.symm))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      exact hw₀a (i.1 + 1) (by omega) (by omega) (hyw ▸ hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      exact d.zp_not_adj_am (by omega) (by omega) (hyz ▸ hadj.symm)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
      have hij : i.1 ≠ j.1 := fun h => hxy (by have : i = j := Fin.ext h; subst this; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact T.heads_nonadj d.hP (i := i.1 + 1) (j := j.1 + 1) (by omega) (by omega) hadj
      · exact T.heads_nonadj d.hP (i := j.1 + 1) (j := i.1 + 1) (by omega) (by omega) hadj.symm

/-- Rewiring path `Qw` merging `T_m` and `T_k` (`1 ≤ m < k`) into `(L2, Mid)`:
shows `L2.head` avoids `r₁`, `w₀ ∈ T₀`, and every `a_s` (`1 ≤ s ≤ k`). -/
private lemma MinCase3ABridge.Qw_head_not_adj_IL_except_zp {T : TwoCompCore β} (d : MinCase3ABridge T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < T.k)
    {L2 Mid : List β} (hL2ne : L2 ≠ []) (hMidne : Mid ≠ [])
    (hL2ch : L2.IsChain T.G.Adj) (hMidch : Mid.IsChain T.G.Adj)
    (hL2l : L2.getLast hL2ne = d.b m (by omega))
    (hMidh : Mid.head hMidne = d.a T.k le_rfl)
    (hMidl : Mid.getLast hMidne = d.a m (by omega))
    (hperm : (L2 ++ Mid).Perm (d.Tseg m (by omega) ++ d.Tseg T.k le_rfl))
    {w₀ : β} (hw₀ : w₀ ∈ d.Tseg 0 (Nat.zero_le _)) :
    ¬ T.G.Adj (L2.head hL2ne) T.r₁ ∧
    ¬ T.G.Adj (L2.head hL2ne) w₀ ∧
    (∀ s, 1 ≤ s → ∀ (hsk : s ≤ T.k), ¬ T.G.Adj (L2.head hL2ne) (d.a s hsk)) := by
  let Ts := splitByX T.X₁ d.P
  let xs := d.P.filter (fun u => decide (u ∈ T.X₁))
  have hTs : Ts.length = T.k + 1 := T.Ts_len d.hP
  have hxs : xs.length = T.k := T.xs_len d.hP
  have hk4 := T.hk4
  -- Build `TsQ` and `xsQ` and `Qw = interleave TsQ xsQ`.
  let TsA : List (List β) := L2 :: (Ts.drop (m + 1)).take (T.k - 1 - m)
  let TsB : List (List β) := Mid :: (Ts.take m).reverse.map List.reverse
  let TsQ : List (List β) := TsA ++ TsB
  let xsA : List β := (xs.drop m).take (T.k - 1 - m)
  let xsB : List β := (xs.take m).reverse
  let xsQ : List β := xsA ++ (d.xseg (T.k - 1) (by omega)) :: xsB
  let Qw : List β := interleave TsQ xsQ
  have hTsA_len : TsA.length = xsA.length + 1 := by simp [TsA, xsA, hTs, hxs]
  have hTsB_len : TsB.length = xsB.length + 1 := by simp [TsB, xsB, hTs, hxs]; omega
  have hTsQ_len : TsQ.length = xsQ.length + 1 := by simp [TsQ, xsQ, hTsA_len, hTsB_len]; omega
  -- Explicit append form of `Qw` via `Pmid`:
  let Pmid : List β := if h : m + 1 < T.k then
      L2 ++ (d.xseg m (by omega)) :: T.rng d.P (m + 1) (T.k - 1)
    else L2
  have hA_eq : interleave TsA xsA = Pmid := by
    by_cases hlt : m + 1 < T.k
    · simp only [Pmid, hlt, ↓reduceDIte]
      have hxsA_eq : xsA = (d.xseg m (by omega)) :: (xs.drop (m + 1)).take (T.k - 1 - (m + 1)) := by
        have h1 : xs.drop m = (xs[m]'(by omega)) :: xs.drop (m + 1) := List.drop_eq_getElem_cons (by omega)
        have hlen_s : T.k - 1 - m = (T.k - 1 - (m + 1)) + 1 := by omega
        dsimp only [xsA]; rw [h1, hlen_s, List.take_succ_cons]; rfl
      have hTsA_eq : (Ts.drop (m + 1)).take (T.k - 1 - m) = (Ts.drop (m + 1)).take (T.k - 1 - (m + 1) + 1) := by
        congr 1; omega
      dsimp only [TsA]; rw [hxsA_eq, hTsA_eq]; simp only [interleave]; rfl
    · simp only [Pmid, hlt, ↓reduceDIte]
      have h0 : T.k - 1 - m = 0 := by omega
      simp [TsA, xsA, h0, interleave]
  have hB_eq : interleave TsB xsB = Mid ++ (d.xseg (m - 1) (by omega)) :: (T.rng d.P 0 (m - 1)).reverse := by
    have hxsB_eq : xsB = (d.xseg (m - 1) (by omega)) :: (xs.take (m - 1)).reverse := by
      have h1 : xs.take m = xs.take (m - 1) ++ [xs[m - 1]'(by omega)] := by
        have h := List.take_succ_eq_append_getElem (i := m - 1) (l := xs) (by omega)
        simpa only [show m - 1 + 1 = m by omega] using h
      dsimp only [xsB]; rw [h1, List.reverse_append]; rfl
    have hrng_eq : T.rng d.P 0 (m - 1) = interleave (Ts.take m) (xs.take (m - 1)) := by
      simp only [TwoCompCore.rng, Ts, xs, List.drop_zero, Nat.sub_zero]; congr 2; omega
    have hrng_rev : (T.rng d.P 0 (m - 1)).reverse =
        interleave ((Ts.take m).reverse.map List.reverse) (xs.take (m - 1)).reverse := by
      rw [hrng_eq]; exact interleave_reverse (by simp [hTs, hxs]; omega)
    dsimp only [TsB]; rw [hxsB_eq]; simp only [interleave, ← hrng_rev]
  have hQw_eq : Qw = Pmid ++ (d.xseg (T.k - 1) (by omega)) :: (Mid ++ (d.xseg (m - 1) (by omega)) :: (T.rng d.P 0 (m - 1)).reverse) := by
    dsimp only [Qw, TsQ, xsQ]
    rw [← interleave_concat (d.xseg (T.k - 1) (by omega)) hTsA_len, hA_eq, hB_eq]
  -- Split `d.P` into the exact same pieces to get `Qw.Perm d.P` in 3 lines!
  have hPsp : d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) ::
      (d.Tseg m (by omega) ++
        (if h : m + 1 < T.k then (d.xseg m (by omega)) :: T.rng d.P (m + 1) (T.k - 1) else []) ++
        (d.xseg (T.k - 1) (by omega)) :: d.Tseg T.k le_rfl) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : m - 1 < T.k) le_rfl)
    have hi1 : m - 1 + 1 = m := by omega
    rw [hi1] at h1
    by_cases hlt : m + 1 < T.k
    · simp only [hlt, ↓reduceDIte]
      have h2 := T.rng_split d.hP (lo := m) (m := m) (hi := T.k) le_rfl hmk le_rfl
      rw [T.rng_self d.hP (by omega)] at h2
      have h3 := T.rng_split d.hP (lo := m + 1) (m := T.k - 1) (hi := T.k) (by omega) (by omega) le_rfl
      have hi2 : T.k - 1 + 1 = T.k := by omega
      rw [hi2, T.rng_self d.hP le_rfl] at h3
      calc d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k := h1
        _ = _ := by rw [h2, h3]; simp only [Case3ABridge.Tseg, Case3ABridge.xseg, List.append_assoc, List.cons_append]
    · simp only [hlt, ↓reduceDIte, List.append_nil]
      have hmeq : m = T.k - 1 := by omega
      have h2 := T.rng_split d.hP (lo := m) (m := T.k - 1) (hi := T.k) (by omega) (by omega) le_rfl
      have hi2 : T.k - 1 + 1 = T.k := by omega
      rw [hi2, T.rng_self d.hP le_rfl] at h2
      have hself : T.rng d.P m (T.k - 1) = d.Tseg m (by omega) := by
        rw [show T.k - 1 = m by omega]; exact T.rng_self d.hP (by omega)
      rw [hself] at h2
      calc d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k := h1
        _ = _ := by rw [h2]; rfl
  have hQw_perm : Qw.Perm d.P := by
    rw [List.perm_iff_count]; intro v
    rw [hQw_eq]; conv_rhs => rw [hPsp]
    have hpc := hperm.count_eq v
    simp only [List.count_append] at hpc
    by_cases hlt : m + 1 < T.k
    · simp only [Pmid, hlt, ↓reduceDIte, List.count_append, List.count_cons, List.count_reverse]; omega
    · simp only [Pmid, hlt, ↓reduceDIte, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
  -- `Qw.IsChain T.G.Adj`
  have hPmid_props : ∃ hne : Pmid ≠ [], Pmid.IsChain T.G.Adj ∧ Pmid.getLast hne = d.b (T.k - 1) (by omega) := by
    by_cases hlt : m + 1 < T.k
    · have hne : Pmid ≠ [] := by simp only [Pmid, hlt, ↓reduceDIte]; exact List.append_ne_nil_of_left_ne_nil hL2ne _
      refine ⟨hne, ?_, ?_⟩
      · simp only [Pmid, hlt, ↓reduceDIte]
        refine m_chain_app_cons hL2ch (T.rng_chain d.hP (by omega) (by omega)) hL2ne (T.rng_ne d.hP (by omega) (by omega)) ?_ ?_
        · rw [hL2l]; exact (T.Ts_adj_xs d.hP (i := m) (by rw [T.xs_len d.hP]; omega)).1
        · rw [T.rng_head d.hP (by omega) (by omega)]; exact (T.Ts_adj_xs d.hP (i := m) (by rw [T.xs_len d.hP]; omega)).2
      · simp only [Pmid, hlt, ↓reduceDIte, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rw [List.getLast_cons (T.rng_ne d.hP (by omega) (by omega))]
        exact T.rng_last d.hP (by omega) (by omega)
    · have hmeq : m = T.k - 1 := by omega
      have hne : Pmid ≠ [] := by simp only [Pmid, hlt, ↓reduceDIte]; exact hL2ne
      refine ⟨hne, by simp only [Pmid, hlt, ↓reduceDIte]; exact hL2ch, ?_⟩
      simp only [Pmid, hlt, ↓reduceDIte]
      rw [hL2l]; simp only [Case3ABridge.b, Case3ABridge.Tseg, hmeq]
  obtain ⟨hPmid_ne, hPmid_ch, hPmid_l⟩ := hPmid_props
  have hQw_ch : Qw.IsChain T.G.Adj := by
    rw [hQw_eq]
    have hpre_ne := T.rng_ne d.hP (Nat.zero_le (m - 1)) (by omega)
    have hMidEnd : (Mid ++ (d.xseg (m - 1) (by omega)) :: (T.rng d.P 0 (m - 1)).reverse).IsChain T.G.Adj := by
      refine m_chain_app_cons hMidch (isChain_reverse_of (T.rng_chain d.hP (Nat.zero_le _) (by omega)))
        hMidne (List.reverse_ne_nil_iff.mpr hpre_ne) ?_ ?_
      · rw [hMidl]
        have hxa := (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : m - 1 + 1 = m := by omega
        simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hidx] using hxa.symm
      · rw [List.head_reverse, T.rng_last d.hP (Nat.zero_le _) (by omega)]
        exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
    refine m_chain_app_cons hPmid_ch hMidEnd hPmid_ne (List.append_ne_nil_of_left_ne_nil hMidne _) ?_ ?_
    · rw [hPmid_l]; exact (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).1
    · rw [List.head_append_of_ne_nil hMidne, hMidh]
      have hxa := (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).2
      have hidx : T.k - 1 + 1 = T.k := by omega
      simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hidx] using hxa
  have hQw : T.IsValid Qw := ⟨hQw_perm.nodup_iff.mpr d.hP.1, hQw_ch,
    (by ext u; simp only [List.mem_toFinset, hQw_perm.mem_iff] : Qw.toFinset = d.P.toFinset).trans d.hP.2.2⟩
  -- Identify `splitByX T.X₁ Qw = TsQ` and `Qw.filter X₁ = xsQ`!
  have hxsQ_X : ∀ x ∈ xsQ, x ∈ T.X₁ := by
    intro x hx
    simp only [xsQ, xsA, xsB, List.mem_append, List.mem_cons, List.mem_reverse] at hx
    rcases hx with h1 | rfl | h3
    · exact (T.xs_mem d.hP x).mp (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · exact (T.xs_mem d.hP _).mp (List.getElem_mem _)
    · exact (T.xs_mem d.hP x).mp (List.mem_of_mem_take h3)
  have hL2Mid_notX : ∀ u, u ∈ L2 ∨ u ∈ Mid → u ∉ T.X₁ := fun u hu => by
    have hmem : u ∈ d.Tseg m (by omega) ++ d.Tseg T.k le_rfl := hperm.subset (List.mem_append.mpr hu)
    rcases List.mem_append.mp hmem with h1 | h2
    · exact T.Ts_not_X₁ (List.getElem_mem _) h1
    · exact T.Ts_not_X₁ (List.getElem_mem _) h2
  have hTsQ_notX : ∀ S ∈ TsQ, ∀ u ∈ S, u ∉ T.X₁ := by
    intro S hS u hu
    simp only [TsQ, TsA, TsB, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hS
    rcases hS with (rfl | h1) | (rfl | ⟨R, hR, rfl⟩)
    · exact hL2Mid_notX u (Or.inl hu)
    · exact T.Ts_not_X₁ (List.mem_of_mem_drop (List.mem_of_mem_take h1)) hu
    · exact hL2Mid_notX u (Or.inr hu)
    · exact T.Ts_not_X₁ (List.mem_of_mem_take hR) (List.mem_reverse.mp hu)
  have hspQ := splitByX_interleave T.X₁ hTsQ_len hxsQ_X hTsQ_notX
  have hTsQ_eq : splitByX T.X₁ Qw = TsQ := hspQ.1
  have hxsQ_eq : Qw.filter (fun u => decide (u ∈ T.X₁)) = xsQ := hspQ.2
  have h0Q : (splitByX T.X₁ Qw)[0]'(by rw [T.Ts_len hQw]; omega) = L2 := by simp [hTsQ_eq, TsQ, TsA]
  have hTsA_len_val : TsA.length = T.k - m := by simp [TsA, hTs]; omega
  have hMid_seg : (splitByX T.X₁ Qw)[T.k - m]'(by rw [T.Ts_len hQw]; omega) = Mid := by
    simp only [hTsQ_eq, TsQ, List.getElem_append_right (by rw [hTsA_len_val]), hTsA_len_val, Nat.sub_self, TsB, List.getElem_cons_zero]
  have htd_len : (Ts.take m).length = m := by simp [hTs]; omega
  have hrev_seg : ∀ s (hs : s < m),
      (splitByX T.X₁ Qw)[T.k - s]'(by rw [T.Ts_len hQw]; omega) = (Ts[s]'(by omega)).reverse := by
    intro s hs
    have h1 : (splitByX T.X₁ Qw)[T.k - s]'(by rw [T.Ts_len hQw]; omega) =
        TsB[(m - s - 1) + 1]'(by simp [TsB, hTs]; omega) := by
      simp only [hTsQ_eq, TsQ]
      rw [List.getElem_append_right (by rw [hTsA_len_val]; omega)]
      congr 1; rw [hTsA_len_val]; omega
    rw [h1]; dsimp only [TsB]
    rw [List.getElem_cons_succ, List.getElem_map, List.getElem_reverse, List.getElem_take]
    congr 2; rw [htd_len]; omega
  refine ⟨fun hadj => hL2Mid_notX _ (Or.inl (List.head_mem hL2ne)) ((T.hr₁_adj _).mp hadj.symm), ?_, ?_⟩
  · -- `L2.head ≁ w₀ ∈ T₀`: `Ts(Qw)[k] = T₀.reverse` (`T₀` is a clique)!
    have hk_seg : (splitByX T.X₁ Qw)[T.k]'(by rw [T.Ts_len hQw]; omega) = (d.Tseg 0 (Nat.zero_le _)).reverse := by
      have h := hrev_seg 0 (by omega); simp only [Nat.sub_zero] at h; exact h
    by_cases hwa0 : w₀ = d.a 0 (Nat.zero_le _)
    · have hno := T.not_adj_head0_last_pos hQw (j := T.k) (by omega) le_rfl
      rw [hwa0]; simpa only [h0Q, hk_seg, List.getLast_reverse, Case3ABridge.a, Case3ABridge.Tseg] using hno
    · by_cases hwb0 : w₀ = d.b 0 (Nat.zero_le _)
      · have hno := T.heads_nonadj hQw (i := 0) (j := T.k) (by omega) le_rfl
        rw [hwb0]; simpa only [h0Q, hk_seg, List.head_reverse, Case3ABridge.b, Case3ABridge.Tseg] using hno
      · obtain ⟨H0, hH0ne, hH0nd, hH0ch, hH0mem, hH0h, hH0l⟩ :=
          clique_chain_between_bj
            (fun x hx y hy hxy => d.T0_clique x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy)
            (List.mem_toFinset.mpr (List.getLast_mem _)) (List.mem_toFinset.mpr hw₀) (Ne.symm hwb0)
        have hH0mem' : ∀ u, u ∈ H0 ↔ u ∈ (splitByX T.X₁ Qw)[T.k]'(by rw [T.Ts_len hQw]; omega) := fun u => by
          rw [hk_seg, List.mem_reverse, hH0mem u, List.mem_toFinset]
        have hxsQ_last : (Qw.filter (fun u => decide (u ∈ T.X₁)))[T.k - 1]'(by rw [T.xs_len hQw]; omega) =
            d.xseg 0 (by omega) := by
          have hlen_xsA : xsA.length = T.k - 1 - m := by simp [xsA, hxs]; omega
          have h1 : (Qw.filter (fun u => decide (u ∈ T.X₁)))[T.k - 1]'(by rw [T.xs_len hQw]; omega) =
              ((d.xseg (T.k - 1) (by omega)) :: xsB)[(m - 1) + 1]'(by simp [xsB, hxs]; omega) := by
            simp only [hxsQ_eq, xsQ]
            rw [List.getElem_append_right (by rw [hlen_xsA]; omega)]
            congr 1; rw [hlen_xsA]; omega
          rw [h1, List.getElem_cons_succ]; dsimp only [xsB]
          rw [List.getElem_reverse, List.getElem_take]
          have hidx : (xs.take m).length - 1 - (m - 1) = 0 := by simp [hxs]; omega
          simp only [hidx]; rfl
        have hHx : T.G.Adj ((Qw.filter (fun u => decide (u ∈ T.X₁)))[T.k - 1]'(by rw [T.xs_len hQw]; omega))
            (H0.head hH0ne) := by
          rw [hxsQ_last, hH0h]; exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).1.symm
        let Qw' := interleave ((splitByX T.X₁ Qw).set T.k H0) (Qw.filter (fun u => decide (u ∈ T.X₁)))
        have hres : T.IsValid Qw' ∧ splitByX T.X₁ Qw' = (splitByX T.X₁ Qw).set T.k H0 ∧
            Qw'.filter (fun u => decide (u ∈ T.X₁)) = Qw.filter (fun u => decide (u ∈ T.X₁)) :=
          T.replace_last hQw hH0ne hH0nd hH0ch hH0mem' hHx
        obtain ⟨hQw', hTs', _⟩ := hres
        have h0' : (splitByX T.X₁ Qw')[0]'(by rw [T.Ts_len hQw']; omega) = L2 := by
          rw [← h0Q]; simp only [hTs', List.getElem_set_ne (by omega : T.k ≠ 0)]
        have hk' : (splitByX T.X₁ Qw')[T.k]'(by rw [T.Ts_len hQw']; omega) = H0 := by
          simp only [hTs', List.getElem_set_self]
        have hno := T.not_adj_head0_last_pos hQw' (j := T.k) (by omega) le_rfl
        simpa only [h0', hk', hH0l] using hno
  · -- `L2.head ≁ a_s` for all `1 ≤ s ≤ k`!
    intro s hs1 hsk
    by_cases hslt : s < m
    · have hno := T.not_adj_head0_last_pos hQw (j := T.k - s) (by omega) (by omega)
      simpa only [h0Q, hrev_seg s hslt, List.getLast_reverse, Case3ABridge.a, Case3ABridge.Tseg] using hno
    · by_cases hsm : s = m
      · subst hsm
        have hno := T.not_adj_head0_last_pos hQw (j := T.k - s) (by omega) (by omega)
        simpa only [h0Q, hMid_seg, hMidl] using hno
      · by_cases hsk_eq : s = T.k
        · subst hsk_eq
          have hno := T.heads_nonadj hQw (i := 0) (j := T.k - m) (by omega) (by omega)
          simpa only [h0Q, hMid_seg, hMidh] using hno
        · have hseg : (splitByX T.X₁ Qw)[s - m]'(by rw [T.Ts_len hQw]; omega) = Ts[s]'(by omega) := by
            have h1 : (splitByX T.X₁ Qw)[s - m]'(by rw [T.Ts_len hQw]; omega) =
                TsA[(s - m - 1) + 1]'(by rw [hTsA_len_val]; omega) := by
              simp only [hTsQ_eq, TsQ]
              rw [List.getElem_append_left (by rw [hTsA_len_val]; omega)]
              congr 1; omega
            rw [h1]; dsimp only [TsA]
            rw [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
            congr 1; omega
          have hno := T.heads_nonadj hQw (i := 0) (j := s - m) (by omega) (by omega)
          simpa only [h0Q, hseg, Case3ABridge.a, Case3ABridge.Tseg] using hno

/-- For `r < k` and interior `w ∈ int(R_r)`, `b_k ≁ w`. -/
private lemma MinCase3ABridge.bk_not_adj_int_Rr {T : TwoCompCore β} (d : MinCase3ABridge T)
    (hrk_lt : d.r < T.k) {w : β} (hwR : w ∈ d.Rr) (hwzp : w ≠ d.zp) (hwbr : w ≠ d.b d.r d.hrk) :
    ¬ T.G.Adj (d.b T.k le_rfl) w := by
  intro hbk_w
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have ⟨_, hRnd, hLch, hRch, hLh, hRl, huz, hzzp⟩ := d.Lr_Rr_props
  obtain ⟨L1, L2, hL1ne, hL2ne, hRreq, hL1ch, hL2ch, hL1w, _, hL1h, hL2l⟩ :=
    m_list_split_int d.hRrne hRnd hRch hwR hwzp (by rwa [hRl])
  obtain ⟨w₀, hw₀T0, hIL_card, hIL_ind⟩ := d.universal_dual_MIS
  let Mid := d.Tseg T.k le_rfl ++ w :: L1.reverse ++ d.z :: d.Lr.reverse
  have hMidne : Mid ≠ [] := List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _)) _) _
  have hMidch : Mid.IsChain T.G.Adj := by
    have h1 : (d.Tseg T.k le_rfl ++ w :: L1.reverse).IsChain T.G.Adj :=
      m_chain_app_cons (T.Ts_chain d.hP _) (isChain_reverse_of hL1ch) (T.Ts_ne d.hP _ (List.getElem_mem _))
        (List.reverse_ne_nil_iff.mpr hL1ne) hbk_w (by rw [List.head_reverse]; exact hL1w.symm)
    refine m_chain_app_cons h1 (isChain_reverse_of hLch)
      (List.append_ne_nil_of_left_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _)) _)
      (List.reverse_ne_nil_iff.mpr d.hLrne) ?_ (by rw [List.head_reverse]; exact huz.symm)
    dsimp only [Case3ABridge.Tseg]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil w L1.reverse),
      List.getLast_cons (List.reverse_ne_nil_iff.mpr hL1ne), List.getLast_reverse, hL1h]
    exact hzzp.symm
  have hMidh : Mid.head hMidne = d.a T.k le_rfl := by
    have h1 : (d.Tseg T.k le_rfl ++ w :: L1.reverse) ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _)) _
    have h2 : (d.Tseg T.k le_rfl ++ w :: L1.reverse ++ d.z :: d.Lr.reverse).head hMidne =
        (d.Tseg T.k le_rfl ++ w :: L1.reverse).head h1 :=
      List.head_append_of_ne_nil h1
    have h3 : (d.Tseg T.k le_rfl ++ w :: L1.reverse).head h1 =
        (d.Tseg T.k le_rfl).head (T.Ts_ne d.hP _ (List.getElem_mem _)) :=
      List.head_append_of_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _))
    exact h2.trans h3
  have hMidl : Mid.getLast hMidne = d.a d.r hrk := by
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.reverse_ne_nil_iff.mpr d.hLrne), List.getLast_reverse, hLh]
  have hperm_m : (L2 ++ Mid).Perm (d.Tseg d.r hrk ++ d.Tseg T.k le_rfl) := by
    rw [Case3ABridge.Tseg, d.hTreq, hRreq, List.perm_iff_count]; intro v
    simp only [Mid, List.count_append, List.count_cons, List.count_reverse]; omega
  have ⟨hwp_r1, hwp_w0, hwp_a⟩ := d.Qw_head_not_adj_IL_except_zp hr1 hrk_lt hL2ne hMidne
    hL2ch hMidch (hL2l.trans hRl) hMidh hMidl hperm_m hw₀T0
  -- Force `L2.head ~ d.zp` via `I_L^*`!
  have hwp_R : L2.head hL2ne ∈ d.Rr := by rw [hRreq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hL2ne))
  have hwp_Tr : L2.head hL2ne ∈ d.Tseg d.r hrk := by
    rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwp_R)
  have hwp_ne_zp : L2.head hL2ne ≠ d.zp := by
    intro h
    have hmem1 : d.zp ∈ L1 := by change d.Rr.head d.hRrne ∈ L1; rw [← hL1h]; exact List.head_mem hL1ne
    exact (List.nodup_append.mp (hRreq ▸ hRnd)).2.2 d.zp hmem1 (L2.head hL2ne)
      (List.mem_cons_of_mem _ (List.head_mem hL2ne)) h.symm
  let IL := insert T.r₁ (insert w₀ (insert d.zp (Finset.univ.image (fun i : Fin T.k => d.a (i.1 + 1) (by omega)))))
  have hwp_not_IL : L2.head hL2ne ∉ IL := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | hm1
    · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hwp_Tr h1
    · rcases Finset.mem_insert.mp hm1 with h2 | hm2
      · exact T.Ts_pair_disj d.hP (i := 0) (j := d.r) (by rw [T.Ts_len d.hP]; omega)
          (by rw [T.Ts_len d.hP]; omega) (by omega) hw₀T0 (h2.symm ▸ hwp_Tr)
      · rcases Finset.mem_insert.mp hm2 with h3 | himg
        · exact hwp_ne_zp h3
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          by_cases hir : i.1 + 1 = d.r
          · have heq : d.a (i.1 + 1) (by omega) = d.a d.r hrk := by simp only [Case3ABridge.a, Case3ABridge.Tseg, hir]
            rw [heq, ← hLh] at hi
            have hndT : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (by rw [T.Ts_len d.hP]; omega)
            exact (List.nodup_append.mp hndT).2.2 _ (List.head_mem d.hLrne) _ (List.mem_cons_of_mem _ hwp_R) hi
          · dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at hi
            exact T.Ts_pair_disj d.hP (i := i.1 + 1) (j := d.r) (by rw [T.Ts_len d.hP]; omega)
              (by rw [T.Ts_len d.hP]; omega) hir (List.head_mem _) (hi ▸ hwp_Tr)
  have hwp_zp : T.G.Adj (L2.head hL2ne) d.zp := by
    by_contra hnadj
    have hind : T.G.IsIndepSet ((insert (L2.head hL2ne) IL : Finset β) : Set β) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with hxl | hxI <;> rcases Finset.mem_insert.mp hy with hyl | hyI
      · exact hxy (hxl.trans hyl.symm)
      · rw [hxl] at hadj
        rcases Finset.mem_insert.mp hyI with rfl | hy1
        · exact hwp_r1 hadj
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact hwp_w0 hadj
          · rcases Finset.mem_insert.mp hy2 with rfl | himg
            · exact hnadj hadj
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega) hadj
      · rw [hyl] at hadj
        rcases Finset.mem_insert.mp hxI with rfl | hx1
        · exact hwp_r1 hadj.symm
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hwp_w0 hadj.symm
          · rcases Finset.mem_insert.mp hx2 with rfl | himg
            · exact hnadj hadj.symm
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega) hadj.symm
      · exact hIL_ind hxI hyI hxy hadj
    have hle := T.hα (insert (L2.head hL2ne) IL) hind
    rw [Finset.card_insert_of_notMem hwp_not_IL, hIL_card] at hle; omega
  -- Kill `L2.head ~ d.zp` via `Q`!
  obtain ⟨hL1p_ne, hL1p_ch, hL1p_h, hL1p_l⟩ := d.rngToL_props hr1
  have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) ::
      (d.rngToL 1 ++ d.z :: ((L1 ++ w :: L2) ++ (d.xseg d.r hrk_lt) :: T.rng d.P (d.r + 1) T.k)) := by
    have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
    rw [T.rng_self d.hP (Nat.zero_le _), d.rng_split_z hr1 hrk le_rfl] at h1
    have hRr_sp : d.RtoRng T.k le_rfl = (L1 ++ w :: L2) ++ (d.xseg d.r hrk_lt) :: T.rng d.P (d.r + 1) T.k := by
      simp only [Case3ABridge.RtoRng, hrk_lt, ↓reduceDIte, hRreq]
    calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: (d.rngToL 1 ++ d.z :: d.RtoRng T.k le_rfl) := h1
      _ = _ := by rw [hRr_sp]
  let P1 := T.rng d.P (d.r + 1) T.k
  let P2 := d.rngToL 1
  let Q := P1 ++ w :: (L1.reverse ++ L2 ++ (d.xseg d.r hrk_lt) :: T.r₁ :: (d.xseg 0 (by omega)) ::
    (P2 ++ d.z :: d.Tseg 0 (Nat.zero_le _)))
  have hP1ne : P1 ≠ [] := T.rng_ne d.hP (by omega) le_rfl
  have hL12 : (L1.reverse ++ L2).IsChain T.G.Adj :=
    m_chain_app (isChain_reverse_of hL1ch) hL2ch (List.reverse_ne_nil_iff.mpr hL1ne) hL2ne
      (by rw [List.getLast_reverse, hL1h]; exact hwp_zp.symm)
  have hEnd : (P2 ++ d.z :: d.Tseg 0 (Nat.zero_le _)).IsChain T.G.Adj :=
    m_chain_app_cons hL1p_ch (T.Ts_chain d.hP _) hL1p_ne (T.Ts_ne d.hP _ (List.getElem_mem _))
      (by rw [hL1p_l]; exact huz) d.ha0_z.symm
  have hMidQ : (L1.reverse ++ L2 ++ (d.xseg d.r hrk_lt) :: T.r₁ :: (d.xseg 0 (by omega)) ::
      (P2 ++ d.z :: d.Tseg 0 (Nat.zero_le _))).IsChain T.G.Adj := by
    refine m_chain_app_cons hL12 ?_ (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
      (List.cons_ne_nil _ _) ?_ ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
    · refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hL1p_ne _) ?_ hEnd⟩
      rw [List.head_append_of_ne_nil hL1p_ne, hL1p_h]
      exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2
    · rw [List.getLast_append_of_ne_nil _ hL2ne, hL2l, hRl]
      exact (T.Ts_adj_xs d.hP (i := d.r) (by rw [T.xs_len d.hP]; omega)).1
  have hQch : Q.IsChain T.G.Adj :=
    m_chain_app_cons (T.rng_chain d.hP (by omega) le_rfl) hMidQ hP1ne
      (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _) _)
      (by rw [T.rng_last d.hP (by omega) le_rfl]; exact hbk_w)
      (by rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _),
          List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
  have hpermQ : Q.Perm (T.r₁ :: d.P) := by
    rw [hPsp, List.perm_iff_count]; intro v
    simp only [Q, P1, P2, List.count_cons, List.count_append, List.count_reverse]; omega
  exact T.contradict_of_perm1 d.hP hQch hpermQ

/-- For `1 ≤ m < k`, `m ≠ r`, and interior `w ∈ int(T_m)`, `b_k ≁ w`. -/
private lemma MinCase3ABridge.bk_not_adj_int_Tm {T : TwoCompCore β} (d : MinCase3ABridge T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < T.k) (hmr : m ≠ d.r)
    {w : β} (hwT : w ∈ d.Tseg m (by omega)) (hwa : w ≠ d.a m (by omega)) (hwb : w ≠ d.b m (by omega)) :
    ¬ T.G.Adj (d.b T.k le_rfl) w := by
  intro hbk_w
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have ⟨_, _, _, hRch, _, hRl, huz, _⟩ := d.Lr_Rr_props
  obtain ⟨L1, L2, hL1ne, hL2ne, hTmeq, hL1ch, hL2ch, hL1w, _, hL1h, hL2l⟩ :=
    m_list_split_int (T.Ts_ne d.hP _ (List.getElem_mem (by rw [T.Ts_len d.hP]; omega : m < _)))
      (T.Ts_nodup d.hP (i := m) (by rw [T.Ts_len d.hP]; omega))
      (T.Ts_chain d.hP (i := m) (by rw [T.Ts_len d.hP]; omega)) hwT hwa hwb
  obtain ⟨w₀, hw₀T0, hIL_card, hIL_ind⟩ := d.universal_dual_MIS
  let Mid := d.Tseg T.k le_rfl ++ w :: L1.reverse
  have hMidne : Mid ≠ [] := List.append_ne_nil_of_left_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _)) _
  have hMidch : Mid.IsChain T.G.Adj :=
    m_chain_app_cons (T.Ts_chain d.hP _) (isChain_reverse_of hL1ch) (T.Ts_ne d.hP _ (List.getElem_mem _))
      (List.reverse_ne_nil_iff.mpr hL1ne) hbk_w (by rw [List.head_reverse]; exact hL1w.symm)
  have hMidh : Mid.head hMidne = d.a T.k le_rfl :=
    List.head_append_of_ne_nil (T.Ts_ne d.hP _ (List.getElem_mem _))
  have hMidl : Mid.getLast hMidne = d.a m (by omega) := by
    dsimp only [Mid]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_cons (List.reverse_ne_nil_iff.mpr hL1ne), List.getLast_reverse, hL1h]; rfl
  have hperm_m : (L2 ++ Mid).Perm (d.Tseg m (by omega) ++ d.Tseg T.k le_rfl) := by
    dsimp only [Case3ABridge.Tseg]; rw [hTmeq, List.perm_iff_count]; intro v
    simp only [Mid, Case3ABridge.Tseg, List.count_append, List.count_cons, List.count_reverse]; omega
  have ⟨hwp_r1, hwp_w0, hwp_a⟩ := d.Qw_head_not_adj_IL_except_zp hm1 hmk hL2ne hMidne
    hL2ch hMidch hL2l hMidh hMidl hperm_m hw₀T0
  have hwp_Tm : L2.head hL2ne ∈ d.Tseg m (by omega) := by
    dsimp only [Case3ABridge.Tseg]; rw [hTmeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hL2ne))
  have hwp_ne_am : L2.head hL2ne ≠ d.a m (by omega) := by
    intro h
    have hmem1 : d.a m (by omega) ∈ L1 := by
      change ((splitByX T.X₁ d.P)[m]'(by rw [T.Ts_len d.hP]; omega)).head _ ∈ L1
      rw [← hL1h]; exact List.head_mem hL1ne
    exact (List.nodup_append.mp (hTmeq ▸ T.Ts_nodup d.hP (i := m) (by rw [T.Ts_len d.hP]; omega))).2.2
      _ hmem1 (L2.head hL2ne) (List.mem_cons_of_mem _ (List.head_mem hL2ne)) h.symm
  let IL := insert T.r₁ (insert w₀ (insert d.zp (Finset.univ.image (fun i : Fin T.k => d.a (i.1 + 1) (by omega)))))
  have hzp_Tr : d.zp ∈ d.Tseg d.r hrk := by
    rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem d.hRrne))
  have hwp_not_IL : L2.head hL2ne ∉ IL := by
    intro hm
    rcases Finset.mem_insert.mp hm with h1 | hm1
    · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hwp_Tm h1
    · rcases Finset.mem_insert.mp hm1 with h2 | hm2
      · exact T.Ts_pair_disj d.hP (i := 0) (j := m) (by rw [T.Ts_len d.hP]; omega)
          (by rw [T.Ts_len d.hP]; omega) (by omega) hw₀T0 (h2 ▸ hwp_Tm)
      · rcases Finset.mem_insert.mp hm2 with h3 | himg
        · exact T.Ts_pair_disj d.hP (i := d.r) (j := m) (by rw [T.Ts_len d.hP]; omega)
            (by rw [T.Ts_len d.hP]; omega) hmr.symm hzp_Tr (h3 ▸ hwp_Tm)
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himg
          by_cases him : i.1 + 1 = m
          · have heq : d.a (i.1 + 1) (by omega) = d.a m (by omega) := by simp only [Case3ABridge.a, Case3ABridge.Tseg, him]
            rw [heq] at hi; exact hwp_ne_am hi.symm
          · dsimp only [Case3ABridge.a, Case3ABridge.Tseg] at hi
            exact T.Ts_pair_disj d.hP (i := i.1 + 1) (j := m) (by rw [T.Ts_len d.hP]; omega)
              (by rw [T.Ts_len d.hP]; omega) him (List.head_mem _) (hi ▸ hwp_Tm)
  have hwp_zp : T.G.Adj (L2.head hL2ne) d.zp := by
    by_contra hnadj
    have hind : T.G.IsIndepSet ((insert (L2.head hL2ne) IL : Finset β) : Set β) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with hxl | hxI <;> rcases Finset.mem_insert.mp hy with hyl | hyI
      · exact hxy (hxl.trans hyl.symm)
      · rw [hxl] at hadj
        rcases Finset.mem_insert.mp hyI with rfl | hy1
        · exact hwp_r1 hadj
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact hwp_w0 hadj
          · rcases Finset.mem_insert.mp hy2 with rfl | himg
            · exact hnadj hadj
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega) hadj
      · rw [hyl] at hadj
        rcases Finset.mem_insert.mp hxI with rfl | hx1
        · exact hwp_r1 hadj.symm
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hwp_w0 hadj.symm
          · rcases Finset.mem_insert.mp hx2 with rfl | himg
            · exact hnadj hadj.symm
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact hwp_a (i.1 + 1) (by omega) (by omega) hadj.symm
      · exact hIL_ind hxI hyI hxy hadj
    have hle := T.hα (insert (L2.head hL2ne) IL) hind
    rw [Finset.card_insert_of_notMem hwp_not_IL, hIL_card] at hle; omega
  -- Kill `L2.head ~ d.zp` in 3 cases: `r < m < k`, `m < r < k`, `m < r = k`!
  by_cases hgt : d.r < m
  · obtain ⟨hL1p_ne, hL1p_ch, hL1p_h, hL1p_l⟩ := d.rngToL_props hr1
    obtain ⟨hRmne, hRmch, hRmh, hRml⟩ := d.RtoRng_props (hi := m - 1) (by omega) (by omega)
    have hPsp : d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) ::
        (d.rngToL 1 ++ d.z :: (d.RtoRng (m - 1) (by omega) ++ (d.xseg (m - 1) (by omega)) ::
          ((L1 ++ w :: L2) ++ (d.xseg m hmk) :: T.rng d.P (m + 1) T.k))) := by
      have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP le_rfl (by omega : 0 < T.k) le_rfl)
      rw [T.rng_self d.hP (Nat.zero_le _)] at h1
      have h2 := T.rng_split d.hP (lo := 1) (m := m - 1) (hi := T.k) (by omega) (by omega) le_rfl
      have h3 := d.rng_split_z (lo := 1) (hi := m - 1) hr1 (by omega) (by omega)
      have h4 := T.rng_split d.hP (lo := m) (m := m) (hi := T.k) le_rfl hmk le_rfl
      have hi : m - 1 + 1 = m := by omega
      rw [T.rng_self d.hP (by omega), show (splitByX T.X₁ d.P)[m]'(by rw [T.Ts_len d.hP]; omega) = L1 ++ w :: L2 from hTmeq] at h4
      rw [hi, h3, h4] at h2
      calc d.P = d.Tseg 0 (Nat.zero_le _) ++ (d.xseg 0 (by omega)) :: T.rng d.P 1 T.k := h1
        _ = _ := by rw [h2]; simp only [Case3ABridge.Tseg, Case3ABridge.xseg, List.append_assoc, List.cons_append]
    let P1 := T.rng d.P (m + 1) T.k
    let P2 := (d.RtoRng (m - 1) (by omega)).reverse
    let P3 := d.rngToL 1
    let Q := P1 ++ w :: (L1.reverse ++ (d.xseg (m - 1) (by omega)) :: (P2 ++ L2 ++
      (d.xseg m hmk) :: T.r₁ :: (d.xseg 0 (by omega)) :: (P3 ++ d.z :: d.Tseg 0 (Nat.zero_le _))))
    have hP1ne : P1 ≠ [] := T.rng_ne d.hP (by omega) le_rfl
    have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr hRmne
    have hEnd : (P3 ++ d.z :: d.Tseg 0 (Nat.zero_le _)).IsChain T.G.Adj :=
      m_chain_app_cons hL1p_ch (T.Ts_chain d.hP _) hL1p_ne (T.Ts_ne d.hP _ (List.getElem_mem _))
        (by rw [hL1p_l]; exact huz) d.ha0_z.symm
    have hP2L2 : (P2 ++ L2).IsChain T.G.Adj :=
      m_chain_app (isChain_reverse_of hRmch) hL2ch hP2ne hL2ne (by rw [List.getLast_reverse, hRmh]; exact hwp_zp.symm)
    have hMid2 : (P2 ++ L2 ++ (d.xseg m hmk) :: T.r₁ :: (d.xseg 0 (by omega)) ::
        (P3 ++ d.z :: d.Tseg 0 (Nat.zero_le _))).IsChain T.G.Adj := by
      refine m_chain_app_cons hP2L2 ?_ (List.append_ne_nil_of_left_ne_nil hP2ne _) (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ hL2ne, hL2l]; exact (T.Ts_adj_xs d.hP (i := m) (by rw [T.xs_len d.hP]; omega)).1)
        ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
      refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
        isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil hL1p_ne _) ?_ hEnd⟩
      rw [List.head_append_of_ne_nil hL1p_ne, hL1p_h]
      exact (T.Ts_adj_xs d.hP (i := 0) (by rw [T.xs_len d.hP]; omega)).2
    have hMid1 : (L1.reverse ++ (d.xseg (m - 1) (by omega)) :: (P2 ++ L2 ++
        (d.xseg m hmk) :: T.r₁ :: (d.xseg 0 (by omega)) :: (P3 ++ d.z :: d.Tseg 0 (Nat.zero_le _)))).IsChain T.G.Adj := by
      refine m_chain_app_cons (isChain_reverse_of hL1ch) hMid2 (List.reverse_ne_nil_iff.mpr hL1ne)
        (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _) _) ?_ ?_
      · rw [List.getLast_reverse, hL1h]
        have hxa := (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : m - 1 + 1 = m := by omega
        simpa only [Case3ABridge.xseg, hidx] using hxa.symm
      · rw [List.head_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hP2ne _),
          List.head_append_of_ne_nil hP2ne, List.head_reverse, hRml]
        exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
    have hQch : Q.IsChain T.G.Adj :=
      m_chain_app_cons (T.rng_chain d.hP (by omega) le_rfl) hMid1 hP1ne
        (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
        (by rw [T.rng_last d.hP (by omega) le_rfl]; exact hbk_w)
        (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
    have hpermQ : Q.Perm (T.r₁ :: d.P) := by
      rw [hPsp, List.perm_iff_count]; intro v
      simp only [Q, P1, P2, P3, List.count_cons, List.count_append, List.count_reverse]; omega
    exact T.contradict_of_perm1 d.hP hQch hpermQ
  · have hmltr : m < d.r := by omega
    obtain ⟨hLmp_ne, hLmp_ch, hLmp_h, hLmp_l⟩ := d.rngToL_props (lo := m + 1) (by omega)
    by_cases hrk_lt : d.r < T.k
    · have hPsp : d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) ::
          ((L1 ++ w :: L2) ++ (d.xseg m hmk) :: (d.rngToL (m + 1) ++ d.z :: (d.Rr ++ (d.xseg d.r hrk_lt) :: T.rng d.P (d.r + 1) T.k))) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : m - 1 < T.k) le_rfl)
        have hi : m - 1 + 1 = m := by omega
        rw [hi] at h1
        have h2 := T.rng_split d.hP (lo := m) (m := m) (hi := T.k) le_rfl hmk le_rfl
        rw [T.rng_self d.hP (by omega), show (splitByX T.X₁ d.P)[m]'(by rw [T.Ts_len d.hP]; omega) = L1 ++ w :: L2 from hTmeq] at h2
        have h3 := d.rng_split_z (lo := m + 1) (hi := T.k) (by omega) hrk le_rfl
        have hRr_sp : d.RtoRng T.k le_rfl = d.Rr ++ (d.xseg d.r hrk_lt) :: T.rng d.P (d.r + 1) T.k := by
          simp only [Case3ABridge.RtoRng, hrk_lt, ↓reduceDIte]
        rw [hRr_sp] at h3; rw [h3] at h2
        calc d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k := h1
          _ = _ := by rw [h2]; rfl
      let P1 := T.rng d.P (d.r + 1) T.k
      let P2 := (T.rng d.P 0 (m - 1)).reverse
      let P3 := (d.rngToL (m + 1)).reverse
      let Q := P1 ++ w :: (L1.reverse ++ (d.xseg (m - 1) (by omega)) :: (P2 ++ d.z :: (P3 ++
        (d.xseg m hmk) :: T.r₁ :: (d.xseg d.r hrk_lt) :: (d.Rr.reverse ++ L2))))
      have hP1ne : P1 ≠ [] := T.rng_ne d.hP (by omega) le_rfl
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr (T.rng_ne d.hP (Nat.zero_le _) (by omega))
      have hP3ne : P3 ≠ [] := List.reverse_ne_nil_iff.mpr hLmp_ne
      have hRL2 : (d.Rr.reverse ++ L2).IsChain T.G.Adj :=
        m_chain_app (isChain_reverse_of hRch) hL2ch (List.reverse_ne_nil_iff.mpr d.hRrne) hL2ne
          (by rw [List.getLast_reverse]; exact hwp_zp.symm)
      have h34 : (P3 ++ (d.xseg m hmk) :: T.r₁ :: (d.xseg d.r hrk_lt) :: (d.Rr.reverse ++ L2)).IsChain T.G.Adj := by
        refine m_chain_app_cons (isChain_reverse_of hLmp_ch) ?_ hP3ne (List.cons_ne_nil _ _)
          (by rw [List.getLast_reverse, hLmp_h]; exact (T.Ts_adj_xs d.hP (i := m) (by rw [T.xs_len d.hP]; omega)).2.symm)
          ((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm
        refine List.isChain_cons_cons.mpr ⟨(T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _)),
          isChain_cons_of_head (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr d.hRrne) _) ?_ hRL2⟩
        rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr d.hRrne), List.head_reverse, hRl]
        exact (T.Ts_adj_xs d.hP (i := d.r) (by rw [T.xs_len d.hP]; omega)).1.symm
      have h234 : (P2 ++ d.z :: (P3 ++ (d.xseg m hmk) :: T.r₁ :: (d.xseg d.r hrk_lt) :: (d.Rr.reverse ++ L2))).IsChain T.G.Adj :=
        m_chain_app_cons (isChain_reverse_of (T.rng_chain d.hP (Nat.zero_le _) (by omega))) h34 hP2ne
          (List.append_ne_nil_of_left_ne_nil hP3ne _)
          (by rw [List.getLast_reverse, T.rng_head d.hP (Nat.zero_le _) (by omega)]; exact d.ha0_z)
          (by rw [List.head_append_of_ne_nil hP3ne, List.head_reverse, hLmp_l]; exact huz.symm)
      have h1234 : (L1.reverse ++ (d.xseg (m - 1) (by omega)) :: (P2 ++ d.z :: (P3 ++
          (d.xseg m hmk) :: T.r₁ :: (d.xseg d.r hrk_lt) :: (d.Rr.reverse ++ L2)))).IsChain T.G.Adj := by
        refine m_chain_app_cons (isChain_reverse_of hL1ch) h234 (List.reverse_ne_nil_iff.mpr hL1ne)
          (List.append_ne_nil_of_left_ne_nil hP2ne _) ?_ ?_
        · rw [List.getLast_reverse, hL1h]
          have hxa := (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).2
          have hidx : m - 1 + 1 = m := by omega
          simpa only [Case3ABridge.xseg, hidx] using hxa.symm
        · rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, T.rng_last d.hP (Nat.zero_le _) (by omega)]
          exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
      have hQch : Q.IsChain T.G.Adj :=
        m_chain_app_cons (T.rng_chain d.hP (by omega) le_rfl) h1234 hP1ne
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _)
          (by rw [T.rng_last d.hP (by omega) le_rfl]; exact hbk_w)
          (by rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm)
      have hpermQ : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, P1, P2, P3, List.count_cons, List.count_append, List.count_reverse]; omega
      exact T.contradict_of_perm1 d.hP hQch hpermQ
    · have hrk_eq : d.r = T.k := by omega
      have hPsp : d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) ::
          ((L1 ++ w :: L2) ++ (d.xseg m hmk) :: (d.rngToL (m + 1) ++ d.z :: d.Rr)) := by
        have h1 := (T.rng_full d.hP).symm.trans (T.rng_split d.hP (Nat.zero_le _) (by omega : m - 1 < T.k) le_rfl)
        have hi : m - 1 + 1 = m := by omega
        rw [hi] at h1
        have h2 := T.rng_split d.hP (lo := m) (m := m) (hi := T.k) le_rfl hmk le_rfl
        rw [T.rng_self d.hP (by omega), show (splitByX T.X₁ d.P)[m]'(by rw [T.Ts_len d.hP]; omega) = L1 ++ w :: L2 from hTmeq] at h2
        have h3 := d.rng_split_z (lo := m + 1) (hi := T.k) (by omega) hrk le_rfl
        have hRr_sp : d.RtoRng T.k le_rfl = d.Rr := by simp [Case3ABridge.RtoRng, hrk_eq]
        rw [hRr_sp] at h3; rw [h3] at h2
        calc d.P = T.rng d.P 0 (m - 1) ++ (d.xseg (m - 1) (by omega)) :: T.rng d.P m T.k := h1
          _ = _ := by rw [h2]; rfl
      let P1 := (T.rng d.P 0 (m - 1)).reverse
      let P2 := (d.rngToL (m + 1)).reverse
      let Q := L2.reverse ++ d.Rr ++ w :: (L1.reverse ++ (d.xseg (m - 1) (by omega)) ::
        (P1 ++ d.z :: (P2 ++ [d.xseg m hmk, T.r₁])))
      have hP1ne : P1 ≠ [] := List.reverse_ne_nil_iff.mpr (T.rng_ne d.hP (Nat.zero_le _) (by omega))
      have hP2ne : P2 ≠ [] := List.reverse_ne_nil_iff.mpr hLmp_ne
      have hL2R : (L2.reverse ++ d.Rr).IsChain T.G.Adj :=
        m_chain_app (isChain_reverse_of hL2ch) hRch (List.reverse_ne_nil_iff.mpr hL2ne) d.hRrne
          (by rw [List.getLast_reverse]; exact hwp_zp)
      have hEnd : (P2 ++ [d.xseg m hmk, T.r₁]).IsChain T.G.Adj :=
        m_chain_app (isChain_reverse_of hLmp_ch)
          (List.isChain_cons_cons.mpr ⟨((T.hr₁_adj _).mpr ((T.xs_mem d.hP _).mp (List.getElem_mem _))).symm, List.isChain_singleton _⟩)
          hP2ne (List.cons_ne_nil _ _)
          (by rw [List.getLast_reverse, hLmp_h, List.head_cons]; exact (T.Ts_adj_xs d.hP (i := m) (by rw [T.xs_len d.hP]; omega)).2.symm)
      have h12 : (P1 ++ d.z :: (P2 ++ [d.xseg m hmk, T.r₁])).IsChain T.G.Adj :=
        m_chain_app_cons (isChain_reverse_of (T.rng_chain d.hP (Nat.zero_le _) (by omega))) hEnd hP1ne
          (List.append_ne_nil_of_left_ne_nil hP2ne _)
          (by rw [List.getLast_reverse, T.rng_head d.hP (Nat.zero_le _) (by omega)]; exact d.ha0_z)
          (by rw [List.head_append_of_ne_nil hP2ne, List.head_reverse, hLmp_l]; exact huz.symm)
      have hMid : (L1.reverse ++ (d.xseg (m - 1) (by omega)) :: (P1 ++ d.z :: (P2 ++ [d.xseg m hmk, T.r₁]))).IsChain T.G.Adj := by
        refine m_chain_app_cons (isChain_reverse_of hL1ch) h12 (List.reverse_ne_nil_iff.mpr hL1ne)
          (List.append_ne_nil_of_left_ne_nil hP1ne _) ?_ ?_
        · rw [List.getLast_reverse, hL1h]
          have hxa := (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).2
          have hidx : m - 1 + 1 = m := by omega
          simpa only [Case3ABridge.xseg, hidx] using hxa.symm
        · rw [List.head_append_of_ne_nil hP1ne, List.head_reverse, T.rng_last d.hP (Nat.zero_le _) (by omega)]
          exact (T.Ts_adj_xs d.hP (i := m - 1) (by rw [T.xs_len d.hP]; omega)).1.symm
      have hQch : Q.IsChain T.G.Adj := by
        refine m_chain_app_cons hL2R hMid (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL2ne) _)
          (List.append_ne_nil_of_left_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne) _) ?_ ?_
        · rw [List.getLast_append_of_ne_nil _ d.hRrne, hRl]
          have hbeq : d.b d.r hrk = d.b T.k le_rfl := by simp only [Case3ABridge.b, Case3ABridge.Tseg, hrk_eq]
          rw [hbeq]; exact hbk_w
        · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hL1ne), List.head_reverse]; exact hL1w.symm
      have hpermQ : Q.Perm (T.r₁ :: d.P) := by
        rw [hPsp, List.perm_iff_count]; intro v
        simp only [Q, P1, P2, List.count_cons, List.count_append, List.count_reverse, List.count_nil]; omega
      exact T.contradict_of_perm1 d.hP hQch hpermQ

/-- **Tail Isolation**: On any minimal `Case3ABridge`, every `G`-neighbor of `b_k` lies in
`(if r < k then T_k else R_k) ∪ X₁ ∪ {z}`. -/
private lemma MinCase3ABridge.bk_isolated {T : TwoCompCore β} (d : MinCase3ABridge T)
    {w : β} (hadj : T.G.Adj (d.b T.k le_rfl) w) :
    (if d.r < T.k then w ∈ d.Tseg T.k le_rfl else w ∈ d.Rr) ∨ w ∈ T.X₁ ∨ w = d.z := by
  have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have hrev := T.reverse_valid d.hP
  have hsp_rev := T.splitByX_rev d.hP
  have hseg_rev : ∀ s (hs : s ≤ T.k),
      (splitByX T.X₁ d.P.reverse)[s]'(by rw [T.Ts_len hrev]; omega) = (d.Tseg (T.k - s) (by omega)).reverse := fun s hs => by
    simp only [hsp_rev.1, List.getElem_map, List.getElem_reverse, T.Ts_len d.hP, Case3ABridge.Tseg]; congr 2
  have h0rev := hseg_rev 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
  have hwP : w ∈ d.P := by
    by_contra hnot
    have hno := T.not_adj_head0_ext hrev (by rwa [List.mem_reverse])
    exact hno (by simpa only [h0rev, List.head_reverse, Case3ABridge.b] using hadj)
  by_cases hwX : w ∈ T.X₁
  · exact Or.inr (Or.inl hwX)
  by_cases hwz : w = d.z
  · exact Or.inr (Or.inr hwz)
  have hmem := (mem_interleave (splitByX_length T.X₁ d.P) w).mp ((interleave_splitByX T.X₁ d.P).symm ▸ hwP)
  rcases hmem with ⟨S, hS, hwS⟩ | hwx
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hS
    have hmk : m ≤ T.k := by rw [T.Ts_len d.hP] at hm; omega
    by_cases hm0 : m = 0
    · exfalso; subst hm0
      by_cases hwa0 : w = d.a 0 (Nat.zero_le _)
      · rw [hwa0] at hadj
        exact T.not_adj_head0_last_pos d.hP (j := T.k) (by omega) le_rfl (by simpa only [Case3ABridge.a, Case3ABridge.b, Case3ABridge.Tseg] using hadj.symm)
      · by_cases hwb0 : w = d.b 0 (Nat.zero_le _)
        · rw [hwb0] at hadj
          exact T.tails_nonadj d.hP (i := 0) (j := T.k) (by omega) le_rfl (by simpa only [Case3ABridge.b, Case3ABridge.Tseg] using hadj.symm)
        · obtain ⟨Pw, H0, hH0ne, hPw, hTsw, _, _, hH0h, _⟩ :=
            T.reorder_front_clique d.hP d.T0_clique hwS hwb0
          have hno := T.not_adj_head0_last_pos hPw (j := T.k) (by omega) le_rfl
          have h0w : (splitByX T.X₁ Pw)[0]'(by rw [T.Ts_len hPw]; omega) = H0 := by simp [hTsw]
          have hkw : (splitByX T.X₁ Pw)[T.k]'(by rw [T.Ts_len hPw]; omega) = d.Tseg T.k le_rfl := by
            simp only [hTsw]
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.k ≠ 0)
            have h1 : (H0 :: (splitByX T.X₁ d.P).tail)[T.k]'(by rw [← hTsw, T.Ts_len hPw]; omega) =
                (H0 :: (splitByX T.X₁ d.P).tail)[(T.k - 1) + 1]'(by rw [← hTsw, T.Ts_len hPw]; omega) := by
              congr 1; omega
            rw [h1, List.getElem_cons_succ, List.getElem_tail]; dsimp only [Case3ABridge.Tseg]; congr 1; omega
          exact hno (by simpa only [h0w, hkw, hH0h, Case3ABridge.b] using hadj.symm)
    · by_cases hmr : m = d.r
      · subst hmr
        have hwT' : w ∈ d.Lr ++ d.z :: d.Rr := d.hTreq ▸ hwS
        rcases List.mem_append.mp hwT' with hwL | hwzR
        · exfalso
          by_cases hwar : w = d.a d.r hrk
          · by_cases hrlt : d.r < T.k
            · have hno := T.not_adj_head0_last_pos hrev (j := T.k - d.r) (by omega) (by omega)
              have hidx : T.k - (T.k - d.r) = d.r := by omega
              have hsrev := hseg_rev (T.k - d.r) (by omega); simp only [hidx] at hsrev
              exact hno (by rw [hwar] at hadj; simpa only [h0rev, hsrev, List.head_reverse, List.getLast_reverse, Case3ABridge.a, Case3ABridge.b] using hadj)
            · have hrkeq : d.r = T.k := by omega
              have heq : d.a d.r hrk = d.a T.k le_rfl := by simp only [Case3ABridge.a, Case3ABridge.Tseg, hrkeq]
              exact d.ak_not_adj_bk_of_r_eq_k hrkeq (by rw [← heq, ← hwar]; exact hadj.symm)
          · by_cases hwur : w = d.ur
            · exact d.ur_not_adj_b le_rfl (by rw [← hwur]; exact hadj.symm)
            · -- Reorder `d.dual.T₀ = d.Lr.reverse` (a clique ending at `a_r`) so `w` is at front!
              have hP1 := d.dual.hP
              have hTs1 := d.dual_splitByX
              have h0d : (splitByX T.X₁ d.dual.P)[0]'(by rw [T.Ts_len hP1]; omega) = d.Lr.reverse := d.dual_T0
              have hw_not_last : w ≠ ((splitByX T.X₁ d.dual.P)[0]'(by rw [T.Ts_len hP1]; omega)).getLast
                  (T.Ts_ne hP1 _ (List.getElem_mem _)) := by
                simp only [h0d, List.getLast_reverse, d.Lr_Rr_props.2.2.2.2.1]; exact hwar
              obtain ⟨Pw, H0, hH0ne, hPw, hTsw, _, _, hH0h, _⟩ :=
                T.reorder_front_clique hP1 d.dual.T0_clique (by rw [h0d, List.mem_reverse]; exact hwL) hw_not_last
              have hno := T.not_adj_head0_last_pos hPw (j := T.k) (by omega) le_rfl
              have h0w : (splitByX T.X₁ Pw)[0]'(by rw [T.Ts_len hPw]; omega) = H0 := by simp [hTsw]
              have hkw_last : ((splitByX T.X₁ Pw)[T.k]'(by rw [T.Ts_len hPw]; omega)).getLast
                  (T.Ts_ne hPw _ (List.getElem_mem _)) = d.b T.k le_rfl := by
                have hkw1 : (splitByX T.X₁ Pw)[T.k]'(by rw [T.Ts_len hPw]; omega) =
                    (splitByX T.X₁ d.dual.P)[T.k]'(by rw [T.Ts_len hP1]; omega) := by
                  have h1 : (splitByX T.X₁ Pw)[T.k]'(by rw [T.Ts_len hPw]; omega) =
                      (H0 :: (splitByX T.X₁ d.dual.P).tail)[(T.k - 1) + 1]'(by rw [← hTsw, T.Ts_len hPw]; omega) := by
                    simp only [hTsw]; congr 1; omega
                  rw [h1, List.getElem_cons_succ, List.getElem_tail]; congr 1; omega
                have hTs_len : (splitByX T.X₁ d.P).length = T.k + 1 := T.Ts_len d.hP
                have htd_len : (((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).length = d.r - 1 := by simp [hTs_len]; omega
                have hmid_len : ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse).length = d.r - 1 := by
                  simp only [List.length_map, List.length_reverse, htd_len]
                by_cases hrlt : d.r < T.k
                · have hseg : (splitByX T.X₁ d.dual.P)[T.k]'(by rw [T.Ts_len hP1]; omega) = d.Tseg T.k le_rfl := by
                    have h1 : (splitByX T.X₁ d.dual.P)[T.k]'(by rw [T.Ts_len hP1]; omega) =
                        (d.Lr.reverse :: ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse ++
                          (((splitByX T.X₁ d.P)[0]'(by omega)).reverse ++ d.z :: d.Rr) :: (splitByX T.X₁ d.P).drop (d.r + 1)))[(T.k - 1) + 1]'(by simp [hTs_len]; omega) := by
                      simp only [hTs1]; congr 1; omega
                    rw [h1, List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len]; omega)]
                    let tailZ := (((splitByX T.X₁ d.P)[0]'(by omega)).reverse ++ d.z :: d.Rr) :: (splitByX T.X₁ d.P).drop (d.r + 1)
                    have h2 : tailZ[T.k - 1 - ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) =
                        tailZ[(T.k - d.r - 1) + 1]'(by simp [tailZ, hTs_len]; omega) := by
                      congr 1; rw [hmid_len]; omega
                    change tailZ[T.k - 1 - ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse).length]'(by simp [tailZ, hTs_len]; omega) = _
                    rw [h2]; dsimp only [tailZ]; rw [List.getElem_cons_succ, List.getElem_drop]
                    dsimp only [Case3ABridge.Tseg]; congr 1; omega
                  simp only [hkw1, hseg]; rfl
                · have hrkeq : d.r = T.k := by omega
                  have hseg : (splitByX T.X₁ d.dual.P)[T.k]'(by rw [T.Ts_len hP1]; omega) =
                      ((splitByX T.X₁ d.P)[0]'(by omega)).reverse ++ d.z :: d.Rr := by
                    have h1 : (splitByX T.X₁ d.dual.P)[T.k]'(by rw [T.Ts_len hP1]; omega) =
                        (d.Lr.reverse :: ((((splitByX T.X₁ d.P).drop 1).take (d.r - 1)).reverse.map List.reverse ++
                          (((splitByX T.X₁ d.P)[0]'(by omega)).reverse ++ d.z :: d.Rr) :: (splitByX T.X₁ d.P).drop (d.r + 1)))[(d.r - 1) + 1]'(by simp [hTs_len]; omega) := by
                      simp only [hTs1]; congr 1; omega
                    rw [h1, List.getElem_cons_succ, List.getElem_append_right (by rw [hmid_len])]
                    simp only [hmid_len, Nat.sub_self, List.getElem_cons_zero]
                  simp only [hkw1, hseg, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons d.hRrne,
                    d.Lr_Rr_props.2.2.2.2.2.1, Case3ABridge.b, Case3ABridge.Tseg, hrkeq]
              exact hno (by rw [hkw_last]; simpa only [h0w, hH0h] using hadj.symm)
        · rcases List.mem_cons.mp hwzR with rfl | hwR
          · exact (hwz rfl).elim
          · by_cases hrlt : d.r < T.k
            · exfalso
              by_cases hwzp : w = d.zp
              · exact d.zp_not_adj_bk hrlt (by rw [← hwzp]; exact hadj.symm)
              · by_cases hwbr : w = d.b d.r hrk
                · exact T.tails_nonadj d.hP hrlt le_rfl (by rw [hwbr] at hadj; simpa only [Case3ABridge.b, Case3ABridge.Tseg] using hadj.symm)
                · exact d.bk_not_adj_int_Rr hrlt hwR hwzp hwbr hadj
            · exact Or.inl (by simp only [hrlt, ↓reduceIte]; exact hwR)
      · by_cases hmk_eq : m = T.k
        · subst hmk_eq
          have hrlt : d.r < T.k := by omega
          exact Or.inl (by simp only [hrlt, ↓reduceIte]; exact hwS)
        · exfalso
          by_cases hwam : w = d.a m hmk
          · have hno := T.not_adj_head0_last_pos hrev (j := T.k - m) (by omega) (by omega)
            have hidx : T.k - (T.k - m) = m := by omega
            have hsrev := hseg_rev (T.k - m) (by omega); simp only [hidx] at hsrev
            exact hno (by rw [hwam] at hadj; simpa only [h0rev, hsrev, List.head_reverse, List.getLast_reverse, Case3ABridge.a, Case3ABridge.b] using hadj)
          · by_cases hwbm : w = d.b m hmk
            · exact T.tails_nonadj d.hP (i := m) (j := T.k) (by omega) le_rfl (by rw [hwbm] at hadj; simpa only [Case3ABridge.b, Case3ABridge.Tseg] using hadj.symm)
            · exact d.bk_not_adj_int_Tm (by omega) (by omega) hmr hwS hwam hwbm hadj
  · exact (hwX ((T.xs_mem d.hP w).mp hwx)).elim

/-- On any `Case3ABridge`, `b_k` avoids the two inner separators `xs[j₀]` and `xs[i₀ - 1]`. -/
private lemma Case3ABridge.bk_not_adj_inner_xs {T : TwoCompCore β} (d : Case3ABridge T) :
    ¬ T.G.Adj (d.b T.k le_rfl) (d.xseg d.j₀ (by have := d.hji; have := d.hi₀k; omega)) ∧
    ¬ T.G.Adj (d.b T.k le_rfl) (d.xseg (d.i₀ - 1) (by have := d.hi₀k; omega)) := by
  have hj₀1 := d.hj₀1; have hji := d.hji; have hi₀k := d.hi₀k; have hk4 := T.hk4
  have hrev := T.reverse_valid d.hP
  have hsp := T.splitByX_rev d.hP
  have hseg : ∀ s (hs : s ≤ T.k),
      (splitByX T.X₁ d.P.reverse)[s]'(by rw [T.Ts_len hrev]; omega) = (d.Tseg (T.k - s) (by omega)).reverse := fun s hs => by
    simp only [hsp.1, List.getElem_map, List.getElem_reverse, T.Ts_len d.hP, Case3ABridge.Tseg]; congr 2
  have hxs_rev : ∀ s (hs : s < T.k),
      (d.P.reverse.filter (fun u => decide (u ∈ T.X₁)))[s]'(by rw [T.xs_len hrev]; omega) =
        d.xseg (T.k - 1 - s) (by omega) := fun s hs => by
    simp only [hsp.2, List.getElem_reverse, T.xs_len d.hP, Case3ABridge.xseg]
  have h0rev := hseg 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0rev
  have hjrev := hseg (T.k - d.i₀) (by omega); simp only [show T.k - (T.k - d.i₀) = d.i₀ by omega] at hjrev
  have hirev := hseg (T.k - d.j₀) (by omega); simp only [show T.k - (T.k - d.j₀) = d.j₀ by omega] at hirev
  have hinner := T.case3A_head0_not_adj_inner hrev (j := T.k - d.i₀) (i := T.k - d.j₀)
    (by omega) (by omega) (by omega)
    (by simpa only [hjrev, List.getLast_reverse, Case3ABridge.Tseg] using d.hai₀)
    (by simpa only [hirev, List.head_reverse, Case3ABridge.Tseg] using d.hbj₀)
  have h1 := hinner.1
  have h2 := hinner.2.1
  simp only [hxs_rev (T.k - d.i₀) (by omega), show T.k - 1 - (T.k - d.i₀) = d.i₀ - 1 by omega] at h1
  simp only [hxs_rev (T.k - d.j₀ - 1) (by omega), show T.k - 1 - (T.k - d.j₀ - 1) = d.j₀ by omega] at h2
  refine ⟨?_, ?_⟩
  · simpa only [h0rev, List.head_reverse, Case3ABridge.b] using h2
  · simpa only [h0rev, List.head_reverse, Case3ABridge.b] using h1

/-- **Checkmate on a minimal `Case3ABridge`** (`r < k` and `r = k` both fail `cut_ge_k`!). -/
private lemma MinCase3ABridge.false {T : TwoCompCore β} (d : MinCase3ABridge T) : False := by
  classical
  have hj₀1 := d.hj₀1; have hji := d.hji; have hi₀k := d.hi₀k; have hr1 := d.hr1; have hrk := d.hrk; have hk4 := T.hk4
  have ⟨hbk_W2, hW2_card, hW2_ind⟩ := d.W2_spec
  let W2 := insert T.r₂ (insert d.ur ((T.I_R d.hP).erase (d.b d.j₀ (by omega))))
  let W2_er := W2.erase (d.b T.k le_rfl)
  have hW2er_card : W2_er.card = T.k + 2 := by rw [Finset.card_erase_of_mem hbk_W2, hW2_card]; omega
  have hne_xj_xi : d.xseg (d.i₀ - 1) (by omega) ≠ d.xseg d.j₀ (by omega) := fun h => by
    have := (List.Nodup.getElem_inj_iff (T.xs_nodup d.hP)).mp h; omega
  have hxmem : ∀ s (hs : s < T.k), d.xseg s hs ∈ T.X₁ := fun s hs => (T.xs_mem d.hP _).mp (List.getElem_mem _)
  by_cases hrlt : d.r < T.k
  · -- **Case `r < k`**: replace `T_k` by any Ham path `Hk` (`xs[k-1] ~ Hk.head`)!
    let Tk := d.Tseg T.k le_rfl
    have hTkne : Tk ≠ [] := T.Ts_ne d.hP _ (List.getElem_mem _)
    have hTknd : Tk.Nodup := T.Ts_nodup d.hP (i := T.k) (by rw [T.Ts_len d.hP]; omega)
    have hTkch : Tk.IsChain T.G.Adj := T.Ts_chain d.hP (i := T.k) (by rw [T.Ts_len d.hP]; omega)
    have hreplace : ∀ (Hk : List β) (hHkne : Hk ≠ []), Hk.Nodup → Hk.IsChain T.G.Adj →
        (∀ v, v ∈ Hk ↔ v ∈ Tk) → T.G.Adj (d.xseg (T.k - 1) (by omega)) (Hk.head hHkne) →
        (∀ w ∈ W2_er, ¬ T.G.Adj (Hk.getLast hHkne) w) ∧
        (∀ w, T.G.Adj (Hk.getLast hHkne) w → w ∈ Tk ∨ w ∈ T.X₁ ∨ w = d.z) ∧
        ¬ T.G.Adj (Hk.getLast hHkne) (d.xseg d.j₀ (by omega)) ∧
        ¬ T.G.Adj (Hk.getLast hHkne) (d.xseg (d.i₀ - 1) (by omega)) := by
      intro Hk hHkne hHknd hHkch hHkmem hHx
      let P1 := interleave ((splitByX T.X₁ d.P).set T.k Hk) (d.P.filter (fun u => decide (u ∈ T.X₁)))
      have hres : T.IsValid P1 ∧ splitByX T.X₁ P1 = (splitByX T.X₁ d.P).set T.k Hk ∧
          P1.filter (fun u => decide (u ∈ T.X₁)) = d.P.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_last d.hP hHkne hHknd hHkch hHkmem hHx
      obtain ⟨hP1, hTs1, hxs1⟩ := hres
      have hseg_lt : ∀ s (hs : s < T.k),
          (splitByX T.X₁ P1)[s]'(by rw [T.Ts_len hP1]; omega) = d.Tseg s (by omega) := fun s hs => by
        simp only [hTs1, List.getElem_set_ne (by omega : T.k ≠ s), Case3ABridge.Tseg]
      have hseg_k : (splitByX T.X₁ P1)[T.k]'(by rw [T.Ts_len hP1]; omega) = Hk := by
        simp only [hTs1, List.getElem_set_self]
      let d1 : MinCase3ABridge T := {
        P := P1, hP := hP1, j₀ := d.j₀, i₀ := d.i₀, hj₀1 := hj₀1, hji := hji, hi₀k := hi₀k
        hbj₀ := by simpa only [hseg_lt d.j₀ (by omega), Case3ABridge.Tseg] using d.hbj₀
        hai₀ := by simpa only [hseg_lt d.i₀ hi₀k, Case3ABridge.Tseg] using d.hai₀
        r := d.r, hr1 := hr1, hrk := hrk, Lr := d.Lr, Rr := d.Rr, z := d.z
        hLrne := d.hLrne, hRrne := d.hRrne
        hTreq := by rw [hseg_lt d.r hrlt]; exact d.hTreq
        ha0_z := by simpa only [hseg_lt 0 (by omega), Case3ABridge.Tseg] using d.ha0_z
        hmin := fun d' => by
          have hm : (Case3ABridge.measure {
            P := P1, hP := hP1, j₀ := d.j₀, i₀ := d.i₀, hj₀1 := hj₀1, hji := hji, hi₀k := hi₀k
            hbj₀ := by simpa only [hseg_lt d.j₀ (by omega), Case3ABridge.Tseg] using d.hbj₀
            hai₀ := by simpa only [hseg_lt d.i₀ hi₀k, Case3ABridge.Tseg] using d.hai₀
            r := d.r, hr1 := hr1, hrk := hrk, Lr := d.Lr, Rr := d.Rr, z := d.z
            hLrne := d.hLrne, hRrne := d.hRrne
            hTreq := by rw [hseg_lt d.r hrlt]; exact d.hTreq
            ha0_z := by simpa only [hseg_lt 0 (by omega), Case3ABridge.Tseg] using d.ha0_z }) = d.measure := by
            simp only [Case3ABridge.measure, hseg_lt 0 (by omega)]; rfl
          rw [hm]; exact d.hmin d' }
      have hbk1 : d1.b T.k le_rfl = Hk.getLast hHkne := by simp only [Case3ABridge.b, Case3ABridge.Tseg, d1, hseg_k]
      have ⟨hbk1_W2, _, hW2_1_ind⟩ := d1.W2_spec
      have hW2_er_sub : W2_er ⊆ insert T.r₂ (insert d1.ur ((T.I_R d1.hP).erase (d1.b d1.j₀ (by have := d1.hji; have := d1.hi₀k; omega)))) := by
        intro w hw
        have ⟨hwbk, hwW⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwW with rfl | hw1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hw1 with rfl | hw2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have ⟨hwbj, hwI⟩ := Finset.mem_erase.mp hw2
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩))
            · simpa only [Case3ABridge.b, Case3ABridge.Tseg, d1, hseg_lt d.j₀ (by omega)] using hwbj
            · rcases Finset.mem_insert.mp hwI with rfl | hw3
              · exact Finset.mem_insert_self _ _
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw3
                have hlen_d := T.Ts_len d.hP
                have hik : i.1 < T.k := by
                  have hlt : i.1 ≤ T.k := by have := i.2; omega
                  have hne : i.1 ≠ T.k := fun h => hwbk (by simp [Case3ABridge.b, Case3ABridge.Tseg, h])
                  omega
                refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.1, by rw [T.Ts_len hP1]; omega⟩, Finset.mem_univ _, ?_⟩)
                simp only [d1, hseg_lt i.1 hik, Case3ABridge.Tseg]
      have hno_W2 : ∀ w ∈ W2_er, ¬ T.G.Adj (Hk.getLast hHkne) w := fun w hw hadj => by
        have hw1 := hW2_er_sub hw
        have hne : Hk.getLast hHkne ≠ w := hadj.ne
        exact hW2_1_ind (hbk1 ▸ hbk1_W2) hw1 hne hadj
      have hiso : ∀ w, T.G.Adj (Hk.getLast hHkne) w → w ∈ Tk ∨ w ∈ T.X₁ ∨ w = d.z := fun w hadj => by
        have h := d1.bk_isolated (hbk1.symm ▸ hadj)
        simp only [d1, hrlt, ↓reduceIte, Case3ABridge.Tseg, hseg_k] at h
        rcases h with h1 | h2 | h3
        · exact Or.inl ((hHkmem w).mp h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      have ⟨hxj, hxi⟩ := d1.toCase3ABridge.bk_not_adj_inner_xs
      simp only [hbk1, Case3ABridge.xseg, d1, hxs1] at hxj hxi
      exact ⟨hno_W2, hiso, hxj, hxi⟩
    have hnot_W2er : ∀ u ∈ Tk, u ∉ W2_er := fun u hu hm => by
      have ⟨hubk, huW⟩ := Finset.mem_erase.mp hm
      rcases Finset.mem_insert.mp huW with rfl | hu1
      · exact T.Ts_not_r₂ d.hP (List.getElem_mem _) hu rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · have hur_Tr : d.ur ∈ d.Tseg d.r hrk := by rw [Case3ABridge.Tseg, d.hTreq]; exact List.mem_append_left _ (List.getLast_mem d.hLrne)
          exact T.Ts_pair_disj d.hP (i := d.r) (j := T.k) (by rw [T.Ts_len d.hP]; omega)
            (by rw [T.Ts_len d.hP]; omega) (by omega) hur_Tr hu
        · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hu2) with rfl | hu3
          · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hu rfl
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu3
            by_cases hik : i.1 = T.k
            · exact hubk (hi.symm.trans (by simp [Case3ABridge.b, Case3ABridge.Tseg, hik]))
            · exact T.Ts_pair_disj d.hP (i := i.1) (j := T.k) i.2 (by rw [T.Ts_len d.hP]; omega) hik
                (List.getLast_mem _) (hi ▸ hu)
    let InB : β → Prop := fun u =>
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain T.G.Adj ∧
        (∀ v, v ∈ H ↔ v ∈ Tk.reverse) ∧ H.head hHne = u ∧ H.getLast hHne = Tk.reverse.getLast (List.reverse_ne_nil_iff.mpr hTkne)
    have hInB_props : ∀ u, InB u → u ∈ Tk ∧
        (∀ w ∈ W2_er, ¬ T.G.Adj u w) ∧
        (∀ w, T.G.Adj u w → w ∈ Tk ∨ w ∈ T.X₁ ∨ w = d.z) ∧
        ¬ T.G.Adj u (d.xseg d.j₀ (by omega)) ∧ ¬ T.G.Adj u (d.xseg (d.i₀ - 1) (by omega)) := by
      rintro u ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      have hHrmem : ∀ v, v ∈ H.reverse ↔ v ∈ Tk := fun v => by rw [List.mem_reverse, hHmem, List.mem_reverse]
      have hHrh : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = d.a T.k le_rfl := by
        rw [List.head_reverse, hHl, List.getLast_reverse]; rfl
      have hHrl : H.reverse.getLast (List.reverse_ne_nil_iff.mpr hHne) = u := by rw [List.getLast_reverse, hHh]
      have hHx : T.G.Adj (d.xseg (T.k - 1) (by omega)) (H.reverse.head (List.reverse_ne_nil_iff.mpr hHne)) := by
        rw [hHrh]
        have hxa := (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : T.k - 1 + 1 = T.k := by omega
        simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hidx] using hxa
      have hrep := hreplace H.reverse (List.reverse_ne_nil_iff.mpr hHne) (List.nodup_reverse.mpr hHnd)
        (isChain_reverse_of hHch) hHrmem hHx
      rw [hHrl] at hrep
      exact ⟨(hHrmem u).mp (hHrl ▸ List.getLast_mem _), hrep⟩
    have hInB_clq : ∀ u v, u ≠ v → InB u → InB v → T.G.Adj u v := by
      intro u v huv huB hvB; by_contra hn
      have ⟨huT, huNo, _, _, _⟩ := hInB_props u huB
      have ⟨hvT, hvNo, _, _, _⟩ := hInB_props v hvB
      have hind : T.G.IsIndepSet ((insert u (insert v W2_er) : Finset β) : Set β) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hxv | hxW <;> rcases hy with hyu | hyv | hyW
        · exact hxy (hxu.trans hyu.symm)
        · exact hn (hxu ▸ hyv ▸ hadj)
        · exact huNo y hyW (hxu ▸ hadj)
        · exact hn (hxv ▸ hyu ▸ hadj.symm)
        · exact hxy (hxv.trans hyv.symm)
        · exact hvNo y hyW (hxv ▸ hadj)
        · exact huNo x hxW (hyu ▸ hadj.symm)
        · exact hvNo x hxW (hyv ▸ hadj.symm)
        · exact hW2_ind (Finset.mem_of_mem_erase hxW) (Finset.mem_of_mem_erase hyW) hxy hadj
      have hle := T.hα (insert u (insert v W2_er)) hind
      rw [Finset.card_insert_of_notMem (by simp [huv, hnot_W2er u huT]),
        Finset.card_insert_of_notMem (hnot_W2er v hvT), hW2er_card] at hle; omega
    have hz_Tr : d.z ∈ d.Tseg d.r hrk := by rw [Case3ABridge.Tseg, d.hTreq]; simp
    have hz_notTk : d.z ∉ Tk := fun hm =>
      T.Ts_pair_disj d.hP (i := d.r) (j := T.k) (by rw [T.Ts_len d.hP]; omega) (by rw [T.Ts_len d.hP]; omega) (by omega) hz_Tr hm
    by_cases hTk2 : 2 ≤ Tk.length
    · by_cases hex_x : ∃ u, InB u ∧ T.G.Adj u (d.xseg (T.k - 1) (by omega))
      · -- `H` itself gives a valid tail replacement ending at `a_k` → `a_k ~ b_k` → EVERY `v ∈ Tk` is isolated!
        obtain ⟨u, ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩, hux⟩ := hex_x
        have hHmem' : ∀ v, v ∈ H ↔ v ∈ Tk := fun v => by rw [hHmem, List.mem_reverse]
        have hHl' : H.getLast hHne = d.a T.k le_rfl := by rw [hHl, List.getLast_reverse]; rfl
        have hrep_ak := hreplace H hHne hHnd hHch hHmem' (by rw [hHh]; exact hux.symm)
        rw [hHl'] at hrep_ak
        have hak_ne_bk : d.a T.k le_rfl ≠ d.b T.k le_rfl := ak3_head_ne_getLast hTkne hTknd hTk2
        have hak_bk : T.G.Adj (d.a T.k le_rfl) (d.b T.k le_rfl) := by
          by_contra hn
          have hak_notW2 : d.a T.k le_rfl ∉ W2 := fun hm => hnot_W2er _ (List.head_mem hTkne) (Finset.mem_erase.mpr ⟨hak_ne_bk, hm⟩)
          have hind : T.G.IsIndepSet ((insert (d.a T.k le_rfl) W2 : Finset β) : Set β) := by
            intro x hx y hy hxy hadj
            rcases Finset.mem_insert.mp hx with hxa | hxW <;> rcases Finset.mem_insert.mp hy with hya | hyW
            · exact hxy (hxa.trans hya.symm)
            · by_cases hyb : y = d.b T.k le_rfl
              · exact hn (hxa ▸ hyb ▸ hadj)
              · exact hrep_ak.1 y (Finset.mem_erase.mpr ⟨hyb, hyW⟩) (hxa ▸ hadj)
            · by_cases hxb : x = d.b T.k le_rfl
              · exact hn (hya ▸ hxb ▸ hadj.symm)
              · exact hrep_ak.1 x (Finset.mem_erase.mpr ⟨hxb, hxW⟩) (hya ▸ hadj.symm)
            · exact hW2_ind hxW hyW hxy hadj
          have hle := T.hα (insert (d.a T.k le_rfl) W2) hind
          rw [Finset.card_insert_of_notMem hak_notW2, hW2_card] at hle; omega
        have hallB := m_ham_cycle_tail_clique (List.reverse_ne_nil_iff.mpr hTkne)
          (List.nodup_reverse.mpr hTknd) (isChain_reverse_of hTkch)
          (by rw [List.head_reverse, List.getLast_reverse]; exact hak_bk.symm) hInB_clq
        let S := insert d.z ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega)))
        have hge := T.cut_ge_k (S := S) (A := Tk.toFinset) ⟨d.a T.k le_rfl, List.mem_toFinset.mpr (List.head_mem hTkne)⟩
          (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (List.mem_toFinset.mp hm) rfl)
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ d.hP (List.getElem_mem _) hz_Tr ∘ Eq.symm)
            (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ d.hP (List.getElem_mem _) hz_Tr ∘ Eq.symm)
            (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (Finset.disjoint_left.mpr fun v hv hS => by
            have hvT := List.mem_toFinset.mp hv
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hz_notTk hvT
            · exact T.Ts_not_X₁ (List.getElem_mem _) hvT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
          (fun v hv w hvw => by
            have hvT := List.mem_toFinset.mp hv
            have hprops : (w ∈ Tk ∨ w ∈ T.X₁ ∨ w = d.z) ∧
                ¬ T.G.Adj v (d.xseg d.j₀ (by omega)) ∧ ¬ T.G.Adj v (d.xseg (d.i₀ - 1) (by omega)) := by
              by_cases hva : v = d.a T.k le_rfl
              · rw [hva] at hvw ⊢; exact ⟨hrep_ak.2.1 w hvw, hrep_ak.2.2.1, hrep_ak.2.2.2⟩
              · have hvB := hallB v (List.mem_reverse.mpr hvT) (by rw [List.getLast_reverse]; exact hva)
                have h := hInB_props v hvB
                exact ⟨h.2.2.1 w hvw, h.2.2.2.1, h.2.2.2.2⟩
            rcases hprops.1 with hwT | hwX | rfl
            · exact Or.inl (List.mem_toFinset.mpr hwT)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at hvw; exact hprops.2.2 hvw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hprops.2.1 hvw, hwX⟩⟩))
            · exact Or.inr (Finset.mem_insert_self _ _))
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).card + 1 :=
            Finset.card_insert_le _ _
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
            Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card] at h1; omega
        omega
      · push Not at hex_x
        -- `cap_boundary` on `Tk.reverse` gives `z_star ∈ Tk \ InB`, and `InB` avoids 3 distinct separators in `X₁`!
        obtain ⟨z_star, hzTk_r, hz_notB, hz_cap⟩ :=
          m_cap_boundary (List.reverse_ne_nil_iff.mpr hTkne) (List.nodup_reverse.mpr hTknd)
            (isChain_reverse_of hTkch) (by simpa using hTk2) hInB_clq
        have hzTk : z_star ∈ Tk := List.mem_reverse.mp hzTk_r
        let Bfs := Tk.toFinset.filter InB
        have hBne : Bfs.Nonempty := ⟨d.b T.k le_rfl, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.getLast_mem hTkne),
            ⟨Tk.reverse, List.reverse_ne_nil_iff.mpr hTkne, List.nodup_reverse.mpr hTknd,
              isChain_reverse_of hTkch, fun _ => Iff.rfl, List.head_reverse _, rfl⟩⟩⟩
        let S := insert z_star (insert d.z (((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).erase (d.xseg (T.k - 1) (by omega))))
        have hge := T.cut_ge_k (S := S) hBne
          (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1) rfl)
          (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm1
            · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hzTk h1.symm
            · rcases Finset.mem_insert.mp hm1 with h2 | hm2
              · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) hz_Tr h2.symm
              · exact T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm2))))
          (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm1
            · exact T.Ts_not_r₂ d.hP (List.getElem_mem _) hzTk h1.symm
            · rcases Finset.mem_insert.mp hm1 with h2 | hm2
              · exact T.Ts_not_r₂ d.hP (List.getElem_mem _) hz_Tr h2.symm
              · exact T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm2))))
          (Finset.disjoint_left.mpr fun v hv hS => by
            have ⟨hvT, hvB⟩ := Finset.mem_filter.mp hv
            rcases Finset.mem_insert.mp hS with rfl | hS1
            · exact hz_notB hvB
            · rcases Finset.mem_insert.mp hS1 with rfl | hS2
              · exact hz_notTk (List.mem_toFinset.mp hvT)
              · exact T.Ts_not_X₁ (List.getElem_mem _) (List.mem_toFinset.mp hvT)
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS2))))
          (fun v hv w hvw => by
            have ⟨_, hvB⟩ := Finset.mem_filter.mp hv
            have ⟨_, _, hiso, hnoj, hnoi⟩ := hInB_props v hvB
            rcases hiso w hvw with hwT | hwX | rfl
            · rcases hz_cap v hvB w (List.mem_reverse.mpr hwT) hvw with hwB | hwz
              · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwT, hwB⟩)
              · rw [hwz]; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at hvw; exact hex_x v hvB hvw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoi hvw,
                    Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoj hvw, hwX⟩⟩⟩)))
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        have hne_xk_j : d.xseg (T.k - 1) (by omega) ≠ d.xseg d.j₀ (by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff (T.xs_nodup d.hP)).mp h; omega
        have hne_xk_i : d.xseg (T.k - 1) (by omega) ≠ d.xseg (d.i₀ - 1) (by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff (T.xs_nodup d.hP)).mp h; omega
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ (insert d.z (((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).erase (d.xseg (T.k - 1) (by omega)))).card + 1 :=
            Finset.card_insert_le _ _
          have h2 : (insert d.z (((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).erase (d.xseg (T.k - 1) (by omega)))).card ≤
              (((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).erase (d.xseg (T.k - 1) (by omega))).card + 1 :=
            Finset.card_insert_le _ _
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xk_i, Finset.mem_erase.mpr ⟨hne_xk_j, hxmem (T.k - 1) (by omega)⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
            Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card] at h2
          omega
        omega
    · -- `Tk.length = 1`: `b_k` is isolated singleton in `G - X₁` and avoids `xs[j₀], xs[i₀ - 1]`!
      have hTk1 : Tk.length = 1 := by have := List.length_pos_of_ne_nil hTkne; omega
      have ⟨hnoj, hnoi⟩ := d.toCase3ABridge.bk_not_adj_inner_xs
      let S := (T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))
      have hge := T.cut_ge_k (S := S) (A := {d.b T.k le_rfl}) (Finset.singleton_nonempty _)
        (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (List.getLast_mem hTkne) (Finset.mem_singleton.mp hm).symm)
        (fun hm => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (fun hm => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (Finset.disjoint_singleton_left.mpr fun hm =>
          T.Ts_not_X₁ (List.getElem_mem _) (List.getLast_mem hTkne) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
        (fun v hv w hvw => by
          rw [Finset.mem_singleton.mp hv] at hvw
          have hwX : w ∈ T.X₁ := T.hno_noniso_sing₁ d.P d.hP.1 d.hP.2.1 d.hP.2.2 Tk (List.getElem_mem _) hTk1 _ (List.getLast_mem hTkne) w hvw
          exact Or.inr (Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoi hvw,
            Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoj hvw, hwX⟩⟩))
      have hScard : S.card = T.k - 2 := by
        dsimp only [S]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
          Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card]; omega
      omega
  · -- **Case `r = k`**: replace `R_k` by any Ham path `HR` (`d.z ~ HR.head`)!
    have hrk_eq : d.r = T.k := by omega
    have ⟨hLnd, hRnd, hLch, hRch, hLh, hRl, huz, hzzp⟩ := d.Lr_Rr_props
    have hndT : (d.Lr ++ d.z :: d.Rr).Nodup := d.hTreq ▸ T.Ts_nodup d.hP (i := d.r) (by rw [T.Ts_len d.hP]; omega)
    have hdisj_LR : ∀ x ∈ d.Lr, ∀ y ∈ d.z :: d.Rr, x ≠ y := (List.nodup_append.mp hndT).2.2
    have hz_notRr : d.z ∉ d.Rr := (List.nodup_cons.mp (List.nodup_append.mp hndT).2.1).1
    have hz_Tk : d.z ∈ d.Tseg T.k le_rfl := by
      have h : d.Tseg T.k le_rfl = d.Lr ++ d.z :: d.Rr := by simpa only [Case3ABridge.Tseg, hrk_eq] using d.hTreq
      rw [h]; simp
    have hRr_sub_Tk : ∀ u ∈ d.Rr, u ∈ d.Tseg T.k le_rfl := fun u hu => by
      have h : d.Tseg T.k le_rfl = d.Lr ++ d.z :: d.Rr := by simpa only [Case3ABridge.Tseg, hrk_eq] using d.hTreq
      rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
    have hreplaceR : ∀ (HR : List β) (hHRne : HR ≠ []), HR.Nodup → HR.IsChain T.G.Adj →
        (∀ v, v ∈ HR ↔ v ∈ d.Rr) → T.G.Adj d.z (HR.head hHRne) →
        (∀ w ∈ W2_er, ¬ T.G.Adj (HR.getLast hHRne) w) ∧
        (∀ w, T.G.Adj (HR.getLast hHRne) w → w ∈ d.Rr ∨ w ∈ T.X₁ ∨ w = d.z) ∧
        ¬ T.G.Adj (HR.getLast hHRne) (d.xseg d.j₀ (by omega)) ∧
        ¬ T.G.Adj (HR.getLast hHRne) (d.xseg (d.i₀ - 1) (by omega)) := by
      intro HR hHRne hHRnd hHRch hHRmem hHz
      let Hk := d.Lr ++ d.z :: HR
      have hHkne : Hk ≠ [] := List.append_ne_nil_of_left_ne_nil d.hLrne _
      have hHknd : Hk.Nodup := List.nodup_append.mpr ⟨hLnd,
        List.nodup_cons.mpr ⟨fun hm => hz_notRr ((hHRmem _).mp hm), hHRnd⟩,
        fun x hx y hy => hdisj_LR x hx y (by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hHRmem _).mp hy'))⟩
      have hHkch : Hk.IsChain T.G.Adj :=
        m_chain_app_cons hLch hHRch d.hLrne hHRne huz hHz
      have hHkmem : ∀ v, v ∈ Hk ↔ v ∈ d.Tseg T.k le_rfl := fun v => by
        have h : d.Tseg T.k le_rfl = d.Lr ++ d.z :: d.Rr := by simpa only [Case3ABridge.Tseg, hrk_eq] using d.hTreq
        rw [h]; simp only [Hk, List.mem_append, List.mem_cons, hHRmem]
      have hHx : T.G.Adj (d.xseg (T.k - 1) (by omega)) (Hk.head hHkne) := by
        rw [List.head_append_of_ne_nil d.hLrne, hLh]
        have hxa := (T.Ts_adj_xs d.hP (i := T.k - 1) (by rw [T.xs_len d.hP]; omega)).2
        have hidx : T.k - 1 + 1 = T.k := by omega
        simpa only [Case3ABridge.a, Case3ABridge.Tseg, Case3ABridge.xseg, hrk_eq, hidx] using hxa
      let P1 := interleave ((splitByX T.X₁ d.P).set T.k Hk) (d.P.filter (fun u => decide (u ∈ T.X₁)))
      have hres : T.IsValid P1 ∧ splitByX T.X₁ P1 = (splitByX T.X₁ d.P).set T.k Hk ∧
          P1.filter (fun u => decide (u ∈ T.X₁)) = d.P.filter (fun u => decide (u ∈ T.X₁)) :=
        T.replace_last d.hP hHkne hHknd hHkch hHkmem hHx
      obtain ⟨hP1, hTs1, hxs1⟩ := hres
      have hseg_lt : ∀ s (hs : s < T.k),
          (splitByX T.X₁ P1)[s]'(by rw [T.Ts_len hP1]; omega) = d.Tseg s (by omega) := fun s hs => by
        simp only [hTs1, List.getElem_set_ne (by omega : T.k ≠ s), Case3ABridge.Tseg]
      have hseg_k : (splitByX T.X₁ P1)[T.k]'(by rw [T.Ts_len hP1]; omega) = Hk := by
        simp only [hTs1, List.getElem_set_self]
      let d1 : MinCase3ABridge T := {
        P := P1, hP := hP1, j₀ := d.j₀, i₀ := d.i₀, hj₀1 := hj₀1, hji := hji, hi₀k := hi₀k
        hbj₀ := by simpa only [hseg_lt d.j₀ (by omega), Case3ABridge.Tseg] using d.hbj₀
        hai₀ := by simpa only [hseg_lt d.i₀ hi₀k, Case3ABridge.Tseg] using d.hai₀
        r := T.k, hr1 := by omega, hrk := le_rfl, Lr := d.Lr, Rr := HR, z := d.z
        hLrne := d.hLrne, hRrne := hHRne, hTreq := hseg_k
        ha0_z := by simpa only [hseg_lt 0 (by omega), Case3ABridge.Tseg] using d.ha0_z
        hmin := fun d' => by
          have hm : (Case3ABridge.measure {
            P := P1, hP := hP1, j₀ := d.j₀, i₀ := d.i₀, hj₀1 := hj₀1, hji := hji, hi₀k := hi₀k
            hbj₀ := by simpa only [hseg_lt d.j₀ (by omega), Case3ABridge.Tseg] using d.hbj₀
            hai₀ := by simpa only [hseg_lt d.i₀ hi₀k, Case3ABridge.Tseg] using d.hai₀
            r := T.k, hr1 := by omega, hrk := le_rfl, Lr := d.Lr, Rr := HR, z := d.z
            hLrne := d.hLrne, hRrne := hHRne, hTreq := hseg_k
            ha0_z := by simpa only [hseg_lt 0 (by omega), Case3ABridge.Tseg] using d.ha0_z }) = d.measure := by
            simp only [Case3ABridge.measure, hseg_lt 0 (by omega)]; rfl
          rw [hm]; exact d.hmin d' }
      have hbk1 : d1.b T.k le_rfl = HR.getLast hHRne := by
        simp only [Case3ABridge.b, Case3ABridge.Tseg, d1, hseg_k, Hk,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hHRne]
      have ⟨hbk1_W2, _, hW2_1_ind⟩ := d1.W2_spec
      have hW2_er_sub : W2_er ⊆ insert T.r₂ (insert d1.ur ((T.I_R d1.hP).erase (d1.b d1.j₀ (by have := d1.hji; have := d1.hi₀k; omega)))) := by
        intro w hw
        have ⟨hwbk, hwW⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hwW with rfl | hw1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hw1 with rfl | hw2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have ⟨hwbj, hwI⟩ := Finset.mem_erase.mp hw2
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩))
            · simpa only [Case3ABridge.b, Case3ABridge.Tseg, d1, hseg_lt d.j₀ (by omega)] using hwbj
            · rcases Finset.mem_insert.mp hwI with rfl | hw3
              · exact Finset.mem_insert_self _ _
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw3
                have hlen_d := T.Ts_len d.hP
                have hik : i.1 < T.k := by
                  have hlt : i.1 ≤ T.k := by have := i.2; omega
                  have hne : i.1 ≠ T.k := fun h => hwbk (by simp [Case3ABridge.b, Case3ABridge.Tseg, h])
                  omega
                refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.1, by rw [T.Ts_len hP1]; omega⟩, Finset.mem_univ _, ?_⟩)
                simp only [d1, hseg_lt i.1 hik, Case3ABridge.Tseg]
      have hno_W2 : ∀ w ∈ W2_er, ¬ T.G.Adj (HR.getLast hHRne) w := fun w hw hadj =>
        hW2_1_ind (hbk1 ▸ hbk1_W2) (hW2_er_sub hw) hadj.ne hadj
      have hiso : ∀ w, T.G.Adj (HR.getLast hHRne) w → w ∈ d.Rr ∨ w ∈ T.X₁ ∨ w = d.z := fun w hadj => by
        have h := d1.bk_isolated (hbk1.symm ▸ hadj)
        simp only [d1, lt_self_iff_false, ↓reduceIte] at h
        rcases h with h1 | h2 | h3
        · exact Or.inl ((hHRmem w).mp h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      have ⟨hxj, hxi⟩ := d1.toCase3ABridge.bk_not_adj_inner_xs
      simp only [hbk1, Case3ABridge.xseg, d1, hxs1] at hxj hxi
      exact ⟨hno_W2, hiso, hxj, hxi⟩
    have hnot_W2erR : ∀ u ∈ d.Rr, u ∉ W2_er := fun u hu hm => by
      have ⟨hubk, huW⟩ := Finset.mem_erase.mp hm
      have huTk := hRr_sub_Tk u hu
      rcases Finset.mem_insert.mp huW with rfl | hu1
      · exact T.Ts_not_r₂ d.hP (List.getElem_mem _) huTk rfl
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact hdisj_LR d.ur (List.getLast_mem d.hLrne) d.ur (List.mem_cons_of_mem _ hu) rfl
        · rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hu2) with rfl | hu3
          · exact T.Ts_not_r₁ d.hP (List.getElem_mem _) huTk rfl
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu3
            by_cases hik : i.1 = T.k
            · exact hubk (hi.symm.trans (by simp [Case3ABridge.b, Case3ABridge.Tseg, hik]))
            · exact T.Ts_pair_disj d.hP (i := i.1) (j := T.k) i.2 (by rw [T.Ts_len d.hP]; omega) hik
                (List.getLast_mem _) (hi ▸ huTk)
    let InR : β → Prop := fun u =>
      ∃ (H : List β) (hHne : H ≠ []), H.Nodup ∧ H.IsChain T.G.Adj ∧
        (∀ v, v ∈ H ↔ v ∈ d.Rr.reverse) ∧ H.head hHne = u ∧ H.getLast hHne = d.Rr.reverse.getLast (List.reverse_ne_nil_iff.mpr d.hRrne)
    have hInR_props : ∀ u, InR u → u ∈ d.Rr ∧
        (∀ w ∈ W2_er, ¬ T.G.Adj u w) ∧
        (∀ w, T.G.Adj u w → w ∈ d.Rr ∨ w ∈ T.X₁ ∨ w = d.z) ∧
        ¬ T.G.Adj u (d.xseg d.j₀ (by omega)) ∧ ¬ T.G.Adj u (d.xseg (d.i₀ - 1) (by omega)) := by
      rintro u ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩
      have hHrmem : ∀ v, v ∈ H.reverse ↔ v ∈ d.Rr := fun v => by rw [List.mem_reverse, hHmem, List.mem_reverse]
      have hHrh : H.reverse.head (List.reverse_ne_nil_iff.mpr hHne) = d.zp := by
        rw [List.head_reverse, hHl, List.getLast_reverse]; rfl
      have hHrl : H.reverse.getLast (List.reverse_ne_nil_iff.mpr hHne) = u := by rw [List.getLast_reverse, hHh]
      have hrep := hreplaceR H.reverse (List.reverse_ne_nil_iff.mpr hHne) (List.nodup_reverse.mpr hHnd)
        (isChain_reverse_of hHch) hHrmem (by rw [hHrh]; exact hzzp)
      rw [hHrl] at hrep
      exact ⟨(hHrmem u).mp (hHrl ▸ List.getLast_mem _), hrep⟩
    have hInR_clq : ∀ u v, u ≠ v → InR u → InR v → T.G.Adj u v := by
      intro u v huv huR hvR; by_contra hn
      have ⟨huRr, huNo, _, _, _⟩ := hInR_props u huR
      have ⟨hvRr, hvNo, _, _, _⟩ := hInR_props v hvR
      have hind : T.G.IsIndepSet ((insert u (insert v W2_er) : Finset β) : Set β) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxu | hxv | hxW <;> rcases hy with hyu | hyv | hyW
        · exact hxy (hxu.trans hyu.symm)
        · exact hn (hxu ▸ hyv ▸ hadj)
        · exact huNo y hyW (hxu ▸ hadj)
        · exact hn (hxv ▸ hyu ▸ hadj.symm)
        · exact hxy (hxv.trans hyv.symm)
        · exact hvNo y hyW (hxv ▸ hadj)
        · exact huNo x hxW (hyu ▸ hadj.symm)
        · exact hvNo x hxW (hyv ▸ hadj.symm)
        · exact hW2_ind (Finset.mem_of_mem_erase hxW) (Finset.mem_of_mem_erase hyW) hxy hadj
      have hle := T.hα (insert u (insert v W2_er)) hind
      rw [Finset.card_insert_of_notMem (by simp [huv, hnot_W2erR u huRr]),
        Finset.card_insert_of_notMem (hnot_W2erR v hvRr), hW2er_card] at hle; omega
    by_cases hRr2 : 2 ≤ d.Rr.length
    · by_cases hex_z : ∃ u, InR u ∧ T.G.Adj u d.z
      · obtain ⟨u, ⟨H, hHne, hHnd, hHch, hHmem, hHh, hHl⟩, huz'⟩ := hex_z
        have hHmem' : ∀ v, v ∈ H ↔ v ∈ d.Rr := fun v => by rw [hHmem, List.mem_reverse]
        have hHl' : H.getLast hHne = d.zp := by rw [hHl, List.getLast_reverse]; rfl
        have hrep_zp := hreplaceR H hHne hHnd hHch hHmem' (by rw [hHh]; exact huz'.symm)
        rw [hHl'] at hrep_zp
        have hzp_ne_bk : d.zp ≠ d.b T.k le_rfl := by
          have h := ak3_head_ne_getLast d.hRrne hRnd hRr2
          rw [hRl] at h; simpa only [Case3ABridge.zp, Case3ABridge.b, Case3ABridge.Tseg, hrk_eq] using h
        have hzp_bk : T.G.Adj d.zp (d.b T.k le_rfl) := by
          by_contra hn
          have hzp_notW2 : d.zp ∉ W2 := fun hm => hnot_W2erR _ (List.head_mem d.hRrne) (Finset.mem_erase.mpr ⟨hzp_ne_bk, hm⟩)
          have hind : T.G.IsIndepSet ((insert d.zp W2 : Finset β) : Set β) := by
            intro x hx y hy hxy hadj
            rcases Finset.mem_insert.mp hx with hxz | hxW <;> rcases Finset.mem_insert.mp hy with hyz | hyW
            · exact hxy (hxz.trans hyz.symm)
            · by_cases hyb : y = d.b T.k le_rfl
              · exact hn (hxz ▸ hyb ▸ hadj)
              · exact hrep_zp.1 y (Finset.mem_erase.mpr ⟨hyb, hyW⟩) (hxz ▸ hadj)
            · by_cases hxb : x = d.b T.k le_rfl
              · exact hn (hyz ▸ hxb ▸ hadj.symm)
              · exact hrep_zp.1 x (Finset.mem_erase.mpr ⟨hxb, hxW⟩) (hyz ▸ hadj.symm)
            · exact hW2_ind hxW hyW hxy hadj
          have hle := T.hα (insert d.zp W2) hind
          rw [Finset.card_insert_of_notMem hzp_notW2, hW2_card] at hle; omega
        have hchordR : T.G.Adj (d.Rr.reverse.head (List.reverse_ne_nil_iff.mpr d.hRrne))
            (d.Rr.reverse.getLast (List.reverse_ne_nil_iff.mpr d.hRrne)) := by
          rw [List.head_reverse, List.getLast_reverse, hRl]
          have hbeq : d.b d.r hrk = d.b T.k le_rfl := by simp only [Case3ABridge.b, Case3ABridge.Tseg, hrk_eq]
          rw [hbeq]; exact hzp_bk.symm
        have hallR := m_ham_cycle_tail_clique (List.reverse_ne_nil_iff.mpr d.hRrne)
          (List.nodup_reverse.mpr hRnd) (isChain_reverse_of hRch) hchordR hInR_clq
        let S := insert d.z ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega)))
        have hge := T.cut_ge_k (S := S) (A := d.Rr.toFinset) ⟨d.zp, List.mem_toFinset.mpr (List.head_mem d.hRrne)⟩
          (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (hRr_sub_Tk _ (List.mem_toFinset.mp hm)) rfl)
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ d.hP (List.getElem_mem _) hz_Tk ∘ Eq.symm)
            (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ d.hP (List.getElem_mem _) hz_Tk ∘ Eq.symm)
            (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (Finset.disjoint_left.mpr fun v hv hS => by
            have hvR := List.mem_toFinset.mp hv
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hz_notRr hvR
            · exact T.Ts_not_X₁ (List.getElem_mem _) (hRr_sub_Tk v hvR) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
          (fun v hv w hvw => by
            have hvR := List.mem_toFinset.mp hv
            have hprops : (w ∈ d.Rr ∨ w ∈ T.X₁ ∨ w = d.z) ∧
                ¬ T.G.Adj v (d.xseg d.j₀ (by omega)) ∧ ¬ T.G.Adj v (d.xseg (d.i₀ - 1) (by omega)) := by
              by_cases hvz : v = d.zp
              · rw [hvz] at hvw ⊢; exact ⟨hrep_zp.2.1 w hvw, hrep_zp.2.2.1, hrep_zp.2.2.2⟩
              · have hvB := hallR v (List.mem_reverse.mpr hvR) (by rw [List.getLast_reverse]; exact hvz)
                have h := hInR_props v hvB
                exact ⟨h.2.2.1 w hvw, h.2.2.2.1, h.2.2.2.2⟩
            rcases hprops.1 with hwR | hwX | rfl
            · exact Or.inl (List.mem_toFinset.mpr hwR)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at hvw; exact hprops.2.2 hvw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hprops.2.1 hvw, hwX⟩⟩))
            · exact Or.inr (Finset.mem_insert_self _ _))
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).card + 1 :=
            Finset.card_insert_le _ _
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
            Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card] at h1; omega
        omega
      · push Not at hex_z
        obtain ⟨z_star, hzRr_r, hz_notR, hz_cap⟩ :=
          m_cap_boundary (List.reverse_ne_nil_iff.mpr d.hRrne) (List.nodup_reverse.mpr hRnd)
            (isChain_reverse_of hRch) (by simpa using hRr2) hInR_clq
        have hzRr : z_star ∈ d.Rr := List.mem_reverse.mp hzRr_r
        let Rfs := d.Rr.toFinset.filter InR
        have hRne : Rfs.Nonempty := ⟨d.Rr.getLast d.hRrne, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.getLast_mem d.hRrne),
            ⟨d.Rr.reverse, List.reverse_ne_nil_iff.mpr d.hRrne, List.nodup_reverse.mpr hRnd,
              isChain_reverse_of hRch, fun _ => Iff.rfl, List.head_reverse _, rfl⟩⟩⟩
        let S := insert z_star ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega)))
        have hge := T.cut_ge_k (S := S) hRne
          (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (hRr_sub_Tk _ (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)) rfl)
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ d.hP (List.getElem_mem _) (hRr_sub_Tk _ hzRr) ∘ Eq.symm)
            (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ d.hP (List.getElem_mem _) (hRr_sub_Tk _ hzRr) ∘ Eq.symm)
            (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
          (Finset.disjoint_left.mpr fun v hv hS => by
            have ⟨hvR, hvB⟩ := Finset.mem_filter.mp hv
            rcases Finset.mem_insert.mp hS with rfl | hS'
            · exact hz_notR hvB
            · exact T.Ts_not_X₁ (List.getElem_mem _) (hRr_sub_Tk v (List.mem_toFinset.mp hvR))
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS')))
          (fun v hv w hvw => by
            have ⟨_, hvB⟩ := Finset.mem_filter.mp hv
            have ⟨_, _, hiso, hnoj, hnoi⟩ := hInR_props v hvB
            rcases hiso w hvw with hwR | hwX | rfl
            · rcases hz_cap v hvB w (List.mem_reverse.mpr hwR) hvw with hwB | hwz
              · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwR, hwB⟩)
              · rw [hwz]; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h => by rw [h] at hvw; exact hnoi hvw,
                  Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoj hvw, hwX⟩⟩))
            · exact (hex_z v hvB hvw).elim)
        have hScard : S.card ≤ T.k - 1 := by
          have h1 : S.card ≤ ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).card + 1 :=
            Finset.card_insert_le _ _
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
            Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card] at h1; omega
        omega
    · -- `d.Rr.length = 1`: `d.Rr = [b_k]`, `N_G(b_k) ⊆ {z} ∪ (X₁ \ {xs[j₀], xs[i₀-1]})`!
      have hRr1 : d.Rr.length = 1 := by have := List.length_pos_of_ne_nil d.hRrne; omega
      have hRreq : d.Rr = [d.b T.k le_rfl] := by
        cases h : d.Rr with
        | nil => exact (d.hRrne h).elim
        | cons x t =>
          cases t with
          | nil =>
            have hbeq : d.b T.k le_rfl = x := by
              have h1 := hRl
              simp only [Case3ABridge.b, Case3ABridge.Tseg, hrk_eq] at h1 ⊢
              rw [← h1]; simp [h]
            rw [hbeq]
          | cons _ _ => rw [h] at hRr1; simp at hRr1
      have ⟨hnoj, hnoi⟩ := d.toCase3ABridge.bk_not_adj_inner_xs
      let S := insert d.z ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega)))
      have hge := T.cut_ge_k (S := S) (A := {d.b T.k le_rfl}) (Finset.singleton_nonempty _)
        (fun hm => T.Ts_not_r₁ d.hP (List.getElem_mem _) (List.getLast_mem _) (Finset.mem_singleton.mp hm).symm)
        (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₁ d.hP (List.getElem_mem _) hz_Tk ∘ Eq.symm)
          (fun h => T.hr₁X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
        (fun hm => (Finset.mem_insert.mp hm).elim (T.Ts_not_r₂ d.hP (List.getElem_mem _) hz_Tk ∘ Eq.symm)
          (fun h => T.r₂_not_X₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
        (Finset.disjoint_singleton_left.mpr fun hm => by
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hz_notRr (hRreq ▸ List.mem_singleton.mpr h1.symm)
          · exact T.Ts_not_X₁ (List.getElem_mem _) (List.getLast_mem _) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)))
        (fun v hv w hvw => by
          rw [Finset.mem_singleton.mp hv] at hvw
          have hiso := d.bk_isolated hvw
          simp only [hrlt, ↓reduceIte, hRreq, List.mem_singleton] at hiso
          rcases hiso with rfl | hwX | rfl
          · exact (T.G.loopless.irrefl _ hvw).elim
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => by rw [h] at hvw; exact hnoi hvw,
                Finset.mem_erase.mpr ⟨fun h => by rw [h] at hvw; exact hnoj hvw, hwX⟩⟩))
          · exact Or.inr (Finset.mem_insert_self _ _))
      have hScard : S.card ≤ T.k - 1 := by
        have h1 : S.card ≤ ((T.X₁.erase (d.xseg d.j₀ (by omega))).erase (d.xseg (d.i₀ - 1) (by omega))).card + 1 :=
          Finset.card_insert_le _ _
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_xj_xi, hxmem (d.i₀ - 1) (by omega)⟩),
          Finset.card_erase_of_mem (hxmem d.j₀ (by omega)), T.hX₁card] at h1; omega
      omega

/-- **Step 5 Full**: Case 3A is impossible. -/
private lemma case3A_false (T : TwoCompCore β) {P : List β} (h3A : T.IsCase3A P) : False :=
  let ⟨d⟩ := T.exists_minCase3ABridge (T.exists_case3ABridge h3A)
  d.false

/-- **Master `TwoCompCore` Closure Theorem**: No `TwoCompCore` configuration exists! -/
private lemma false (T : TwoCompCore β) : False := by
  have hP := T.valid_P₀
  have hTs := T.Ts_len hP
  have hk4 := T.hk4
  by_cases hexA : ∃ (i : ℕ) (hi : i ≤ T.k),
      (((splitByX T.X₁ T.P₀)[i]'(by rw [T.Ts_len hP]; omega)).head (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂
  · obtain ⟨i, hi, hai⟩ := hexA
    have hi1 : 1 ≤ i := by
      by_contra h0; have hi0 : i = 0 := by omega
      subst hi0; exact T.head0_not_X₂ hP hai
    by_cases hexB : ∃ (j : ℕ) (hj : j ≤ T.k),
        (((splitByX T.X₁ T.P₀)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂
    · obtain ⟨j, hj, hbj⟩ := hexB
      have hjk : j < T.k := by
        by_contra hge; have hjk' : j = T.k := by omega
        subst hjk'; exact T.lastk_not_X₂ hP hbj
      by_cases hji : j + 2 ≤ i
      · exact T.case3A_false ⟨hP, j, i, hjk, hji, hi, hbj, hai⟩
      · by_cases hconsec : i = j + 1
        · subst hconsec
          exact T.hno_consec_pair₁₂ T.P₀ hP.1 hP.2.1 hP.2.2 j (by rw [hTs]; omega)
            ⟨T.Ts_ne hP _ (List.getElem_mem _), T.Ts_ne hP _ (List.getElem_mem _), hbj, hai⟩
        · have hij : i ≤ j := by omega
          exact T.swap.case3A_false (T.case3B_to_case3A_swap hP hi1 hij hjk hai hbj)
    · push Not at hexB
      -- `X₂ ∩ B₁(P₀) = ∅`, `a_i ∈ X₂`: apply `case2_false` on `P₀.reverse`!
      have hrev := T.reverse_valid hP
      have hsp := (T.splitByX_rev hP).1
      have hseg : ∀ s (hs : s ≤ T.k),
          (splitByX T.X₁ T.P₀.reverse)[s]'(by rw [T.Ts_len hrev]; omega) =
            ((splitByX T.X₁ T.P₀)[T.k - s]'(by rw [hTs]; omega)).reverse := fun s hs => by
        simp only [hsp, List.getElem_map, List.getElem_reverse, hTs]; congr 2
      refine T.case2_false hrev (j := T.k - i) ?_ (by omega) ?_
      · intro r hr; simp only [hseg r hr, List.head_reverse]; exact hexB (T.k - r) (by omega)
      · have hsegi := hseg (T.k - i) (by omega); simp only [show T.k - (T.k - i) = i by omega] at hsegi
        simpa only [hsegi, List.getLast_reverse] using hai
  · push Not at hexA
    by_cases hexB : ∃ (j : ℕ) (hj : j ≤ T.k),
        (((splitByX T.X₁ T.P₀)[j]'(by rw [T.Ts_len hP]; omega)).getLast (T.Ts_ne hP _ (List.getElem_mem _))) ∈ T.X₂
    · obtain ⟨j, hj, hbj⟩ := hexB
      have hjk : j < T.k := by
        by_contra hge; have hjk' : j = T.k := by omega
        subst hjk'; exact T.lastk_not_X₂ hP hbj
      exact T.case2_false hP hexA hjk hbj
    · push Not at hexB
      exact T.case1_false hP hexA hexB

end TwoCompCore

/-! ### Section 3: `c(H - V(C)) = 1` in Subcase B2 (`ak3_c_eq_one_subcaseB2`) -/

private lemma m_interleave_map {β γ : Type*} (f : β → γ) :
    ∀ (Ts : List (List β)) (xs : List β),
      (interleave Ts xs).map f = interleave (Ts.map (List.map f)) (xs.map f)
  | [], _ => rfl
  | [T], [] => rfl
  | T :: Tt, [] => by cases Tt <;> simp [interleave]
  | T :: Tt, x :: xt => by
    simp only [List.map_cons, interleave, List.map_append, m_interleave_map f Tt xt]

private lemma m_splitByX_map {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (Xβ : Finset β) (Xγ : Finset γ) (hfX : ∀ u, u ∈ Xβ ↔ f u ∈ Xγ)
    (L : List β) :
    splitByX Xγ (L.map f) = (splitByX Xβ L).map (List.map f) := by
  let Ts := splitByX Xβ L
  let xs := L.filter (fun u => decide (u ∈ Xβ))
  have hlen : Ts.length = xs.length + 1 := splitByX_length Xβ L
  have hL : L = interleave Ts xs := (interleave_splitByX Xβ L).symm
  have hmap : L.map f = interleave (Ts.map (List.map f)) (xs.map f) := by
    rw [hL, m_interleave_map]
  rw [hmap]
  refine (splitByX_interleave Xγ
    (by simp [hlen]) ?_ ?_).1
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact (hfX u).mp (of_decide_eq_true (List.mem_filter.mp hu).2)
  · intro S hS y hy
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    obtain ⟨u, huT, rfl⟩ := List.mem_map.mp hy
    intro hfu
    exact splitByX_disjoint_X Xβ L T hT u huT ((hfX u).mpr hfu)

/-- Expand a single contracted vertex `r` inside a `Nodup` list `L` into a nonempty `Nodup`
`G`-chain lying in the connected set `R` (`r ∈ R`), preserving length and all other edges. -/
private lemma m_expand_vertex_in_chain {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {R X : Finset α}
    (hRconn : (G.induce (R : Set α)).Connected)
    (hX_hit : ∀ x ∈ X, ∃ w ∈ R, G.Adj x w)
    {r : α} (hrR : r ∈ R)
    {P_edge : α → α → Prop}
    {L : List α} (hLnd : L.Nodup)
    (hL_offR : ∀ u ∈ L, u ≠ r → u ∉ R)
    (hL_adj : L.IsChain (fun a b =>
      (a = r ∧ b ∈ X) ∨ (b = r ∧ a ∈ X) ∨ (a ≠ r ∧ b ≠ r ∧ P_edge a b))) :
    ∃ L' : List α, L'.Nodup ∧ L.length ≤ L'.length ∧
      (∀ u ∈ L', u ∈ R ∨ (u ∈ L ∧ u ≠ r)) ∧
      L'.IsChain (fun a b => G.Adj a b ∨ (a ∉ R ∧ b ∉ R ∧ P_edge a b)) := by
  classical
  let E : α → α → Prop := fun a b =>
    (a = r ∧ b ∈ X) ∨ (b = r ∧ a ∈ X) ∨ (a ≠ r ∧ b ≠ r ∧ P_edge a b)
  let E' : α → α → Prop := fun a b => G.Adj a b ∨ (a ∉ R ∧ b ∉ R ∧ P_edge a b)
  have hsub_off : ∀ {M : List α}, (∀ u ∈ M, u ∈ L ∧ u ≠ r) → M.IsChain E → M.IsChain E' := by
    intro M hM hMch
    rw [List.isChain_iff_getElem] at hMch ⊢
    intro i hi
    have ha := hM (M[i]'(by omega)) (List.getElem_mem _)
    have hb := hM (M[i + 1]'hi) (List.getElem_mem _)
    rcases hMch i hi with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, hp⟩
    · exact (ha.2 h1).elim
    · exact (hb.2 h2).elim
    · exact Or.inr ⟨hL_offR _ ha.1 ha.2, hL_offR _ hb.1 hb.2, hp⟩
  by_cases hrL : r ∈ L
  · obtain ⟨A, B, hLeq⟩ := List.append_of_mem hrL
    have hndAB := List.nodup_append.mp (hLeq ▸ hLnd)
    have hndB := List.nodup_cons.mp hndAB.2.1
    have hA_off : ∀ u ∈ A, u ∈ L ∧ u ≠ r := fun u hu =>
      ⟨hLeq ▸ List.mem_append_left _ hu, fun h => hndAB.2.2 u hu r List.mem_cons_self h⟩
    have hB_off : ∀ u ∈ B, u ∈ L ∧ u ≠ r := fun u hu =>
      ⟨hLeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hu), fun h => hndB.1 (h ▸ hu)⟩
    have hchAB : (A ++ r :: B).IsChain E := hLeq ▸ hL_adj
    have hAch : A.IsChain E' := hsub_off hA_off (isChain_of_append_l_bj hchAB)
    have hBch : B.IsChain E' := hsub_off hB_off (by
      cases B with
      | nil => exact List.isChain_nil
      | cons b t => exact (List.isChain_cons_cons.mp (isChain_of_append_r_bj hchAB)).2)
    have hA_last_X : ∀ hAne : A ≠ [], A.getLast hAne ∈ X := fun hAne => by
      have hadj : E (A.getLast hAne) r := by
        simpa only [List.head_cons] using adj_across_append_bj hchAB hAne (List.cons_ne_nil r B)
      rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3, _⟩
      · exact ((hA_off _ (List.getLast_mem hAne)).2 h1).elim
      · exact h2
      · exact (h3 rfl).elim
    have hB_head_X : ∀ hBne : B ≠ [], B.head hBne ∈ X := fun hBne => by
      have hadj : E r (B.head hBne) :=
        (isChain_cons_head_tail hBne (isChain_of_append_r_bj hchAB)).1
      rcases hadj with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _, _⟩
      · exact h1
      · exact ((hB_off _ (List.head_mem hBne)).2 h2).elim
      · exact (h3 rfl).elim
    obtain ⟨W, hWne, hWnd, hWch, hWR, hAW, hWB⟩ :
        ∃ (W : List α) (hWne : W ≠ []), W.Nodup ∧ W.IsChain G.Adj ∧ (∀ w ∈ W, w ∈ R) ∧
          (∀ hAne : A ≠ [], G.Adj (A.getLast hAne) (W.head hWne)) ∧
          (∀ hBne : B ≠ [], G.Adj (W.getLast hWne) (B.head hBne)) := by
      by_cases hAne : A = []
      · by_cases hBne : B = []
        · exact ⟨[r], List.cons_ne_nil _ _, List.nodup_singleton r, List.isChain_singleton r,
            fun w hw => (List.mem_singleton.mp hw) ▸ hrR,
            fun h => (h hAne).elim, fun h => (h hBne).elim⟩
        · obtain ⟨w, hwR, hbw⟩ := hX_hit _ (hB_head_X hBne)
          exact ⟨[w], List.cons_ne_nil _ _, List.nodup_singleton w, List.isChain_singleton w,
            fun u hu => (List.mem_singleton.mp hu) ▸ hwR,
            fun h => (h hAne).elim, fun _ => by simpa using hbw.symm⟩
      · by_cases hBne : B = []
        · obtain ⟨w, hwR, haw⟩ := hX_hit _ (hA_last_X hAne)
          exact ⟨[w], List.cons_ne_nil _ _, List.nodup_singleton w, List.isChain_singleton w,
            fun u hu => (List.mem_singleton.mp hu) ▸ hwR,
            fun _ => by simpa using haw, fun h => (h hBne).elim⟩
        · obtain ⟨w₁, hw₁R, haw₁⟩ := hX_hit _ (hA_last_X hAne)
          obtain ⟨w₂, hw₂R, hbw₂⟩ := hX_hit _ (hB_head_X hBne)
          obtain ⟨W, hWne, hWnd, hWch, hWR, hWh, hWl⟩ :=
            ak3_exists_chain_in_connected_set hRconn hw₁R hw₂R
          exact ⟨W, hWne, hWnd, hWch, hWR,
            fun _ => by rw [hWh]; exact haw₁, fun _ => by rw [hWl]; exact hbw₂.symm⟩
    let L' := A ++ W ++ B
    have hL'nd : L'.Nodup :=
      ak3_nodup_append_three hndAB.1 hWnd hndB.2
        (fun x hxA hxW => hL_offR x (hA_off x hxA).1 (hA_off x hxA).2 (hWR x hxW))
        (fun x hxA hxB => hndAB.2.2 x hxA x (List.mem_cons_of_mem r hxB) rfl)
        (fun x hxW hxB => hL_offR x (hB_off x hxB).1 (hB_off x hxB).2 (hWR x hxW))
    have hL'len : L.length ≤ L'.length := by
      have hWpos : 1 ≤ W.length := List.length_pos_iff.mpr hWne
      rw [hLeq]; simp [L']; omega
    have hL'mem : ∀ u ∈ L', u ∈ R ∨ (u ∈ L ∧ u ≠ r) := fun u hu => by
      rcases List.mem_append.mp hu with hAW' | hB'
      · rcases List.mem_append.mp hAW' with hA' | hW'
        · exact Or.inr (hA_off u hA')
        · exact Or.inl (hWR u hW')
      · exact Or.inr (hB_off u hB')
    have hWch' : W.IsChain E' := List.IsChain.imp (fun _ _ h => Or.inl h) hWch
    have hAWch : (A ++ W).IsChain E' := by
      by_cases hAne : A = []
      · subst hAne; simpa using hWch'
      · exact List.isChain_append.mpr ⟨hAch, hWch', fun x hx y hy => by
          have hx' : x = A.getLast hAne := by
            have := List.getLast?_eq_some_getLast hAne; rw [this] at hx; exact (Option.some.inj hx).symm
          have hy' : y = W.head hWne := by
            have := List.head?_eq_some_head hWne; rw [this] at hy; exact (Option.some.inj hy).symm
          rw [hx', hy']; exact Or.inl (hAW hAne)⟩
    have hL'ch : L'.IsChain E' := by
      by_cases hBne : B = []
      · subst hBne; simpa [L'] using hAWch
      · exact List.isChain_append.mpr ⟨hAWch, hBch, fun x hx y hy => by
          have hAWne : A ++ W ≠ [] := List.append_ne_nil_of_right_ne_nil A hWne
          have hx' : x = W.getLast hWne := by
            have := List.getLast?_eq_some_getLast hAWne
            rw [this] at hx; rw [← Option.some.inj hx, List.getLast_append_of_ne_nil _ hWne]
          have hy' : y = B.head hBne := by
            have := List.head?_eq_some_head hBne; rw [this] at hy; exact (Option.some.inj hy).symm
          rw [hx', hy']; exact Or.inl (hWB hBne)⟩
    exact ⟨L', hL'nd, hL'len, hL'mem, hL'ch⟩
  · exact ⟨L, hLnd, le_rfl, fun u hu => Or.inr ⟨hu, fun h => hrL (h ▸ hu)⟩,
      hsub_off (fun u hu => ⟨hu, fun h => hrL (h ▸ hu)⟩) hL_adj⟩

/-- Lift a valid path `P_G` with `P_G.toFinset = P₀.toFinset` to a longest, min-component cycle
`C_P = none :: P_G.map some` in `joinK1 G`. -/
private lemma m_cycle_of_same_toFinset {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ P_G : List α} (hCeq : C = none :: P₀.map some)
    (hPG_nd : P_G.Nodup) (hPG_ch : P_G.IsChain G.Adj)
    (hPG_fin : P_G.toFinset = P₀.toFinset) :
    let C_P := none :: P_G.map some
    IsSimpleCycle (joinK1 G) C_P ∧
    C_P.length = C.length ∧
    C_P.toFinset = C.toFinset ∧
    (∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C_P.length) ∧
    (∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C_P.length →
      Nat.card ((joinK1 G).induce ((C_P.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent) := by
  intro C_P
  obtain ⟨hP₀_nd, _, hP₀_len2, _⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
  have hPG_len : P_G.length = P₀.length := by
    have h1 := List.toFinset_card_of_nodup hPG_nd
    have h2 := List.toFinset_card_of_nodup hP₀_nd
    rw [hPG_fin] at h1; omega
  have hPG_ne : P_G ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCP_len : C_P.length = C.length := by simp [C_P, hCeq, hPG_len]
  have hCP_fin : C_P.toFinset = C.toFinset := by
    ext z; simp only [C_P, hCeq, List.mem_toFinset, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr ha), rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨a, List.mem_toFinset.mp (hPG_fin.symm ▸ List.mem_toFinset.mpr ha), rfl⟩
  have hCP_cyc : IsSimpleCycle (joinK1 G) C_P := by
    refine ⟨by simp [C_P]; omega, List.nodup_cons.mpr ⟨by simp, hPG_nd.map (Option.some_injective α)⟩, ?_, ?_⟩
    · refine ak3_isChain_cons_of_head (by simp [hPG_ne]) ?_
        (ak3_isChain_map some (fun a b h => (joinK1_adj_some_some G a b).mpr h) hPG_ch)
      rw [List.head_map]; exact joinK1_adj_none_some G _
    · intro _
      rw [List.getLast_cons (by simp [hPG_ne]), List.getLast_map, List.head_cons]
      exact joinK1_adj_some_none G _
  refine ⟨hCP_cyc, hCP_len, hCP_fin, fun C' hC' => by rw [hCP_len]; exact hmax C' hC',
    fun C' hC' hlen => by rw [hCP_fin]; exact hminComp C' hC' (hlen.trans hCP_len)⟩

open scoped Classical in
/-- **Section 3.1**: Two disjoint components `R₁, R₂` of `G - V(P₀)` with the **same**
`k`-element neighborhood `X₁ = X₂` on `P₀` are impossible (via `PathCore.tight_alpha_false`). -/
private lemma ak3_c_eq_one_same_nbhd {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    (hno_ham : ¬ HasHamiltonianPath G)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R₁ R₂ : Finset α}
    (hR₁ne : R₁.Nonempty) (hR₁conn : (G.induce (R₁ : Set α)).Connected)
    (hR₁disj : ∀ r ∈ R₁, r ∉ P₀) (hR₁comp : ∀ r ∈ R₁, ∀ w, G.Adj r w → w ∈ R₁ ∨ w ∈ P₀)
    (hR₂ne : R₂.Nonempty)
    (hR₂disj : ∀ r ∈ R₂, r ∉ P₀) (hR₂comp : ∀ r ∈ R₂, ∀ w, G.Adj r w → w ∈ R₂ ∨ w ∈ P₀)
    (hR₁₂disj : Disjoint R₁ R₂)
    (hX₁card : (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)).card = k)
    (hXeq : P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r) =
      P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)) : False := by
  classical
  let X₁ : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)
  obtain ⟨r₂, hr₂R₂⟩ := hR₂ne
  have : Nonempty α := ⟨r₂⟩
  obtain ⟨r₁, hr₁R₁, Gstar, r₁S, Xstar, Pstar, hr₁S_val, hr₁_notXstar, hXstar_card, hXstar_mem,
      hXstar_sub, hr₁_adj, hGstar_off, _, hPstar_nd, hPstar_ch, hr₁_notPstar, hPstar_map, _, _,
      hscat_star, hconn_away_star, _, hnoLong_star⟩ :=
    ak3_comp_contraction hconn hκ_eq hTree hα hC hmax hCeq hR₁ne hR₁conn hR₁disj hR₁comp
  let Vstar : Finset α := insert r₁ (Finset.univ \ R₁)
  let R₂S : Finset ↥(Vstar : Set α) := Finset.univ.filter (fun u => u.1 ∈ R₂)
  let V' : Finset ↥(Vstar : Set α) := Finset.univ \ R₂S
  have hr₁S_notR₂S : r₁S ∉ R₂S := by
    simp only [R₂S, Finset.mem_filter, Finset.mem_univ, true_and, hr₁S_val]
    exact Finset.disjoint_left.mp hR₁₂disj hr₁R₁
  have hPstar_notR₂S : ∀ u ∈ Pstar, u ∉ R₂S := fun u hu hR => by
    have huR₂ : u.1 ∈ R₂ := (Finset.mem_filter.mp hR).2
    have huP₀ : u.1 ∈ P₀ := hPstar_map ▸ List.mem_map_of_mem hu
    exact hR₂disj u.1 huR₂ huP₀
  have hR₂S_nbhd : ∀ u v : ↥(Vstar : Set α), u ∈ R₂S → v ∉ R₂S → Gstar.Adj u v → v ∈ Xstar := by
    intro u v huR₂ hvnotR₂ hadj
    have huR : u.1 ∈ R₂ := (Finset.mem_filter.mp huR₂).2
    have hu_ne : u ≠ r₁S := fun h => hr₁S_notR₂S (h ▸ huR₂)
    by_cases hv_eq : v = r₁S
    · subst hv_eq
      have huX := (hr₁_adj u).mp hadj.symm
      exact (hR₂disj u.1 huR (List.mem_toFinset.mp (Finset.mem_filter.mp ((hXstar_mem u).mp huX)).1)).elim
    · have hadjG : G.Adj u.1 v.1 := (hGstar_off u v hu_ne hv_eq).mp hadj
      rcases hR₂comp u.1 huR v.1 hadjG with hvR₂ | hvP₀
      · exact (hvnotR₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR₂⟩)).elim
      · apply (hXstar_mem v).mpr
        rw [hXeq]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvP₀, ⟨u.1, huR, hadjG.symm⟩⟩
  let β' := ↥(V' : Set ↥(Vstar : Set α))
  let G' : SimpleGraph β' := Gstar.induce (V' : Set _)
  let r₁' : β' := ⟨r₁S, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₁S_notR₂S⟩⟩
  let X' : Finset β' := Finset.univ.filter (fun u => u.1 ∈ Xstar)
  let P' : List β' := Pstar.attach.map (fun u =>
    ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hPstar_notR₂S u.1 u.2⟩⟩)
  have hP'_map : P'.map Subtype.val = Pstar := by
    simp only [P', List.map_map]
    change Pstar.attach.map (fun i => id i.1) = Pstar
    rw [List.attach_map_val, List.map_id]
  have hX'_card : X'.card = k := by
    have himg : X'.image Subtype.val = Xstar := by
      ext u; simp only [Finset.mem_image, X', Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, hau⟩ => hau ▸ ha, fun hu =>
        ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hPstar_notR₂S u (List.mem_toFinset.mp (hXstar_sub hu))⟩⟩, hu, rfl⟩⟩
    rw [← hX₁card, ← hXstar_card, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hP'_nd : P'.Nodup := by
    have := hPstar_nd; rw [← hP'_map] at this; exact List.Nodup.of_map Subtype.val this
  have hP'_ch : P'.IsChain G'.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := List.isChain_iff_getElem.mp hPstar_ch i (by rw [← hP'_map, List.length_map]; exact hi)
    change Gstar.Adj (P'[i]'(by omega)).1 (P'[i + 1]'hi).1
    simpa only [← hP'_map, List.getElem_map] using h1
  have hP'_len2 : 2 ≤ P'.length := by
    have h1 := congrArg List.length hP'_map; simp only [List.length_map] at h1
    have h2 := congrArg List.length hPstar_map; simp only [List.length_map] at h2
    have h3 := hC.1; rw [hCeq] at h3; simp only [List.length_cons, List.length_map] at h3
    omega
  have hr₁'_notP' : r₁' ∉ P' := fun h =>
    hr₁_notPstar (hP'_map ▸ List.mem_map_of_mem (f := Subtype.val) h)
  have hX'_sub : X' ⊆ P'.toFinset := by
    intro u hu
    have huPstar : u.1 ∈ Pstar := List.mem_toFinset.mp (hXstar_sub (Finset.mem_filter.mp hu).2)
    rw [← hP'_map, List.mem_map] at huPstar
    obtain ⟨v, hv, hvu⟩ := huPstar
    exact List.mem_toFinset.mpr ((Subtype.ext hvu) ▸ hv)
  let PC : PathCore β' := {
    G := G'
    r₀ := r₁'
    X_G := X'
    P₀ := P'
    m := k
    hm2 := by omega
    hXcard := hX'_card
    hr₀X := by simp [X', r₁', hr₁_notXstar]
    hr₀_adj := fun u => by
      change Gstar.Adj r₁S u.1 ↔ u ∈ X'
      rw [hr₁_adj]; simp [X']
    hr₀_notP₀ := hr₁'_notP'
    hP₀_nd := hP'_nd
    hP₀_ch := hP'_ch
    hP₀_len2 := hP'_len2
    hXsub := hX'_sub
    hnoLong := fun Q hQnd hQch _ => by
      have h1 := hnoLong_star (Q.map Subtype.val) (hQnd.map Subtype.val_injective)
        (ak3_isChain_map Subtype.val (fun _ _ h => h) hQch)
      have h2 := congrArg List.length hP'_map
      simp only [List.length_map] at h1 h2; omega
  }
  -- 1. Tight `hα_r₀`: `I ∪ {r₂}` is independent in `G`!
  have hα_r₀ : ∀ I : Finset β', PC.r₀ ∈ I → Disjoint I PC.X_G →
      PC.G.IsIndepSet (I : Set β') → I.card ≤ PC.m + 2 := by
    intro I hr₁I hdisjIX hIind
    let f : β' → α := fun u => u.1.1
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
    have hr₂_not_img : r₂ ∉ I.image f := by
      intro hm
      obtain ⟨u, _, hfu⟩ := Finset.mem_image.mp hm
      change u.1.1 = r₂ at hfu
      exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu ▸ hr₂R₂⟩)
    let J : Finset α := insert r₂ (I.image f)
    have hJind : G.IsIndepSet (J : Set α) := by
      intro x hx y hy hxy hGxy
      have haux : ∀ u ∈ I, ¬ G.Adj r₂ (f u) := fun u hu hradj => by
        rcases hR₂comp r₂ hr₂R₂ (f u) hradj with hR₂ | hP₀
        · exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₂⟩)
        · have huX₁ : f u ∈ X₁ := by
            dsimp only [X₁]; rw [hXeq]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP₀, ⟨r₂, hr₂R₂, hradj.symm⟩⟩
          have huX' : u ∈ X' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hXstar_mem u.1).mpr huX₁⟩
          exact Finset.disjoint_left.mp hdisjIX hu huX'
      simp only [Finset.mem_coe, J, Finset.mem_insert, Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨u, huI, rfl⟩ <;> rcases hy with rfl | ⟨v, hvI, rfl⟩
      · exact hxy rfl
      · exact haux v hvI hGxy
      · exact haux u huI hGxy.symm
      · have huv : u ≠ v := fun h => hxy (congrArg f h)
        have hnot : ¬ Gstar.Adj u.1 v.1 := hIind huI hvI huv
        by_cases hu1 : u.1 = r₁S
        · have hv1 : v.1 ≠ r₁S := fun h => huv (Subtype.ext (hu1.trans h.symm))
          have hvnotR₁ : v.1.1 ∉ R₁ := by
            rcases Finset.mem_insert.mp v.1.2 with h1 | h2
            · exact (hv1 (Subtype.ext (h1.trans hr₁S_val.symm))).elim
            · exact (Finset.mem_sdiff.mp h2).2
          have hr₁v : G.Adj r₁ v.1.1 := by
            have : f u = r₁ := by dsimp [f]; rw [hu1, hr₁S_val]
            rwa [this] at hGxy
          rcases hR₁comp r₁ hr₁R₁ v.1.1 hr₁v with hvR₁ | hvP₀
          · exact hvnotR₁ hvR₁
          · exact hnot (hu1 ▸ (hr₁_adj v.1).mpr ((hXstar_mem v.1).mpr
              (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvP₀, ⟨r₁, hr₁R₁, hr₁v.symm⟩⟩)))
        · by_cases hv1 : v.1 = r₁S
          · have hunotR₁ : u.1.1 ∉ R₁ := by
              rcases Finset.mem_insert.mp u.1.2 with h1 | h2
              · exact (hu1 (Subtype.ext (h1.trans hr₁S_val.symm))).elim
              · exact (Finset.mem_sdiff.mp h2).2
            have hr₁u : G.Adj r₁ u.1.1 := by
              have : f v = r₁ := by dsimp [f]; rw [hv1, hr₁S_val]
              exact (this ▸ hGxy).symm
            rcases hR₁comp r₁ hr₁R₁ u.1.1 hr₁u with huR₁ | huP₀
            · exact hunotR₁ huR₁
            · exact hnot (hv1 ▸ ((hr₁_adj u.1).mpr ((hXstar_mem u.1).mpr
                (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huP₀, ⟨r₁, hr₁R₁, hr₁u.symm⟩⟩))).symm)
          · exact hnot ((hGstar_off u.1 v.1 hu1 hv1).mpr hGxy)
    have hle := hα J hJind
    rw [Finset.card_insert_of_notMem hr₂_not_img, Finset.card_image_of_injective _ hf_inj] at hle
    exact Nat.le_of_add_le_add_right hle
  -- 2. Scattering bound `hscat` via injection `(G' - X').CC ↪ (Gstar - Xstar).CC`.
  have hscat' : Nat.card (PC.G.induce ((PC.X_G : Set β')ᶜ)).ConnectedComponent ≤ PC.m + 1 := by
    let H' := G'.induce ((X' : Set β')ᶜ)
    let Hs := Gstar.induce ((Xstar : Set ↥(Vstar : Set α))ᶜ)
    have : Finite H'.ConnectedComponent := Finite.of_surjective H'.connectedComponentMk Quot.exists_rep
    have : Finite Hs.ConnectedComponent := Finite.of_surjective Hs.connectedComponentMk Quot.exists_rep
    have hnotX : ∀ u : ↥((X' : Set β')ᶜ), u.1.1 ∉ Xstar := fun u hu =>
      u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    have hι_walk : ∀ {u v : ↥((X' : Set β')ᶜ)}, H'.Walk u v →
        Hs.connectedComponentMk ⟨u.1.1, hnotX u⟩ = Hs.connectedComponentMk ⟨v.1.1, hnotX v⟩ := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons a c b hac _ ih =>
        have hstep : Hs.Adj ⟨a.1.1, hnotX a⟩ ⟨c.1.1, hnotX c⟩ := hac
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hstep)).trans ih
    let ι : H'.ConnectedComponent → Hs.ConnectedComponent :=
      Quot.lift (fun u => Hs.connectedComponentMk ⟨u.1.1, hnotX u⟩) (fun _ _ ⟨w⟩ => hι_walk w)
    have hι_inj : Function.Injective ι := by
      intro c₁ c₂ heq
      obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
      have hstay : ∀ {a b : ↥((Xstar : Set ↥(Vstar : Set α))ᶜ)} (p : Hs.Walk a b)
          (ha : a.1 ∉ R₂S), ∃ (hb : b.1 ∉ R₂S),
            H'.Reachable ⟨⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩,
              fun h => a.2 (Finset.mem_filter.mp h).2⟩
              ⟨⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩,
              fun h => b.2 (Finset.mem_filter.mp h).2⟩ := by
        intro a b p
        induction p with
        | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
        | @cons a c b hac rest ih =>
          intro ha
          have hc : c.1 ∉ R₂S := fun hcR => a.2 (hR₂S_nbhd c.1 a.1 hcR ha hac.symm)
          obtain ⟨hb, hreach⟩ := ih hc
          refine ⟨hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hreach⟩
          exact hac
      obtain ⟨_, hreach⟩ := hstay w (Finset.mem_sdiff.mp u.1.2).2
      exact SimpleGraph.ConnectedComponent.sound hreach
    have hle1 := Nat.card_le_card_of_injective ι hι_inj
    have hle2 := hscat_star Xstar hr₁_notXstar
    rw [hXstar_card, hX₁card] at hle2
    exact le_trans hle1 hle2
  -- 3. Connectivity away from `r₁'`: collapse `R₂S ↦ r₁'` along any walk in `Gstar - Sstar`!
  have hconn_away' : ∀ S : Finset β', PC.r₀ ∉ S → S.card < PC.m →
      (PC.G.induce ((S : Set β')ᶜ)).Connected := by
    intro S hr₁'S hScard
    let Sstar : Finset ↥(Vstar : Set α) := S.image Subtype.val
    have hr₁S_notSstar : r₁S ∉ Sstar := by
      intro hm; obtain ⟨u, huS, hu1⟩ := Finset.mem_image.mp hm
      have hu_eq : u = PC.r₀ := Subtype.ext hu1
      exact hr₁'S (hu_eq ▸ huS)
    have hSstar_card : Sstar.card < k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hScard
    have hcs := hconn_away_star Sstar hr₁S_notSstar hSstar_card
    let H' := G'.induce ((S : Set β')ᶜ)
    let Hs := Gstar.induce ((Sstar : Set ↥(Vstar : Set α))ᶜ)
    have hS_iff : ∀ (z : ↥(Vstar : Set α)) (hz : z ∉ R₂S),
        z ∉ Sstar → (⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩ : β') ∉ S :=
      fun z hz hzS hmem => hzS (Finset.mem_image.mpr ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩, hmem, rfl⟩)
    let Φ : ↥((Sstar : Set ↥(Vstar : Set α))ᶜ) → ↥((S : Set β')ᶜ) := fun z =>
      if hz : z.1 ∈ R₂S then ⟨r₁', hr₁'S⟩
      else ⟨⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩, hS_iff z.1 hz z.2⟩
    have hΦ_step : ∀ a b : ↥((Sstar : Set ↥(Vstar : Set α))ᶜ), Hs.Adj a b → H'.Reachable (Φ a) (Φ b) := by
      intro a b hab
      by_cases ha : a.1 ∈ R₂S <;> by_cases hb : b.1 ∈ R₂S
      · simp only [Φ, ha, hb, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      · simp only [Φ, ha, hb, ↓reduceDIte]
        have hbX : b.1 ∈ Xstar := hR₂S_nbhd a.1 b.1 ha hb hab
        exact SimpleGraph.Adj.reachable ((hr₁_adj b.1).mpr hbX)
      · simp only [Φ, ha, hb, ↓reduceDIte]
        have haX : a.1 ∈ Xstar := hR₂S_nbhd b.1 a.1 hb ha hab.symm
        exact SimpleGraph.Adj.reachable ((hr₁_adj a.1).mpr haX).symm
      · simp only [Φ, ha, hb, ↓reduceDIte]
        exact SimpleGraph.Adj.reachable hab
    have hΦ_walk : ∀ {a b : ↥((Sstar : Set ↥(Vstar : Set α))ᶜ)}, Hs.Walk a b → H'.Reachable (Φ a) (Φ b) := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hac _ ih => exact SimpleGraph.Reachable.trans (hΦ_step a c hac) ih
    have : Nonempty ↥((S : Set β')ᶜ) := ⟨⟨r₁', hr₁'S⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu_notS : u.1.1 ∉ Sstar := by
      intro hm; obtain ⟨x, hxS, hx1⟩ := Finset.mem_image.mp hm
      exact u.2 ((Subtype.ext hx1.symm) ▸ hxS)
    have hv_notS : v.1.1 ∉ Sstar := by
      intro hm; obtain ⟨x, hxS, hx1⟩ := Finset.mem_image.mp hm
      exact v.2 ((Subtype.ext hx1.symm) ▸ hxS)
    obtain ⟨w⟩ := hcs ⟨u.1.1, hu_notS⟩ ⟨v.1.1, hv_notS⟩
    have hreach := hΦ_walk w
    have hΦu : Φ ⟨u.1.1, hu_notS⟩ = u := by
      have huR : u.1.1 ∉ R₂S := (Finset.mem_sdiff.mp u.1.2).2
      simp only [Φ, huR, ↓reduceDIte]; exact Subtype.ext (Subtype.ext rfl)
    have hΦv : Φ ⟨v.1.1, hv_notS⟩ = v := by
      have hvR : v.1.1 ∉ R₂S := (Finset.mem_sdiff.mp v.1.2).2
      simp only [Φ, hvR, ↓reduceDIte]; exact Subtype.ext (Subtype.ext rfl)
    rwa [hΦu, hΦv] at hreach
  -- 4. `hno_noniso_sing` via `alpha_le_kappa_add_three_subcaseB1`.
  have hno_sing : ∀ Q', PC.IsValid Q' → ∀ T ∈ splitByX PC.X_G Q', T.length = 1 →
      ∀ u ∈ T, ∀ w, PC.G.Adj u w → w ∈ PC.X_G := by
    intro Q' hQ' T hT hT1 u huT w huw
    by_contra hw_notX
    let f : β' → α := fun z => z.1.1
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
    have hu_notr₁ : u.1 ≠ r₁S := fun h => by
      have huQ' : u ∈ Q' := interleave_splitByX PC.X_G Q' ▸
        (mem_interleave (splitByX_length PC.X_G Q') u).mpr (Or.inl ⟨T, hT, huT⟩)
      have hr₁Q' : r₁' ∈ Q' := (Subtype.ext h : u = r₁') ▸ huQ'
      exact hr₁'_notP' (List.mem_toFinset.mp (hQ'.2.2 ▸ List.mem_toFinset.mpr hr₁Q'))
    have hw_notr₁ : w.1 ≠ r₁S := fun h => by
      have huX : u.1 ∈ Xstar := (hr₁_adj u.1).mp (h ▸ huw.symm)
      exact splitByX_disjoint_X PC.X_G Q' T hT u huT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX⟩)
    have huw_G : G.Adj (f u) (f w) := (hGstar_off u.1 w.1 hu_notr₁ hw_notr₁).mp huw
    have hw_notX₁ : f w ∉ X₁ := fun h => hw_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hXstar_mem w.1).mpr h⟩)
    let Q_G : List α := Q'.map f
    have hP'_mapG : P'.map f = P₀ := by
      have h1 : P'.map f = (P'.map Subtype.val).map Subtype.val := by simp [f, List.map_map, Function.comp_def]
      rw [h1, hP'_map, hPstar_map]
    have hQG_nd : Q_G.Nodup := hQ'.1.map hf_inj
    have hQG_ch : Q_G.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hlt : i + 1 < Q'.length := by simpa [Q_G] using hi
      have hadj := List.isChain_iff_getElem.mp hQ'.2.1 i hlt
      have hne1 : (Q'[i]'(by omega)).1 ≠ r₁S := fun h => by
        have hr₁Q' : r₁' ∈ Q' := (Subtype.ext h : Q'[i]'(by omega) = r₁') ▸ List.getElem_mem _
        exact hr₁'_notP' (List.mem_toFinset.mp (hQ'.2.2 ▸ List.mem_toFinset.mpr hr₁Q'))
      have hne2 : (Q'[i + 1]'hlt).1 ≠ r₁S := fun h => by
        have hr₁Q' : r₁' ∈ Q' := (Subtype.ext h : Q'[i + 1]'hlt = r₁') ▸ List.getElem_mem _
        exact hr₁'_notP' (List.mem_toFinset.mp (hQ'.2.2 ▸ List.mem_toFinset.mpr hr₁Q'))
      simpa only [Q_G, List.getElem_map] using (hGstar_off _ _ hne1 hne2).mp hadj
    have hQG_fin : Q_G.toFinset = P₀.toFinset := by
      rw [← hP'_mapG]; ext z
      simp only [Q_G, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, List.mem_toFinset.mp (hQ'.2.2 ▸ List.mem_toFinset.mpr ha), h⟩,
             fun ⟨a, ha, h⟩ => ⟨a, List.mem_toFinset.mp (hQ'.2.2.symm ▸ List.mem_toFinset.mpr ha), h⟩⟩
    obtain ⟨hCQ_cyc, _, _, hCQ_max, hCQ_min⟩ :=
      m_cycle_of_same_toFinset hC hmax hminComp hCeq hQG_nd hQG_ch hQG_fin
    have hsp := m_splitByX_map f PC.X_G X₁ (fun z => by
      simp only [PC, X', X₁, f, Finset.mem_filter, Finset.mem_univ, true_and, hXstar_mem]) Q'
    have hX₁_eq' : Q_G.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r) = X₁ := by
      rw [hQG_fin]
    exact alpha_le_kappa_add_three_subcaseB1 hk4 hconn hκ_eq hTree hα hno_ham hCQ_cyc hCQ_max hCQ_min
      rfl hR₁ne hR₁conn
      (fun r hr h => hR₁disj r hr (List.mem_toFinset.mp (hQG_fin ▸ List.mem_toFinset.mpr h)))
      (fun r hr z hrz => (hR₁comp r hr z hrz).imp_right fun hz =>
        List.mem_toFinset.mp (hQG_fin.symm ▸ List.mem_toFinset.mpr hz))
      (by rw [hX₁_eq']; exact hX₁card)
      ⟨T.map f, by rw [hX₁_eq', hsp]; exact List.mem_map_of_mem hT, by simp [hT1],
       f u, List.mem_map_of_mem huT, f w, huw_G, by rw [hX₁_eq']; exact hw_notX₁⟩
  exact PC.tight_alpha_false hα_r₀ hscat' hconn_away' hno_sing

open scoped Classical in
/-- **Section 3.2**: No consecutive `X₁`-segment boundary `(b_j, a_{j+1})` can both lie in `X₂`
(lengthens `P₀` if `|R₂| ≥ 2`, or strictly reduces `c(H - V(C))` via swapping `x_j ↔ r₂` if `|R₂| = 1`). -/
private lemma ak3_two_comp_no_consec_pair {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ}
    (hκ_eq : vertexConnectivity G = k)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ P_G : List α} (hCeq : C = none :: P₀.map some)
    (hPG_nd : P_G.Nodup) (hPG_ch : P_G.IsChain G.Adj) (hPG_fin : P_G.toFinset = P₀.toFinset)
    {R₁ R₂ : Finset α}
    (hR₁conn : (G.induce (R₁ : Set α)).Connected)
    (hR₁disj : ∀ r ∈ R₁, r ∉ P₀)
    (hR₂ne : R₂.Nonempty) (hR₂conn : (G.induce (R₂ : Set α)).Connected)
    (hR₂disj : ∀ r ∈ R₂, r ∉ P₀) (hR₂comp : ∀ r ∈ R₂, ∀ w, G.Adj r w → w ∈ R₂ ∨ w ∈ P₀)
    (hR₁₂disj : Disjoint R₁ R₂)
    (hX₂card : (P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)).card = k)
    {j : ℕ} (hj : j + 1 < (splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)) P_G).length)
    (hne1 : (splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)) P_G)[j]'(by omega) ≠ [])
    (hne2 : (splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)) P_G)[j + 1]'hj ≠ [])
    (hbj : ((splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)) P_G)[j]'(by omega)).getLast hne1 ∈
      P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r))
    (haj1 : ((splitByX (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)) P_G)[j + 1]'hj).head hne2 ∈
      P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)) : False := by
  classical
  let X₁ : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)
  let X₂ : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)
  obtain ⟨hCP_cyc, hCP_len, hCP_fin, hCP_max, hCP_min⟩ :=
    m_cycle_of_same_toFinset hC hmax hminComp hCeq hPG_nd hPG_ch hPG_fin
  obtain ⟨_, _, hPG_len2, hnoLong_PG⟩ := ak3_noLong_G_of_joinK1 hCP_cyc hCP_max rfl
  have hPG_ne : P_G ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hR₁disj' : ∀ r ∈ R₁, r ∉ P_G := fun r hr h =>
    hR₁disj r hr (List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr h))
  have hR₂disj' : ∀ r ∈ R₂, r ∉ P_G := fun r hr h =>
    hR₂disj r hr (List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr h))
  have hX₁_eq : P_G.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r) = X₁ := by rw [hPG_fin]
  obtain ⟨hTs_ne, _, _, hxs_mem⟩ := ak3_splitByX_valid_of_comp hPG_ne hPG_nd hPG_ch hnoLong_PG hR₁conn hR₁disj'
  rw [hX₁_eq] at hTs_ne hxs_mem
  let Ts := splitByX X₁ P_G
  let xs := P_G.filter (fun u => decide (u ∈ X₁))
  have hlen : Ts.length = xs.length + 1 := splitByX_length X₁ P_G
  have hj_xs : j < xs.length := by change j + 1 < Ts.length at hj; omega
  obtain ⟨hAne, hBne, hsp, _, hAlast, hBhead, _, _, _⟩ := ak3_split_one hlen hTs_ne hj_xs
  let A := interleave (Ts.take (j + 1)) (xs.take j)
  let B := interleave (Ts.drop (j + 1)) (xs.drop (j + 1))
  let xj := xs[j]'hj_xs
  have hPsp : P_G = A ++ xj :: B := (interleave_splitByX X₁ P_G).symm.trans hsp
  have hnd1 := List.nodup_append.mp (hPsp ▸ hPG_nd)
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hAch : A.IsChain G.Adj := isChain_of_append_l_bj (hPsp ▸ hPG_ch)
  have hBch : B.IsChain G.Adj := (isChain_cons_head_tail hBne (isChain_of_append_r_bj (hPsp ▸ hPG_ch))).2
  have hA_X₂ : A.getLast hAne ∈ X₂ := by simpa only [A, hAlast] using hbj
  have hB_X₂ : B.head hBne ∈ X₂ := by simpa only [B, hBhead] using haj1
  have hAB_ne : A.getLast hAne ≠ B.head hBne := fun h =>
    hnd1.2.2 _ (List.getLast_mem hAne) _ (List.mem_cons_of_mem xj (List.head_mem hBne)) h
  have hxj_X₁ : xj ∈ X₁ := (hxs_mem xj).mp (List.getElem_mem hj_xs)
  by_cases hR₂_ge2 : 2 ≤ R₂.card
  · -- Case 1: `|R₂| ≥ 2` → 2-entry path `W` in `R₂` lengthens `P_G`!
    have hdisjR₂X₂ : Disjoint R₂ X₂ := Finset.disjoint_left.mpr fun r hr hx =>
      hR₂disj r hr (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    have hNR₂ : ∀ r ∈ R₂, ∀ w, G.Adj r w → w ∈ R₂ ∨ w ∈ X₂ := fun r hr w hrw =>
      (hR₂comp r hr w hrw).imp_right fun hwP =>
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwP, ⟨r, hr, hrw.symm⟩⟩
    obtain ⟨w₁, hw₁R₂, w₂, hw₂R₂, hw12, hAw₁, hBw₂⟩ :=
      ak3_exists_two_entry_in_comp (le_of_eq hκ_eq.symm) hR₂_ge2 hdisjR₂X₂ hX₂card hNR₂
        hA_X₂ hB_X₂ hAB_ne (Finset.mem_filter.mp hA_X₂).2 (Finset.mem_filter.mp hB_X₂).2
    obtain ⟨W, hWne, hWnd, hWch, hWR₂, hWh, hWl⟩ :=
      ak3_exists_chain_in_connected_set hR₂conn hw₁R₂ hw₂R₂
    have hWlen2 : 2 ≤ W.length := by
      cases W with
      | nil => exact (hWne rfl).elim
      | cons a t =>
        cases t with
        | nil =>
          have h1 : a = w₁ := by simpa using hWh
          have h2 : a = w₂ := by simpa using hWl
          exact (hw12 (h1.symm.trans h2)).elim
        | cons _ _ => simp
    let Q := A ++ W ++ B
    have hQnd : Q.Nodup :=
      ak3_nodup_append_three hnd1.1 hWnd hnd2.2
        (fun u huA huW => hR₂disj' u (hWR₂ u huW) (hPsp ▸ List.mem_append_left _ huA))
        (fun u huA huB => hnd1.2.2 u huA u (List.mem_cons_of_mem xj huB) rfl)
        (fun u huW huB => hR₂disj' u (hWR₂ u huW) (hPsp ▸ List.mem_append_right _ (List.mem_cons_of_mem xj huB)))
    have hQch : Q.IsChain G.Adj :=
      m_chain_app (m_chain_app hAch hWch hAne hWne (by rw [hWh]; exact hAw₁)) hBch
        (List.append_ne_nil_of_right_ne_nil A hWne) hBne
        (by rw [List.getLast_append_of_ne_nil _ hWne, hWl]; exact hBw₂.symm)
    have hle := hnoLong_PG Q hQnd hQch
    rw [hPsp] at hle; simp [Q] at hle; omega
  · -- Case 2: `|R₂| = 1` (`R₂ = {r₂}`) → swap `xj ↔ r₂` strictly reduces `c(H - V(C))`!
    have hR₂1 : R₂.card = 1 := by have := Finset.card_pos.mpr hR₂ne; omega
    obtain ⟨r₂, hR₂eq⟩ := Finset.card_eq_one.mp hR₂1
    have hr₂_mem : r₂ ∈ R₂ := hR₂eq.symm ▸ Finset.mem_singleton_self r₂
    have hr₂_notP : r₂ ∉ P_G := hR₂disj' r₂ hr₂_mem
    have hAr₂ : G.Adj (A.getLast hAne) r₂ := by
      obtain ⟨r, hr, hadj⟩ := (Finset.mem_filter.mp hA_X₂).2
      have hrr : r = r₂ := Finset.mem_singleton.mp (hR₂eq ▸ hr)
      rwa [hrr] at hadj
    have hBr₂ : G.Adj r₂ (B.head hBne) := by
      obtain ⟨r, hr, hadj⟩ := (Finset.mem_filter.mp hB_X₂).2
      have hrr : r = r₂ := Finset.mem_singleton.mp (hR₂eq ▸ hr)
      exact (hrr ▸ hadj).symm
    let P' := A ++ r₂ :: B
    have hP'nd : P'.Nodup :=
      List.nodup_append.mpr ⟨hnd1.1, List.nodup_cons.mpr ⟨fun h => hr₂_notP (hPsp ▸ List.mem_append_right _ (List.mem_cons_of_mem xj h)), hnd2.2⟩,
        fun u huA v hv h => by
          subst h; rcases List.mem_cons.mp hv with rfl | huB
          · exact hr₂_notP (hPsp ▸ List.mem_append_left _ huA)
          · exact hnd1.2.2 u huA u (List.mem_cons_of_mem xj huB) rfl⟩
    have hP'ch : P'.IsChain G.Adj := m_chain_app_cons hAch hBch hAne hBne hAr₂ hBr₂
    have hP'len : P'.length = P_G.length := by rw [hPsp]; simp [P']
    have hP'ne : P' ≠ [] := List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil r₂ B)
    let C_P := none :: P_G.map some
    let C' := none :: P'.map some
    have hC'_cyc : IsSimpleCycle (joinK1 G) C' := by
      refine ⟨by simp [C', hP'len]; omega, List.nodup_cons.mpr ⟨by simp, hP'nd.map (Option.some_injective α)⟩, ?_, ?_⟩
      · refine ak3_isChain_cons_of_head (by simp [hP'ne]) ?_
          (ak3_isChain_map some (fun a b h => (joinK1_adj_some_some G a b).mpr h) hP'ch)
        rw [List.head_map]; exact joinK1_adj_none_some G _
      · intro _
        rw [List.getLast_cons (by simp [hP'ne]), List.getLast_map, List.head_cons]
        exact joinK1_adj_some_none G _
    have hC'_len : C'.length = C_P.length := by simp [C', C_P, hP'len]
    -- Compare connected components of `H - V(C_P)` and `H - V(C')`.
    let H1 := (joinK1 G).induce ((C_P.toFinset : Set (Option α))ᶜ)
    let H2 := (joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)
    have : Finite H1.ConnectedComponent := Finite.of_surjective H1.connectedComponentMk Quot.exists_rep
    have : Finite H2.ConnectedComponent := Finite.of_surjective H2.connectedComponentMk Quot.exists_rep
    let _ : Fintype H1.ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype H2.ConnectedComponent := Fintype.ofFinite _
    have hsr₂_H1 : (some r₂ : Option α) ∉ C_P.toFinset := by
      simp [C_P, hr₂_notP]
    have hsxj_H2 : (some xj : Option α) ∉ C'.toFinset := by
      simp only [C', List.mem_toFinset, List.mem_cons, List.mem_map, reduceCtorEq, Option.some.injEq, false_or, not_exists, not_and]
      intro a ha hax
      subst hax
      rcases List.mem_append.mp ha with hA | hB
      · exact hnd1.2.2 xj hA xj List.mem_cons_self rfl
      · rcases List.mem_cons.mp hB with h1 | hB'
        · exact hr₂_notP (h1 ▸ (hPsp ▸ List.mem_append_right _ List.mem_cons_self))
        · exact hnd2.1 hB'
    have hmem_H1_to_H2 : ∀ u : Option α, u ∉ C_P.toFinset → u ≠ some r₂ → u ∉ C'.toFinset := by
      intro u hu1 hune hu2
      cases u with
      | none => exact hu1 (by simp [C_P])
      | some a =>
        simp only [C', List.mem_toFinset, List.mem_cons, List.mem_map, reduceCtorEq, Option.some.injEq, false_or] at hu2
        obtain ⟨b, hb, rfl⟩ := hu2
        rcases List.mem_append.mp hb with hA | hB
        · exact hu1 (by simp [C_P, hPsp, hA])
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact hune rfl
          · exact hu1 (by simp [C_P, hPsp, hB'])
    have hmem_H2_to_H1 : ∀ u : Option α, u ∉ C'.toFinset → u ≠ some xj → u ∉ C_P.toFinset := by
      intro u hu2 hune hu1
      cases u with
      | none => exact hu2 (by simp [C'])
      | some a =>
        simp only [C_P, List.mem_toFinset, List.mem_cons, List.mem_map, reduceCtorEq, Option.some.injEq, false_or] at hu1
        obtain ⟨b, hb, rfl⟩ := hu1
        rw [hPsp] at hb
        rcases List.mem_append.mp hb with hA | hB
        · exact hu2 (by simp [C', P', hA])
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact hune rfl
          · exact hu2 (by simp [C', P', hB'])
    have hr₂_isol_H1 : ∀ v : ↥((C_P.toFinset : Set (Option α))ᶜ), ¬ H1.Adj ⟨some r₂, hsr₂_H1⟩ v := by
      intro v hadj
      cases hv : v.1 with
      | none => exact v.2 (by simp [C_P, hv])
      | some b =>
        have hGb : G.Adj r₂ b := (joinK1_adj_some_some G r₂ b).mp (hv ▸ hadj)
        rcases hR₂comp r₂ hr₂_mem b hGb with hbR₂ | hbP₀
        · exact G.loopless.irrefl r₂ ((Finset.mem_singleton.mp (hR₂eq ▸ hbR₂)) ▸ hGb)
        · exact v.2 (by simp [C_P, hv, List.mem_toFinset.mp (hPG_fin.symm ▸ List.mem_toFinset.mpr hbP₀)])
    let f : ↥((C_P.toFinset : Set (Option α))ᶜ) → H2.ConnectedComponent := fun u =>
      if hu : u.1 = some r₂ then H2.connectedComponentMk ⟨some xj, hsxj_H2⟩
      else H2.connectedComponentMk ⟨u.1, hmem_H1_to_H2 u.1 u.2 hu⟩
    have hf_walk : ∀ {u v : ↥((C_P.toFinset : Set (Option α))ᶜ)}, H1.Walk u v → f u = f v := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons a c b hac _ ih =>
        have ha_ne : a.1 ≠ some r₂ := fun h => hr₂_isol_H1 c (by convert hac using 1; exact Subtype.ext h.symm)
        have hc_ne : c.1 ≠ some r₂ := fun h => hr₂_isol_H1 a (by convert hac.symm using 1; exact Subtype.ext h.symm)
        have hstep : f a = f c := by
          simp only [f, ha_ne, hc_ne, ↓reduceDIte]
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hac)
        exact hstep.trans ih
    let ψ : H1.ConnectedComponent → H2.ConnectedComponent :=
      Quot.lift f (fun _ _ ⟨w⟩ => hf_walk w)
    have hψ_surj : Function.Surjective ψ := by
      intro c
      obtain ⟨w, rfl⟩ := Quot.exists_rep c
      by_cases hwx : w.1 = some xj
      · refine ⟨H1.connectedComponentMk ⟨some r₂, hsr₂_H1⟩, ?_⟩
        change f ⟨some r₂, hsr₂_H1⟩ = H2.connectedComponentMk w
        simp only [f, ↓reduceDIte]
        congr 1; exact Subtype.ext hwx.symm
      · refine ⟨H1.connectedComponentMk ⟨w.1, hmem_H2_to_H1 w.1 w.2 hwx⟩, ?_⟩
        have hne : w.1 ≠ some r₂ := fun h => w.2 (by simp [C', P', h])
        change f ⟨w.1, hmem_H2_to_H1 w.1 w.2 hwx⟩ = H2.connectedComponentMk w
        simp only [f, hne, ↓reduceDIte]
    -- `some r₁'` merges with `some xj` in `H2`, giving `ψ(comp r₁') = ψ(comp r₂)` with `comp r₁' ≠ comp r₂`!
    obtain ⟨r₁', hr₁'R₁, hxj_r₁'⟩ := (Finset.mem_filter.mp hxj_X₁).2
    have hr₁'_notP : r₁' ∉ P_G := hR₁disj' r₁' hr₁'R₁
    have hr₁'_ne_r₂ : r₁' ≠ r₂ := fun h => Finset.disjoint_left.mp hR₁₂disj hr₁'R₁ (h ▸ hr₂_mem)
    have hsr₁'_H1 : (some r₁' : Option α) ∉ C_P.toFinset := by simp [C_P, hr₁'_notP]
    let c₁ := H1.connectedComponentMk ⟨some r₁', hsr₁'_H1⟩
    let c₂ := H1.connectedComponentMk ⟨some r₂, hsr₂_H1⟩
    have hc12_ne : c₁ ≠ c₂ := by
      intro heq
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq.symm
      cases w with
      | nil => exact hr₁'_ne_r₂ rfl
      | @cons _ z _ hz _ => exact hr₂_isol_H1 z hz
    have hψ_eq : ψ c₁ = ψ c₂ := by
      have hne : (some r₁' : Option α) ≠ some r₂ := fun h => hr₁'_ne_r₂ (Option.some.inj h)
      change f ⟨some r₁', hsr₁'_H1⟩ = f ⟨some r₂, hsr₂_H1⟩
      simp only [f, hne, ↓reduceDIte]
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ((joinK1_adj_some_some G r₁' xj).mpr hxj_r₁'.symm))
    let g : ↥(Finset.univ.erase c₂) → H2.ConnectedComponent := fun x => ψ x.1
    have hg_surj : Function.Surjective g := by
      intro b
      obtain ⟨a, rfl⟩ := hψ_surj b
      by_cases ha : a = c₂
      · exact ⟨⟨c₁, Finset.mem_erase.mpr ⟨hc12_ne, Finset.mem_univ _⟩⟩, by simp [g, ha, hψ_eq]⟩
      · exact ⟨⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩, rfl⟩
    have hlt : Fintype.card H2.ConnectedComponent < Fintype.card H1.ConnectedComponent := by
      have h1 := Fintype.card_le_of_surjective g hg_surj
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ] at h1
      have hpos : 0 < Fintype.card H1.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c₂⟩
      omega
    have hmin := hCP_min C' hC'_cyc hC'_len
    change Nat.card H1.ConnectedComponent ≤ Nat.card H2.ConnectedComponent at hmin
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmin
    omega

open scoped Classical in
/-- **Section 3 Main Theorem (`c(H - V(C)) = 1` in Subcase B2)**:
In Subcase B2 (`k ≥ 4`), a lex-extremal cycle `C = none :: P₀.map some` cannot have two disjoint
components `R₁, R₂` of `G - V(P₀)` with `|N_G(R₁)| = |N_G(R₂)| = k`. -/
private theorem ak3_c_eq_one_subcaseB2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    (hno_ham : ¬ HasHamiltonianPath G)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R₁ R₂ : Finset α}
    (hR₁ne : R₁.Nonempty) (hR₁conn : (G.induce (R₁ : Set α)).Connected)
    (hR₁disj : ∀ r ∈ R₁, r ∉ P₀) (hR₁comp : ∀ r ∈ R₁, ∀ w, G.Adj r w → w ∈ R₁ ∨ w ∈ P₀)
    (hR₂ne : R₂.Nonempty) (hR₂conn : (G.induce (R₂ : Set α)).Connected)
    (hR₂disj : ∀ r ∈ R₂, r ∉ P₀) (hR₂comp : ∀ r ∈ R₂, ∀ w, G.Adj r w → w ∈ R₂ ∨ w ∈ P₀)
    (hR₁₂disj : Disjoint R₁ R₂)
    (hX₁card : (P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)).card = k)
    (hX₂card : (P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)).card = k) : False := by
  classical
  let X₁ : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R₁, G.Adj x r)
  let X₂ : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R₂, G.Adj x r)
  by_cases hXeq : X₁ = X₂
  · exact ak3_c_eq_one_same_nbhd hk4 hconn hκ_eq hTree hα hno_ham hC hmax hminComp hCeq
      hR₁ne hR₁conn hR₁disj hR₁comp hR₂ne hR₂disj hR₂comp hR₁₂disj hX₁card hXeq
  -- `X₁ ≠ X₂`: double contraction `(R₁, R₂) ↦ (r₁, r₂)` → `TwoCompCore.false`!
  obtain ⟨r₁, hr₁R₁⟩ := hR₁ne
  obtain ⟨r₂, hr₂R₂⟩ := hR₂ne
  have : Nonempty α := ⟨r₁⟩
  have hr12 : r₁ ≠ r₂ := fun h => Finset.disjoint_left.mp hR₁₂disj hr₁R₁ (h ▸ hr₂R₂)
  have hX₁_sub_P₀ : ∀ x ∈ X₁, x ∈ P₀ := fun x hx => List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have hX₂_sub_P₀ : ∀ x ∈ X₂, x ∈ P₀ := fun x hx => List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have hr₁_notX₁ : r₁ ∉ X₁ := fun h => hR₁disj r₁ hr₁R₁ (hX₁_sub_P₀ r₁ h)
  have hr₂_notX₂ : r₂ ∉ X₂ := fun h => hR₂disj r₂ hr₂R₂ (hX₂_sub_P₀ r₂ h)
  have hr₁_notX₂ : r₁ ∉ X₂ := fun h => hR₁disj r₁ hr₁R₁ (hX₂_sub_P₀ r₁ h)
  have hr₂_notX₁ : r₂ ∉ X₁ := fun h => hR₂disj r₂ hr₂R₂ (hX₁_sub_P₀ r₂ h)
  let Vboth : Finset α := insert r₁ (insert r₂ (Finset.univ \ (R₁ ∪ R₂)))
  have hnotR_mem : ∀ u : α, u ∉ R₁ → u ∉ R₂ → u ∈ Vboth := fun u h1 h2 =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [h1, h2]⟩))
  let r₁B : ↥(Vboth : Set α) := ⟨r₁, Finset.mem_insert_self r₁ _⟩
  let r₂B : ↥(Vboth : Set α) := ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_insert_self r₂ _)⟩
  have hne_notR : ∀ u : ↥(Vboth : Set α), u ≠ r₁B → u ≠ r₂B → u.1 ∉ R₁ ∧ u.1 ∉ R₂ := by
    intro u h1 h2
    rcases Finset.mem_insert.mp u.2 with ha | hb
    · exact (h1 (Subtype.ext ha)).elim
    · rcases Finset.mem_insert.mp hb with hc | hd
      · exact (h2 (Subtype.ext hc)).elim
      · have hnot := (Finset.mem_sdiff.mp hd).2
        simp only [Finset.mem_union, not_or] at hnot
        exact hnot
  let Gboth : SimpleGraph ↥(Vboth : Set α) := {
    Adj := fun u v =>
      if u.1 = r₁ then v.1 ∈ X₁
      else if v.1 = r₁ then u.1 ∈ X₁
      else if u.1 = r₂ then v.1 ∈ X₂
      else if v.1 = r₂ then u.1 ∈ X₂
      else G.Adj u.1 v.1
    symm := ⟨fun u v h => by
      by_cases hu1 : u.1 = r₁ <;> by_cases hv1 : v.1 = r₁
      · simp [hu1, hv1, hr₁_notX₁] at h
      · simpa [hu1, hv1] using h
      · simpa [hu1, hv1] using h
      · by_cases hu2 : u.1 = r₂ <;> by_cases hv2 : v.1 = r₂
        · simp [hu2, hv2, hr₂_notX₂, hr12.symm] at h
        · simpa [hu1, hv1, hu2, hv2] using h
        · simpa [hu1, hv1, hu2, hv2] using h
        · simp only [hu1, hv1, hu2, hv2, ↓reduceIte] at h ⊢; exact h.symm⟩
    loopless := ⟨fun u h => by
      by_cases hu1 : u.1 = r₁
      · simp [hu1, hr₁_notX₁] at h
      · by_cases hu2 : u.1 = r₂
        · simp [hu2, hr₂_notX₂, hr12.symm] at h
        · simp [hu1, hu2] at h⟩
  }
  let βB := ↥(Vboth : Set α)
  let X₁B : Finset βB := Finset.univ.filter (fun u => u.1 ∈ X₁)
  let X₂B : Finset βB := Finset.univ.filter (fun u => u.1 ∈ X₂)
  let P₀B : List βB := P₀.attach.map (fun u =>
    ⟨u.1, hnotR_mem u.1 (fun h => hR₁disj u.1 h u.2) (fun h => hR₂disj u.1 h u.2)⟩)
  have hP₀B_map : P₀B.map Subtype.val = P₀ := by
    simp only [P₀B, List.map_map]
    change P₀.attach.map (fun i => id i.1) = P₀
    rw [List.attach_map_val, List.map_id]
  obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong_G⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
  have hX₁B_img : X₁B.image Subtype.val = X₁ := by
    ext u; simp only [Finset.mem_image, X₁B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hu =>
      ⟨⟨u, hnotR_mem u (fun h => hR₁disj u h (hX₁_sub_P₀ u hu)) (fun h => hR₂disj u h (hX₁_sub_P₀ u hu))⟩, hu, rfl⟩⟩
  have hX₂B_img : X₂B.image Subtype.val = X₂ := by
    ext u; simp only [Finset.mem_image, X₂B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hu =>
      ⟨⟨u, hnotR_mem u (fun h => hR₁disj u h (hX₂_sub_P₀ u hu)) (fun h => hR₂disj u h (hX₂_sub_P₀ u hu))⟩, hu, rfl⟩⟩
  have hX₁B_card : X₁B.card = k := by
    dsimp only [X₁] at hX₁B_img
    rw [← hX₁card, ← hX₁B_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hX₂B_card : X₂B.card = k := by
    dsimp only [X₂] at hX₂B_img
    rw [← hX₂card, ← hX₂B_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hX_neB : X₁B ≠ X₂B := fun h => hXeq (by rw [← hX₁B_img, ← hX₂B_img, h])
  have hP₀B_nd : P₀B.Nodup := List.Nodup.of_map Subtype.val (hP₀B_map.symm ▸ hP₀_nd)
  have hP₀B_ch : P₀B.IsChain Gboth.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlt_i : i < P₀B.length := by omega
    have hlt : i + 1 < P₀.length := by simpa [← hP₀B_map] using hi
    have hadj := List.isChain_iff_getElem.mp hP₀_ch i hlt
    have ha_mem : (P₀B[i]'hlt_i).1 ∈ P₀ := hP₀B_map ▸ List.mem_map_of_mem (f := Subtype.val) (List.getElem_mem hlt_i)
    have hb_mem : (P₀B[i + 1]'hi).1 ∈ P₀ := hP₀B_map ▸ List.mem_map_of_mem (f := Subtype.val) (List.getElem_mem hi)
    have h1 : (P₀B[i]'hlt_i).1 ≠ r₁ := fun h => hR₁disj r₁ hr₁R₁ (h ▸ ha_mem)
    have h2 : (P₀B[i + 1]'hi).1 ≠ r₁ := fun h => hR₁disj r₁ hr₁R₁ (h ▸ hb_mem)
    have h3 : (P₀B[i]'hlt_i).1 ≠ r₂ := fun h => hR₂disj r₂ hr₂R₂ (h ▸ ha_mem)
    have h4 : (P₀B[i + 1]'hi).1 ≠ r₂ := fun h => hR₂disj r₂ hr₂R₂ (h ▸ hb_mem)
    show Gboth.Adj (P₀B[i]'hlt_i) (P₀B[i + 1]'hi)
    simp only [Gboth, h1, h2, h3, h4, ↓reduceIte]
    simpa only [← hP₀B_map, List.getElem_map] using hadj
  -- Verify `hα`, `hnoLong`, `hconn_away`, `hno_noniso_sing`, `hno_consec_pair`.
  have hαB : ∀ I : Finset βB, Gboth.IsIndepSet (I : Set βB) → I.card ≤ k + 3 := by
    intro I hIind
    have hindG : G.IsIndepSet ((I.image Subtype.val : Finset α) : Set α) := by
      intro x hx y hy hxy hGxy
      obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hvI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
      have hnot := hIind huI hvI huv
      by_cases hu1 : u.1 = r₁
      · have hv1 : v.1 ≠ r₁ := fun h => hxy (hu1.trans h.symm)
        by_cases hv2 : v.1 = r₂
        · rcases hR₁comp r₁ hr₁R₁ r₂ (hu1 ▸ hv2 ▸ hGxy) with h1 | h2
          · exact Finset.disjoint_left.mp hR₁₂disj h1 hr₂R₂
          · exact hR₂disj r₂ hr₂R₂ h2
        · have hvnotR := hne_notR v (fun h => hv1 (congrArg Subtype.val h)) (fun h => hv2 (congrArg Subtype.val h))
          rcases hR₁comp r₁ hr₁R₁ v.1 (hu1 ▸ hGxy) with hvR₁ | hvP₀
          · exact hvnotR.1 hvR₁
          · refine hnot ?_
            show Gboth.Adj u v; simp only [Gboth, hu1, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvP₀, ⟨r₁, hr₁R₁, (hu1 ▸ hGxy).symm⟩⟩
      · by_cases hv1 : v.1 = r₁
        · by_cases hu2 : u.1 = r₂
          · rcases hR₁comp r₁ hr₁R₁ r₂ ((hv1 ▸ hu2 ▸ hGxy).symm) with h1 | h2
            · exact Finset.disjoint_left.mp hR₁₂disj h1 hr₂R₂
            · exact hR₂disj r₂ hr₂R₂ h2
          · have hunotR := hne_notR u (fun h => hu1 (congrArg Subtype.val h)) (fun h => hu2 (congrArg Subtype.val h))
            rcases hR₁comp r₁ hr₁R₁ u.1 ((hv1 ▸ hGxy).symm) with huR₁ | huP₀
            · exact hunotR.1 huR₁
            · refine hnot ?_
              show Gboth.Adj u v; simp only [Gboth, hu1, hv1, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huP₀, ⟨r₁, hr₁R₁, hv1 ▸ hGxy⟩⟩
        · by_cases hu2 : u.1 = r₂
          · have hv2 : v.1 ≠ r₂ := fun h => hxy (hu2.trans h.symm)
            have hvnotR := hne_notR v (fun h => hv1 (congrArg Subtype.val h)) (fun h => hv2 (congrArg Subtype.val h))
            rcases hR₂comp r₂ hr₂R₂ v.1 (hu2 ▸ hGxy) with hvR₂ | hvP₀
            · exact hvnotR.2 hvR₂
            · refine hnot ?_
              show Gboth.Adj u v; simp only [Gboth, hv1, hu2, hr12.symm, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvP₀, ⟨r₂, hr₂R₂, (hu2 ▸ hGxy).symm⟩⟩
          · by_cases hv2 : v.1 = r₂
            · have hunotR := hne_notR u (fun h => hu1 (congrArg Subtype.val h)) (fun h => hu2 (congrArg Subtype.val h))
              rcases hR₂comp r₂ hr₂R₂ u.1 ((hv2 ▸ hGxy).symm) with huR₂ | huP₀
              · exact hunotR.2 huR₂
              · refine hnot ?_
                show Gboth.Adj u v; simp only [Gboth, hu1, hu2, hv2, hr12.symm, ↓reduceIte]
                exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huP₀, ⟨r₂, hr₂R₂, hv2 ▸ hGxy⟩⟩
            · refine hnot ?_
              show Gboth.Adj u v; simp only [Gboth, hu1, hv1, hu2, hv2, ↓reduceIte]; exact hGxy
    have hle := hα (I.image Subtype.val) hindG
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hle
  have hnoLongB : ∀ Q : List βB, Q.Nodup → Q.IsChain Gboth.Adj → Q.length ≤ P₀B.length := by
    intro Q hQnd hQch
    let L0 := Q.map Subtype.val
    let Pe1 : α → α → Prop := fun a b => (a = r₂ ∧ b ∈ X₂) ∨ (b = r₂ ∧ a ∈ X₂) ∨ (a ≠ r₂ ∧ b ≠ r₂ ∧ G.Adj a b)
    have hL0_ch : L0.IsChain (fun a b => (a = r₁ ∧ b ∈ X₁) ∨ (b = r₁ ∧ a ∈ X₁) ∨ (a ≠ r₁ ∧ b ≠ r₁ ∧ Pe1 a b)) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hlt : i + 1 < Q.length := by simpa [L0] using hi
      have hadj := List.isChain_iff_getElem.mp hQch i hlt
      simp only [L0, List.getElem_map]
      by_cases h1 : (Q[i]'(by omega)).1 = r₁
      · left; exact ⟨h1, by simpa [Gboth, h1] using hadj⟩
      · by_cases h2 : (Q[i + 1]'hlt).1 = r₁
        · right; left; exact ⟨h2, by simpa [Gboth, h1, h2] using hadj⟩
        · right; right; refine ⟨h1, h2, ?_⟩
          by_cases h3 : (Q[i]'(by omega)).1 = r₂
          · left; exact ⟨h3, by simpa [Gboth, h2, h3, hr12.symm] using hadj⟩
          · by_cases h4 : (Q[i + 1]'hlt).1 = r₂
            · right; left; exact ⟨h4, by simpa [Gboth, h1, h3, h4, hr12.symm] using hadj⟩
            · right; right; exact ⟨h3, h4, by simpa [Gboth, h1, h2, h3, h4] using hadj⟩
    have hL0_offR₁ : ∀ u ∈ L0, u ≠ r₁ → u ∉ R₁ := fun u hu hne => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
      by_cases hz2 : z = r₂B
      · subst hz2; exact Finset.disjoint_right.mp hR₁₂disj hr₂R₂
      · exact (hne_notR z (fun h => hne (congrArg Subtype.val h)) hz2).1
    obtain ⟨L1, hL1nd, hL1len, hL1mem, hL1ch⟩ :=
      m_expand_vertex_in_chain hR₁conn (fun x hx => (Finset.mem_filter.mp hx).2) hr₁R₁
        (hQnd.map Subtype.val_injective) hL0_offR₁ hL0_ch
    have hL1_offR₂ : ∀ u ∈ L1, u ≠ r₂ → u ∉ R₂ := fun u hu hne => by
      rcases hL1mem u hu with huR₁ | ⟨huL0, hu_ne1⟩
      · exact Finset.disjoint_left.mp hR₁₂disj huR₁
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp huL0
        exact (hne_notR z (fun h => hu_ne1 (congrArg Subtype.val h)) (fun h => hne (congrArg Subtype.val h))).2
    have hL1_ch2 : L1.IsChain (fun a b => (a = r₂ ∧ b ∈ X₂) ∨ (b = r₂ ∧ a ∈ X₂) ∨ (a ≠ r₂ ∧ b ≠ r₂ ∧ G.Adj a b)) := by
      rw [List.isChain_iff_getElem] at hL1ch ⊢
      intro i hi
      have ha := List.getElem_mem (show i < L1.length by omega)
      have hb := List.getElem_mem hi
      rcases hL1ch i hi with hG | ⟨_, _, hPe1⟩
      · by_cases h1 : L1[i]'(by omega) = r₂
        · left; refine ⟨h1, ?_⟩
          have hb_notR₂ : L1[i + 1]'hi ∉ R₂ := hL1_offR₂ _ hb (fun h => by rw [h1, h] at hG; exact G.loopless.irrefl r₂ hG)
          rcases hR₂comp r₂ hr₂R₂ _ (h1 ▸ hG) with hR | hP
          · exact (hb_notR₂ hR).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP, ⟨r₂, hr₂R₂, (h1 ▸ hG).symm⟩⟩
        · by_cases h2 : L1[i + 1]'hi = r₂
          · right; left; refine ⟨h2, ?_⟩
            have ha_notR₂ : L1[i]'(by omega) ∉ R₂ := hL1_offR₂ _ ha (fun h => by rw [h, h2] at hG; exact G.loopless.irrefl r₂ hG)
            rcases hR₂comp r₂ hr₂R₂ _ (h2 ▸ hG).symm with hR | hP
            · exact (ha_notR₂ hR).elim
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP, ⟨r₂, hr₂R₂, h2 ▸ hG⟩⟩
          · exact Or.inr (Or.inr ⟨h1, h2, hG⟩)
      · exact hPe1
    obtain ⟨L2, hL2nd, hL2len, _, hL2ch⟩ :=
      m_expand_vertex_in_chain hR₂conn (fun x hx => (Finset.mem_filter.mp hx).2) hr₂R₂
        hL1nd hL1_offR₂ hL1_ch2
    have hL2G : L2.IsChain G.Adj := List.IsChain.imp (fun _ _ h => by rcases h with h | ⟨_, _, h⟩ <;> exact h) hL2ch
    have hle := hnoLong_G L2 hL2nd hL2G
    have hP₀B_len : P₀B.length = P₀.length := by simp [← hP₀B_map]
    simp only [List.length_map] at hL1len
    omega
  have hconn_awayB : ∀ S : Finset βB, r₁B ∉ S → r₂B ∉ S → S.card < k →
      (Gboth.induce ((S : Set βB)ᶜ)).Connected := by
    intro S hr₁S hr₂S hScard
    let SG : Finset α := S.image Subtype.val
    have hSG_card : SG.card < vertexConnectivity G := by
      rw [hκ_eq, Finset.card_image_of_injective _ Subtype.val_injective]; exact hScard
    have hGconn := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := SG) hSG_card
    let HB := Gboth.induce ((S : Set βB)ᶜ)
    let HG := G.induce ((SG : Set α)ᶜ)
    have hnotS_of : ∀ (w : α) (h1 : w ∉ R₁) (h2 : w ∉ R₂), w ∉ SG →
        (⟨w, hnotR_mem w h1 h2⟩ : βB) ∉ S := fun w h1 h2 hwSG hwS =>
      hwSG (Finset.mem_image.mpr ⟨⟨w, hnotR_mem w h1 h2⟩, hwS, rfl⟩)
    let Φ : ↥((SG : Set α)ᶜ) → ↥((S : Set βB)ᶜ) := fun z =>
      if h1 : z.1 ∈ R₁ then ⟨r₁B, hr₁S⟩
      else if h2 : z.1 ∈ R₂ then ⟨r₂B, hr₂S⟩
      else ⟨⟨z.1, hnotR_mem z.1 h1 h2⟩, hnotS_of z.1 h1 h2 z.2⟩
    have hΦ_step : ∀ a b : ↥((SG : Set α)ᶜ), HG.Adj a b → HB.Reachable (Φ a) (Φ b) := by
      intro a b hab
      by_cases ha1 : a.1 ∈ R₁ <;> by_cases hb1 : b.1 ∈ R₁
      · simp only [Φ, ha1, hb1, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
      · rcases hR₁comp a.1 ha1 b.1 hab with hbR₁ | hbP₀
        · exact (hb1 hbR₁).elim
        · have hb2 : b.1 ∉ R₂ := fun h => hR₂disj b.1 h hbP₀
          simp only [Φ, ha1, hb1, hb2, ↓reduceDIte]
          exact SimpleGraph.Adj.reachable (by
            show Gboth.Adj r₁B _; simp only [Gboth, r₁B, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbP₀, ⟨a.1, ha1, hab.symm⟩⟩)
      · rcases hR₁comp b.1 hb1 a.1 hab.symm with haR₁ | haP₀
        · exact (ha1 haR₁).elim
        · have ha2 : a.1 ∉ R₂ := fun h => hR₂disj a.1 h haP₀
          simp only [Φ, ha1, ha2, hb1, ↓reduceDIte]
          exact SimpleGraph.Adj.reachable (by
            have har₁ : a.1 ≠ r₁ := fun h => ha1 (h ▸ hr₁R₁)
            show Gboth.Adj ⟨a.1, hnotR_mem a.1 ha1 ha2⟩ r₁B
            simp only [Gboth, r₁B, har₁, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haP₀, ⟨b.1, hb1, hab⟩⟩)
      · by_cases ha2 : a.1 ∈ R₂ <;> by_cases hb2 : b.1 ∈ R₂
        · simp only [Φ, ha1, ha2, hb1, hb2, ↓reduceDIte]; exact SimpleGraph.Reachable.refl _
        · rcases hR₂comp a.1 ha2 b.1 hab with hbR₂ | hbP₀
          · exact (hb2 hbR₂).elim
          · simp only [Φ, ha1, ha2, hb1, hb2, ↓reduceDIte]
            exact SimpleGraph.Adj.reachable (by
              have hbr₁ : b.1 ≠ r₁ := fun h => hb1 (h ▸ hr₁R₁)
              show Gboth.Adj r₂B ⟨b.1, hnotR_mem b.1 hb1 hb2⟩
              simp only [Gboth, r₂B, hr12.symm, hbr₁, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbP₀, ⟨a.1, ha2, hab.symm⟩⟩)
        · rcases hR₂comp b.1 hb2 a.1 hab.symm with haR₂ | haP₀
          · exact (ha2 haR₂).elim
          · simp only [Φ, ha1, ha2, hb1, hb2, ↓reduceDIte]
            exact SimpleGraph.Adj.reachable (by
              have har₁ : a.1 ≠ r₁ := fun h => ha1 (h ▸ hr₁R₁)
              have har₂ : a.1 ≠ r₂ := fun h => ha2 (h ▸ hr₂R₂)
              show Gboth.Adj ⟨a.1, hnotR_mem a.1 ha1 ha2⟩ r₂B
              simp only [Gboth, r₂B, har₁, hr12.symm, har₂, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haP₀, ⟨b.1, hb2, hab⟩⟩)
        · simp only [Φ, ha1, ha2, hb1, hb2, ↓reduceDIte]
          have h1 : a.1 ≠ r₁ := fun h => ha1 (h ▸ hr₁R₁)
          have h2 : b.1 ≠ r₁ := fun h => hb1 (h ▸ hr₁R₁)
          have h3 : a.1 ≠ r₂ := fun h => ha2 (h ▸ hr₂R₂)
          have h4 : b.1 ≠ r₂ := fun h => hb2 (h ▸ hr₂R₂)
          exact SimpleGraph.Adj.reachable (by
            show Gboth.Adj ⟨a.1, hnotR_mem a.1 ha1 ha2⟩ ⟨b.1, hnotR_mem b.1 hb1 hb2⟩
            simp only [Gboth, h1, h2, h3, h4, ↓reduceIte]; exact hab)
    have hΦ_walk : ∀ {a b : ↥((SG : Set α)ᶜ)}, HG.Walk a b → HB.Reachable (Φ a) (Φ b) := by
      intro a b w; induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hac _ ih => exact SimpleGraph.Reachable.trans (hΦ_step a c hac) ih
    have hΦ_id : ∀ u : ↥((S : Set βB)ᶜ), ∃ (huSG : u.1.1 ∉ SG), Φ ⟨u.1.1, huSG⟩ = u := by
      intro u
      have huSG : u.1.1 ∉ SG := by
        intro hm; obtain ⟨z, hzS, hz1⟩ := Finset.mem_image.mp hm
        exact u.2 ((Subtype.ext hz1.symm) ▸ hzS)
      refine ⟨huSG, ?_⟩
      by_cases hu1 : u.1 = r₁B
      · have hmem : u.1.1 ∈ R₁ := by rw [hu1]; exact hr₁R₁
        simp only [Φ, hmem, ↓reduceDIte]; exact Subtype.ext hu1.symm
      · by_cases hu2 : u.1 = r₂B
        · have h1 : u.1.1 ∉ R₁ := by rw [hu2]; exact Finset.disjoint_right.mp hR₁₂disj hr₂R₂
          have h2 : u.1.1 ∈ R₂ := by rw [hu2]; exact hr₂R₂
          simp only [Φ, h1, h2, ↓reduceDIte]; exact Subtype.ext hu2.symm
        · have ⟨h1, h2⟩ := hne_notR u.1 hu1 hu2
          simp only [Φ, h1, h2, ↓reduceDIte]; exact Subtype.ext (Subtype.ext rfl)
    have : Nonempty ↥((S : Set βB)ᶜ) := ⟨⟨r₁B, hr₁S⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨huSG, hΦu⟩ := hΦ_id u
    obtain ⟨hvSG, hΦv⟩ := hΦ_id v
    obtain ⟨w⟩ := hGconn ⟨u.1.1, huSG⟩ ⟨v.1.1, hvSG⟩
    simpa only [hΦu, hΦv] using hΦ_walk w
  -- Helper lifting valid `P'` in `Gboth` to `P_G := P'.map Subtype.val` in `G`.
  have hlift_P : ∀ P' : List βB, P'.Nodup → P'.IsChain Gboth.Adj → P'.toFinset = P₀B.toFinset →
      (P'.map Subtype.val).Nodup ∧ (P'.map Subtype.val).IsChain G.Adj ∧ (P'.map Subtype.val).toFinset = P₀.toFinset := by
    intro P' hnd hch hfin
    have hP'_mem : ∀ u ∈ P', u.1 ∈ P₀ := fun u hu => by
      have hu0 : u ∈ P₀B := List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr hu)
      exact hP₀B_map ▸ List.mem_map_of_mem hu0
    refine ⟨hnd.map Subtype.val_injective, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hlt : i + 1 < P'.length := by simpa using hi
      have hadj := List.isChain_iff_getElem.mp hch i hlt
      have h1 : (P'[i]'(by omega)).1 ≠ r₁ := fun h => hR₁disj r₁ hr₁R₁ (h ▸ hP'_mem _ (List.getElem_mem _))
      have h2 : (P'[i + 1]'hlt).1 ≠ r₁ := fun h => hR₁disj r₁ hr₁R₁ (h ▸ hP'_mem _ (List.getElem_mem _))
      have h3 : (P'[i]'(by omega)).1 ≠ r₂ := fun h => hR₂disj r₂ hr₂R₂ (h ▸ hP'_mem _ (List.getElem_mem _))
      have h4 : (P'[i + 1]'hlt).1 ≠ r₂ := fun h => hR₂disj r₂ hr₂R₂ (h ▸ hP'_mem _ (List.getElem_mem _))
      simpa only [List.getElem_map, Gboth, h1, h2, h3, h4, ↓reduceIte] using hadj
    · rw [← hP₀B_map]; ext z; simp only [List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr ha), h⟩,
             fun ⟨a, ha, h⟩ => ⟨a, List.mem_toFinset.mp (hfin.symm ▸ List.mem_toFinset.mpr ha), h⟩⟩
  have hno_sing_gen : ∀ {Ra Rb : Finset α} {XaB : Finset βB} {raB rbB : βB},
      Ra.Nonempty → (G.induce (Ra : Set α)).Connected →
      (∀ r ∈ Ra, r ∉ P₀) → (∀ r ∈ Ra, ∀ w, G.Adj r w → w ∈ Ra ∨ w ∈ P₀) →
      (∀ r ∈ Rb, r ∉ P₀) → rbB.1 ∉ P₀ →
      (P₀.toFinset.filter (fun x => ∃ r ∈ Ra, G.Adj x r)).card = k →
      (∀ u : βB, u ∈ XaB ↔ u.1 ∈ P₀.toFinset.filter (fun x => ∃ r ∈ Ra, G.Adj x r)) →
      (∀ u : βB, Gboth.Adj raB u ↔ u ∈ XaB) →
      (∀ u : βB, Gboth.Adj rbB u ↔ u.1 ∈ P₀.toFinset.filter (fun x => ∃ r ∈ Rb, G.Adj x r)) →
      (∀ u v : βB, u ≠ raB → v ≠ raB → u ≠ rbB → v ≠ rbB → (Gboth.Adj u v ↔ G.Adj u.1 v.1)) →
      ∀ P', P'.Nodup → P'.IsChain Gboth.Adj → P'.toFinset = P₀B.toFinset →
        ∀ T ∈ splitByX XaB P', T.length = 1 → ∀ u ∈ T, ∀ w, Gboth.Adj u w → w ∈ XaB := by
    intro Ra Rb XaB raB rbB hRane hRaconn hRadisj hRacomp hRbdisj hrb_notP₀ hXacard hXaiff hradj hrbadj hoff
      P' hnd hch hfin T hT hT1 u huT w huw
    by_contra hw_notX
    obtain ⟨hPG_nd, hPG_ch, hPG_fin⟩ := hlift_P P' hnd hch hfin
    let P_G := P'.map Subtype.val
    let Xa := P₀.toFinset.filter (fun x => ∃ r ∈ Ra, G.Adj x r)
    have hXa_eq : P_G.toFinset.filter (fun x => ∃ r ∈ Ra, G.Adj x r) = Xa := by rw [hPG_fin]
    have hu_in_P' : u ∈ P' := interleave_splitByX XaB P' ▸
      (mem_interleave (splitByX_length XaB P') u).mpr (Or.inl ⟨T, hT, huT⟩)
    have hu_in_P₀ : u.1 ∈ P₀ := List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hu_in_P'))
    have hu_ne_ra : u ≠ raB := fun h => hw_notX ((hradj w).mp (h ▸ huw))
    have hw_ne_ra : w ≠ raB := fun h =>
      splitByX_disjoint_X XaB P' T hT u huT ((hradj u).mp (h ▸ huw.symm))
    have hu_ne_rb : u ≠ rbB := fun h => hrb_notP₀ (h ▸ hu_in_P₀)
    obtain ⟨w_G, huw_G, hwG_notXa⟩ : ∃ w_G : α, G.Adj u.1 w_G ∧ w_G ∉ Xa := by
      by_cases hw_rb : w = rbB
      · have huXb := (hrbadj u).mp (hw_rb ▸ huw.symm)
        obtain ⟨r, hrRb, hur⟩ := (Finset.mem_filter.mp huXb).2
        exact ⟨r, hur, fun h => hRbdisj r hrRb (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)⟩
      · exact ⟨w.1, (hoff u w hu_ne_ra hw_ne_ra hu_ne_rb hw_rb).mp huw, fun h => hw_notX ((hXaiff w).mpr h)⟩
    obtain ⟨hCP_cyc, _, _, hCP_max, hCP_min⟩ :=
      m_cycle_of_same_toFinset hC hmax hminComp hCeq hPG_nd hPG_ch hPG_fin
    have hsp := m_splitByX_map Subtype.val XaB Xa hXaiff P'
    exact alpha_le_kappa_add_three_subcaseB1 hk4 hconn hκ_eq hTree hα hno_ham hCP_cyc hCP_max hCP_min
      rfl hRane hRaconn
      (fun r hr h => hRadisj r hr (List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr h)))
      (fun r hr z hrz => (hRacomp r hr z hrz).imp_right fun hz =>
        List.mem_toFinset.mp (hPG_fin.symm ▸ List.mem_toFinset.mpr hz))
      (by rw [hXa_eq]; exact hXacard)
      ⟨T.map Subtype.val, by rw [hXa_eq, hsp]; exact List.mem_map_of_mem hT, by simp [hT1],
       u.1, List.mem_map_of_mem huT, w_G, huw_G, by rw [hXa_eq]; exact hwG_notXa⟩
  have hr₁B_adj : ∀ u : βB, Gboth.Adj r₁B u ↔ u ∈ X₁B := fun u => by
    change (if r₁ = r₁ then u.1 ∈ X₁ else _) ↔ u ∈ X₁B
    simp [X₁B]
  have hr₂B_adj : ∀ u : βB, Gboth.Adj r₂B u ↔ u ∈ X₂B := fun u => by
    change (if r₂ = r₁ then _ else if u.1 = r₁ then _ else if r₂ = r₂ then u.1 ∈ X₂ else _) ↔ u ∈ X₂B
    by_cases hu1 : u.1 = r₁
    · simp [r₂B, hr12.symm, hu1, hr₁_notX₂, hr₂_notX₁, X₂B]
    · simp [hr12.symm, hu1, X₂B]
  have hoffB : ∀ u v : βB, u ≠ r₁B → v ≠ r₁B → u ≠ r₂B → v ≠ r₂B →
      (Gboth.Adj u v ↔ G.Adj u.1 v.1) := fun u v h1 h2 h3 h4 => by
    have h1' : u.1 ≠ r₁ := fun h => h1 (Subtype.ext h)
    have h2' : v.1 ≠ r₁ := fun h => h2 (Subtype.ext h)
    have h3' : u.1 ≠ r₂ := fun h => h3 (Subtype.ext h)
    have h4' : v.1 ≠ r₂ := fun h => h4 (Subtype.ext h)
    change (if u.1 = r₁ then _ else if v.1 = r₁ then _ else if u.1 = r₂ then _ else if v.1 = r₂ then _ else G.Adj u.1 v.1) ↔ _
    simp [h1', h2', h3', h4']
  have hX₁B_iff : ∀ u : βB, u ∈ X₁B ↔ u.1 ∈ X₁ := fun u => by simp [X₁B]
  have hX₂B_iff : ∀ u : βB, u ∈ X₂B ↔ u.1 ∈ X₂ := fun u => by simp [X₂B]
  let TC : TwoCompCore βB := {
    G := Gboth
    k := k
    hk4 := hk4
    r₁ := r₁B
    r₂ := r₂B
    hr_ne := fun h => hr12 (congrArg Subtype.val h)
    X₁ := X₁B
    X₂ := X₂B
    hX_ne := hX_neB
    P₀ := P₀B
    hX₁card := hX₁B_card
    hX₂card := hX₂B_card
    hr₁X₁ := by simp [X₁B, r₁B, hr₁_notX₁]
    hr₂X₂ := by simp [X₂B, r₂B, hr₂_notX₂]
    hr₁_adj := hr₁B_adj
    hr₂_adj := hr₂B_adj
    hr₁_notP₀ := fun h => hR₁disj r₁ hr₁R₁ (hP₀B_map ▸ List.mem_map_of_mem (f := Subtype.val) h)
    hr₂_notP₀ := fun h => hR₂disj r₂ hr₂R₂ (hP₀B_map ▸ List.mem_map_of_mem (f := Subtype.val) h)
    hP₀_nd := hP₀B_nd
    hP₀_ch := hP₀B_ch
    hP₀_len2 := by have := congrArg List.length hP₀B_map; simp at this; omega
    hX₁sub := fun u hu => by
      have huP : u.1 ∈ P₀ := hX₁_sub_P₀ u.1 (Finset.mem_filter.mp hu).2
      rw [← hP₀B_map, List.mem_map] at huP
      obtain ⟨v, hv, hvu⟩ := huP
      exact List.mem_toFinset.mpr ((Subtype.ext hvu) ▸ hv)
    hX₂sub := fun u hu => by
      have huP : u.1 ∈ P₀ := hX₂_sub_P₀ u.1 (Finset.mem_filter.mp hu).2
      rw [← hP₀B_map, List.mem_map] at huP
      obtain ⟨v, hv, hvu⟩ := huP
      exact List.mem_toFinset.mpr ((Subtype.ext hvu) ▸ hv)
    hα := hαB
    hnoLong := hnoLongB
    hconn_away := hconn_awayB
    hno_noniso_sing₁ := hno_sing_gen ⟨r₁, hr₁R₁⟩ hR₁conn hR₁disj hR₁comp hR₂disj (hR₂disj r₂ hr₂R₂)
      hX₁card hX₁B_iff hr₁B_adj (fun u => (hr₂B_adj u).trans (hX₂B_iff u)) hoffB
    hno_noniso_sing₂ := hno_sing_gen ⟨r₂, hr₂R₂⟩ hR₂conn hR₂disj hR₂comp hR₁disj (hR₁disj r₁ hr₁R₁)
      hX₂card hX₂B_iff hr₂B_adj (fun u => (hr₁B_adj u).trans (hX₁B_iff u))
      (fun u v h1 h2 h3 h4 => hoffB u v h3 h4 h1 h2)
    hno_consec_pair₁₂ := fun P' hnd hch hfin j hj ⟨hne1, hne2, hbj, haj1⟩ => by
      obtain ⟨hPG_nd, hPG_ch, hPG_fin⟩ := hlift_P P' hnd hch hfin
      have hsp := m_splitByX_map Subtype.val X₁B X₁ hX₁B_iff P'
      have hj' : j + 1 < (splitByX X₁ (P'.map Subtype.val)).length := by rw [hsp, List.length_map]; exact hj
      have hne1' : (splitByX X₁ (P'.map Subtype.val))[j]'(by omega) ≠ [] := by
        simp only [hsp, List.getElem_map]; exact fun h => hne1 (List.map_eq_nil_iff.mp h)
      have hne2' : (splitByX X₁ (P'.map Subtype.val))[j + 1]'hj' ≠ [] := by
        simp only [hsp, List.getElem_map]; exact fun h => hne2 (List.map_eq_nil_iff.mp h)
      refine ak3_two_comp_no_consec_pair hκ_eq hC hmax hminComp hCeq hPG_nd hPG_ch hPG_fin
        hR₁conn hR₁disj ⟨r₂, hr₂R₂⟩ hR₂conn hR₂disj hR₂comp hR₁₂disj hX₂card hj' hne1' hne2' ?_ ?_
      · have heq : ((splitByX X₁ (P'.map Subtype.val))[j]'(by omega)).getLast hne1' =
            (((splitByX X₁B P')[j]'(by omega)).getLast hne1).1 := by
          simp only [hsp, List.getElem_map, List.getLast_map]
        rw [heq]; exact (hX₂B_iff _).mp hbj
      · have heq : ((splitByX X₁ (P'.map Subtype.val))[j + 1]'hj').head hne2' =
            (((splitByX X₁B P')[j + 1]'hj).head hne2).1 := by
          simp only [hsp, List.getElem_map, List.head_map]
        rw [heq]; exact (hX₂B_iff _).mp haj1
    hno_consec_pair₂₁ := fun P' hnd hch hfin j hj ⟨hne1, hne2, hbj, haj1⟩ => by
      obtain ⟨hPG_nd, hPG_ch, hPG_fin⟩ := hlift_P P' hnd hch hfin
      have hsp := m_splitByX_map Subtype.val X₂B X₂ hX₂B_iff P'
      have hj' : j + 1 < (splitByX X₂ (P'.map Subtype.val)).length := by rw [hsp, List.length_map]; exact hj
      have hne1' : (splitByX X₂ (P'.map Subtype.val))[j]'(by omega) ≠ [] := by
        simp only [hsp, List.getElem_map]; exact fun h => hne1 (List.map_eq_nil_iff.mp h)
      have hne2' : (splitByX X₂ (P'.map Subtype.val))[j + 1]'hj' ≠ [] := by
        simp only [hsp, List.getElem_map]; exact fun h => hne2 (List.map_eq_nil_iff.mp h)
      refine ak3_two_comp_no_consec_pair hκ_eq hC hmax hminComp hCeq hPG_nd hPG_ch hPG_fin
        hR₂conn hR₂disj ⟨r₁, hr₁R₁⟩ hR₁conn hR₁disj hR₁comp hR₁₂disj.symm hX₁card hj' hne1' hne2' ?_ ?_
      · have heq : ((splitByX X₂ (P'.map Subtype.val))[j]'(by omega)).getLast hne1' =
            (((splitByX X₂B P')[j]'(by omega)).getLast hne1).1 := by
          simp only [hsp, List.getElem_map, List.getLast_map]
        rw [heq]; exact (hX₁B_iff _).mp hbj
      · have heq : ((splitByX X₂ (P'.map Subtype.val))[j + 1]'hj').head hne2' =
            (((splitByX X₂B P')[j + 1]'hj).head hne2).1 := by
          simp only [hsp, List.getElem_map, List.head_map]
        rw [heq]; exact (hX₁B_iff _).mp haj1
  }
  exact TC.false

/-! ### Section 4: Subcase B2 Closure (`hs_ge4`, `B2Setup`) & Three Headline Theorems -/

/-- Alternating zipper of `A` (length `n + 1`) and `B` (length `n`): `[a₀, b₀, a₁, b₁, ..., aₙ]`. -/
private def m_altZip {γ : Type*} : List γ → List γ → List γ
  | [a], [] => [a]
  | a :: at_, b :: bt => a :: b :: m_altZip at_ bt
  | as, _ => as

private lemma m_altZip_len {γ : Type*} : ∀ (A B : List γ),
    A.length = B.length + 1 → (m_altZip A B).length = A.length + B.length
  | [], _, h => by simp at h
  | [_], [], _ => rfl
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h
  | a :: a' :: at_, b :: bt, h => by
    simp only [m_altZip, List.length_cons] at h ⊢
    have ih := m_altZip_len (a' :: at_) bt (by simp; omega)
    simp only [List.length_cons] at ih; omega

private lemma m_altZip_ne_nil {γ : Type*} {A B : List γ} (h : A.length = B.length + 1) :
    m_altZip A B ≠ [] :=
  List.ne_nil_of_length_pos (by rw [m_altZip_len A B h]; omega)

private lemma m_altZip_head {γ : Type*} : ∀ (A B : List γ) (h : A.length = B.length + 1),
    (m_altZip A B).head (m_altZip_ne_nil h) = A.head (List.ne_nil_of_length_pos (by omega))
  | [], _, h => by simp at h
  | [_], [], _ => rfl
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h
  | a :: a' :: at_, b :: bt, _ => rfl

private lemma m_altZip_getLast {γ : Type*} : ∀ (A B : List γ) (h : A.length = B.length + 1),
    (m_altZip A B).getLast (m_altZip_ne_nil h) = A.getLast (List.ne_nil_of_length_pos (by omega))
  | [], _, h => by simp at h
  | [_], [], _ => rfl
  | _ :: _ :: _, [], h => by simp at h
  | [_], _ :: _, h => by simp at h
  | a :: a' :: at_, b :: bt, h => by
    have h' : (a' :: at_).length = bt.length + 1 := by simp only [List.length_cons] at h ⊢; omega
    have hne := m_altZip_ne_nil h'
    change (a :: b :: m_altZip (a' :: at_) bt).getLast _ = (a :: a' :: at_).getLast _
    rw [List.getLast_cons (List.cons_ne_nil b _), List.getLast_cons hne,
      List.getLast_cons (List.cons_ne_nil a' at_)]
    exact m_altZip_getLast (a' :: at_) bt h'

private lemma m_altZip_mem {γ : Type*} : ∀ (A B : List γ),
    A.length = B.length + 1 → ∀ u, u ∈ m_altZip A B ↔ u ∈ A ∨ u ∈ B
  | [], _, h, _ => by simp at h
  | [a], [], _, u => by simp [m_altZip]
  | _ :: _ :: _, [], h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | a :: a' :: at_, b :: bt, h, u => by
    have h' : (a' :: at_).length = bt.length + 1 := by simp only [List.length_cons] at h ⊢; omega
    simp only [m_altZip, List.mem_cons, m_altZip_mem (a' :: at_) bt h' u]
    tauto

private lemma m_altZip_nodup {γ : Type*} : ∀ (A B : List γ),
    A.length = B.length + 1 → A.Nodup → B.Nodup → (∀ a ∈ A, a ∉ B) → (m_altZip A B).Nodup
  | [], _, h, _, _, _ => by simp at h
  | [a], [], _, _, _, _ => List.nodup_singleton a
  | _ :: _ :: _, [], h, _, _, _ => by simp at h
  | [_], _ :: _, h, _, _, _ => by simp at h
  | a :: a' :: at_, b :: bt, h, hAnd, hBnd, hdisj => by
    have h' : (a' :: at_).length = bt.length + 1 := by simp only [List.length_cons] at h ⊢; omega
    have ⟨ha_not, hat_nd⟩ := List.nodup_cons.mp hAnd
    have ⟨hb_not, hbt_nd⟩ := List.nodup_cons.mp hBnd
    have hrec := m_altZip_nodup (a' :: at_) bt h' hat_nd hbt_nd
      (fun x hx hxbt => hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hxbt))
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrec⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with hab | hm'
      · exact hdisj a List.mem_cons_self (hab ▸ List.mem_cons_self)
      · rcases (m_altZip_mem (a' :: at_) bt h' a).mp hm' with h1 | h2
        · exact ha_not h1
        · exact hdisj a List.mem_cons_self (List.mem_cons_of_mem b h2)
    · intro hm
      rcases (m_altZip_mem (a' :: at_) bt h' b).mp hm with h1 | h2
      · exact hdisj b (List.mem_cons_of_mem a h1) List.mem_cons_self
      · exact hb_not h2

private lemma m_altZip_chain {γ : Type*} {G : SimpleGraph γ} : ∀ (A B : List γ),
    A.length = B.length + 1 → (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) → (m_altZip A B).IsChain G.Adj
  | [], _, h, _ => by simp at h
  | [a], [], _, _ => List.isChain_singleton a
  | _ :: _ :: _, [], h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | a :: a' :: at_, b :: bt, h, hadj => by
    have h' : (a' :: at_).length = bt.length + 1 := by simp only [List.length_cons] at h ⊢; omega
    have hrec := m_altZip_chain (a' :: at_) bt h' (fun x hx y hy =>
      hadj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem b hy))
    have hne := m_altZip_ne_nil h'
    have hhead : (m_altZip (a' :: at_) bt).head hne = a' := m_altZip_head (a' :: at_) bt h'
    have h1 : G.Adj a b := hadj a List.mem_cons_self b List.mem_cons_self
    have h2 : G.Adj b ((m_altZip (a' :: at_) bt).head hne) := by
      rw [hhead]; exact (hadj a' (List.mem_cons_of_mem a List.mem_cons_self) b List.mem_cons_self).symm
    exact List.isChain_cons_cons.mpr ⟨h1, ak3_isChain_cons_of_head hne h2 hrec⟩

/-- Segment tails of `splitByX Xstar Pstar` are pairwise non-adjacent in `Gstar`
whenever `r₀S` is adjacent to all of `Xstar` and no `Gstar`-path is longer than `Pstar`. -/
private lemma ak3_tails_nonadj_star {β : Type*} [Fintype β] [DecidableEq β]
    {G : SimpleGraph β} {r₀ : β} {X : Finset β} {P : List β} {k : ℕ}
    (hXcard : X.card = k) (hr₀_adj : ∀ u, G.Adj r₀ u ↔ u ∈ X)
    (hPnd : P.Nodup) (hPch : P.IsChain G.Adj) (hr₀_notP : r₀ ∉ P)
    (hXsub : X ⊆ P.toFinset)
    (hnoLong : ∀ Q : List β, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length)
    (hTs_ne : ∀ T ∈ splitByX X P, T ≠ [])
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) :
    have hlen : (splitByX X P).length = k + 1 := by
      have h1 : (P.filter (fun u => decide (u ∈ X))).Nodup := hPnd.filter _
      have h2 : (P.filter (fun u => decide (u ∈ X))).toFinset = X := by
        ext u; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hu => List.mem_toFinset.mp (hXsub hu)
      have h3 : (P.filter (fun u => decide (u ∈ X))).length = k := by
        rw [← List.toFinset_card_of_nodup h1, h2, hXcard]
      rw [splitByX_length, h3]
    ¬ G.Adj (((splitByX X P)[i]'(by omega)).getLast (hTs_ne _ (List.getElem_mem _)))
            (((splitByX X P)[j]'(by omega)).getLast (hTs_ne _ (List.getElem_mem _))) := by
  intro hlen hadj
  let Ts := splitByX X P
  let xs := P.filter (fun u => decide (u ∈ X))
  have hlen' : Ts.length = xs.length + 1 := splitByX_length X P
  have hxs_len : xs.length = k := by change Ts.length = k + 1 at hlen; omega
  have hxs_mem : ∀ u ∈ xs, u ∈ X := fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
  by_cases hjlt : j < k
  · obtain ⟨L, M, R, hLne, hMne, hRne, hsp, _, hLl, _, hMl, _, _, _, _, _⟩ :=
      ak3_split_two hlen' hTs_ne hij (by omega : j < xs.length)
    have hPsp : P = L ++ xs[i]'(by omega) :: (M ++ xs[j]'(by omega) :: R) :=
      (interleave_splitByX X P).symm.trans hsp
    have hnd1 := List.nodup_append.mp (hPsp ▸ hPnd)
    have hnd2 := List.nodup_cons.mp hnd1.2.1
    have hnd3 := List.nodup_append.mp hnd2.2
    have hnd4 := List.nodup_cons.mp hnd3.2.1
    have hch1 := hPsp ▸ hPch
    have hLch : L.IsChain G.Adj := isChain_of_append_l_bj hch1
    have hMRne : M ++ xs[j]'(by omega) :: R ≠ [] := List.append_ne_nil_of_left_ne_nil hMne _
    have ⟨hxi_MR, hMRch⟩ := isChain_cons_head_tail hMRne (isChain_of_append_r_bj hch1)
    have hxi_M : G.Adj (xs[i]'(by omega)) (M.head hMne) := by rwa [List.head_append_of_ne_nil hMne] at hxi_MR
    have hMch : M.IsChain G.Adj := isChain_of_append_l_bj hMRch
    have ⟨hxj_R, hRch⟩ := isChain_cons_head_tail hRne (isChain_of_append_r_bj hMRch)
    have hLM_adj : G.Adj (L.getLast hLne) (M.getLast hMne) := by rw [hLl, hMl]; exact hadj
    let Q := L ++ M.reverse ++ [xs[i]'(by omega), r₀, xs[j]'(by omega)] ++ R
    have hQperm : Q.Perm (r₀ :: P) := by
      rw [hPsp, List.perm_iff_count]; intro v
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
    have hQnd : Q.Nodup := (List.Perm.nodup_iff hQperm).mpr (List.nodup_cons.mpr ⟨hr₀_notP, hPnd⟩)
    have hQch : Q.IsChain G.Adj := by
      have h1 : (L ++ M.reverse).IsChain G.Adj :=
        m_chain_app hLch (isChain_reverse_of hMch) hLne (List.reverse_ne_nil_iff.mpr hMne)
          (by rw [List.head_reverse]; exact hLM_adj)
      have hmid : ([xs[i]'(by omega), r₀, xs[j]'(by omega)] : List β).IsChain G.Adj :=
        List.isChain_cons_cons.mpr ⟨((hr₀_adj _).mpr (hxs_mem _ (List.getElem_mem _))).symm,
          List.isChain_cons_cons.mpr ⟨(hr₀_adj _).mpr (hxs_mem _ (List.getElem_mem _)), List.isChain_singleton _⟩⟩
      have h2 : (L ++ M.reverse ++ [xs[i]'(by omega), r₀, xs[j]'(by omega)]).IsChain G.Adj :=
        m_chain_app h1 hmid (List.append_ne_nil_of_right_ne_nil L (List.reverse_ne_nil_iff.mpr hMne))
          (List.cons_ne_nil _ _)
          (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hMne), List.getLast_reverse, List.head_cons]; exact hxi_M.symm)
      exact m_chain_app h2 hRch
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hRne
        (by simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; exact hxj_R)
    have hle := hnoLong Q hQnd hQch
    rw [hQperm.length_eq, List.length_cons] at hle; omega
  · have hjeq : j = k := by omega
    subst hjeq
    obtain ⟨hLne, hRne, hsp, _, hLl, _, hRl, _, _⟩ := ak3_split_one hlen' hTs_ne (by omega : i < xs.length)
    let L := interleave (Ts.take (i + 1)) (xs.take i)
    let R := interleave (Ts.drop (i + 1)) (xs.drop (i + 1))
    have hPsp : P = L ++ xs[i]'(by omega) :: R := (interleave_splitByX X P).symm.trans hsp
    have hLch : L.IsChain G.Adj := isChain_of_append_l_bj (hPsp ▸ hPch)
    have ⟨hxi_R, hRch⟩ := isChain_cons_head_tail hRne (isChain_of_append_r_bj (hPsp ▸ hPch))
    have hLR_adj : G.Adj (L.getLast hLne) (R.getLast hRne) := by
      rw [hLl, hRl]; convert hadj using 2; simp [Ts, hxs_len]
    let Q := L ++ R.reverse ++ [xs[i]'(by omega), r₀]
    have hQperm : Q.Perm (r₀ :: P) := by
      rw [hPsp, List.perm_iff_count]; intro v
      simp only [Q, List.count_append, List.count_cons, List.count_reverse, List.count_nil]; omega
    have hQnd : Q.Nodup := (List.Perm.nodup_iff hQperm).mpr (List.nodup_cons.mpr ⟨hr₀_notP, hPnd⟩)
    have hQch : Q.IsChain G.Adj := by
      have h1 : (L ++ R.reverse).IsChain G.Adj :=
        m_chain_app hLch (isChain_reverse_of hRch) hLne (List.reverse_ne_nil_iff.mpr hRne)
          (by rw [List.head_reverse]; exact hLR_adj)
      have h2 : ([xs[i]'(by omega), r₀] : List β).IsChain G.Adj :=
        List.isChain_cons_cons.mpr ⟨((hr₀_adj _).mpr (hxs_mem _ (List.getElem_mem _))).symm, List.isChain_singleton _⟩
      exact m_chain_app h1 h2 (List.append_ne_nil_of_right_ne_nil L (List.reverse_ne_nil_iff.mpr hRne))
        (List.cons_ne_nil _ _)
        (by rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hRne), List.getLast_reverse, List.head_cons]; exact hxi_R.symm)
    have hle := hnoLong Q hQnd hQch
    rw [hQperm.length_eq, List.length_cons] at hle; omega

/-- **Section 4.1a (Hamiltonian Stitch for Subcase B2 `s = 3`)**: Given a partition
`V(G) = U_G ⊔ X_G ⊔ Y_G` with `|X_G| = k ≥ 4`, `|Y_G| = k - 1`, `G[U_G]` connected,
`Y_G` independent with `N_G(y) = X_G` for every `y ∈ Y_G`, and `tree(G) - 2 ≤ κ(G) = k`,
`ak3_b_le_two_path_cover` + `m_altZip` constructs a Hamiltonian path of `G`! -/
private lemma ak3_ham_of_s3_partition {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {X_G Y_G U_G : Finset α}
    (hXG_card : X_G.card = k) (hY_G_card : Y_G.card = k - 1)
    (hdisj_UX : Disjoint U_G X_G) (hdisj_UY : Disjoint U_G Y_G) (hdisj_YX : Disjoint Y_G X_G)
    (hpart_G : U_G.card + X_G.card + Y_G.card = Fintype.card α)
    (hY_G_ind : G.IsIndepSet (Y_G : Set α))
    (hY_G_adj_X : ∀ y ∈ Y_G, ∀ x ∈ X_G, G.Adj y x)
    (hY_G_nbhd : ∀ y ∈ Y_G, ∀ z, G.Adj y z → z ∈ X_G)
    (hUG_ne : U_G.Nonempty) (hUG_conn : (G.induce (U_G : Set α)).Connected)
    (hUG_nbhd : ∀ d ∈ U_G, ∀ w, G.Adj d w → w ∈ U_G ∨ w ∈ X_G)
    {r₀ : α} (hr₀_YG : r₀ ∈ Y_G) : HasHamiltonianPath G := by
  classical
  have : Nonempty α := ⟨r₀⟩
  have hsep_ge_k : ∀ A S : Finset α, A ⊆ U_G → A.Nonempty → S ⊆ U_G ∪ X_G → Disjoint A S →
      (∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ S) → k ≤ S.card := by
    intro A S hAU hAne hSUX hdisjAS hAclosed
    by_contra hlt
    have hcs := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := S) (by omega)
    have hr₀_notA : r₀ ∉ A := fun h => Finset.disjoint_left.mp hdisj_UY (hAU h) hr₀_YG
    have hr₀_notS : r₀ ∉ S := fun h => by
      rcases Finset.mem_union.mp (hSUX h) with hU | hX
      · exact Finset.disjoint_left.mp hdisj_UY hU hr₀_YG
      · exact Finset.disjoint_left.mp hdisj_YX hr₀_YG hX
    obtain ⟨a, haA⟩ := hAne
    have ha_notS : a ∉ S := Finset.disjoint_left.mp hdisjAS haA
    obtain ⟨w⟩ := hcs ⟨a, ha_notS⟩ ⟨r₀, hr₀_notS⟩
    have hstay : ∀ {p q : ↥((S : Set α)ᶜ)} (walk : (G.induce ((S : Set α)ᶜ)).Walk p q),
        p.1 ∈ A → q.1 ∈ A := by
      intro p q walk
      induction walk with
      | nil => exact id
      | @cons p c q hpc _ ih =>
        intro hpA
        exact ih ((hAclosed p.1 hpA c.1 hpc).resolve_right c.2)
    exact hr₀_notA (hstay w haA)
  have hsee_U : ∀ x ∈ X_G, ∃ d ∈ U_G, G.Adj x d := by
    intro x hxX
    by_contra hno; push Not at hno
    have hle := hsep_ge_k U_G (X_G.erase x) Finset.Subset.rfl hUG_ne
      (Finset.Subset.trans (Finset.erase_subset x X_G) Finset.subset_union_right)
      (Finset.disjoint_of_subset_right (Finset.erase_subset x X_G) hdisj_UX)
      (fun d hd w hdw => (hUG_nbhd d hd w hdw).imp_right fun hwX =>
        Finset.mem_erase.mpr ⟨fun h => hno d hd (h ▸ hdw.symm), hwX⟩)
    rw [Finset.card_erase_of_mem hxX, hXG_card] at hle; omega
  have hb2 : ∀ x ∈ X_G, ∀ T : Finset α, T ⊆ U_G →
      (G.induce ((insert x T : Finset α) : Set α)).IsTree → T.card ≤ 2 := by
    intro x hxX T hTU hTtree
    have hx_notT : x ∉ T := fun h => Finset.disjoint_left.mp hdisj_UX (hTU h) hxX
    have hdisj_YT : Disjoint Y_G (insert x T) := Finset.disjoint_left.mpr fun y hy h => by
      rcases Finset.mem_insert.mp h with rfl | ht
      · exact Finset.disjoint_left.mp hdisj_YX hy hxX
      · exact Finset.disjoint_left.mp hdisj_UY (hTU ht) hy
    have hle := ak3_tree_attach_leaves hTtree hx_notT hdisj_YT hY_G_ind
      (fun l hl => (hY_G_adj_X l hl x hxX).symm)
      (fun l hl t ht hlt => Finset.disjoint_left.mp hdisj_UX (hTU ht) (hY_G_nbhd l hl t hlt))
    rw [hY_G_card] at hle; omega
  rcases ak3_b_le_two_path_cover hk4 hUG_ne hUG_conn hXG_card hdisj_UX hUG_nbhd hsep_ge_k hsee_U hb2 with
    ⟨Q, hQne, x₁, hx₁X, hQnd, hQch, hQmem, hx₁Q⟩ |
    ⟨Q₁, Q₂, hQ1ne, hQ2ne, x₁, x₂, hx₁X, hx₂X, hx12, hQ1nd, hQ2nd, hQ1ch, hQ2ch, hQ12disj, hQ12mem, hx₁Q1, hx₂Q2⟩
  · -- 1-path cover of `U_G` + `altZip(x₁ :: (X_G \ {x₁}), Y_G)` = Hamiltonian path!
    let AX : List α := x₁ :: (X_G.erase x₁).toList
    let BY : List α := Y_G.toList
    have hAX_len : AX.length = k := by
      simp only [AX, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hx₁X, hXG_card]; omega
    have hBY_len : BY.length = k - 1 := by simp [BY, Finset.length_toList, hY_G_card]
    have hAB_len : AX.length = BY.length + 1 := by omega
    have hAX_nd : AX.Nodup := List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
    have hAX_mem : ∀ u, u ∈ AX ↔ u ∈ X_G := fun u => by
      simp only [AX, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
      exact ⟨fun h => by rcases h with rfl | ⟨_, h⟩ <;> assumption,
             fun h => by by_cases h1 : u = x₁; exact Or.inl h1; exact Or.inr ⟨h1, h⟩⟩
    let Z := m_altZip AX BY
    have hZne : Z ≠ [] := m_altZip_ne_nil hAB_len
    have hZnd : Z.Nodup := m_altZip_nodup AX BY hAB_len hAX_nd (Finset.nodup_toList _)
      (fun a ha hb => Finset.disjoint_left.mp hdisj_YX (Finset.mem_toList.mp hb) ((hAX_mem a).mp ha))
    have hZch : Z.IsChain G.Adj := m_altZip_chain AX BY hAB_len
      (fun a ha b hb => (hY_G_adj_X b (Finset.mem_toList.mp hb) a ((hAX_mem a).mp ha)).symm)
    have hZhead : Z.head hZne = x₁ := m_altZip_head AX BY hAB_len
    let H := Q.reverse ++ Z
    have hHnd : H.Nodup := List.nodup_append.mpr ⟨List.nodup_reverse.mpr hQnd, hZnd, fun u huQ v hvZ h => by
      subst h
      have huU : u ∈ U_G := (hQmem u).mp (List.mem_reverse.mp huQ)
      rcases (m_altZip_mem AX BY hAB_len u).mp hvZ with hX | hY
      · exact Finset.disjoint_left.mp hdisj_UX huU ((hAX_mem u).mp hX)
      · exact Finset.disjoint_left.mp hdisj_UY huU (Finset.mem_toList.mp hY)⟩
    have hHch : H.IsChain G.Adj :=
      m_chain_app (isChain_reverse_of hQch) hZch (List.reverse_ne_nil_iff.mpr hQne) hZne
        (by rw [List.getLast_reverse, hZhead]; exact hx₁Q.symm)
    have hHlen : H.length = Fintype.card α := by
      have hQlen : Q.length = U_G.card := by
        rw [← List.toFinset_card_of_nodup hQnd, show Q.toFinset = U_G by ext u; simp [hQmem]]
      have hZlen : Z.length = X_G.card + Y_G.card := by
        rw [m_altZip_len AX BY hAB_len, hAX_len, hBY_len, hXG_card, hY_G_card]
      simp only [H, List.length_append, List.length_reverse, hQlen, hZlen]; omega
    exact hasHamiltonianPath_of_chain_card hHnd hHch hHlen
  · -- 2-path cover of `U_G` + `altZip(x₁ :: ... ++ [x₂], Y_G)` = Hamiltonian path!
    let Xmid : Finset α := (X_G.erase x₁).erase x₂
    let AX : List α := x₁ :: (Xmid.toList ++ [x₂])
    let BY : List α := Y_G.toList
    have hx₂_er : x₂ ∈ X_G.erase x₁ := Finset.mem_erase.mpr ⟨hx12.symm, hx₂X⟩
    have hXmid_card : Xmid.card = k - 2 := by
      rw [Finset.card_erase_of_mem hx₂_er, Finset.card_erase_of_mem hx₁X, hXG_card]; omega
    have hAX_len : AX.length = k := by
      simp [AX, Finset.length_toList, hXmid_card]; omega
    have hBY_len : BY.length = k - 1 := by simp [BY, Finset.length_toList, hY_G_card]
    have hAB_len : AX.length = BY.length + 1 := by omega
    have hAX_nd : AX.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton x₂, ?_⟩⟩
      · simp [Xmid, hx12]
      · intro a ha b hb h; subst h; rw [List.mem_singleton.mp hb] at ha
        simp [Xmid] at ha
    have hAX_mem : ∀ u, u ∈ AX ↔ u ∈ X_G := fun u => by
      simp only [AX, Xmid, List.mem_cons, List.mem_append, Finset.mem_toList, Finset.mem_erase, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | ⟨_, _, h⟩ | rfl)
        · exact hx₁X
        · exact h
        · exact hx₂X
      · intro hu
        by_cases h1 : u = x₁
        · exact Or.inl h1
        · by_cases h2 : u = x₂
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl ⟨h2, h1, hu⟩)
    let Z := m_altZip AX BY
    have hZne : Z ≠ [] := m_altZip_ne_nil hAB_len
    have hZnd : Z.Nodup := m_altZip_nodup AX BY hAB_len hAX_nd (Finset.nodup_toList _)
      (fun a ha hb => Finset.disjoint_left.mp hdisj_YX (Finset.mem_toList.mp hb) ((hAX_mem a).mp ha))
    have hZch : Z.IsChain G.Adj := m_altZip_chain AX BY hAB_len
      (fun a ha b hb => (hY_G_adj_X b (Finset.mem_toList.mp hb) a ((hAX_mem a).mp ha)).symm)
    have hZhead : Z.head hZne = x₁ := m_altZip_head AX BY hAB_len
    have hZlast : Z.getLast hZne = x₂ := by
      rw [m_altZip_getLast AX BY hAB_len]
      simp [AX]
    let H := Q₁.reverse ++ Z ++ Q₂
    have hHnd : H.Nodup :=
      ak3_nodup_append_three (List.nodup_reverse.mpr hQ1nd) hZnd hQ2nd
        (fun u hu1 huZ => by
          have huU : u ∈ U_G := (hQ12mem u).mp (Or.inl (List.mem_reverse.mp hu1))
          rcases (m_altZip_mem AX BY hAB_len u).mp huZ with hX | hY
          · exact Finset.disjoint_left.mp hdisj_UX huU ((hAX_mem u).mp hX)
          · exact Finset.disjoint_left.mp hdisj_UY huU (Finset.mem_toList.mp hY))
        (fun u hu1 hu2 => hQ12disj u (List.mem_reverse.mp hu1) hu2)
        (fun u huZ hu2 => by
          have huU : u ∈ U_G := (hQ12mem u).mp (Or.inr hu2)
          rcases (m_altZip_mem AX BY hAB_len u).mp huZ with hX | hY
          · exact Finset.disjoint_left.mp hdisj_UX huU ((hAX_mem u).mp hX)
          · exact Finset.disjoint_left.mp hdisj_UY huU (Finset.mem_toList.mp hY))
    have hHch : H.IsChain G.Adj :=
      m_chain_app
        (m_chain_app (isChain_reverse_of hQ1ch) hZch (List.reverse_ne_nil_iff.mpr hQ1ne) hZne
          (by rw [List.getLast_reverse, hZhead]; exact hx₁Q1.symm))
        hQ2ch (List.append_ne_nil_of_right_ne_nil _ hZne) hQ2ne
        (by rw [List.getLast_append_of_ne_nil _ hZne, hZlast]; exact hx₂Q2)
    have hHlen : H.length = Fintype.card α := by
      have hQ12len : Q₁.length + Q₂.length = U_G.card := by
        have hdisj12 : Disjoint Q₁.toFinset Q₂.toFinset := Finset.disjoint_left.mpr fun u h1 h2 =>
          hQ12disj u (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
        have hunion12 : Q₁.toFinset ∪ Q₂.toFinset = U_G := by
          ext u; simp [List.mem_toFinset, hQ12mem]
        rw [← List.toFinset_card_of_nodup hQ1nd, ← List.toFinset_card_of_nodup hQ2nd,
          ← Finset.card_union_of_disjoint hdisj12, hunion12]
      have hZlen : Z.length = X_G.card + Y_G.card := by
        rw [m_altZip_len AX BY hAB_len, hAX_len, hBY_len, hXG_card, hY_G_card]
      simp only [H, List.length_append, List.length_reverse, hZlen]; omega
    exact hasHamiltonianPath_of_chain_card hHnd hHch hHlen

open scoped Classical in
/-- **Section 4.1 (`hs_ge4` in Subcase B2)**: After contracting the unique component `R` off `C`
to `r₀S`, the number of singleton components `|Y^*|` satisfies `|Y^*| ≤ k - 2`, i.e., `4 ≤ k + 2 - |Y^*|`. -/
private lemma ak3_subcaseB2_s_ge_4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (_hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno_ham : ¬ HasHamiltonianPath G)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀) (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k)
    {r₀ : α} (hr₀R : r₀ ∈ R)
    {Gstar : SimpleGraph ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α)}
    {r₀S : ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α)}
    {Xstar : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α)}
    {Pstar : List ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α)}
    (hr₀S_val : r₀S.1 = r₀) (hr₀_notXstar : r₀S ∉ Xstar)
    (hXstar_card : Xstar.card = k)
    (hXstar_mem : ∀ u, u ∈ Xstar ↔ u.1 ∈ P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r))
    (hXstar_sub : Xstar ⊆ Pstar.toFinset)
    (hr₀_adj : ∀ u, Gstar.Adj r₀S u ↔ u ∈ Xstar)
    (hGstar_off : ∀ u v, u ≠ r₀S → v ≠ r₀S → (Gstar.Adj u v ↔ G.Adj u.1 v.1))
    (hconn_star : Gstar.Connected)
    (hPstar_nd : Pstar.Nodup) (hPstar_ch : Pstar.IsChain Gstar.Adj)
    (hr₀_notPstar : r₀S ∉ Pstar) (hPstar_map : Pstar.map Subtype.val = P₀)
    (hPstar_cov : ∀ v, v ∈ Pstar ↔ v ≠ r₀S)
    (hscat_star : ∀ S : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α), r₀S ∉ S →
      Nat.card (Gstar.induce ((S : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)).ConnectedComponent ≤ S.card + 1)
    (hconn_away_star : ∀ S : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α), r₀S ∉ S → S.card < k →
      (Gstar.induce ((S : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)).Connected)
    (hnc_bound_star : ∀ S : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α), r₀S ∉ S → ∀ x ∈ S,
      (compNbhd Gstar S x).card + (nonCliqueCompNbhd Gstar S x).card ≤ k + 1)
    (hnoLong_star : ∀ Q : List ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α),
      Q.Nodup → Q.IsChain Gstar.Adj → Q.length ≤ Pstar.length) :
    4 ≤ k + 2 - (Finset.univ.filter (fun y =>
      y = r₀S ∨ (y ∉ Xstar ∧ ∀ z, Gstar.Adj y z → z ∈ Xstar))).card := by
  classical
  let X_G : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
  have hXG_card : X_G.card = k := hXcard
  let Ystar : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := Finset.univ.filter (fun y =>
    y = r₀S ∨ (y ∉ Xstar ∧ ∀ z, Gstar.Adj y z → z ∈ Xstar))
  have hr₀_Y : r₀S ∈ Ystar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hY_notX : ∀ y ∈ Ystar, y ∉ Xstar := fun y hy => by
    rcases (Finset.mem_filter.mp hy).2 with rfl | ⟨hnot, _⟩
    · exact hr₀_notXstar
    · exact hnot
  have hY_nbhd_X : ∀ y ∈ Ystar, ∀ z, Gstar.Adj y z → z ∈ Xstar := fun y hy z hyz => by
    rcases (Finset.mem_filter.mp hy).2 with rfl | ⟨_, hnb⟩
    · exact (hr₀_adj z).mp hyz
    · exact hnb z hyz
  have hY_adj_all_X : ∀ y ∈ Ystar, ∀ x ∈ Xstar, Gstar.Adj y x := by
    intro y hy x hx
    by_cases hyr : y = r₀S
    · exact hyr ▸ (hr₀_adj x).mpr hx
    · by_contra hnadj
      let S := Xstar.erase x
      have hr₀S_notS : r₀S ∉ S := fun h => hr₀_notXstar (Finset.mem_of_mem_erase h)
      have hScard : S.card < k := by rw [Finset.card_erase_of_mem hx, hXstar_card]; omega
      have hcs := hconn_away_star S hr₀S_notS hScard
      have hy_notS : y ∉ S := fun h => hY_notX y hy (Finset.mem_of_mem_erase h)
      obtain ⟨w⟩ := hcs ⟨y, hy_notS⟩ ⟨r₀S, hr₀S_notS⟩
      cases w with
      | nil => exact hyr rfl
      | @cons _ z _ hyz _ =>
        have hzX : z.1 ∈ Xstar := hY_nbhd_X y hy z.1 hyz
        have hzx : z.1 = x := by
          by_contra hne
          exact z.2 (Finset.mem_erase.mpr ⟨hne, hzX⟩)
        exact hnadj (hzx ▸ hyz)
  -- `Gstar - Xstar` components: each `y ∈ Ystar` is an isolated singleton component!
  let HX := Gstar.induce ((Xstar : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)
  have : Finite HX.ConnectedComponent := Finite.of_surjective HX.connectedComponentMk Quot.exists_rep
  let _ : Fintype HX.ConnectedComponent := Fintype.ofFinite _
  have hY_isol_HX : ∀ y ∈ Ystar, ∀ (hy : y ∉ Xstar)
      (z : ↥((Xstar : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)), ¬ HX.Adj ⟨y, hy⟩ z :=
    fun y hy _ z hadj => z.2 (hY_nbhd_X y hy z.1 hadj)
  have hY_comp_eq : ∀ y ∈ Ystar, ∀ (hy : y ∉ Xstar)
      (u : ↥((Xstar : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)),
      HX.connectedComponentMk ⟨y, hy⟩ = HX.connectedComponentMk u → u.1 = y := by
    intro y hy hyX u heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases w with
    | nil => rfl
    | @cons _ z _ hyz _ => exact (hY_isol_HX y hy hyX z hyz).elim
  let Ycomps : Finset HX.ConnectedComponent :=
    Ystar.attach.image (fun y => HX.connectedComponentMk ⟨y.1, hY_notX y.1 y.2⟩)
  have hYcomps_card : Ycomps.card = Ystar.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (hY_comp_eq a.1 a.2 (hY_notX a.1 a.2) ⟨b.1, hY_notX b.1 b.2⟩ hab).symm
  have hscat_X : Fintype.card HX.ConnectedComponent ≤ k + 1 := by
    have h := hscat_star Xstar hr₀_notXstar
    change Nat.card HX.ConnectedComponent ≤ Xstar.card + 1 at h
    rw [Nat.card_eq_fintype_card, hXstar_card] at h; exact h
  have hY_le_k1 : Ystar.card ≤ k + 1 := by
    have h1 : Ycomps.card ≤ Fintype.card HX.ConnectedComponent := Finset.card_le_univ Ycomps
    omega
  -- `Ts := splitByX Xstar Pstar` properties.
  have hPstar_len : Pstar.length + 1 = Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := by
    have h1 := List.toFinset_card_of_nodup hPstar_nd
    have h2 : Pstar.toFinset = Finset.univ.erase r₀S := by
      ext v; simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true, hPstar_cov]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ r₀S), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) :=
      Fintype.card_pos_iff.mpr ⟨r₀S⟩
    omega
  have hTs_ne : ∀ T ∈ splitByX Xstar Pstar, T ≠ [] := by
    have hsp := m_splitByX_map Subtype.val Xstar X_G hXstar_mem Pstar
    obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong_G⟩ := ak3_noLong_G_of_joinK1 hC hmax hCeq
    obtain ⟨hTsG_ne, _, _, _⟩ := ak3_splitByX_valid_of_comp (List.ne_nil_of_length_pos (by omega))
      hP₀_nd hP₀_ch hnoLong_G hRconn hRdisj
    intro T hT hnil
    have hmem : T.map Subtype.val ∈ splitByX X_G P₀ := by
      rw [← hPstar_map, hsp]; exact List.mem_map_of_mem hT
    exact hTsG_ne _ hmem (by simp [hnil])
  have hTs_len : (splitByX Xstar Pstar).length = k + 1 := by
    have h1 : (Pstar.filter (fun u => decide (u ∈ Xstar))).Nodup := hPstar_nd.filter _
    have h2 : (Pstar.filter (fun u => decide (u ∈ Xstar))).toFinset = Xstar := by
      ext u; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun hu => List.mem_toFinset.mp (hXstar_sub hu)
    have h3 : (Pstar.filter (fun u => decide (u ∈ Xstar))).length = k := by
      rw [← List.toFinset_card_of_nodup h1, h2, hXstar_card]
    rw [splitByX_length, h3]
  -- Non-singleton set `Ustar := univ \ (Xstar ∪ Ystar)` and segment classification!
  let Ustar : Finset ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := Finset.univ \ (Xstar ∪ Ystar)
  have hY_in_seg_sing : ∀ y ∈ Ystar.erase r₀S, ∀ T ∈ splitByX Xstar Pstar, y ∈ T → T = [y] := by
    intro y hy T hT hyT
    have hyY : y ∈ Ystar := Finset.mem_of_mem_erase hy
    have hTch : T.IsChain Gstar.Adj := by
      have hlen := splitByX_length Xstar Pstar
      have := interleave_isChain_props hlen hTs_ne ((interleave_splitByX Xstar Pstar).symm ▸ hPstar_ch)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
      exact this.1 i hi
    by_contra hne
    have hTne : T ≠ [] := hTs_ne T hT
    have hT2 : 2 ≤ T.length := by
      cases T with
      | nil => exact (hTne rfl).elim
      | cons a t =>
        cases t with
        | nil => exact (hne (by rw [List.mem_singleton.mp hyT])).elim
        | cons _ _ => simp
    obtain ⟨z, hzT, hyz⟩ := exists_adj_in_chain_of_len_ge_two hTch hT2 hyT
    exact splitByX_disjoint_X Xstar Pstar T hT z hzT (hY_nbhd_X y hyY z hyz)
  -- Helper: number of indices `i : Fin (k + 1)` with `Ts[i] ⊆ Ustar` is `≥ k + 2 - Ystar.card`!
  let U_idx : Finset (Fin (k + 1)) :=
    Finset.univ.filter (fun i => ∀ u ∈ (splitByX Xstar Pstar)[i.1]'(by omega), u ∈ Ustar)
  have hU_idx_card : k + 2 - Ystar.card ≤ U_idx.card := by
    let Y_idx : Finset (Fin (k + 1)) := Finset.univ \ U_idx
    have hY_idx_le : Y_idx.card ≤ (Ystar.erase r₀S).card := by
      have hex : ∀ i ∈ Y_idx, ∃ y ∈ Ystar.erase r₀S, y ∈ (splitByX Xstar Pstar)[i.1]'(by omega) := by
        intro i hi
        have hnotU : ¬ ∀ u ∈ (splitByX Xstar Pstar)[i.1]'(by omega), u ∈ Ustar := by
          intro h; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hnotU
        obtain ⟨u, huT, huNotU⟩ := hnotU
        have huNotX : u ∉ Xstar := splitByX_disjoint_X Xstar Pstar _ (List.getElem_mem _) u huT
        have huY : u ∈ Ystar := by
          by_contra hnotY; exact huNotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huNotX, hnotY]⟩)
        have hu_ner : u ≠ r₀S := fun h => hr₀_notPstar (interleave_splitByX Xstar Pstar ▸
          (mem_interleave (splitByX_length Xstar Pstar) r₀S).mpr (Or.inl ⟨_, List.getElem_mem _, h ▸ huT⟩))
        exact ⟨u, Finset.mem_erase.mpr ⟨hu_ner, huY⟩, huT⟩
      choose f hfY hfT using hex
      have hfinj : ∀ a (ha : a ∈ Y_idx) b (hb : b ∈ Y_idx), f a ha = f b hb → a = b := by
        intro a ha b hb heq
        by_contra hne
        have hdisj := (interleave_nodup_props (splitByX_length Xstar Pstar)
          ((interleave_splitByX Xstar Pstar).symm ▸ hPstar_nd)).2.2.1
          a.1 (by omega) b.1 (by omega) (fun h => hne (Fin.ext h))
        exact hdisj (f a ha) (hfT a ha) (heq ▸ hfT b hb)
      exact Finset.card_le_card_of_injOn (fun i => if hi : i ∈ Y_idx then f i hi else r₀S)
        (fun i hi => by
          have hi' : i ∈ Y_idx := Finset.mem_coe.mp hi
          change (if hi : i ∈ Y_idx then f i hi else r₀S) ∈ Ystar.erase r₀S
          simp only [hi', ↓reduceDIte]; exact hfY i hi')
        (fun a ha b hb h => by
          have ha' : a ∈ Y_idx := Finset.mem_coe.mp ha
          have hb' : b ∈ Y_idx := Finset.mem_coe.mp hb
          simp only [ha', hb', ↓reduceDIte] at h; exact hfinj a ha' b hb' h)
    have hsum : U_idx.card + Y_idx.card = k + 1 := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := U_idx) (t := Finset.univ))
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ U_idx), Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have her : (Ystar.erase r₀S).card = Ystar.card - 1 := Finset.card_erase_of_mem hr₀_Y
    have hYpos : 1 ≤ Ystar.card := Finset.card_pos.mpr ⟨r₀S, hr₀_Y⟩
    omega
  -- Eliminate `Ystar.card = k + 1` (`s = 1`).
  have hY_ne_k1 : Ystar.card ≠ k + 1 := by
    intro hYeq
    have hUempty : Ustar = ∅ := by
      by_contra hne
      obtain ⟨u, huU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have huNotX : u ∉ Xstar := fun h => (Finset.mem_sdiff.mp huU).2 (Finset.mem_union_left _ h)
      have huNotY : u ∉ Ystar := fun h => (Finset.mem_sdiff.mp huU).2 (Finset.mem_union_right _ h)
      let cu := HX.connectedComponentMk ⟨u, huNotX⟩
      have hcu_not : cu ∉ Ycomps := by
        intro hm
        obtain ⟨⟨y, hyY⟩, _, heq⟩ := Finset.mem_image.mp hm
        have huy : u = y := hY_comp_eq y hyY (hY_notX y hyY) ⟨u, huNotX⟩ heq
        exact huNotY (huy ▸ hyY)
      have hle := Finset.card_le_univ (insert cu Ycomps)
      rw [Finset.card_insert_of_notMem hcu_not, hYcomps_card, hYeq] at hle
      omega
    have hVcard : Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) = Ystar.card + Xstar.card := by
      have hdisj : Disjoint Ystar Xstar := Finset.disjoint_left.mpr hY_notX
      have hunion : Ystar ∪ Xstar = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hnot; push Not at hnot
        have : v ∈ Ustar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hnot.1, hnot.2]⟩
        rw [hUempty] at this; exact Finset.notMem_empty v this
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    let Q := m_altZip Ystar.toList Xstar.toList
    have hlenQ : Ystar.toList.length = Xstar.toList.length + 1 := by
      simp [Finset.length_toList, hYeq, hXstar_card]
    have hQnd : Q.Nodup := m_altZip_nodup _ _ hlenQ (Finset.nodup_toList _) (Finset.nodup_toList _)
      (fun a ha hb => hY_notX a (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb))
    have hQch : Q.IsChain Gstar.Adj := m_altZip_chain _ _ hlenQ (fun a ha b hb =>
      hY_adj_all_X a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb))
    have hQlen : Q.length = Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := by
      rw [m_altZip_len _ _ hlenQ, Finset.length_toList, Finset.length_toList, hVcard]
    have hle := hnoLong_star Q hQnd hQch
    omega
  -- Eliminate `Ystar.card = k` (`s = 2`).
  have hY_ne_k : Ystar.card ≠ k := by
    intro hYeq
    have hU2 : 2 ≤ U_idx.card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < U_idx.card)
    have hne12 : i₁.1 ≠ i₂.1 := fun h => hi12 (Fin.ext h)
    let b₁ := ((splitByX Xstar Pstar)[i₁.1]'(by omega)).getLast (hTs_ne _ (List.getElem_mem _))
    let b₂ := ((splitByX Xstar Pstar)[i₂.1]'(by omega)).getLast (hTs_ne _ (List.getElem_mem _))
    have hb₁U : b₁ ∈ Ustar := (Finset.mem_filter.mp hi₁).2 b₁ (List.getLast_mem _)
    have hb₂U : b₂ ∈ Ustar := (Finset.mem_filter.mp hi₂).2 b₂ (List.getLast_mem _)
    have hb12_ne : b₁ ≠ b₂ := fun h => by
      have h1 : b₁ ∈ (splitByX Xstar Pstar)[i₁.1]'(by omega) := List.getLast_mem _
      have h2 : b₂ ∈ (splitByX Xstar Pstar)[i₂.1]'(by omega) := List.getLast_mem _
      rw [← h] at h2
      exact (interleave_nodup_props (splitByX_length Xstar Pstar)
        ((interleave_splitByX Xstar Pstar).symm ▸ hPstar_nd)).2.2.1
        i₁.1 (by omega) i₂.1 (by omega) hne12 b₁ h1 h2
    have hb12_nadj : ¬ Gstar.Adj b₁ b₂ := by
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · exact ak3_tails_nonadj_star hXstar_card hr₀_adj hPstar_nd hPstar_ch hr₀_notPstar
          hXstar_sub hnoLong_star hTs_ne hlt (by omega)
      · exact fun h => ak3_tails_nonadj_star hXstar_card hr₀_adj hPstar_nd hPstar_ch hr₀_notPstar
          hXstar_sub hnoLong_star hTs_ne hgt (by omega) h.symm
    have hb₁_notX : b₁ ∉ Xstar := fun h => (Finset.mem_sdiff.mp hb₁U).2 (Finset.mem_union_left _ h)
    have hb₂_notX : b₂ ∉ Xstar := fun h => (Finset.mem_sdiff.mp hb₂U).2 (Finset.mem_union_left _ h)
    have hb₁_notY : b₁ ∉ Ystar := fun h => (Finset.mem_sdiff.mp hb₁U).2 (Finset.mem_union_right _ h)
    have hb₂_notY : b₂ ∉ Ystar := fun h => (Finset.mem_sdiff.mp hb₂U).2 (Finset.mem_union_right _ h)
    let c₁ := HX.connectedComponentMk ⟨b₁, hb₁_notX⟩
    let c₂ := HX.connectedComponentMk ⟨b₂, hb₂_notX⟩
    have hc₁_notY : c₁ ∉ Ycomps := fun hm => by
      obtain ⟨⟨y, hyY⟩, _, heq⟩ := Finset.mem_image.mp hm
      have hby : b₁ = y := hY_comp_eq y hyY (hY_notX y hyY) ⟨b₁, hb₁_notX⟩ heq
      exact hb₁_notY (hby ▸ hyY)
    have hc₂_notY : c₂ ∉ Ycomps := fun hm => by
      obtain ⟨⟨y, hyY⟩, _, heq⟩ := Finset.mem_image.mp hm
      have hby : b₂ = y := hY_comp_eq y hyY (hY_notX y hyY) ⟨b₂, hb₂_notX⟩ heq
      exact hb₂_notY (hby ▸ hyY)
    by_cases hc12 : c₁ = c₂
    · -- `c₁` is a non-clique component of `Gstar - Xstar` hitting some `x ∈ Xstar`!
      have hnc : ¬ Gstar.IsClique {v | ∃ hv : v ∉ Xstar, HX.connectedComponentMk ⟨v, hv⟩ = c₁} := by
        intro hclq
        exact hb12_nadj (hclq ⟨hb₁_notX, rfl⟩ ⟨hb₂_notX, hc12.symm⟩ hb12_ne)
      -- Find `x ∈ Xstar` adjacent to `c₁` via walk from `b₁` to `r₀S` in `Gstar`.
      obtain ⟨x, hxX, hx_adj_c₁⟩ : ∃ x ∈ Xstar, adjComp Gstar Xstar x c₁ := by
        obtain ⟨w⟩ := hconn_star b₁ r₀S
        have hfind : ∀ {u t : ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α)}
            (p : Gstar.Walk u t), t = r₀S → ∀ (hu : u ∉ Xstar),
            HX.connectedComponentMk ⟨u, hu⟩ = c₁ → ∃ x ∈ Xstar, adjComp Gstar Xstar x c₁ := by
          intro u t p
          induction p with
          | @nil u =>
            intro ht hu heq
            have hcomp : HX.connectedComponentMk ⟨r₀S, hr₀_notXstar⟩ = HX.connectedComponentMk ⟨b₁, hb₁_notX⟩ := by
              have h1 : (⟨r₀S, hr₀_notXstar⟩ : ↥((Xstar : Set _)ᶜ)) = ⟨u, hu⟩ := Subtype.ext ht.symm
              rw [h1]; exact heq
            have hbr : b₁ = r₀S := hY_comp_eq r₀S hr₀_Y hr₀_notXstar ⟨b₁, hb₁_notX⟩ hcomp
            exact (hb₁_notY (hbr ▸ hr₀_Y)).elim
          | @cons u v t huv rest ih =>
            intro ht hu heq
            by_cases hvX : v ∈ Xstar
            · exact ⟨v, hvX, ⟨u, hu⟩, heq, huv.symm⟩
            · exact ih ht hvX ((SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show HX.Adj ⟨u, hu⟩ ⟨v, hvX⟩ from huv))).symm.trans heq)
        exact hfind w rfl hb₁_notX rfl
      have hsub_cn : insert c₁ Ycomps ⊆ compNbhd Gstar Xstar x := by
        intro c hc
        rw [mem_compNbhd]
        rcases Finset.mem_insert.mp hc with rfl | hcY
        · exact hx_adj_c₁
        · obtain ⟨⟨y, hyY⟩, _, rfl⟩ := Finset.mem_image.mp hcY
          exact ⟨⟨y, hY_notX y hyY⟩, rfl, (hY_adj_all_X y hyY x hxX).symm⟩
      have hc₁_nc : c₁ ∈ nonCliqueCompNbhd Gstar Xstar x :=
        mem_nonCliqueCompNbhd.mpr ⟨hx_adj_c₁, hnc⟩
      have hle1 : (insert c₁ Ycomps).card ≤ (compNbhd Gstar Xstar x).card := Finset.card_le_card hsub_cn
      rw [Finset.card_insert_of_notMem hc₁_notY, hYcomps_card, hYeq] at hle1
      have hle2 : 1 ≤ (nonCliqueCompNbhd Gstar Xstar x).card := Finset.card_pos.mpr ⟨c₁, hc₁_nc⟩
      have hbd := hnc_bound_star Xstar hr₀_notXstar x hxX
      omega
    · have hle := Finset.card_le_univ (insert c₁ (insert c₂ Ycomps))
      rw [Finset.card_insert_of_notMem (by simp [hc12, hc₁_notY]),
        Finset.card_insert_of_notMem hc₂_notY, hYcomps_card, hYeq] at hle
      omega
  -- Eliminate `Ystar.card = k - 1` (`s = 3`).
  have hY_ne_km1 : Ystar.card ≠ k - 1 := by
    intro hYeq
    -- Step 1: Singleton segment forces `R.card = 1` (`R = {r₀}`).
    have hYer_pos : 0 < (Ystar.erase r₀S).card := by
      rw [Finset.card_erase_of_mem hr₀_Y, hYeq]; omega
    obtain ⟨y₁, hy₁_er⟩ := Finset.card_pos.mp hYer_pos
    have hy₁_ne : y₁ ≠ r₀S := (Finset.mem_erase.mp hy₁_er).1
    have hy₁_Pstar : y₁ ∈ Pstar := (hPstar_cov y₁).mpr hy₁_ne
    have hy₁_notX : y₁ ∉ Xstar := hY_notX y₁ (Finset.mem_of_mem_erase hy₁_er)
    obtain ⟨Ty, hTy_mem, hy₁_Ty⟩ : ∃ T ∈ splitByX Xstar Pstar, y₁ ∈ T := by
      rcases (mem_interleave (splitByX_length Xstar Pstar) y₁).mp
        ((interleave_splitByX Xstar Pstar).symm ▸ hy₁_Pstar) with h1 | h2
      · exact h1
      · exact (hy₁_notX (of_decide_eq_true (List.mem_filter.mp h2).2)).elim
    have hTy_eq : Ty = [y₁] := hY_in_seg_sing y₁ hy₁_er Ty hTy_mem hy₁_Ty
    have hR1 : R.card = 1 := by
      have hsp := m_splitByX_map Subtype.val Xstar X_G hXstar_mem Pstar
      refine ak3_R_card_eq_one_of_singleton_seg hk4 hκ_eq hC hmax hCeq hRne hRconn hRdisj hRcomp hXcard ?_
      refine ⟨Ty.map Subtype.val, ?_, by simp [hTy_eq]⟩
      change Ty.map Subtype.val ∈ splitByX X_G P₀
      rw [← hPstar_map, hsp]; exact List.mem_map_of_mem hTy_mem
    have hReq : R = {r₀} := by
      obtain ⟨r', hr'⟩ := Finset.card_eq_one.mp hR1
      have : r₀ = r' := Finset.mem_singleton.mp (hr' ▸ hr₀R)
      exact this ▸ hr'
    have hVstar_univ : ∀ v : α, v ∈ insert r₀ (Finset.univ \ R) := fun v => by
      by_cases hv : v = r₀
      · rw [hv]; exact Finset.mem_insert_self r₀ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hReq, hv]⟩)
    have hGstar_iso : ∀ u v : ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α),
        Gstar.Adj u v ↔ G.Adj u.1 v.1 := by
      intro u v
      by_cases hu : u = r₀S
      · subst hu
        rw [hr₀_adj, hXstar_mem, hr₀S_val]
        constructor
        · intro hvX
          obtain ⟨r, hrR, hvr⟩ := (Finset.mem_filter.mp hvX).2
          have hrr₀ : r = r₀ := Finset.mem_singleton.mp (hReq ▸ hrR)
          exact (hrr₀ ▸ hvr).symm
        · intro hr₀v
          rcases hRcomp r₀ hr₀R v.1 hr₀v with hvR | hvP₀
          · have hv_eq : v.1 = r₀ := Finset.mem_singleton.mp (hReq ▸ hvR)
            rw [hv_eq] at hr₀v; exact (G.loopless.irrefl r₀ hr₀v).elim
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvP₀, ⟨r₀, hr₀R, hr₀v.symm⟩⟩
      · by_cases hv : v = r₀S
        · subst hv
          rw [Gstar.adj_comm, G.adj_comm, hr₀_adj, hXstar_mem, hr₀S_val]
          constructor
          · intro huX
            obtain ⟨r, hrR, hur⟩ := (Finset.mem_filter.mp huX).2
            have hrr₀ : r = r₀ := Finset.mem_singleton.mp (hReq ▸ hrR)
            exact (hrr₀ ▸ hur).symm
          · intro hr₀u
            rcases hRcomp r₀ hr₀R u.1 hr₀u with huR | huP₀
            · have hu_eq : u.1 = r₀ := Finset.mem_singleton.mp (hReq ▸ huR)
              rw [hu_eq] at hr₀u; exact (G.loopless.irrefl r₀ hr₀u).elim
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huP₀, ⟨r₀, hr₀R, hr₀u.symm⟩⟩
        · exact hGstar_off u v hu hv
    -- Step 2: `Ustar` has 3 pairwise non-adjacent vertices `b₁, b₂, b₃` ⇒ `Gstar[Ustar]` is connected!
    have hU3 : 3 ≤ U_idx.card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < U_idx.card)
    obtain ⟨i₃, hi₃_er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, hi₂⟩), Finset.card_erase_of_mem hi₁]; omega :
      0 < ((U_idx.erase i₁).erase i₂).card)
    have hi₃ : i₃ ∈ U_idx := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃_er)
    have hi32 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃_er).1
    have hi31 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃_er)).1
    let mkB : ∀ i ∈ U_idx, ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := fun i _ =>
      ((splitByX Xstar Pstar)[i.1]'(by omega)).getLast (hTs_ne _ (List.getElem_mem _))
    have hmkB_U : ∀ i (hi : i ∈ U_idx), mkB i hi ∈ Ustar := fun i hi =>
      (Finset.mem_filter.mp hi).2 _ (List.getLast_mem _)
    have hmkB_nadj : ∀ i (hi : i ∈ U_idx) j (hj : j ∈ U_idx), i ≠ j →
        mkB i hi ≠ mkB j hj ∧ ¬ Gstar.Adj (mkB i hi) (mkB j hj) := by
      intro i hi j hj hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      refine ⟨fun h => by
        have h1 : mkB i hi ∈ (splitByX Xstar Pstar)[i.1]'(by omega) := List.getLast_mem _
        have h2 : mkB j hj ∈ (splitByX Xstar Pstar)[j.1]'(by omega) := List.getLast_mem _
        rw [← h] at h2
        exact (interleave_nodup_props (splitByX_length Xstar Pstar)
          ((interleave_splitByX Xstar Pstar).symm ▸ hPstar_nd)).2.2.1
          i.1 (by omega) j.1 (by omega) hne (mkB i hi) h1 h2, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ak3_tails_nonadj_star hXstar_card hr₀_adj hPstar_nd hPstar_ch hr₀_notPstar
          hXstar_sub hnoLong_star hTs_ne hlt (by omega)
      · exact fun h => ak3_tails_nonadj_star hXstar_card hr₀_adj hPstar_nd hPstar_ch hr₀_notPstar
          hXstar_sub hnoLong_star hTs_ne hgt (by omega) h.symm
    let b₁ := mkB i₁ hi₁; let b₂ := mkB i₂ hi₂; let b₃ := mkB i₃ hi₃
    have hb₁U : b₁ ∈ Ustar := hmkB_U i₁ hi₁
    have hb₂U : b₂ ∈ Ustar := hmkB_U i₂ hi₂
    have hb₃U : b₃ ∈ Ustar := hmkB_U i₃ hi₃
    have hUstar_notX : ∀ u ∈ Ustar, u ∉ Xstar := fun u hu h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
    have hUstar_notY : ∀ u ∈ Ustar, u ∉ Ystar := fun u hu h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h)
    have hU_stay : ∀ {a b : ↥((Xstar : Set ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α))ᶜ)},
        HX.Walk a b → ∀ (ha : a.1 ∈ Ustar),
        ∃ (hb : b.1 ∈ Ustar), (Gstar.induce (Ustar : Set _)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
      | @cons a c b hac _ ih =>
        intro ha
        have hcU : c.1 ∈ Ustar := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_union, not_or]
          exact ⟨c.2, fun hcY => a.2 (hY_nbhd_X c.1 hcY a.1 hac.symm)⟩
        obtain ⟨hb, hreach⟩ := ih hcU
        have hstep : (Gstar.induce (Ustar : Set _)).Adj ⟨a.1, ha⟩ ⟨c.1, hcU⟩ := hac
        exact ⟨hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hstep) hreach⟩
    have hUstar_conn : (Gstar.induce (Ustar : Set _)).Connected := by
      have : Nonempty ↥(Ustar : Set _) := ⟨⟨b₁, hb₁U⟩⟩
      by_contra hnotconn
      have hex_diff : ∃ (u₁ : _) (hu₁ : u₁ ∈ Ustar) (u₂ : _) (hu₂ : u₂ ∈ Ustar),
          HX.connectedComponentMk ⟨u₁, hUstar_notX u₁ hu₁⟩ ≠ HX.connectedComponentMk ⟨u₂, hUstar_notX u₂ hu₂⟩ := by
        by_contra hall
        push Not at hall
        apply hnotconn
        refine ⟨fun u v => ?_⟩
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hall u.1 u.2 v.1 v.2)
        exact (hU_stay w u.2).2
      obtain ⟨u₁, hu₁U, u₂, hu₂U, hcu12⟩ := hex_diff
      let cb1 := HX.connectedComponentMk ⟨b₁, hUstar_notX b₁ hb₁U⟩
      let cb2 := HX.connectedComponentMk ⟨b₂, hUstar_notX b₂ hb₂U⟩
      let cb3 := HX.connectedComponentMk ⟨b₃, hUstar_notX b₃ hb₃U⟩
      have hcb_notY : ∀ (u : _) (hu : u ∈ Ustar), HX.connectedComponentMk ⟨u, hUstar_notX u hu⟩ ∉ Ycomps := fun u hu hm => by
        obtain ⟨⟨y, hyY⟩, _, heq⟩ := Finset.mem_image.mp hm
        have huy : u = y := hY_comp_eq y hyY (hY_notX y hyY) ⟨u, hUstar_notX u hu⟩ heq
        exact hUstar_notY u hu (huy ▸ hyY)
      by_cases hall3 : cb1 ≠ cb2 ∧ cb1 ≠ cb3 ∧ cb2 ≠ cb3
      · have hle := Finset.card_le_univ (insert cb1 (insert cb2 (insert cb3 Ycomps)))
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hall3.1, hall3.2.1, hcb_notY b₁ hb₁U⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hall3.2.2, hcb_notY b₂ hb₂U⟩),
          Finset.card_insert_of_notMem (hcb_notY b₃ hb₃U), hYcomps_card, hYeq] at hle
        omega
      · -- Two of `{b₁, b₂, b₃}` lie in the same non-clique component `c_*`, and some `c_other ≠ c_*` meets `Ustar`!
        obtain ⟨cstar, hnc_cstar, hcstar_notY⟩ : ∃ cstar : HX.ConnectedComponent,
            (¬ Gstar.IsClique {v | ∃ hv : v ∉ Xstar, HX.connectedComponentMk ⟨v, hv⟩ = cstar}) ∧
            cstar ∉ Ycomps := by
          by_cases h12 : cb1 = cb2
          · refine ⟨cb1, fun hclq => (hmkB_nadj i₁ hi₁ i₂ hi₂ hi12).2
              (hclq ⟨hUstar_notX b₁ hb₁U, rfl⟩ ⟨hUstar_notX b₂ hb₂U, h12.symm⟩ (hmkB_nadj i₁ hi₁ i₂ hi₂ hi12).1),
              hcb_notY b₁ hb₁U⟩
          · by_cases h13 : cb1 = cb3
            · refine ⟨cb1, fun hclq => (hmkB_nadj i₁ hi₁ i₃ hi₃ hi31.symm).2
                (hclq ⟨hUstar_notX b₁ hb₁U, rfl⟩ ⟨hUstar_notX b₃ hb₃U, h13.symm⟩ (hmkB_nadj i₁ hi₁ i₃ hi₃ hi31.symm).1),
                hcb_notY b₁ hb₁U⟩
            · have h23 : cb2 = cb3 := by tauto
              refine ⟨cb2, fun hclq => (hmkB_nadj i₂ hi₂ i₃ hi₃ hi32.symm).2
                (hclq ⟨hUstar_notX b₂ hb₂U, rfl⟩ ⟨hUstar_notX b₃ hb₃U, h23.symm⟩ (hmkB_nadj i₂ hi₂ i₃ hi₃ hi32.symm).1),
                hcb_notY b₂ hb₂U⟩
        obtain ⟨cother, hcother_ne, hcother_notY⟩ : ∃ cother : HX.ConnectedComponent,
            cother ≠ cstar ∧ cother ∉ Ycomps := by
          by_cases h1 : HX.connectedComponentMk ⟨u₁, hUstar_notX u₁ hu₁U⟩ = cstar
          · exact ⟨HX.connectedComponentMk ⟨u₂, hUstar_notX u₂ hu₂U⟩, fun h => hcu12 (h1.trans h.symm),
              hcb_notY u₂ hu₂U⟩
          · exact ⟨HX.connectedComponentMk ⟨u₁, hUstar_notX u₁ hu₁U⟩, h1, hcb_notY u₁ hu₁U⟩
        -- Every `x ∈ Xstar` hits EVERY non-`Ycomps` component of `Gstar - Xstar` (by `hconn_away_star`)!
        obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < Xstar.card)
        have hall_hit : ∀ c : HX.ConnectedComponent, c ∉ Ycomps → adjComp Gstar Xstar x c := by
          intro c hcnotY
          obtain ⟨u, rfl⟩ := Quot.exists_rep c
          by_contra hnotadj
          let S := Xstar.erase x
          have hr₀_notS : r₀S ∉ S := fun h => hr₀_notXstar (Finset.mem_of_mem_erase h)
          have hScard : S.card < k := by rw [Finset.card_erase_of_mem hxX, hXstar_card]; omega
          have hcs := hconn_away_star S hr₀_notS hScard
          have hu_notS : u.1 ∉ S := fun h => u.2 (Finset.mem_of_mem_erase h)
          obtain ⟨w⟩ := hcs ⟨u.1, hu_notS⟩ ⟨r₀S, hr₀_notS⟩
          have hwalk_no : ∀ {a t : ↥((S : Set _)ᶜ)} (p : (Gstar.induce ((S : Set _)ᶜ)).Walk a t),
              t = ⟨r₀S, hr₀_notS⟩ → ∀ (haX : a.1 ∉ Xstar),
              HX.connectedComponentMk ⟨a.1, haX⟩ = HX.connectedComponentMk u → False := by
            intro a t p
            induction p with
            | @nil a =>
              intro ht haX heq
              have ha_eq : a.1 = r₀S := congrArg Subtype.val ht
              have hcomp_eq : HX.connectedComponentMk ⟨r₀S, hr₀_notXstar⟩ = HX.connectedComponentMk u := by
                convert heq using 2; exact Subtype.ext ha_eq.symm
              exact hcnotY (Finset.mem_image.mpr ⟨⟨r₀S, hr₀_Y⟩, Finset.mem_attach _ _, hcomp_eq⟩)
            | @cons a z t haz _ ih =>
              intro ht haX heq
              by_cases hzX : z.1 ∈ Xstar
              · have hzx : z.1 = x := by
                  by_contra hne; exact z.2 (Finset.mem_erase.mpr ⟨hne, hzX⟩)
                have hadj_ax : Gstar.Adj a.1 x := by rw [← hzx]; exact haz
                exact hnotadj ⟨⟨a.1, haX⟩, heq, hadj_ax.symm⟩
              · exact ih ht hzX ((SimpleGraph.ConnectedComponent.sound
                  (SimpleGraph.Adj.reachable (show HX.Adj ⟨a.1, haX⟩ ⟨z.1, hzX⟩ from haz))).symm.trans heq)
          exact hwalk_no w rfl u.2 rfl
        have hsub_cn : insert cstar (insert cother Ycomps) ⊆ compNbhd Gstar Xstar x := by
          intro c hc
          rw [mem_compNbhd]
          rcases Finset.mem_insert.mp hc with hceq | hc1
          · rw [hceq]; exact hall_hit cstar hcstar_notY
          · rcases Finset.mem_insert.mp hc1 with hceq | hcY
            · rw [hceq]; exact hall_hit cother hcother_notY
            · obtain ⟨⟨y, hyY⟩, _, rfl⟩ := Finset.mem_image.mp hcY
              exact ⟨⟨y, hY_notX y hyY⟩, rfl, (hY_adj_all_X y hyY x hxX).symm⟩
        have hle1 := Finset.card_le_card hsub_cn
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hcother_ne.symm, hcstar_notY⟩),
          Finset.card_insert_of_notMem hcother_notY, hYcomps_card, hYeq] at hle1
        have hle2 : 1 ≤ (nonCliqueCompNbhd Gstar Xstar x).card :=
          Finset.card_pos.mpr ⟨cstar, mem_nonCliqueCompNbhd.mpr ⟨hall_hit cstar hcstar_notY, hnc_cstar⟩⟩
        have hbd := hnc_bound_star Xstar hr₀_notXstar x hxX
        omega
    -- Step 3: Transport `(Ustar, Ystar, Xstar)` to `(U_G, Y_G, X_G)` in `G` and apply `ak3_b_le_two_path_cover`!
    let Y_G : Finset α := Ystar.image Subtype.val
    let U_G : Finset α := Ustar.image Subtype.val
    have hY_G_card : Y_G.card = k - 1 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hYeq]
    have hdisj_UX : Disjoint U_G X_G := Finset.disjoint_left.mpr fun u huU huX => by
      obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp huU
      exact hUstar_notX a haU ((hXstar_mem a).mpr huX)
    have hdisj_UY : Disjoint U_G Y_G := Finset.disjoint_left.mpr fun u huU huY => by
      obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp huU
      obtain ⟨b, hbY, hba⟩ := Finset.mem_image.mp huY
      exact hUstar_notY a haU ((Subtype.ext hba) ▸ hbY)
    have hdisj_YX : Disjoint Y_G X_G := Finset.disjoint_left.mpr fun u huY huX => by
      obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp huY
      exact hY_notX a haY ((hXstar_mem a).mpr huX)
    have hpart_G : U_G.card + X_G.card + Y_G.card = Fintype.card α := by
      have hunion : U_G ∪ X_G ∪ Y_G = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        let uS : ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := ⟨u, hVstar_univ u⟩
        by_cases huX : uS ∈ Xstar
        · exact Or.inl (Or.inr ((hXstar_mem uS).mp huX))
        · by_cases huY : uS ∈ Ystar
          · exact Or.inr (Finset.mem_image.mpr ⟨uS, huY, rfl⟩)
          · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨uS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huX, huY]⟩, rfl⟩))
      rw [← Finset.card_union_of_disjoint hdisj_UX,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_UY, hdisj_YX.symm⟩),
        hunion, Finset.card_univ]
    have hY_G_ind : G.IsIndepSet (Y_G : Set α) := by
      intro x hx y hy _ hGxy
      obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hbY, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hY_notX b hbY (hY_nbhd_X a haY b ((hGstar_iso a b).mpr hGxy))
    have hY_G_adj_X : ∀ y ∈ Y_G, ∀ x ∈ X_G, G.Adj y x := by
      intro y hy x hx
      obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp hy
      exact (hGstar_iso a ⟨x, hVstar_univ x⟩).mp (hY_adj_all_X a haY ⟨x, hVstar_univ x⟩ ((hXstar_mem _).mpr hx))
    have hY_G_nbhd : ∀ y ∈ Y_G, ∀ z, G.Adj y z → z ∈ X_G := by
      intro y hy z hyz
      obtain ⟨a, haY, rfl⟩ := Finset.mem_image.mp hy
      exact (hXstar_mem ⟨z, hVstar_univ z⟩).mp (hY_nbhd_X a haY ⟨z, hVstar_univ z⟩ ((hGstar_iso a _).mpr hyz))
    have hUG_ne : U_G.Nonempty := ⟨b₁.1, Finset.mem_image.mpr ⟨b₁, hb₁U, rfl⟩⟩
    have hUG_conn : (G.induce (U_G : Set α)).Connected := by
      have : Nonempty ↥(U_G : Set α) := ⟨⟨b₁.1, Finset.mem_image.mpr ⟨b₁, hb₁U, rfl⟩⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨a, haU, hau⟩ := Finset.mem_image.mp u.2
      obtain ⟨b, hbU, hbv⟩ := Finset.mem_image.mp v.2
      obtain ⟨w⟩ := hUstar_conn ⟨a, haU⟩ ⟨b, hbU⟩
      have hmap : ∀ {p q : ↥(Ustar : Set _)}, (Gstar.induce (Ustar : Set _)).Walk p q →
          (G.induce (U_G : Set α)).Reachable
            ⟨p.1.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
            ⟨q.1.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩ := by
        intro p q walk
        induction walk with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p c q hpc _ ih =>
          have hstep : (G.induce (U_G : Set α)).Adj
              ⟨p.1.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
              ⟨c.1.1, Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩⟩ := (hGstar_iso p.1 c.1).mp hpc
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hstep) ih
      have hr := hmap w
      have hu_eq : (⟨a.1, Finset.mem_image.mpr ⟨a, haU, rfl⟩⟩ : ↥(U_G : Set α)) = u := Subtype.ext hau
      have hv_eq : (⟨b.1, Finset.mem_image.mpr ⟨b, hbU, rfl⟩⟩ : ↥(U_G : Set α)) = v := Subtype.ext hbv
      rwa [hu_eq, hv_eq] at hr
    have hUG_nbhd : ∀ d ∈ U_G, ∀ w, G.Adj d w → w ∈ U_G ∨ w ∈ X_G := by
      intro d hd w hdw
      by_cases hwX : w ∈ X_G
      · exact Or.inr hwX
      · left
        have hw_notY : w ∉ Y_G := fun hwY => hwX (hY_G_nbhd w hwY d hdw.symm |> fun h =>
          (Finset.disjoint_left.mp hdisj_UX hd h).elim)
        let wS : ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := ⟨w, hVstar_univ w⟩
        have hwS_U : wS ∈ Ustar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_union, not_or]
          exact ⟨fun h => hwX ((hXstar_mem wS).mp h), fun h => hw_notY (Finset.mem_image.mpr ⟨wS, h, rfl⟩)⟩⟩
        exact Finset.mem_image.mpr ⟨wS, hwS_U, rfl⟩
    have hr₀_YG : r₀ ∈ Y_G := Finset.mem_image.mpr ⟨r₀S, hr₀_Y, hr₀S_val⟩
    exact hno_ham (ak3_ham_of_s3_partition hk4 hκ_eq hTree hXG_card hY_G_card
      hdisj_UX hdisj_UY hdisj_YX hpart_G hY_G_ind hY_G_adj_X hY_G_nbhd
      hUG_ne hUG_conn hUG_nbhd hr₀_YG)
  change 4 ≤ k + 2 - Ystar.card
  omega

open scoped Classical in
/-- **Section 4.2 (Full Subcase B2 Closure)**: When `R` is the unique component of `G - V(P₀)`
(`|N_G(R)| = k ≥ 4`), construct `ctx : B2Setup` and close via `b2_not_caseA ctx (b2_exists_caseA ctx)`. -/
private theorem ak3_subcaseB2_false {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {k : ℕ} (hk4 : 4 ≤ k)
    (hconn : G.Connected) (hκ_eq : vertexConnectivity G = k)
    (hTree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3)
    (hno_ham : ¬ HasHamiltonianPath G)
    {C : List (Option α)} (hC : IsSimpleCycle (joinK1 G) C)
    (hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length)
    (hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
      Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent)
    {P₀ : List α} (hCeq : C = none :: P₀.map some)
    {R : Finset α} (hRne : R.Nonempty) (hRconn : (G.induce (R : Set α)).Connected)
    (hRdisj : ∀ r ∈ R, r ∉ P₀) (hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀)
    (hR_only : ∀ v : α, v ∉ R → v ∈ P₀)
    (hXcard : (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k) : False := by
  classical
  let X_G : Finset α := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
  obtain ⟨r₀, hr₀R, Gstar, r₀S, Xstar, Pstar, hr₀S_val, hr₀_notXstar, hXstar_card, hXstar_mem,
      hXstar_sub, hr₀_adj, hGstar_off, hconn_star, hPstar_nd, hPstar_ch, hr₀_notPstar, hPstar_map,
      hα_star, _, hscat_star, hconn_away_star, hnc_bound_star, hnoLong_star⟩ :=
    ak3_comp_contraction hconn hκ_eq hTree hα hC hmax hCeq hRne hRconn hRdisj hRcomp
  have : Nonempty α := ⟨r₀⟩
  let Vstar : Finset α := insert r₀ (Finset.univ \ R)
  let βS := ↥(Vstar : Set α)
  have hXstar_k : Xstar.card = k := hXstar_card.trans hXcard
  have hPstar_cov : ∀ v : βS, v ∈ Pstar ↔ v ≠ r₀S := by
    intro v
    refine ⟨fun hv h => hr₀_notPstar (h ▸ hv), fun hne => ?_⟩
    have hv_notR : v.1 ∉ R := by
      rcases Finset.mem_insert.mp v.2 with h1 | h2
      · exact (hne (Subtype.ext (h1.trans hr₀S_val.symm))).elim
      · exact (Finset.mem_sdiff.mp h2).2
    have hvP₀ : v.1 ∈ P₀ := hR_only v.1 hv_notR
    rw [← hPstar_map, List.mem_map] at hvP₀
    obtain ⟨w, hw, hwv⟩ := hvP₀
    exact (Subtype.ext hwv) ▸ hw
  have hno_ham_star : ¬ HasHamiltonianPath Gstar := by
    rintro ⟨a, b, p, hp⟩
    have hnd : p.support.Nodup := List.nodup_iff_count_le_one.mpr (fun v => by
      have h := hp v; convert le_of_eq h)
    have hch : p.support.IsChain Gstar.Adj := p.isChain_adj_support
    have hfin : p.support.toFinset = Finset.univ := by
      ext v; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      have hcnt : List.count v p.support = 1 := by convert hp v
      exact List.count_pos_iff.mp (by omega)
    have hlen : p.support.length = Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := by
      rw [← List.toFinset_card_of_nodup hnd, hfin, Finset.card_univ]
    have hPfin : Pstar.toFinset = Finset.univ.erase r₀S := by
      ext v; simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true, hPstar_cov]
    have hPlen : Pstar.length + 1 = Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) := by
      rw [← List.toFinset_card_of_nodup hPstar_nd, hPfin,
        Finset.card_erase_of_mem (Finset.mem_univ r₀S), Finset.card_univ]
      have hpos : 0 < Fintype.card ↥((insert r₀ (Finset.univ \ R) : Finset α) : Set α) :=
        Fintype.card_pos_iff.mpr ⟨r₀S⟩
      omega
    have hle := hnoLong_star p.support hnd hch
    omega
  have hno_sing_U : ∀ (P : List βS), P.Nodup → P.IsChain Gstar.Adj → (∀ v, v ∈ P ↔ v ≠ r₀S) →
      ∀ T ∈ splitByX Xstar P, T.length = 1 → ∀ y ∈ T, ∀ z, Gstar.Adj y z → z ∈ Xstar := by
    intro P hPnd hPch hPcov T hT hT1 y hyT z hyz
    by_contra hz_notX
    have hy_ne : y ≠ r₀S := (hPcov y).mp (interleave_splitByX Xstar P ▸
      (mem_interleave (splitByX_length Xstar P) y).mpr (Or.inl ⟨T, hT, hyT⟩))
    have hz_ne : z ≠ r₀S := fun h =>
      splitByX_disjoint_X Xstar P T hT y hyT ((hr₀_adj y).mp (h ▸ hyz.symm))
    have hyz_G : G.Adj y.1 z.1 := (hGstar_off y z hy_ne hz_ne).mp hyz
    have hz_notXG : z.1 ∉ X_G := fun h => hz_notX ((hXstar_mem z).mpr h)
    let P_G := P.map Subtype.val
    have hPG_nd : P_G.Nodup := hPnd.map Subtype.val_injective
    have hPG_ch : P_G.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hlt : i + 1 < P.length := by simpa [P_G] using hi
      have hadj := List.isChain_iff_getElem.mp hPch i hlt
      have h1 : P[i]'(by omega) ≠ r₀S := (hPcov _).mp (List.getElem_mem _)
      have h2 : P[i + 1]'hlt ≠ r₀S := (hPcov _).mp (List.getElem_mem _)
      simpa only [P_G, List.getElem_map] using (hGstar_off _ _ h1 h2).mp hadj
    have hPG_fin : P_G.toFinset = P₀.toFinset := by
      rw [← hPstar_map]; ext u; simp only [P_G, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, (hPstar_cov a).mpr ((hPcov a).mp ha), h⟩,
             fun ⟨a, ha, h⟩ => ⟨a, (hPcov a).mpr ((hPstar_cov a).mp ha), h⟩⟩
    obtain ⟨hCP_cyc, _, _, hCP_max, hCP_min⟩ :=
      m_cycle_of_same_toFinset hC hmax hminComp hCeq hPG_nd hPG_ch hPG_fin
    have hsp := m_splitByX_map Subtype.val Xstar X_G hXstar_mem P
    have hXG_eq : P_G.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r) = X_G := by rw [hPG_fin]
    exact alpha_le_kappa_add_three_subcaseB1 hk4 hconn hκ_eq hTree hα hno_ham hCP_cyc hCP_max hCP_min
      rfl hRne hRconn
      (fun r hr h => hRdisj r hr (List.mem_toFinset.mp (hPG_fin ▸ List.mem_toFinset.mpr h)))
      (fun r hr w hrw => (hRcomp r hr w hrw).imp_right fun hw =>
        List.mem_toFinset.mp (hPG_fin.symm ▸ List.mem_toFinset.mpr hw))
      (by rw [hXG_eq]; exact hXcard)
      ⟨T.map Subtype.val, by rw [hXG_eq, hsp]; exact List.mem_map_of_mem hT, by simp [hT1],
       y.1, List.mem_map_of_mem hyT, z.1, hyz_G, by rw [hXG_eq]; exact hz_notXG⟩
  have hs_ge4 := ak3_subcaseB2_s_ge_4 hk4 hconn hκ_eq hTree hno_ham hC hmax hCeq hRne hRconn
    hRdisj hRcomp hXcard hr₀R hr₀S_val hr₀_notXstar hXstar_k hXstar_mem hXstar_sub hr₀_adj hGstar_off
    hconn_star hPstar_nd hPstar_ch hr₀_notPstar hPstar_map hPstar_cov
    hscat_star hconn_away_star hnc_bound_star hnoLong_star
  let ctx : B2Setup βS := {
    G := Gstar
    k := k
    hk4 := hk4
    hconn := hconn_star
    r₀ := r₀S
    hconn_away := hconn_away_star
    hα := hα_star
    hno_ham := hno_ham_star
    X_G := Xstar
    hr₀X := hr₀_notXstar
    hXcard := hXstar_k
    hNr₀ := hr₀_adj
    P₀ := Pstar
    hP₀_nodup := hPstar_nd
    hP₀_chain := hPstar_ch
    hP₀_cov := hPstar_cov
    hscat := hscat_star
    hnc_bound := hnc_bound_star
    hno_sing_U := hno_sing_U
    hs_ge4 := hs_ge4
  }
  exact b2_not_caseA ctx (b2_exists_caseA ctx)

/-! ### Section 4.3: Three Unconditional All-`κ` Headline Theorems -/

/-- **Headline Theorem 1 (All-`κ` `α(G) ≤ κ(G) + 3` Traceability Theorem)**:
Every finite connected nontrivial graph `G` satisfying `tree(G) - 2 ≤ κ(G)` and
`α(G) ≤ κ(G) + 3` has a Hamiltonian path. -/
theorem wow199_traceable_of_alpha_le_kappa_add_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 3) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G with hk_def
  by_cases hk3 : k ≤ 3
  · exact alphaK3_k_le_3_traceable G hconn hκ hk3
  · have hk4 : 4 ≤ k := by omega
    by_contra hno_ham
    obtain ⟨C₀, hC₀, hnone₀, hC₀lt, hmax₀, hminComp₀⟩ :=
      ak3_exists_extremal_cycle G hconn hk4 hno_ham
    -- Rotate `C₀` so `none` is at the head: `C = none :: P₀.map some`.
    obtain ⟨M, hMcyc, hMmem, hMlen⟩ := rotate_cycle_at_mem hC₀ hnone₀
    have hMnd : M.Nodup := (List.nodup_cons.mp hMcyc.2.1).2
    have hnone_notM : none ∉ M := (List.nodup_cons.mp hMcyc.2.1).1
    let P₀ : List α := M.pmap (fun x (hx : x ≠ none) => Option.get x (Option.isSome_iff_ne_none.mpr hx))
      (fun x hx h => hnone_notM (h ▸ hx))
    have hP₀_map : P₀.map some = M := by
      have haux : ∀ (L : List (Option α)) (hL : ∀ x ∈ L, x ≠ none),
          (L.pmap (fun x (hx : x ≠ none) => Option.get x (Option.isSome_iff_ne_none.mpr hx)) hL).map some = L := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons a t ih =>
          intro hL
          cases a with
          | none => exact (hL none List.mem_cons_self rfl).elim
          | some a' =>
            simp only [List.pmap, List.map_cons, Option.get_some]
            congr 1; exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact haux M (fun x hx h => hnone_notM (h ▸ hx))
    let C : List (Option α) := none :: P₀.map some
    have hCeqM : C = none :: M := by simp [C, hP₀_map]
    have hC : IsSimpleCycle (joinK1 G) C := hCeqM.symm ▸ hMcyc
    have hClen : C.length = C₀.length := by rw [hCeqM]; exact hMlen
    have hCfin : C.toFinset = C₀.toFinset := by
      ext z; rw [hCeqM]; simp only [List.mem_toFinset]; exact hMmem z
    have hmax : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length ≤ C.length := fun C' hC' => by
      rw [hClen]; exact hmax₀ C' hC'
    have hminComp : ∀ C' : List (Option α), IsSimpleCycle (joinK1 G) C' → C'.length = C.length →
        Nat.card ((joinK1 G).induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
          Nat.card ((joinK1 G).induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent := fun C' hC' hl => by
      rw [hCfin]; exact hminComp₀ C' hC' (hl.trans hClen)
    obtain ⟨hP₀_nd, hP₀_ch, hP₀_len2, hnoLong_G⟩ := ak3_noLong_G_of_joinK1 hC hmax rfl
    -- Extract connected components of `G - V(P₀)` and show every component has `|N_G(R)| = k`!
    let Hrem := G.induce ((P₀.toFinset : Set α)ᶜ)
    let compOf : ∀ (v : α), v ∉ P₀ → Finset α := fun v hv =>
      Finset.univ.filter (fun u => ∃ hu : u ∉ P₀,
        Hrem.Reachable ⟨v, by simpa using hv⟩ ⟨u, by simpa using hu⟩)
    have hcomp_props : ∀ (v : α) (hv : v ∉ P₀),
        let R := compOf v hv
        v ∈ R ∧ R.Nonempty ∧ (G.induce (R : Set α)).Connected ∧
        (∀ r ∈ R, r ∉ P₀) ∧ (∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀) ∧
        (P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)).card = k := by
      intro v hv R
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, SimpleGraph.Reachable.refl _⟩
      have hRne : R.Nonempty := ⟨v, hvR⟩
      have hRdisj : ∀ r ∈ R, r ∉ P₀ := fun r hr => (Finset.mem_filter.mp hr).2.1
      have hRcomp : ∀ r ∈ R, ∀ w, G.Adj r w → w ∈ R ∨ w ∈ P₀ := fun r hr w hrw => by
        by_cases hwP : w ∈ P₀
        · exact Or.inr hwP
        · left
          obtain ⟨hrP, hrReach⟩ := (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwP,
            SimpleGraph.Reachable.trans hrReach (SimpleGraph.Adj.reachable (show Hrem.Adj ⟨r, by simpa using hrP⟩ ⟨w, by simpa using hwP⟩ from hrw))⟩
      have hRconn : (G.induce (R : Set α)).Connected := by
        have : Nonempty ↥(R : Set α) := ⟨⟨v, hvR⟩⟩
        have hfrom_v : ∀ u : ↥(R : Set α), (G.induce (R : Set α)).Reachable ⟨v, hvR⟩ u := by
          intro u
          obtain ⟨_, ⟨w⟩⟩ := (Finset.mem_filter.mp u.2).2
          have hstep : ∀ {a b : ↥((P₀.toFinset : Set α)ᶜ)} (walk : Hrem.Walk a b)
              (haR : a.1 ∈ R), ∃ (hbR : b.1 ∈ R),
                (G.induce (R : Set α)).Reachable ⟨a.1, haR⟩ ⟨b.1, hbR⟩ := by
            intro a b walk
            induction walk with
            | nil => intro haR; exact ⟨haR, SimpleGraph.Reachable.refl _⟩
            | @cons a c b hac _ ih =>
              intro haR
              have hcR : c.1 ∈ R := (hRcomp a.1 haR c.1 hac).resolve_right (by simpa using c.2)
              obtain ⟨hbR, hr⟩ := ih hcR
              exact ⟨hbR, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (show (G.induce (R : Set α)).Adj ⟨a.1, haR⟩ ⟨c.1, hcR⟩ from hac)) hr⟩
          exact (hstep w hvR).2
        exact ⟨fun u₁ u₂ => SimpleGraph.Reachable.trans (hfrom_v u₁).symm (hfrom_v u₂)⟩
      let X := P₀.toFinset.filter (fun x => ∃ r ∈ R, G.Adj x r)
      obtain ⟨_, hTs_len, hTs_ne, _, hind_bd⟩ :=
        ak3_comp_nbhd_indep_bound hP₀_nd hP₀_ch hP₀_len2 hnoLong_G hRdisj hRconn hRcomp
      have hX_ge_k : k ≤ X.card := by
        by_contra hlt
        have hcs := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := X) (by omega)
        have h0 : 0 < (splitByX X P₀).length := by
          change (splitByX X P₀).length = X.card + 1 at hTs_len; omega
        let u0 := ((splitByX X P₀)[0]'h0).head (hTs_ne _ (List.getElem_mem h0))
        have hu0_notX : u0 ∉ X := splitByX_disjoint_X X P₀ _ (List.getElem_mem h0) u0 (List.head_mem _)
        have hu0_P₀ : u0 ∈ P₀ := interleave_splitByX X P₀ ▸
          (mem_interleave (splitByX_length X P₀) u0).mpr (Or.inl ⟨_, List.getElem_mem h0, List.head_mem _⟩)
        have hu0_notR : u0 ∉ R := fun h => hRdisj u0 h hu0_P₀
        have hv_notX : v ∉ X := fun h => hv (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
        obtain ⟨w⟩ := hcs ⟨v, hv_notX⟩ ⟨u0, hu0_notX⟩
        have hstay : ∀ {a b : ↥((X : Set α)ᶜ)} (walk : (G.induce ((X : Set α)ᶜ)).Walk a b),
            a.1 ∈ R → b.1 ∈ R := by
          intro a b walk
          induction walk with
          | nil => exact id
          | @cons a c b hac _ ih =>
            intro haR
            rcases hRcomp a.1 haR c.1 hac with hcR | hcP
            · exact ih hcR
            · exact (c.2 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hcP, ⟨a.1, haR, hac.symm⟩⟩)).elim
        exact hu0_notR (hstay w hvR)
      have hX_le_k1 : X.card ≤ k + 1 := by
        obtain ⟨J, hJind, hJcard⟩ := hind_bd {v} (Finset.singleton_subset_iff.mpr hvR)
          (by intro a ha b hb hab; exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim)
        have hle := hα J hJind
        change J.card = ({v} : Finset α).card + X.card + 1 at hJcard
        simp only [Finset.card_singleton] at hJcard; omega
      have hX_ne_k1 : X.card ≠ k + 1 := fun heq =>
        alpha_le_kappa_add_three_caseA hk4 hconn hk_def.symm hκ hα hC hmax rfl
          hRne hRconn hRdisj hRcomp heq
      exact ⟨hvR, hRne, hRconn, hRdisj, hRcomp, by change X.card = k; omega⟩
    -- Pick a first uncovered vertex `v₀ ∉ P₀` (since `C.length < Fintype.card (Option α)`).
    obtain ⟨v₀, hv₀_notP₀⟩ : ∃ v₀ : α, v₀ ∉ P₀ := by
      by_contra hall; push Not at hall
      have hlen : P₀.length = Fintype.card α := by
        rw [← List.toFinset_card_of_nodup hP₀_nd, Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hall v)),
          Finset.card_univ]
      have : C.length = Fintype.card (Option α) := by simp [C, hlen]
      omega
    obtain ⟨hv₀R₁, hR₁ne, hR₁conn, hR₁disj, hR₁comp, hX₁card⟩ := hcomp_props v₀ hv₀_notP₀
    let R₁ := compOf v₀ hv₀_notP₀
    -- Case C (`α(R₁) ≥ 2`): already proved!
    by_cases hαR₁ : ∃ r₁ ∈ R₁, ∃ r₂ ∈ R₁, r₁ ≠ r₂ ∧ ¬ G.Adj r₁ r₂
    · exact alpha_le_kappa_add_three_caseC (by omega) hconn hk_def.symm hκ hα hC hmax rfl
        hR₁ne hR₁conn hR₁disj hR₁comp hX₁card hαR₁
    -- Check `c(H - V(C)) = 1` (`∀ v, v ∉ R₁ → v ∈ P₀`).
    by_cases hR₁_only : ∀ v : α, v ∉ R₁ → v ∈ P₀
    · exact ak3_subcaseB2_false hk4 hconn hk_def.symm hκ hα hno_ham hC hmax hminComp rfl
        hR₁ne hR₁conn hR₁disj hR₁comp hR₁_only hX₁card
    · push Not at hR₁_only
      obtain ⟨v₂, hv₂_notR₁, hv₂_notP₀⟩ := hR₁_only
      obtain ⟨_, hR₂ne, hR₂conn, hR₂disj, hR₂comp, hX₂card⟩ := hcomp_props v₂ hv₂_notP₀
      let R₂ := compOf v₂ hv₂_notP₀
      have hR₁₂disj : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun u hu1 hu2 => by
        obtain ⟨huP, h1⟩ := (Finset.mem_filter.mp hu1).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hu2).2
        exact hv₂_notR₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, hv₂_notP₀,
          SimpleGraph.Reachable.trans h1 h2.symm⟩)
      exact ak3_c_eq_one_subcaseB2 hk4 hconn hk_def.symm hκ hα hno_ham hC hmax hminComp rfl
        hR₁ne hR₁conn hR₁disj hR₁comp hR₂ne hR₂conn hR₂disj hR₂comp hR₁₂disj hX₁card hX₂card

/-- **Headline Theorem 2 (All-`κ` `|V| ≤ 2κ + 7` Traceability Theorem)**:
Every finite connected nontrivial graph `G` satisfying `tree(G) - 2 ≤ κ(G)` and
`|V(G)| ≤ 2κ(G) + 7` has a Hamiltonian path. -/
theorem wow199_traceable_of_card_le_two_kappa_add_seven
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 7) :
    HasHamiltonianPath G :=
  wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three
    G hconn hκ hcard (wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ)

/-- **Headline Theorem 3 (All-`κ` `|V| ≤ 2κ + 8` Traceability Theorem)**:
Every finite connected nontrivial graph `G` satisfying `tree(G) - 2 ≤ κ(G)` and
`|V(G)| ≤ 2κ(G) + 8` has a Hamiltonian path. -/
theorem wow199_traceable_of_card_le_two_kappa_add_eight
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 8) :
    HasHamiltonianPath G :=
  wow199_traceable_of_card_le_two_kappa_add_eight_of_alpha_le_add_three
    G hconn hκ hcard (wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ)

end WOW199
