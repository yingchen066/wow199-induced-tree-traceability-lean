/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.ToughnessAndExtremal
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.BigalkeJung
public import WOW199.SplitTraceable
public import WOW199.K3Main

/-!
# All-`κ` General-Graph Tight Scattering-1 & Sharp Jung Order Threshold (`|V| ≤ 2κ + 5`)

This module proves two unconditional all-`κ` (`κ(G) ≥ 1`) traceability theorems for **arbitrary
general graphs** (no split, bipartite, chordal, or claw-free assumptions):

1. **`wow199_traceable_of_tight_scattering_one`** (*All-`κ` Tight Scattering-1 General Graphs*):
   Every finite connected graph `G` (`|V| ≥ 2`) with `largestInducedTreeSize G - 2 ≤ κ(G)` that
   attains the Universal Toughness independence boundary `2 * |I| = |V| + 1` for an independent set
   `I` with `|I| ≤ 2 * κ(G)` has a Hamiltonian path — with **arbitrary** induced subgraph on `V \ I`.
   Proof: Counting edges across `(V \ I, I)` yields total degree deficit `≤ |V \ I| - κ`; for any
   Bondy–Chvátal violating pair `(r, q)` on the padded bipartite spanning subgraph `(Option (V \ I), I)`,
   setting `t := |I| - q` yields `r ≤ t` and `1 ≤ t ≤ |V \ I| - κ ≤ κ - 1`, contradicting the deficit
   inequality `t * (κ + 1 - t) = κ + (t - 1) * (κ - t) ≥ κ > |V \ I| - κ`.

2. **`wow199_traceable_of_card_le_two_kappa_add_five`** (*All-`κ` Sharp Jung Order Threshold*):
   Every finite connected graph `G` (`|V| ≥ 2`) with `largestInducedTreeSize G - 2 ≤ κ(G)` and
   `|V(G)| ≤ 2 * κ(G) + 5` has a Hamiltonian path (for **all** `κ(G) ≥ 1`), unconditionally beating
   Dirac (`2κ + 1`) by `+4` and Bigalke–Jung (`2κ + 4`) by `+1`, and matching the exact Jung
   threshold `2κ + 5` immediately below the sharp 1-tough-join non-traceable boundary family
   `G_k^sharp = K_k ∨ (Net ⊔ K̄_k)` of order `2k + 6`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

section GeneralOrder

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Convert a padded bipartite Hamiltonian cycle on `(Option S, I)` (with `Disjoint S I`,
`S ∪ I = univ`, `|S| + 1 = |I| = m ≥ 2`) into a Hamiltonian path of `G` (requiring NO
assumptions on edges inside `S`!). -/
private lemma hasHamiltonianPath_of_padded_spanning_bipHamCycle
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hham : HasBipHamCycle m (X := Option ↥S) (Y := ↥I)
      (fun x y => match x with | none => True | some sx => G.Adj sx.1 y.1)) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨f, g, hcyc⟩ := hham
  have hm_pos : 0 < m := by omega
  let i0 : Fin m := f.symm none
  let rot : Fin m → Fin m := fun j => ⟨(i0.1 + j.1) % m, Nat.mod_lt _ hm_pos⟩
  let rotInv : Fin m → Fin m := fun j => ⟨(j.1 + m - i0.1) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_left : Function.LeftInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    set v := (i0.1 + j.1) % m
    by_cases hij : i0.1 + j.1 < m
    · have hv : v = i0.1 + j.1 := Nat.mod_eq_of_lt hij
      rw [hv, show i0.1 + j.1 + m - i0.1 = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hv : v = i0.1 + j.1 - m := by
        have h1 : i0.1 + j.1 = (i0.1 + j.1 - m) + m := by omega
        calc v = ((i0.1 + j.1 - m) + m) % m := by rw [← h1]
          _ = (i0.1 + j.1 - m) % m := Nat.add_mod_right _ m
          _ = i0.1 + j.1 - m := Nat.mod_eq_of_lt (by omega)
      rw [hv, show i0.1 + j.1 - m + m - i0.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hrot_right : Function.RightInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    rw [Nat.add_mod_mod, show i0.1 + (j.1 + m - i0.1) = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  let eR : Fin m ≃ Fin m := ⟨rot, rotInv, hrot_left, hrot_right⟩
  let f' : Fin m ≃ Option ↥S := eR.trans f
  let g' : Fin m ≃ ↥I := eR.trans g
  have hf'0 : f' ⟨0, hm_pos⟩ = none := by
    have h0 : rot ⟨0, hm_pos⟩ = i0 := Fin.ext (by simp [rot, Nat.mod_eq_of_lt i0.2])
    change f (rot ⟨0, hm_pos⟩) = none
    rw [h0, Equiv.apply_symm_apply]
  have hcyc' : IsBipHamCycle (fun (x : Option ↥S) (y : ↥I) =>
      match x with | none => True | some sx => G.Adj sx.1 y.1) f' g' := by
    intro j
    have h1 := hcyc (rot j)
    have hrot_next : rot (finNext j) = finNext (rot j) := by
      apply Fin.ext; dsimp [rot, finNext]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    refine ⟨h1.1, ?_⟩
    change (match f (rot (finNext j)) with | none => True | some sx => G.Adj sx.1 (g (rot j)).1)
    rw [hrot_next]
    exact h1.2
  have hf'_some : ∀ j : Fin m, 0 < j.1 → ∃ sx : ↥S, f' j = some sx := by
    intro j hj
    cases hfj : f' j with
    | some sx => exact ⟨sx, rfl⟩
    | none =>
      have : j = ⟨0, hm_pos⟩ := f'.injective (hfj.trans hf'0.symm)
      have hv := congrArg Fin.val this; dsimp at hv; omega
  let seq : Fin (2 * m - 1) → α := fun i =>
    if _ : i.1 % 2 = 0 then (g' ⟨i.1 / 2, by omega⟩).1
    else (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.1
  let L : List α := List.ofFn seq
  have hseq_odd : ∀ (i : Fin (2 * m - 1)) (hodd : i.1 % 2 ≠ 0),
      f' ⟨i.1 / 2 + 1, by omega⟩ = some ⟨seq i, by
        simp only [seq, hodd, ↓reduceDIte]
        exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2⟩ := by
    intro i hodd
    simp only [seq, hodd, ↓reduceDIte]
    exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose_spec
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have hdiv := congrArg Fin.val (g'.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
    · have hiI : seq i ∈ I := by simp only [seq, hi, ↓reduceDIte]; exact (g' _).2
      have hjS : seq j ∈ S := by
        simp only [seq, hj, ↓reduceDIte]; exact (hf'_some ⟨j.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2
      exact (Finset.disjoint_left.mp hdisj (hij ▸ hjS) hiI).elim
    · have hiS : seq i ∈ S := by
        simp only [seq, hi, ↓reduceDIte]; exact (hf'_some ⟨i.1 / 2 + 1, by omega⟩ (by dsimp; omega)).choose.2
      have hjI : seq j ∈ I := by simp only [seq, hj, ↓reduceDIte]; exact (g' _).2
      exact (Finset.disjoint_left.mp hdisj (hij ▸ hiS) hjI).elim
    · have h1 := hseq_odd i hi
      have h2 := hseq_odd j hj
      have hf_eq : f' ⟨i.1 / 2 + 1, by omega⟩ = f' ⟨j.1 / 2 + 1, by omega⟩ := by
        rw [h1, h2]
        exact congrArg some (Subtype.ext hij)
      have hdiv := congrArg Fin.val (f'.injective hf_eq)
      dsimp at hdiv; apply Fin.ext; omega
  have hLnd : L.Nodup := List.nodup_ofFn.mpr hseq_inj
  have hLcov : ∀ v : α, v ∈ L := by
    intro v
    rw [List.mem_ofFn]
    have hvUI : v ∈ S ∪ I := by rw [hcov]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvUI with hvS | hvI
    · let idx := f'.symm (some ⟨v, hvS⟩)
      have hidx_pos : 0 < idx.1 := by
        by_contra h0
        have heq0 : idx = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
        have hnone : f' idx = none := heq0 ▸ hf'0
        have hsome : f' idx = some ⟨v, hvS⟩ := f'.apply_symm_apply _
        rw [hsome] at hnone; cases hnone
      refine ⟨⟨2 * idx.1 - 1, by omega⟩, ?_⟩
      have hodd : (2 * idx.1 - 1) % 2 ≠ 0 := by omega
      have hf_idx := hseq_odd ⟨2 * idx.1 - 1, by omega⟩ hodd
      have hfin : (⟨(2 * idx.1 - 1) / 2 + 1, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      have hf_idx2 := (congrArg f' hfin.symm).trans hf_idx
      rw [f'.apply_symm_apply] at hf_idx2
      exact (congrArg Subtype.val (Option.some.inj hf_idx2)).symm
    · let idx := g'.symm ⟨v, hvI⟩
      refine ⟨⟨2 * idx.1, by omega⟩, ?_⟩
      simp only [seq, show (2 * idx.1) % 2 = 0 by omega, ↓reduceDIte]
      have hfin : (⟨(2 * idx.1) / 2, by omega⟩ : Fin m) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]; exact congrArg Subtype.val (g'.apply_symm_apply ⟨v, hvI⟩)
  have hLch : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [L, List.getElem_ofFn]
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      have hf1 := hseq_odd ⟨i + 1, by omega⟩ hodd
      have h2 := (hcyc' ⟨i / 2, by omega⟩).2
      have hnxt : finNext (⟨i / 2, by omega⟩ : Fin m) = ⟨(i + 1) / 2 + 1, by omega⟩ := by
        apply Fin.ext; dsimp [finNext]
        have hlt : i / 2 + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hnxt, hf1] at h2
      have hgi : seq ⟨i, by omega⟩ = (g' ⟨i / 2, by omega⟩).1 := by
        simp only [seq, hev, ↓reduceDIte]
      rw [hgi]; exact h2.symm
    · have hev1 : (i + 1) % 2 = 0 := by omega
      have hf1 := hseq_odd ⟨i, by omega⟩ hev
      have h1 := (hcyc' ⟨i / 2 + 1, by omega⟩).1
      rw [hf1] at h1
      have hgi1 : seq ⟨i + 1, by omega⟩ = (g' ⟨i / 2 + 1, by omega⟩).1 := by
        simp only [seq, hev1, ↓reduceDIte]
        exact congrArg (fun idx => (g' idx).1) (Fin.ext (by dsimp; omega))
      rw [hgi1]; exact h1
  have : Nonempty α := ⟨seq ⟨0, by omega⟩⟩
  exact hasHamiltonianPath_of_chain L hLnd hLch hLcov

private lemma tight_deficit_contra {k s t : ℕ}
    (hk2 : 2 ≤ k) (hks : k ≤ s) (ht1 : 1 ≤ t) (hts : t ≤ s - k) (hsk : s - k ≤ k - 1)
    (h : t * (k + 1 - t) ≤ s - k) : False := by
  zify [hks, show t ≤ k + 1 by omega, show 1 ≤ k by omega] at h hts hsk
  nlinarith

/-- **ALL-`κ` TIGHT SCATTERING-1 GENERAL-GRAPH TRACEABILITY (`wow199_traceable_of_tight_scattering_one`)**:
For **every** `κ(G) ≥ 1`, every finite connected graph `G` (`|V| ≥ 2`) satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` that admits an independent set `I` with
`2 * |I| = |V| + 1` (tight scattering-1 boundary `|I| = |V \ I| + 1`) and `|I| ≤ 2 * κ(G)`
has a Hamiltonian path — with **arbitrary** induced subgraph on `V \ I`! -/
theorem wow199_traceable_of_tight_scattering_one [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (htight : 2 * I.card = Fintype.card α + 1)
    (hIle : I.card ≤ 2 * vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  by_cases hk2 : 2 ≤ k
  · have htree : largestInducedTreeSize G ≤ k + 2 := by omega
    set S : Finset α := Finset.univ \ I
    have hdisj : Disjoint S I := Finset.sdiff_disjoint
    have hcov : S ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
    have hSI_sum : S.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    set s := S.card
    set m := I.card
    have hm_eq : m = s + 1 := by omega
    have hcard_I2 : 2 ≤ m := by
      have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) hk2
      omega
    -- Step 1: Every `u ∈ I` has `k ≤ deg_S(u)`.
    have hdegI : ∀ u ∈ I, k ≤ (S.filter (G.Adj u)).card := by
      intro u hu
      set Nu := S.filter (G.Adj u)
      by_contra hlt
      have hconnNu : (G.induce ((Nu : Set α)ᶜ)).Connected :=
        connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
      have hunotNu : u ∉ Nu := fun h => G.loopless.irrefl u (Finset.mem_filter.mp h).2
      obtain ⟨v, hvI, hvu⟩ : ∃ v ∈ I, v ≠ u := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (I.erase u).card)
        exact ⟨v, Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩
      have hvnotNu : v ∉ Nu := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).1 hvI
      obtain ⟨w⟩ := hconnNu.preconnected ⟨u, hunotNu⟩ ⟨v, hvnotNu⟩
      cases w with
      | nil => exact hvu rfl
      | @cons _ z _ huz _ =>
        have hzS : z.1 ∈ S := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hzI => hIind hu hzI (G.ne_of_adj huz) huz⟩
        exact z.2 (Finset.mem_filter.mpr ⟨hzS, huz⟩)
    -- Step 2: Every `x ∈ S` has `deg_I(x) ≤ k + 1` (star tree `{x} ∪ N_I(x)`).
    have hdegS_ub : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k + 1 := by
      intro x hx
      set Nx := I.filter (G.Adj x)
      have hxnotNx : x ∉ Nx := fun h => Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mp h).1
      have hT : (G.induce ((insert x Nx : Finset α) : Set α)).IsTree := by
        have h1 := isTree_induce_union_leaves (isTree_induce_singleton G x)
          (Finset.mem_singleton_self x) (Finset.disjoint_singleton_right.mpr hxnotNx)
          (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun _ _ w hw _ => Finset.mem_singleton.mp hw)
          (hIind.mono (fun v hv => (Finset.mem_filter.mp hv).1))
        rwa [Finset.singleton_union] at h1
      have hle := card_le_largestInducedTreeSize hT
      rw [Finset.card_insert_of_notMem hxnotNx] at hle
      omega
    -- Step 3: Double-counting edges between `S` and `I` gives total deficit `≤ s - k` (and `k ≤ s`).
    have hedge_eq : ∑ u ∈ I, (S.filter (G.Adj u)).card = ∑ x ∈ S, (I.filter (G.Adj x)).card := by
      calc ∑ u ∈ I, (S.filter (G.Adj u)).card
          = ∑ u ∈ I, ∑ x ∈ S, (if G.Adj u x then 1 else 0) :=
            Finset.sum_congr rfl (fun u _ => Finset.card_filter _ _)
        _ = ∑ x ∈ S, ∑ u ∈ I, (if G.Adj u x then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ S, ∑ u ∈ I, (if G.Adj x u then 1 else 0) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ => by simp only [G.adj_comm]))
        _ = ∑ x ∈ S, (I.filter (G.Adj x)).card :=
            Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
    have hsum_ge : m * k ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card := by
      rw [← hedge_eq]
      calc m * k = ∑ _u ∈ I, k := by simp [m]
        _ ≤ ∑ u ∈ I, (S.filter (G.Adj u)).card := Finset.sum_le_sum hdegI
    have hsum_le : ∑ x ∈ S, (I.filter (G.Adj x)).card ≤ s * (k + 1) := by
      calc ∑ x ∈ S, (I.filter (G.Adj x)).card ≤ ∑ _x ∈ S, (k + 1) := Finset.sum_le_sum hdegS_ub
        _ = s * (k + 1) := by simp [s]
    have hk_le_s : k ≤ s := by nlinarith
    have hdef_sum : ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) ≤ s - k := by
      have hadd : (∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card)) +
          (∑ x ∈ S, (I.filter (G.Adj x)).card) = s * (k + 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ S, ((k + 1 - (I.filter (G.Adj x)).card) + (I.filter (G.Adj x)).card)
            = ∑ _x ∈ S, (k + 1) := Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hdegS_ub x hx))
          _ = s * (k + 1) := by simp [s]
      have hsk : s * (k + 1) - m * k = s - k := by
        zify [hk_le_s, show m * k ≤ s * (k + 1) by nlinarith]
        have : (m : ℤ) = (s : ℤ) + 1 := by omega
        nlinarith
      omega
    -- Step 4: Bondy–Chvátal bipartite closure on `(Option ↥S, ↥I)` of size `m = s + 1`!
    have hXcard : Fintype.card (Option ↥S) = m := by rw [Fintype.card_option, Fintype.card_coe]; omega
    have hYcard : Fintype.card ↥I = m := Fintype.card_coe I
    let Rel : Option ↥S → ↥I → Prop := fun x y =>
      match x with | none => True | some sx => G.Adj sx.1 y.1
    have hdeg_some : ∀ sx : ↥S,
        (Finset.univ.filter (fun y : ↥I => Rel (some sx) y)).card = (I.filter (G.Adj sx.1)).card := by
      intro sx
      refine Finset.card_bij (fun y _ => y.1)
        (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
    have hdeg_Y : ∀ y : ↥I, k + 1 ≤ (Finset.univ.filter (fun x : Option ↥S => Rel x y)).card := by
      intro y
      set Sy := Finset.univ.filter (fun x : Option ↥S => Rel x y)
      have hnone_mem : (none : Option ↥S) ∈ Sy := by simp [Sy, Rel]
      have hcard_er : (Sy.erase none).card = (S.filter (G.Adj y.1)).card := by
        refine Finset.card_bij (fun x _ => match x with | none => y.1 | some sx => sx.1)
          (fun x hx => by
            cases x with
            | none => exact ((Finset.ne_of_mem_erase hx) rfl).elim
            | some sx =>
              exact Finset.mem_filter.mpr ⟨sx.2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2.symm⟩)
          (fun x₁ hx₁ x₂ hx₂ h => by
            cases x₁ with
            | none => exact ((Finset.ne_of_mem_erase hx₁) rfl).elim
            | some s₁ =>
              cases x₂ with
              | none => exact ((Finset.ne_of_mem_erase hx₂) rfl).elim
              | some s₂ => exact congrArg some (Subtype.ext h))
          (fun x hx => ⟨some ⟨x, (Finset.mem_filter.mp hx).1⟩,
            Finset.mem_erase.mpr ⟨Option.some_ne_none _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩⟩, rfl⟩)
      have h1 := Finset.card_erase_add_one hnone_mem
      have h2 := hdegI y.1 y.2
      omega
    have hbip := bipartite_chvatal_hamiltonian (m := m) hcard_I2 hXcard hYcard Rel (by
      intro r q hrm hqm hrq ⟨hXge, hYge⟩
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ↥I =>
        (Finset.univ.filter (fun x : Option ↥S => Rel x y)).card ≤ q)).card)
      have hq_ge : k + 1 ≤ q := le_trans (hdeg_Y y0) (Finset.mem_filter.mp hy0).2
      set t := m - q
      have ht1 : 1 ≤ t := by omega
      have hts : t ≤ s - k := by omega
      have hrt : r ≤ t := by omega
      let Rset := Finset.univ.filter (fun x : Option ↥S =>
        (Finset.univ.filter (fun y : ↥I => Rel x y)).card ≤ r)
      let RS : Finset α := S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)
      have hnone_not_Rset : (none : Option ↥S) ∉ Rset := by
        intro hmem
        have hle := (Finset.mem_filter.mp hmem).2
        have hge : m ≤ (Finset.univ.filter (fun y : ↥I => Rel none y)).card := by
          have hall : Finset.univ.filter (fun y : ↥I => Rel none y) = Finset.univ := by
            ext y; simp [Rel]
          rw [hall, Finset.card_univ, Fintype.card_coe]
        have hle' : (Finset.univ.filter (fun y : ↥I => Rel none y)).card ≤ r := by
          convert hle
        omega
      have hR_eq_RS : Rset.card = RS.card := by
        refine Finset.card_bij (fun x _ => match x with | none => y0.1 | some sx => sx.1)
          (fun x hx => by
            cases x with
            | none => exact (hnone_not_Rset hx).elim
            | some sx =>
              have hle := (Finset.mem_filter.mp hx).2
              rw [hdeg_some sx] at hle
              exact Finset.mem_filter.mpr ⟨sx.2, hle⟩)
          (fun x₁ hx₁ x₂ hx₂ h => by
            cases x₁ with
            | none => exact (hnone_not_Rset hx₁).elim
            | some s₁ =>
              cases x₂ with
              | none => exact (hnone_not_Rset hx₂).elim
              | some s₂ => exact congrArg some (Subtype.ext h))
          (fun x hx => ⟨some ⟨x, (Finset.mem_filter.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hdeg_some ⟨x, (Finset.mem_filter.mp hx).1⟩]
              exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      have hRS_ge : t ≤ RS.card := by
        change t ≤ Rset.card at hXge; omega
      have hdef_lb : t * (k + 1 - t) ≤ s - k := by
        calc t * (k + 1 - t) ≤ RS.card * (k + 1 - t) := Nat.mul_le_mul_right _ hRS_ge
          _ = ∑ _x ∈ RS, (k + 1 - t) := by simp
          _ ≤ ∑ x ∈ RS, (k + 1 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum (fun x hx => by
                have := (Finset.mem_filter.mp hx).2; omega)
          _ ≤ ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ s - k := hdef_sum
      exact tight_deficit_contra hk2 hk_le_s ht1 hts (by omega) hdef_lb)
    exact hasHamiltonianPath_of_padded_spanning_bipHamCycle hdisj hcov hcard_I2 hbip
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)

private theorem largestInducedTreeSize_le_four_traceable_aux [Nontrivial α]
    (G : SimpleGraph α) (h2 : 2 ≤ vertexConnectivity G) (ht : largestInducedTreeSize G ≤ 4) :
    HasHamiltonianPath G := by
  by_cases hclaw : IsClawFree G
  · exact clawFree_p5Free_hasHamiltonianPath G h2 hclaw (isP5Free_of_tree_le_four ht)
  · unfold IsClawFree at hclaw
    push Not at hclaw
    obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
    exact inducedClaw_traceable G h2 ht ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩

/-- **ALL-`κ` SHARP JUNG ORDER THRESHOLD (`wow199_traceable_of_card_le_two_kappa_add_five`)**:
For **every** `κ(G) ≥ 1`, every finite connected graph `G` (`|V| ≥ 2`) with
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` and `|V(G)| ≤ 2 * κ(G) + 5` has a
Hamiltonian path! -/
theorem wow199_traceable_of_card_le_two_kappa_add_five [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 5) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk3 : k ≤ 3
  · by_cases hk1 : k ≤ 1
    · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
    · by_cases hk2 : k ≤ 2
      · exact largestInducedTreeSize_le_four_traceable_aux G (by omega) (by omega)
      · exact largestInducedTreeSize_le_five_traceable G (by omega) (by omega)
  · have hk4 : 4 ≤ k := by omega
    by_cases hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 2
    · exact wow199_traceable_of_alpha_le_kappa_add_two G (by omega) hκ hα
    · push Not at hα
      obtain ⟨I, hIind, hIgt⟩ := hα
      -- By Universal Toughness on `S = univ \ I`, `I.card ≤ (univ \ I).card + 1`, forcing `I.card = k + 3`
      -- and `2 * I.card = Fintype.card α + 1`!
      let S : Finset α := Finset.univ \ I
      have hut := (universal_toughness G hconn hκ S).1
      let H := G.induce ((S : Set α)ᶜ)
      have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hI_compl : ∀ u ∈ I, u ∉ S := fun u hu hS => (Finset.mem_sdiff.mp hS).2 hu
      let f : ↥I → H.ConnectedComponent := fun u => H.connectedComponentMk ⟨u.1, hI_compl u.1 u.2⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
        have hreach : H.Reachable ⟨u₁, hI_compl u₁ hu₁⟩ ⟨u₂, hI_compl u₂ hu₂⟩ :=
          SimpleGraph.ConnectedComponent.exact heq
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => exact Subtype.ext rfl
        | @cons _ z _ huz _ =>
          have hzI : z.1 ∈ I := by
            by_contra hznotI
            exact z.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznotI⟩)
          exact (hIind hu₁ hzI (G.ne_of_adj huz) huz).elim
      have hcardI_le : I.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
        change I.card ≤ Nat.card H.ConnectedComponent
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe I]
        exact Fintype.card_le_of_injective f hf_inj
      have hScard : S.card + I.card = Fintype.card α := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ I), Finset.card_univ]
      have htight : 2 * I.card = Fintype.card α + 1 := by omega
      have hIle : I.card ≤ 2 * k := by omega
      exact wow199_traceable_of_tight_scattering_one G hconn hκ I hIind htight hIle

end GeneralOrder

end WOW199
